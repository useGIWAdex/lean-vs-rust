import Relay.Program

/-! # What the relay returns

`relay_returns`: for every seed and every allowed number of rounds, the program succeeds and its return data is SHA-256
applied to the seed that many times. `relay_refuses`: everything else is refused with its own code. Both are about the
Lean program in lean-svm's model of the machine. -/

open LeanSVM

namespace Relay

/-- SHA-256 applied `n` times. -/
def digests (d : List UInt8) : Nat → List UInt8
  | 0 => d
  | n + 1 => Sha256.hash (digests d n)

theorem digests_hash (d : List UInt8) : ∀ n, digests (Sha256.hash d) n = Sha256.hash (digests d n)
  | 0 => rfl
  | n + 1 => congrArg Sha256.hash (digests_hash d n)

theorem add_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- Bytes that agree read the same. -/
theorem readBytes_congr {s t : SvmState} : ∀ (n : Nat) (a : UInt64), a.toNat + n ≤ 2 ^ 64 →
    (∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → t.mem x = s.mem x) →
    t.readBytes a n = s.readBytes a n
  | 0, _, _, _ => rfl
  | n + 1, a, hw, h => by
    have h0 : t.readU8 a = s.readU8 a := h a (Nat.le_refl _) (by omega)
    unfold SvmState.readBytes
    rw [h0]
    congr 1
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : (a + 1).toNat = a.toNat + 1 := add_toNat a 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega)
      exact readBytes_congr (k + 1) (a + 1) (by omega) fun x hl hr => h x (by omega) (by omega)

theorem readU64_congr {s t : SvmState} (a : UInt64) (hw : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → t.mem x = s.mem x) :
    t.readU64 a = s.readU64 a := by
  have e : ∀ k : UInt64, k.toNat < 8 → (a + k).toNat = a.toNat + k.toNat := fun k hk => add_toNat a k (by omega)
  have m : ∀ k : UInt64, k.toNat < 8 → t.mem (a + k) = s.mem (a + k) := fun k hk =>
    h _ (by rw [e k hk]; omega) (by rw [e k hk]; omega)
  have m0 : t.mem a = s.mem a := h a (Nat.le_refl _) (by omega)
  have a1 : a + 4 + 1 = a + 5 := UInt64.add_assoc a 4 1
  have a2 : a + 4 + 2 = a + 6 := UInt64.add_assoc a 4 2
  have a3 : a + 4 + 3 = a + 7 := UInt64.add_assoc a 4 3
  simp only [SvmState.readU64, SvmState.readU32, a1, a2, a3]
  rw [m0, m 1 (by decide), m 2 (by decide), m 3 (by decide), m 4 (by decide), m 5 (by decide), m 6 (by decide),
    m 7 (by decide)]

/-- The two buffers of the program: 16 bytes at `v` that describe one slice, and right behind them 32 bytes at `h`. -/
structure Room (v h : UInt64) : Prop where
  low : 0 < v.toNat
  even : v.toNat % 8 = 0
  next : h.toNat = v.toNat + 16
  fits : h.toNat + 32 ≤ 2 ^ 64

/-- One hash: the digest of the described bytes lands at `h`, and nothing else changes. -/
theorem hash_step {v h : UInt64} (R : Room v h) (t : SvmState) (p L : UInt64) (hp : p ≠ 0)
    (e1 : t.readU64 v = p) (e2 : t.readU64 (v + 8) = L) :
    ∃ t', sha256 v 1 h t = .ok 0 t' ∧ t'.readBytes h 32 = Sha256.hash (t.readBytes p L.toNat) ∧
      ∀ x : UInt64, (x.toNat < h.toNat ∨ h.toNat + 32 ≤ x.toNat) → t'.mem x = t.mem x := by
  have hv : v ≠ 0 := by intro z; have := R.low; rw [z] at this; exact absurd this (by decide)
  have hh : h ≠ 0 := by
    intro z; have h0 : h.toNat = 0 := by rw [z]; rfl
    have := R.next; omega
  have hn : t.hasNullSlice v (1 : UInt64).toNat = false := by
    show ((t.readU64 (v + 8) != 0 && t.readU64 v == 0) || false) = false
    rw [e1, beq_false_of_ne hp]; simp
  obtain ⟨t', h1, h2, h3⟩ := (sysSha256_spec v 1 h t).2 hh (Or.inr ⟨hv, R.even⟩) (by decide) hn R.fits
  refine ⟨t', h1, ?_, h3⟩
  rw [h2]
  show Sha256.hash (t.readBytes (t.readU64 v) (t.readU64 (v + 8)).toNat ++ []) = _
  rw [e1, e2, List.append_nil]

/-- The loop: `left` more hashes of the 32 bytes at `h`. -/
theorem again_spec {v h : UInt64} (R : Room v h) : ∀ (n : Nat) (left : UInt64) (t : SvmState), left.toNat = n →
    t.readU64 v = h → t.readU64 (v + 8) = 32 →
    ∃ t', again v h left t = .ok () t' ∧ t'.readBytes h 32 = digests (t.readBytes h 32) n
  | 0, left, t, hl, _, _ => by
    have : left = 0 := UInt64.toNat_inj.mp hl
    refine ⟨t, ?_, rfl⟩
    rw [again, dite_eq_left this]; rfl
  | n + 1, left, t, hl, e1, e2 => by
    have hz : left ≠ 0 := by intro z; rw [z] at hl; exact absurd hl (by simp)
    have hh : h ≠ 0 := by
      intro z; have h0 : h.toNat = 0 := by rw [z]; rfl
      have := R.next; omega
    have h8 : (v + 8).toNat = v.toNat + 8 := add_toNat v 8 (by
      have : (8 : UInt64).toNat = 8 := rfl
      have := R.next; have := R.fits; omega)
    obtain ⟨t1, s1, s2, s3⟩ := hash_step R t h 32 hh e1 e2
    have hsub : (left - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hl]; exact Nat.succ_le_succ (Nat.zero_le _))), hl]; rfl
    obtain ⟨t2, r1, r2⟩ := again_spec R n (left - 1) t1 hsub
      ((readU64_congr v (by have := R.next; have := R.fits; omega) fun x _ hr => s3 x (Or.inl (by have := R.next; omega))).trans e1)
      ((readU64_congr (v + 8) (by have := R.next; have := R.fits; omega) fun x _ hr => s3 x (Or.inl (by have := R.next; omega))).trans e2)
    refine ⟨t2, ?_, ?_⟩
    · rw [again, dite_eq_right hz]
      show SolanaM.bind (sha256 v 1 h) (fun _ => again v h (left - 1)) t = _
      unfold SolanaM.bind; rw [s1]; exact r1
    · rw [r2, s2, digests_hash]; rfl

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) :
    (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem bind_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {c : UInt64} (h : m s = .err c t) :
    (m >>= f) s = .err c t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

/-- Where the runtime puts things: an aligned stack with room for our 48 bytes, below the input. On Solana the stack
starts at `0x200000000` and the input at `0x400000000`. -/
structure Placed (input : UInt64) (s : SvmState) : Prop where
  even : s.stackSp.toNat % 8 = 0
  room : 48 < s.stackSp.toNat
  below : s.stackSp.toNat ≤ input.toNat
  fits : input.toNat + 26 ≤ 2 ^ 64

/-- The 8 bytes of the seed and the number of rounds, as the input holds them. -/
def seed (input : UInt64) (s : SvmState) : List UInt8 := s.readBytes (input + 16) 8
def rounds (input : UInt64) (s : SvmState) : UInt64 := (s.readU16 (input + 24)).toUInt64

/-- An input the program accepts: no accounts, 10 bytes of data, 1 to 2000 rounds. -/
structure Accepted (input : UInt64) (s : SvmState) : Prop where
  accounts : s.readU64 input = 0
  length : s.readU64 (input + 8) = 10
  some : rounds input s ≠ 0
  max : rounds input s ≤ 2000

/-- **The relay returns the right hash.** For every seed and every allowed number of rounds the program succeeds, and
its return data is SHA-256 applied to the seed that many times. -/
theorem relay_returns (input : UInt64) (s : SvmState) (P : Placed input s) (A : Accepted input s) :
    ∃ s', SolanaM.runEntry (entrypoint input) s = (0, s') ∧
      s'.returnData = digests (seed input s) (rounds input s).toNat := by
  have hroom := P.room; have hbelow := P.below; have hfits := P.fits; have heven := P.even
  -- the two buffers
  have hvv : (s.stackSp - 48).toNat = s.stackSp.toNat - 48 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 48 ≤ _; omega))
  generalize hvd : s.stackSp - 48 = v at hvv
  have hh : (v + 16).toNat = v.toNat + 16 := add_toNat v 16 (by show _ + 16 < _; omega)
  generalize hhd : v + 16 = h at hh
  have R : Room v h := ⟨by omega, by omega, by omega, by omega⟩
  have v8 : (v + 8).toNat = v.toNat + 8 := add_toNat v 8 (by show _ + 8 < _; omega)
  have i16 : (input + 16).toNat = input.toNat + 16 := add_toNat input 16 (by show _ + 16 < _; omega)
  have hp : input + 16 ≠ 0 := by
    intro z; have h0 : (input + 16).toNat = 0 := by rw [z]; rfl
    omega
  have hhne : h ≠ 0 := by
    intro z; have h0 : h.toNat = 0 := by rw [z]; rfl
    omega
  have le7 : ∀ a : UInt64, a.toNat + 8 ≤ s.stackSp.toNat → a ≤ 0xFFFFFFFFFFFFFFF7 := fun a ha =>
    UInt64.le_iff_toNat_le.mpr (by show _ ≤ 18446744073709551607; omega)
  -- a write to the description leaves everything outside it alone, and reads back
  have desc : ∀ (t : SvmState) (a b : UInt64), let t' := (t.writeU64 v a).writeU64 (v + 8) b
      t'.readU64 v = a ∧ t'.readU64 (v + 8) = b ∧ ∀ x : UInt64, h.toNat ≤ x.toNat → t'.mem x = t.mem x := by
    intro t a b
    refine ⟨?_, SvmState.readU64_writeU64_same _ _ _, ?_⟩
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _
        (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))) (le7 _ (by omega)) (le7 _ (by omega))]
      exact SvmState.readU64_writeU64_same _ _ _
    · intro x hx
      have v88 : (v + 8 + 8).toNat = v.toNat + 16 := by
        rw [add_toNat (v + 8) 8 (by show _ + 8 < _; omega), v8]; rfl
      rw [SvmState.mem_writeU64_outside _ _ _ _ (le7 _ (by omega))
          (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [v88]; omega))),
        SvmState.mem_writeU64_outside _ _ _ _ (le7 _ (by omega))
          (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [v8]; omega)))]
  -- first hash: the seed
  let s2 : SvmState := { s with stackSp := v }
  let s3 := (s2.writeU64 v (input + 16)).writeU64 (v + 8) 8
  obtain ⟨d1, d2, d3⟩ := desc s2 (input + 16) 8
  obtain ⟨s4, k1, k2, k3⟩ := hash_step R s3 (input + 16) 8 hp d1 d2
  have kseed : s4.readBytes h 32 = Sha256.hash (seed input s) := by
    rw [k2]; congr 1
    exact readBytes_congr (s := s) (t := s3) 8 (input + 16) (by omega) fun x hx _ => d3 x (by omega)
  -- the other rounds
  let s5 := (s4.writeU64 v h).writeU64 (v + 8) 32
  obtain ⟨q1, q2, q3⟩ := desc s4 h 32
  have q4 : s5.readBytes h 32 = s4.readBytes h 32 := readBytes_congr 32 h R.fits fun x hx _ => q3 x hx
  have hr0 : (rounds input s).toNat ≠ 0 := fun z => A.some (UInt64.toNat_inj.mp z)
  obtain ⟨s6, r1, r2⟩ := again_spec R ((rounds input s).toNat - 1) (rounds input s - 1) s5
    (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 1 ≤ _; omega))) q1 q2
  obtain ⟨s7, w1, w2, _, _⟩ := (sysSetReturnData_spec h 32 s6).2 (by decide) (Or.inr hhne)
  refine ⟨s7, ?_, ?_⟩
  · have run : entrypoint input s = .ok () s7 := by
      unfold entrypoint
      have z0 : input + 0 = input := UInt64.add_zero input
      have zv : v + 0 = v := UInt64.add_zero v
      rw [bind_ok (show loadU64 input 0 s = .ok 0 s by
          show SvmStep.ok (s.readU64 (input + 0)) s = _; rw [z0, A.accounts])]
      rw [bind_ok (show SolanaM.require ((0 : UInt64) == 0) 1 s = .ok () s from rfl)]
      rw [bind_ok (show loadU64 input 8 s = .ok 10 s by
          show SvmStep.ok (s.readU64 (input + 8)) s = _; rw [A.length])]
      rw [bind_ok (show SolanaM.require ((10 : UInt64) == 10) 2 s = .ok () s from rfl)]
      rw [bind_ok (show loadU16 input 24 s = .ok (s.readU16 (input + 24)) s from rfl)]
      show (SolanaM.require (rounds input s != 0 && decide (rounds input s ≤ 2000)) 3 >>= _) s = _
      rw [bind_ok (show SolanaM.require (rounds input s != 0 && decide (rounds input s ≤ 2000)) 3 s = .ok () s by
          rw [bne_iff_ne.mpr A.some, decide_eq_true A.max]; rfl)]
      rw [bind_ok (show stackAlloc 48 s = .ok v s2 by
          show SvmStep.ok (s.stackSp - 48) { s with stackSp := s.stackSp - 48 } = _; rw [hvd])]
      rw [hhd]
      rw [bind_ok (show storeU64 v 0 (input + 16) s2 = .ok () (s2.writeU64 v (input + 16)) by
          show SvmStep.ok () (s2.writeU64 (v + 0) _) = _; rw [zv])]
      rw [bind_ok (show storeU64 v 8 8 (s2.writeU64 v (input + 16)) = .ok () s3 from rfl)]
      rw [bind_ok k1]
      rw [bind_ok (show storeU64 v 0 h s4 = .ok () (s4.writeU64 v h) by
          show SvmStep.ok () (s4.writeU64 (v + 0) _) = _; rw [zv])]
      rw [bind_ok (show storeU64 v 8 32 (s4.writeU64 v h) = .ok () s5 from rfl)]
      exact (bind_ok r1).trans w1
    unfold SolanaM.runEntry; rw [run]
  · rw [w2]
    show s6.readBytes h 32 = _
    rw [r2, q4, kseed, digests_hash]
    show digests (seed input s) ((rounds input s).toNat - 1 + 1) = _
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0)]

/-- **Everything else is refused**, with nothing written and nothing returned: 1 for accounts, 2 for data that is not
10 bytes, 3 for a number of rounds outside 1 to 2000. -/
theorem relay_refuses (input : UInt64) (s : SvmState) :
    (s.readU64 input ≠ 0 → SolanaM.runEntry (entrypoint input) s = (1, s)) ∧
    (s.readU64 input = 0 → s.readU64 (input + 8) ≠ 10 → SolanaM.runEntry (entrypoint input) s = (2, s)) ∧
    (s.readU64 input = 0 → s.readU64 (input + 8) = 10 → (rounds input s = 0 ∨ 2000 < rounds input s) →
      SolanaM.runEntry (entrypoint input) s = (3, s)) := by
  have l0 : loadU64 input 0 s = .ok (s.readU64 input) s := by
    show SvmStep.ok (s.readU64 (input + 0)) s = _; rw [UInt64.add_zero]
  have l8 : loadU64 input 8 s = .ok (s.readU64 (input + 8)) s := rfl
  have no : ∀ (b : Bool) (c : UInt64), b = false → SolanaM.require b c s = .err c s := by
    intro b c hb; rw [hb]; rfl
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · have run : entrypoint input s = .err 1 s := by
      unfold entrypoint
      rw [bind_ok l0, bind_err (no _ 1 (beq_false_of_ne h1))]
    unfold SolanaM.runEntry; rw [run]; rfl
  · have run : entrypoint input s = .err 2 s := by
      unfold entrypoint
      rw [bind_ok l0, h1, bind_ok (show SolanaM.require ((0 : UInt64) == 0) 1 s = .ok () s from rfl), bind_ok l8,
        bind_err (no _ 2 (beq_false_of_ne h2))]
    unfold SolanaM.runEntry; rw [run]; rfl
  · have run : entrypoint input s = .err 3 s := by
      unfold entrypoint
      rw [bind_ok l0, h1, bind_ok (show SolanaM.require ((0 : UInt64) == 0) 1 s = .ok () s from rfl), bind_ok l8, h2,
        bind_ok (show SolanaM.require ((10 : UInt64) == 10) 2 s = .ok () s from rfl),
        bind_ok (show loadU16 input 24 s = .ok (s.readU16 (input + 24)) s from rfl)]
      show (SolanaM.require (rounds input s != 0 && decide (rounds input s ≤ 2000)) 3 >>= _) s = _
      rw [bind_err (no _ 3 (by
        rcases h3 with z | z
        · rw [z]; rfl
        · rw [decide_eq_false (UInt64.not_le.mpr z), Bool.and_false]))]
    unfold SolanaM.runEntry; rw [run]; rfl

end Relay

#print axioms Relay.relay_returns
#print axioms Relay.relay_refuses
