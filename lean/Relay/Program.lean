import LeanSVM.Runtime

/-! # Hash relay, Lean side

No accounts. Data: `[seed : u64 LE][rounds : u16 LE]`, `1 ≤ rounds ≤ 2000`. Hashes the 8 seed bytes, then each digest
again, `rounds` times in all, and returns the last digest as return data. -/

open LeanSVM

namespace Relay

/-- Hash the 32 bytes at `h` in place, `left` more times. `v` describes them: `(h, 32)`. -/
def again (v h : Ptr) (left : UInt64) : SolanaM Unit := do
  if hz : left = 0 then
    pure ()
  else
    let _ ← sha256 v 1 h
    again v h (left - 1)
termination_by left.toNat
decreasing_by
  have hn : left.toNat ≠ 0 := fun h0 => hz (UInt64.toNat_inj.mp h0)
  have hle : (1 : UInt64) ≤ left := UInt64.le_iff_toNat_le.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  rw [UInt64.toNat_sub_of_le _ _ hle]
  exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let accounts ← loadU64 input 0
  SolanaM.require (accounts == 0) 1
  let len ← loadU64 input 8
  SolanaM.require (len == 10) 2
  let r ← loadU16 input 24
  let rounds := r.toUInt64
  SolanaM.require (rounds != 0 && rounds <= 2000) 3
  let v ← stackAlloc 48
  let h := v + 16
  storeU64 v 0 (input + 16)
  storeU64 v 8 8
  let _ ← sha256 v 1 h
  storeU64 v 0 h
  storeU64 v 8 32
  again v h (rounds - 1)
  setReturnData h 32

end Relay
