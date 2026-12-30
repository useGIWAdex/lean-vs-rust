# Lean vs Rust on Solana

The same small Solana program, written twice: once in Rust, and once in Lean 4 with [lean-svm](https://github.com/aeyakovenko/lean-svm). The Lean one comes with a proof of what it returns.

The program takes a seed and a number of rounds, hashes the seed with SHA-256 that many times (1 to 2,000), and returns the last digest. It uses no accounts.

## Results

Compute units of the program, measured locally in LiteSVM 1.6.6:

| Rounds | Rust | Lean | Lean, two instructions removed by hand |
| ---: | ---: | ---: | ---: |
| 1 | 226 | 226 | 226 |
| 10 | 1,198 | 1,207 | 1,190 |
| 100 | 10,918 | 11,017 | 10,820 |
| 1,000 | 108,118 | 109,117 | 107,120 |
| 2,000 | 216,118 | 218,117 | 214,120 |

The Rust program is 832 bytes and the Lean program 712.

## Where the difference comes from

This is the loop that lean-svm generates:

```
bb10:
  jeq r6, 0, bb14
  mov64 r1, r7
  mov64 r2, 1
  mov64 r3, r8
  syscall sol_sha256
  mov64 r1, r0        <- the result of the syscall, never used
  add64 r6, -1
  ja bb10             <- one jump per round that a test at the bottom would save
```

That is 8 instructions per round. The Rust compiler gets to 7: it tests at the bottom and copies no result, but computes the address in `r1` again each round. With both marked instructions gone, the Lean loop has 6. `test/without-two.mjs` makes that change in the compiled file, so its cost can be measured. It is an experiment, not a compiler fix.

## What is proved

`lean/Relay/Proof.lean` has two theorems about the Lean program, in lean-svm's model of the machine:

- **`relay_returns`**: for every seed and every number of rounds from 1 to 2,000, the program succeeds and returns SHA-256 applied to the seed that many times. It assumes an aligned stack with 48 free bytes below the input, which is how Solana lays out memory.
- **`relay_refuses`**: any other input fails with its own code, and nothing is written.

There is no `sorry`. Both depend only on `propext`, `Classical.choice` and `Quot.sound`.

The two theorems are about the Lean source. For the step from there to the compiled file we rely on lean-svm: `build --certify` accepts this program, with its lowering, optimization and refinement checks passing, and writes the same 712 bytes. Its separate read-bounds check finds no certificate for this program. What those checks cover is described in [lean-svm's audit guide](https://github.com/aeyakovenko/lean-svm/blob/main/AUDIT.md).

Nothing is proved about the Rust program or the hand-edited file. Those are covered by the test only.

## Run it

You need [elan](https://github.com/leanprover/elan), Node 22 and Solana platform-tools v1.58. Building lean-svm the first time takes a while.

```sh
# Lean: check the proofs, then compile
cd lean
lake build
lake exe lean-svm build Relay.Program Relay.entrypoint -o ../build/relay_lean.so --certify
cd ..

# Rust
./rust/build.sh

# Compare
cd test
npm install
node compare.mjs
node without-two.mjs ../build/relay_lean.so ../build/relay_lean_without_two.so
node compare.mjs ../build/relay_lean_without_two.so
```

`compare.mjs` runs both programs on 206 accepted inputs and checks each result against Node's own SHA-256. It also checks that 6 bad inputs are refused with the same code by both. The compiled files we measured are in `build/`.

## Limits

- One small program. Most of its cost is the SHA-256 syscall, which is the same for both.
- Measured in LiteSVM, not on a live cluster.
- lean-svm at `25f0dc1`. Later versions may generate different code.
- lean-svm is research software and says so. So is this. Don't put funds behind it.

MIT license. Made by [GIWAdex](https://giwadex.com).
