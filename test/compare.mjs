// Runs both programs in LiteSVM on the same inputs and checks every result against Node's own SHA-256.
//   node compare.mjs [lean .so] [rust .so]
import { createHash } from "node:crypto"; import fs from "node:fs";
import { LiteSVM, FailedTransactionMetadata } from "litesvm";
import * as K from "@solana/kit";

const here = new URL("../build/", import.meta.url).pathname;
const files = { lean: process.argv[2] || here + "relay_lean.so", rust: process.argv[3] || here + "relay_rust.so" };
const payer = await K.generateKeyPairSigner(), svm = new LiteSVM(), ids = {};
svm.airdrop(payer.address, K.lamports(10n ** 10n));
for (const k in files) { ids[k] = (await K.generateKeyPairSigner()).address; svm.addProgram(ids[k], fs.readFileSync(files[k])); }

const data = (seed, rounds) => { const b = Buffer.alloc(10); b.writeBigUInt64LE(seed); b.writeUInt16LE(rounds, 8); return b; };
const expected = (d) => { let h = d.subarray(0, 8); for (let i = d.readUInt16LE(8); i > 0; i--) h = createHash("sha256").update(h).digest(); return h.toString("hex"); };

const LIMIT = K.address("ComputeBudget111111111111111111111111111111"), LIMIT_CU = 150;
let turn = 0;
async function run(k, d) {
  const limit = Buffer.alloc(5); limit[0] = 2; limit.writeUInt32LE(1_400_000 - turn++, 1); // another limit each time: no two transactions are the same
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(payer, m),
    (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 10n ** 9n }, m),
    (m) => K.appendTransactionMessageInstructions([{ programAddress: LIMIT, data: limit }, { programAddress: ids[k], data: d }], m));
  const r = svm.sendTransaction(await K.signTransactionMessageWithSigners(m)), failed = r instanceof FailedTransactionMetadata, meta = failed ? r.meta() : r;
  return { failed, code: failed ? meta.logs().join("\n").match(/custom program error: (\S+)/)?.[1] : "", cu: Number(meta.computeUnitsConsumed()) - LIMIT_CU, result: Buffer.from(meta.returnData().data()).toString("hex") };
}

let wrong = 0, checks = 0; const same = (a, b, what) => { checks++; if (a !== b) { wrong++; console.log("WRONG", what, a, b); } };
console.log("rounds | Rust CU | Lean CU | Lean - Rust");
for (const n of [1, 2, 10, 100, 1000, 2000]) {
  const d = data(0x1122334455667788n + BigInt(n), n), w = expected(d), r = await run("rust", d), l = await run("lean", d);
  same(r.result, w, "rust " + n); same(l.result, w, "lean " + n);
  console.log([n, r.cu, l.cu, l.cu - r.cu].join(" | "));
}
for (let i = 0; i < 200; i++) {
  const d = data(BigInt.asUintN(64, BigInt(i) * 0x9e3779b97f4a7c15n), 1 + (i * 7919) % 300), w = expected(d);
  same((await run("rust", d)).result, w, "rust"); same((await run("lean", d)).result, w, "lean");
}
for (const [what, d, code] of [["no data", Buffer.alloc(0), "0x2"], ["9 bytes", Buffer.alloc(9), "0x2"], ["11 bytes", Buffer.alloc(11, 1), "0x2"], ["0 rounds", data(1n, 0), "0x3"], ["2001 rounds", data(1n, 2001), "0x3"], ["65535 rounds", data(1n, 65535), "0x3"]])
  for (const k of ["rust", "lean"]) { const r = await run(k, d); same(r.failed, true, k + " " + what); same(r.code, code, k + " " + what); }
console.log(`size: Rust ${fs.statSync(files.rust).size} B, Lean ${fs.statSync(files.lean).size} B`);
console.log(`${checks} checks, ${wrong} wrong`);
process.exit(wrong ? 1 : 0);
