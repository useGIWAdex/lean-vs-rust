// Takes two instructions out of the loop of the Lean program, by hand, to see what they cost.
//   node without-two.mjs ../build/relay_lean.so ../build/relay_lean_without_two.so
// The loop as compiled:   jeq mov mov mov syscall [mov r1, r0] add [ja top]
// The loop after this:    jeq mov mov mov syscall add jne          (jne goes back to the first mov)
import fs from "node:fs";
const [, , from, to] = process.argv, b = fs.readFileSync(from), hex = (s) => Buffer.from(s, "hex");
const unused = hex("bf01000000000000"), minus = hex("07060000ffffffff");
let at = -1;
for (let i = 0; (i = b.indexOf(Buffer.concat([unused, minus]), i)) >= 0; i += 8) if (b[i + 16] === 0x05) { if (at >= 0) throw new Error("more than one loop"); at = i; }
if (at < 0 || b[at - 40] !== 0x15 || b[at - 39] !== 0x06) throw new Error("the loop looks different: was the program built with another compiler?");
minus.copy(b, at);
hex("5506faff00000000").copy(b, at + 8); // jne r6, 0, back 6
hex("0500000000000000").copy(b, at + 16); // runs once, after the last round
fs.writeFileSync(to, b);
