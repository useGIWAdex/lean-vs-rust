entrypoint:
  ldxdw r2, [r1+0]
  jeq r2, 0, _e0
  mov64 r1, 1
  ja bb31
_e0:
  ldxdw r2, [r1+8]
  jne r2, 10, bb3
  ldxh r6, [r1+24]
  jeq r6, 0, bb5
  jgt r6, 2000, bb5
  lddw r7, 0x20003fff8
  ldxdw r0, [r7+0]
  add64 r0, 48
  stxdw [r7+0], r0
  sub64 r7, r0
  mov64 r8, r7
  add64 r8, 16
  add64 r1, 16
  stxdw [r7+0], r1
  stdw [r7+8], 8
  mov64 r1, r7
  mov64 r2, 1
  mov64 r3, r8
  syscall sol_sha256
  mov64 r1, r0
  stxdw [r7+0], r8
  stdw [r7+8], 32
  add64 r6, -1
bb10:
  jeq r6, 0, bb14
  mov64 r1, r7
  mov64 r2, 1
  mov64 r3, r8
  syscall sol_sha256
  mov64 r1, r0
  add64 r6, -1
  ja bb10
bb14:
  mov64 r1, r8
  mov64 r2, 32
  syscall sol_set_return_data
  mov64 r0, 0
  exit
bb5:
  mov64 r0, 3
  exit
bb3:
  mov64 r0, 2
  exit
bb31:
  mov64 r0, r1
  exit
