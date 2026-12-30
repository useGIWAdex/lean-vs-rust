//! Hash relay, Rust side. No accounts. Data: [seed: u64 LE][rounds: u16 LE], rounds 1..=2000.
//! Hashes the 8 seed bytes, then each digest again, `rounds` times in all, and returns the last digest.
#![no_std]
#![no_main]
use solana_define_syscall::definitions::{sol_set_return_data, sol_sha256};

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *const u8) -> u64 {
    if (input as *const u64).read_unaligned() != 0 { return 1; }
    if (input.add(8) as *const u64).read_unaligned() != 10 { return 2; }
    let rounds = (input.add(24) as *const u16).read_unaligned() as u64;
    if rounds == 0 || rounds > 2000 { return 3; }
    // 16 bytes that describe one slice, then the 32 bytes of the digest
    let mut room = core::mem::MaybeUninit::<[u64; 6]>::uninit();
    let v = room.as_mut_ptr() as *mut u64;
    let out = v.add(2) as *mut u8;
    v.write_volatile(input.add(16) as u64);
    v.add(1).write_volatile(8);
    sol_sha256(v as *const u8, 1, out);
    v.write_volatile(out as u64);
    v.add(1).write_volatile(32);
    let mut left = rounds - 1;
    while left != 0 {
        sol_sha256(v as *const u8, 1, out);
        left -= 1;
    }
    sol_set_return_data(out, 32);
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
