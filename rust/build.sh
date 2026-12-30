#!/usr/bin/env bash
# Builds for SBPF v3 with Solana platform-tools v1.58. Set TOOLS if they are somewhere else.
set -euo pipefail
cd "$(dirname "$0")"
TOOLS="${TOOLS:-$HOME/.cache/solana/v1.58/platform-tools}"
RUSTC="$TOOLS/rust/bin/rustc" "$TOOLS/rust/bin/cargo" build --release --locked --target sbpfv3-solana-solana
mkdir -p ../build && cp target/sbpfv3-solana-solana/release/relay.so ../build/relay_rust.so
