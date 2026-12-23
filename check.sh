#!/bin/sh
# The one gate: opt-out scan, proofs, canaries, tests, lints. Usage: ./check.sh [module]   (module = prove only that core module)
cd "$(dirname "$0")" || exit 1
PATH="$HOME/.cargo/bin:$PATH"
VERUS="${VERUS:-$LOCALAPPDATA/Programs/verus/0.2026.12.20.7c69201/verus.exe}"
FLAGS="--crate-type=lib --no-external-by-default --triggers-mode silent"
fail() { echo "CHECK FAILED: $1"; exit 1; }

if [ -n "$1" ]; then exec "$VERUS" $FLAGS core/lib.rs --verify-module "$1"; fi

# Prints every line in the folder that could let a proof pass without proving, or make the proved code differ from the compiled code.
# cfg is an allow-list: contracts, and verus_only in front of ghost items. Two exact lines in lib.rs are exempt.
scan() {
  grep -nE 'external|assume|admit|allow\(unsafe|exec_allows_no_decreases|rlimit\(infinity' -r "$1"
  # everything proved must be in the scanned folder and must not depend on the build environment
  grep -nE '#!?\[ *path|path *=|include(_str|_bytes)?!|env!' -r "$1"
  # a glob import can be shadowed by a verus_only import of something else
  grep -nE 'use .*\*' -r "$1" | grep -vE 'use vstd::[^;]*;'
  awk '
    FNR == 1 { ghost = 0; stub = 0 }
    { line = $0; sub(/\r$/, "", line) }
    ghost && line !~ /^ *(verus! \{|use |const )/ { print FILENAME ":" FNR ": not a ghost item: " line }
    { ghost = line ~ /^ *#\[cfg\(verus_only\)\]$/ }
    FILENAME ~ /lib\.rs$/ && (line == "#![cfg_attr(verus_only, feature(proc_macro_hygiene))]") { next }
    FILENAME ~ /lib\.rs$/ && line == "#[cfg(not(verus_only))]" { stub = FNR; next }
    stub && FNR == stub + 1 && line != "#[allow(unused_macros)]" { print FILENAME ":" FNR ": " line }
    stub && FNR == stub + 2 && line != "macro_rules! proof {" { print FILENAME ":" FNR ": " line }
    {
      if (ghost) next
      gsub(/#\[cfg_attr\(verus_only, (verus_verify\)\]|verus_spec\(|derive\(Structural\)\)\])/, "", line)
      if (line ~ /cfg/) print FILENAME ":" FNR ": " line
    }' "$1"/*.rs
}
FOUND=$(scan core)
[ -z "$FOUND" ] || { echo "$FOUND"; fail "possible opt-out in core/"; }
[ "$(find core -type f | wc -l)" = "$(ls core/*.rs | wc -l)" ] || fail "core/ must be a flat folder of .rs files"

# Canaries: the scan and the prover must reject planted faults, or a green result means nothing.
CAN="${TMPDIR:-/tmp}/talaria-canary-$$"
mkdir -p "$CAN/scan" "$CAN/core" || fail "no scratch folder"
trap 'rm -rf "$CAN"' EXIT
while IFS= read -r fault; do
  printf '%b\n' "$fault" > "$CAN/scan/a.rs"
  [ -n "$(scan "$CAN/scan")" ] || fail "the scan missed: $fault"
done <<'EOF'
#[cfg(any(not(verus_only)))]
#[cfg(target_env = "msvc")]
#[cfg(debug_assertions)]
    if cfg!(verus_only) { 0 } else { s[3] }
#[cfg_attr(verus_only, path = "proved.rs")]
#[cfg(not(verus_only))]\npub mod two;
    #[cfg(verus_only)]\n    return 0;
    #[cfg(verus_only)] return 0;
#[path = "../other/two.rs"]
include!("../other/two.rs");
use real::*;
#[verifier::external_body]
#[cfg_attr(verus_only, verus_verify, verifier::exec_allows_no_decreases_clause)]
EOF
cp core/*.rs "$CAN/core/" && echo 'pub fn canary(s: &[u8]) -> u8 { s[3] }' >> "$CAN/core/geom.rs"
if "$VERUS" $FLAGS "$(cygpath -m "$CAN/core/lib.rs")" --verify-module geom >"$CAN/out" 2>&1; then fail "the prover accepted the canary"; fi
grep -q 'index in bounds' "$CAN/out" || { cat "$CAN/out"; fail "the canary failed for the wrong reason"; }

"$VERUS" $FLAGS --no-cheating core/lib.rs || fail "proofs"
cargo test --quiet || fail "tests"
cargo clippy --quiet --all-targets -- -D warnings || fail "clippy"
echo "CHECK OK"
