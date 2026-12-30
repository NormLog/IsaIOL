#!/usr/bin/env bash
set -euo pipefail
case "$#:${1:-}" in
  0:|1:--check-allocations) ;;
  *) printf 'Usage: build-worker.sh [--check-allocations]\n' >&2; exit 2 ;;
esac
IOL_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
DEFAULT_NATIVE="$IOL_DIR/.deps"
if [ ! -f "$DEFAULT_NATIVE/isasat_driver.c" ]; then DEFAULT_NATIVE="$DEFAULT_NATIVE/native-pinned"; fi
NATIVE_DIR=${IOL_ISASAT_NATIVE_DIR:-"$DEFAULT_NATIVE"}
RUNTIME=${IOL_ISASAT_LLVM_RUNTIME:-"$IOL_DIR/.deps/lib_isabelle_llvm.c"}
for source in "$NATIVE_DIR/isasat_driver.c" "$NATIVE_DIR/isasat_restart.h" "$NATIVE_DIR/isasat_restart.ll" "$RUNTIME"; do
  if [ ! -f "$source" ]; then
    printf 'Missing native source: %s\nRun backends/isasat/prepare.sh first.\n' "$source" >&2
    exit 1
  fi
done
# Use the header and LLVM from the SAME export directory. Source paths with
# spaces are passed as individual arguments. The generated solver is unchanged.
OUTPUT="$IOL_DIR/.deps/isasat-worker"
EXTRA=()
if [ "${1:-}" = --check-allocations ]; then
  OUTPUT="$OUTPUT-checked"
  EXTRA=("$IOL_DIR/backends/isasat/tests/allocation_guard.c" \
    -Wl,--wrap=malloc -Wl,--wrap=calloc -Wl,--wrap=realloc -Wl,--wrap=free)
fi
clang -O2 -DNOPROFILING -I "$NATIVE_DIR" \
  "$IOL_DIR/backends/isasat/worker.c" "$RUNTIME" \
  "$NATIVE_DIR/isasat_restart.ll" "${EXTRA[@]}" -lm -o "$OUTPUT"
printf 'IsaSAT worker: %s\n' "$OUTPUT"
