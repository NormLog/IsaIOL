#!/usr/bin/env bash
set -euo pipefail
case "$#:${1:-}" in
  0:|1:--verify) ;;
  *) printf 'Usage: prepare.sh [--verify]\n' >&2; exit 2 ;;
esac
IOL_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
DEPS_DIR="$IOL_DIR/.deps"
IOL_ISAFOL_DIR=${IOL_ISAFOL_DIR:-"$DEPS_DIR/isafol"}
IOL_LLVM_DIR=${IOL_LLVM_DIR:-"$DEPS_DIR/isabelle-llvm"}
ISAFOL_REV=1475076cea603c64d3dfe70c91014a5264e0479b
LLVM_REV=e42f478118988ff38676ff01215be26f3018f015
AFP_ROOT=${AFP_ROOT:-"$HOME/AFP"}
export ISAFOL="$IOL_ISAFOL_DIR"
mkdir -p "$DEPS_DIR"
fetch () {
  local destination=$1 remote=$2 revision=$3
  if [ ! -d "$destination/.git" ]; then git init -q "$destination"; fi
  if ! git -C "$destination" cat-file -e "${revision}^{commit}" 2>/dev/null; then
    git -C "$destination" fetch --depth 1 "$remote" "$revision"
  fi
  git -C "$destination" checkout --detach "$revision"
}
fetch "$IOL_ISAFOL_DIR" https://github.com/IsaFoL/IsaFoL.git "$ISAFOL_REV"
fetch "$IOL_LLVM_DIR" https://github.com/lammich/isabelle_llvm.git "$LLVM_REV"
for PATCH in "$IOL_DIR/backends/isasat/isabelle2026.patch" "$IOL_DIR/backends/isasat/driver2026.patch"; do
  if git -C "$IOL_ISAFOL_DIR" apply --check "$PATCH" 2>/dev/null; then
    git -C "$IOL_ISAFOL_DIR" apply "$PATCH"
  elif git -C "$IOL_ISAFOL_DIR" apply --reverse --check "$PATCH" 2>/dev/null; then
    : # Already applied.
  else
    printf 'Cannot apply compatibility patch: %s\n' "$PATCH" >&2
    exit 1
  fi
done
if [ "${1:-}" = --verify ]; then
  # Clean this leaf session so LLVM and its C header are freshly generated.
  # Parent heaps are retained; the upstream proofs are replayed when needed.
  isabelle build -c -j 2 -o threads=4 -o document=false -o quick_and_dirty=false \
    -d "$AFP_ROOT/thys" -d "$IOL_LLVM_DIR/thys" \
    -d "$IOL_ISAFOL_DIR/Weidenbach_Book" -d "$IOL_DIR" \
    -d "$IOL_DIR/../IOL_IsaSAT" IO_IsaSAT
  cp "$IOL_ISAFOL_DIR/Weidenbach_Book/IsaSAT/code/src/isasat.c" "$DEPS_DIR/isasat_driver.c"
  # Upstream's supported replacement of logical no-op I/O stubs by C callbacks.
  make -s -C "$DEPS_DIR" -f "$IOL_ISAFOL_DIR/Weidenbach_Book/IsaSAT/code/src/Makefile" remove-print
  DRIVER="$DEPS_DIR/isasat_driver.c"
  LLVM_FILE="$DEPS_DIR/isasat_restart.ll"
else
  # Proof exports may overwrite the checkout's LLVM/header; use the pinned
  # Git objects for this mode, and keep their C header alongside the driver.
  PINNED_DIR="$DEPS_DIR/native-pinned"
  mkdir -p "$PINNED_DIR"
  git -C "$IOL_ISAFOL_DIR" show "${ISAFOL_REV}:Weidenbach_Book/IsaSAT/code/src/isasat_restart.ll" > "$PINNED_DIR/isasat_restart.ll"
  git -C "$IOL_ISAFOL_DIR" show "${ISAFOL_REV}:Weidenbach_Book/IsaSAT/code/src/isasat_restart.h" > "$PINNED_DIR/isasat_restart.h"
  cp "$IOL_ISAFOL_DIR/Weidenbach_Book/IsaSAT/code/src/isasat.c" "$PINNED_DIR/isasat_driver.c"
  DRIVER="$PINNED_DIR/isasat_driver.c"
  LLVM_FILE="$PINNED_DIR/isasat_restart.ll"
fi
cp "$IOL_ISAFOL_DIR/Weidenbach_Book/IsaSAT/code/src/LICENSE" "$DEPS_DIR/isasat.LICENSE"
cp "$IOL_ISAFOL_DIR/Weidenbach_Book/IsaSAT/code/src/lib_isabelle_llvm.c" "$DEPS_DIR/lib_isabelle_llvm.c"
clang -O2 "$DRIVER" \
  "$IOL_ISAFOL_DIR/Weidenbach_Book/IsaSAT/code/src/lib_isabelle_llvm.c" \
  "$LLVM_FILE" -lm -o "$DEPS_DIR/isasat"
printf 'IsaSAT executable: %s\n' "$DEPS_DIR/isasat"
IOL_ISASAT_NATIVE_DIR=$(dirname -- "$DRIVER") \
IOL_ISASAT_LLVM_RUNTIME="$DEPS_DIR/lib_isabelle_llvm.c" \
  bash "$IOL_DIR/backends/isasat/build-worker.sh"
