#!/usr/bin/env bash
set -euo pipefail
IOL_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
if [ -z "${IOL_POLYML:-}" ]; then
  IOL_ISABELLE_DIR=$(isabelle getenv -b ISABELLE_HOME)
  IOL_PLATFORM=$(isabelle getenv -b ISABELLE_PLATFORM64)
  for candidate in "$IOL_ISABELLE_DIR"/contrib/polyml-*/"$IOL_PLATFORM"/poly       "$IOL_ISABELLE_DIR"/contrib/polyml-*/*/poly; do
    if [ -x "$candidate" ]; then IOL_POLYML=$candidate; break; fi
  done
fi
: "${IOL_POLYML:?Set IOL_POLYML to the Poly/ML executable}"
export IO_ISASAT=${IO_ISASAT:-"$IOL_DIR/.deps/isasat"}
cd "$IOL_DIR"
exec "$IOL_POLYML" --script IsaSAT_Smoke.ML
