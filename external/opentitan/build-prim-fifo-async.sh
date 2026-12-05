#!/usr/bin/env bash
# Reproduce the checked-in 59-cell OpenTitan prim_fifo_async JSON image.
#
#   YOSYS=/path/to/yosys-0.71 ./build-prim-fifo-async.sh
#   ./build-prim-fifo-async.sh --update     # also replace the reference JSON
#
# The Yosys version and the relative directory names `shim/` and `upstream/`
# are part of the byte-level pin (Yosys records them in every cell's `src`
# attribute).  The pre-existing 0.33 images are untouched.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd -- "$HERE/../.." && pwd)"
REFERENCE="$ROOT/research/tasks/cdc-fifo-async/data/prim_fifo_async_d4_w8.json"
EXPECTED_SHA256="290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08"
UPSTREAM="$HERE/upstream"
BUILD="$HERE/build/fifo-async"
OUT="${OUT:-$BUILD/prim_fifo_async_d4_w8.json}"

YOSYS="${YOSYS:-$(command -v yosys || true)}"
if [ -z "$YOSYS" ] || [ ! -x "$YOSYS" ]; then
  echo "build-prim-fifo-async.sh: set YOSYS to a Yosys 0.71+ binary" >&2
  exit 2
fi
VERSION="$("$YOSYS" -V | head -n1)"
case "$VERSION" in
  *"Yosys 0.71"*) ;;
  *)
    echo "build-prim-fifo-async.sh: this image is pinned to Yosys 0.71; got:" >&2
    echo "  $VERSION" >&2
    echo "  (set ALLOW_ANY_YOSYS=1 only for diagnostics, not to re-pin)" >&2
    [ "${ALLOW_ANY_YOSYS:-0}" = "1" ] || exit 2
    ;;
esac

if [ ! -f "$UPSTREAM/hw/ip/prim/rtl/prim_fifo_async.sv" ]; then
  "$HERE/fetch-prim-fifo-async.sh" "$UPSTREAM"
fi

rm -rf "$BUILD"
mkdir -p "$BUILD/work/shim" "$BUILD/work/upstream"
# Upstream files are read-only: only copies are assembled.  The assertion
# macros are included from hw/ip/prim/rtl (their relative names are pinned).
# Yosys records the FLAT relative name `upstream/<file>` in every cell's
# `src` attribute; keep that layout exactly (the G0 probe used it).
cp "$UPSTREAM/hw/ip/prim/rtl/"*.sv "$UPSTREAM/hw/ip/prim/rtl/"*.svh \
  "$BUILD/work/upstream/"
cp "$HERE/shim/prim_util_pkg.sv" "$BUILD/work/shim/"
cp "$HERE/shim/prim-fifo-async/prim_flop_2sync.sv" "$BUILD/work/shim/"

mkdir -p "$(dirname "$OUT")"
( cd "$BUILD/work" && "$YOSYS" -q -p "\
read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv \
  shim/prim_flop_2sync.sv upstream/prim_fifo_async.sv; \
chparam -set Depth 4 -set Width 8 -set OutputZeroIfEmpty 0 \
  -set OutputZeroIfInvalid 0 prim_fifo_async; \
hierarchy -top prim_fifo_async; proc; opt_clean; flatten; \
delete t:\$scopeinfo; opt_clean; write_json $OUT" )

ACTUAL_SHA256="$(sha256sum "$OUT" | cut -d' ' -f1)"
if [ "$ACTUAL_SHA256" != "$EXPECTED_SHA256" ]; then
  echo "build-prim-fifo-async.sh: JSON sha256 mismatch" >&2
  echo "  expected $EXPECTED_SHA256" >&2
  echo "  actual   $ACTUAL_SHA256" >&2
  exit 1
fi
CELLS="$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["modules"]["prim_fifo_async"]["cells"]))' "$OUT")"
[ "$CELLS" = 59 ] || { echo "cell count $CELLS != 59" >&2; exit 1; }

echo "reproduced $OUT"
echo "  sha256 $ACTUAL_SHA256"
echo "  cells  $CELLS"
echo "  yosys  $VERSION"

if [ "${1:-}" = "--update" ]; then
  cp "$OUT" "$REFERENCE"
  echo "updated $REFERENCE"
fi
