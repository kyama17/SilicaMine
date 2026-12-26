#!/usr/bin/env bash
# Rebuild the checked-in 140-cell OpenTitan prim_fifo_sync Secure=1 JSON image.
#
#   YOSYS=/path/to/yosys-0.71 ./build-prim-fifo-secure.sh
#   ./build-prim-fifo-secure.sh --update     # also replace the reference JSON
#
# The Yosys version, the relative directory names `shim/` and `upstream/` and
# the read order are part of the byte-level pin (Yosys records them in every
# cell's `src` attribute).  Existing Secure=0 / arbiter / async images are
# untouched.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd -- "$HERE/../.." && pwd)"
REFERENCE="$ROOT/research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json"
EXPECTED_SHA256="83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20"
UPSTREAM="$HERE/upstream"
BUILD="$HERE/build/secure"
OUT="${OUT:-$BUILD/prim_fifo_secure_d2_w8.json}"

YOSYS="${YOSYS:-$(command -v yosys || true)}"
if [ -z "$YOSYS" ] || [ ! -x "$YOSYS" ]; then
  echo "build-prim-fifo-secure.sh: set YOSYS to a Yosys 0.71+ binary" >&2
  exit 2
fi
VERSION="$("$YOSYS" -V | head -n1)"
case "$VERSION" in
  *"Yosys 0.71"*) ;;
  *)
    echo "build-prim-fifo-secure.sh: this image is pinned to Yosys 0.71; got:" >&2
    echo "  $VERSION" >&2
    echo "  (set ALLOW_ANY_YOSYS=1 only for diagnostics, not to re-pin)" >&2
    [ "${ALLOW_ANY_YOSYS:-0}" = "1" ] || exit 2
    ;;
esac

if [ ! -f "$UPSTREAM/hw/ip/prim/rtl/prim_fifo_sync.sv" ]; then
  "$HERE/fetch.sh" "$UPSTREAM"
fi
if [ ! -f "$UPSTREAM/hw/ip/prim/rtl/prim_count.sv" ] ||
   [ ! -f "$UPSTREAM/hw/ip/prim/rtl/prim_count_pkg.sv" ] ||
   [ ! -f "$UPSTREAM/hw/ip/prim_generic/rtl/prim_generic_flop.sv" ]; then
  "$HERE/fetch-prim-fifo-secure.sh" "$UPSTREAM"
fi

rm -rf "$BUILD"
mkdir -p "$BUILD/work/upstream" "$BUILD/work/shim" "$BUILD/upstream"
cp -a "$UPSTREAM/." "$BUILD/upstream/"
patch -p1 -d "$BUILD/upstream" < "$HERE/patches/prim_fifo_sync.patch"

RTL="$BUILD/upstream/hw/ip/prim/rtl"
# The G0 probe layout: patched top at the working-directory root, all other
# upstream RTL/macro files flat under upstream/, and the four shim files under
# shim/.  Yosys records these relative names in each cell's `src` attribute.
cp "$RTL"/*.sv "$RTL"/*.svh "$BUILD/work/upstream/" 2>/dev/null || true
cp "$BUILD/upstream/hw/ip/prim_generic/rtl/prim_generic_flop.sv" \
  "$BUILD/work/upstream/prim_generic_flop.sv"
cp "$RTL/prim_fifo_sync.sv" "$BUILD/work/prim_fifo_sync.sv"
cp "$HERE/shim/prim_util_pkg.sv" "$BUILD/work/shim/prim_util_pkg.sv"
cp "$HERE/shim/prim-fifo-secure/prim_count_pkg.sv" \
  "$HERE/shim/prim-fifo-secure/prim_flop.sv" \
  "$HERE/shim/prim-fifo-secure/prim_count.sv" \
  "$BUILD/work/shim/"

mkdir -p "$(dirname "$OUT")"
( cd "$BUILD/work" && "$YOSYS" -q -p "\
read_verilog -sv -I upstream -I shim \
  shim/prim_util_pkg.sv shim/prim_count_pkg.sv shim/prim_flop.sv \
  shim/prim_count.sv upstream/prim_fifo_sync_cnt.sv prim_fifo_sync.sv; \
chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
  -set Secure 1 -set NeverClears 0 prim_fifo_sync; \
hierarchy -top prim_fifo_sync; proc; opt_clean; flatten; \
delete t:\$scopeinfo; opt_clean; write_json $OUT" )

ACTUAL_SHA256="$(sha256sum "$OUT" | cut -d' ' -f1)"
if [ "$ACTUAL_SHA256" != "$EXPECTED_SHA256" ]; then
  echo "build-prim-fifo-secure.sh: JSON sha256 mismatch" >&2
  echo "  expected $EXPECTED_SHA256" >&2
  echo "  actual   $ACTUAL_SHA256" >&2
  exit 1
fi
CELLS="$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["modules"]["prim_fifo_sync"]["cells"]))' "$OUT")"
[ "$CELLS" = 140 ] || { echo "cell count $CELLS != 140" >&2; exit 1; }

echo "reproduced $OUT"
echo "  sha256 $ACTUAL_SHA256"
echo "  cells  $CELLS"
echo "  yosys  $VERSION"

if [ "${1:-}" = "--update" ]; then
  cp "$OUT" "$REFERENCE"
  echo "updated $REFERENCE"
fi
