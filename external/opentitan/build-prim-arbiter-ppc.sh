#!/usr/bin/env bash
# Rebuild the checked-in 18-cell OpenTitan prim_arbiter_ppc JSON image.
#
#   YOSYS=/path/to/yosys-0.71 ./build-prim-arbiter-ppc.sh
#   ./build-prim-arbiter-ppc.sh --update     # also replace the reference JSON
#
# The Yosys version, the shim directory name `shimA/` and the read order are
# part of the byte-level pin.  The pre-existing 0.33 images are untouched.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd -- "$HERE/../.." && pwd)"
REFERENCE="$ROOT/research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json"
EXPECTED_SHA256="ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
UPSTREAM="$HERE/upstream"
BUILD="$HERE/build/arbiter"
OUT="${OUT:-$BUILD/prim_arbiter_ppc_n4_edp0.json}"

YOSYS="${YOSYS:-$(command -v yosys || true)}"
if [ -z "$YOSYS" ] || [ ! -x "$YOSYS" ]; then
  echo "build-prim-arbiter-ppc.sh: set YOSYS to a Yosys 0.71+ binary" >&2
  exit 2
fi
VERSION="$("$YOSYS" -V | head -n1)"
case "$VERSION" in
  *"Yosys 0.71"*) ;;
  *)
    echo "build-prim-arbiter-ppc.sh: this image is pinned to Yosys 0.71; got:" >&2
    echo "  $VERSION" >&2
    echo "  (use YOSYS=... or set ALLOW_ANY_YOSYS=1 to override)" >&2
    [ "${ALLOW_ANY_YOSYS:-0}" = "1" ] || exit 2
    ;;
esac

if [ ! -f "$UPSTREAM/hw/ip/prim/rtl/prim_arbiter_ppc.sv" ]; then
  "$HERE/fetch-prim-arbiter-ppc.sh" "$UPSTREAM"
fi

rm -rf "$BUILD"
mkdir -p "$BUILD/upstream/hw/ip/prim/rtl" "$BUILD/work/hw/ip/prim/rtl" "$BUILD/work/shimA"
cp -a "$UPSTREAM/hw/ip/prim/rtl/." "$BUILD/upstream/hw/ip/prim/rtl/"
patch -p1 -d "$BUILD/upstream" < "$HERE/patches/prim_arbiter_ppc.patch"

# The patched top file, the unmodified leading-one file and the vbits shim sit
# FLAT under shimA/; the assertion macros are in hw/ip/prim/rtl.  Yosys records
# these relative names in every cell's `src` attribute, so the layout is part
# of the byte pin (renaming shimA/ changes the JSON SHA).
cp "$BUILD/upstream/hw/ip/prim/rtl/prim_arbiter_ppc.sv" "$BUILD/work/shimA/prim_arbiter_ppc.sv"
cp "$HERE/shim/prim-arbiter-ppc/prim_util_pkg.sv" "$BUILD/work/shimA/prim_util_pkg.sv"
cp "$HERE/shim/prim-arbiter-ppc/prim_leading_one_ppc.sv" "$BUILD/work/shimA/prim_leading_one_ppc.sv"
cp "$BUILD/upstream/hw/ip/prim/rtl/prim_assert.sv" "$BUILD/work/hw/ip/prim/rtl/prim_assert.sv"
cp "$BUILD/upstream/hw/ip/prim/rtl/prim_flop_macros.sv" "$BUILD/work/hw/ip/prim/rtl/prim_flop_macros.sv"
cp "$BUILD/upstream/hw/ip/prim/rtl/"*.svh "$BUILD/work/hw/ip/prim/rtl/"

mkdir -p "$(dirname "$OUT")"
( cd "$BUILD/work" && "$YOSYS" -q -p "\
read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv \
  shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; \
chparam -set N 4 -set EnDataPort 0 prim_arbiter_ppc; \
hierarchy -top prim_arbiter_ppc; \
proc; opt_clean; flatten; delete t:\$scopeinfo; opt_clean; \
write_json $OUT" )

ACTUAL_SHA256="$(sha256sum "$OUT" | cut -d' ' -f1)"
if [ "$ACTUAL_SHA256" != "$EXPECTED_SHA256" ]; then
  echo "build-prim-arbiter-ppc.sh: JSON sha256 mismatch" >&2
  echo "  expected $EXPECTED_SHA256" >&2
  echo "  actual   $ACTUAL_SHA256" >&2
  exit 1
fi

echo "reproduced $OUT"
echo "  sha256 $ACTUAL_SHA256"
echo "  yosys  $VERSION"

if [ "${1:-}" = "--update" ]; then
  cp "$OUT" "$REFERENCE"
  echo "updated $REFERENCE"
fi
