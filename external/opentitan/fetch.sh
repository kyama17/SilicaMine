#!/usr/bin/env bash
# Fetch the pinned OpenTitan file closure for the prim_fifo_sync link.
#
#   ./fetch.sh [DEST]
#
# The default destination is external/opentitan/upstream (git-ignored).  Every
# file is checked against the sha256 recorded in sources.json before it is
# kept.  The upstream tree is never patched here; build.sh copies it to
# external/opentitan/build and applies the checked-in patch there.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
DEST="${1:-$HERE/upstream}"
SOURCES="$HERE/sources.json"

if ! command -v python3 >/dev/null 2>&1; then
  echo "fetch.sh: python3 is required to read sources.json" >&2
  exit 2
fi
if ! command -v curl >/dev/null 2>&1; then
  echo "fetch.sh: curl is required" >&2
  exit 2
fi

COMMIT="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["commit"])' "$SOURCES")"
BASE="https://raw.githubusercontent.com/lowRISC/opentitan/$COMMIT"

# path<TAB>sha256
python3 - "$SOURCES" <<'PY' > "$DEST.files"
import json, sys
j = json.load(open(sys.argv[1]))
for f in j["files"]:
    print(f["path"] + "\t" + f["sha256"])
print("LICENSE\t" + j["license_sha256"])
PY

mkdir -p "$DEST"
while IFS=$'\t' read -r path expected; do
  [ -n "$path" ] || continue
  mkdir -p "$DEST/$(dirname "$path")"
  tmp="$DEST/$path.tmp"
  echo "fetch $path"
  curl -fsSL "$BASE/$path" -o "$tmp"
  actual="$(sha256sum "$tmp" | cut -d' ' -f1)"
  if [ "$actual" != "$expected" ]; then
    echo "fetch.sh: sha256 mismatch for $path" >&2
    echo "  expected $expected" >&2
    echo "  actual   $actual" >&2
    rm -f "$tmp"
    exit 1
  fi
  mv "$tmp" "$DEST/$path"
done < "$DEST.files"
rm -f "$DEST.files"

echo "fetched OpenTitan $COMMIT into $DEST"
