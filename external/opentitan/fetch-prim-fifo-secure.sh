#!/usr/bin/env bash
# Fetch the added pinned OpenTitan files for the prim_fifo_sync Secure=1 link.
#
#   ./fetch-prim-fifo-secure.sh [DEST]
#
# The default destination is external/opentitan/upstream (git-ignored, shared
# with the prim_fifo_sync and prim_fifo_async closures).  Every file is checked
# against the sha256 in sources-prim-fifo-secure.json before it is kept.  The
# base Secure=0 closure is fetched by fetch.sh from sources.json; this script
# only adds the three upstream files reached when Secure=1.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
DEST="${1:-$HERE/upstream}"
SOURCES="$HERE/sources-prim-fifo-secure.json"

COMMIT="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["commit"])' "$SOURCES")"
BASE="https://raw.githubusercontent.com/lowRISC/opentitan/$COMMIT"

python3 - "$SOURCES" <<'PY' > "$HERE/upstream-fifo-secure.files"
import json, sys
j = json.load(open(sys.argv[1]))
for f in j["files"]:
    print(f["path"] + "\t" + f["sha256"])
PY

mkdir -p "$DEST"
while IFS=$'\t' read -r path expected; do
  [ -n "$path" ] || continue
  dest="$DEST/$path"
  if [ -f "$dest" ] && [ "$(sha256sum "$dest" | cut -d' ' -f1)" = "$expected" ]; then
    echo "cached $path"
    continue
  fi
  mkdir -p "$DEST/$(dirname "$path")"
  tmp="$dest.tmp"
  echo "fetch $path"
  curl -fsSL "$BASE/$path" -o "$tmp"
  actual="$(sha256sum "$tmp" | cut -d' ' -f1)"
  if [ "$actual" != "$expected" ]; then
    echo "fetch-prim-fifo-secure.sh: sha256 mismatch for $path" >&2
    echo "  expected $expected" >&2
    echo "  actual   $actual" >&2
    rm -f "$tmp"
    exit 1
  fi
  mv "$tmp" "$dest"
done < "$HERE/upstream-fifo-secure.files"
rm -f "$HERE/upstream-fifo-secure.files"

echo "fetched added OpenTitan $COMMIT files into $DEST"
