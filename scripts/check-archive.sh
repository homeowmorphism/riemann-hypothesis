#!/usr/bin/env bash
# Compare this checkout with the archive published at alpo.ge on 2026-11-20.
#
#   scripts/check-archive.sh               download the 14 parts and compare
#   scripts/check-archive.sh lean.tar.gz   compare with a copy you already have
#
# The parts come from the Wayback Machine's captures of alpo.ge, which stay as they are even if
# the site changes. If the captures do not supply the archive, the parts come from alpo.ge.
# Set RH_ARCHIVE_URL to download from one place only, such as RH_ARCHIVE_URL=https://alpo.ge.
set -euo pipefail
# Use the C locale, so that sort orders names by byte and diff prints its messages in English.
# The checks below compare both with fixed strings.
export LC_ALL=C

SHA256=9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc
# When the Wayback Machine captured each part, part01 first.
CAPTURED=(20261120142003 20261120153908 20261120154123 20261120154256 20261120154552
          20261120154647 20261120154740 20261120154744 20261123144437 20261121194229
          20261120155008 20261120155011 20261120155155 20261120142002)
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
T="$(mktemp -d)"
trap 'rm -rf -- "$T"' EXIT

fail() { echo "DIFFERENT: $*" >&2; exit 1; }

sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1
}

# download SOURCE: fetch the 14 parts from SOURCE and join them into $T/lean.tar.gz.
# SOURCE is a base URL, or "wayback" for the pinned captures.
download() {
  local i url
  echo "Downloading 14 parts from ${1/#wayback/the Wayback Machine} ..."
  for i in $(seq -w 1 14); do
    if [[ "$1" == wayback ]]; then
      # id_ asks the Wayback Machine for the bytes exactly as it captured them.
      url="https://web.archive.org/web/${CAPTURED[10#$i - 1]}id_/https://alpo.ge/lean.tar.gz.part$i"
    else
      url="$1/lean.tar.gz.part$i"
    fi
    curl -fsSL --retry 3 --connect-timeout 30 -o "$T/part$i" "$url" ||
      { echo "Could not download $url" >&2; return 1; }
  done
  cat "$T"/part* > "$T/lean.tar.gz"
}

if [[ "$#" == 1 ]]; then
  archive="$1"
else
  archive="$T/lean.tar.gz"
  if [[ -n "${RH_ARCHIVE_URL:-}" ]]; then
    download "$RH_ARCHIVE_URL" || exit 1
  elif ! download wayback || [[ "$(sha256 "$archive")" != "$SHA256" ]]; then
    echo "The Wayback Machine did not supply the pinned archive. Trying alpo.ge." >&2
    download https://alpo.ge || exit 1
  fi
fi

# alpo.ge answers 200 for any path, so the checksum is the only test of a download.
sum="$(sha256 "$archive")"
[[ "$sum" == "$SHA256" ]] || fail "the archive's sha256 is $sum, expected $SHA256"

mkdir "$T/x"
tar xzf "$archive" -C "$T/x"

# The archive holds one folder, lean/, with the source and three configuration files.
[[ "$(ls -A "$T/x")" == lean ]] || fail "the archive has more than the lean/ folder"
[[ "$(ls -A "$T/x/lean" | sort | tr '\n' ' ')" == "lake-manifest.json lakefile.toml lean-toolchain src " ]] ||
  fail "lean/ in the archive has unexpected entries"

# src/ differs only by the added Challenge.lean.
d="$(diff -r "$T/x/lean/src" src || true)"
[[ "$d" == "Only in src: Challenge.lean" ]] || { echo "$d" | head -20 >&2; fail "src/ differs from the archive"; }
cmp "$T/x/lean/lean-toolchain" lean-toolchain || fail "lean-toolchain differs"
cmp "$T/x/lean/lake-manifest.json" lake-manifest.json || fail "lake-manifest.json differs"

# lakefile.toml is the original, byte for byte, after a three-line prefix and before a marked block.
printf '# Cache infrastructure; the original submission starts below this block.\nplatformIndependent = true\n\n' > "$T/prefix"
head -n 3 lakefile.toml | cmp - "$T/prefix" || fail "lakefile.toml does not start with the three added lines"
tail -n +4 lakefile.toml > "$T/rest"
n=$(( $(wc -c < "$T/x/lean/lakefile.toml") ))
head -c "$n" "$T/rest" | cmp - "$T/x/lean/lakefile.toml" || fail "lakefile.toml does not contain the original"
tail -c +"$((n + 1))" "$T/rest" | head -n 1 | grep -q '^# --- Everything below this line was added' ||
  fail "lakefile.toml has unmarked text after the original"

echo "Identical: $(find "$T/x/lean" -type f | wc -l | tr -d ' ') files, archive sha256 $SHA256."
