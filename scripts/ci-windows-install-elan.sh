#!/usr/bin/env bash
# Install elan and the pinned Lean toolchain into `$ELAN_HOME` on a Windows CI
# cache miss, then prune IDE/LSP-only files (`src/` and `lib/lean/**/*.ilean`)
# before `actions/cache/save` archives the toolchain.
set -euo pipefail

if [ -z "${ELAN_HOME:-}" ]; then
  echo "::error::ELAN_HOME must be set before running scripts/ci-windows-install-elan.sh."
  exit 1
fi

elan_posix=$(cygpath -u "$ELAN_HOME")
mkdir -p "$elan_posix"

curl -sSfL --retry 3 --retry-delay 2 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
  sh -s -- -y --default-toolchain none --no-modify-path
rm -f elan-init elan-init.exe

"$ELAN_HOME/bin/lean" --version
"$ELAN_HOME/bin/lake" --version

# Prune IDE/LSP-only files (`src/` and `lib/lean/**/*.ilean`) and temporary
# elan download directories so Windows cache extraction restores ~5,200 fewer
# files per job. Keep `.olean.server` because Lean loads it whenever
# `.olean.private` is present (`Lean.ImportArtifacts.oleanParts`).
rm -rf "$elan_posix/tmp"
shopt -s nullglob
for tc_dir in "$elan_posix"/toolchains/*; do
  if [ -d "$tc_dir" ]; then
    rm -rf "$tc_dir/src"
    if [ -d "$tc_dir/lib/lean" ]; then
      find "$tc_dir/lib/lean" -type f -name '*.ilean' -delete
    fi
  fi
done
