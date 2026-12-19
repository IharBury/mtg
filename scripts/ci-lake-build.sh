#!/usr/bin/env bash
# Build with Lake and fail if Lean reports a runtime panic.
#
# A panic during elaboration (for example `panic!` inside a `#guard` in
# `Mtg.Engine.Tests.Events`) is captured as an information diagnostic:
# `info: <file>:<line>:<col>: PANIC at ...`. Information diagnostics do not
# fail `lake build`, and Lake reprints them when it replays a cached module.
# `LEAN_ABORT_ON_PANIC` makes a fresh panic abort the compiler. The log scan
# also rejects a panic that was only replayed from cache.
set -euo pipefail

# Reject any `extern` or `export` attribute under `Mtg/`, covering `@[...]`
# and `attribute [...]` (including `local`/`scoped`, same-line after comments
# or code, multi-line lists, and guillemet-escaped names) while ignoring
# `--` line comments, nested `/- ... -/` block/doc comments, and string/char
# literals.
extern_candidates=()
while IFS= read -r f; do
  extern_candidates+=("$f")
done < <(LC_ALL=C grep -rlE --include='*.lean' '(^|[^[:alnum:]_])(extern|export)([^[:alnum:]_]|$)' Mtg || true)

if [ ${#extern_candidates[@]} -gt 0 ]; then
  extern_hits=$(LC_ALL=C awk '
    FNR == 1 {
      block_depth = 0
      in_str = 0
      in_attr = 0
      attr_depth = 0
      expect_attr_bracket = 0
      expect_attr_name = 0
    }
    {
      line = $0
      n = length(line)
      i = 1
      while (i <= n) {
        c = substr(line, i, 1)
        c2 = (i < n) ? substr(line, i, 2) : ""

        if (block_depth > 0) {
          if (c2 == "/-") { block_depth++; i += 2; continue }
          if (c2 == "-/") { block_depth--; i += 2; continue }
          i++; continue
        }

        if (in_str) {
          if (c == "\\") { i += 2; continue }
          if (c == "\"") { in_str = 0 }
          i++; continue
        }

        if (c2 == "--") { break }
        if (c2 == "/-") { block_depth++; i += 2; continue }
        if (c == "\"") {
          in_str = 1
          expect_attr_bracket = 0
          i++; continue
        }
        if (c == "\047") {
          if (i + 1 <= n && substr(line, i + 1, 1) == "\\") {
            if (i + 3 <= n && substr(line, i + 3, 1) == "\047") { i += 4; continue }
          } else if (i + 2 <= n && substr(line, i + 2, 1) == "\047") {
            i += 3; continue
          }
          i++; continue
        }

        if (c ~ /[ \t\r]/) { i++; continue }

        if (in_attr) {
          if (c == "[") { attr_depth++; i++; continue }
          if (c == "]") {
            attr_depth--
            if (attr_depth <= 0) {
              in_attr = 0
              attr_depth = 0
              expect_attr_name = 0
            }
            i++; continue
          }
          if (attr_depth == 1 && c == ",") { expect_attr_name = 1; i++; continue }
          if (attr_depth == 1 && expect_attr_name && c == "-") { i++; continue }
          if (c ~ /[A-Za-z_]/) {
            j = i
            while (j <= n && substr(line, j, 1) ~ /[A-Za-z0-9_?!\047]/) j++
            tok = substr(line, i, j - i)
            if (attr_depth == 1 && expect_attr_name) {
              if (tok == "extern" || tok == "export") {
                printf "%s:%d:%s\n", FILENAME, FNR, line
                expect_attr_name = 0
              } else if (tok != "local" && tok != "scoped") {
                expect_attr_name = 0
              }
            }
            i = j; continue
          }
          if (attr_depth == 1 && expect_attr_name) {
            if (c == "\302" && i + 1 <= n && (substr(line, i + 1, 1) == "\253" || substr(line, i + 1, 1) == "\273")) {
              i += 2; continue
            }
            expect_attr_name = 0
          }
          i++; continue
        }

        if (c2 == "@[") {
          in_attr = 1
          attr_depth = 1
          expect_attr_name = 1
          expect_attr_bracket = 0
          i += 2; continue
        }

        if (expect_attr_bracket && c == "[") {
          in_attr = 1
          attr_depth = 1
          expect_attr_name = 1
          expect_attr_bracket = 0
          i++; continue
        }

        if (c ~ /[A-Za-z_]/) {
          j = i
          while (j <= n && substr(line, j, 1) ~ /[A-Za-z0-9_?!\047]/) j++
          tok = substr(line, i, j - i)
          expect_attr_bracket = (tok == "attribute") ? 1 : 0
          i = j; continue
        }

        expect_attr_bracket = 0
        i++
      }
    }
  ' "${extern_candidates[@]}")
  if [ -n "$extern_hits" ]; then
    echo "::error::Found forbidden extern/export attribute(s) under Mtg/. Cross-module extern/export forward hooks break precompiled Windows PE/COFF DLL linking; see AGENTS.md."
    echo "$extern_hits"
    exit 1
  fi
fi

# Verify Lean soundness guards (no bare `axiom`/`admit` or warning-suppression
# options) and Windows-safe Lake shared-library (dynlib/plugin) load order
# before building. Probe `python3` then `python` with stdlib `tomllib` so
# Windows Git Bash skips any Microsoft Store `python3` alias stub.
python_bin=""
if [ -n "${PYTHON_BIN:-}" ] && command -v "$PYTHON_BIN" >/dev/null 2>&1 && "$PYTHON_BIN" -c 'import tomllib' >/dev/null 2>&1; then
  python_bin="$PYTHON_BIN"
else
  for cand in python3 python; do
    if command -v "$cand" >/dev/null 2>&1 && "$cand" -c 'import tomllib' >/dev/null 2>&1; then
      python_bin="$cand"
      break
    fi
  done
fi
if [ -z "$python_bin" ]; then
  echo "::error::Python 3.11+ (with stdlib tomllib) is required to run scripts/check-lean-soundness.py and scripts/check-lake-dynlib-order.py."
  exit 1
fi
"$python_bin" scripts/check-lean-soundness.py
"$python_bin" scripts/check-lake-dynlib-order.py

export LEAN_ABORT_ON_PANIC=1
# The panic line already names the declaration, file, and message.
export LEAN_BACKTRACE="${LEAN_BACKTRACE:-0}"

log=$(mktemp)
trap 'rm -f "$log" "$log.hits"' EXIT

set +e
lake build "$@" 2>&1 | tee "$log"
status=${PIPESTATUS[0]}
set -e

if grep -n 'PANIC at ' "$log" >"$log.hits"; then
  echo "::error::Lean reported a runtime panic. These are information diagnostics, so lake build would otherwise succeed."
  echo "Runtime panic:"
  cat "$log.hits"
  exit 1
fi

exit "$status"
