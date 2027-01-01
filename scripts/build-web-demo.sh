#!/usr/bin/env bash
# Build the client-side WebAssembly bundle (`web/wasm/mtg-demo.js` +
# `web/wasm/mtg-demo.wasm`) from the real Lean 4 `Mtg.Engine` + `MtgDemoCore` +
# `MtgDemoWeb` sources, and optionally export `web/data/*.json`.
#
# Prerequisites:
#   - `elan` / `lake` (matching `lean-toolchain`)
#   - Emscripten SDK (`emcc`, `em++`, `emar`) on PATH or in `~/.emsdk`
#   - `python3`, `git`
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v emcc >/dev/null 2>&1 && [ -f "$HOME/.emsdk/emsdk_env.sh" ]; then
  # shellcheck disable=SC1091
  source "$HOME/.emsdk/emsdk_env.sh" >/dev/null 2>&1
fi

for tool in lake emcc em++ emar python3 git; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "Error: required tool '$tool' not found on PATH." >&2
    exit 1
  fi
done

EXPORT_DATA=0
WASM_ONLY=0
OPT_LEVEL="${WASM_OPT_LEVEL:--O1}"
JOBS="${WASM_JOBS:-$(nproc 2>/dev/null || echo 4)}"

for arg in "$@"; do
  case "$arg" in
    --export-data) EXPORT_DATA=1 ;;
    --wasm-only) WASM_ONLY=1 ;;
    --release) OPT_LEVEL="-Os" ;;
    --fast) OPT_LEVEL="-O1" ;;
    -h|--help)
      echo "Usage: $0 [--export-data | --wasm-only] [--fast | --release]"
      exit 0
      ;;
    *)
      echo "Unknown argument: $arg" >&2
      exit 1
      ;;
  esac
done

# Extract pinned Lean version (e.g. `v4.36.0`) from `lean-toolchain`.
TOOLCHAIN_RAW="$(tr -d '[:space:]' < "$ROOT_DIR/lean-toolchain")"
LEAN_TAG="${TOOLCHAIN_RAW##*:}"
LEAN_VER="${LEAN_TAG#v}"
IFS='.' read -r VER_MAJOR VER_MINOR VER_PATCH <<< "$LEAN_VER"

CACHE_ROOT="${LEAN_WASM_CACHE_DIR:-$HOME/.cache}"
LEAN_SRC="$CACHE_ROOT/lean4-wasm-src/$LEAN_TAG"
WASM_BUILD="$CACHE_ROOT/lean4-wasm-build/$LEAN_TAG"
MTG_OBJ_DIR="$ROOT_DIR/.lake/build/wasm-obj"

echo "==> Lean toolchain: $TOOLCHAIN_RAW (tag $LEAN_TAG), jobs=$JOBS, opt=$OPT_LEVEL"

# 1. Fetch Lean runtime & stage0 Init/Std/Lean C sources (cached).
if [ ! -d "$LEAN_SRC/src/runtime" ] || [ ! -d "$LEAN_SRC/stage0/stdlib/Init" ] || [ ! -d "$LEAN_SRC/stage0/stdlib/Lean" ]; then
  echo "==> Sparse-fetching Lean $LEAN_TAG runtime and stdlib C sources..."
  mkdir -p "$(dirname "$LEAN_SRC")"
  rm -rf "$LEAN_SRC"
  git clone --depth 1 --branch "$LEAN_TAG" --filter=blob:none --sparse \
    https://github.com/leanprover/lean4.git "$LEAN_SRC"
  git -C "$LEAN_SRC" sparse-checkout set --no-cone \
    /src/runtime/ /src/include/ /src/util/ \
    /stage0/stdlib/Init.c /stage0/stdlib/Init/ \
    /stage0/stdlib/Std.c /stage0/stdlib/Std/ \
    /stage0/stdlib/Lean/
fi

LEAN_COMMIT="$(git -C "$LEAN_SRC" rev-parse HEAD)"

# 2. Generate wasm32 Lean headers & minimal POSIX libuv shim (cached).
mkdir -p "$WASM_BUILD/include/lean" "$WASM_BUILD/obj/rt/uv" "$WASM_BUILD/obj/stdlib"
cp "$LEAN_SRC/src/include/lean/lean.h" \
   "$LEAN_SRC/src/include/lean/lean_gmp.h" \
   "$LEAN_SRC/src/include/lean/lean_libuv.h" \
   "$WASM_BUILD/include/lean/"

cat > "$WASM_BUILD/include/lean/version.h" << EOF
#pragma once
#define LEAN_VERSION_MAJOR ${VER_MAJOR}
#define LEAN_VERSION_MINOR ${VER_MINOR}
#define LEAN_VERSION_PATCH ${VER_PATCH}
#define LEAN_VERSION_IS_RELEASE 1
#define LEAN_SPECIAL_VERSION_DESC ""
#define LEAN_VERSION_STRING "${LEAN_VER}"
#define LEAN_PLATFORM_TARGET "wasm32-unknown-emscripten"
#define LEAN_MANUAL_ROOT "https://lean-lang.org/doc/reference/${LEAN_VER}/"
EOF

cat > "$WASM_BUILD/include/lean/config.h" << 'EOF'
#pragma once
#include <lean/version.h>
#define LEAN_IS_STAGE0 0
EOF

cat > "$WASM_BUILD/include/githash.h" << EOF
#pragma once
#define LEAN_GITHASH "${LEAN_COMMIT}"
EOF

cat > "$WASM_BUILD/include/uv.h" << 'EOF'
#pragma once
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define UV_VERSION_HEX 0x013000

#define UV_E2BIG (-E2BIG)
#define UV_EACCES (-EACCES)
#define UV_EADDRINUSE (-EADDRINUSE)
#define UV_EADDRNOTAVAIL (-EADDRNOTAVAIL)
#define UV_EAFNOSUPPORT (-EAFNOSUPPORT)
#define UV_EAGAIN (-EAGAIN)
#define UV_EBADF (-EBADF)
#define UV_EBUSY (-EBUSY)
#define UV_ECONNABORTED (-ECONNABORTED)
#define UV_ECONNREFUSED (-ECONNREFUSED)
#define UV_ECONNRESET (-ECONNRESET)
#define UV_EDESTADDRREQ (-EDESTADDRREQ)
#define UV_EEXIST (-EEXIST)
#define UV_EFAULT (-EFAULT)
#define UV_EFBIG (-EFBIG)
#define UV_EHOSTUNREACH (-EHOSTUNREACH)
#define UV_EILSEQ (-EILSEQ)
#define UV_EINTR (-EINTR)
#define UV_EINVAL (-EINVAL)
#define UV_EIO (-EIO)
#define UV_EISCONN (-EISCONN)
#define UV_EISDIR (-EISDIR)
#define UV_ELOOP (-ELOOP)
#define UV_EMFILE (-EMFILE)
#define UV_EMLINK (-EMLINK)
#define UV_EMSGSIZE (-EMSGSIZE)
#define UV_ENAMETOOLONG (-ENAMETOOLONG)
#define UV_ENETDOWN (-ENETDOWN)
#define UV_ENETUNREACH (-ENETUNREACH)
#define UV_ENFILE (-ENFILE)
#define UV_ENOBUFS (-ENOBUFS)
#define UV_ENODATA (-ENODATA)
#define UV_ENODEV (-ENODEV)
#define UV_ENOENT (-ENOENT)
#define UV_ENOEXEC (-ENOEXEC)
#define UV_ENOMEM (-ENOMEM)
#define UV_ENOPROTOOPT (-ENOPROTOOPT)
#define UV_ENOSPC (-ENOSPC)
#define UV_ENOSYS (-ENOSYS)
#define UV_ENOTCONN (-ENOTCONN)
#define UV_ENOTDIR (-ENOTDIR)
#define UV_ENOTEMPTY (-ENOTEMPTY)
#define UV_ENOTSOCK (-ENOTSOCK)
#define UV_ENOTSUP (-ENOTSUP)
#define UV_ENOTTY (-ENOTTY)
#define UV_ENXIO (-ENXIO)
#define UV_EPERM (-EPERM)
#define UV_EPIPE (-EPIPE)
#define UV_EPROTO (-EPROTO)
#define UV_EPROTONOSUPPORT (-EPROTONOSUPPORT)
#define UV_EPROTOTYPE (-EPROTOTYPE)
#define UV_ERANGE (-ERANGE)
#define UV_EROFS (-EROFS)
#define UV_ESPIPE (-ESPIPE)
#define UV_ESRCH (-ESRCH)
#define UV_ETIMEDOUT (-ETIMEDOUT)
#define UV_ETXTBSY (-ETXTBSY)
#define UV_EXDEV (-EXDEV)

typedef struct { long tv_sec; long tv_nsec; } uv_timespec_t;
typedef struct {
    uv_timespec_t st_atim;
    uv_timespec_t st_mtim;
    uint64_t st_size;
    uint64_t st_nlink;
    uint64_t st_mode;
} uv_stat_t;
typedef struct {
    int result;
    const char *path;
    uv_stat_t statbuf;
    char path_buf[4096];
} uv_fs_t;

static inline const char *uv_strerror(int err) {
    return strerror(err < 0 ? -err : err);
}
static inline void uv_fs_req_cleanup(uv_fs_t *req) { (void)req; }
static inline int uv_fs_stat(void *loop, uv_fs_t *req, const char *path, void *cb) {
    (void)loop; (void)cb;
    struct stat st;
    if (stat(path, &st) != 0) return -errno;
    req->statbuf.st_atim.tv_sec = st.st_atim.tv_sec;
    req->statbuf.st_atim.tv_nsec = st.st_atim.tv_nsec;
    req->statbuf.st_mtim.tv_sec = st.st_mtim.tv_sec;
    req->statbuf.st_mtim.tv_nsec = st.st_mtim.tv_nsec;
    req->statbuf.st_size = st.st_size;
    req->statbuf.st_nlink = st.st_nlink;
    req->statbuf.st_mode = st.st_mode;
    return 0;
}
static inline int uv_fs_lstat(void *loop, uv_fs_t *req, const char *path, void *cb) {
    (void)loop; (void)cb;
    struct stat st;
    if (lstat(path, &st) != 0) return -errno;
    req->statbuf.st_atim.tv_sec = st.st_atim.tv_sec;
    req->statbuf.st_atim.tv_nsec = st.st_atim.tv_nsec;
    req->statbuf.st_mtim.tv_sec = st.st_mtim.tv_sec;
    req->statbuf.st_mtim.tv_nsec = st.st_mtim.tv_nsec;
    req->statbuf.st_size = st.st_size;
    req->statbuf.st_nlink = st.st_nlink;
    req->statbuf.st_mode = st.st_mode;
    return 0;
}
static inline int uv_fs_link(void *loop, uv_fs_t *req, const char *path, const char *new_path, void *cb) {
    (void)loop; (void)req; (void)cb;
    return link(path, new_path) == 0 ? 0 : -errno;
}
static inline int uv_fs_unlink(void *loop, uv_fs_t *req, const char *path, void *cb) {
    (void)loop; (void)req; (void)cb;
    return unlink(path) == 0 ? 0 : -errno;
}
static inline int uv_fs_mkstemp(void *loop, uv_fs_t *req, const char *tpl, void *cb) {
    (void)loop; (void)cb;
    strncpy(req->path_buf, tpl, sizeof(req->path_buf) - 1);
    req->path_buf[sizeof(req->path_buf) - 1] = '\0';
    int fd = mkstemp(req->path_buf);
    if (fd < 0) return -errno;
    req->result = fd;
    req->path = req->path_buf;
    return 0;
}
static inline int uv_fs_mkdtemp(void *loop, uv_fs_t *req, const char *tpl, void *cb) {
    (void)loop; (void)cb;
    strncpy(req->path_buf, tpl, sizeof(req->path_buf) - 1);
    req->path_buf[sizeof(req->path_buf) - 1] = '\0';
    if (!mkdtemp(req->path_buf)) return -errno;
    req->path = req->path_buf;
    return 0;
}
static inline int uv_os_tmpdir(char *buf, size_t *size) {
    const char *t = "/tmp";
    size_t len = strlen(t);
    if (*size <= len) { *size = len + 1; return UV_ENOBUFS; }
    memcpy(buf, t, len + 1);
    *size = len;
    return 0;
}
EOF

# 3. Build cached libleanrt.a if missing.
if [ ! -f "$WASM_BUILD/libleanrt.a" ]; then
  echo "==> Compiling Lean runtime (libleanrt.a) to wasm32..."
  RUNTIME_SRCS=(
    debug.cpp thread.cpp mpz.cpp utf8.cpp object.cpp apply.cpp exception.cpp
    interrupt.cpp memory.cpp stackinfo.cpp compact.cpp init_module.cpp
    hash.cpp byteslice.cpp platform.cpp alloc.cpp allocprof.cpp sharecommon.cpp
    stack_overflow.cpp process.cpp object_ref.cpp mpn.cpp mutex.cpp
    libuv.cpp uv/net_addr.cpp uv/event_loop.cpp uv/timer.cpp uv/tcp.cpp
    uv/udp.cpp uv/dns.cpp uv/signal.cpp openssl.cpp cadical.cpp
  )
  printf '%s\n' "${RUNTIME_SRCS[@]}" | xargs -P"$JOBS" -I{} bash -c '
    f="$1"
    em++ -O2 -std=c++20 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
      -include mutex \
      -I"'"$WASM_BUILD"'/include" -I"'"$LEAN_SRC"'/src" \
      -Wno-unused-parameter -Wno-unused-variable -Wno-sign-compare \
      -c "'"$LEAN_SRC"'/src/runtime/$f" -o "'"$WASM_BUILD"'/obj/rt/${f%.cpp}.o"
  ' _ {}

  sed -e 's/lean_io_create_tempfile(lean_object \* \/\* w \*\/)/lean_io_create_tempfile(void)/' \
      -e 's/lean_io_create_tempdir(lean_object \* \/\* w \*\/)/lean_io_create_tempdir(void)/' \
      "$LEAN_SRC/src/runtime/io.cpp" > "$WASM_BUILD/io_patched.cpp"
  em++ -O2 -std=c++20 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
    -include mutex -I"$WASM_BUILD/include" -I"$LEAN_SRC/src" \
    -Wno-unused-parameter -Wno-unused-variable -Wno-sign-compare \
    -c "$WASM_BUILD/io_patched.cpp" -o "$WASM_BUILD/obj/rt/io.o"

  sed 's/lean_uv_os_get_group()/lean_uv_os_get_group(uint64_t)/' \
      "$LEAN_SRC/src/runtime/uv/system.cpp" > "$WASM_BUILD/system_patched.cpp"
  em++ -O2 -std=c++20 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
    -include mutex -I"$WASM_BUILD/include" -I"$LEAN_SRC/src" \
    -Wno-unused-parameter -Wno-unused-variable -Wno-sign-compare \
    -c "$WASM_BUILD/system_patched.cpp" -o "$WASM_BUILD/obj/rt/uv/system.o"

  emar rcs "$WASM_BUILD/libleanrt.a" "$WASM_BUILD/obj/rt/"*.o "$WASM_BUILD/obj/rt/uv/"*.o
fi

# 4. Build cached libInitStd.a if missing.
if [ ! -f "$WASM_BUILD/libInitStd.a" ]; then
  echo "==> Compiling Lean Init + Std HashMap/HashSet (libInitStd.a) to wasm32..."
  python3 - "$LEAN_SRC/stage0/stdlib" "$WASM_BUILD/stdlib_c_files.txt" << 'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
out_path = pathlib.Path(sys.argv[2])
c_files = sorted(root.glob("Init/**/*.c")) + [root / "Init.c"]
std_all = sorted(root.glob("Std/**/*.c"))
if (root / "Std.c").exists():
    std_all.append(root / "Std.c")
by_init = {}
for p in std_all:
    rel = p.relative_to(root).with_suffix("")
    by_init["initialize_" + "_".join(rel.parts)] = p
visited = set()
queue = [root / "Std/Data/HashMap.c", root / "Std/Data/HashSet.c"]
init_re = re.compile(r'initialize_(Std_[A-Za-z0-9_]+)\(')
while queue:
    cur = queue.pop()
    if cur in visited or not cur.exists():
        continue
    visited.add(cur)
    text = cur.read_text(errors="ignore")
    for m in init_re.finditer(text):
        sym = "initialize_" + m.group(1)
        if sym in by_init and by_init[sym] not in visited:
            queue.append(by_init[sym])
all_files = c_files + sorted(visited)
out_path.write_text("\n".join(str(p) for p in all_files) + "\n")
print(f"    {len(all_files)} stdlib C files")
PY

  cat "$WASM_BUILD/stdlib_c_files.txt" | xargs -P"$JOBS" -I{} bash -c '
    f="$1"
    rel="${f#'"$LEAN_SRC"'/stage0/stdlib/}"
    out="'"$WASM_BUILD"'/obj/stdlib/${rel%.c}.o"
    mkdir -p "$(dirname "$out")"
    if [ ! -f "$out" ] || [ "$f" -nt "$out" ]; then
      emcc -O1 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
        -I"'"$WASM_BUILD"'/include" \
        -Wno-unused-variable -Wno-unused-but-set-variable -Wno-unused-function \
        -c "$f" -o "$out"
    fi
  ' _ {}

  find "$WASM_BUILD/obj/stdlib" -name '*.o' > "$WASM_BUILD/stdlib_o_files.txt"
  emar rcs "$WASM_BUILD/libInitStd.a" @"$WASM_BUILD/stdlib_o_files.txt"
fi

# 5. Build Lean IR (.c) for MtgDemoWeb and its transitive dependencies.
echo "==> Building Lean IR for MtgDemoWeb..."
bash "$ROOT_DIR/scripts/ci-lake-build.sh" --wfail MtgDemoCore Mtg.Engine.OracleParser MtgDemoWeb

# 6. Collect reachable Mtg .c files starting from Mtg/Demo/Web.c (excluding TextChangeDerive).
mkdir -p "$MTG_OBJ_DIR" "$ROOT_DIR/web/wasm"
python3 - "$ROOT_DIR/.lake/build/ir" "$MTG_OBJ_DIR/mtg_c_files.txt" << 'PY'
import pathlib, re, sys
ir_root = pathlib.Path(sys.argv[1])
out_path = pathlib.Path(sys.argv[2])

by_init = {}
for p in ir_root.rglob("*.c"):
    rel = p.relative_to(ir_root).with_suffix("")
    sym = "initialize_mtg_" + "_".join(rel.parts)
    by_init[sym] = p

seed = ir_root / "Mtg/Demo/Web.c"
if not seed.is_file():
    raise SystemExit(f"Missing generated C file: {seed}")

skip_syms = {"initialize_mtg_Mtg_Engine_Card_TextChangeDerive"}
init_re = re.compile(r'initialize_mtg_([A-Za-z0-9_]+)\(')
visited = set()
queue = [seed]
while queue:
    cur = queue.pop()
    if cur in visited:
        continue
    visited.add(cur)
    text = cur.read_text(errors="ignore")
    for m in init_re.finditer(text):
        sym = "initialize_mtg_" + m.group(1)
        if sym in skip_syms:
            continue
        if sym in by_init and by_init[sym] not in visited:
            queue.append(by_init[sym])

# Ensure Primitives is included (called by TextChangeDerive stub in bridge.c)
prim = ir_root / "Mtg/Engine/Card/Primitives.c"
if prim.is_file():
    visited.add(prim)

ordered = sorted(visited)
out_path.write_text("\n".join(str(p) for p in ordered) + "\n")
print(f"    Collected {len(ordered)} reachable Mtg C files for WASM")
PY

# 7. Compile reachable Mtg .c files incrementally to wasm32 .o files in parallel.
echo "==> Compiling reachable Mtg modules to wasm32 ($OPT_LEVEL, $JOBS jobs)..."
cat "$MTG_OBJ_DIR/mtg_c_files.txt" | xargs -P"$JOBS" -I{} bash -c '
  f="$1"
  rel="${f#'"$ROOT_DIR"'/.lake/build/ir/}"
  out="'"$MTG_OBJ_DIR"'/${rel%.c}.o"
  mkdir -p "$(dirname "$out")"
  if [ ! -f "$out" ] || [ "$f" -nt "$out" ]; then
    emcc '"$OPT_LEVEL"' -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
      -I"'"$WASM_BUILD"'/include" \
      -Wno-unused-variable -Wno-unused-but-set-variable -Wno-unused-function \
      -c "$f" -o "$out"
  fi
' _ {}

# Compile C bridge
emcc "$OPT_LEVEL" -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
  -I"$WASM_BUILD/include" \
  -c "$ROOT_DIR/web/wasm/bridge.c" -o "$MTG_OBJ_DIR/bridge.o"

# Build object list matching the current reachable set
python3 - "$ROOT_DIR/.lake/build/ir" "$MTG_OBJ_DIR/mtg_c_files.txt" "$MTG_OBJ_DIR" "$MTG_OBJ_DIR/mtg_o_files.txt" << 'PY'
import pathlib, sys
ir_root = pathlib.Path(sys.argv[1])
c_list = pathlib.Path(sys.argv[2]).read_text().splitlines()
obj_root = pathlib.Path(sys.argv[3])
out_list = pathlib.Path(sys.argv[4])
objs = []
for line in c_list:
    if not line:
        continue
    rel = pathlib.Path(line).relative_to(ir_root).with_suffix(".o")
    objs.append(str(obj_root / rel))
objs.append(str(obj_root / "bridge.o"))
out_list.write_text("\n".join(objs) + "\n")
PY

# Extract minimal Lean/Std specialization helpers referenced by Mtg IR (without linking libLean)
LLVM_NM="$(dirname "$(command -v emcc)")/../bin/llvm-nm"
if [ ! -x "$LLVM_NM" ]; then
  LLVM_NM="$(command -v llvm-nm || command -v emnm)"
fi
echo "==> Extracting minimal Lean/Std specialized helpers..."
python3 "$ROOT_DIR/scripts/extract-lean-spec-helpers.py" \
  --obj-list "$MTG_OBJ_DIR/mtg_o_files.txt" \
  --archive "$WASM_BUILD/libInitStd.a" \
  --archive "$WASM_BUILD/libleanrt.a" \
  --stdlib-dir "$LEAN_SRC/stage0/stdlib" \
  --nm "$LLVM_NM" \
  --out "$MTG_OBJ_DIR/lean_spec_helpers.c"

emcc "$OPT_LEVEL" -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions \
  -I"$WASM_BUILD/include" \
  -Wno-unused-variable -Wno-unused-but-set-variable -Wno-unused-function \
  -c "$MTG_OBJ_DIR/lean_spec_helpers.c" -o "$MTG_OBJ_DIR/lean_spec_helpers.o"

# 8. Link final browser WebAssembly module (single-threaded, zero SharedArrayBuffer).
echo "==> Linking web/wasm/mtg-demo.js + web/wasm/mtg-demo.wasm..."
em++ "$OPT_LEVEL" -fwasm-exceptions \
  @"$MTG_OBJ_DIR/mtg_o_files.txt" \
  "$MTG_OBJ_DIR/lean_spec_helpers.o" \
  "$WASM_BUILD/libInitStd.a" \
  "$WASM_BUILD/libleanrt.a" \
  -sMODULARIZE=1 \
  -sEXPORT_ES6=1 \
  -sEXPORT_NAME=createMtgDemoModule \
  -sALLOW_MEMORY_GROWTH=1 \
  -sINITIAL_MEMORY=67108864 \
  -sSTACK_SIZE=8388608 \
  -sENVIRONMENT=web,worker,node \
  -sEXPORTED_FUNCTIONS='["_mtg_wasm_init","_mtg_wasm_request","_mtg_wasm_free","_malloc","_free"]' \
  -sEXPORTED_RUNTIME_METHODS='["ccall","cwrap","UTF8ToString","stringToUTF8","lengthBytesUTF8"]' \
  -o "$ROOT_DIR/web/wasm/mtg-demo.js"

ls -lh "$ROOT_DIR/web/wasm/mtg-demo.js" "$ROOT_DIR/web/wasm/mtg-demo.wasm"

# 9. Optionally export built-in decks, full catalog, and example replay scripts.
if [ "$WASM_ONLY" -eq 0 ] && { [ "$EXPORT_DATA" -eq 1 ] || [ ! -f "$ROOT_DIR/web/data/builtin-decks.json" ]; }; then
  echo "==> Exporting built-in decks, full catalog, and replays to web/data/..."
  bash "$ROOT_DIR/scripts/ci-lake-build.sh" --wfail Mtg.Engine.Catalog.Supported Mtg.Demo.WelcomeDecks Mtg.Demo.StandardDecks Mtg.Demo.DeckList
  DYNLIB_EXT="so"
  if [ "$(uname -s)" = "Darwin" ]; then DYNLIB_EXT="dylib"; fi
  DYNLIB_ARGS=()
  for lib in \
    libmtg_Mtg_Engine_CardBase \
    libmtg_Mtg_Engine_CardModel \
    libmtg_Mtg_Engine_CardPrint \
    libmtg_Mtg_Engine_OracleParserCore \
    libmtg_Mtg_Engine_OracleParser \
    libmtg_Mtg_Engine_ManaFlow \
    libmtg_Mtg_Engine_GameData \
    libmtg_Mtg_Engine_GameCore \
    libmtg_Mtg_Engine_GameReplay \
    libmtg_Mtg_Engine_Game \
    libmtg_Mtg_Engine_Agent \
    libmtg_MtgDemoCore; do
    p="$ROOT_DIR/.lake/build/lib/${lib}.${DYNLIB_EXT}"
    if [ -f "$p" ]; then
      DYNLIB_ARGS+=("--load-dynlib=$p")
    fi
  done
  lake env lean "${DYNLIB_ARGS[@]}" --run "$ROOT_DIR/scripts/export-web-data.lean"
  if command -v gzip >/dev/null 2>&1 && [ -f "$ROOT_DIR/web/data/catalog.json" ]; then
    gzip -9 -c "$ROOT_DIR/web/data/catalog.json" > "$ROOT_DIR/web/data/catalog.json.gz"
    ls -lh "$ROOT_DIR/web/data/catalog.json.gz"
  fi
fi

echo "==> Done! Serve the web/ directory with any static HTTP server, e.g.:"
echo "    python3 -m http.server --directory web 8080"
