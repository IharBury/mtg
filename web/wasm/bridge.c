#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <lean/lean.h>
#include <emscripten.h>

extern void lean_initialize_runtime_module(void);
extern lean_object* initialize_mtg_Mtg_Engine_Card_Primitives(uint8_t builtin);
extern lean_object* initialize_mtg_Mtg_Demo_Web(uint8_t builtin);
extern const lean_object* lp_mtg_Mtg_Demo_Web_initSession;
extern lean_object* lp_mtg_Mtg_Demo_Web_handleRequest(lean_object* st, lean_object* req);

/*
 * Modules that transitively import `Lean` (via compile-time deriving handlers)
 * emit a call to `lean_initialize()`. In our standalone WASM runtime we do not
 * link `libLean`, so `lean_initialize()` delegates directly to the idempotent
 * runtime initializer.
 */
void lean_initialize(void) {
    lean_initialize_runtime_module();
}

/*
 * `Mtg.Engine.Card.TextChangeDerive` is a compile-time `deriving HasTextChange`
 * elaborator hook that is never invoked at runtime. Replacing its module
 * initializer with this stub keeps the WebAssembly runtime completely free of
 * `libLean` / `libleancpp` while preserving initialization of `Primitives`.
 */
LEAN_EXPORT lean_object* initialize_mtg_Mtg_Engine_Card_TextChangeDerive(uint8_t builtin) {
    return initialize_mtg_Mtg_Engine_Card_Primitives(builtin);
}

static int g_initialized = 0;
static lean_object* g_session = NULL;

EMSCRIPTEN_KEEPALIVE
int mtg_wasm_init(void) {
    if (g_initialized) {
        return 0;
    }
    lean_initialize_runtime_module();
    lean_object* res = initialize_mtg_Mtg_Demo_Web(1);
    if (lean_io_result_is_error(res)) {
        lean_io_result_show_error(res);
        lean_dec_ref(res);
        return 1;
    }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();

    g_session = (lean_object*)lp_mtg_Mtg_Demo_Web_initSession;
    lean_inc(g_session);
    g_initialized = 1;
    return 0;
}

EMSCRIPTEN_KEEPALIVE
char* mtg_wasm_request(const char* req_utf8) {
    if (!g_initialized) {
        if (mtg_wasm_init() != 0) {
            const char* err = "{\"ok\":false,\"error\":\"Failed to initialize Lean WASM runtime\"}";
            char* buf = (char*)malloc(strlen(err) + 1);
            if (buf) strcpy(buf, err);
            return buf;
        }
    }
    lean_object* req_obj = lean_mk_string(req_utf8 ? req_utf8 : "{}");
    lean_object* pair = lp_mtg_Mtg_Demo_Web_handleRequest(g_session, req_obj);
    lean_object* next_session = lean_ctor_get(pair, 0);
    lean_object* resp_obj = lean_ctor_get(pair, 1);
    lean_inc(next_session);
    g_session = next_session;

    const char* cstr = lean_string_cstr(resp_obj);
    size_t len = lean_string_size(resp_obj); /* includes trailing NUL */
    char* out = (char*)malloc(len > 0 ? len : 1);
    if (out) {
        if (len > 0) {
            memcpy(out, cstr, len);
        } else {
            out[0] = '\0';
        }
    }
    lean_dec(pair);
    return out;
}

EMSCRIPTEN_KEEPALIVE
void mtg_wasm_free(void* ptr) {
    free(ptr);
}
