// Dedicated Web Worker hosting the compiled Lean 4 Mtg.Engine WebAssembly module.
// Runs 100% client-side with zero network calls after fetching mtg-demo.wasm.

import createMtgDemoModule from "./wasm/mtg-demo.js";

let wasmModule = null;
let readyPromise = null;

function callRequest(reqJson) {
  const byteLen = wasmModule.lengthBytesUTF8(reqJson) + 1;
  const reqPtr = wasmModule._malloc(byteLen);
  if (!reqPtr) {
    throw new Error("WASM out of memory allocating request buffer");
  }
  let respPtr = 0;
  try {
    wasmModule.stringToUTF8(reqJson, reqPtr, byteLen);
    respPtr = wasmModule._mtg_wasm_request(reqPtr);
    if (!respPtr) {
      throw new Error("WASM returned null response pointer");
    }
    return wasmModule.UTF8ToString(respPtr);
  } finally {
    wasmModule._free(reqPtr);
    if (respPtr) wasmModule._mtg_wasm_free(respPtr);
  }
}

async function initEngine() {
  if (readyPromise) return readyPromise;
  readyPromise = (async () => {
    self.postMessage({ type: "progress", percent: 25, status: "Loading Lean 4 WebAssembly engine…" });
    wasmModule = await createMtgDemoModule({
      locateFile: (path) => new URL(`./wasm/${path}`, import.meta.url).href,
      print: (txt) => self.postMessage({ type: "stdout", text: txt }),
      printErr: (txt) => self.postMessage({ type: "stderr", text: txt }),
    });
    self.postMessage({ type: "progress", percent: 75, status: "Initializing Mtg.Engine rules runtime…" });
    const rc = wasmModule._mtg_wasm_init();
    if (rc !== 0) {
      throw new Error(`mtg_wasm_init failed with exit code ${rc}`);
    }
    self.postMessage({ type: "progress", percent: 100, status: "Engine ready." });
    const infoStr = callRequest(JSON.stringify({ type: "info" }));
    return JSON.parse(infoStr);
  })();
  return readyPromise;
}

self.onmessage = async (event) => {
  const { id, action, payload } = event.data || {};
  try {
    if (action === "init") {
      const info = await initEngine();
      self.postMessage({ id, ok: true, data: info });
      return;
    }
    await initEngine();
    const t0 = performance.now();
    const respStr = callRequest(JSON.stringify(payload));
    const elapsedMs = Math.round((performance.now() - t0) * 10) / 10;
    const data = JSON.parse(respStr);
    self.postMessage({ id, ok: true, data, elapsedMs });
  } catch (err) {
    self.postMessage({
      id,
      ok: false,
      error: err && err.message ? err.message : String(err),
    });
  }
};
