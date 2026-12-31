/* Loads the compiled botge-client-wasm binary synchronously in Extension Vitest workers. */

import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

import { initSync } from '../../../crates/botge-client-wasm/pkg/botge_client_wasm.js';
import { markWasmInitialized } from '../../src/shared/wasm-core.ts';

const WASM_PATH: string = resolve(
  import.meta.dirname,
  '../../../crates/botge-client-wasm/pkg/botge_client_wasm_bg.wasm'
);

const compiled = new WebAssembly.Module(readFileSync(WASM_PATH));
Reflect.set(globalThis, '__botgeWasmModule', compiled);
initSync({ module: compiled });
markWasmInitialized();
