import { fileURLToPath } from 'node:url';

import { defineConfig, type ViteUserConfig } from 'vitest/config';

const viteUserConfig: Readonly<ViteUserConfig> = defineConfig({
  root: fileURLToPath(new URL('.', import.meta.url)),
  test: {
    name: 'Extension',
    include: ['tests/**/*.test.ts'],
    exclude: ['tests/e2e/**'],
    setupFiles: ['./tests/fixtures/wasm-setup.ts'],
    coverage: {
      provider: 'v8',
      include: ['src/**/*.ts'],
      exclude: ['**/*.d.ts'],
      reporter: ['text-summary', 'html', 'json', 'json-summary'],
      reportsDirectory: '../coverage/extension',
      thresholds: { perFile: true, statements: 90, branches: 90, functions: 90, lines: 90 }
    }
  }
});

export default viteUserConfig;
