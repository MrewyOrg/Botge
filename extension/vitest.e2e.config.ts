import { fileURLToPath } from 'node:url';

import { defineConfig, type ViteUserConfig } from 'vitest/config';

const viteUserConfig: Readonly<ViteUserConfig> = defineConfig({
  root: fileURLToPath(new URL('.', import.meta.url)),
  test: {
    name: 'Extension E2E',
    include: ['tests/e2e/**/*.e2e.test.ts'],
    testTimeout: 45_000,
    hookTimeout: 45_000,
    fileParallelism: false
  }
});

export default viteUserConfig;
