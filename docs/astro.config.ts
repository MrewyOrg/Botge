import { unified } from '@astrojs/markdown-remark';
import starlight from '@astrojs/starlight';
import { defineConfig } from 'astro/config';
import mermaid from 'astro-mermaid';
import rehypeKatex from 'rehype-katex';
import remarkMath from 'remark-math';
import starlightLinksValidator from 'starlight-links-validator';

type SidebarLink = { readonly label: string; readonly link: string };

const RUST_API_LINK: SidebarLink = { label: 'Rust API', link: '/api/rust/' };
const ACTIVITY_API_LINK: SidebarLink = { label: 'Activity API', link: '/api/activity/' };

export default defineConfig({
  site: 'https://mrewyorg.github.io',
  base: '/Botge',
  markdown: { processor: unified({ remarkPlugins: [remarkMath], rehypePlugins: [rehypeKatex] }) },
  integrations: [
    mermaid(),
    starlight({
      title: 'Botge',
      description:
        '7TV emotes for Discord, in chat, in an Activity, and on iPhone, Mac, Android, and Windows.',
      logo: { src: './src/assets/botge-icon-christmas.jpeg', alt: 'Botge logo' },
      favicon: '/favicon.png',
      social: [{ icon: 'github', label: 'GitHub', href: 'https://github.com/MrewyOrg/Botge' }],
      editLink: { baseUrl: 'https://github.com/MrewyOrg/Botge/edit/dev/docs/' },
      customCss: ['./src/styles/custom.scss', 'katex/dist/katex.min.css'],
      plugins: [
        starlightLinksValidator({
          exclude: ['/Botge/api/**', '/api/**', '/Botge/papers/**', '/papers/**']
        })
      ],
      sidebar: [
        { label: 'Getting Started', items: [{ autogenerate: { directory: 'getting-started' } }] },
        { label: 'User Guide', items: [{ autogenerate: { directory: 'user-guide' } }] },
        { label: 'Self-Hosting & Ops', items: [{ autogenerate: { directory: 'hosting' } }] },
        {
          label: 'Architecture & Development',
          items: [{ autogenerate: { directory: 'development' } }]
        },
        { label: 'Science', items: [{ autogenerate: { directory: 'science' } }] },
        {
          label: 'API Reference',
          items: [{ label: 'Overview', slug: 'api' }, RUST_API_LINK, ACTIVITY_API_LINK]
        },
        { label: 'Legal', items: [{ autogenerate: { directory: 'legal' } }] }
      ]
    })
  ]
});
