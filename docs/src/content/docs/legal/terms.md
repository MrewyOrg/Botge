---
title: Terms of Service
description: Terms of Service and hosting guidance for Botge deployments.
sidebar:
  order: 2
---

Last reviewed: 2026-12-28.

Botge is self-hosted software. The **operator** runs an instance and must review these use and
integration requirements. These terms do not certify legal clearance for features, images, or
deployments. Provider terms can change; linked originals and negotiated agreements control.

The operator must publish their identity, contact details, applicable deployment terms, and a
[privacy notice](/Botge/legal/privacy/) before inviting users. Repository maintainers do not
automatically operate or support another person's instance. Mandatory consumer and privacy rights
remain unaffected.

## Software, artwork, and user content

Botge's software license is [MIT](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt). It
permits hosting, modification, and redistribution subject to its notice requirements. Deployment
rules do not remove those software-license rights. The license does not grant rights in third-party
emotes, clips, GIFs, brands, or submitted content.

The supplied `assets/botge-portrait.png`, `assets/botge-portrait-christmas.png`,
`assets/botge-wallpaper.png`, `assets/wallpapers/`, `assets/botge-icon.png`,
`assets/botge-icon-christmas.jpeg`, `assets/botge-emoji.png`, `assets/botge-emoji-christmas.png`,
`activity/src/assets/botge-icon.png`, `docs/src/assets/botge-portrait.png`,
`docs/src/assets/botge-icon.png`, `docs/src/assets/botge-icon-christmas.jpeg`, browser favicons
(`docs/public/favicon.png`, `activity/src/assets/favicon.png`), VS Code icons
(`assets/vsicons-custom-icons/file_type_botge.png`,
`assets/vsicons-custom-icons/file_type_botge_christmas.png`), and derived native app icons (`ios/`,
`android/`, `windows/`) were generated with Google Gemini image generation tools. They may be reused
with Botge under the repository's license to the extent the project has rights to grant. AI
generation is not proof of non-infringement, exclusivity, trademark availability, or copyright
protection. Outputs can resemble other outputs and third-party rights remain applicable. See
Google's
[Generative AI Prohibited Use Policy](https://policies.google.com/terms/generative-ai/use-policy).
No trademark-clearance search has been performed for these assets. In the United States, purely
AI-generated expression is not copyrightable without sufficient human authorship; other
jurisdictions may differ. See the
[Copyright Office's AI report](https://www.copyright.gov/newsnet/2025/1060.html).

Users must have the rights or other lawful authorization needed to render or publish material with
Botge, including someone else's attachment. Submitting content does not transfer ownership to Botge
or waive another person's rights. Uploading through a bot still requires the rights necessary under
[Discord's terms](https://discord.com/terms).

## Discord and acceptable use

Users must follow Discord's [terms](https://discord.com/terms) and
[Community Guidelines](https://discord.com/guidelines). Operators must also follow the
[Developer Terms](https://support-dev.discord.com/hc/en-us/articles/8562894815383-Discord-Developer-Terms-of-Service)
and [Developer Policy][discord-developer-policy], including permitted API access, necessary intents,
data security, deletion requests, and applicable app-review requirements. Botge requests the
privileged Server Members intent to check Activity permissions. Enable it in the Developer Portal;
Discord requires approval for privileged intents once an app is in 100 or more servers.

Do not use an instance for illegal content, intellectual-property infringement, sexual exploitation,
hate or harassment, graphic violence, malware, phishing, unsolicited messaging, or attacks on other
accounts or services. Do not circumvent provider authentication, subscriptions, access controls,
quotas, or feature restrictions. The operator may restrict access or disable integrations when
necessary to enforce these rules or provider requirements.

## Emotes and generated images

`/emote-compose` and the `+` message shortcut download images, process them with FFmpeg, and upload
Discord attachments. The optional nginx cache retains source images. Public CDN or API access and
open-source software licenses do not establish rights to the artwork. The Activity's optional 7TV
discovery displays provider-hosted images and lets authorized members save references.

- **7TV**: Its terms retain uploader ownership and grant service-related rights to 7TV. No blanket
  license for Botge to modify and publish all emotes elsewhere was found. Obtain appropriate rights
  and clarify provider permission for this use. [Terms](https://7tv.app/tos).

Own or properly licensed artwork and applicable legal exceptions can change the result. Resizing,
stretching, recoloring, overlaying, or combining images does not automatically supply authorization
or make a use exempt from copyright. Attribution alone cannot replace a required license. Link-only
output is not an automatic exception to provider API terms either.

FFmpeg's software license does not license the media it processes. Image/container distributors must
also retain applicable notices and satisfy the actual FFmpeg build's LGPL/GPL and dependency
obligations. See [FFmpeg's legal guidance](https://www.ffmpeg.org/legal.html).

## Server controls

`/clear-messages` deletes earlier unpinned messages in the selected channel after administrator
confirmation. Copies held by Discord, recipients, or backups may remain.

## Personal quotes

**Save Quote** copies selected message text into your personal collection. `/quote` shares that text
in the current Discord conversation. The user-content terms above apply when you save or share
quoted text. See the [privacy notice](/Botge/legal/privacy/#data-received-and-stored) for storage
and deletion details.

## Botge app

The Botge apps for iPhone, Mac, Android and Windows connect to one operator's deployment (chosen
when the phone and Mac apps are built, or via `botge.local.json` next to the Windows app). They have
their own [app Terms of Service](https://mrewyorg.github.io/Botge/legal/app-terms/),
[Android app Terms of Service](https://mrewyorg.github.io/Botge/legal/android-terms/) and
[Windows app Terms of Service](https://mrewyorg.github.io/Botge/legal/windows-terms/), which apply
alongside these terms. The operator answers for the app they build and distribute.

## Operator responsibilities and service terms

Before hosting, publish enabled features, recipients, retention periods, a reachable privacy/contact
route, and the rights-handling procedure described in [Privacy Policy](/Botge/legal/privacy/). Only
enable features for which the required permissions and operational controls are in place.
Source-provider defaults and an enabled command are technical settings, not legal approval. Disable
provider switches and the message shortcut separately when withdrawing access.

This review records known gaps; publishing these terms does not repair them, secure permissions,
remove cached data, or implement retention and attribution. Keep provider credentials private and
respect quotas, deletion notices, and takedown requests. For a commercial or public deployment with
uncertain rights, obtain provider clarification and advice for the relevant jurisdiction.

Botge is provided as is under its software license. Integrations may change or stop working.
Operators may limit or discontinue their service, subject to applicable law and their published
commitments. No term excludes liability or statutory rights that cannot lawfully be excluded.
Operators must provide any jurisdiction-specific terms they require and notify users of material
changes as applicable; this document does not select a jurisdiction for all independent hosts.

For deployment access, privacy, or copyright requests, contact that deployment's operator. The
[issue tracker](https://github.com/MrewyOrg/Botge/issues) is for software issues; do not post
private messages, credentials, or deletion-request evidence there.

[discord-developer-policy]:
  https://support-dev.discord.com/hc/en-us/articles/8563934450327-Discord-Developer-Policy
