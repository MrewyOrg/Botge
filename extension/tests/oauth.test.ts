import { expect, test } from 'vitest';

import {
  buildDiscordAuthorizeUrl,
  computeS256Challenge,
  constantTimeEqual,
  exchangeAuthorizationCode,
  generatePkcePair,
  isTokenExpiring,
  parseOAuthCallbackUrl,
  refreshAccessToken,
  revokeAccessToken,
  toBase64Url
} from '../src/shared/oauth.ts';

test('computes RFC 7636 S256 PKCE vector accurately', async () => {
  const verifier = 'dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk';
  const challenge = await computeS256Challenge(verifier);
  expect(challenge).toBe('E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM');
  expect(toBase64Url(new Uint8Array([251, 255]))).toBe('-_8');
});

test('generates PKCE pairs and verifies constantTimeEqual', async () => {
  const pair = await generatePkcePair();
  expect(pair.verifier.length).toBe(43);
  expect(pair.state.length).toBe(22);
  expect(pair.challenge).toBe(await computeS256Challenge(pair.verifier));
  expect(constantTimeEqual('abc', 'abc')).toBe(true);
  expect(constantTimeEqual('abc', 'abd')).toBe(false);
  expect(constantTimeEqual('abc', 'ab')).toBe(false);
});

test('builds authorize URL and parses callbacks securely', () => {
  const pkce = { verifier: 'ver', challenge: 'chal', state: 'st123' } as const;
  const authUrl = new URL(
    buildDiscordAuthorizeUrl('123456789012345678', 'https://ext.chromiumapp.org/callback', pkce)
  );
  expect(authUrl.searchParams.get('response_type')).toBe('code');
  expect(authUrl.searchParams.get('scope')).toBe('identify');
  expect(authUrl.searchParams.get('code_challenge_method')).toBe('S256');
  expect(authUrl.searchParams.get('code_challenge')).toBe('chal');
  expect(authUrl.searchParams.get('state')).toBe('st123');

  expect(
    parseOAuthCallbackUrl('https://ext.chromiumapp.org/callback?code=abc123&state=st123', 'st123')
  ).toBe('abc123');
  expect(() => parseOAuthCallbackUrl('not-a-url', 'st123')).toThrow('invalid redirect URL');
  expect(() =>
    parseOAuthCallbackUrl(
      'https://ext.chromiumapp.org/callback?state=st123&error=access_denied&error_description=Cancelled',
      'st123'
    )
  ).toThrow('access_denied: Cancelled');
  expect(() =>
    parseOAuthCallbackUrl(
      'https://ext.chromiumapp.org/callback?state=st123&error=access_denied',
      'st123'
    )
  ).toThrow('Discord authorization was denied (access_denied).');
  expect(() =>
    parseOAuthCallbackUrl('https://ext.chromiumapp.org/callback?code=abc&state=wrong', 'st123')
  ).toThrow('OAuth state mismatch');
  expect(() =>
    parseOAuthCallbackUrl('https://ext.chromiumapp.org/callback?state=st123', 'st123')
  ).toThrow('valid authorization code');
});

type TestResponseInit = Readonly<{ status?: number; headers?: Readonly<Record<string, string>> }>;

async function respond(body: string | null, init: TestResponseInit): Promise<Response> {
  await Promise.resolve();
  return new Response(body, init);
}

test('exchanges, refreshes, and revokes tokens with strict payload validation', async () => {
  const fetchOk = async (
    input: string,
    init?: Readonly<{ method?: string }>
  ): Promise<Response> => {
    expect(input).toContain('oauth2/token');
    expect(init?.method).toBe('POST');
    return respond(
      JSON.stringify({
        access_token: 'tok-1',
        refresh_token: 'ref-1',
        expires_in: 999_999_999,
        scope: 'identify'
      }),
      { status: 200, headers: { 'Content-Type': 'application/json' } }
    );
  };
  const exchanged = await exchangeAuthorizationCode({
    clientId: '123456789012345678',
    code: 'code-1',
    redirectUri: 'https://ext.chromiumapp.org/callback',
    verifier: 'ver-1',
    nowSecs: 1000,
    fetchFn: fetchOk
  });
  expect(exchanged.accessToken).toBe('tok-1');
  expect(exchanged.refreshToken).toBe('ref-1');
  expect(exchanged.expiresAt).toBe(1000 + 365 * 24 * 60 * 60);
  expect(isTokenExpiring(exchanged, 1000)).toBe(false);
  expect(isTokenExpiring({ ...exchanged, expiresAt: 1020 }, 1000)).toBe(true);

  const refreshed = await refreshAccessToken({
    clientId: '123456789012345678',
    refreshToken: 'ref-1',
    nowSecs: 2000,
    fetchFn: async (): Promise<Response> =>
      respond(JSON.stringify({ access_token: 'tok-2', expires_in: 600 }), { status: 200 })
  });
  expect(refreshed).toEqual({
    accessToken: 'tok-2',
    refreshToken: null,
    expiresAt: 2600,
    scope: 'identify'
  });

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> => respond('no', { status: 400 })
    })
  ).rejects.toMatchObject({ kind: 'oauth_expired' });

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> => respond('down', { status: 503 })
    })
  ).rejects.toMatchObject({ kind: 'unavailable' });

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> => respond('slow', { status: 429 })
    })
  ).rejects.toMatchObject({ kind: 'rate_limited' });

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> => {
        await Promise.resolve();
        throw new TypeError('offline');
      }
    })
  ).rejects.toMatchObject({ kind: 'network' });

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> => respond('{bad-json', { status: 200 })
    })
  ).rejects.toMatchObject({ kind: 'malformed' });

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> => respond('null', { status: 200 })
    })
  ).rejects.toThrow('malformed');

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> =>
        respond(JSON.stringify({ expires_in: 60 }), { status: 200 })
    })
  ).rejects.toThrow('access_token');

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> =>
        respond(JSON.stringify({ access_token: 'a', expires_in: 0 }), { status: 200 })
    })
  ).rejects.toThrow('expires_in');

  await expect(
    refreshAccessToken({
      clientId: '1',
      refreshToken: 'r',
      nowSecs: 0,
      fetchFn: async (): Promise<Response> =>
        respond(JSON.stringify({ access_token: 'a', expires_in: 60, refresh_token: 42 }), {
          status: 200
        })
    })
  ).rejects.toThrow('refresh_token');

  let revokedUrl = '';
  await revokeAccessToken({
    clientId: '123456789012345678',
    token: 'tok-1',
    fetchFn: async (url: string): Promise<Response> => {
      revokedUrl = url;
      return respond('', { status: 200 });
    }
  });
  expect(revokedUrl).toContain('oauth2/token/revoke');
});
