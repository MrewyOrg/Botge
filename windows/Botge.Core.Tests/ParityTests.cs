using System.Net;
using System.Text;
using Xunit;

namespace Botge.Core.Tests;

public sealed class ParityTests
{
    private const string HexId = "60b0f7f7f7f7f7f7f7f7f7f7";
    private const string UlidId = "01F7ABCDEFGHJKMNPQRSTVWXYZ";

    [Fact]
    public void SharedGuildSafeIconUrlFiltersToDiscordCdnHttps()
    {
        var valid = new SharedGuild("1", "Botge", new Uri("https://cdn.discordapp.com/icons/1/abc.png"), true);
        var wrongHost = new SharedGuild("2", "Evil", new Uri("https://example.com/icon.png"), false);
        var plainHttp = new SharedGuild("3", "Http", new Uri("http://cdn.discordapp.com/icons/3/abc.png"), false);
        var none = new SharedGuild("4", "None", null, false);

        Assert.Equal("https://cdn.discordapp.com/icons/1/abc.png", valid.SafeIconUrl?.AbsoluteUri);
        Assert.Null(wrongHost.SafeIconUrl);
        Assert.Null(plainHttp.SafeIconUrl);
        Assert.Null(none.SafeIconUrl);
    }

    [Fact]
    public void CatalogResolveAppliesAddedStateAndDiscoveryComposeTokens()
    {
        var knownAdded = new CatalogEmote
        {
            Name = "OMEGALUL",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/1/2x.webp",
            IsAnimated = false,
            IsAdded = true,
            ComposeToken = "OMEGALUL",
            SevenTvId = HexId,
        };
        var duplicateKnown = knownAdded with { Name = "Duplicate", ComposeToken = "DUP", IsAdded = false };
        var catalogWithCompose = new Catalog([knownAdded, duplicateKnown], CanManageEmotes: true, CanComposeDiscovery: true);
        var catalogNoCompose = new Catalog([knownAdded], CanManageEmotes: false, CanComposeDiscovery: false);

        var discoveredKnown = new CatalogEmote
        {
            Name = "OMEGALUL",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/1/2x.webp",
            IsAnimated = false,
            SevenTvId = HexId,
        };
        var discoveredUnknown = new CatalogEmote
        {
            Name = "CatJam",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/2/2x.webp",
            IsAnimated = true,
            SevenTvId = UlidId,
        };
        var noId = new CatalogEmote
        {
            Name = "Local",
            Source = EmoteSource.SevenTv,
            Image = "/other/local.png",
            IsAnimated = false,
        };

        var singleKnown = catalogWithCompose.Resolve(discoveredKnown);
        Assert.True(singleKnown.IsAdded);
        Assert.Equal("OMEGALUL", singleKnown.ComposeToken);

        var singleUnknown = catalogWithCompose.Resolve(discoveredUnknown);
        Assert.False(singleUnknown.IsAdded);
        Assert.Equal($"7tv:{UlidId}", singleUnknown.ComposeToken);
        Assert.Same(noId, catalogWithCompose.Resolve(noId));

        var batch = catalogNoCompose.Resolve([discoveredKnown, discoveredUnknown, noId]);
        Assert.Equal(3, batch.Count);
        Assert.True(batch[0].IsAdded);
        Assert.Equal("OMEGALUL", batch[0].ComposeToken);
        Assert.False(batch[1].IsAdded);
        Assert.Null(batch[1].ComposeToken);
        Assert.Same(noId, batch[2]);
    }

    [Fact]
    public void EmoteLinkBuildsPublicOrFallbackUrl()
    {
        var withHex = new CatalogEmote
        {
            Name = "One",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/1/2x.webp",
            IsAnimated = false,
            SevenTvId = HexId,
        };
        var withUlid = withHex with { SevenTvId = UlidId };
        var fallback = withHex with { SevenTvId = "bad" };
        var invalidImage = new CatalogEmote
        {
            Name = "Local",
            Source = EmoteSource.SevenTv,
            Image = "/local/missing.png",
            IsAnimated = false,
        };

        Assert.Equal($"https://7tv.app/emotes/{HexId}", EmoteLink.Url(withHex)?.AbsoluteUri);
        Assert.Equal($"https://7tv.app/emotes/{UlidId}", EmoteLink.Url(withUlid)?.AbsoluteUri);
        Assert.Equal("https://cdn.7tv.app/emote/1/2x.webp", EmoteLink.Url(fallback)?.AbsoluteUri);
        Assert.Null(EmoteLink.Url(invalidImage));
    }

    [Fact]
    public void CompositionEnforcesTokensColumnsOrderAndMaxLayers()
    {
        var overlay = new CatalogEmote
        {
            Name = "hat",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/1/2x.webp",
            IsAnimated = false,
            IsOverlay = true,
            ComposeToken = "hat",
        };
        var baseEmote = new CatalogEmote
        {
            Name = "cat",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/2/2x.webp",
            IsAnimated = true,
            IsOverlay = false,
            ComposeToken = $"7tv:{HexId}",
        };
        var shortToken = baseEmote with { ComposeToken = "a" };
        var spaceToken = baseEmote with { ComposeToken = "bad token" };
        var noToken = baseEmote with { ComposeToken = null };

        var composition = new Composition();
        Assert.False(Composition.IsComposeToken("x"));
        Assert.False(Composition.IsComposeToken("a b"));
        Assert.True(Composition.IsComposeToken("ab"));
        Assert.False(composition.Add(shortToken));
        Assert.False(composition.Add(spaceToken));
        Assert.False(composition.Add(noToken));

        // Leading overlay starts its own column; next regular starts a column; trailing overlay joins it.
        Assert.True(composition.Add(overlay));
        Assert.True(composition.Add(baseEmote));
        Assert.True(composition.Add(overlay));
        Assert.Equal($"hat 7tv:{HexId} hat", composition.CommandText);

        var columns = composition.Columns;
        Assert.Equal(2, columns.Count);
        Assert.Single(columns[0]);
        Assert.Equal(2, columns[1].Count);

        Assert.False(composition.Move(-1, 0));
        Assert.False(composition.Move(0, 99));
        Assert.False(composition.Move(1, 1));
        Assert.True(composition.Move(2, 0));
        Assert.Equal("hat", composition.Layers[0].Name);

        Assert.False(composition.RemoveAt(-1));
        Assert.False(composition.RemoveAt(10));
        Assert.True(composition.RemoveAt(0));
        Assert.Equal(2, composition.Layers.Count);

        composition.Clear();
        Assert.Empty(composition.Layers);
        for (var i = 0; i < Composition.MaxLayers; i++)
        {
            Assert.True(composition.Add(baseEmote));
        }

        Assert.True(composition.IsFull);
        Assert.False(composition.Add(overlay));
    }

    [Fact]
    public void SnapshotCacheRoundTripsAndIgnoresBadKeysAndCorruptData()
    {
        var root = Path.Combine(Path.GetTempPath(), $"botge-snap-{Guid.NewGuid():N}");
        var cache = new SnapshotCache(root);
        try
        {
            Assert.False(string.IsNullOrWhiteSpace(SnapshotCache.DefaultDirectory));
            Assert.Null(cache.Read<List<SharedGuild>>("missing"));
            Assert.Null(cache.Read<List<SharedGuild>>("../escape"));
            Assert.Null(cache.Read<List<SharedGuild>>(""));

            cache.Write("../escape", new[] { "nope" });
            Assert.False(Directory.Exists(root));

            List<SharedGuild> guilds = [new("1", "Guild", new Uri("https://cdn.discordapp.com/icons/1/a.png"), true)];
            cache.Write("guilds", guilds);
            var loaded = cache.Read<List<SharedGuild>>("guilds");
            Assert.NotNull(loaded);
            Assert.Single(loaded);
            Assert.Equal("1", loaded[0].Id);

            File.WriteAllText(Path.Combine(root, "corrupt.json"), "{not-json");
            Assert.Null(cache.Read<List<SharedGuild>>("corrupt"));

            // Target-as-directory triggers temp cleanup in Write; file-as-directory triggers Read/Write guards.
            Directory.CreateDirectory(Path.Combine(root, "dirkey.json"));
            cache.Write("dirkey", guilds);

            var blockedDir = Path.Combine(root, "blocked-file");
            File.WriteAllText(blockedDir, "not a directory");
            var blockedCache = new SnapshotCache(blockedDir);
            blockedCache.Write("guilds", guilds);
            Assert.Null(blockedCache.Read<List<SharedGuild>>("guilds"));
            blockedCache.Clear();

            cache.Clear();
            Assert.False(Directory.Exists(root));
            cache.Clear();
        }
        finally
        {
            if (Directory.Exists(root))
            {
                Directory.Delete(root, recursive: true);
            }
        }
    }

    [Fact]
    public async Task ShellAndEmotesModelsUseSnapshotCacheAndResolveTrending()
    {
        var root = Path.Combine(Path.GetTempPath(), $"botge-model-snap-{Guid.NewGuid():N}");
        var cache = new SnapshotCache(root);
        try
        {
            var handler = new ScriptedHandler();
            handler.Enqueue(200, """{"guilds":[{"id":"10","name":"Ten","administrator":false},{"id":"20","name":"Twenty","administrator":true}]}""");
            var catalogJson = $$"""
            {
              "emotes": [
                {
                  "name": "Wave",
                  "source": "7TV",
                  "image": "/7tv-cdn/emote/{{HexId}}/2x.webp",
                  "animated": false,
                  "overlaying": false,
                  "tags": [],
                  "added": true,
                  "composeToken": "Wave",
                  "sevenTVId": "{{HexId}}"
                }
              ],
              "canManageEmotes": true,
              "canComposeDiscovery": true
            }
            """;
            handler.Enqueue(200, catalogJson);
            var discoveryJson = $$"""
            {
              "data": {
                "emotes": {
                  "search": {
                    "pageCount": 1,
                    "items": [
                      {
                        "id": "{{HexId}}",
                        "defaultName": "Wave",
                        "tags": [],
                        "flags": {"animated": false, "nsfw": false, "private": false, "publicListed": true, "defaultZeroWidth": false},
                        "images": [{"url": "https://cdn.7tv.app/emote/{{HexId}}/2x.webp"}]
                      },
                      {
                        "id": "{{UlidId}}",
                        "defaultName": "Sparkle",
                        "tags": [],
                        "flags": {"animated": true, "nsfw": false, "private": false, "publicListed": true, "defaultZeroWidth": false},
                        "images": [{"url": "https://cdn.7tv.app/emote/{{UlidId}}/2x.webp"}]
                      }
                    ]
                  }
                }
              }
            }
            """;
            var (api, _) = WatchTests.ApiTestsClient(handler);
            var discovery = new SevenTvDiscovery(new HttpClient(new DiscoveryStub(discoveryJson)));

            var shell = new ShellModel(api, cache);
            Assert.False(shell.LoadCached());
            await shell.LoadAsync();

            var rehydratedShell = new ShellModel(api, cache);
            Assert.True(rehydratedShell.LoadCached("20"));
            Assert.Equal("20", rehydratedShell.GuildId);
            Assert.False(rehydratedShell.LoadCached("10"));

            var missingPreferredShell = new ShellModel(api, cache);
            Assert.True(missingPreferredShell.LoadCached("999"));
            Assert.Equal("10", missingPreferredShell.GuildId);

            var emotes = new EmotesModel(api, discovery, "20", cache);
            Assert.False(emotes.LoadCached());
            await emotes.LoadTrendingAsync(1);
            Assert.Null(emotes.Trending[1].ComposeToken);

            await emotes.LoadAsync();
            Assert.True(emotes.Trending[0].IsAdded);
            Assert.Equal("Wave", emotes.Trending[0].ComposeToken);
            Assert.False(emotes.Trending[1].IsAdded);
            Assert.Equal($"7tv:{UlidId}", emotes.Trending[1].ComposeToken);

            var cachedEmotes = new EmotesModel(api, discovery, "20", cache);
            Assert.True(cachedEmotes.LoadCached());
            Assert.Single(cachedEmotes.Visible);
            Assert.False(cachedEmotes.LoadCached());
        }
        finally
        {
            if (Directory.Exists(root))
            {
                Directory.Delete(root, recursive: true);
            }
        }
    }

    [Fact]
    public async Task LoginCoordinatorTimeoutThrowsCancelled()
    {
        var store = new MemorySecretStore();
        using var session = new AuthSession(
            new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback")),
            new HttpClient(new ScriptedHandler()),
            store);
        var failure = await Assert.ThrowsAsync<LoginException>(() =>
            LoginCoordinator.SignInAsync(
                session,
                "12345678901234567",
                null,
                new NoopBrowser(),
                TimeSpan.FromMilliseconds(30)));
        Assert.Equal(LoginFailure.Cancelled, failure.Failure);
    }

    private sealed class DiscoveryStub(string body) : HttpMessageHandler
    {
        protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken) =>
            Task.FromResult(new HttpResponseMessage(HttpStatusCode.OK)
            {
                Content = new StringContent(body, Encoding.UTF8, "application/json"),
            });
    }

    private sealed class NoopBrowser : IBrowser
    {
        public void Open(Uri url)
        {
        }
    }
}
