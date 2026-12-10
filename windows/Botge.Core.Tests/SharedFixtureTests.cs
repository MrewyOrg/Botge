using System.Text.Json;
using System.Text.Json.Nodes;
using Xunit;

namespace Botge.Core.Tests;

/// <summary>Checks the fixtures under <c>tests/fixtures/</c> that every Botge client checks.</summary>
public sealed class SharedFixtureTests
{
    [Fact]
    public void GuessesAreLimitedLikeTheSharedFixture()
    {
        using var fixture = JsonDocument.Parse(Read("game", "guess-limit.json"));
        var cases = fixture.RootElement.GetProperty("cases").EnumerateArray().ToList();
        Assert.NotEmpty(cases);
        foreach (var item in cases)
        {
            var phase = item.GetProperty("phase").GetString() == "round" ? GamePhase.Round : GamePhase.Reveal;
            var state = new GameState { Phase = phase, Round = 1, Hint = item.GetProperty("hint").GetString() };
            Assert.True(
                item.GetProperty("expected").GetString() == state.LimitedGuess(item.GetProperty("text").GetString()!),
                item.GetProperty("about").GetString());
        }
    }

    [Fact]
    public void HintSlotsAreUnicodeScalars()
    {
        Assert.Equal("😀 _", GameState.FormatHintSlots("😀_"));
        Assert.Equal("e ́ _", GameState.FormatHintSlots("é_"));
    }

    [Fact]
    public void TheSharedDiscoveryFixtureParsesToTheExpectedEmotes()
    {
        var page = SevenTvDiscovery.Parse(Read("discovery", "seventv-page.json"));
        var actual = new JsonObject
        {
            ["pageCount"] = page.PageCount,
            ["emotes"] = new JsonArray([.. page.Emotes.Select(static emote => (JsonNode)new JsonObject
            {
                ["id"] = emote.SevenTvId,
                ["name"] = emote.Name,
                ["image"] = emote.Image,
                ["preview"] = emote.Preview,
                ["animated"] = emote.IsAnimated,
                ["overlay"] = emote.IsOverlay,
                ["tags"] = new JsonArray([.. emote.Tags.Select(static tag => (JsonNode)JsonValue.Create(tag))]),
            })]),
        };
        var expected = JsonNode.Parse(Read("discovery", "seventv-page.expected.json"));
        Assert.True(JsonNode.DeepEquals(expected, actual), actual.ToJsonString());
        Assert.All(page.Emotes, static emote => Assert.Equal(EmoteSource.SevenTv, emote.Source));
    }

    private static string Read(string folder, string name)
    {
        var directory = new DirectoryInfo(AppContext.BaseDirectory);
        while (
            directory is not null
            && !File.Exists(Path.Combine(directory.FullName, "Cargo.toml")))
        {
            directory = directory.Parent;
        }

        Assert.NotNull(directory);
        return File.ReadAllText(Path.Combine(directory.FullName, "tests", "fixtures", folder, name));
    }
}
