using System.Text.Json;
using Xunit;

namespace Botge.Core.Tests;

public sealed class WireFixtureTests
{
    private const string Kekw = "0123456789abcdef01234567";

    [Fact]
    public void CatalogPageMatchesTheServerCatalog()
    {
        var catalog = JsonSerializer.Deserialize<Catalog>(Read("catalog-page"), BotgeJson.Options);
        Assert.NotNull(catalog);
        Assert.True(catalog.CanManageEmotes);
        Assert.False(catalog.CanComposeDiscovery);
        var kekw = catalog.Emotes[0];
        Assert.Equal("KEKW", kekw.Name);
        Assert.Equal(EmoteSource.SevenTv, kekw.Source);
        Assert.True(kekw.IsAdded);
        Assert.True(kekw.IsAnimated);
        Assert.False(kekw.IsOverlay);
        Assert.Equal("KEKW", kekw.ComposeToken);
        Assert.Equal(Kekw, kekw.SevenTvId);
        Assert.Equal(["laugh", "frog"], kekw.Tags);
        Assert.Equal($"/7tv-cdn/emote/{Kekw}/4x.webp", kekw.Preview);
        var wide = catalog.Emotes[1];
        Assert.Equal("wide pepe", wide.Name);
        Assert.False(wide.IsAdded);
        Assert.True(wide.IsOverlay);
        Assert.Null(wide.ComposeToken);
        Assert.Null(wide.Preview);
    }

    [Fact]
    public void SettingsMatchTheirResponseTypes()
    {
        var voice = JsonSerializer.Deserialize<VoiceOptions>(
            Read("voice-settings"),
            BotgeJson.Options);
        Assert.NotNull(voice);
        Assert.Equal("123456789012345678", voice.Settings.ChannelId);
        Assert.False(voice.Settings.IsStatusEnabled);
        Assert.Equal("🌴", voice.Settings.Status);
        Assert.Equal(["General", "Stage"], voice.Channels.Select(channel => channel.Name));

        var policy = JsonSerializer.Deserialize<EmotePolicyOptions>(
            Read("emote-settings"),
            BotgeJson.Options);
        Assert.NotNull(policy);
        Assert.Equal(Kekw, policy.Policy.SevenTvSet);
        Assert.False(policy.Policy.AllowsEveryone);
        Assert.Equal(["323456789012345678"], policy.Policy.AllowedRoleIds);
        Assert.Equal(["Emote Manager", "Moderator"], policy.Roles.Select(role => role.Name));

        var border = JsonSerializer.Deserialize<BorderBody>(
            Read("border-color"),
            BotgeJson.Options);
        Assert.Equal("FF7700", border?.Color);
        var cleared = JsonSerializer.Deserialize<BorderBody>(
            Read("border-cleared"),
            BotgeJson.Options);
        Assert.Equal(string.Empty, cleared?.Color);
    }

    [Fact]
    public void GameMessagesMatchTheRoomConnection()
    {
        var lobby = State("game-lobby");
        Assert.Equal(GamePhase.Lobby, lobby.Phase);
        Assert.Contains("at least 10", lobby.Notice ?? "", StringComparison.Ordinal);
        Assert.Equal(20_000, lobby.RoundMilliseconds);

        var round = State("game-round");
        Assert.Equal(GamePhase.Round, round.Phase);
        Assert.Equal("K__W", round.Hint);
        Assert.Equal("cat", Assert.Single(round.Guesses).Text);
        Assert.Equal(5_000, round.RemainingMilliseconds);

        var reveal = State("game-reveal");
        Assert.Equal(GamePhase.Reveal, reveal.Phase);
        Assert.Equal("KEKW", reveal.Answer);
        Assert.Equal("42", reveal.Winner);
        Assert.Equal(3, reveal.Points);

        _ = Assert.IsType<GameMessage.WrongGuess>(GameMessage.Parse(Read("game-wrong")));
        var error = Assert.IsType<GameMessage.RoomError>(GameMessage.Parse(Read("game-error")));
        Assert.Equal("Could not join the game. Reopen it to try again.", error.Reason);

        var ticket = JsonSerializer.Deserialize<GameTicket>(Read("game-ticket"), BotgeJson.Options);
        Assert.Equal("golden-game-ticket", ticket?.Ticket);
        Assert.Equal("42", ticket?.UserId);
    }

    [Fact]
    public void HistoryGuildsAndChangesMatchTheirTypes()
    {
        var history = JsonSerializer.Deserialize<CatalogHistory>(
            Read("catalog-history"),
            BotgeJson.Options);
        Assert.NotNull(history);
        Assert.Equal(4ul, history.CurrentRevision);
        Assert.Equal("restored", history.Revisions[0].Edit.Type);
        Assert.Equal(1ul, history.Revisions[0].Edit.Revision);
        Assert.Equal("KEKW", history.Revisions[3].Edit.Name);
        Assert.Null(history.Revisions[4].ActorId);
        Assert.Equal("baseline", history.Revisions[4].Edit.Type);

        var preview = JsonSerializer.Deserialize<CatalogPreview>(
            Read("catalog-preview"),
            BotgeJson.Options);
        Assert.NotNull(preview);
        Assert.Equal(["Wave"], preview.Added);
        Assert.Equal(["KEKW"], preview.Removed);
        Assert.Equal(["peepo"], preview.Updated);
        Assert.True(preview.OrderChanged);
        Assert.Null(preview.RestoredSettings.SevenTvSet);
        Assert.True(preview.RestoredSettings.AllowsEveryone);

        var restored = JsonSerializer.Deserialize<RestoredRevision>(
            Read("catalog-restored"),
            BotgeJson.Options);
        Assert.Equal(5ul, restored?.CurrentRevision);

        var guilds = JsonSerializer.Deserialize<GuildList>(Read("guilds"), BotgeJson.Options);
        Assert.NotNull(guilds);
        Assert.True(guilds.Guilds[0].IsAdministrator);
        Assert.Equal("cdn.discordapp.com", guilds.Guilds[0].Icon?.Host);
        Assert.Null(guilds.Guilds[1].Icon);

        var changes = JsonSerializer.Deserialize<IReadOnlyList<EmoteChange>>(
            Read("emote-changes"),
            BotgeJson.Options);
        Assert.NotNull(changes);
        Assert.True(changes[0].Succeeded);
        Assert.Equal(Kekw, changes[0].EmoteId);
        Assert.False(changes[1].Succeeded);
        Assert.Equal("That name is already used.", changes[1].Message);
    }

    [Fact]
    public void WatchTicketAndMessageTypesMatchTheSocket()
    {
        var ticket = JsonSerializer.Deserialize<TicketBody>(
            Read("watch-ticket"),
            BotgeJson.Options);
        Assert.Equal("golden-watch-ticket", ticket?.Ticket);
        Assert.Equal("watching", WatchType("watch-watching"));
        Assert.Equal("changed", WatchType("watch-changed"));
        Assert.Equal("error", WatchType("watch-error"));
    }

    private static GameState State(string name)
    {
        var message = Assert.IsType<GameMessage.RoomState>(GameMessage.Parse(Read(name)));
        return message.Value;
    }

    /// <summary>
    /// The <c>type</c> the catalog socket branches on. It does not read an error message.
    /// </summary>
    private static string WatchType(string name)
    {
        using var document = JsonDocument.Parse(Read(name));
        var type = document.RootElement.GetProperty("type").GetString();
        Assert.NotNull(type);
        return type;
    }

    private static string Read(string name)
    {
        var directory = new DirectoryInfo(AppContext.BaseDirectory);
        while (
            directory is not null
            && !File.Exists(Path.Combine(directory.FullName, "Cargo.toml")))
        {
            directory = directory.Parent;
        }

        Assert.NotNull(directory);
        return File.ReadAllText(Path.Combine(
            directory.FullName,
            "tests",
            "fixtures",
            "wire",
            $"{name}.json"));
    }
}
