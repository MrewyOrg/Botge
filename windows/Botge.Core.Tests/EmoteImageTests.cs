using Xunit;

namespace Botge.Core.Tests;

public sealed class EmoteImageTests
{
    [Fact]
    public void CatalogPathsBecomeSevenTvCdnUrls()
    {
        const string webp = "/7tv-cdn/emote/abc/2x.webp";
        Assert.Equal("/7tv-cdn/emote/abc/2x.gif", EmoteImages.LoadPath(webp, isAnimated: true));
        Assert.Equal("/7tv-cdn/emote/abc/2x.png", EmoteImages.LoadPath(webp, isAnimated: false));
        Assert.Equal(
            "https://cdn.7tv.app/emote/abc/2x.gif",
            EmoteImages.RequestUrl(EmoteImages.LoadPath(webp, isAnimated: true))!.AbsoluteUri);
        Assert.Equal("/other/emote.png", EmoteImages.LoadPath("/other/emote.png", isAnimated: true));
        Assert.Equal(
            "/7tv-cdn/emote/abc/2x.gif?size=1",
            EmoteImages.LoadPath("/7tv-cdn/emote/abc/2x.webp?size=1", isAnimated: true));
        Assert.Null(EmoteImages.RequestUrl("emote/abc/2x.png"));
        Assert.Null(EmoteImages.RequestUrl("/7tv-cdn/../secret.png"));
        Assert.Null(EmoteImages.RequestUrl("/7tv-cdn\\emote.png"));
        Assert.Null(EmoteImages.RequestUrl("/cdn/emote/abc/2x.png"));
        Assert.Null(EmoteImages.RequestUrl("/7tv-cdn"));
        Assert.Null(EmoteImages.RequestUrl("/7tv-cdn/emote/abc/2x.avif"));
    }
}
