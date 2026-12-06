using SkiaSharp;
using Xunit;

namespace Botge.App.Tests;

public sealed class EmoteFrameTests
{
    [Fact]
    public void DecodesAStillImageAndRejectsGarbage()
    {
        using var bitmap = new SKBitmap(2, 2);
        bitmap.Erase(SKColors.Red);
        using var image = SKImage.FromBitmap(bitmap);
        using var data = image.Encode(SKEncodedImageFormat.Png, 100);
        var still = EmoteFrames.Decode(data.ToArray(), animationsEnabled: false);
        var animated = EmoteFrames.Decode(data.ToArray(), animationsEnabled: true);
        Assert.Single(still);
        Assert.Equal(2, still[0].Width);
        Assert.Equal(2, still[0].Height);
        Assert.Equal(still[0].Width, animated[0].Width);
        Assert.Throws<ApiException>(() => EmoteFrames.Decode([1, 2, 3], animationsEnabled: true));
    }
}
