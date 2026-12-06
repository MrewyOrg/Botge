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

    [Fact]
    public void BlurSkipsTinyRadiiAndInvalidSizesAndBlursValidFrames()
    {
        var clear = new EmoteFrame(new byte[4 * 4 * 4], 4, 4, 0);
        Assert.Equal(clear, EmoteFrames.Blur(clear, 0.2f));

        var empty = new EmoteFrame([], 0, 4, 0);
        Assert.Equal(empty, EmoteFrames.Blur(empty, 4f));

        var pixels = new byte[4 * 4 * 4];
        pixels[0] = 255;
        pixels[3] = 255;
        var blurred = EmoteFrames.Blur(new EmoteFrame(pixels, 4, 4, 0), 2f);
        Assert.Equal(4, blurred.Width);
        Assert.Equal(4, blurred.Height);
        Assert.Equal(pixels.Length, blurred.Bgra.Length);
    }
}
