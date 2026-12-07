using System.Buffers;
using System.Diagnostics;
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
        Assert.Equal(0, still[0].DurationMilliseconds);
        Assert.Equal(still[0].Width, animated[0].Width);
        Assert.Throws<ApiException>(() => EmoteFrames.Decode(new byte[] { 1, 2, 3 }, animationsEnabled: true));
    }

    [Fact]
    public void DecodesAnimatedGifWithRequiredFramesAndRespectsAnimationFlag()
    {
        byte[] gif =
        [
            0x47, 0x49, 0x46, 0x38, 0x39, 0x61, // GIF89a
            0x02, 0x00, 0x02, 0x00, 0x80, 0x00, 0x00, // 2x2, 2-color GCT
            0xFF, 0x00, 0x00, 0x00, 0x00, 0xFF, // Red, Blue
            0x21, 0xFF, 0x0B, 0x4E, 0x45, 0x54, 0x53, 0x43, 0x41, 0x50, 0x45, 0x32, 0x2E, 0x30,
            0x03, 0x01, 0x00, 0x00, 0x00, // NETSCAPE2.0 loop
            0x21, 0xF9, 0x04, 0x04, 0x05, 0x00, 0x00, 0x00, // Frame 0: DoNotDispose, 50 ms
            0x2C, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x02, 0x00, 0x00, // 2x2 @ (0,0)
            0x02, 0x02, 0x84, 0x51, 0x00, // 4 pixels of color 0
            0x21, 0xF9, 0x04, 0x04, 0x06, 0x00, 0x00, 0x00, // Frame 1: DoNotDispose, 60 ms
            0x2C, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, // 1x1 @ (1,1)
            0x02, 0x02, 0x4C, 0x01, 0x00, // 1 pixel of color 1
            0x3B, // Trailer
        ];

        var animated = EmoteFrames.Decode(gif, animationsEnabled: true);
        Assert.Equal(2, animated.Count);
        Assert.Equal(50, animated[0].DurationMilliseconds);
        Assert.Equal(60, animated[1].DurationMilliseconds);
        Assert.Equal(2, animated[1].Width);
        Assert.Equal(2, animated[1].Height);

        // Frame 1 preserves Red at (0,0) from frame 0 and draws Blue at (1,1) (BGRA: B=255, R=0).
        var frame1 = animated[1].Bgra.Span;
        Assert.Equal(0, frame1[0]);
        Assert.Equal(255, frame1[2]);
        var bottomRightOffset = ((1 * 2) + 1) * 4;
        Assert.Equal(255, frame1[bottomRightOffset]);
        Assert.Equal(0, frame1[bottomRightOffset + 2]);

        var still = EmoteFrames.Decode(gif, animationsEnabled: false);
        Assert.Single(still);
    }

    [Fact]
    public void RejectsOversizedImageDimensions()
    {
        byte[] oversizedGif =
        [
            0x47, 0x49, 0x46, 0x38, 0x39, 0x61, // GIF89a
            0x88, 0x13, 0x01, 0x00, 0x80, 0x00, 0x00, // 5000x1, 2-color GCT
            0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF,
            0x2C, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00,
            0x02, 0x02, 0x44, 0x01, 0x00,
            0x3B,
        ];

        var error = Assert.Throws<ApiException>(() => EmoteFrames.Decode(oversizedGif, animationsEnabled: false));
        Assert.Equal(ApiFailure.Malformed, error.Failure);
    }

    [Fact]
    public void BlurSkipsTinyRadiiAndInvalidSizesAndBlursValidFrames()
    {
        var clear = new EmoteFrame(new byte[4 * 4 * 4], 4, 4, 0);
        Assert.Equal(clear, EmoteFrames.Blur(clear, 0.2f));

        var empty = new EmoteFrame(ReadOnlyMemory<byte>.Empty, 0, 4, 0);
        Assert.Equal(empty, EmoteFrames.Blur(empty, 4f));

        var zeroHeight = new EmoteFrame(ReadOnlyMemory<byte>.Empty, 4, 0, 0);
        Assert.Equal(zeroHeight, EmoteFrames.Blur(zeroHeight, 4f));

        var pixels = new byte[4 * 4 * 4];
        pixels[0] = 255;
        pixels[3] = 255;
        var blurred = EmoteFrames.Blur(new EmoteFrame(pixels, 4, 4, 0), 2f);
        Assert.Equal(4, blurred.Width);
        Assert.Equal(4, blurred.Height);
        Assert.Equal(pixels.Length, blurred.Bgra.Length);
    }

    [Fact]
    public void ScaleBlurSigmaNormalizesByEmoteSizeAndRejectsInvalidInputs()
    {
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(0.4f, 128, 128, 220f));
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(28f, 0, 128, 220f));
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(28f, -4, 128, 220f));
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(28f, 128, 0, 220f));
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(28f, 128, -4, 220f));
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(28f, 128, 128, 0f));
        Assert.Equal(0f, EmoteFrames.ScaleBlurSigma(28f, 128, 128, -10f));

        var sigma = EmoteFrames.ScaleBlurSigma(28f, 128, 96, 220f);
        Assert.Equal(28f * (128f / 220f) * 0.5f, sigma, precision: 4);
    }

    [Fact]
    public void DecodesNonArrayBackedMemory()
    {
        using var bitmap = new SKBitmap(2, 2);
        bitmap.Erase(SKColors.Blue);
        using var image = SKImage.FromBitmap(bitmap);
        using var data = image.Encode(SKEncodedImageFormat.Png, 100);
        using var owner = new CustomMemoryManager(data.ToArray());

        var frames = EmoteFrames.Decode(owner.Memory, animationsEnabled: false);
        Assert.Single(frames);
        Assert.Equal(2, frames[0].Width);
        Assert.Equal(2, frames[0].Height);
    }

    [Fact]
    public void FrameClockNormalizesDelaysReschedulesAndAdvancesAccurately()
    {
        Assert.Equal(100, EmoteFrameClock.NormalizeDurationMs(-5));
        Assert.Equal(100, EmoteFrameClock.NormalizeDurationMs(0));
        Assert.Equal(10, EmoteFrameClock.NormalizeDurationMs(5));
        Assert.Equal(45, EmoteFrameClock.NormalizeDurationMs(45));
        Assert.Equal(50, EmoteFrameClock.DurationTicks(50, 1000));
        Assert.Equal((long)(100 * (Stopwatch.Frequency / 1000.0)), EmoteFrameClock.DurationTicks(0));

        var clock = new EmoteFrameClock();
        clock.Reschedule(100, Array.Empty<EmoteFrame>(), 1000);
        Assert.False(clock.Advance(100, Array.Empty<EmoteFrame>(), 1000));

        EmoteFrame[] frames =
        [
            new EmoteFrame(new byte[4], 1, 1, 50),
            new EmoteFrame(new byte[4], 1, 1, 60),
            new EmoteFrame(new byte[4], 1, 1, 70),
        ];

        EmoteFrame[] singleFrame = [frames[0]];
        Assert.False(clock.Advance(200, singleFrame, 1000));

        clock.Reset(now: 1000, firstFrameDurationMs: frames[0].DurationMilliseconds, frequency: 1000);
        Assert.Equal(0, clock.Index);
        Assert.Equal(1050, clock.NextTick);
        Assert.False(clock.Advance(1049, frames, 1000));

        Assert.True(clock.Advance(1050, frames, 1000));
        Assert.Equal(1, clock.Index);
        Assert.Equal(1110, clock.NextTick);

        // Multi-step catch-up within half a second advances across two frames and wraps to index 0.
        Assert.True(clock.Advance(1180, frames, 1000));
        Assert.Equal(0, clock.Index);
        Assert.Equal(1230, clock.NextTick);

        // Large catch-up under half a second exceeding one full cycle clamps NextTick past now.
        EmoteFrame[] fastFrames =
        [
            new EmoteFrame(new byte[4], 1, 1, 10),
            new EmoteFrame(new byte[4], 1, 1, 10),
            new EmoteFrame(new byte[4], 1, 1, 10),
        ];
        clock.Reset(now: 2000, firstFrameDurationMs: 10, frequency: 1000);
        Assert.True(clock.Advance(2400, fastFrames, 1000));
        Assert.True(clock.NextTick > 2400);

        // Stale jump (> 0.5s behind) advances once and snaps relative to now.
        var staleNow = clock.NextTick + 600;
        Assert.True(clock.Advance(staleNow, fastFrames, 1000));
        Assert.Equal(staleNow + 10, clock.NextTick);

        var previousIndex = clock.Index;
        clock.Reschedule(now: 5000, frames, 1000);
        Assert.Equal(previousIndex, clock.Index);
        Assert.Equal(5000 + EmoteFrameClock.DurationTicks(frames[previousIndex].DurationMilliseconds, 1000), clock.NextTick);
    }

    private sealed class CustomMemoryManager(byte[] bytes) : MemoryManager<byte>
    {
        public override Span<byte> GetSpan() => bytes;

        public override MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();

        public override void Unpin()
        {
        }

        protected override void Dispose(bool disposing)
        {
        }
    }
}
