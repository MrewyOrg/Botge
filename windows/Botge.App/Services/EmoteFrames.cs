using SkiaSharp;

namespace Botge.Services;

/// <summary>One decoded emote frame.</summary>
/// <param name="Bgra">Premultiplied BGRA pixels, top to bottom.</param>
/// <param name="Width">The width in pixels.</param>
/// <param name="Height">The height in pixels.</param>
/// <param name="DurationMilliseconds">How long this frame stays up. Zero for a still image.</param>
public readonly record struct EmoteFrame(
    ReadOnlyMemory<byte> Bgra,
    int Width,
    int Height,
    int DurationMilliseconds);

/// <summary>Decodes animated WebP and GIF emotes. WinUI's image control shows only a still frame.</summary>
public static class EmoteFrames
{
    private const int MaxDimension = 4096;
    private const long MaxPixels = 4096L * 4096L;
    private const int MaxFrames = 512;

    /// <summary>Decodes <paramref name="bytes"/>.</summary>
    /// <param name="bytes">The image file.</param>
    /// <param name="animationsEnabled">Whether later frames are kept. Windows turns this off with Animation effects.</param>
    /// <returns>At least one frame.</returns>
    /// <exception cref="ApiException">The file is not a decodable image.</exception>
    public static IReadOnlyList<EmoteFrame> Decode(ReadOnlyMemory<byte> bytes, bool animationsEnabled)
    {
        using var stream = new MemoryStream(bytes.ToArray());
        using var codec = SKCodec.Create(stream, out var createResult);
        if (createResult != SKCodecResult.Success)
        {
            throw new ApiException(ApiFailure.Malformed, "The emote image could not be decoded.");
        }
        var width = codec.Info.Width;
        var height = codec.Info.Height;
        if (width <= 0 || height <= 0 || width > MaxDimension || height > MaxDimension || (long)width * height > MaxPixels)
        {
            throw new ApiException(ApiFailure.Malformed, "The emote image dimensions are invalid.");
        }

        var count = animationsEnabled ? Math.Clamp(codec.FrameCount, 1, MaxFrames) : 1;
        var info = new SKImageInfo(width, height, SKColorType.Bgra8888, SKAlphaType.Premul);
        var frames = new List<EmoteFrame>(count);
        for (var index = 0; index < count; index++)
        {
            using var bitmap = new SKBitmap(info);
            var requiredFrame = codec.FrameInfo.Length > index ? codec.FrameInfo[index].RequiredFrame : -1;
            if (requiredFrame >= 0 && requiredFrame < frames.Count)
            {
                var prior = frames[requiredFrame].Bgra.Span;
                var target = bitmap.GetPixelSpan();
                prior[..Math.Min(prior.Length, target.Length)].CopyTo(target);
            }

            var options = requiredFrame >= 0
                ? new SKCodecOptions(index, requiredFrame)
                : new SKCodecOptions(index);
            var result = codec.GetPixels(info, bitmap.GetPixels(), options);
            if (result is not SKCodecResult.Success and not SKCodecResult.IncompleteInput)
            {
                throw new ApiException(ApiFailure.Malformed, "The emote image could not be decoded.");
            }

            var duration = codec.FrameInfo.Length > index ? codec.FrameInfo[index].Duration : 0;
            frames.Add(new EmoteFrame(bitmap.Bytes, bitmap.Width, bitmap.Height, duration));
        }

        return frames;
    }

    /// <summary>Scales a stage-space blur radius into native emote pixel sigma.</summary>
    /// <param name="displayRadius">Blur radius calibrated for a CSS-sized display box.</param>
    /// <param name="width">Native frame width in pixels.</param>
    /// <param name="height">Native frame height in pixels.</param>
    /// <param name="displaySize">Rendered stage box size in DIPs.</param>
    /// <returns>The Gaussian blur sigma in native emote pixels, or <c>0</c> when inactive or invalid.</returns>
    public static float ScaleBlurSigma(float displayRadius, int width, int height, float displaySize = 240f)
    {
        if (displayRadius < 0.5f || width <= 0 || height <= 0 || displaySize <= 0f)
        {
            return 0f;
        }

        return displayRadius * (Math.Max(width, height) / displaySize) * 0.5f;
    }

    /// <summary>Returns a blurred copy. A radius under half a pixel returns <paramref name="frame"/>.</summary>
    /// <param name="frame">The clear frame.</param>
    /// <param name="radius">The blur radius in pixels.</param>
    /// <returns>The blurred frame.</returns>
    public static EmoteFrame Blur(EmoteFrame frame, float radius)
    {
        if (radius < 0.5f || frame.Width <= 0 || frame.Height <= 0)
        {
            return frame;
        }

        var info = new SKImageInfo(frame.Width, frame.Height, SKColorType.Bgra8888, SKAlphaType.Premul);
        using var bitmap = new SKBitmap(info);
        var source = frame.Bgra.Span;
        var destination = bitmap.GetPixelSpan();
        source[..Math.Min(source.Length, destination.Length)].CopyTo(destination);

        using var surface = SKSurface.Create(info);
        using var filter = SKImageFilter.CreateBlur(radius, radius, SKShaderTileMode.Clamp);

        using var paint = new SKPaint { ImageFilter = filter };
        surface.Canvas.DrawBitmap(bitmap, 0, 0, SKSamplingOptions.Default, paint);
        using var image = surface.Snapshot();
        using var copy = new SKBitmap(info);
        return image.ReadPixels(copy.Info, copy.GetPixels(), copy.RowBytes, 0, 0)
            ? frame with { Bgra = copy.Bytes }
            : frame;
    }
}
