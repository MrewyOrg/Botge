using SkiaSharp;

namespace Botge.Services;

/// <summary>One decoded emote frame.</summary>
/// <param name="Bgra">Premultiplied BGRA pixels, top to bottom.</param>
/// <param name="Width">The width in pixels.</param>
/// <param name="Height">The height in pixels.</param>
/// <param name="DurationMilliseconds">How long this frame stays up. Zero for a still image.</param>
public readonly record struct EmoteFrame(byte[] Bgra, int Width, int Height, int DurationMilliseconds);

/// <summary>Decodes animated WebP and GIF emotes. WinUI's image control shows only a still frame.</summary>
public static class EmoteFrames
{
    /// <summary>Decodes <paramref name="bytes"/>.</summary>
    /// <param name="bytes">The image file.</param>
    /// <param name="animationsEnabled">Whether later frames are kept. Windows turns this off with Animation effects.</param>
    /// <returns>At least one frame.</returns>
    /// <exception cref="ApiException">The file is not a decodable image.</exception>
    public static IReadOnlyList<EmoteFrame> Decode(ReadOnlyMemory<byte> bytes, bool animationsEnabled)
    {
        using var stream = new MemoryStream(bytes.ToArray());
        using var codec = SKCodec.Create(stream) ?? throw new ApiException(ApiFailure.Malformed, "The emote image could not be decoded.");
        var count = animationsEnabled ? Math.Max(codec.FrameCount, 1) : 1;
        var info = new SKImageInfo(codec.Info.Width, codec.Info.Height, SKColorType.Bgra8888, SKAlphaType.Premul);
        var frames = new List<EmoteFrame>(count);
        for (var index = 0; index < count; index++)
        {
            using var bitmap = new SKBitmap(info);
            var result = codec.GetPixels(info, bitmap.GetPixels(), new SKCodecOptions(index));
            if (result is not SKCodecResult.Success and not SKCodecResult.IncompleteInput)
            {
                throw new ApiException(ApiFailure.Malformed, "The emote image could not be decoded.");
            }

            var duration = codec.FrameInfo.Length > index ? codec.FrameInfo[index].Duration : 0;
            frames.Add(new EmoteFrame(bitmap.Bytes, bitmap.Width, bitmap.Height, duration));
        }

        return frames;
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
        System.Runtime.InteropServices.Marshal.Copy(
            frame.Bgra,
            0,
            bitmap.GetPixels(),
            Math.Min(frame.Bgra.Length, frame.Width * frame.Height * 4));
        using var surface = SKSurface.Create(info);
        using var filter = SKImageFilter.CreateBlur(radius, radius);
        using var paint = new SKPaint { ImageFilter = filter };
        surface.Canvas.DrawBitmap(bitmap, 0, 0, paint);
        using var image = surface.Snapshot();
        using var copy = new SKBitmap(info);
        return image.ReadPixels(copy.Info, copy.GetPixels(), copy.RowBytes, 0, 0)
            ? frame with { Bgra = copy.Bytes }
            : frame;
    }
}
