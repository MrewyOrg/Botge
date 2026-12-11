import Foundation

/// Reads the fixtures under `tests/fixtures/` that every Botge client checks.
enum SharedFixture {
  /// The bytes of a shared fixture.
  ///
  /// The repository root is the first folder above this file that holds `Cargo.toml`.
  ///
  /// - Parameter path: The path below `tests/fixtures/`, such as `game/guess-limit.json`.
  /// - Returns: The file's bytes.
  /// - Throws: `CocoaError` when no root is found or the file cannot be read.
  static func data(_ path: String) throws -> Data {
    var directory = URL(filePath: #filePath).deletingLastPathComponent()
    while !FileManager.default.fileExists(atPath: directory.appending(path: "Cargo.toml").path()) {
      let parent = directory.deletingLastPathComponent()
      guard parent != directory else {
        throw CocoaError(.fileNoSuchFile)
      }

      directory = parent
    }
    return try Data(contentsOf: directory.appending(path: "tests/fixtures/\(path)"))
  }
}
