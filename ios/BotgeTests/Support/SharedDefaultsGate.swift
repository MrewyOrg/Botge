import Testing

/// Serializes async tests that touch shared `UserDefaults.standard` keys.
@MainActor
enum SharedDefaultsGate {
  /// Whether a task currently owns the gate.
  private static var isLocked = false
  /// Queued waiters waiting to acquire the gate.
  private static var waiters: [CheckedContinuation<Void, Never>] = []

  /// Runs `body` while holding exclusive access to shared `UserDefaults.standard` keys.
  ///
  /// - Parameter body: Async work that reads or mutates shared defaults.
  /// - Returns: The value returned by `body`.
  /// - Throws: Any error thrown by `body`.
  static func withLock<T>(_ body: () async throws -> T) async rethrows -> T {
    while isLocked {
      await withCheckedContinuation { continuation in
        waiters.append(continuation)
      }
    }
    isLocked = true
    defer {
      isLocked = false
      if !waiters.isEmpty {
        waiters.removeFirst().resume()
      }
    }
    return try await body()
  }
}
