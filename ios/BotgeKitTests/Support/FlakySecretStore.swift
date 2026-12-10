import BotgeKit
import Foundation
import Security
import Synchronization

/// Keeps secrets in memory and refuses writes or deletes while told to, like a locked Keychain.
final class FlakySecretStore: SecretStore {
  /// The status the refused calls report.
  static let refusal: SecretStoreError = .init(status: errSecInteractionNotAllowed)

  private let memory: MemorySecretStore = .init()
  private let failures: Mutex<(writes: Bool, deletes: Bool)> = .init((false, false))

  /// Whether writes are refused.
  var failsWrites: Bool {
    get { failures.withLock { $0.writes } }
    set { failures.withLock { $0.writes = newValue } }
  }

  /// Whether deletes are refused.
  var failsDeletes: Bool {
    get { failures.withLock { $0.deletes } }
    set { failures.withLock { $0.deletes = newValue } }
  }

  deinit {
    // The in-memory secrets are released with the store.
  }

  func read(_ key: String) -> Data? {
    memory.read(key)
  }

  func write(_ value: Data, for key: String) throws(SecretStoreError) {
    if failsWrites {
      throw Self.refusal
    }
    memory.write(value, for: key)
  }

  func delete(_ key: String) throws(SecretStoreError) {
    if failsDeletes {
      throw Self.refusal
    }
    memory.delete(key)
  }
}
