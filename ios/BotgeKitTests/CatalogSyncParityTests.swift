@testable import BotgeKit
import BotgeClientFFI
import Foundation
import Testing

struct CatalogSyncParityTests {
  private struct SyncTrace: Decodable {
    let name: String
    let steps: [SyncParityStep]
  }

  private struct Traces: Decodable {
    let syncTraces: [SyncTrace]
  }

  @Test
  func `catalog sync traces match parity vectors`() throws {
    let traces = try JSONDecoder().decode(
      Traces.self,
      from: SharedFixture.data("parity/catalog-sync-traces.json")
    )
    for trace in traces.syncTraces {
      let handle = CatalogSyncHandle()
      for step in trace.steps {
        try applySyncStep(step, on: handle, traceName: trace.name)
      }
    }
  }

  // swiftformat:disable acronyms
  private func applySyncStep(
    _ step: SyncParityStep,
    on handle: CatalogSyncHandle,
    traceName: String
  )
    throws
  {
    switch step.operation {
    case "selectGuild":
      let switched = try handle.selectGuild(guildId: #require(step.guildId))
      #expect(switched == step.expectedSwitched, "\(traceName)")
      #expect(handle.catalogEpoch() == step.expectedEpoch, "\(traceName)")
      if let expectedPendingNav = step.expectedPendingNav {
        #expect(handle.pendingNav() == expectedPendingNav, "\(traceName)")
      }

    case "beginCatalogLoad":
      #expect(handle.beginCatalogLoad() == step.expectedEpoch, "\(traceName)")

    case "applyCatalogPage":
      let page = CatalogPage(
        message: "ok",
        emotes: [],
        canManageEmotes: true,
        canComposeDiscovery: false
      )
      let applied = try handle.applyCatalogPage(epoch: #require(step.epoch), page: page)
      #expect(applied == step.expectedApplied, "\(traceName)")

    case "toggleSelect":
      let changed = try handle.toggleSelect(id: #require(step.emoteId))
      #expect(changed == step.expectedChanged, "\(traceName)")
      #expect(handle.selectedIds() == step.expectedSelected, "\(traceName)")

    case "applyBatchResult":
      let items = step.results.map { result in
        BotgeClientFFI.EmoteChange(
          emoteId: result.emoteId,
          ok: result.succeeded,
          message: result.message
        )
      }
      let summary = handle.applyBatchResult(results: items)
      #expect(summary.remainingSelected == step.expectedSelected, "\(traceName)")

    case "editSettings":
      handle.editSettings()
      #expect(handle.dirtySettings() == step.expectedDirty, "\(traceName)")

    case "saveOrDiscardSettings":
      let target = handle.saveOrDiscardSettings(proceedPending: step.proceedPending)
      #expect(target == step.expectedTarget, "\(traceName)")
      #expect(handle.guildId() == step.expectedGuild, "\(traceName)")
      #expect(handle.dirtySettings() == step.expectedDirty, "\(traceName)")
      if step.hasExpectedSelected {
        #expect(handle.selectedIds() == step.expectedSelected, "\(traceName)")
      }

    default:
      Issue.record("Unexpected sync op: \(step.operation)")
    }
  }
  // swiftformat:enable acronyms
}
