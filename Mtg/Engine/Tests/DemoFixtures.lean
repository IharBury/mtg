import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Tests.CoreSuites1
import Mtg.Engine.Tests.CoreSuites2
import Mtg.Engine.Tests.CoreSuites3
import Mtg.Engine.Tests.CoreSuites4

/-!
# Demo gameplay fixtures

Narrow re-export barrel importing only the gameplay fixture modules referenced
by `Mtg/Demo/Check*.lean` and `Mtg/Demo/RenderTestsA.lean` / `RenderTestsB.lean`, so `MtgDemo` does
not wait on unrelated parser, effect, or set test suites.
-/
