import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Tests.Helpers
import Mtg.Engine.Tests.Turns
import Mtg.Engine.Tests.Mulligans
import Mtg.Engine.Tests.Activation
import Mtg.Engine.Tests.Auras
import Mtg.Engine.Tests.Combat
import Mtg.Engine.Tests.Equipment
import Mtg.Engine.Tests.Damage
import Mtg.Engine.Tests.AttackTriggers
import Mtg.Engine.Tests.Adventures
import Mtg.Engine.Tests.CastTriggers
import Mtg.Engine.Tests.Elves
import Mtg.Engine.Tests.Pathmaker
import Mtg.Engine.Tests.Fight
import Mtg.Engine.Tests.Removal
import Mtg.Engine.Tests.Abilities
import Mtg.Engine.Tests.Cycling
import Mtg.Engine.Tests.Targets
import Mtg.Engine.Tests.EffectsA
import Mtg.Engine.Tests.EffectsB
import Mtg.Engine.Tests.Marvel

/-!
# Demo gameplay fixtures

Narrow re-export barrel importing only the gameplay fixture modules referenced
by `Mtg/Demo/Check*.lean` and `Mtg/Demo/RenderTestsA.lean` / `RenderTestsB.lean`, so `MtgDemo` does
not wait on unrelated parser, effect, or set test suites.
-/
