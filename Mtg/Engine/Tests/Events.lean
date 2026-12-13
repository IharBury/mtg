import Mtg.Engine.Tests.Events.Common
import Mtg.Engine.Tests.Events.Part0
import Mtg.Engine.Tests.Events.Part1
import Mtg.Engine.Tests.Events.Part2
import Mtg.Engine.Tests.Events.Part3a
import Mtg.Engine.Tests.Events.Part3b
import Mtg.Engine.Tests.Events.Part4
import Mtg.Engine.Tests.Events.Part5a
import Mtg.Engine.Tests.Events.Part5b
import Mtg.Engine.Tests.Events.Part6a
import Mtg.Engine.Tests.Events.Part6b
import Mtg.Engine.Tests.Events.Part7
import Mtg.Engine.Tests.Events.Part8
import Mtg.Engine.Tests.Events.Part10
import Mtg.Engine.Tests.Events.Part11
import Mtg.Engine.Tests.Events.Part14
import Mtg.Engine.Tests.Events.Part16
import Mtg.Engine.Tests.Events.Part19
import Mtg.Engine.Tests.Events.Part22
import Mtg.Engine.Tests.Events.Part25
import Mtg.Engine.Tests.Events.Part28a
import Mtg.Engine.Tests.Events.Part28b
import Mtg.Engine.Tests.Events.Part28c
import Mtg.Engine.Tests.Events.Part28d
import Mtg.Engine.Tests.Events.Part28e

/-!
# Game events

Umbrella module re-exporting the sharded `Mtg.Engine.Tests.Events.*` suites so
compile-time `#guard` checks elaborate in parallel across CPU cores.
-/
