import Mtg.Engine.Game.Event
import Mtg.Engine.Game.State.Index
import Mtg.Engine.Game.State.Changes
import Mtg.Engine.Game.State.Core
import Mtg.Engine.Game.State.Reducers
import Mtg.Engine.Game.State.Queries

/-!
# Game state core barrel

Thin re-export barrel over the decomposed `Mtg.Engine.GameCore` state modules:
`State.Index`, `State.Changes`, `State.Core`, `State.Reducers`, and
`State.Queries` (plus `Game.Event`).
-/
