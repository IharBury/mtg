import Mtg.Engine.Game.State.PermanentReducers
import Mtg.Engine.Game.State.PlayerReducers
import Mtg.Engine.Game.State.ZoneReducers

/-!
# Core `Game` Event Reducers Barrel (`Game.State.Reducers`)

Thin re-export barrel combining parallel `State.PermanentReducers`
(`applyContinuousEffectEvent`, `applyPermanentEvent`),
`State.PlayerReducers` (`applyDamageEvent`, `applyLifeEvent`,
`applyPlayerEvent`, `applyTriggerQueueEvent`), and `State.ZoneReducers`
(`applyZoneEvent`, `followMoved`, `followMovedToZone?`,
`followMovedWithOrigin?`, `followMilledPublic?`, `applyStackObjectEvent`,
`applyCombatEvent`).
-/
