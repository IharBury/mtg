import Mtg.Engine.Game.Layers.Snapshot

/-!
# CR 113.7a / 613.1 LKI Snapshot Identity Proofs (`Mtg.Engine.Proofs.LayersSnapshot`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Game.snapshot` in `Layers/Snapshot.lean`:
- `snapshot_id_eq`
- `snapshot_owner_eq`.
-/

namespace Mtg.Engine
namespace Game

theorem snapshot_id_eq (g : Game) (o : GameObject) :
    (g.snapshot o).id = some o.id := rfl

theorem snapshot_owner_eq (g : Game) (o : GameObject) :
    (g.snapshot o).owner = o.owner := rfl

end Game
end Mtg.Engine
