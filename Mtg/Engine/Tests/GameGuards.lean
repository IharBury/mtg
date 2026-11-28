import Mtg.Engine.Game

/-!
# Game compile-time guards

Relocated out of precompiled `Mtg.Engine.Game` modules so `Game` builds
without elaboration-time `#guard` work on the critical path.
-/

/-! ### From `Mtg/Engine/Rng.lean` -/

namespace Mtg.Engine.Rng

#guard
  let (rng, a) := (Rng.ofSeed 1).shuffle (Array.range 5)
  a.size == 5 && a.toList.eraseDups.length == 5 && rng.state != 0

end Mtg.Engine.Rng

/-! ### From `Mtg/Engine/Deck.lean` -/

namespace Mtg.Engine

#guard Format.constructed.minDeckSize == 60
#guard Format.limited.minDeckSize == 40

end Mtg.Engine

/-! ### From `Mtg/Engine/Game/Status.lean` -/

namespace Mtg.Engine

#guard
  let s : Status := ({ damage := 3 } : Status).withCounterBag #[(.plusOnePlusOne, 2)]
  s.hasCounters && s.plusOnePlusOne == 2
#guard !({} : Status).hasCounters

end Mtg.Engine

/-! ### From `Mtg/Engine/Game/Object.lean` -/

namespace Mtg.Engine.GameObject

#guard
  let tok : GameObject :=
    { id := ⟨0⟩, printed := { name := "Wolf", types := #[], isToken := true },
      owner := ⟨0⟩, zone := .battlefield }
  tok.nameWithToken == "Wolf (token)"
#guard
  let card : GameObject :=
    { id := ⟨1⟩, printed := { name := "Grizzly Bears", types := #[] },
      owner := ⟨0⟩, zone := .battlefield }
  card.nameWithToken == "Grizzly Bears"

end Mtg.Engine.GameObject

/-! ### From `Mtg/Engine/Game/Start.lean` -/

namespace Mtg.Engine

#guard Format.constructed.minDeckSize == 60

end Mtg.Engine
