import Mtg.Engine.Card
import Mtg.Engine.Catalog

/-!
# Mystery Booster 2: Convention Edition Eternal catalog

Oracle characteristics for every unique playable card in
*Mystery Booster 2: Convention Edition Eternal* (EB2).
Each card is defined by its official Gatherer Oracle text, and every rules line
is modeled: no card keeps a line as printed text.

Source: Gatherer set `EB2` (https://gatherer.wizards.com/sets/EB2; 3 English
entries: `Mardu Outrider`, `Goblin Gang Leader`, and `Velukan Dragon`, all new
to the catalog). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def marduOutrider : CardDef :=
  fromOracle [
    "Mardu Outrider",
    "{1}{B}{B}",
    "Creature — Orc Warrior",
    "5/5",
    "As an additional cost to cast this spell, discard a card."
  ]

def goblinGangLeader : CardDef :=
  fromOracle [
    "Goblin Gang Leader",
    "{2}{R}{R}",
    "Creature — Goblin Warrior",
    "2/2",
    "When this creature enters, create two 1/1 red Goblin creature tokens."
  ]

def velukanDragon : CardDef :=
  fromOracle [
    "Velukan Dragon",
    "{5}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "Whenever this creature attacks or blocks, roll a six-sided die. This creature gets +X/+0 until end of turn, where X is the result minus 1."
  ]

/-- Every unique card in *Mystery Booster 2: Convention Edition Eternal* (EB2),
in collector-number order. -/
@[irreducible, noinline] def mysteryBooster2EternalCards : Array CardDef := #[
  marduOutrider,
  goblinGangLeader,
  velukanDragon
]

end Mtg.Engine.Catalog
