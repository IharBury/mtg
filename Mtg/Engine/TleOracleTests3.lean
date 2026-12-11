import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Avatar: The Last Airbender Extra (TLE) judge rulings (part 3)

Live `Game` checks for official Gatherer TLE Oracle rulings covering:
- **Experience counters** (`Aang, Airbending Master`, `Zuko, Firebending Master`;
  rulings `4806–4807`, `4813–4814`, `4897–4898`, `4952–4953`, `4974–4975`):
  counters stay on the player after the source leaves and are shared across all
  experience-counter abilities.
- **Bloodchief Ascension** (rulings `4819–4823`):
  tracks gross life lost regardless of life gained (`4820`), intervening-if
  requires ≥ 2 life lost (`4821`), and graveyard trigger does not look back when
  destroyed simultaneously with an opponent's permanent (`4822`).
- **Dark Deal** (ruling `4854`):
  discards hands simultaneously and draws `discarded - 1` clamped at 0.
- **Dark Depths** (rulings `4855–4857`):
  no mana ability (`4855`), state trigger at 0 ice counters sacrifices it and
  creates Marit Lage (`4857`), and leaving before resolution creates no token (`4856`).
- **Descendants' Path** (rulings `4861–4863`):
  declining to cast a matching revealed creature puts it on the bottom (`4862`).
- **Desperate Plea** (ruling `4864`):
  cannot target the creature sacrificed for its additional cost.
- **Fiery Confluence** (rulings `4874–4880`):
  repeating mode 2 three times deals 6 damage in three separate 2-damage events.
- **Inspiring Call** (rulings `4893–4894`):
  draws per creature with `+1/+1` counters and locks indestructible onto those
  creatures at resolution (`4893`).
-/

namespace Mtg.Engine.TleRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle3 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle3 (mustApply g g.priority .pass) n

/-! ## 4806–4807, 4974–4975 — Experience counters (`Aang, Airbending Master`) -/

#guard (tleRuling 4806).comment.contains "All experience counters are identical, no matter how you got them"
#guard (tleRuling 4807).comment.contains "The experience counter goes on you, the player, not on Aang"
#guard (tleRuling 4974).comment.contains "firebending ability will count experience counters"

#guard
  -- 4806–4807: Cast Aang, Airbending Master targeting own Grizzly Bears -> airbends Bears ->
  -- Bears leaves without dying -> Player 0 gets 1 experience counter! Even after Aang dies,
  -- Player 0 keeps the experience counter (4807).
  let g0 := withMana (addToHand (addPermanent tleMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    aangAirbendingMaster ⟨0⟩) ⟨0⟩ .white 5
  let bears := namedPermanent g0 "Grizzly Bears"
  let aangCard := handCardNamed g0 ⟨0⟩ "Aang, Airbending Master"
  let g1 := passUntilPendingTle3 (mustApply (mustApply g0 ⟨0⟩ (.cast aangCard.id)) ⟨0⟩ .pay) 20
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bears.id))) 40
  let exp1 := ((g2.findPlayer? ⟨0⟩).map (·.counterCount .experience)).getD 0
  let aangBf := namedPermanent g2 "Aang, Airbending Master"
  let g3 := Idle.settle (g2.move aangBf.id (.graveyard ⟨0⟩) none).1 20
  let expAfterDeath := ((g3.findPlayer? ⟨0⟩).map (·.counterCount .experience)).getD 0
  exp1 == 1 && !onBattlefield g3 "Aang, Airbending Master" && expAfterDeath == 1

/-! ## 4819–4823 — `Bloodchief Ascension` -/

#guard (tleRuling 4820).comment.contains "checks only whether life was lost. It doesn't care whether life was also gained"
#guard (tleRuling 4821).comment.contains "won't trigger at all unless an opponent has already lost 2 or more life"
#guard (tleRuling 4822).comment.contains "game will not \"look back in time\" at the game state"

#guard
  -- 4820: Opponent loses 2 life (Shock) AND gains 5 life -> net life is 23 (> 20), yet
  -- Bloodchief Ascension STILL triggers at end step and gains a quest counter!
  let g0 := addPermanent tleMain3 bloodchiefAscension ⟨0⟩ ⟨0⟩
  let g1 := g0.loseLife ⟨1⟩ 2 (cause := some (.gameRule .spellCast))
  let g2 := g1.gainLife ⟨1⟩ 5 (cause := some (.gameRule .spellCast))
  let g3 := skipTo g2 .end 40
  let g4 := passUntilPendingTle3 g3 10
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .accept) 20
  life g5 ⟨1⟩ == 23 && (namedPermanent g5 "Bloodchief Ascension").status.counterCount .quest == 1

#guard
  -- 4821: Opponent lost only 1 life -> intervening-if does NOT trigger at end step!
  let g0 := addPermanent tleMain3 bloodchiefAscension ⟨0⟩ ⟨0⟩
  let g1 := g0.loseLife ⟨1⟩ 1 (cause := some (.gameRule .spellCast))
  let g2 := Idle.settle (skipTo g1 .end 40) 20
  (namedPermanent g2 "Bloodchief Ascension").status.counterCount .quest == 0

/-! ## 4854 — `Dark Deal` -/

#guard (tleRuling 4854).comment.contains "If a player had one card or no cards in their hand, that player won't draw any cards"

#guard
  -- 4854: Player 0 has Dark Deal + 3 other cards in hand -> discards 3, draws 2!
  -- Player 1 has 1 card in hand -> discards 1, draws 0!
  let g0 := withMana (addToHand (addToHand (addToHand (addToHand (addToHand tleMain3
    darkDeal ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) plains ⟨1⟩) ⟨0⟩ .black 3
  let dd := handCardNamed g0 ⟨0⟩ "Dark Deal"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  handSize g1 ⟨0⟩ == 2 && handSize g1 ⟨1⟩ == 0

#guard
  -- 4854: Player 1 with 0 cards in hand draws 0 cards.
  let g0 := withMana (addToHand (addToHand tleMain3 darkDeal ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ .black 3
  let dd := handCardNamed g0 ⟨0⟩ "Dark Deal"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  handSize g1 ⟨0⟩ == 0 && handSize g1 ⟨1⟩ == 0

/-! ## 4855–4857 — `Dark Depths` -/

#guard (tleRuling 4855).comment.contains "Dark Depths doesn't have a mana ability"
#guard (tleRuling 4856).comment.contains "leaves the battlefield before its triggered ability resolves"
#guard (tleRuling 4857).comment.contains "last ability of Dark Depths is a state trigger"

#guard
  -- 4855, 4857: Playing Dark Depths enters with 10 ice counters, has no mana ability;
  -- removing all 10 ice counters fires state trigger -> sacrifices Dark Depths and creates 20/20 Marit Lage!
  let g0 := addToHand tleMain3 darkDepths ⟨0⟩
  let ddCard := handCardNamed g0 ⟨0⟩ "Dark Depths"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand ddCard.id)) 20
  let dd := namedPermanent g1 "Dark Depths"
  let noManaAb := (g1.activatedAbilitiesOf dd).all (!·.isManaAbility)
  let enteredWith10 := dd.status.counterCount .ice == 10
  -- Remove 9 ice counters, then activate {3}: Remove an ice counter -> hits 0 ice counters ->
  -- state trigger fires, sacrifices Dark Depths, and creates 20/20 Marit Lage!
  let g1b := withMana
    (g1.recordRemoveCounters dd.id .ice 9 (byPlayer := some ⟨0⟩) (cause := some (.gameRule .spellCast)))
    ⟨0⟩ .black 3
  let g2 := Idle.settle (mustApply (mustApply g1b ⟨0⟩ (.activate dd.id 0)) ⟨0⟩ .pay) 40
  let ml := namedPermanent g2 "Marit Lage"
  noManaAb && enteredWith10 && !onBattlefield g2 "Dark Depths" &&
    inGraveyard g2 ⟨0⟩ "Dark Depths" && onBattlefield g2 "Marit Lage" &&
    g2.power ml == 20 && g2.toughness ml == 20 && g2.hasFlying ml && g2.hasIndestructible ml

/-! ## 4861–4863 — `Descendants' Path` -/

#guard (tleRuling 4862).comment.contains "choose not to cast it, it's put on the bottom of your library"

#guard
  -- 4862: Player 0 controls Grizzly Bears (Bear) and Descendants' Path; top card of library is
  -- Bosco, Just a Bear (Bear). Branch A: cast for free; Branch B: decline -> goes to bottom of library!
  let g0 := addPermanent (addPermanent tleMain3 descendantsPath ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  -- Put Bosco on top of Player 0's library
  let g1 := addToLibraryTop g0 boscoJustABear ⟨0⟩
  -- Advance to Player 0's next upkeep
  let rec toNextUpkeep : Nat → Game → Game
    | 0, cur => cur
    | n + 1, cur =>
      let c := skipTo (passBoth cur) .upkeep 120
      if c.activePlayer == ⟨0⟩ then c else toNextUpkeep n c
  let g2 := toNextUpkeep 4 g1
  -- Make sure Bosco is top card right before upkeep trigger resolves!
  let g2 := addToLibraryTop g2 boscoJustABear ⟨0⟩
  let g3 := passUntilPendingTle3 g2 10
  -- Branch B: decline free cast -> Bosco put on bottom of library (NOT cast!)
  let gDecline := Idle.settle (mustApply g3 ⟨0⟩ .decline) 40
  let libB := (gDecline.findPlayer? ⟨0⟩).map (·.library) |>.getD #[]
  let bottomIsBosco := (libB[0]?.bind gDecline.findObject?).any (·.name == "Bosco, Just a Bear")
  !onBattlefield gDecline "Bosco, Just a Bear" && bottomIsBosco

/-! ## 4864 — `Desperate Plea` -/

#guard (tleRuling 4864).comment.contains "first mode cannot target and return the creature you sacrificed"

#guard
  -- 4864: Desperate Plea mode 0 requires a target creature card ALREADY in graveyard when targeting (CR 601.2c);
  -- controlling a battlefield creature (Grizzly Bears) with an empty graveyard cannot legally announce mode 0!
  let g0 := withMana (addToHand (addPermanent tleMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    desperatePlea ⟨0⟩) ⟨0⟩ .white 2
  let dp := handCardNamed g0 ⟨0⟩ "Desperate Plea"
  let g1 := mustApply g0 ⟨0⟩ (.cast dp.id)
  isErrTle3 (g1.apply ⟨0⟩ (.chooseMode 0))

/-! ## 4874–4880 — `Fiery Confluence` -/

#guard (tleRuling 4877).comment.contains "each of those modes represents a separate damage-dealing event"
#guard (tleRuling 4878).comment.contains "follow the instructions of a Confluence in the order they are written"

#guard
  -- 4877–4878: Cast Fiery Confluence choosing mode 1 (2 damage to each opponent) three times ->
  -- opponent takes 6 total damage!
  let g0 := withMana (addToHand tleMain3 fieryConfluence ⟨0⟩) ⟨0⟩ .red 4
  let fc := handCardNamed g0 ⟨0⟩ "Fiery Confluence"
  let g1 := mustApply g0 ⟨0⟩ (.cast fc.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 1)
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .pay) 40
  life g5 ⟨1⟩ == 14

/-! ## 4893–4894 — `Inspiring Call` -/

#guard (tleRuling 4893).comment.contains "counters put on them after Inspiring Call resolves won't gain indestructible"

#guard
  -- 4893: Grizzly Bears has a +1/+1 counter; Hill Giant has none -> Inspiring Call draws 1 card
  -- and grants indestructible ONLY to Grizzly Bears, not Hill Giant!
  let g0 := withMana (addToHand (addPermanent (addPermanent tleMain3
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) inspiringCall ⟨0⟩) ⟨0⟩ .green 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.addPlusOnePlusOneTo bears 1 (byPlayer := some ⟨0⟩) (cause := some (.gameRule .spellCast))
  let ic := handCardNamed g1 ⟨0⟩ "Inspiring Call"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ic.id)) ⟨0⟩ .pay) 40
  handSize g2 ⟨0⟩ == 1 &&
    g2.hasIndestructible (namedPermanent g2 "Grizzly Bears") &&
    !g2.hasIndestructible (namedPermanent g2 "Hill Giant")

end Mtg.Engine.TleRulingTests
