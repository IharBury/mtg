import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Special Guests (SPG) judge rulings (part 4)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Eerie Ultimatum` (`2177–2180`)
- `Deafening Silence` (`2192–2194`)
- `Nexus of Fate` (`2199`)
- `Paradox Haze` (`2200–2203`)
- `Magus of the Moon` (`2204–2208`)
- `Burgeoning` (`2209`)
- `Mistbind Clique` (`2210`)
- `Painter's Servant` (`2228–2233`)
- `Sylvan Library` (`2256–2262`)
- `Codie, Vociferous Codex` (`2265–2274`)
- `Library of Leng` (`2275–2283`)
- `Flesh Duplicate` (`2287–2288`)
- `Consign to Memory` (`2289`)
- `Necrodominance` (`2305–2309`)
-/

namespace Mtg.Engine.SpgRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 2177–2180 — `Eerie Ultimatum`
-/

#guard (spgRuling 2177).comment.contains "permanent cards to return"

/- Rulings 2177–2180: Eerie Ultimatum returns any number of permanent cards with
different names from your graveyard to the battlefield (rejecting two copies of
the same card name, accepting distinct names). -/
#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard spgMain grizzlyBears ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := addToHand (withWhiteMana (withBlackMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 3) ⟨0⟩ 2) eerieUltimatum ⟨0⟩
  let eu := handCardNamed g0 ⟨0⟩ "Eerie Ultimatum"
  let bears := ((g0.player ⟨0⟩).graveyard.filter fun id => (g0.findObject? id).any (·.name == "Grizzly Bears"))
  let giant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast eu.id)) ⟨0⟩ .pay)
  -- Choosing two Grizzly Bears is rejected (must have different names)
  let rejectDupName := !(g1.apply ⟨0⟩ (.choosePermanents bears)).isOk
  -- Choosing one Grizzly Bears and one Hill Giant succeeds!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bears[0]!, giant.id])) 20
  rejectDupName && onBattlefield g2 "Grizzly Bears" && onBattlefield g2 "Hill Giant"

/-!
## 2192–2194 — `Deafening Silence`
-/

#guard (spgRuling 2192).comment.contains "noncreature"

/- Rulings 2192–2194: While Deafening Silence is on the battlefield, a player
can cast at most one noncreature spell each turn, while creature spells are not
restricted. -/
#guard
  let g0 := addPermanent spgMain deafeningSilence ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (withGreenMana (withRedMana g0 ⟨0⟩ 4) ⟨0⟩ 4)
    shock ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨0⟩
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  -- Second noncreature spell (Shock) is forbidden this turn
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let blocksSecondNoncreature := !(g1.apply ⟨0⟩ (.cast sh2.id)).isOk
  -- Creature spell (Grizzly Bears) is still legal!
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let allowsCreature := (g1.apply ⟨0⟩ (.cast bear.id)).isOk
  blocksSecondNoncreature && allowsCreature

/-!
## 2199 — `Nexus of Fate`
-/

#guard (spgRuling 2199).comment.contains "Nexus of Fate"

/- Ruling 2199: Casting Nexus of Fate grants an extra turn AND shuffles Nexus
of Fate into its owner's library instead of putting it into the graveyard;
discarding Nexus of Fate from hand also shuffles it into library instead of graveyard. -/
#guard
  let g0 := addToHand (withBlueMana spgMain ⟨0⟩ 7) nexusOfFate ⟨0⟩
  let nf := handCardNamed g0 ⟨0⟩ "Nexus of Fate"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nf.id)) ⟨0⟩ .pay) 20
  let castShuffled := g1.extraTurns.any (·.player == ⟨0⟩) &&
    !inGraveyard g1 ⟨0⟩ "Nexus of Fate" &&
    (g1.player ⟨0⟩).library.any fun id => (g1.findObject? id).any (·.name == "Nexus of Fate")
  -- Discarding Nexus of Fate also shuffles it into library instead of graveyard
  let gD0 := addToHand spgMain nexusOfFate ⟨0⟩
  let nfD := handCardNamed gD0 ⟨0⟩ "Nexus of Fate"
  let gD1 := Idle.settle (gD0.discardFromHand ⟨0⟩ nfD.id) 20
  let discardShuffled := !inGraveyard gD1 ⟨0⟩ "Nexus of Fate" &&
    (gD1.player ⟨0⟩).library.any fun id => (gD1.findObject? id).any (·.name == "Nexus of Fate")
  castShuffled && discardShuffled

/-!
## 2200–2203 — `Paradox Haze`
-/

#guard (spgRuling 2200).comment.contains "upkeep"

/- Rulings 2200–2203: Paradox Haze enchanting Player 0 triggers only at the
beginning of Player 0's first upkeep each turn, creating one additional upkeep
step after it — so an upkeep trigger ("At the beginning of your upkeep, you gain 1 life")
fires TWICE per turn, not infinitely. -/
#guard
  let upkeepGain := fromOracle ["Upkeep Well", "{1}", "Artifact", "At the beginning of your upkeep, you gain 1 life."]
  let g0 := addPermanent (addPermanent spgMain paradoxHaze ⟨0⟩ ⟨0⟩) upkeepGain ⟨0⟩ ⟨0⟩
  let ph := namedPermanent g0 "Paradox Haze"
  let g0 := g0.attachAuraToPlayer ph ⟨0⟩
  let life0 := (g0.player ⟨0⟩).life
  -- Advance past this turn and Player 1's turn to Player 0's next precombatMain
  let gNextP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let gNextP0 := skipTo (skipTo gNextP1 .end 40) .precombatMain 80
  (gNextP0.player ⟨0⟩).life == life0 + 2

/-!
## 2204–2208 — `Magus of the Moon`
-/

#guard (spgRuling 2204).comment.contains "nonbasic land"

/- Rulings 2204–2208: Magus of the Moon turns nonbasic lands (e.g. Secluded
Courtyard) into Mountains with intrinsic `{T}: Add {R}` and removes their
printed abilities, while basic lands (e.g. Plains) remain unaffected. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent spgMain magusOfTheMoon ⟨0⟩ ⟨0⟩)
    secludedCourtyard ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let sc := namedPermanent g0 "Secluded Courtyard"
  let pl := namedPermanent g0 "Plains"
  let scIsMountain := g0.hasSubtype sc .mountain && !(g0.apply ⟨0⟩ (.tapForMana sc.id .colorless)).isOk
  let gTapR := mustApply g0 ⟨0⟩ (.tapForMana sc.id (.colored .red))
  let tapsForRed := (gTapR.player ⟨0⟩).manaPool.get (.colored .red) == 1
  let plainsUnchanged := g0.hasSubtype pl .plains && !g0.hasSubtype pl .mountain
  scIsMountain && tapsForRed && plainsUnchanged

/-!
## 2209 — `Burgeoning`
-/

#guard (spgRuling 2209).comment.contains "land"

/- Ruling 2209: Whenever an opponent plays a land, Burgeoning triggers and lets
you put a land card from your hand onto the battlefield. -/
#guard
  let g0 := addPermanent (addToHand spgMain forest ⟨0⟩) burgeoning ⟨0⟩ ⟨0⟩
  let gP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let gP1 := addToHand gP1 mountain ⟨1⟩
  let mtn := handCardNamed gP1 ⟨1⟩ "Mountain"
  let g1 := mustApply gP1 ⟨1⟩ (.playLand mtn.id)
  -- Burgeoning triggers for Player 0; resolve trigger and choose Forest from hand
  let g2 := passBoth g1
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id])) 20
  (g3.permanentsOf ⟨0⟩).any (·.name == "Forest")

/-!
## 2210 — `Mistbind Clique`
-/

#guard (spgRuling 2210).comment.contains "Champion"

/- Ruling 2210: Mistbind Clique entering champions another Faerie you control,
exiling it and triggering to tap all lands target player controls; when Mistbind
Clique leaves the battlefield, the championed Faerie returns via its leaves trigger. -/
#guard
  let faerie := fromOracle ["Test Faerie", "{U}", "Creature — Faerie", "1/1"]
  let murder := fromOracle ["Murder Clique", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent (addPermanent (addPermanent spgMain faerie ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (withBlueMana (withBlackMana g0 ⟨0⟩ 2) ⟨0⟩ 4) mistbindClique ⟨0⟩) murder ⟨0⟩
  let mc := handCardNamed g0 ⟨0⟩ "Mistbind Clique"
  -- Cast Mistbind Clique -> resolve spell -> resolve Champion ETB trigger -> accept and exile Test Faerie
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay))
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g2 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => mustApply g2 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g2
  -- "When a Faerie is championed with this creature, tap all lands target player controls" triggers!
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := Idle.settle g3 20
  let tappedOppLands :=
    (g4.permanentsOf ⟨1⟩).all (fun o => !g4.isLand o || o.status.tapped) &&
    !onBattlefield g4 "Test Faerie" &&
    (g4.zoneObjects .exile).any (·.name == "Test Faerie")
  -- Destroy Mistbind Clique -> LTB champion trigger returns Test Faerie to the battlefield!
  let clique := namedPermanent g4 "Mistbind Clique"
  let murd := handCardNamed g4 ⟨0⟩ "Murder Clique"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨0⟩ murd.id (.permanent clique.id)) ⟨0⟩ .pay) 20
  let returnedFaerie := onBattlefield g5 "Test Faerie" && !onBattlefield g5 "Mistbind Clique"
  tappedOppLands && returnedFaerie

/-!
## 2228–2233 — `Painter's Servant`
-/

#guard (spgRuling 2228).comment.contains "every card in every game zone"

/- Rulings 2228–2233: Painter's Servant chooses a color (blue) on entry; all
cards/permanents/spells everywhere (including colorless artifacts and green
creatures in hand/battlefield/graveyard) become blue in addition to their other colors. -/
#guard
  let g0 := addPermanent (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4) paintersServant ⟨0⟩)
    grizzlyBears ⟨0⟩) manaCrypt ⟨0⟩ ⟨0⟩
  let ps := handCardNamed g0 ⟨0⟩ "Painter's Servant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1) -- blue
  let crypt := namedPermanent g2 "Mana Crypt"
  let bearHand := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let psObj := namedPermanent g2 "Painter's Servant"
  (g2.colors crypt).contains .blue &&
    (g2.colors bearHand).contains .blue && (g2.colors bearHand).contains .green &&
    (g2.colors psObj).contains .blue

/-!
## 2256–2262 — `Sylvan Library`
-/

#guard (spgRuling 2256).comment.contains "normal draw"

private def runUntilSylvanChoice (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => g
    | _ => runUntilSylvanChoice (applyIdle g) n

/- Rulings 2256–2262: At the beginning of your draw step (after your normal draw),
Sylvan Library lets you draw 2 additional cards, choose 2 cards drawn this turn,
and for each either pay 4 life or put it back on top of your library. -/
#guard
  let g0 := addPermanent spgMain sylvanLibrary ⟨0⟩ ⟨0⟩
  let gP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  -- Advance to Player 0's next draw step where Sylvan Library's trigger resolves
  let gDraw := runUntilSylvanChoice (skipTo gP1 .end 40) 80
  let life0 := (gDraw.player ⟨0⟩).life
  let hand0 := handSize gDraw ⟨0⟩
  -- Accept drawing 2 additional cards
  let g1 := mustApply gDraw ⟨0⟩ .accept
  let handAfterDraw := handSize g1 ⟨0⟩
  -- Choose 2 of the cards drawn this turn; pay 4 life for card 1, decline (put on top) for card 2
  let cands := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents (cands.extract 0 2))
  let g3 := mustApply g2 ⟨0⟩ .accept   -- pay 4 life for first card
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .decline) 20 -- put second card on top of library
  handAfterDraw == hand0 + 2 &&
    (g4.player ⟨0⟩).life == life0 - 4 &&
    handSize g4 ⟨0⟩ == handAfterDraw - 1

/-!
## 2265–2274 — `Codie, Vociferous Codex`
-/

#guard (spgRuling 2266).comment.contains "permanent spell"
#guard (spgRuling 2268).comment.contains "mana ability"
#guard (spgRuling 2270).comment.contains "not cast immediately"

/- Rulings 2266–2270:
- While you control Codie, you can't cast permanent spells (e.g. Grizzly Bears),
  but you CAN cast instants/sorceries (e.g. Divination).
- Codie's `{4}, {T}` is a mana ability that adds `{W}{U}{B}{R}{G}` and sets up
  the delayed trigger for the next spell you cast this turn: when you cast a 3-MV
  sorcery, Codie exiles from library until an instant/sorcery with MV < 3 (Shock),
  granting permission to cast it until end of turn without paying its mana cost. -/
#guard
  let div3 := fromOracle ["Three MV Sorcery", "{2}{U}", "Sorcery", "Draw a card."]
  let g0 := addPermanent (addToHand (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4)
    grizzlyBears ⟨0⟩) div3 ⟨0⟩) plains ⟨0⟩) codieVociferousCodex ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) grizzlyBears ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let cantCastPerm := !(g0.apply ⟨0⟩ (.cast bear.id)).isOk
  -- Activate Codie's {4}, {T} mana ability -> resolves immediately without using stack!
  let codie := namedPermanent g0 "Codie, Vociferous Codex"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility codie.id 0
    #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green])
  let manaAddedImmediate := g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.total == 5
  -- Cast 3-MV sorcery -> Codie's delayed trigger resolves BEFORE it, exiling Bear + Shock,
  -- bottoming Bear and leaving Shock in exile playable for free until end of turn!
  let d3 := handCardNamed g1 ⟨0⟩ "Three MV Sorcery"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast d3.id)) ⟨0⟩ .pay) 30
  let exShock? := (g2.zoneObjects .exile).find? (·.name == "Shock")
  let shockFreeInExile := exShock?.any fun o =>
    (g2.activePlayPermissions o).any (·.withoutManaCost)
  cantCastPerm && manaAddedImmediate && shockFreeInExile

/-!
## 2275–2283 — `Library of Leng`
-/

#guard (spgRuling 2276).comment.contains "as a cost"
#guard (spgRuling 2282).comment.contains "on the library instead"

/- Rulings 2276 & 2282: While you control Library of Leng, discarding a card to
a spell/ability effect offers a CR 616.1 choice to put it on top of your library
instead of into your graveyard, whereas discarding as a cost goes straight to graveyard. -/
#guard
  let discEff := fromOracle ["Discard One Test", "{B}", "Sorcery", "Discard a card."]
  let looter := fromOracle ["Looter Test", "{1}", "Artifact", "{T}, Discard a card: Draw a card."]
  let g0 := addPermanent (addToHand (addToHand (withBlackMana spgMain ⟨0⟩ 4) discEff ⟨0⟩)
    grizzlyBears ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let de := handCardNamed g0 ⟨0⟩ "Discard One Test"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast de.id)) ⟨0⟩ .pay)
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g1b := mustApply g1 ⟨0⟩ (.discard bear.id)
  -- Effect discard triggers Library of Leng replacement choice!
  let lengRid? := match g1b.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.find? fun r => r.kind == .discardToLibraryTop
    | _ => none
  let lengOffered := lengRid?.isSome
  let g2 := match lengRid? with
    | some rid => Idle.settle (mustApply g1b ⟨0⟩ (.chooseReplacement rid)) 20
    | none => g1b
  let onLibraryTop := !inGraveyard g2 ⟨0⟩ "Grizzly Bears" &&
    (g2.player ⟨0⟩).library.back?.any fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")
  -- Cost discard does NOT trigger Library of Leng (goes straight to graveyard)
  let gC0 := addPermanent (addPermanent (addToHand spgMain hillGiant ⟨0⟩)
    looter ⟨0⟩ ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let lt := namedPermanent gC0 "Looter Test"
  let hg := handCardNamed gC0 ⟨0⟩ "Hill Giant"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.activate lt.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])
  let noLengPrompt := match gC1.pending with | .chooseReplacement .. => false | _ => true
  let gC2 := Idle.settle gC1 20
  let costWentToGy := inGraveyard gC2 ⟨0⟩ "Hill Giant"
  lengOffered && onLibraryTop && noLengPrompt && costWentToGy

/-!
## 2287–2288 — `Flesh Duplicate`
-/

#guard (spgRuling 2287).comment.contains "Vanishing N"

/- Rulings 2287–2288: Flesh Duplicate enters as a copy of Hill Giant with
vanishing 3 (3 time counters), removes 1 time counter on each of your upkeeps,
and sacrifices itself when the last time counter is removed. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 4) fleshDuplicate ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let fd := handCardNamed g0 ⟨0⟩ "Flesh Duplicate"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fd.id)) ⟨0⟩ .pay)
  let copyRid? := match g1.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.find? fun r => r.kind == .entersAsCopy && r.grantor == some hg.id
    | _ => none
  let g3 := match copyRid? with
    | some rid => Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement rid)) 20
    | none => g1
  let dup? := (g3.permanentsOf ⟨0⟩).find? (·.name == "Hill Giant")
  let copiedWith3Time := dup?.any fun o =>
    o.status.counterCount .time == 3 && g3.power o == 3 && g3.toughness o == 3
  -- Advance 3 of Player 0's upkeeps -> 3 -> 2 -> 1 -> 0 -> sacrificed!
  let nextP0Main (g : Game) : Game :=
    let g1 := skipTo (skipTo g .end 40) .precombatMain 60
    skipTo (skipTo g1 .end 40) .precombatMain 60
  let gU1 := nextP0Main g3
  let t2 := (gU1.permanentsOf ⟨0⟩).any fun o => o.name == "Hill Giant" && o.status.counterCount .time == 2
  let gU2 := nextP0Main gU1
  let t1 := (gU2.permanentsOf ⟨0⟩).any fun o => o.name == "Hill Giant" && o.status.counterCount .time == 1
  let gU3 := nextP0Main gU2
  let sacAfter3 := !(gU3.permanentsOf ⟨0⟩).any (·.name == "Hill Giant") &&
    !(gU3.player ⟨0⟩).graveyard.isEmpty
  copiedWith3Time && t2 && t1 && sacAfter3

/-!
## 2289 — `Consign to Memory`
-/

#guard (spgRuling 2289).comment.contains "Replicate"

/- Ruling 2289: Consign to Memory can counter a colorless spell (e.g. Mana Crypt)
or a triggered ability, and supports Replicate {1}. -/
#guard
  let g0 := addToHand (addToHand (withBlueMana spgMain ⟨1⟩ 3) manaCrypt ⟨0⟩) consignToMemory ⟨1⟩
  let mc := handCardNamed g0 ⟨0⟩ "Mana Crypt"
  let ctm := handCardNamed g0 ⟨1⟩ "Consign to Memory"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pass
  let mcStack := g1.stack.back!.objectId
  let g2 := mustApply g1 ⟨1⟩ (.cast ctm.id)
  let g2 := mustApply g2 ⟨1⟩ .decline -- decline Replicate
  let g2 := mustApply g2 ⟨1⟩ (.target (.card mcStack))
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
  !onBattlefield g3 "Mana Crypt" && inGraveyard g3 ⟨0⟩ "Mana Crypt"

/-!
## 2305–2309 — `Necrodominance`
-/

#guard (spgRuling 2305).comment.contains "maximum hand size"
#guard (spgRuling 2307).comment.contains "never put into your graveyard"
#guard (spgRuling 2308).comment.contains "destroyed by a spell you own"

private def runUntilNecroPayLife (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.payLifeAmount ..)) => g
    | _ => runUntilNecroPayLife (applyIdle g) n

/- Rulings 2305–2309:
- Necrodominance sets your maximum hand size to 5 and skips your draw step.
- At the beginning of your end step, you may pay any amount of life (3) to draw 3 cards.
- If a card or token would be put into your graveyard from anywhere (including
  Necrodominance itself when destroyed by your own spell), Necrodominance is exiled
  and then your spell goes to your graveyard normally (ruling 2308). -/
#guard
  let disench := fromOracle ["Disenchant Test", "{1}{W}", "Instant", "Destroy target artifact or enchantment."]
  let g0 := addPermanent spgMain necrodominance ⟨0⟩ ⟨0⟩
  let maxFive := g0.effectiveMaxHandSize ⟨0⟩ == some 5
  -- Advance to Player 0's end step -> Necrodominance prompts payLifeAmount
  let gEnd := runUntilNecroPayLife g0 60
  let life0 := (gEnd.player ⟨0⟩).life
  let hand0 := handSize gEnd ⟨0⟩
  let gPaid := Idle.settle (mustApply gEnd ⟨0⟩ (.chooseMode 3)) 20
  let drewThree := (gPaid.player ⟨0⟩).life == life0 - 3 && handSize gPaid ⟨0⟩ == hand0 + 3
  -- Advance to Player 0's next precombat main: draw step was skipped (no normal draw!)
  let gP1Main := skipTo (skipTo gPaid .end 40) .precombatMain 60
  let handBeforeSkip := handSize gP1Main ⟨0⟩
  let gP0Next := skipTo (skipTo gP1Main .end 40) .precombatMain 60
  let skippedDraw := handSize gP0Next ⟨0⟩ == handBeforeSkip
  -- Destroy Necrodominance with own Disenchant (ruling 2308): Necrodominance is exiled,
  -- then Disenchant goes to graveyard normally!
  let gD0 := addToHand (withWhiteMana gP0Next ⟨0⟩ 3) disench ⟨0⟩
  let nec := namedPermanent gD0 "Necrodominance"
  let dis := handCardNamed gD0 ⟨0⟩ "Disenchant Test"
  let gD1 := Idle.settle (mustApply (proposeTargeted gD0 ⟨0⟩ dis.id (.permanent nec.id)) ⟨0⟩ .pay) 20
  let ruling2308Ok := !onBattlefield gD1 "Necrodominance" &&
    (gD1.zoneObjects .exile).any (·.name == "Necrodominance") &&
    inGraveyard gD1 ⟨0⟩ "Disenchant Test"
  maxFive && drewThree && skippedDraw && ruling2308Ok

end Mtg.Engine.SpgRulingTests
