import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Secrets of Strixhaven Commander (SOC) judge rulings (part 3)

Live `Game` checks for official Gatherer SOC Oracle rulings covering:
- **`Unbound Flourishing`** (`3444–3453`): permanent spell `{X}` doubled without extra
  mana, two `Unbound Flourishing`s quadruple `X`, sorcery/activated `{X}` copied with
  same `X`.
- **`Veyran, Voice of Duality`** (`3800–3802`): doubles magecraft (including Veyran's
  own trigger) and prowess on instant/sorcery casts; two Veyrans triple them.
- **`Mirrorwing Dragon`** (`3624–3629`): single-target instant/sorcery copies for each
  other legal creature controlled by the spell's controller; copies are not cast.
- **`Shadrix Silverquill`** (`3791–3792`): optional beginning-of-combat modal trigger
  choosing 0 modes or 2 modes targeting distinct players.
- **`Hofri Ghostforge`** (`3754–3757`): nontoken creature death exiles it and creates
  a linked Spirit token copy with trample and haste; when the Spirit leaves the
  battlefield, the linked exiled card returns to its owner's graveyard.
- **`Inkshield`** (`3763`): prevents all combat damage dealt to you this turn and
  creates that many 2/1 Inkling tokens with flying.
- **`Fateful Tempest`** (`3383–3384`): batched Council's dilemma milling for `past`
  votes (dealing total MV damage with X=0) and exiling playable cards for `present` votes.
- **`Abstract Performance`** (`3349–3353`): face-down + face-up 4-card piles, opponent
  chooses a pile to graveyard, caster casts a spell from the other pile free and puts
  the rest into hand.
- **`Dance with Calamity`** (`3607–3613`): push-your-luck top-card exile casting spells
  when total MV ≤ 13 and leaving all exiled cards in exile when > 13.
- **`Plargg and Nassari`** (`3632–3637`): exiling until nonland from each library,
  opponent excludes one, caster casts up to two from remaining free.
- **`Opal Palace`** (`3831–3835`) & **`Study Hall`**: commander cast count `+1/+1`
  counters on first commander cast from command zone and commander cast `scry X`.
- **`Plumb the Forbidden`** (`3579–3580`) & **`Twinflame`** (`3658–3659`): sacrificing
  1+ creatures to copy `Plumb` that many times, and Strive `{2}{R}` per extra target.
-/

namespace Mtg.Engine.SocRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def socMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def skipToStepPending (g : Game) (st : Step) : Nat → Game
  | 0 => panic! s!"skipToStepPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then panic! "game over while skipping"
    else if g.step == st && g.pending != .none then g
    else skipToStepPending (applyIdle g) st n

/-! ## 3444–3453 — `Unbound Flourishing` -/

#guard (socRuling 3445).comment.contains "raises the value of X for permanent spells, but you don't pay any more mana"
#guard (socRuling 3447).comment.contains "multiplied by four"
#guard (socRuling 3448).comment.contains "copy any instant spell, sorcery spell, or activated ability whose mana cost or activation cost contains {X}"

/- Rulings 3445 & 3447:
1. Casting `Goldvein Hydra` (`{X}{G}`) with X = 2 while controlling one `Unbound Flourishing`
   doubles X to 4 (enters with 4 `+1/+1` counters without paying extra mana!).
2. Controlling two `Unbound Flourishing`s quadruples X = 2 to 8!
3. Casting a sorcery with `{X}` (`Expansion Algorithm`, `{X}{U}{U}`, X = 1) copies it on
   the stack so it proliferates twice! -/
#guard
  let g0 := addPermanent
    (withGreenMana (addToHand socMain3 goldveinHydra ⟨0⟩) ⟨0⟩ 3)
    unboundFlourishing ⟨0⟩ ⟨0⟩
  let hyd := handCardNamed g0 ⟨0⟩ "Goldvein Hydra"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hyd.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let oneDoubles := (namedPermanent g1 "Goldvein Hydra").status.counterCount .plusOnePlusOne == 4
  -- Two Unbound Flourishings -> X = 2 quadrupled to 8!
  let gTwo0 := addPermanent g0 unboundFlourishing ⟨0⟩ ⟨0⟩
  let hyd2 := handCardNamed gTwo0 ⟨0⟩ "Goldvein Hydra"
  let gTwo1 := Idle.settle (mustApply (mustApply (mustApply gTwo0 ⟨0⟩ (.cast hyd2.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let twoQuadruples := (namedPermanent gTwo1 "Goldvein Hydra").status.counterCount .plusOnePlusOne == 8
  -- Sorcery with {X} in mana cost (`Commander's Insight` / `Braingeyser`-like draw X)
  let drawX : CardDef := fromOracle ["Mind Spring Test", "{X}{U}{U}", "Sorcery", "Draw X cards."]
  let gSor0 := addPermanent
    (withBlueMana (addToHand (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop socMain3 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) drawX ⟨0⟩) ⟨0⟩ 4)
    unboundFlourishing ⟨0⟩ ⟨0⟩
  let ms := handCardNamed gSor0 ⟨0⟩ "Mind Spring Test"
  let gSor1 := Idle.settle (mustApply (mustApply (mustApply gSor0 ⟨0⟩ (.cast ms.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let sorceryCopied := (gSor1.player ⟨0⟩).hand.size == 4
  oneDoubles && twoQuadruples && sorceryCopied

/-! ## 3800–3802 — `Veyran, Voice of Duality` -/

#guard (socRuling 3800).comment.contains "each of your magecraft abilities, including Veyran's own, to trigger an additional time"
#guard (socRuling 3802).comment.contains "trigger three times"

/- Rulings 3800 & 3802:
Casting `Shock` while controlling `Veyran, Voice of Duality` (2/2) triggers Veyran's own
magecraft twice (+2/+2 -> 4/4) AND triggers a Prowess creature (`Elusive Otter`, 1/1)
twice (+2/+2 -> 3/3)! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand socMain3 shock ⟨0⟩) ⟨0⟩ 2)
    veyranVoiceOfDuality ⟨0⟩ ⟨0⟩) elusiveOtter ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let vey := namedPermanent g1 "Veyran, Voice of Duality"
  let ott := namedPermanent g1 "Elusive Otter"
  g1.power vey == 4 && g1.toughness vey == 4 &&
    g1.power ott == 3 && g1.toughness ott == 3

/-! ## 3624–3629 — `Mirrorwing Dragon` -/

#guard (socRuling 3624).comment.contains "only created targeting creatures that the spell's controller controls"
#guard (socRuling 3625).comment.contains "targets only Mirrorwing Dragon"

/- Rulings 3624 & 3625: Casting `Giant Growth` targeting only `Mirrorwing Dragon` copies
it for each other creature you control (`Grizzly Bears` and `Hill Giant`), buffing all
three by +3/+3 without buffing an opponent's creature! -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand socMain3 giantGrowth ⟨0⟩) ⟨0⟩ 2)
    mirrorwingDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
    crawWurm ⟨1⟩ ⟨1⟩
  let md := namedPermanent g0 "Mirrorwing Dragon"
  let gg := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent md.id))) ⟨0⟩ .pay) 40
  g1.power (namedPermanent g1 "Mirrorwing Dragon") == 7 &&
    g1.power (namedPermanent g1 "Grizzly Bears") == 5 &&
    g1.power (namedPermanent g1 "Hill Giant") == 6 &&
    g1.power (namedPermanent g1 "Craw Wurm") == 6

/-! ## 3791–3792 — `Shadrix Silverquill` -/

#guard (socRuling 3791).comment.contains "choose exactly zero modes or two modes"

/- Ruling 3791: At beginning of combat, `Shadrix Silverquill` allows declining (0 modes)
OR choosing 2 modes with distinct target players (e.g., mode 0 -> player 0 creates an
Inkling, mode 1 -> player 1 draws a card and loses 1 life; targeting player 0 twice is
rejected!). -/
#guard
  let g0 := addPermanent socMain3 shadrixSilverquill ⟨0⟩ ⟨0⟩
  let gCb := skipToStepPending g0 .beginningOfCombat 60
  -- Branch A: decline at 0 modes -> no Inkling, opponent stays at 20 life
  let gDec := Idle.settle (mustApply gCb ⟨0⟩ .decline) 40
  let declineOk := !(onBattlefield gDec "Inkling") && (gDec.player ⟨1⟩).life == 20
  -- Branch B: choose mode 0 and mode 1; targeting player 0 for BOTH is rejected, targeting ⟨0⟩ then ⟨1⟩ succeeds!
  let gM1 := mustApply gCb ⟨0⟩ (.chooseMode 0)
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseMode 1)
  let gT1 := mustApply gM2 ⟨0⟩ (.target (.player ⟨0⟩))
  let samePlayerRejected :=
    match gT1.apply ⟨0⟩ (.target (.player ⟨0⟩)) with
    | .error _ => true
    | .ok _ => false
  let gDone := Idle.settle (mustApply gT1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let twoModesOk := onBattlefield gDone "Inkling" && (gDone.player ⟨1⟩).life == 19
  declineOk && samePlayerRejected && twoModesOk

/-! ## 3754–3757 — `Hofri Ghostforge` -/

#guard (socRuling 3754).comment.contains "linked to the ability it grants the Spirit token"
#guard (socRuling 3756).comment.contains "When it leaves the battlefield, you return only that card to your graveyard"

/- Rulings 3754 & 3756: When `Grizzly Bears` dies while you control `Hofri Ghostforge`,
`Grizzly Bears` is exiled and a Spirit token copy of `Grizzly Bears` with trample and
haste is created; when that Spirit token is subsequently destroyed, the exiled
`Grizzly Bears` card returns to its owner's graveyard! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand (addToHand socMain3 lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4)
    hofriGhostforge ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let b1 := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let exiledAndToken :=
    g1.objects.any (fun o => o.zone == .exile && o.name == "Grizzly Bears") &&
      g1.battlefield.any (fun o => o.name == "Grizzly Bears" && o.printed.isToken &&
        g1.hasSubtype o .spirit && g1.hasTrample o && g1.hasHaste o)
  -- Now kill the Spirit Bear token -> linked exiled Grizzly Bears returns to graveyard!
  let tokBear := namedPermanent g1 "Grizzly Bears"
  let b2 := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast b2.id)) ⟨0⟩ (.target (.permanent tokBear.id))) ⟨0⟩ .pay) 40
  let returnedToGy :=
    !(g2.objects.any (fun o => o.zone == .exile && o.name == "Grizzly Bears")) &&
      g2.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Grizzly Bears")
  exiledAndToken && returnedToGy

/-! ## 3763 — `Inkshield` -/

#guard (socRuling 3763).comment.contains "combat damage that would be dealt to you"

/- Ruling 3763: Casting `Inkshield` prevents 3 combat damage from an attacking `Hill Giant`
(player stays at 20 life) and creates three 2/1 white and black Inkling tokens with flying! -/
#guard
  let g0 := addPermanent (addToHand socMain3 inkshield ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 60
  let giant := namedPermanent gAtk "Hill Giant"
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] (some ⟨1⟩))
  -- Player 0 passes priority in declareAttackers, Player 1 adds {3}{W}{B} and casts Inkshield
  let g2 := withWhiteMana (withBlackMana (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ 3) ⟨1⟩ 2
  let ink := handCardNamed g2 ⟨1⟩ "Inkshield"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.cast ink.id)) ⟨1⟩ .pay) 40
  -- Advance through combat damage to postcombatMain
  let gAfter := skipTo g3 .postcombatMain 80
  let inklingCount := (gAfter.battlefield.filter fun o => o.name == "Inkling" && o.controller == some ⟨1⟩).size
  (gAfter.player ⟨1⟩).life == 20 && inklingCount == 3

/-! ## 3383–3384 — `Fateful Tempest` (Batched Council's dilemma) -/

#guard (socRuling 3384).comment.contains "X is 0 for the purpose of determining its mana value"

/- Ruling 3384: Both players vote `past` (mode 0) on `Fateful Tempest` -> mills 2 cards
(`Goldvein Hydra` MV 1 + `Hill Giant` MV 4 = total MV 5) and deals 5 damage to each opponent;
alternatively voting `present` (mode 1) exiles top card with play permission until end of
next turn! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop
    (withRedMana (addToHand socMain3 fatefulTempest ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨0⟩) goldveinHydra ⟨0⟩
  let ft := handCardNamed g0 ⟨0⟩ "Fateful Tempest"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ft.id)) ⟨0⟩ .pay)
  -- Player 0 votes past (0), Player 1 votes past (0) -> mills Goldvein Hydra (MV 1) + Hill Giant (MV 4) -> 5 dmg
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨1⟩ (.chooseMode 0)) 40
  let pastOk := (g2.player ⟨1⟩).life == 15
  -- Alternative: Player 0 votes present (1), Player 1 votes present (1) -> exiles both with play permissions
  let g3 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 1)) ⟨1⟩ (.chooseMode 1)) 40
  let presentOk :=
    (g3.objects.filter fun o => o.zone == .exile && !(g3.playPermissionsFor ⟨0⟩ o).isEmpty).size == 2
  pastOk && presentOk

/-! ## 3349–3353 — `Abstract Performance` -/

#guard (socRuling 3351).comment.contains "cast the spell while Abstract Performance is resolving"
#guard (socRuling 3353).comment.contains "fewer than eight cards in your library"

/- Ruling 3351: `Abstract Performance` exiles top 4 face-down and next 4 face-up; opponent
chooses pile 0 (face-down) to graveyard; caster casts `Grizzly Bears` from pile 1 free
during resolution and puts the remaining 3 cards of pile 1 into hand! -/
#guard
  let g0 :=
    addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
      (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
        (withBlueMana (addToHand socMain3 abstractPerformance ⟨0⟩) ⟨0⟩ 6)
        forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩)
      mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  -- Top 4 = Mountains (pile 0, face-down), next 4 = Grizzly Bears + 3 Forests (pile 1, face-up)
  let ap := handCardNamed g0 ⟨0⟩ "Abstract Performance"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ap.id)) ⟨0⟩ .pay)
  -- Opponent chooses pile 0 (face-down Mountains) to put into graveyard
  let g2 := mustApply g1 ⟨1⟩ (.chooseMode 0)
  -- Caster is offered to cast up to 1 spell from pile 1 (Grizzly Bears) free during resolution
  let bearOpt :=
    match g2.pending with
    | .resolutionChoice _ (.castDuringResolution spec) =>
      spec.eligible.find? fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")
    | _ => none
  let g3 :=
    match bearOpt with
    | some bid => Idle.settle (mustApply g2 ⟨0⟩ (.cast bid)) 40
    | none => g2
  onBattlefield g3 "Grizzly Bears" &&
    (g3.player ⟨0⟩).hand.size == 3 &&
    (g3.objects.filter fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Mountain").size == 4

/-! ## 3607–3613 — `Dance with Calamity` -/

#guard (socRuling 3607).comment.contains "look at each card you exile before deciding whether to push your luck or stop"
#guard (socRuling 3608).comment.contains "greater than 13, the cards you exiled will remain there"

/- Rulings 3607 & 3608: Exiling cards one by one on `Dance with Calamity` — stopping after
1 card (total MV ≤ 13) lets you cast it if nonland, while pushing past total MV > 13
(two `Eldrazi Conscription`s = MV 16) leaves all exiled cards in exile! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop
    (withRedMana (addToHand socMain3 danceWithCalamity ⟨0⟩) ⟨0⟩ 8)
    eldraziConscription ⟨0⟩) eldraziConscription ⟨0⟩
  -- Note: Dance with Calamity shuffles library; since library has only 2 cards? Add to empty library!
  let libCleared :=
    { g0 with
      objects := g0.objects.filter (fun o => o.zone != .library ⟨0⟩)
      players := g0.players.map (fun pl => if pl.id == ⟨0⟩ then { pl with library := #[] } else pl) }
  let gBust0 := addToLibraryTop (addToLibraryTop libCleared eldraziConscription ⟨0⟩) eldraziConscription ⟨0⟩
  let dwc := handCardNamed gBust0 ⟨0⟩ "Dance with Calamity"
  let g1 := passBoth (mustApply (mustApply gBust0 ⟨0⟩ (.cast dwc.id)) ⟨0⟩ .pay)
  -- Accept twice -> both Eldrazi Conscriptions exiled (total MV 16 > 13) -> bust, neither cast!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ .accept) ⟨0⟩ .accept) 40
  let bustOk :=
    (g2.objects.filter fun o => o.zone == .exile && o.name == "Eldrazi Conscription").size == 2 &&
      !(onBattlefield g2 "Eldrazi Conscription")
  -- Safe stop at 1 card (Grizzly Bears, MV 2 ≤ 13) -> casts Grizzly Bears free!
  let gSafe0 := addToLibraryTop libCleared grizzlyBears ⟨0⟩
  let dwc2 := handCardNamed gSafe0 ⟨0⟩ "Dance with Calamity"
  let gS1 := passBoth (mustApply (mustApply gSafe0 ⟨0⟩ (.cast dwc2.id)) ⟨0⟩ .pay)
  let gS2 := mustApply gS1 ⟨0⟩ .accept
  let gS3 :=
    match gS2.pending with
    | .resolutionChoice _ (.castDuringResolution spec) =>
      match spec.eligible[0]? with
      | some bid => Idle.settle (mustApply gS2 ⟨0⟩ (.cast bid)) 40
      | none => Idle.settle gS2 40
    | _ => Idle.settle gS2 40
  bustOk && onBattlefield gS3 "Grizzly Bears"

/-! ## 3632–3637 — `Plargg and Nassari` -/

#guard (socRuling 3633).comment.contains "your opponent will choose one of them, and you'll be able to cast the other one"

/- Ruling 3633: At upkeep, `Plargg and Nassari` exiles until a nonland card from each
player's library (`Grizzly Bears` from player 0, `Hill Giant` from player 1); opponent
excludes `Hill Giant`, and caster casts `Grizzly Bears` free! -/
#guard
  -- Put two Hill Giants on top of player 1's library so one remains after player 1's draw step
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop socMain3 grizzlyBears ⟨0⟩) hillGiant ⟨1⟩) hillGiant ⟨1⟩)
    plarggAndNassari ⟨0⟩ ⟨0⟩
  -- Advance to player 0's next upkeep
  let gUp0 := skipTo (passBoth g0) .upkeep 160
  let gUp := if gUp0.activePlayer == ⟨0⟩ then gUp0 else skipTo (passBoth gUp0) .upkeep 160
  let g1 := passBoth gUp
  -- Opponent chooses Hill Giant to exclude
  let giantOpt :=
    match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      spec.candidates.find? fun id => (g1.findObject? id).any (·.name == "Hill Giant")
    | _ => none
  let g2 :=
    match giantOpt with
    | some gid => mustApply g1 ⟨1⟩ (.choosePermanents #[gid])
    | none => g1
  -- Caster casts remaining card (Grizzly Bears) free
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      match spec.eligible.find? (fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")) with
      | some bid => Idle.settle (mustApply g2 ⟨0⟩ (.cast bid)) 40
      | none => Idle.settle g2 40
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents spec.candidates)) 40
    | _ => Idle.settle g2 40
  onBattlefield g3 "Grizzly Bears" && !(onBattlefield g3 "Hill Giant")

/-! ## 3831–3835 — `Opal Palace` & `Study Hall` (Commander cast riders) -/

#guard (socRuling 3834).comment.contains "first time you cast your commander from the command zone in a game, if you spent mana from Opal Palace's last ability"

/- Ruling 3834: Spending mana from `Opal Palace`'s second ability (`{1}, {T}`) to cast a
commander from the command zone puts 1 `+1/+1` counter on it on its first cast; spending
`Study Hall`'s second ability (`{1}, {T}`) triggers `scry 1`! -/
#guard
  let cmdCard : CardDef :=
    fromOracle ["Test Commander", "{1}{W}", "Legendary Creature — Bird", "2/2", "Flying"]
  let deck := Array.replicate 40 plains
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck, commanders := #[cmdCard] },
      { name := "P1", deck }
    ]
    format := .limited
    seed := 20260902
    startingPlayer := some 0
  }
  let gStart :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 60
    | .error e => panic! e
  let g2 := addPermanent (addPermanent (withWhiteMana gStart ⟨0⟩ 2) opalPalace ⟨0⟩ ⟨0⟩) studyHall ⟨0⟩ ⟨0⟩
  let cmdObj := (g2.objects.find? fun o => o.zone == .command && o.name == "Test Commander").get!
  let op := namedPermanent g2 "Opal Palace"
  let sh := namedPermanent g2 "Study Hall"
  -- Activate Opal Palace ability 1 ({1}, {T}: Add one mana of any color in commander identity + commander +1/+1 rider)
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility op.id 1 #[.colored .white])
  -- Activate Study Hall ability 1 ({1}, {T}: Add one mana of any color in commander identity + commander scry rider)
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility sh.id 1 #[.colored .white])
  -- Cast Test Commander from command zone spending both rider mana!
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.cast cmdObj.id)) ⟨0⟩ .pay
  -- Study Hall scry trigger is on top of stack above Test Commander; resolve scry + commander!
  let g6 := passBoth g5
  let scryTriggered :=
    match g6.pending with
    | .scry ⟨0⟩ 1 _ => true
    | _ => false
  let g7 := Idle.settle (if scryTriggered then keepScry g6 else g6) 40
  let cmdBf := namedPermanent g7 "Test Commander"
  scryTriggered && cmdBf.status.counterCount .plusOnePlusOne == 1

/-! ## 3579–3580 & 3658–3659 — `Plumb the Forbidden` & `Twinflame` -/

#guard (socRuling 3580).comment.contains "copy Plumb the Forbidden multiple times"
#guard (socRuling 3659).comment.contains "Strive abilities affect only what you pay"

/- Ruling 3580: Casting `Plumb the Forbidden` and sacrificing two creatures copies it
twice (3 total resolutions -> draws 3 cards and loses 3 life)! -/
#guard
  let g0 := addPermanent (addPermanent
    (withBlackMana (addToHand socMain3 plumbTheForbidden ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let pf := handCardNamed g0 ⟨0⟩ "Plumb the Forbidden"
  let g1 := mustApply g0 ⟨0⟩ (.cast pf.id)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id, giant.id])) ⟨0⟩ .pay) 40
  !(onBattlefield g2 "Grizzly Bears") && !(onBattlefield g2 "Hill Giant") &&
    (g2.player ⟨0⟩).hand.size == 3 && (g2.player ⟨0⟩).life == 17

/- Ruling 3659: Casting `Twinflame` (`{1}{R}`, Strive `{2}{R}`) targeting two creatures
costs `{1}{R} + {2}{R} = {3}{R}{R}` (5 mana total; 4 mana fails!) and creates haste
token copies of both creatures! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand socMain3 twinflame ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let tf := handCardNamed g0 ⟨0⟩ "Twinflame"
  let gTarget2 := mustApply (mustApply g0 ⟨0⟩ (.cast tf.id)) ⟨0⟩ (.targets #[.permanent bear.id, .permanent giant.id])
  -- 4 mana is insufficient for 2 targets ({3}{R}{R} needed): casting is reversed (CR 601.2 / 734.1)
  let shortManaBlocked :=
    match gTarget2.apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty && (gRev.handObjects ⟨0⟩).any (·.name == "Twinflame")
  -- With 5 red mana, succeeds and creates both token copies with haste!
  let gOk := Idle.settle (mustApply (withRedMana gTarget2 ⟨0⟩ 1) ⟨0⟩ .pay) 40
  let bearTok := gOk.battlefield.any fun o => o.name == "Grizzly Bears" && o.printed.isToken && gOk.hasHaste o
  let giantTok := gOk.battlefield.any fun o => o.name == "Hill Giant" && o.printed.isToken && gOk.hasHaste o
  shortManaBlocked && bearTok && giantTok

end Mtg.Engine.SocRulingTests
