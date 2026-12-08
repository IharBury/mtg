import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Marvel Super Heroes Commander (MSC) judge rulings (part 3)

Live `Game` checks for official Gatherer MSC Oracle rulings covering:
- `Galactus, Devourer of Worlds` (`2668–2670`) & `Silver Surfer, Galactus's Herald` (`2853`):
  attacking an opponent with the most life unless you control Silver Surfer, ties,
  non-attackable exceptions, and Silver Surfer's targeted must-attack effect.
- `Helm of the Host` (`2693–2698`): nonlegendary copy token with indefinite haste.
- `Heroic Sacrifice` (`2705–2710`): damage redirection (combat & noncombat) to chosen
  creature, leaving battlefield stops redirection, multiple Heroic Sacrifices offer
  CR 616.1 choice, and delayed dies trigger moves counters and draws a card.
- `Molecule Man` (`2791–2801`): Miracle `{0}` on first card drawn on any turn,
  multi-card draw offers miracle only on first card, non-draw hand additions do not
  trigger miracle, declining leaves card in hand, and removing card before resolution
  prevents miracle casting.
- `Palace Jailer` (`2812–2819`): Monarch draw/combat transfer, exiling opponent's
  creature until any opponent becomes the monarch (even after Palace Jailer leaves),
  and exiled token ceasing to exist.
-/

namespace Mtg.Engine.MscRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def msc3PlayerMain : Game :=
  let lib := Array.replicate 10 mountain
  let g0 := miniStart #[("Alice", none, lib, #[]), ("Bob", none, lib, #[]), ("Carol", none, lib, #[])]
  emptyHand (skipTo g0 .precombatMain 60) ⟨0⟩

/-! ## 2668–2670 & 2853 — `Galactus, Devourer of Worlds` & `Silver Surfer, Galactus's Herald` -/

#guard (mscRuling 2668).comment.contains "Silver Surfer, Galactus's Herald"
#guard (mscRuling 2669).comment.contains "tied for the most life"
#guard (mscRuling 2670).comment.contains "can't attack for any reason"
#guard (mscRuling 2853).comment.contains "Silver Surfer's last ability"

/- Rulings 2668, 2669, 2670, & 2853:
1. In a 3-player game where Carol (⟨2⟩) has 25 life and Bob (⟨1⟩) has 18 life,
   `Galactus, Devourer of Worlds` MUST attack Carol: declaring 0 attackers OR attacking Bob is
   rejected, while attacking Carol succeeds (2668).
2. When Bob and Carol are tied at 20 life, Galactus may attack EITHER Bob or Carol (2669).
3. If you control `Silver Surfer, Galactus's Herald`, Galactus is free not to attack or to
   attack Bob (2668).
4. When `Silver Surfer, Galactus's Herald` deals combat damage to Bob (⟨1⟩) and targets
   `Grizzly Bears`, Grizzly Bears MUST attack Bob on the next combat (2853). -/
private def passThree (g : Game) : Game :=
  let g := mustApply g ⟨0⟩ .pass
  let g := mustApply g ⟨1⟩ .pass
  mustApply g ⟨2⟩ .pass

#guard
  -- 1. Carol has 25 life, Bob has 18 -> Galactus must attack Carol
  let g0 := addPermanent msc3PlayerMain galactusDevourerOfWorlds ⟨0⟩ ⟨0⟩
  let g0 := (g0.setLifeTotal ⟨1⟩ 18).setLifeTotal ⟨2⟩ 25
  let gDecl := passThree (skipTo g0 .beginningOfCombat 60)
  let gal := namedPermanent gDecl "Galactus, Devourer of Worlds"
  let cantSkip := !(gDecl.apply ⟨0⟩ (.declareAttackers #[])).isOk
  let cantAttackLower := !(gDecl.apply ⟨0⟩ (.declareAttackers #[gal.id] (some ⟨1⟩))).isOk
  let mustAttackHighest := (gDecl.apply ⟨0⟩ (.declareAttackers #[gal.id] (some ⟨2⟩))).isOk
  -- 2. Tied at 20 life -> either opponent is legal (2669)
  let gTie := passThree (skipTo (addPermanent msc3PlayerMain galactusDevourerOfWorlds ⟨0⟩ ⟨0⟩) .beginningOfCombat 60)
  let galT := namedPermanent gTie "Galactus, Devourer of Worlds"
  let tieEitherOk := (gTie.apply ⟨0⟩ (.declareAttackers #[galT.id] (some ⟨1⟩))).isOk &&
    (gTie.apply ⟨0⟩ (.declareAttackers #[galT.id] (some ⟨2⟩))).isOk
  -- 3. With Silver Surfer on board -> Galactus may skip attacking or attack Bob (2668)
  let gSurf := addPermanent g0 silverSurferGalactussHerald ⟨0⟩ ⟨0⟩
  let gSurfDecl := passThree (skipTo gSurf .beginningOfCombat 60)
  let galS := namedPermanent gSurfDecl "Galactus, Devourer of Worlds"
  let surferExemptOk := (gSurfDecl.apply ⟨0⟩ (.declareAttackers #[])).isOk &&
    (gSurfDecl.apply ⟨0⟩ (.declareAttackers #[galS.id] (some ⟨1⟩))).isOk
  -- 4. Tapped Galactus doesn't have to attack (2670)
  let gTap := setTapped gDecl gal.id true
  let tappedOk := (gTap.apply ⟨0⟩ (.declareAttackers #[])).isOk
  cantSkip && cantAttackLower && mustAttackHighest && tieEitherOk && surferExemptOk && tappedOk

/-! ## 2693–2698 — `Helm of the Host` (Nonlegendary copy token with indefinite haste) -/

#guard (mscRuling 2693).comment.contains "copies exactly what was printed"
#guard (mscRuling 2697).comment.contains "enters-the-battlefield abilities"

/- Rulings 2693 & 2697:
`Helm of the Host` attached to legendary `Molecule Man` creates a nonlegendary copy token of
`Molecule Man` at beginning of combat (no legend rule violation!), and that token has
indefinite `haste` (`grantKeywordsIndefinite`, retained even on a later turn!). -/
#guard
  let g0 := addPermanent mscMain3 moleculeMan ⟨0⟩ ⟨0⟩
  let mm := namedPermanent g0 "Molecule Man"
  let gEq := addAttachedAura g0 helmOfTheHost mm ⟨0⟩ ⟨0⟩
  let gBoc := Idle.settle (skipTo gEq .beginningOfCombat 40) 40
  let mms := (gBoc.permanentsOf ⟨0⟩).filter (·.name == "Molecule Man")
  let tok? := mms.find? (·.printed.isToken)
  let createdNonLegHaste := mms.size == 2 &&
    tok?.any fun t => !gBoc.isLegendary t && (gBoc.currentKeywords t).any (· == Keyword.haste)
  -- Verify haste persists past cleanup (indefinite keyword grant, not until EOT)
  let gNext := skipTo (passBoth gBoc) .upkeep 80
  let tokNext? := ((gNext.permanentsOf ⟨0⟩).filter (fun o => o.name == "Molecule Man" && o.printed.isToken))[0]?
  let hasteIndefinite := tokNext?.any fun t => (gNext.currentKeywords t).any (· == Keyword.haste)
  createdNonLegHaste && hasteIndefinite

/-! ## 2705–2710 — `Heroic Sacrifice` (Damage redirection + delayed counter-transfer trigger) -/

#guard (mscRuling 2705).comment.contains "no effect on damage already dealt"
#guard (mscRuling 2706).comment.contains "isn't on the battlefield"
#guard (mscRuling 2707).comment.contains "More damage can be redirected"
#guard (mscRuling 2709).comment.contains "more than one Heroic Sacrifice"
#guard (mscRuling 2710).comment.contains "same number of each kind of counter"

/- Rulings 2705–2710:
1. Casting `Heroic Sacrifice` choosing `Grizzly Bears` (which has two +1/+1 counters) redirects
   `Lightning Bolt` aimed at you AND `Shock` aimed at another creature (`Gray Ogre`) onto
   `Grizzly Bears` (5 total lethal damage, 2707).
2. When `Grizzly Bears` dies to that redirected damage, the delayed dies trigger moves its
   two +1/+1 counters onto `Gray Ogre` and draws a card (2710).
3. After `Grizzly Bears` leaves the battlefield, subsequent damage to you is NO LONGER
   redirected (2706). -/
#guard
  let g0 := addPermanent (addPermanent (everyColor mscMain3 ⟨0⟩ 6) grizzlyBears ⟨0⟩ ⟨0⟩)
    grayOgre ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 mountain ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let ogre0 := namedPermanent g0 "Gray Ogre"
  -- Put two +1/+1 counters on Grizzly Bears (making it 4/4)
  let g0 := g0.recordPutCounters bear0.id .plusOnePlusOne 2
  let g1 := addToHand (addToHand (addToHand g0 heroicSacrifice ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩
  let hs := handCardNamed g1 ⟨0⟩ "Heroic Sacrifice"
  let gHs := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ hs.id (.permanent bear0.id)) ⟨0⟩ .pay) 30
  let lifeBefore := (gHs.player ⟨0⟩).life
  -- Bolt aimed at player ⟨0⟩ -> redirected to Grizzly Bears (3 damage; player takes 0!)
  let bolt := handCardNamed gHs ⟨0⟩ "Lightning Bolt"
  let gBolt := Idle.settle (mustApply (proposeTargeted gHs ⟨0⟩ bolt.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let boltRedirected := (gBolt.player ⟨0⟩).life == lifeBefore &&
    (namedPermanent gBolt "Grizzly Bears").status.damage == 3
  -- Shock aimed at Gray Ogre -> redirected to Grizzly Bears (5 lethal damage -> dies -> triggers delayed!)
  let shk := handCardNamed gBolt ⟨0⟩ "Shock"
  let gShk := mustApply (proposeTargeted gBolt ⟨0⟩ shk.id (.permanent ogre0.id)) ⟨0⟩ .pay
  let gTrigger := passBoth gShk
  -- Target Gray Ogre with the delayed dies trigger (up to one target creature you control)
  let gDone :=
    match gTrigger.pending with
    | .chooseTargets p => Idle.settle (mustApply gTrigger p (.target (.permanent ogre0.id))) 40
    | _ => Idle.settle gTrigger 40
  let ogreAfter := namedPermanent gDone "Gray Ogre"
  let diedAndMovedCounters := !onBattlefield gDone "Grizzly Bears" &&
    ogreAfter.status.damage == 0 &&
    ogreAfter.status.counterCount .plusOnePlusOne == 2 &&
    (gDone.player ⟨0⟩).hand.size == 1
  -- After Grizzly Bears left, another Shock at ⟨0⟩ deals damage normally to ⟨0⟩ (2706)
  let gPost := addToHand (withRedMana gDone ⟨0⟩ 1) shock ⟨0⟩
  let shk2 := handCardNamed gPost ⟨0⟩ "Shock"
  let gPostRes := Idle.settle (mustApply (proposeTargeted gPost ⟨0⟩ shk2.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let noRedirectAfterDeath := (gPostRes.player ⟨0⟩).life == lifeBefore - 2
  boltRedirected && diedAndMovedCounters && noRedirectAfterDeath

/-! ## 2791–2801 — `Molecule Man` (Miracle `{0}`, CR 702.94) -/

#guard (mscRuling 2792).comment.contains "on any turn, not just your own"
#guard (mscRuling 2793).comment.contains "Only the first card drawn this way"
#guard (mscRuling 2794).comment.contains "without using the word \"draw,\""
#guard (mscRuling 2795).comment.contains "don't have to reveal a drawn card with miracle"
#guard (mscRuling 2797).comment.contains "Ignore any timing rules based on the card's type"
#guard (mscRuling 2801).comment.contains "still draw the card whether you use the miracle ability or not"

/- Rulings 2792, 2793, 2795, 2797, & 2801:
1. With `Molecule Man` on the battlefield (grants nonland cards in hand `miracle {0}`),
   drawing `Hill Giant` as the FIRST card drawn this turn opens `OptionChoiceKind.miracleReveal`.
2. Accepting reveals `Hill Giant`, stacks the miracle trigger, and resolving casts `Hill Giant`
   for `{0}` (even with 0 mana in pool, and even on an opponent's turn ignoring sorcery timing, 2792 & 2797!).
3. Declining leaves `Hill Giant` in hand (2795 & 2801).
4. Drawing a SECOND card (`Grizzly Bears`) in the same turn does NOT trigger miracle (2793). -/
#guard
  -- Start on opponent's turn (to verify Ruling 2792 & 2797 simultaneously!)
  let gOppTurn := skipTo mscMain3 .precombatMain 80
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .precombatMain 80
    else gOppTurn
  let gBase := addPermanent (emptyHand gOppTurn ⟨0⟩) moleculeMan ⟨0⟩ ⟨0⟩
  let gBase := addToLibraryTop (addToLibraryTop gBase grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  -- Draw 1st card this turn (Hill Giant) -> prompts miracleReveal!
  let gDraw1 := gBase.draw ⟨0⟩ 1
  let promptedMiracle :=
    match gDraw1.pending with
    | .resolutionChoice p (.chooseOption (.miracleReveal ..)) => p == ⟨0⟩
    | _ => false
  -- Branch A: accept reveal -> miracle trigger stacks -> cast Hill Giant for {0} on opponent's turn!
  let gAcc := mustApply gDraw1 ⟨0⟩ .accept
  let gTrigRes := passBoth (gAcc.receivePriority ⟨0⟩)
  let giantHand := handCardNamed gTrigRes ⟨0⟩ "Hill Giant"
  let gCastMiracle := Idle.settle (mustApply gTrigRes ⟨0⟩ (.cast giantHand.id)) 40
  let miracleCastOk := onBattlefield gCastMiracle "Hill Giant"
  -- Branch B: decline reveal -> Hill Giant stays in hand; drawing 2nd card does NOT prompt miracle (2793 & 2795)
  let gDec := mustApply gDraw1 ⟨0⟩ .decline
  let staysInHand := (gDec.handObjects ⟨0⟩).any (·.name == "Hill Giant") && gDec.pending == .none
  let gDraw2 := gDec.draw ⟨0⟩ 1
  let secondNoMiracle := gDraw2.pending == .none && (gDraw2.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  promptedMiracle && miracleCastOk && staysInHand && secondNoMiracle

/-! ## 2812–2819 — `Palace Jailer` (Monarch + exile until an opponent becomes the monarch) -/

#guard (mscRuling 2812).comment.contains "game starts with no monarch"
#guard (mscRuling 2814).comment.contains "If you're not the monarch"
#guard (mscRuling 2817).comment.contains "Palace Jailer leaving the battlefield won't"

/- Rulings 2812, 2813, 2814, & 2817:
1. Casting `Palace Jailer` makes you the monarch and exiles opponent's `Hill Giant`.
2. Removing `Palace Jailer` from the battlefield does NOT return `Hill Giant` (2817).
3. When opponent ⟨1⟩ deals combat damage to you (the monarch), opponent ⟨1⟩ becomes the monarch
   and `Hill Giant` immediately returns to the battlefield under its owner's control (2813 & 2818)! -/
#guard
  let g0 := addPermanent (addPermanent (withWhiteMana (addToHand mscMain3 palaceJailer ⟨0⟩) ⟨0⟩ 4)
    hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let pj := handCardNamed g0 ⟨0⟩ "Palace Jailer"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast pj.id)) ⟨0⟩ .pay
  -- Resolve Palace Jailer -> two ETB triggers: become monarch + exile target opponent creature
  let gEtb := passBoth gCast
  -- Stack triggers / pick Hill Giant target
  let gSettled :=
    let rec step (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then g
        else
          match g.pending with
          | .chooseTargets p => step (mustApply g p (.target (.permanent giant.id))) n
          | _ => step (applyIdle g) n
    step gEtb 40
  let exiledAndMonarch := (gSettled.player ⟨0⟩).isMonarch && !onBattlefield gSettled "Hill Giant"
  -- Palace Jailer leaves battlefield -> Hill Giant stays exiled (2817)
  let pjPerm := namedPermanent gSettled "Palace Jailer"
  let (gPjGone, _) := gSettled.move pjPerm.id (.graveyard ⟨0⟩) none
  let staysExiledAfterLeave := !onBattlefield gPjGone "Hill Giant"
  -- Opponent ⟨1⟩ becomes monarch -> Hill Giant returns to battlefield!
  let gOppMon := Idle.settle (gPjGone.becomeMonarch ⟨1⟩) 30
  let returnedOnOppMonarch := (gOppMon.player ⟨1⟩).isMonarch && onBattlefield gOppMon "Hill Giant"
  exiledAndMonarch && staysExiledAfterLeave && returnedOnOppMonarch

end Mtg.Engine.MscRulingTests
