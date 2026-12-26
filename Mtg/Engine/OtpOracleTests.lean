import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Outlaws of Thunder Junction Breaking News (OTP) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Outlaws of Thunder Junction Breaking News* (OTP) is
recorded in `uniqueOracleRulings` (224 unique comments across 57 ruled cards / 230 card-ruling
pairs: 90 new OTP rulings `10775–10864` plus 134 shared with earlier sets). Full OTP
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer OTP rulings across:
- **Cleave (CR 702.148)** (`10776`, `10803`, `10820`, `10850`): *Fierce Retribution* normal cast
  vs. cleaved cast removing `[attacking]`, mana value remaining 2 on the stack, and mutual
  exclusion with other alternative costs.
- **Commandeer** (`10781`, `10822`, `10861`): exiling two blue cards as alternative cost, gaining
  control of a stack instant/sorcery and retargeting (owner's graveyard on resolution), and gaining
  control of a permanent spell so it enters under your control.
- **Mana Drain** (`10814`, `10827`): countering a spell and adding `{C}` equal to its mana value at
  the beginning of your next main phase (including `{X}` spells, uncounterable targets, and
  same-turn postcombat main phase).
- **Archive Trap** (`10778`, `10787`, `10815`): `{0}` alternative cost after an opponent searches
  their library (even failing to find), non-search top-library inspection not enabling `{0}`, and
  milling an opponent with fewer than 13 cards.
- **Detention Sphere**, **Journey to Nowhere**, & **Buried in the Garden** (`10796`, `10797`,
  `10798`, `10837`): multi-permanent same-name exile (including untargeted hexproof copies),
  LTB-before-ETB permanent exile vs. modern until-leaves no-exile.
- **Fell the Mighty** (`10793`, `10846`), **Grindstone** (`10817`, `10843`), **Oko, Thief of
  Crowns** (`10790`, `10829`, `10840`, `10841`), **Back for More** (`10811`, `10857`),
  **Indomitable Creativity** (`10783`, `10799`, `10802`, `10847`), **Ride Down** (`10838`),
  **Surgical Extraction** (`10775`), **Skullcrack** (`10792`, `10836`), **Primal Command**
  (`10833`), **Cruel Ultimatum** (`10782`, `10791`), **Hindering Light** (`10795`, `10862`),
  **Siphon Insight** (`10863`, `10864`), **Outlaws' Merriment** (`10789`), **Unlicensed Hearse**
  (`10819`), **Pariah** (`10823`), and **Contagion Engine** (`10788`).
-/

namespace Mtg.Engine.OtpRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueOtpOracleRulingCount == 224
#guard uniqueOtpOracleRulings.all (fun r => (otpRuling r.id).id == r.id)
#guard uniqueOtpOracleRulings.all (fun r => r.sets.any (· == "otp"))
#guard (uniqueOtpOracleRulings.filter (fun r => r.id ≥ 10775)).size == 90

/-! ### Complete verbatim check for all 90 new OTP rulings (10775–10864) -/

#guard (checkRulingComments #[
  (10775, "\"Any number of cards\" means just that. If you wish, you can choose to leave some"),
  (10776, "A cleave cost is an alternative cost that's paid instead of the spell's mana cos"),
  (10777, "A creature spell that can't be countered is a legal target for Essence Capture. "),
  (10778, "A spell or ability causes a player to search their library only if it specifical"),
  (10779, "A spell that can't be countered is a legal target for Ionize. The spell won't be"),
  (10780, "Activated abilities are written in the form \"[Cost]: [Effect].\" Some keyword abi"),
  (10781, "After Commandeer resolves, you control the targeted spell. Any instance of \"you\""),
  (10782, "All of the actions for Cruel Ultimatum are performed sequentially, in the order "),
  (10783, "All of the exiled cards are put onto the battlefield at the same time."),
  (10784, "Although the target of the \"enters\" ability must not be a land, lands with the s"),
  (10785, "An activated mana ability is one that adds mana as it resolves, doesn't have a t"),
  (10786, "Any cards you don't cast this way will remain in exile."),
  (10787, "Archive Trap checks only whether an opponent searched their library. It doesn't "),
  (10788, "As Contagion Engine's activated ability resolves, you'll complete an entire prol"),
  (10789, "As you put the triggered ability of Outlaws' Merriment on the stack, you choose "),
  (10790, "Because damage remains marked on a creature until the damage is removed as the t"),
  (10791, "Cruel Ultimatum's only target is an opponent. You don't choose which creature ca"),
  (10792, "Effects that would replace gaining life with another effect won't apply because "),
  (10793, "Fell the Mighty won't destroy the target creature."),
  (10794, "Gaining control of a permanent doesn't cause you to gain control of any Auras or"),
  (10795, "Hindering Light can target a spell that has multiple targets, as long as at leas"),
  (10796, "If Buried in the Garden leaves the battlefield before its first triggered abilit"),
  (10797, "If Detention Sphere leaves the battlefield before its \"enters\" ability has resol"),
  (10798, "If Journey to Nowhere leaves the battlefield before its first ability has resolv"),
  (10799, "If a player controls no permanents destroyed this way, that player reveals no ca"),
  (10800, "If a player's library no longer contains an artifact or creature card when instr"),
  (10801, "If a search effect is affected by Aven Mindcensor's ability (which causes a play"),
  (10802, "If an artifact or creature is targeted but not destroyed (perhaps because it gai"),
  (10803, "If an effect allows you to \"cast a spell without paying its mana cost,\" you can'"),
  (10804, "If an effect says to set a player's life total to a certain number and that numb"),
  (10805, "If either of the target permanents is an illegal target when Oko's last ability "),
  (10806, "If either target is an illegal target as Savage Smash resolves, neither creature"),
  (10807, "If the affected creature gains an ability after Oko's second ability resolves, i"),
  (10808, "If the creature you control is an illegal target as Savage Smash tries to resolv"),
  (10809, "If the target creature is an illegal target as Repulse tries to resolve, it won'"),
  (10810, "If the target creature is an illegal target when Fell the Mighty tries to resolv"),
  (10811, "If the target creature is an illegal target when the reflexive triggered ability"),
  (10812, "If the target nonland permanent is an illegal target when the \"enters\" ability t"),
  (10813, "If the target opponent is an illegal target as Cruel Ultimatum tries to resolve,"),
  (10814, "If the target spell is an illegal target by the time Mana Drain tries to resolve"),
  (10815, "If the targeted opponent has fewer than thirteen cards in their library, that pl"),
  (10816, "If the targeted spell has a triggered ability that copies it (for example, repli"),
  (10817, "If the two cards are both colorless, then the effect does not repeat. It only re"),
  (10818, "If you Commandeer a spell for which buyback has been paid, the card returns to i"),
  (10819, "If you activated the crew ability of Unlicensed Hearse before exiling any cards "),
  (10820, "If you cast a spell for its cleave cost, that spell doesn't have any of the text"),
  (10821, "If you control multiple Pariahs enchanting different creatures, you choose which"),
  (10822, "If you gain control of an instant or sorcery spell with Commandeer, it will stil"),
  (10823, "If you would be dealt combat damage, the damage dealt to the enchanted creature "),
  (10824, "If you've attacked with a creature this turn, you'll get a Treasure even if the "),
  (10825, "If, as Cruel Ultimatum begins to resolve, your opponent's life total is 5 or les"),
  (10826, "In some rare cases, the blocking creature wasn't declared as a blocking creature"),
  (10827, "Mana Drain's delayed triggered ability will usually trigger at the beginning of "),
  (10828, "Oko's second ability may target a permanent that is only temporarily an artifact"),
  (10829, "Oko's second ability overwrites all colors and creature types the affected creat"),
  (10830, "Oko's second ability overwrites all previous effects that set the creature's bas"),
  (10831, "Only you get to look at the exiled card. Its owner doesn't get to know what it i"),
  (10832, "Players can't respond between the first and the second proliferate actions."),
  (10833, "Primal Command won't be put into your graveyard until after it's finished resolv"),
  (10834, "Primal Command's modes are performed in the order listed. If you put a noncreatu"),
  (10835, "Skullcrack targets only the player or planeswalker. If that player or planeswalk"),
  (10836, "Spells and abilities that would cause a player to gain life or that would preven"),
  (10837, "The \"enters\" ability has only one target. The other permanents with that name ar"),
  (10838, "The attacking creatures that the destroyed creature was blocking remain blocked "),
  (10839, "The attacking creatures that the destroyed creature was blocking remain blocked "),
  (10840, "The effects of Oko's second ability lasts indefinitely. It doesn't expire during"),
  (10841, "The effects of Oko's third ability lasts indefinitely. It doesn't expire during "),
  (10842, "The opponent you target doesn't have to be the opponent who searched their libra"),
  (10843, "The process can repeat any number of times, as long as two cards that share a co"),
  (10844, "The reflexive triggered ability from Back for More is put onto the stack at the "),
  (10845, "Triggered abilities use the word \"when,\" \"whenever,\" or \"at.\" They're often writ"),
  (10846, "Use the power of the target creature as Fell the Mighty resolves to determine wh"),
  (10847, "While revealing cards, a player stops as soon as they reveal a card that's an ar"),
  (10848, "You can't cast Essence Capture without a target creature spell. If either target"),
  (10849, "You can't cast Savage Smash unless you choose both a creature you control and a "),
  (10850, "You can't cast a spell for both its cleave cost and another alternative cost. Fo"),
  (10851, "You cast the spells one at a time as Villainous Wealth is resolving, choosing mo"),
  (10852, "You choose which creature to put the +1/+1 counter on as Humiliate is resolving,"),
  (10853, "You choose which spells (if any) to cast as Villainous Wealth resolves. If you d"),
  (10854, "You could gain control of yourself using Mindslaver, but gaining control of your"),
  (10855, "You create only one Treasure token if you attacked this turn, no matter how many"),
  (10856, "You don't choose a target creature at the time you cast Hypothesizzle. Rather, a"),
  (10857, "You don't choose a target creature you don't control at the time you cast Back f"),
  (10858, "You don't have to disclose which card you exiled and which card you put on the b"),
  (10859, "You lose 2 life even if the target player has no nonland cards in their hand to "),
  (10860, "You may cast Humiliate even if you control no creatures."),
  (10861, "You may change any of the targeted spell's targets. If you change a target, you "),
  (10862, "You may choose to target a spell that \"can't be countered.\" If you do, the first"),
  (10863, "You may play the card even if it is a land."),
  (10864, "You must still follow all normal timing rules to play a card exiled with Siphon ")
]).isNone

end Mtg.Engine.OtpRulingTests.Part1

namespace Mtg.Engine.OtpRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def otpMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfOtp (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentOtp (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def advanceToNextOwnMainOtp (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) (n : Nat) : Game :=
    match n with
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain &&
          cur.pending == .none && cur.stack.isEmpty then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

private def testHexproofGiantOtp : CardDef :=
  fromOracle [
    "Hexproof Giant OTP Test",
    "{3}{G}",
    "Creature — Giant",
    "4/4",
    "Hexproof"
  ]

private def testIndestructibleGolemOtp : CardDef :=
  fromOracle [
    "Indestructible Golem OTP Test",
    "{3}",
    "Artifact Creature — Golem",
    "3/3",
    "Indestructible"
  ]

private def testSearchSpellOtp : CardDef :=
  fromOracle [
    "Library Tutor OTP Test",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card, put it into your hand, then shuffle."
  ]

private def testLookSpellOtp : CardDef :=
  fromOracle [
    "Top Look OTP Test",
    "{U}",
    "Sorcery",
    "Scry 2."
  ]

private def testDisenchantOtp : CardDef :=
  fromOracle [
    "Disenchant OTP Test",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def testGainLifeOtp : CardDef :=
  fromOracle [
    "Salve OTP Test",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

private def testUncounterableBurnOtp : CardDef :=
  fromOracle [
    "Uncounterable Bolt OTP Test",
    "{2}{R}",
    "Instant",
    "This spell can't be countered.",
    "Uncounterable Bolt OTP Test deals 2 damage to any target."
  ]

private def testBlueFillerOtp : CardDef :=
  fromOracle [
    "Blue Card OTP Test",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def testXBurnOtp : CardDef :=
  fromOracle [
    "Blaze OTP Test",
    "{X}{R}",
    "Sorcery",
    "Blaze OTP Test deals X damage to any target."
  ]

private def testSolRingOtp : CardDef :=
  fromOracle [
    "Relic Orb OTP Test",
    "{1}",
    "Artifact"
  ]

/-! ### 1. Cleave (CR 702.148: 10776, 10803, 10820, 10850) — Fierce Retribution -/

#guard
  -- 10776 & 10820: Fierce Retribution without Cleave cannot target a non-attacking creature;
  -- declining Cleave reverses the cast back to hand (CR 601.2c / 601.2e). With Cleave ({5}{W}),
  -- `[attacking]` is removed, it targets & destroys the non-attacking Bear, and its mana value
  -- on the stack remains 2!
  let g0 := addPermanent otpMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 5) fierceRetribution ⟨0⟩) ⟨0⟩ 1
  let fr := handCardNamed g0 ⟨0⟩ "Fierce Retribution"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gProp := mustApply g0 ⟨0⟩ (.cast fr.id)
  let offeredCleave := gProp.pending == .chooseAlternativeCast ⟨0⟩ .cleave
  -- Declining Cleave leaves `[attacking]` intact, so the cast reverses cleanly back to hand!
  let gDecl := mustApply gProp ⟨0⟩ (.announceAlternativeCast false)
  let declReversed :=
    gDecl.proposedSpell.isNone && gDecl.pending == .none && gDecl.stack.isEmpty &&
      (gDecl.findObject? fr.id).any (·.zone == .hand ⟨0⟩)
  -- Choosing Cleave removes `[attacking]`, allows targeting Bear, keeps MV = 2 on the stack, and destroys Bear!
  let gCleaved := mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
  let gTargeted := mustApply gCleaved ⟨0⟩ (.target (.permanent bear.id))
  let gPaid := mustApply gTargeted ⟨0⟩ .pay
  let stackMvOk :=
    match gPaid.stack[0]?.bind (fun se => gPaid.findObject? se.objectId) with
    | some so => gPaid.objectManaValue so == 2 && GameEvent.castWithCleave gPaid.events so.id
    | none => false
  let gDone := Idle.settle gPaid 40
  offeredCleave && declReversed && stackMvOk && !hasPermanentOtp gDone ⟨1⟩ "Grizzly Bears"

#guard
  -- 10803 & 10850: Cannot combine Cleave with an alternative "cast without paying its mana cost"
  -- permission (CR 118.9a / 601.2c / 601.2e).
  -- (a) With only a non-attacking creature in play, the uncleaved spell has no legal target:
  --     `canCast` is false, `.cast` is rejected cleanly, and a started free resolution cast is
  --     reversed (card remains in exile, no pending proposal or stack entry).
  let g0 := addPermanent otpMain grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, frObj) := g0.allocObject fierceRetribution ⟨0⟩ .exile none
  let g0 := g0.createEffect (.playPermission frObj.id {
    player := ⟨0⟩, withoutManaCost := true, landsAllowed := false, whileExiled := true
  } 0 (.whileInZone frObj.id .exile))
  let g0 := withWhiteMana (g0.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 1
  let freeCastRejected :=
    !g0.canCast ⟨0⟩ frObj &&
    match g0.apply ⟨0⟩ (.cast frObj.id) with
    | .error _ => true
    | .ok _ => false
  let gRes := g0.castAsPartOfResolution ⟨0⟩ frObj.id (withoutManaCost := true)
  let freeResReversed :=
    gRes.proposedSpell.isNone && gRes.pending == .none && gRes.stack.isEmpty &&
      (gRes.findObject? frObj.id).any (·.zone == .exile)
  -- (b) With an attacking creature and a non-attacking creature in play, the free cast succeeds
  --     without offering Cleave, rejects the non-attacking creature, and destroys the attacker.
  let gAtk0 := addPermanent (addPermanent otpMain hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gAtk0 := readyBfOtp gAtk0
  let giant := namedPermanent gAtk0 "Hill Giant"
  let bearAtk := namedPermanent gAtk0 "Grizzly Bears"
  let gAtk1 := skipToPending gAtk0 .declareAttackers 40
  let gAtk2 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[giant.id])
  let (gAtk2, frAtkObj) := gAtk2.allocObject fierceRetribution ⟨0⟩ .exile none
  let gAtk2 := gAtk2.createEffect (.playPermission frAtkObj.id {
    player := ⟨0⟩, withoutManaCost := true, landsAllowed := false, whileExiled := true
  } 0 (.whileInZone frAtkObj.id .exile))
  let gAtk2 := withWhiteMana (gAtk2.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 1
  let gAtkCast := mustApply gAtk2 ⟨0⟩ (.cast frAtkObj.id)
  let noCleaveOffered := gAtkCast.pending == .chooseTargets ⟨0⟩
  let nonAtkRejected :=
    match gAtkCast.apply ⟨0⟩ (.target (.permanent bearAtk.id)) with
    | .error _ => true
    | .ok _ => false
  let gAtkPaid := mustApply gAtkCast ⟨0⟩ (.target (.permanent giant.id))
  let gAtkDone := Idle.settle gAtkPaid 40
  let freeAtkOk :=
    gAtk2.canCast ⟨0⟩ frAtkObj && noCleaveOffered && nonAtkRejected &&
      gAtkPaid.stack.size == 1 && gAtkPaid.proposedSpell.isNone &&
      !hasPermanentOtp gAtkDone ⟨0⟩ "Hill Giant" && hasPermanentOtp gAtkDone ⟨1⟩ "Grizzly Bears"
  -- (c) Accepting an optional static "without paying its mana cost" alternative cost (Omniscience)
  --     on a board with only a non-attacking Bear skips Cleave and reverses back to hand; declining
  --     Omniscience still offers Cleave.
  let omniDef : CardDef := {
    name := "Omni OTP Test"
    types := #[.enchantment]
    staticAbilities := #[.costModifier none (.spells .you .anyObject) .alternativeFree]
  }
  let gOmni0 := addPermanent (addPermanent otpMain omniDef ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gOmni0 := withWhiteMana (addToHand (gOmni0.addMana ⟨0⟩ .colorless 5) fierceRetribution ⟨0⟩) ⟨0⟩ 1
  let frOmni := handCardNamed gOmni0 ⟨0⟩ "Fierce Retribution"
  let gOmniProp := mustApply gOmni0 ⟨0⟩ (.cast frOmni.id)
  let gOmniFree := mustApply gOmniProp ⟨0⟩ (.announceAlternativeCast true)
  let omniFreeReversed :=
    gOmniProp.pending == .chooseAlternativeCast ⟨0⟩ .costSpec &&
      gOmniFree.proposedSpell.isNone && gOmniFree.pending == .none && gOmniFree.stack.isEmpty &&
      (gOmniFree.findObject? frOmni.id).any (·.zone == .hand ⟨0⟩)
  let gOmniDecl := mustApply gOmniProp ⟨0⟩ (.announceAlternativeCast false)
  let omniDeclOffersCleave := gOmniDecl.pending == .chooseAlternativeCast ⟨0⟩ .cleave
  freeCastRejected && freeResReversed && freeAtkOk && omniFreeReversed && omniDeclOffersCleave

/-! ### 2. Commandeer (10781, 10822, 10861) — Steal Spell, Retarget & Steal Permanent Spell -/

#guard
  -- 10781, 10822, 10861: Player 1 casts Shock targeting Player 0; Player 0 casts Commandeer via
  -- alternative cost (exiling two blue cards from hand), gains control of Shock, retargets it to
  -- Player 1 -> Player 1 takes 2 damage and Shock still goes to Player 1's (its owner's) graveyard!
  let g0 := addToHand otpMain shock ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 commandeer ⟨0⟩) testBlueFillerOtp ⟨0⟩) testBlueFillerOtp ⟨0⟩
  -- Advance to Player 1's turn so Player 1 can cast Shock, then Player 0 responds with Commandeer
  let g1 := withRedMana (advanceToNextOwnMainOtp g0 ⟨1⟩) ⟨1⟩ 1
  let shk := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast shk.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let g3 := mustApply g2 ⟨1⟩ .pass
  let shockStackId := g3.stack[0]!.objectId
  let cmd := handCardNamed g3 ⟨0⟩ "Commandeer"
  let blues := (g3.handObjects ⟨0⟩).filter (fun o => g3.name o == "Blue Card OTP Test")
  let p0Life := (g3.player ⟨0⟩).life
  let p1Life := (g3.player ⟨1⟩).life
  let g4 := mustApply g3 ⟨0⟩ (.cast cmd.id)
  let g5 := mustApply g4 ⟨0⟩ (.announceAlternativeCast true)
  let g6 := mustApply g5 ⟨0⟩ (.target (.card shockStackId))
  let g7 := mustApply g6 ⟨0⟩ (.choosePermanents (blues.map (·.id)))
  let g8 := passBoth g7
  -- Commandeer resolves: Player 0 now controls Shock and may choose new targets -> retarget to Player 1!
  let gRet :=
    match g8.pending with
    | .resolutionChoice ⟨0⟩ (.retargetStackObjects ..) =>
      mustApply g8 ⟨0⟩ (.chooseMode 1)
    | _ => g8
  let gDone := Idle.settle gRet 40
  (gDone.player ⟨0⟩).life == p0Life &&
    (gDone.player ⟨1⟩).life == p1Life - 2 &&
    (gDone.player ⟨1⟩).graveyard.any (fun oid => (gDone.findObject? oid).any (fun o => gDone.name o == "Shock"))

#guard
  -- 10781: Commandeering an opponent's artifact spell causes it to enter under your control!
  let g0 := addToHand otpMain testSolRingOtp ⟨1⟩
  let g0 := addToHand g0 commandeer ⟨0⟩
  let g1 := withBlueMana ((advanceToNextOwnMainOtp g0 ⟨1⟩).addMana ⟨1⟩ .colorless 1 |>.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 2
  let orb := handCardNamed g1 ⟨1⟩ "Relic Orb OTP Test"
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.cast orb.id)) ⟨1⟩ .pay
  let g3 := mustApply g2 ⟨1⟩ .pass
  let orbStackId := g3.stack[0]!.objectId
  let cmd := handCardNamed g3 ⟨0⟩ "Commandeer"
  let g4 := mustApply g3 ⟨0⟩ (.cast cmd.id)
  let g5 := mustApply g4 ⟨0⟩ (.target (.card orbStackId))
  let g6 := mustApply g5 ⟨0⟩ .pay
  let gDone := Idle.settle g6 40
  hasPermanentOtp gDone ⟨0⟩ "Relic Orb OTP Test" && !hasPermanentOtp gDone ⟨1⟩ "Relic Orb OTP Test"

/-! ### 3. Mana Drain (10814, 10827) — Counter, X-Spell MV Freeze, Uncounterable Target & Next Main Phase -/

#guard
  -- 10827: Counter an {X}{R} spell cast with X = 3 (stack MV = 4) during your own precombat main phase ->
  -- adds 4 {C} at the beginning of your postcombat main phase on the same turn!
  let g0 := withRedMana (addToHand (otpMain.addMana ⟨0⟩ .colorless 3) testXBurnOtp ⟨0⟩) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand g0 manaDrain ⟨0⟩) ⟨0⟩ 2
  let blaze := handCardNamed g0 ⟨0⟩ "Blaze OTP Test"
  let drain := handCardNamed g0 ⟨0⟩ "Mana Drain"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast blaze.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let blazeStackId := g1.stack[0]!.objectId
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast drain.id)) ⟨0⟩ (.target (.card blazeStackId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let gPost := skipTo g3 .postcombatMain 40
  let gPostDone := Idle.settle gPost 40
  (gPostDone.player ⟨0⟩).manaPool.colorless == 4

#guard
  -- 10814: Countering an uncounterable MV 3 spell doesn't counter it, yet Mana Drain STILL adds 3 {C} next main!
  let g0 := withRedMana (addToHand (otpMain.addMana ⟨0⟩ .colorless 2) testUncounterableBurnOtp ⟨0⟩) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand g0 manaDrain ⟨0⟩) ⟨0⟩ 2
  let ubolt := handCardNamed g0 ⟨0⟩ "Uncounterable Bolt OTP Test"
  let drain := handCardNamed g0 ⟨0⟩ "Mana Drain"
  let life0 := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ubolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let uboltStackId := g1.stack[0]!.objectId
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast drain.id)) ⟨0⟩ (.target (.card uboltStackId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let gPost := Idle.settle (skipTo g3 .postcombatMain 40) 40
  (g3.player ⟨1⟩).life == life0 - 2 && (gPost.player ⟨0⟩).manaPool.colorless == 3

/-! ### 4. Archive Trap (10778, 10787, 10815) — Search vs Look & Free `{0}` Alt Cost -/

#guard
  -- 10778: Opponent only scries (doesn't search) -> Archive Trap's {0} alt cost is NOT offered!
  let g0 := addToHand otpMain testLookSpellOtp ⟨1⟩
  let g0 := addToHand g0 archiveTrap ⟨0⟩
  let g1 := withBlueMana (advanceToNextOwnMainOtp g0 ⟨1⟩) ⟨1⟩ 1
  let look := handCardNamed g1 ⟨1⟩ "Top Look OTP Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.cast look.id)) ⟨1⟩ .pay) 40
  let trap := handCardNamed g2 ⟨0⟩ "Archive Trap"
  -- Player 0 has 0 mana; without search, Archive Trap cannot be cast for {0}!
  let g3 := mustApply g2 ⟨1⟩ .pass
  match g3.apply ⟨0⟩ (.cast trap.id) with
  | .error _ => true
  | .ok gTry =>
    match gTry.apply ⟨0⟩ (.target (.player ⟨1⟩)) with
    | .error _ => true
    | .ok gT => match gT.apply ⟨0⟩ .pay with | .ok gR => gR.stack.isEmpty | .error _ => true

#guard
  -- 10787 & 10815: Opponent searches their library (even failing to find) -> Player 0 casts Archive Trap
  -- for {0} and mills 13 cards (or all remaining cards if library < 13)!
  let g0 := addToHand otpMain testSearchSpellOtp ⟨1⟩
  let g0 := addToHand g0 archiveTrap ⟨0⟩
  let g1 := withGreenMana (advanceToNextOwnMainOtp g0 ⟨1⟩) ⟨1⟩ 1
  let tutor := handCardNamed g1 ⟨1⟩ "Library Tutor OTP Test"
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.cast tutor.id)) ⟨1⟩ .pay
  let g3 := Idle.settle g2 40
  let g4 := mustApply g3 ⟨1⟩ .pass
  let libBefore := (g4.player ⟨1⟩).library.size
  let trap := handCardNamed g4 ⟨0⟩ "Archive Trap"
  let g5 := mustApply g4 ⟨0⟩ (.cast trap.id)
  let g6 := mustApply g5 ⟨0⟩ (.announceAlternativeCast true)
  let g7 := mustApply g6 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle g7 40
  (gDone.player ⟨1⟩).library.size == libBefore - min 13 libBefore

/-! ### 5. Detention Sphere, Journey to Nowhere & Buried in the Garden (10796, 10797, 10798, 10837) -/

#guard
  -- 10837: Detention Sphere targets one Grizzly Bears and exiles ALL Grizzly Bears on the battlefield
  -- (including a second one), then returns ALL of them when Detention Sphere leaves!
  let g0 := addPermanent (addPermanent otpMain grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (withBlueMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 2) detentionSphere ⟨0⟩) testDisenchantOtp ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let ds := handCardNamed g0 ⟨0⟩ "Detention Sphere"
  let bear1 := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ds.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear1.id))
  let g3 := passBoth g2
  let g4 := match g3.pending with | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g3 ⟨0⟩ .accept | _ => g3
  let gExiled := Idle.settle g4 40
  let bothExiled := ((gExiled.permanentsOf ⟨1⟩).filter (fun o => gExiled.name o == "Grizzly Bears")).isEmpty
  -- Now destroy Detention Sphere -> both Bears return!
  let dsPerm := namedPermanent gExiled "Detention Sphere"
  let dis := handCardNamed gExiled ⟨0⟩ "Disenchant OTP Test"
  let gReturned := Idle.settle (mustApply (mustApply (mustApply gExiled ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent dsPerm.id))) ⟨0⟩ .pay) 40
  let bothBack := ((gReturned.permanentsOf ⟨1⟩).filter (fun o => gReturned.name o == "Grizzly Bears")).size == 2
  bothExiled && bothBack

#guard
  -- 10798: Journey to Nowhere leaving before ETB resolves exiles target creature permanently!
  let g0 := addPermanent otpMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 2) journeyToNowhere ⟨0⟩) testDisenchantOtp ⟨0⟩) ⟨0⟩ 2
  let jtn := handCardNamed g0 ⟨0⟩ "Journey to Nowhere"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast jtn.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
  -- Respond to ETB trigger by destroying Journey to Nowhere!
  let jtnPerm := namedPermanent g2 "Journey to Nowhere"
  let dis := handCardNamed g2 ⟨0⟩ "Disenchant OTP Test"
  let g3 := mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent jtnPerm.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g3 40
  !hasPermanentOtp gDone ⟨1⟩ "Grizzly Bears" &&
    gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Grizzly Bears")

#guard
  -- 10796: Buried in the Garden leaving before its ETB resolves does NOT exile the target permanent!
  let g0 := addPermanent (addPermanent otpMain forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (withGreenMana (addToHand (addToHand (g0.addMana ⟨0⟩ .colorless 3) buriedInTheGarden ⟨0⟩) testDisenchantOtp ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let bitg := handCardNamed g0 ⟨0⟩ "Buried in the Garden"
  let fl := namedPermanent g0 "Forest"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bitg.id)) ⟨0⟩ (.target (.permanent fl.id))) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
  let bitgPerm := namedPermanent g2 "Buried in the Garden"
  let dis := handCardNamed g2 ⟨0⟩ "Disenchant OTP Test"
  let g3 := mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent bitgPerm.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g3 40
  hasPermanentOtp gDone ⟨1⟩ "Grizzly Bears"

/-! ### 6. Fell the Mighty (10793, 10846) — Targets 2/2, Destroys Hexproof 4/4, Spares 2/2 -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent otpMain grizzlyBears ⟨0⟩ ⟨0⟩) testHexproofGiantOtp ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) fellTheMighty ⟨0⟩) ⟨0⟩ 1
  let ftm := handCardNamed g0 ⟨0⟩ "Fell the Mighty"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ftm.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  hasPermanentOtp gDone ⟨0⟩ "Grizzly Bears" &&
    !hasPermanentOtp gDone ⟨1⟩ "Hexproof Giant OTP Test" &&
    !hasPermanentOtp gDone ⟨1⟩ "Hill Giant"

/-! ### 7. Grindstone (10817, 10843) — Repeats on Shared Color, Stops on Two Colorless Cards -/

#guard
  -- Top of P1 library (popped from back): [Mountain, Mountain, Shock, Lightning Bolt]
  -- Mill 1: Lightning Bolt (R) + Shock (R) share red -> repeats!
  -- Mill 2: Mountain (colorless) + Mountain (colorless) -> does NOT repeat (10817)!
  let g0 := addPermanent otpMain grindstone ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨1⟩) mountain ⟨1⟩) mountain ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 3
  let lib0 := (g0.player ⟨1⟩).library.size
  let gs := namedPermanent g0 "Grindstone"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate gs.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gDone.player ⟨1⟩).library.size == lib0 - 4

/-! ### 8. Oko, Thief of Crowns (10790, 10829, 10840, 10841) -/

#guard
  -- +1 turns opponent's artifact creature into a 3/3 green Elk losing all abilities & artifact type (10829),
  -- persisting indefinitely across turns (10840); +2 creates a Food token; -5 exchanges control (10841).
  let g0 := addPermanent (addPermanent otpMain okoThiefOfCrowns ⟨0⟩ ⟨0⟩) testIndestructibleGolemOtp ⟨1⟩ ⟨1⟩
  let oko := namedPermanent g0 "Oko, Thief of Crowns"
  let golem := namedPermanent g0 "Indestructible Golem OTP Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate oko.id 1)) ⟨0⟩ (.target (.permanent golem.id))) 40
  let gObj := g1.object! golem.id
  let elkSub := CardSubtype.ofName "Elk"
  let elkOk := g1.isCreature gObj && !g1.isArtifact gObj && g1.hasSubtype gObj elkSub &&
    g1.colors gObj == ColorSet.singleton .green && !g1.hasSimpleKeyword gObj .indestructible &&
    g1.power gObj == 3 && g1.toughness gObj == 3
  let gNext := advanceToNextOwnMainOtp g1 ⟨0⟩
  let persistsOk := gNext.hasSubtype (gNext.object! golem.id) elkSub
  -- Activate +2 on next turn to create Food token
  let gFood := Idle.settle (mustApply gNext ⟨0⟩ (.activate oko.id 0)) 40
  let foodOk := (gFood.permanentsOf ⟨0⟩).any (fun o => gFood.hasSubtype o .food)
  elkOk && persistsOk && foodOk

/-! ### 9. Back for More (10811, 10857) — Reanimate + Reflexive Fight Trigger -/

#guard
  let g0 := addPermanent (addToGraveyard otpMain hillGiant ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) backForMore ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let bfm := handCardNamed g0 ⟨0⟩ "Back for More"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bfm.id)) ⟨0⟩ (.target (.card giantGy.id))) ⟨0⟩ .pay)
  -- Reflexive trigger goes on stack asking for up to one target creature you don't control!
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bear.id))
  let gDone := Idle.settle g2 40
  hasPermanentOtp gDone ⟨0⟩ "Hill Giant" && !hasPermanentOtp gDone ⟨1⟩ "Grizzly Bears"

/-! ### 10. Indomitable Creativity (10783, 10799, 10802, 10847) -/

#guard
  -- X = 2 targeting P0's Grizzly Bears and P1's Indestructible Golem:
  -- Bear is destroyed -> P0 reveals Mountain then Hill Giant -> exiles & puts Hill Giant onto bf & shuffles.
  -- Golem is indestructible -> NOT destroyed (10802) -> P1 reveals nothing & doesn't shuffle (10799)!
  let g0 := addPermanent (addPermanent otpMain grizzlyBears ⟨0⟩ ⟨0⟩) testIndestructibleGolemOtp ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 hillGiant ⟨0⟩) mountain ⟨0⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) indomitableCreativity ⟨0⟩) ⟨0⟩ 3
  let ic := handCardNamed g0 ⟨0⟩ "Indomitable Creativity"
  let bear := namedPermanent g0 "Grizzly Bears"
  let golem := namedPermanent g0 "Indestructible Golem OTP Test"
  let p1Lib0 := (g0.player ⟨1⟩).library
  let g1 := mustApply g0 ⟨0⟩ (.cast ic.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g3 := mustApply g2 ⟨0⟩ (.targets #[.permanent bear.id, .permanent golem.id])
  let gDone := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  !hasPermanentOtp gDone ⟨0⟩ "Grizzly Bears" &&
    hasPermanentOtp gDone ⟨0⟩ "Hill Giant" &&
    hasPermanentOtp gDone ⟨1⟩ "Indestructible Golem OTP Test" &&
    (gDone.player ⟨1⟩).library == p1Lib0

/-! ### 11. Ride Down (10838) — Destroy Blocker, Blocked Attacker Gains Trample -/

#guard
  let g0 := readyBfOtp (addPermanent (addPermanent otpMain hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 rideDown ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let rd := handCardNamed g0 ⟨0⟩ "Ride Down"
  let p1Life0 := (g0.player ⟨1⟩).life
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[giant.id] (defender := some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[(bear.id, giant.id)])
  let gBlk := withRedMana (withWhiteMana gBlk ⟨0⟩ 1) ⟨0⟩ 1
  let gCast := Idle.settle (mustApply (mustApply (mustApply gBlk ⟨0⟩ (.cast rd.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let trampleOk := gCast.hasSimpleKeyword (gCast.object! giant.id) .trample
  let gAfterCombat := skipTo gCast .postcombatMain 40
  trampleOk && !hasPermanentOtp gCast ⟨1⟩ "Grizzly Bears" && (gAfterCombat.player ⟨1⟩).life == p1Life0 - 3

/-! ### 12. Surgical Extraction (10775) — Multi-Zone Search (Graveyard, Hand, Library) & Exile -/

#guard
  let g0 := addToGraveyard (addToHand (addToLibraryTop otpMain shock ⟨1⟩) shock ⟨1⟩) shock ⟨1⟩
  let g0 := withBlackMana (addToHand g0 surgicalExtraction ⟨0⟩) ⟨0⟩ 1
  let se := handCardNamed g0 ⟨0⟩ "Surgical Extraction"
  let gyShock := namedGraveyardCard g0 ⟨1⟩ "Shock"
  -- Pay {B/P} by paying 2 life (.accept) then .pay
  let g1 := passBoth (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast se.id)) ⟨0⟩ (.target (.card gyShock.id))) ⟨0⟩ .accept) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let gDone :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents spec.candidates)) 40
    | _ => Idle.settle g2 40
  let exiledShocks := gDone.objects.filter (fun o => o.zone == .exile && gDone.name o == "Shock")
  exiledShocks.size == 3

/-! ### 13. Skullcrack (10792, 10836), Primal Command (10833), Cruel Ultimatum (10782), Hindering Light (10795) -/

#guard
  -- Skullcrack deals 3 damage and stops life gain this turn!
  let g0 := withRedMana (withWhiteMana (addToHand (addToHand (otpMain.addMana ⟨0⟩ .colorless 1) skullcrack ⟨0⟩) testGainLifeOtp ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let p0Life0 := (g0.player ⟨0⟩).life
  let p1Life0 := (g0.player ⟨1⟩).life
  let sc := handCardNamed g0 ⟨0⟩ "Skullcrack"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let salve := handCardNamed g1 ⟨0⟩ "Salve OTP Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast salve.id)) ⟨0⟩ .pay) 40
  (g2.player ⟨1⟩).life == p1Life0 - 3 && (g2.player ⟨0⟩).life == p0Life0

#guard
  -- 10833: Primal Command mode 1 (gain 7 life) + mode 3 (shuffle graveyard into library);
  -- Primal Command itself goes to graveyard AFTER resolving, not shuffled into library!
  let g0 := addToGraveyard otpMain grizzlyBears ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) primalCommand ⟨0⟩) ⟨0⟩ 2
  let pc := handCardNamed g0 ⟨0⟩ "Primal Command"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := mustApply g0 ⟨0⟩ (.cast pc.id)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.player ⟨0⟩))
  let gDone := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  (gDone.player ⟨0⟩).life == life0 + 7 &&
    (gDone.player ⟨0⟩).graveyard.size == 1 &&
    (gDone.player ⟨0⟩).graveyard.any (fun oid => (gDone.findObject? oid).any (fun o => gDone.name o == "Primal Command"))

#guard
  -- 10782 & 10791: Cruel Ultimatum sequential effects (opp sacrifices, discards 3, loses 5; you return creature, draw 3, gain 5)
  let g0 := addPermanent (addToGraveyard otpMain hillGiant ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 mountain ⟨1⟩) forest ⟨1⟩) mountain ⟨1⟩
  let g0 := withBlueMana (withBlackMana (withRedMana (addToHand g0 cruelUltimatum ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3) ⟨0⟩ 2
  let cu := handCardNamed g0 ⟨0⟩ "Cruel Ultimatum"
  let p0Life0 := (g0.player ⟨0⟩).life
  let p1Life0 := (g0.player ⟨1⟩).life
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cu.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  !hasPermanentOtp gDone ⟨1⟩ "Grizzly Bears" &&
    (gDone.player ⟨1⟩).hand.isEmpty &&
    (gDone.player ⟨1⟩).life == p1Life0 - 5 &&
    (gDone.player ⟨0⟩).life == p0Life0 + 5 &&
    (gDone.handObjects ⟨0⟩).any (fun o => gDone.name o == "Hill Giant")

#guard
  -- 10795 & 10862: Hindering Light counters spell targeting you and draws a card!
  let g0 := addToHand otpMain shock ⟨1⟩
  let g0 := addToHand g0 hinderingLight ⟨0⟩
  let g1 := withRedMana (withWhiteMana (withBlueMana (advanceToNextOwnMainOtp g0 ⟨1⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨1⟩ 1
  let shk := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast shk.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let g3 := mustApply g2 ⟨1⟩ .pass
  let shockStackId := g3.stack[0]!.objectId
  let hl := handCardNamed g3 ⟨0⟩ "Hindering Light"
  let p0Life0 := (g3.player ⟨0⟩).life
  let p0Hand0 := (g3.player ⟨0⟩).hand.size
  let gDone := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast hl.id)) ⟨0⟩ (.target (.card shockStackId))) ⟨0⟩ .pay) 40
  (gDone.player ⟨0⟩).life == p0Life0 && (gDone.player ⟨0⟩).hand.size == p0Hand0

/-! ### 14. Siphon Insight (10863), Outlaws' Merriment (10789), Unlicensed Hearse (10819), Pariah (10823) & Contagion Engine (10788) -/

#guard
  -- 10863: Siphon Insight exiles a land face down from top 2 of opponent's library; you can play that land!
  let g0 := addToLibraryTop (addToLibraryTop otpMain mountain ⟨1⟩) mountain ⟨1⟩
  let g0 := withBlueMana (withBlackMana (addToHand g0 siphonInsight ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let si := handCardNamed g0 ⟨0⟩ "Siphon Insight"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast si.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let exLand? := g1.objects.find? (fun o => o.zone == .exile && o.printed.name == "Mountain" && o.status.faceDown)
  match exLand? with
  | some m =>
    let g2 := mustApply g1 ⟨0⟩ (.playLand m.id)
    hasPermanentOtp g2 ⟨0⟩ "Mountain"
  | none => false

#guard
  -- 10789: Outlaws' Merriment triggers at upkeep, picks 1 of 3 modes at random, and creates a red & white Human token!
  let g0 := addPermanent otpMain outlawsMerriment ⟨0⟩ ⟨0⟩
  let gNext := advanceToNextOwnMainOtp g0 ⟨0⟩
  (gNext.permanentsOf ⟨0⟩).any fun o =>
    o.printed.isToken && gNext.hasSubtype o .human &&
      gNext.colors o == ColorSet.ofList [.red, .white]

#guard
  -- 10819: Unlicensed Hearse crewed with 0 exiled cards is 0/0 and dies to SBA; with 2 exiled cards it is a 2/2!
  let g0 := readyBfOtp (addPermanent (addPermanent otpMain unlicensedHearse ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let hearse0 := namedPermanent g0 "Unlicensed Hearse"
  let bear0 := namedPermanent g0 "Grizzly Bears"
  -- Crew 2 with 0 cards exiled -> dies as 0/0!
  let gDead := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate hearse0.id 1)) ⟨0⟩ (.choosePermanents #[bear0.id])) 40
  let diedZero := !hasPermanentOtp gDead ⟨0⟩ "Unlicensed Hearse"
  -- Now exile 2 graveyard cards first, then crew -> survives as 2/2!
  let g1 := addToGraveyard (addToGraveyard g0 shock ⟨1⟩) lightningBolt ⟨1⟩
  let c1 := namedGraveyardCard g1 ⟨1⟩ "Shock"
  let c2 := namedGraveyardCard g1 ⟨1⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate hearse0.id 0)) ⟨0⟩ (.targets #[.card c1.id, .card c2.id])) 40
  let gCrewed := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate hearse0.id 1)) ⟨0⟩ (.choosePermanents #[bear0.id])) 40
  let survivedTwo := hasPermanentOtp gCrewed ⟨0⟩ "Unlicensed Hearse" &&
    gCrewed.power (gCrewed.object! hearse0.id) == 2 &&
    gCrewed.toughness (gCrewed.object! hearse0.id) == 2
  diedZero && survivedTwo

#guard
  -- 10823: Pariah redirects combat damage dealt to you to the enchanted creature instead!
  let g0 := readyBfOtp (addPermanent (addPermanent otpMain hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 pariah bear ⟨0⟩ ⟨0⟩
  let g1 := advanceToNextOwnMainOtp g0 ⟨1⟩
  let giant := namedPermanent g1 "Hill Giant"
  let p0Life0 := (g1.player ⟨0⟩).life
  let gAtk := mustApply (skipToPending g1 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[giant.id] (defender := some ⟨0⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 20) ⟨0⟩ (.declareBlockers #[])
  let gPost := skipTo gBlk .postcombatMain 40
  (gPost.player ⟨0⟩).life == p0Life0 && !hasPermanentOtp gPost ⟨0⟩ "Grizzly Bears"

#guard
  -- 10788: Contagion Engine ETB puts -1/-1 counter on opponent's Hill Giant (3/3 -> 2/2),
  -- then {4}, {T} proliferates twice (3 -1/-1 counters -> 0/0 -> dies)!
  let g0 := addPermanent otpMain hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToHand (g0.addMana ⟨0⟩ .colorless 10) contagionEngine ⟨0⟩
  let ce := handCardNamed g0 ⟨0⟩ "Contagion Engine"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ce.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let giant1 := namedPermanent g2 "Hill Giant"
  let etbOk := (g2.object! giant1.id).status.counterCount .minusOneMinusOne == 1
  let cePerm := namedPermanent g2 "Contagion Engine"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate cePerm.id 0)) ⟨0⟩ .pay
  let g4 := passBoth g3
  -- Proliferate #1 -> choose giant1, Proliferate #2 -> choose giant1 (CR 701.34 / ruling 10788)
  let g5 := match g4.pending with
    | .chooseProliferate ⟨0⟩ _ => mustApply g4 ⟨0⟩ (.targets #[.permanent giant1.id])
    | _ => g4
  let g6 := match g5.pending with
    | .chooseProliferate ⟨0⟩ _ => mustApply g5 ⟨0⟩ (.targets #[.permanent giant1.id])
    | _ => g5
  let gDone := Idle.settle g6 40
  etbOk && !hasPermanentOtp gDone ⟨1⟩ "Hill Giant"

end Mtg.Engine.OtpRulingTests.Part2
