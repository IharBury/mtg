import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Marvel Super Heroes Commander (MSC) card & mechanic smoke tests

Live `Game` checks exercising new MSC runtime features and unruled MSC cards:
- `Hyperion, Supreme Hero`: prevent all but 1 damage to you or a Hero you control.
- `Panther Habit`: prevent damage to equipped creature and put that many +1/+1 counters.
- `Reed Richards, Smartest Man`: draw four cards instead of the first non-draw-step draw each turn.
- `Progenitor's Icon`: next spell of chosen creature type has flash this turn (consumed on cast).
- `Advancing the Spirit`: first Power-up activation each turn costs `{0}`.
- `Flying Drone`: activated ability cost reduction when another flying creature entered this turn.
- `Quinjet Technician`: `{R}{R}` mana restricted to activating power-up abilities.
- `Secure Detention`: enchanted permanent can't attack/block and its activated & mana abilities can't be activated.
- `Hulk's Thunderclap`: optional Behold a Gamma (`onlyIf?` target slot 2 skipped when not beholding).
- `Rhino's Rampage`: fight excess damage triggers noncreature artifact destruction.
- `Thriving Grove`: enters choosing any color other than green (`ColorChoiceSpec.colorExcept`).
- `Containment Construct`: discarding a card exiles it from graveyard to play this turn.
-/

namespace Mtg.Engine.Tests.MarvelSuperHeroesCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscCardMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### `Hyperion, Supreme Hero` (`preventAllButDamageToPermanent` / `ToPlayer`) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand (addToHand mscCardMain lightningBolt ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 4)
    hyperionSupremeHero ⟨0⟩ ⟨0⟩
  let hyp := namedPermanent g0 "Hyperion, Supreme Hero"
  let lifeBefore := (g0.player ⟨0⟩).life
  -- Lightning Bolt (3 damage) at player ⟨0⟩ -> prevented down to 1 damage!
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let playerTookOne := (g1.player ⟨0⟩).life == lifeBefore - 1
  -- Shock (2 damage) at Hyperion (a Hero you control) -> prevented down to 1 damage!
  let shk := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ shk.id (.permanent hyp.id)) ⟨0⟩ .pay) 30
  let heroTookOne := (namedPermanent g2 "Hyperion, Supreme Hero").status.damage == 1
  playerTookOne && heroTookOne

/-! ### `Panther Habit` (`preventDamagePutCounters`) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand mscCardMain lightningBolt ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let gEq := addAttachedAura g0 pantherHabit bear ⟨0⟩ ⟨0⟩
  let bolt := handCardNamed gEq ⟨0⟩ "Lightning Bolt"
  let gAfter := Idle.settle (mustApply (proposeTargeted gEq ⟨0⟩ bolt.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let bearNow := namedPermanent gAfter "Grizzly Bears"
  bearNow.status.damage == 0 &&
    bearNow.status.counterCount .plusOnePlusOne == 3 &&
    gAfter.power bearNow == 5 && gAfter.toughness bearNow == 5

/-! ### `Reed Richards, Smartest Man` (`onceEachTurn` extra draw replacement) -/

#guard
  let g0 := addPermanent mscCardMain reedRichardsSmartestMan ⟨0⟩ ⟨0⟩
  let g0 := (List.range 8).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩) g0
  -- First non-draw-step draw this turn -> draws 4 cards instead of 1!
  let g1 := g0.draw ⟨0⟩ 1
  let firstDrawsFour := (g1.player ⟨0⟩).hand.size == 4
  -- Second non-draw-step draw this turn -> draws only 1 card (once each turn)!
  let g2 := g1.draw ⟨0⟩ 1
  let secondDrawsOne := (g2.player ⟨0⟩).hand.size == 5
  firstDrawsFour && secondDrawsOne

/-! ### `Progenitor's Icon` (`PlayerRule.nextSpellHasFlash`) -/

#guard
  -- Cast Progenitor's Icon and choose creature type "Bear" as it enters!
  let g0 := withRedMana (addToHand mscCardMain progenitorsIcon ⟨0⟩) ⟨0⟩ 3
  let iconHand := handCardNamed g0 ⟨0⟩ "Progenitor's Icon"
  let gIconCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast iconHand.id)) ⟨0⟩ .pay)
  let g0 := Idle.settle (mustApply gIconCast ⟨0⟩ (.chooseName "Bear")) 30
  -- Move to opponent's turn where Grizzly Bears (Bear) normally can't be cast!
  let gOpp := skipTo g0 .precombatMain 80
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 80 else gOpp
  let gOpp := (withGreenMana (addToHand (addToHand gOpp grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 6).receivePriority ⟨0⟩
  let bear1 := (gOpp.handObjects ⟨0⟩)[0]!
  let cantCastBefore := !(gOpp.apply ⟨0⟩ (.cast bear1.id)).isOk
  -- Activate Progenitor's Icon's second ability ({T}: next Bear spell has flash)
  let iconNow := namedPermanent gOpp "Progenitor's Icon"
  let gFlash := Idle.settle (mustApply gOpp ⟨0⟩ (.activate iconNow.id 1)) 30
  let gFlash := gFlash.receivePriority ⟨0⟩
  -- Now first Bear spell CAN be cast at instant speed!
  let b1 := (gFlash.handObjects ⟨0⟩)[0]!
  let gCast1 := Idle.settle (mustApply (mustApply gFlash ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 30
  let castFirstOk := onBattlefield gCast1 "Grizzly Bears"
  -- Second Bear spell can NO LONGER be cast (nextSpellHasFlash was consumed!)
  let gCast1P := gCast1.receivePriority ⟨0⟩
  let b2 := (gCast1P.handObjects ⟨0⟩)[0]!
  let secondBlocked := !(gCast1P.apply ⟨0⟩ (.cast b2.id)).isOk
  cantCastBefore && castFirstOk && secondBlocked

/-! ### `Advancing the Spirit` (`firstPowerUpFree`) & `Quinjet Technician` (`ManaSpend.powerUp`) -/

#guard
  -- Advancing the Spirit lets us activate Thanos's Power-up for {0} with an empty mana pool!
  let g0 := addPermanent (addPermanent mscCardMain advancingTheSpirit ⟨0⟩ ⟨0⟩)
    thanosTheMadTitan ⟨0⟩ ⟨0⟩
  let thanos := namedPermanent g0 "Thanos, the Mad Titan"
  let gAct := mustApply g0 ⟨0⟩ (.activate thanos.id 0)
  let gRes := Idle.settle gAct 40
  let freePowerUpOk := (namedPermanent gRes "Thanos, the Mad Titan").status.counterCount .plusOnePlusOne == 2
  -- Quinjet Technician's second mana ability adds {R}{R} spendable only on Power-up abilities
  let gQ0 := addPermanent mscCardMain quinjetTechnician ⟨0⟩ ⟨0⟩
  let qt := namedPermanent gQ0 "Quinjet Technician"
  let gQ1 := mustApply gQ0 ⟨0⟩ (.activateManaAbility qt.id 1 #[.colored .red, .colored .red] #[])
  let qtPool := (gQ1.player ⟨0⟩).manaPool
  let restrictedRedOk := qtPool.total == 2 &&
    qtPool.units.all (fun u => u.mana == .colored .red && u.restriction == some (.onlyForAbilities .powerUp))
  freePowerUpOk && restrictedRedOk

/-! ### `Flying Drone` (`evalActivationManaReductions`) -/

#guard
  let g0 := addPermanent (addToLibraryTop mscCardMain mountain ⟨0⟩) flyingDrone ⟨0⟩ ⟨0⟩
  let drone := namedPermanent g0 "Flying Drone"
  -- Without another flying creature entering this turn, {1}{U}, {T} reverses on pay with 0 mana (CR 734.1)
  let gUnredPay := mustApply (mustApply g0 ⟨0⟩ (.activate drone.id 0)) ⟨0⟩ .pay
  let cantActivateUnreduced := gUnredPay.stack.isEmpty && !(namedPermanent gUnredPay "Flying Drone").status.tapped
  -- Have another flying creature enter this turn -> activation cost becomes {0}, {T}!
  let flyer := creature "Test Bird" ManaCost.empty #[.bird] 1 1 (keywords := #[Keyword.flying])
  let gEntered := mshEnter g0 flyer
  let gAct := mustApply gEntered ⟨0⟩ (.activate drone.id 0)
  let reducedOk := gAct.stack.size == 1 && (namedPermanent gAct "Flying Drone").status.tapped
  cantActivateUnreduced && reducedOk

/-! ### `Secure Detention` (`cantActivateAbilitiesOfObject`, blocks mana abilities too) -/

#guard
  let g0 := addPermanent mscCardMain llanowarElves ⟨0⟩ ⟨0⟩
  let elves := namedPermanent g0 "Llanowar Elves"
  let gAtt := addAttachedAura g0 secureDetention elves ⟨1⟩ ⟨1⟩
  -- Llanowar Elves cannot tap for mana AND cannot attack!
  let manaBlocked := !(gAtt.apply ⟨0⟩ (.tapForMana elves.id (.colored .green))).isOk
  let gDecl := passBoth (skipTo gAtt .beginningOfCombat 40)
  let attackBlocked := !(gDecl.apply ⟨0⟩ (.declareAttackers #[elves.id])).isOk
  manaBlocked && attackBlocked

/-! ### `Hulk's Thunderclap` (optional Behold Gamma + `onlyIf?` target slot 2) -/

#guard
  -- Case 1: NO Gamma card/permanent -> skips optional behold prompt AND skips slot 2 target!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand mscCardMain hulksThunderclap ⟨0⟩) ⟨0⟩ 2)
    hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let tc := handCardNamed g0 ⟨0⟩ "Hulk's Thunderclap"
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast tc.id)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent giant.id))
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bear.id))
  let gRes1 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 30
  let withoutBeholdOk := !onBattlefield gRes1 "Grizzly Bears" && onBattlefield gRes1 "Hill Giant"
  -- Case 2: Controlling a Gamma creature (`Abomination, World Ravager`) + opponent artifact (`Progenitor's Icon`)
  let gB0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand mscCardMain hulksThunderclap ⟨0⟩) ⟨0⟩ 2)
    abominationWorldRavager ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) progenitorsIcon ⟨1⟩ ⟨1⟩
  let tcB := handCardNamed gB0 ⟨0⟩ "Hulk's Thunderclap"
  let abom := namedPermanent gB0 "Abomination, World Ravager"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let iconB := namedPermanent gB0 "Progenitor's Icon"
  let gB1 := mustApply gB0 ⟨0⟩ (.cast tcB.id)
  -- Prompts optional behold Gamma -> accept!
  let gB2 := mustApply gB1 ⟨0⟩ .accept
  -- Now asks for 3 targets (Abomination, Grizzly Bears, Progenitor's Icon)!
  let gB3 := mustApply gB2 ⟨0⟩ (.target (.permanent abom.id))
  let gB4 := mustApply gB3 ⟨0⟩ (.target (.permanent bearB.id))
  let gB5 := mustApply gB4 ⟨0⟩ (.target (.permanent iconB.id))
  let gB6 := mustApply gB5 ⟨0⟩ .pay
  let gBRes := Idle.settle gB6 40
  let withBeholdOk := !onBattlefield gBRes "Grizzly Bears" && !onBattlefield gBRes "Progenitor's Icon"
  withoutBeholdOk && withBeholdOk

/-! ### `Rhino's Rampage` (Fight excess damage trigger) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand mscCardMain rhinosRampage ⟨0⟩) ⟨0⟩ 1)
    hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) progenitorsIcon ⟨1⟩ ⟨1⟩
  let rr := handCardNamed g0 ⟨0⟩ "Rhino's Rampage"
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let icon := namedPermanent g0 "Progenitor's Icon"
  -- Hill Giant gets +1/+0 (4/3) and fights 2/2 Grizzly Bears -> 2 excess damage -> reflexive trigger destroys Progenitor's Icon!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rr.id)) ⟨0⟩ (.target (.permanent giant.id)))
    ⟨0⟩ (.target (.permanent bear.id))
  let g2 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let gDone :=
    match g2.pending with
    | .chooseTargets p => Idle.settle (mustApply g2 p (.target (.permanent icon.id))) 40
    | _ => Idle.settle g2 40
  !onBattlefield gDone "Grizzly Bears" && !onBattlefield gDone "Progenitor's Icon"

/-! ### `Thriving Grove` (`ColorChoiceSpec.colorExcept .green`) -/

#guard
  let g0 := addToHand mscCardMain thrivingGrove ⟨0⟩
  let tg := handCardNamed g0 ⟨0⟩ "Thriving Grove"
  let gPlay := mustApply g0 ⟨0⟩ (.playLand tg.id)
  -- Replacement prompt offers 4 colors (W, U, B, R — NOT green!)
  let offersFourNonGreen :=
    match gPlay.pending with
    | .chooseReplacement p choices =>
      p == ⟨0⟩ && choices.size == 4 &&
        !(choices.any fun c => c.kind == .asEntersChooseColor .green)
    | _ => false
  let gChosen := Idle.settle (mustApply gPlay ⟨0⟩ (.chooseMode 1)) 20
  let grove := namedPermanent gChosen "Thriving Grove"
  offersFourNonGreen && grove.status.tapped && grove.status.chosenColor.isSome &&
    grove.status.chosenColor != some Color.green

/-! ### `Containment Construct` (Discard -> exile from graveyard -> play this turn) -/

#guard
  let g0 := addPermanent mscCardMain containmentConstruct ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withGreenMana g0 ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let bearH := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let (gDisc, _) := g0.move bearH.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gTrig := passBoth (gDisc.receivePriority ⟨0⟩)
  -- Accept "you may exile that card from your graveyard"
  let gExiled := Idle.settle (mustApply gTrig ⟨0⟩ .accept) 30
  let exiledBear? := (gExiled.zoneObjects .exile).find? (·.name == "Grizzly Bears")
  let castFromExileOk :=
    match exiledBear? with
    | some eb =>
      let gCast := Idle.settle (mustApply (mustApply gExiled ⟨0⟩ (.cast eb.id)) ⟨0⟩ .pay) 30
      onBattlefield gCast "Grizzly Bears"
    | none => false
  castFromExileOk

/-! ### `Hulkling, Young Avenger` (CR 707.9a `.keepSelfAbility` keeps only the resolving ability) -/

#guard
  -- Hulkling copies Impossible Man (which has its own `{2}{U}` copy activated ability),
  -- then Hulkling's trigger fires again the same turn targeting Grizzly Bears:
  -- Hulkling keeps ONLY its own resolving trigger, NOT Impossible Man's copy ability.
  let g0 := addPermanent (addPermanent (addPermanent (everyColor mscCardMain ⟨0⟩ 4)
    hulklingYoungAvenger ⟨0⟩ ⟨0⟩) impossibleMan ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩
  let imp := namedPermanent g0 "Impossible Man"
  let bear := namedPermanent g0 "Grizzly Bears"
  let shk1 := handCardNamed g0 ⟨0⟩ "Shock"
  let gCast1 := mustApply (proposeTargeted g0 ⟨0⟩ shk1.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gAfter1 :=
    match gCast1.pending with
    | .chooseTargets p => Idle.settle (mustApply gCast1 p (.target (.permanent imp.id))) 40
    | _ => Idle.settle gCast1 40
  let hulk1 := namedPermanent gAfter1 "Hulkling, Young Avenger"
  let step1Ok :=
    gAfter1.power hulk1 == 4 && gAfter1.toughness hulk1 == 4 &&
    gAfter1.hasKeyword hulk1 (· == .simple .flying) &&
    (gAfter1.activatedAbilitiesOf hulk1).size == 1 &&
    (gAfter1.triggeredAbilities hulk1).size == 1
  -- Second noncreature spell triggers Hulkling again targeting Grizzly Bears
  let shk2 := handCardNamed gAfter1 ⟨0⟩ "Shock"
  let gCast2 := mustApply (proposeTargeted gAfter1 ⟨0⟩ shk2.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gAfter2 :=
    match gCast2.pending with
    | .chooseTargets p => Idle.settle (mustApply gCast2 p (.target (.permanent bear.id))) 40
    | _ => Idle.settle gCast2 40
  let hulk2 := namedPermanent gAfter2 "Hulkling, Young Avenger"
  let step2Ok :=
    gAfter2.power hulk2 == 4 && gAfter2.toughness hulk2 == 4 &&
    gAfter2.hasKeyword hulk2 (· == .simple .flying) &&
    (gAfter2.subtypes hulk2).contains .bear &&
    (gAfter2.triggeredAbilities hulk2).size == 1 &&
    (gAfter2.activatedAbilitiesOf hulk2).isEmpty
  step1Ok && step2Ok

end Mtg.Engine.Tests.MarvelSuperHeroesCommander
