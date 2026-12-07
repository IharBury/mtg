import Mtg.Engine.Agent
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 3: `.mayRevealToHand` (`anyOrder := true`) + `.orderLibraryBottom`,
`.nickFuryPut` + `.nickFuryMayTransform` `.accept`,
`grimaExileUntilInstantOrSorcery` (`castTheCard := true`),
generic `.inspectLibrary` (`.revealUntil`), and
`exileTopPlayIfYouControlSubtype` each share a single `.oneShotEffect` cause
across all constituent moves, transforms, and continuous-effect creations
(CR 608.2c / 610.1 / 701.18 / 701.27a). -/
namespace Part0G43

private def landDef : CardDef :=
  { name := "Test Plains", types := #[.land], subtypes := #[.plains] }

private def shockDef : CardDef :=
  { name := "Test Shock", manaCost := ManaCost.ofGeneric 2, types := #[.instant] }

private def g0 :=
  quiet (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
    landDef me me) landDef me me)

private def bs := g0.battlefield.filter (·.name == bear.name)

private def hs := g0.battlefield.filter (·.name == hero.name)

private def ls := g0.battlefield.filter (·.name == "Test Plains")

private def b := bs[0]!

private def h := hs[0]!

private def l1 := ls[0]!

private def l2 := ls[1]!

private def gLibSetup :=
  let g := (g0.move b.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move l1.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
  quiet g

-- 3. `exileUntilInstantOrSorceryLoop` with `castTheCard := true`
private def gGrima0 :=
  insertObject g0 shockDef me (.library me)

private def gGrimaSetup :=
  let g := (gGrima0.move l1.id (.library me) none (libraryPosition := some .top)).1
  let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
  quiet g

-- 6. `exileHandDrawPlayUntilNext` shares one cause across hand exiles, play permissions, and draws
private def handSize := (gLibSetup.player me).hand.size

private def lifelinkHero : CardDef :=
  { hero with name := "Lifelink Hero", keywords := #[Keyword.lifelink] }

private def gDmgSetup0 := addPermanent (addPermanent g0 lifelinkHero me me) bear opp opp

private def lh := (gDmgSetup0.battlefield.filter (·.name == "Lifelink Hero"))[0]!

private def gDmgSetup := quiet gDmgSetup0

private def gNivRaw0 := gDmgSetup.applyAbilityEffect me nivMizzetGhostCounsel.triggeredAbilities[0]!.effect #[] (some lh.id) (lastKnownPower := some 2)

private def gNivRaw := mustApply gNivRaw0 me .accept

private def nivRawCauses :=
  gNivRaw.events.filterMap (fun e =>
    match e.change with
    | .rules _ => e.cause?
    | _ => none)

private def gSkrelvRes :=
  gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
    g.applyAbilityEffect me skrelvsHive.triggeredAbilities[0]!.effect #[] (some lh.id))

private def skrelvResCauses :=
  gSkrelvRes.events.filterMap (fun e =>
    match e.change with
    | .rules _ => e.cause?
    | _ => none)

private def isClassifiedNonOneShot (c : EventCause) : Bool :=
  c.oneShotEffectId?.isNone &&
    match c with
    | .oneShotEffect none _ _ => false
    | _ => true

#guard
  let dfcHero : CardDef :=
    { hero with
      name := "Front Hero"
      otherFace := some { bear with name := "Back Bear" } }
  -- 1. `.mayRevealToHand` (`anyOrder := true`) + `.orderLibraryBottom`
  let gMayRev0 :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me
        { body := .player (.inspectLibrary {
            source := .topCards .you (.const 3) false
            action := .takeMatching .anyObject (.upTo (.const 1)) (.hand .controller) {} true false
            rest := .bottomAnyOrder }) }
        #[] (some h.id))
  let looked3 := gLibSetup.scryLookedIds me 3
  let picked := looked3[0]!
  let rest2 := looked3.filter (· != picked)
  let gMayRev1 :=
    match gMayRev0.answerResolutionChoice me (.objects #[picked]) with
    | .ok g' => g'
    | .error _ => gMayRev0
  let gMayRevDone :=
    match gMayRev1.answerResolutionChoice me (.objects rest2.reverse) with
    | .ok g' => g'
    | .error _ => gMayRev1
  let mayRevCauses :=
    gMayRevDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 2. `.nickFuryPut` + `.nickFuryMayTransform` `.accept`
  let gNick0 := addPermanent g0 dfcHero me me
  let dfcObj := (gNick0.battlefield.filter (·.name == "Front Hero"))[0]!
  let gNickSetup :=
    let g := (gNick0.move l1.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move dfcObj.id (.library me) none (libraryPosition := some .top)).1
    quiet g
  let dfcLibId := (gNickSetup.player me).library.back!
  let gNick1 :=
    gNickSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me
        { body := .player (.inspectLibrary {
            source := .topCards .you (.const 3) false
            action := .takeMatching (.hasSubtype (.literal .hero)) (.upTo (.const 1))
              (.battlefield .controller) { mayTransformOnEnter := true } false false
            rest := .bottomRandom }) }
        #[] (some h.id))
  let gNick2 :=
    match gNick1.answerResolutionChoice me (.objects #[dfcLibId]) with
    | .ok g' => g'
    | .error _ => gNick1
  let gNick3 :=
    match gNick2.answerResolutionChoice me .accept with
    | .ok g' => g'
    | .error _ => gNick2
  let gNickDone :=
    match gNick3.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gNick3
  let nickCauses :=
    gNickDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.permanent (.transformed ..)) => e.cause?
      | _ => none)
  mayRevCauses.size == 3 &&
  mayRevCauses.all (· == mayRevCauses[0]!) &&
  nickCauses.size == 4 &&
  nickCauses.all (· == nickCauses[0]!)

#guard
  let gGrimaPending :=
    gGrimaSetup.withResolvingContext (some h.id) me (fun g =>
      let (g, c) := g.allocDelayedCause (some me)
      g.exileUntilInstantOrSorceryLoop me me (cause := some c))
  let gGrimaDeclined :=
    match gGrimaPending.answerResolutionChoice me .decline with
    | .ok g' => g'
    | .error _ => gGrimaPending
  let gGrimaDone :=
    match gGrimaDeclined.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gGrimaDeclined
  let grimaCauses :=
    gGrimaDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 4. Generic `inspectLibrary` (`.revealUntil` onto battlefield, rest on bottom random)
  let gTrigRevPending :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me (TriggeredAbility.ofPattern .thisEnters
        (.player (.inspectLibrary {
          source := .revealUntil .you (.hasType .creature) (.const 1)
          action := .moveAll (.battlefield .controller) {}
          rest := .bottomRandom
        }))) (some h.id))
  let gTrigRevDone :=
    match gTrigRevPending.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gTrigRevPending
  let trigRevCauses :=
    gTrigRevDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 5. `Effect.exileTopPlayIfYouControlSubtype` while resolving
  let gExTop :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyEffect me (Effect.exileTopPlayIfYouControlSubtype 2 "Hero") #[] (sourceId := some h.id))
  let exTopCauses :=
    gExTop.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.continuousEffect (.created _ (.permission _ (.playFromExile ..) _))) => e.cause?
      | _ => none)
  let gHex :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me Effect.exileHandDrawPlayUntilNext #[] (some h.id))
  let hexCauses :=
    gHex.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.continuousEffect (.created _ (.permission _ (.playFromExile ..) _))) => e.cause?
      | _ => none)
  -- 7. `.identityEcho` uses one cause for the exile and a distinct shared cause for the reveal/put/bottom
  let gEchoPending :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me identityEcho.activatedAbilities[0]!.effect #[.permanent h.id] (some h.id))
  let gEchoDone :=
    match gEchoPending.supplyOrder #[] with
    | .ok g' => g'
    | .error _ => gEchoPending
  let echoMoveCauses :=
    gEchoDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  grimaCauses.size == 6 &&
  grimaCauses.all (· == grimaCauses[0]!) &&
  trigRevCauses.size == 3 &&
  trigRevCauses.all (· == trigRevCauses[0]!) &&
  exTopCauses.size == 4 &&
  exTopCauses.all (· == exTopCauses[0]!) &&
  handSize > 0 &&
  hexCauses.size == handSize * 3 &&
  hexCauses.all (· == hexCauses[0]!) &&
  echoMoveCauses.size == 4 &&
  echoMoveCauses[0]! != echoMoveCauses[1]! &&
  echoMoveCauses[1]! == echoMoveCauses[2]! &&
  echoMoveCauses[2]! == echoMoveCauses[3]!

#guard
  -- 8. `millThenChooseForHand` shares one cause across the mill and deferred `.chooseCards` `.toHand`,
  --    and only offers cards actually milled from the library even when `n` exceeds `library.size`
  let gShortLib :=
    let g := emptyLibrary g0 me
    let (g, gyLandId) := g.move l1.id (.graveyard me) none
    let g := (g.move b.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    (quiet g, gyLandId)
  let preExistingGyLand := gShortLib.2
  let gMillChoose0 :=
    gShortLib.1.withResolvingContext (some h.id) me (fun g =>
      g.millThenChooseForHand me 4 (fun o => o.printed.isLand) 2 false)
  let offeredIds :=
    match gMillChoose0.pending with
    | .resolutionChoice _ (.chooseObjects { candidates := ids, .. }) => ids
    | _ => #[]
  let gMillChooseDone :=
    match gMillChoose0.answerResolutionChoice me (.objects offeredIds) with
    | .ok g' => g'
    | .error _ => gMillChoose0
  let millChooseCauses :=
    gMillChooseDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  -- 9. `draw` and `mill` outside a resolving context record classified non-one-shot causes without
  --    bumping `nextEffectId`, while `drawThenLoseLife`, `drawEqualToughnessThenPutCreatures`,
  --    `.twoPlayersDraw`, `millCollected` / `.milledSubtype`, and Palantir `.decline`
  --    share one `.oneShotEffect` cause across each instruction
  let gRawDraw := gLibSetup.draw me 2
  let rawDrawCauses :=
    gRawDraw.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gRawMill := gLibSetup.mill me 2
  let rawMillCauses :=
    gRawMill.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gDrawLose :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyEffect me nightsWhisper.spellEffect.get! #[] (sourceId := some h.id))
  let drawLoseCauses :=
    gDrawLose.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.life (.lost ..)) => e.cause?
      | _ => none)
  let gLastMarchSetup :=
    let g := (g0.move l1.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move l2.id (.library me) none (libraryPosition := some .top)).1
    let g := (g.move b.id (.library me) none (libraryPosition := some .top)).1
    quiet g
  let gLastMarch0 :=
    gLastMarchSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyEffect me Effect.drawEqualToughnessThenPutCreatures #[] (sourceId := some h.id))
  let lastMarchOffered :=
    match gLastMarch0.pending with
    | .resolutionChoice _ (.chooseObjects { candidates := ids, action := .creaturesToBattlefield, .. }) => ids
    | _ => #[]
  let gLastMarchDone :=
    match gLastMarch0.answerResolutionChoice me (.objects lastMarchOffered) with
    | .ok g' => g'
    | .error _ => gLastMarch0
  let lastMarchCauses :=
    gLastMarchDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  offeredIds.size == 1 &&
  !offeredIds.contains preExistingGyLand &&
  millChooseCauses.size == 3 &&
  millChooseCauses.all (· == millChooseCauses[0]!) &&
  rawDrawCauses.size == 2 &&
  rawDrawCauses.all isClassifiedNonOneShot &&
  gRawDraw.nextEffectId == gLibSetup.nextEffectId &&
  rawMillCauses.size == 2 &&
  rawMillCauses.all isClassifiedNonOneShot &&
  gRawMill.nextEffectId == gLibSetup.nextEffectId &&
  drawLoseCauses.size == 3 &&
  drawLoseCauses.all (· == drawLoseCauses[0]!) &&
  (match drawLoseCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  !lastMarchOffered.isEmpty &&
  lastMarchCauses.size >= 3 &&
  lastMarchCauses.all (· == lastMarchCauses[0]!)

#guard
  let gTwoDraw :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me Effect.twoPlayersDraw #[Target.player me, Target.player opp] (sourceId := some h.id))
  let twoDrawCauses :=
    gTwoDraw.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gMillSubtype :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me (.onEnterMillThenSubtypeToHand 3 "Bear") (some h.id) #[] #[] none none "This creature")
  let millSubtypeCauses :=
    gMillSubtype.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let gPalantirPre :=
    (gGrimaSetup.recordPutCounters h.id .influence 2).withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me .onYourEndStepPalantir (some h.id) #[.player opp])
  let palLib := (gPalantirPre.player me).library
  let palTop2 := #[palLib[palLib.size - 1]!, palLib[palLib.size - 2]!]
  let gPalantir0 := quiet (mustApply gPalantirPre me (.scry palTop2 #[]))
  let gPalantirDone :=
    match gPalantir0.answerResolutionChoice opp .decline with
    | .ok g' => g'
    | .error _ => gPalantir0
  let palantirCauses :=
    gPalantirDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | .rules (.life (.lost ..)) => e.cause?
      | _ => none)
  let balinAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .thisEnters Effect.triggerDiscardHandDrawDamageIfStory.body
  let gBalinRes0 :=
    gLibSetup.withResolvingContext (some h.id) me (fun g =>
      g.applyTriggeredAbility me balinAb (some h.id))
  let gBalinRes :=
    match gBalinRes0.answerResolutionChoice me .accept with
    | .ok g' => g'
    | .error _ => gBalinRes0
  let balinResCauses :=
    gBalinRes.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  let armorInstr : Instruction :=
    .optional .you none (.seq #[Instruction.drawFixed 1, Instruction.drawFixed 1 .opponents]) .noop
  let gArmorEmpty0 :=
    (emptyLibrary gLibSetup me).withResolvingContext (some h.id) me (fun g =>
      g.applyAbilityEffect me { body := armorInstr } #[] (some h.id))
  let gArmorEmptyDone :=
    match gArmorEmpty0.answerResolutionChoice me .accept with
    | .ok g' => g'
    | .error _ => gArmorEmpty0
  let armorEmptyMoves :=
    gArmorEmptyDone.events.filterMap (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => e.cause?
      | _ => none)
  twoDrawCauses.size == 2 &&
  twoDrawCauses[0]! == twoDrawCauses[1]! &&
  millSubtypeCauses.size == 4 &&
  millSubtypeCauses.all (· == millSubtypeCauses[0]!) &&
  palantirCauses.size == 4 &&
  palantirCauses.all (· == palantirCauses[0]!) &&
  balinResCauses.size == handSize * 2 &&
  (balinResCauses.extract 0 handSize).all (· == balinResCauses[0]!) &&
  (balinResCauses.extract handSize (handSize * 2)).all (· == balinResCauses[handSize]!) &&
  balinResCauses[0]! != balinResCauses[handSize]! &&
  armorEmptyMoves.isEmpty &&
  gArmorEmptyDone.drewFromEmpty me

#guard
  let oppBear := (gDmgSetup0.battlefield.filter (fun o => o.name == bear.name && gDmgSetup0.controlledBy o opp))[0]!
  let gDmgPermRaw := gDmgSetup.dealDamageFrom lh.name oppBear 1 (source := some lh)
  let dmgPermRawCauses :=
    gDmgPermRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDmgPermRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.dealDamageFrom lh.name oppBear 1 (source := some lh))
  let dmgPermResCauses :=
    gDmgPermRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDmgPlayerRaw := gDmgSetup.dealDamageToPlayer opp 2 (source := some lh)
  let dmgPlayerRawCauses :=
    gDmgPlayerRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDmgPlayerRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.dealDamageToPlayer opp 2 (source := some lh))
  let dmgPlayerResCauses :=
    gDmgPlayerRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gSweepRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyTriggeredAbility me
        (TriggeredAbility.mkTrigger .thisEnters {
          body := Instruction.dealDamageFixed
            (.both (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .dragon))])) .opponents) 1
        }) (some lh.id))
  let sweepResCauses :=
    gSweepRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  dmgPermRawCauses.size == 3 &&
  dmgPermRawCauses.all isClassifiedNonOneShot &&
  gDmgPermRaw.nextEffectId == gDmgSetup.nextEffectId &&
  dmgPermResCauses.size == 3 &&
  dmgPermResCauses.all (· == dmgPermResCauses[0]!) &&
  (match dmgPermResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  dmgPlayerRawCauses.size == 3 &&
  dmgPlayerRawCauses.all isClassifiedNonOneShot &&
  gDmgPlayerRaw.nextEffectId == gDmgSetup.nextEffectId &&
  dmgPlayerResCauses.size == 3 &&
  dmgPlayerResCauses.all (· == dmgPlayerResCauses[0]!) &&
  (match dmgPlayerResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  sweepResCauses.size >= 9 &&
  sweepResCauses.all (· == sweepResCauses[0]!) &&
  (match sweepResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  nivRawCauses.size == 3 &&
  nivRawCauses[0]! == .costPayment .life me none

#guard
  let gNivRes0 :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyAbilityEffect me nivMizzetGhostCounsel.triggeredAbilities[0]!.effect #[] (some lh.id) (lastKnownPower := some 2))
  let gNivRes := mustApply gNivRes0 me .accept
  let nivResCauses :=
    gNivRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gNivLocked :=
    quiet (gDmgSetup.createEffect (.lifeCantChange me))
      |>.withResolvingContext (some lh.id) me (fun g =>
        g.applyAbilityEffect me nivMizzetGhostCounsel.triggeredAbilities[0]!.effect #[] (some lh.id) (lastKnownPower := some 2))
  let nivLockedEvents :=
    gNivLocked.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDreadRaw := gDmgSetup.applyAbilityEffect me dreadhordeInvasion.triggeredAbilities[0]!.effect #[] (some lh.id)
  let dreadRawCauses :=
    gDreadRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDreadRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyAbilityEffect me dreadhordeInvasion.triggeredAbilities[0]!.effect #[] (some lh.id))
  let dreadResCauses :=
    gDreadRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gSkrelvRaw := gDmgSetup.applyAbilityEffect me skrelvsHive.triggeredAbilities[0]!.effect #[] (some lh.id)
  let skrelvRawCauses :=
    gSkrelvRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  isClassifiedNonOneShot nivRawCauses[1]! &&
  isClassifiedNonOneShot nivRawCauses[2]! &&
  gNivRaw.nextEffectId == gDmgSetup.nextEffectId &&
  nivResCauses.size == 3 &&
  nivResCauses[0]! == .costPayment .life me (some lh.id) &&
  nivResCauses[1]! == nivResCauses[2]! &&
  (match nivResCauses[1]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  nivLockedEvents.isEmpty &&
  dreadRawCauses.size == 3 &&
  dreadRawCauses.all isClassifiedNonOneShot &&
  gDreadRaw.nextEffectId == gDmgSetup.nextEffectId &&
  dreadResCauses.size == 3 &&
  dreadResCauses.all (· == dreadResCauses[0]!) &&
  (match dreadResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  skrelvRawCauses.size == 2 &&
  skrelvRawCauses.all isClassifiedNonOneShot &&
  gSkrelvRaw.nextEffectId == gDmgSetup.nextEffectId &&
  skrelvResCauses.size == 2

#guard
  let gDrainPlanRaw :=
    gDmgSetup.applyTriggeredAbility me (.onVillainYouControlEntersDrainAndPlan 2) (some lh.id)
  let drainPlanRawCauses :=
    gDrainPlanRaw.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  let gDrainPlanRes :=
    gDmgSetup.withResolvingContext (some lh.id) me (fun g =>
      g.applyTriggeredAbility me (.onVillainYouControlEntersDrainAndPlan 2) (some lh.id))
  let drainPlanResCauses :=
    gDrainPlanRes.events.filterMap (fun e =>
      match e.change with
      | .rules _ => e.cause?
      | _ => none)
  skrelvResCauses.all (· == skrelvResCauses[0]!) &&
  (match skrelvResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false) &&
  drainPlanRawCauses.size == 3 &&
  drainPlanRawCauses.all isClassifiedNonOneShot &&
  gDrainPlanRaw.nextEffectId == gDmgSetup.nextEffectId &&
  drainPlanResCauses.size == 3 &&
  drainPlanResCauses[0]! == drainPlanResCauses[1]! &&
  drainPlanResCauses[1]! != drainPlanResCauses[2]! &&
  (match drainPlanResCauses[0]! with | .oneShotEffect (some _) (some _) (some _) => true | _ => false)

end Part0G43

end Mtg.Engine.EventTests
