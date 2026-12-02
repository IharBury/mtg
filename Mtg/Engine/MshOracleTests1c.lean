import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 1c)

Parallel shard of MSH judge ruling checks.
-/

namespace Mtg.Engine.MshRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Ruling 490: Political Triumph still draws and counters if it left. -/
def politicalTriumphLeftOk : Bool :=
  let g := addPermanent afterDraw politicalTriumph ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let plan := namedPermanent g "Political Triumph"
  let hand0 := (g.player ⟨0⟩).hand.size
  let (g, _) := g.move plan.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanDrawPlusOneEach (some plan.id)
  (g.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (mshRuling 490).comment.contains "won't be able to sacrifice it"

#guard politicalTriumphLeftOk

/-- Ruling 492: Robot Domination still creates tokens if it left. -/
def robotDominationLeftOk : Bool :=
  let g := addPermanent afterDraw robotDomination ⟨0⟩ ⟨0⟩
  let plan := namedPermanent g "Robot Domination"
  let (g, _) := g.move plan.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ .onThirdPlanCreateRobots (some plan.id)
  (g.battlefield.filter (fun o => o.name == "Robot Villain")).size == 3 &&
    (mshRuling 492).comment.contains "You'll create the Robot"

#guard robotDominationLeftOk

/-- Ruling 489: Jessica Jones exiles X using last-known power if she left. -/
def jessicaJonesLastKnownXOk : Bool :=
  let g := addPermanent afterDraw jessicaJonesPrivateEye ⟨0⟩ ⟨0⟩
  let jj := namedPermanent g "Jessica Jones, Private Eye"
  let g := g.addPlusOnePlusOneTo jj 1
  let jj := namedPermanent g "Jessica Jones, Private Eye"
  let pw := g.power jj
  let lib0 := (g.player ⟨0⟩).library.size
  let (g, _) := g.move jj.id (.graveyard ⟨0⟩) none
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.exileTopXPlayThisTurn) #[]
    (some jj.id) (some pw)
  (g.player ⟨0⟩).library.size == lib0 - pw.toNat &&
    (g.objects.filter (fun o =>
      o.zone == .exile && (g.playPermission o).isSome)).size == pw.toNat &&
    (mshRuling 489).comment.contains "last existed on the battlefield" &&
    (mshRuling 658).comment.contains "calculated only once"

#guard jessicaJonesLastKnownXOk

/-- Ruling 503: Whiplash drain uses last-known attached Equipment. -/
def whiplashLastKnownEquipmentOk : Bool :=
  let g := addPermanent afterDraw whiplashVengefulEngineer ⟨0⟩ ⟨0⟩
  let g := addPermanent g captainAmericaSShield ⟨0⟩ ⟨0⟩
  let g := addPermanent g falconSWingHarness ⟨0⟩ ⟨0⟩
  let whip := namedPermanent g "Whiplash, Vengeful Engineer"
  let eq1 := namedPermanent g "Captain America's Shield"
  let eq2 := namedPermanent g "Falcon's Wing Harness"
  let g := g.attachSourceTo eq1 whip
  let g := g.attachSourceTo eq2 (g.object! whip.id)
  let n := g.attachedEquipmentCount (g.object! whip.id)
  let life0 := (g.player ⟨1⟩).life
  let you0 := (g.player ⟨0⟩).life
  let (g, _) := g.move (namedPermanent g "Whiplash, Vengeful Engineer").id
    (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackEquippedDrain) (some whip.id)
    #[] #[] (some (Int.ofNat n))
  n == 2 &&
    (g.player ⟨1⟩).life + n == life0 &&
    (g.player ⟨0⟩).life == you0 + n &&
    (mshRuling 503).comment.contains "last existed on the battlefield" &&
    (mshRuling 661).comment.contains "calculated only once"

#guard whiplashLastKnownEquipmentOk

/-- Rulings 359 / 367: first reflexive ability has no targets; the second does. -/
def mshReflexiveNoTargetFirstOk : Bool :=
  let g := addPermanent afterDraw bullseyeDeathDealer ⟨0⟩ ⟨0⟩
  let g := addToHand (addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩) shock ⟨0⟩
  let b := namedPermanent g "Bullseye, Death Dealer"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterMaySacOrDiscardNonlandThenDamage) (some b.id)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(handCardNamed g ⟨0⟩ "Shock").id])
  (namedPermanent g "Grizzly Bears").status.damage == 0 &&
    (let g := g.receivePriority ⟨0⟩
     let bears := namedPermanent g "Grizzly Bears"
     let g := passBoth (mustApply g ⟨0⟩ (.target (Target.permanent bears.id)))
     !(g.permanentsOf ⟨1⟩).any (·.name == "Grizzly Bears")) &&
    (let g := addPermanent afterDraw spiderManToTheRescue ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
     let sm := namedPermanent g "Spider-Man, To the Rescue"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterMayTapThenGrantIndestructible) (some sm.id)
     let g := mustApply g ⟨0⟩ .accept
     (namedPermanent g "Spider-Man, To the Rescue").status.tapped &&
       g.stack.any (fun e => (g.findObject? e.objectId).any (·.isReflexive)) &&
       (let bears := namedPermanent g "Grizzly Bears"
        let g := passBoth (mustApply g ⟨0⟩ (.target (Target.permanent bears.id)))
        KeywordAbility.hasIndestructible (g.currentKeywords (namedPermanent g "Grizzly Bears")))) &&
    (mshRuling 711).comment.contains "reflexive" &&
    (mshRuling 719).comment.contains "reflexive"

#guard mshReflexiveNoTargetFirstOk

/-- Ruling 478: Hawkeye's first trigger has no modes; paying queues the second. -/
def hawkeyeReflexivePayOk : Bool :=
  let g := addPermanent afterDraw hawkeyeMasterMarksman ⟨0⟩ ⟨0⟩
  let hawk := namedPermanent g "Hawkeye, Master Marksman"
  let nonePaid :=
    g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHawkeyeModes) (some hawk.id)
  !nonePaid.stack.any (fun e => (nonePaid.findObject? e.objectId).any (·.isReflexive)) &&
    (let g := nonePaid.addMana ⟨0⟩ (.colored .red) 2
     let g := mustApply g ⟨0⟩ (.chooseMode 2)
     let g := mustApply g ⟨0⟩ (.chooseMode 1)
     let g := mustApply g ⟨0⟩ .decline
     let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
     (g.player ⟨0⟩).manaPool.red == 0 &&
       (let life1 := (g.player ⟨1⟩).life
        let g := passBoth g
        (g.player ⟨1⟩).life + 2 == life1)) &&
    (mshRuling 478).comment.contains "reflexive"

#guard hawkeyeReflexivePayOk

/-- She-Hulk's damage is a choice. Declining leaves the ability able to
trigger again; accepting spends the once-each-turn action. -/
def sheHulkMayDeclineOk : Bool :=
  let g := addPermanent afterDraw theSensationalSheHulk ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let she := namedPermanent g "The Sensational She-Hulk"
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.markDamageOn bears 1 "Bears are dealt 1 damage" (source := some (g.snapshot giant))
  let queued := (g.waitingTriggers.filter (fun t =>
    t.source.name == "The Sensational She-Hulk")).size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchSheHulkRedirectOnce)
    (some she.id) #[Target.permanent giant.id]
    #[] (some 1)
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ none 1 .decline .interp ..) =>
    let declined := mustApply g ⟨0⟩ .decline
    let n := (declined.waitingTriggers.filter (fun t =>
      t.source.name == "The Sensational She-Hulk")).size
    let again := declined.markDamageOn (namedPermanent declined "Grizzly Bears") 1
      "Bears are dealt 1 damage" (source := some (declined.snapshot giant))
    (namedPermanent declined "Hill Giant").status.damage == 0 &&
      !declined.loggedSheHulkDealtDamage &&
      queued == 1 &&
      (again.waitingTriggers.filter (fun t =>
        t.source.name == "The Sensational She-Hulk")).size == n + 1 &&
      (let accepted := mustApply g ⟨0⟩ .accept
       let nAcc := (accepted.waitingTriggers.filter (fun t =>
         t.source.name == "The Sensational She-Hulk")).size
       let later := accepted.markDamageOn (namedPermanent accepted "Grizzly Bears") 1
         "Bears are dealt 1 damage" (source := some (accepted.snapshot giant))
       accepted.loggedSheHulkDealtDamage &&
         (namedPermanent accepted "Hill Giant").status.damage == 1 &&
         (later.waitingTriggers.filter (fun t =>
           t.source.name == "The Sensational She-Hulk")).size == nAcc)
  | _ => false

#guard sheHulkMayDeclineOk

/-- Mighty Thor exiles up to one nontoken artifact or creature and returns it
tapped under its owner's control. -/
def mightyThorBlinkOk : Bool :=
  let g := addPermanent afterDraw theMightyThorJaneFoster ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g theMindStone ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨0⟩ ⟨0⟩
  let thor := namedPermanent g "The Mighty Thor, Jane Foster"
  let bears := namedPermanent g "Grizzly Bears"
  let stone := namedPermanent g "The Mind Stone"
  let land := namedPermanent g "Mountain"
  let gTok := addPermanent (addPermanent afterDraw theMightyThorJaneFoster ⟨0⟩ ⟨0⟩)
    { grizzlyBears with isToken := true } ⟨1⟩ ⟨1⟩
  let tok := namedPermanent gTok "Grizzly Bears"
  let kind := Effect.thisAttackBlinkNontoken.targets
  let legal := g.legalTargetsForSpec ⟨0⟩ kind (some thor.id)
  legal.contains (Target.permanent bears.id) &&
    legal.contains (Target.permanent stone.id) &&
    legal.contains (Target.permanent thor.id) &&
    !legal.contains (Target.permanent land.id) &&
    !(gTok.legalTargetsForSpec ⟨0⟩ kind
      (some (namedPermanent gTok "The Mighty Thor, Jane Foster").id)).contains (Target.permanent tok.id) &&
    (let g0 := g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackBlinkNontoken)
        (some thor.id) #[]
     (namedPermanent g0 "Grizzly Bears").id == bears.id &&
       !(namedPermanent g0 "Grizzly Bears").status.tapped) &&
    (let gBad := g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackBlinkNontoken)
        (some thor.id) #[Target.permanent land.id]
     logContains gBad "no longer legal" &&
       (namedPermanent gBad "Mountain").id == land.id) &&
    (let gBlink := g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackBlinkNontoken)
        (some thor.id) #[Target.permanent bears.id]
     let returned := namedPermanent gBlink "Grizzly Bears"
     returned.id != bears.id && returned.status.tapped &&
       returned.controller == some ⟨1⟩ && returned.owner == ⟨1⟩ &&
       returned.isOnBattlefield) &&
    (let gArt := g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackBlinkNontoken)
        (some thor.id) #[Target.permanent stone.id]
     let returned := namedPermanent gArt "The Mind Stone"
     returned.status.tapped && returned.owner == ⟨0⟩ && returned.isOnBattlefield)

#guard mightyThorBlinkOk

/-- Super-Adaptoid targets another creature and gains the keywords it lacks
as counters, not as printed abilities. -/
def superAdaptoidKeywordCountersOk : Bool :=
  let g := addPermanent afterDraw superAdaptoid ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let adaptoid := namedPermanent g "Super-Adaptoid"
  let bears := namedPermanent g "Grizzly Bears"
  let kw : Array KeywordAbility := #[Keyword.haste, Keyword.flying, Keyword.firstStrike,
    Keyword.doubleStrike, Keyword.deathtouch, Keyword.menace, Keyword.reach,
    Keyword.vigilance, Keyword.indestructible, Keyword.lifelink, Keyword.trample]
  let g := g.createEffect (.keywordsUntilEot bears.id kw)
  let bears := namedPermanent g "Grizzly Bears"
  let kind := Effect.enterOrAttackCopyKeywords.targets
  let legal := g.legalTargetsForSpec ⟨0⟩ kind (some adaptoid.id)
  kind == .anotherCreature &&
    legal.contains (Target.permanent bears.id) &&
    !legal.contains (Target.permanent adaptoid.id) &&
    (let gSelf := g.applyTriggeredAbility ⟨0⟩ (.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
        (some adaptoid.id) #[Target.permanent adaptoid.id]
     (namedPermanent gSelf "Super-Adaptoid").status.counters.count .haste == 0 &&
       logContains gSelf "no longer legal") &&
    (let gCopy := g.applyTriggeredAbility ⟨0⟩ (.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
        (some adaptoid.id) #[Target.permanent bears.id]
     let o := namedPermanent gCopy "Super-Adaptoid"
     o.status.counters.count .haste == 1 &&
       o.status.counters.count .flying == 1 &&
       o.status.counters.count .firstStrike == 1 &&
       o.status.counters.count .doubleStrike == 1 &&
       o.status.counters.count .deathtouch == 1 &&
       o.status.counters.count .menace == 1 &&
       o.status.counters.count .reach == 1 &&
       o.status.counters.count .vigilance == 1 &&
       o.status.trampleCounters == 1 &&
       o.status.lifelinkCounters == 1 &&
       o.status.indestructibleCounters == 1 &&
       !KeywordAbility.hasHaste o.printed.keywords &&
       gCopy.hasHaste o && gCopy.hasFlying o && gCopy.hasTrample o &&
       gCopy.hasLifelink o && gCopy.hasIndestructible o &&
       (let gAgain := gCopy.applyTriggeredAbility ⟨0⟩
          (.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
          (some o.id) #[Target.permanent bears.id]
        (namedPermanent gAgain "Super-Adaptoid").status.counters.count .haste == 1))

#guard superAdaptoidKeywordCountersOk

/-- Hulkling compares the creature that caused the trigger. A newer creature
that also entered is not substituted, and a creature that left uses its
last power and toughness on the battlefield. -/
def hulklingComparesCauseOk : Bool :=
  let g := mshEnter afterDraw hulklingBurgeoningBruiser
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let g := addPermanent g aerialDoombot ⟨0⟩ ⟨0⟩
  let hulkling := namedPermanent g "Hulkling, Burgeoning Bruiser"
  let giant := namedPermanent g "Hill Giant"
  let bot := namedPermanent g "Aerial Doombot"
  let noCause := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
    (some hulkling.id) #[]
  (namedPermanent noCause "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 0 &&
    (let abId : ObjectId := ⟨g.nextObjectId⟩
     let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot hulkling) ⟨0⟩
       (spec := { sourceId := some hulkling.id, triggerCauseId := some bot.id }))
     let g := g.change (.pushContinuationFrame { resolvingAbility := some abId })
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
       (some hulkling.id) #[]
     (namedPermanent g "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 0) &&
    (let abId : ObjectId := ⟨g.nextObjectId⟩
     let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot hulkling) ⟨0⟩
       (spec := { sourceId := some hulkling.id, triggerCauseId := some giant.id }))
     let g := g.change (.pushContinuationFrame { resolvingAbility := some abId })
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
       (some hulkling.id) #[]
     (namedPermanent g "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 1) &&
    (let giantId := giant.id
     let g := g.createEffect (.pump giant.id (-2) (-2))
     let (g, _) := g.move giantId (.graveyard ⟨0⟩) none
     let gy := g.object! (g.followMoved giantId)
     g.lastKnownPowerOf? giantId == some 1 && g.lastKnownToughnessOf? giantId == some 1 &&
       (g.lastKnownPowerOf? gy.id).isNone &&
       (let abId : ObjectId := ⟨g.nextObjectId⟩
        let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot hulkling) ⟨0⟩
          (spec := { sourceId := some hulkling.id, triggerCauseId := some giantId }))
        let g := g.change (.pushContinuationFrame { resolvingAbility := some abId })
        let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
          (some hulkling.id) #[]
        (namedPermanent g "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 0))

#guard hulklingComparesCauseOk

/-- Captain America untaps the creature that became tapped, not whichever
creature tapped most recently. A later tap of a creature that already
became tapped this turn does not trigger. -/
def capUntapsTriggeringCreatureOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let early := namedPermanent g "Grizzly Bears"
  let g := g.becomeTapped early
  let g := g.untapPermanent (namedPermanent g "Grizzly Bears")
  let g := addPermanent g captainAmericaLivingLegend ⟨0⟩ ⟨0⟩
  let before := (g.waitingTriggers.filter (fun t =>
    t.source.name == "Captain America, Living Legend")).size
  let g := g.becomeTapped (namedPermanent g "Grizzly Bears")
  let afterEarly := (g.waitingTriggers.filter (fun t =>
    t.source.name == "Captain America, Living Legend")).size
  let g := g.untapPermanent (namedPermanent g "Grizzly Bears")
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.becomeTapped bears
  let g := g.becomeTapped giant
  let cap := namedPermanent g "Captain America, Living Legend"
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot cap) ⟨0⟩
    (spec := { sourceId := some cap.id, triggerCauseId := some bears.id }))
  let g := g.change (.pushContinuationFrame { resolvingAbility := some abId })
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchFirstTapUntap)
    (some cap.id) #[]
  before == afterEarly &&
    !(namedPermanent g "Grizzly Bears").status.tapped &&
    (namedPermanent g "Hill Giant").status.tapped &&
    g.loggedLastBecameTapped == some giant.id

#guard capUntapsTriggeringCreatureOk

/-- Black Widow exiles from the damaged player's library, then asks whether
to put a +1/+1 counter. Declining grants permission to cast the nonland. -/
def blackWidowChoiceOk : Bool :=
  let setup :=
    let g := addPermanent afterDraw blackWidowSuperSpy ⟨0⟩ ⟨0⟩
    let g := emptyLibrary g ⟨1⟩
    let g := addToLibraryTop g mountain ⟨1⟩
    addToLibraryTop g lightningBolt ⟨1⟩
  let widow := namedPermanent setup "Black Widow, Super Spy"
  let untouched := setup.applyTriggeredAbility ⟨0⟩
    (.onWatch Effect.watchCombatDamageExileUntilNonland) (some widow.id) #[]
  (untouched.player ⟨1⟩).library.size == 2 &&
    logContains untouched "didn't deal combat damage" &&
    (let g := setup.applyTriggeredAbility ⟨0⟩
        (.onWatch Effect.watchCombatDamageExileUntilNonland)
        (some widow.id) #[Target.player ⟨1⟩]
     match g.pending with
     | .resolutionChoice _ (.chooseBool _ none 1 .decline .interp (some _) _) =>
       let accepted := mustApply g ⟨0⟩ .accept
       let declined := mustApply g ⟨0⟩ .decline
       (namedPermanent accepted "Black Widow, Super Spy").status.plusOnePlusOne == 1 &&
         (accepted.player ⟨1⟩).library.size == 1 &&
         (accepted.objects.filter (fun o =>
           o.zone == .exile && o.name == "Lightning Bolt" && (accepted.playPermission o).isSome)).isEmpty &&
         (namedPermanent declined "Black Widow, Super Spy").status.plusOnePlusOne == 0 &&
         (declined.objects.any (fun o =>
           o.zone == .exile && o.name == "Lightning Bolt" && (declined.playPermission o).isSome))
     | _ => false) &&
    (let abId : ObjectId := ⟨setup.nextObjectId⟩
     let g := setup.record (GameEvent.triggerPutOnStack setup.turnNumber abId (setup.snapshot widow) ⟨0⟩
       (spec := {
         triggeredAbility := some (.onWatch Effect.watchCombatDamageExileUntilNonland)
         sourceId := some widow.id
         triggerCauseController := some ⟨1⟩ }))
     let g := g.changes #[.popStack, .pushContinuationFrame { resolvingAbility := some abId }]
     let g := g.applyTriggeredAbility ⟨0⟩
       (.onWatch Effect.watchCombatDamageExileUntilNonland) (some widow.id) #[]
     match g.pending with
     | .resolutionChoice _ (.chooseBool ..) => (g.player ⟨1⟩).library.size == 1
     | _ => false)

#guard blackWidowChoiceOk

/-- Crossbones still deals 2 damage to each opponent after he has left.
The +1/+1 counter is not put. -/
def crossbonesDamageAfterLeavingOk : Bool :=
  let g := addPermanent afterDraw crossbonesMaliciousMercenary ⟨0⟩ ⟨0⟩
  let xb := namedPermanent g "Crossbones, Malicious Mercenary"
  let (g, _) := g.move xb.id (.graveyard ⟨0⟩) none
  let life := (g.player ⟨1⟩).life
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainPlusOneDamageOnce)
    (some xb.id) #[]
  (g.player ⟨1⟩).life == life - 2 &&
    logContains g "No counter is put"

#guard crossbonesDamageAfterLeavingOk

/-- Swordsman targets up to one Equipment, then a creature. An illegal
Equipment does not move. -/
def swordsmanAttachTargetsOk : Bool :=
  let g := addPermanent afterDraw swordsmanSharpScoundrel ⟨0⟩ ⟨0⟩
  let g := addPermanent g hawkeyeSBow ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let sw := namedPermanent g "Swordsman, Sharp Scoundrel"
  let bow := namedPermanent g "Hawkeye's Bow"
  let bears := namedPermanent g "Grizzly Bears"
  let spec := Effect.watchVillainAttachEquipment.targets
  let equip := g.legalTargetsForSlot ⟨0⟩ (spec.slotAtPos 0) (some sw.id)
  let creatures := g.legalTargetsForSlot ⟨0⟩ (spec.slotAtPos 1) (some sw.id)
  spec == .upToOneEquipmentThenCreatureYouControl &&
    spec.isOptionalSlot 0 && !spec.isOptionalSlot 1 &&
    equip.contains (Target.permanent bow.id) &&
    !equip.contains (Target.permanent bears.id) &&
    creatures.contains (Target.permanent bears.id) &&
    (let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainAttachEquipment)
        (some sw.id) #[Target.permanent bow.id, Target.permanent bears.id]
     (namedPermanent g "Hawkeye's Bow").attachedTo == some bears.id) &&
    (let gOnly := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainAttachEquipment)
        (some sw.id) #[Target.permanent bears.id]
     logContains gOnly "No Equipment was chosen" &&
       (namedPermanent gOnly "Hawkeye's Bow").attachedTo.isNone) &&
    (let bowId := bow.id
     let (gGone, _) := g.move bowId (.graveyard ⟨0⟩) none
     let gGone := gGone.applyTriggeredAbility ⟨0⟩
       (.onWatch Effect.watchVillainAttachEquipment)
       (some sw.id) #[Target.permanent bowId, Target.permanent bears.id]
     logContains gGone "won't move" &&
       (namedPermanent gGone "Grizzly Bears").attachedTo.isNone)

#guard swordsmanAttachTargetsOk

/-- Ultron copies the artifact that entered only after {2} is paid. A
noncreature token becomes a 2/2 Robot Villain after it enters. -/
def ultronMayPayCopyOk : Bool :=
  let g := addPermanent afterDraw ultronArtificialMalevolence ⟨0⟩ ⟨0⟩
  let g := addPermanent g theMindStone ⟨0⟩ ⟨0⟩
  let g := g.addMana ⟨0⟩ .colorless 2
  let ultron := namedPermanent g "Ultron, Artificial Malevolence"
  let stone := namedPermanent g "The Mind Stone"
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot ultron) ⟨0⟩
    (spec := { sourceId := some ultron.id, triggerCauseId := some stone.id }))
  let g := g.change (.pushContinuationFrame { resolvingAbility := some abId })
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchUltronCopy)
    (some ultron.id) #[]
  let tokens (g : Game) :=
    (g.battlefield.filter (fun o => o.printed.isToken && o.name == "The Mind Stone")).size
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ (some _) 1 .decline .interp ..) =>
    let declined := mustApply g ⟨0⟩ .decline
    tokens declined == 0 &&
      (let paid := mustApply g ⟨0⟩ .accept
       tokens paid == 1 &&
         (paid.player ⟨0⟩).manaPool.colorless == 0 &&
         (paid.battlefield.any (fun o =>
           o.printed.isToken && paid.name o == "The Mind Stone" && paid.isCreature o &&
             paid.power o == 2 && paid.toughness o == 2 &&
             paid.hasSubtype o .robot &&
             paid.hasSubtype o .villain)))
  | _ => false

#guard ultronMayPayCopyOk

/-- Black Panther chooses a mode as the trigger is put on the stack. -/
def blackPantherModeOk : Bool :=
  let g := addPermanent afterDraw blackPantherVanguard ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := mshEnter g sheHulkJadeDefender
  let soldiers (g : Game) :=
    (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .soldier)).size
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.stackTrigger _ 1 1 _) _ _)) =>
    let soldier := (mustApply g ⟨0⟩ (.chooseMode 0)).resolveTop
    let pumped := (mustApply g ⟨0⟩ (.chooseMode 1)).resolveTop
    soldiers soldier == 1 &&
      pumped.pumpOf (namedPermanent pumped "Grizzly Bears") == (1, 1) &&
      soldiers pumped == 0
  | _ => false

#guard blackPantherModeOk

/-- Captain America's Shield taps a creature the equipped creature's
defending player controls, not a creature controlled by another opponent. -/
def shieldTapsDefendingPlayerOk : Bool :=
  let liliana : Player := { id := ⟨2⟩, name := "Liliana" }
  let g := afterDraw.change (.addPlayer liliana)
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g captainAmericaSShield ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨2⟩ ⟨2⟩
  let bear := namedPermanent g "Grizzly Bears"
  let shield := namedPermanent g "Captain America's Shield"
  let g := g.attachSourceTo shield bear
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bear.id (some (.player ⟨2⟩))
  let shield := namedPermanent g "Captain America's Shield"
  let giant := namedPermanent g "Hill Giant"
  let ogre := namedPermanent g "Gray Ogre"
  let kind := Effect.watchEquippedAttacksTap.targets
  let legal := g.legalTargetsForSpec ⟨0⟩ kind (some shield.id)
  kind == .defendingPlayerCreature &&
    legal.contains (Target.permanent ogre.id) &&
    !legal.contains (Target.permanent giant.id) &&
    !legal.contains (Target.permanent bear.id) &&
    (let gMiss := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchEquippedAttacksTap)
        (some shield.id) #[Target.permanent giant.id]
     (namedPermanent gMiss "Hill Giant").status.tapped == false &&
       logContains gMiss "no longer legal") &&
    (let gHit := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchEquippedAttacksTap)
        (some shield.id) #[Target.permanent ogre.id]
     (namedPermanent gHit "Gray Ogre").status.tapped)

#guard shieldTapsDefendingPlayerOk

/-- Speedball may change the spell's targets. Declining keeps them. An
illegal replacement stays unchanged. -/
def speedballMayRetargetOk : Bool :=
  let g := addPermanent afterDraw speedballNewWarrior ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g mountain ⟨1⟩ ⟨1⟩
  let speed := namedPermanent g "Speedball, New Warrior"
  let bears := namedPermanent g "Grizzly Bears"
  let mt := namedPermanent g "Mountain"
  let (g, bolt) := g.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.putStackEntry ⟨1⟩ bolt.id
  let g := g.setStackEntryTargets bolt.id #[Target.permanent speed.id]
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchSpeedballTargeted) (some speed.id)
  let target0 (g : Game) : Option Target :=
    match g.stackEntry? bolt.id with
    | some e => e.targets[0]?
    | none => none
  match g.pending with
  | .resolutionChoice _ (.retargetStackObjects _ 0 _ false) =>
    let kept := mustApply g ⟨0⟩ .decline
    target0 kept == some (Target.permanent speed.id) &&
      (let changed := mustApply g ⟨0⟩ (.choosePermanents #[bears.id])
       target0 changed == some (Target.permanent bears.id)) &&
      (let stayed := mustApply g ⟨0⟩ (.choosePermanents #[mt.id])
       target0 stayed == some (Target.permanent speed.id) &&
         logContains stayed "stays unchanged")
  | _ => false

#guard speedballMayRetargetOk

/-- Declining Daredevil's attack trigger exiles nothing. -/
def daredevilMayDeclineOk : Bool :=
  let g := addPermanent afterDraw daredevilManWithoutFear ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  let top := (g.player ⟨0⟩).library.size
  let dd := namedPermanent g "Daredevil, Man Without Fear"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onYouAttacking Effect.youAttackingExileTopHeroPump)
    (some dd.id)
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ none 1 .accept .interp (some _) _) =>
    let g := mustApply g ⟨0⟩ .decline
    (g.player ⟨0⟩).library.size == top &&
      g.pumpOf (namedPermanent g "Daredevil, Man Without Fear") == (0, 0)
  | _ => false

#guard daredevilMayDeclineOk

/-- The Vision chooses a mode that hasn't been chosen this turn, and those
choices reset as the turn ends. -/
def visionModeChoiceOk : Bool :=
  let g := addPermanent afterDraw theVision ⟨0⟩ ⟨0⟩
  let vis := namedPermanent g "The Vision"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingVisionModes) (some vis.id)
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.interp false ..) available _)) =>
    available == #[0, 1, 2] &&
      (let g := mustApply g ⟨0⟩ (.chooseMode 0)
       let vis := namedPermanent g "The Vision"
       g.hasDoubleStrike vis && g.modesChosenThisTurn vis.id == #[0] &&
         (let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingVisionModes) (some vis.id)
          match g.pending with
          | .resolutionChoice _ (.chooseOption (.mode (.interp false ..) available _)) =>
            available == #[1, 2] &&
              (let g := mustApply g ⟨0⟩ (.chooseMode 1)
               let vis := namedPermanent g "The Vision"
               g.hasIndestructible vis &&
                 (let g := g.record (GameEvent.turnBegan (g.turnNumber + 1) ⟨1⟩)
                  (g.modesChosenThisTurn (namedPermanent g "The Vision").id).isEmpty &&
                    (let g := g.applyTriggeredAbility ⟨0⟩
                       (.onCasting Effect.castingVisionModes) (some vis.id)
                     match g.pending with
                     | .resolutionChoice _ (.chooseOption (.mode (.interp false ..) available _)) => available == #[0, 1, 2]
                     | _ => false)))
          | _ => false))
  | _ => false

#guard visionModeChoiceOk

/-- Ms. Marvel's hand-size power lasts until end of turn. -/
def msMarvelUntilEndOfTurnOk : Bool :=
  let g := addPermanent afterDraw msMarvelKamalaKhan ⟨0⟩ ⟨0⟩
  let marvel := namedPermanent g "Ms. Marvel, Kamala Khan"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingDrawPowerEqualHand)
    (some marvel.id)
  let marvel := namedPermanent g "Ms. Marvel, Kamala Khan"
  let fromHand := Int.ofNat (g.player ⟨0⟩).hand.size
  g.cardsInHandPowerUntilEot marvel &&
    g.power marvel == fromHand &&
    (let g := g.clearEOT
     let marvel := namedPermanent g "Ms. Marvel, Kamala Khan"
     !g.cardsInHandPowerUntilEot marvel && g.power marvel == 1)

#guard msMarvelUntilEndOfTurnOk

/-- Thor's damage is the triggering spell's mana value, including X, even
after that spell has left the stack. -/
def thorSpellManaValueOk : Bool :=
  let g := addPermanent afterDraw thorGodOfThunder ⟨0⟩ ⟨0⟩
  let thor := namedPermanent g "Thor, God of Thunder"
  let (g, spell) := g.allocObject photonBlastBarrage ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber spell.id (x := some 3))
  let g := g.putStackEntry ⟨0⟩ spell.id
  let (g, bolt) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ bolt.id
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot thor) ⟨0⟩
    (spec := { sourceId := some thor.id, triggerCauseId := some spell.id }))
  let g := g.change (.pushContinuationFrame { resolvingAbility := some abId })
  let life0 := (g.player ⟨1⟩).life
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingDamageEqualMv)
    (some thor.id) #[Target.player ⟨1⟩]
  (g.player ⟨1⟩).life == life0 - (5 : Int) &&
    (let (g, _) := g.move spell.id (.graveyard ⟨0⟩) none
     let gy := g.object! (g.followMoved spell.id)
     g.chosenXOf? gy.id == some 3 &&
       (let ab2Id : ObjectId := ⟨g.nextObjectId⟩
        let g := g.record (GameEvent.triggerPutOnStack g.turnNumber ab2Id (g.snapshot thor) ⟨0⟩
          (spec := { sourceId := some thor.id, triggerCauseId := some spell.id }))
        let g := g.change (.pushContinuationFrame { resolvingAbility := some ab2Id })
        let life1 := (g.player ⟨1⟩).life
        let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingDamageEqualMv)
          (some thor.id) #[Target.player ⟨1⟩]
        (g.player ⟨1⟩).life == life1 - (5 : Int)))

#guard thorSpellManaValueOk

/-- Namor creates one Merfolk for each blue mana symbol in the triggering
spell, not whichever spell is newest on the stack. -/
def namorTriggeringSpellOk : Bool :=
  let g := addPermanent afterDraw namorTheSubMariner ⟨0⟩ ⟨0⟩
  let namor := namedPermanent g "Namor the Sub-Mariner"
  let (g, aura) := g.allocObject secretInvasion ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ aura.id
  let (g, bolt) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ bolt.id
  let merfolk (g : Game) :=
    (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .merfolk)).size
  let abBlueId : ObjectId := ⟨g.nextObjectId⟩
  let gBlue := g.record (GameEvent.triggerPutOnStack g.turnNumber abBlueId (g.snapshot namor) ⟨0⟩
    (spec := { sourceId := some namor.id, triggerCauseId := some aura.id }))
  let gBlue := gBlue.change (.pushContinuationFrame { resolvingAbility := some abBlueId })
  let gBlue := gBlue.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingMerfolkFromBlue)
    (some namor.id)
  merfolk gBlue == 2 &&
    (let abRedId : ObjectId := ⟨g.nextObjectId⟩
     let gRed := g.record (GameEvent.triggerPutOnStack g.turnNumber abRedId (g.snapshot namor) ⟨0⟩
       (spec := { sourceId := some namor.id, triggerCauseId := some bolt.id }))
     let gRed := gRed.change (.pushContinuationFrame { resolvingAbility := some abRedId })
     let gRed := gRed.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingMerfolkFromBlue)
       (some namor.id)
     merfolk gRed == 0 && logContains gRed "No blue mana symbols")

#guard namorTriggeringSpellOk

/-- Wiccan exiles another nonland nontoken permanent. -/
def wiccanAnotherNonlandNontokenOk : Bool :=
  let g := addPermanent afterDraw wiccanRisingMagician ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g { hillGiant with isToken := true } ⟨0⟩ ⟨0⟩
  let wiccan := namedPermanent g "Wiccan, Rising Magician"
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Mountain"
  let giant := namedPermanent g "Hill Giant"
  let kind := Effect.castingExileFlicker.targets
  let legal := g.legalTargetsForSpec ⟨0⟩ kind (some wiccan.id)
  legal.contains (Target.permanent bears.id) &&
    !legal.contains (Target.permanent wiccan.id) &&
    !legal.contains (Target.permanent land.id) &&
    !legal.contains (Target.permanent giant.id) &&
    (let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingExileFlicker)
        (some wiccan.id) #[Target.permanent bears.id]
     !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       g.delayedTriggers.size == 1) &&
    (let gMiss := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingExileFlicker)
        (some wiccan.id) #[Target.permanent giant.id]
     gMiss.battlefield.any (fun o => o.name == "Hill Giant") &&
       logContains gMiss "no longer legal")

#guard wiccanAnotherNonlandNontokenOk

/-- Quake taps a creature or a land. -/
def quakeTapsCreatureOrLandOk : Bool :=
  let g := addPermanent afterDraw quakeAgentOfSHIELD ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g mountain ⟨1⟩ ⟨1⟩
  let g := addPermanent g heroicFeast ⟨1⟩ ⟨1⟩
  let quake := namedPermanent g "Quake, Agent of S.H.I.E.L.D."
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Mountain"
  let feast := namedPermanent g "Heroic Feast"
  let kind := Effect.castingTapCreatureOrLand.targets
  let legal := g.legalTargetsForSpec ⟨0⟩ kind (some quake.id)
  legal.contains (Target.permanent bears.id) &&
    legal.contains (Target.permanent land.id) &&
    !legal.contains (Target.permanent feast.id) &&
    (let gLand := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingTapCreatureOrLand)
        (some quake.id) #[Target.permanent land.id]
     (namedPermanent gLand "Mountain").status.tapped) &&
    (let gMiss := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingTapCreatureOrLand)
        (some quake.id) #[Target.permanent feast.id]
     !(namedPermanent gMiss "Heroic Feast").status.tapped &&
       logContains gMiss "no longer legal")

#guard quakeTapsCreatureOrLandOk

/-- Moonstone may exile the discarded card. Declining leaves it in the graveyard. -/
def moonstoneMayExileOk : Bool :=
  let g := addPermanent afterDraw moonstoneHarshMistress ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let bolt := namedGraveyardCard g ⟨0⟩ "Lightning Bolt"
  let moon := namedPermanent g "Moonstone, Harsh Mistress"
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot moon) ⟨0⟩
    (spec := {
      triggeredAbility := some (.onResource Effect.resourceDiscardExilePlay)
      sourceId := some moon.id
      triggerCauseId := some bolt.id }))
  let g := g.changes #[.popStack, .pushContinuationFrame { resolvingAbility := some abId }]
  let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceDiscardExilePlay)
    (some moon.id) #[]
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ none 1 .decline .interp ..) =>
    let kept := mustApply g ⟨0⟩ .decline
    (kept.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .graveyard ⟨0⟩)) &&
      (let exiled := mustApply g ⟨0⟩ .accept
       exiled.objects.any (fun o =>
         o.name == "Lightning Bolt" && o.zone == .exile &&
           exiled.playPermissionDuration o == some (.untilEndOfNextTurnOf ⟨0⟩)))
  | _ => false

#guard moonstoneMayExileOk

/-- Heroic Feast puts a counter on up to as many creatures you control as the
life gained in that event. -/
def heroicFeastUpToLifeOk : Bool :=
  let g := addPermanent afterDraw heroicFeast ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let feast := namedPermanent g "Heroic Feast"
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let bounds :=
    match heroicFeast.triggeredAbilities.find? (fun ab =>
      ab.effect.body == Effect.resourceGainLifePlusOnes.body) with
    | none => false
    | some abil =>
      let (g, obj) := g.putStackAbility feast ⟨0⟩
        (triggeredAbility := some abil) (lastKnownPower := some 1)
      g.announcedTargetBounds obj == (0, 1)
  bounds &&
    (let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceGainLifePlusOnes)
        (some feast.id) #[Target.permanent bears.id, Target.permanent giant.id]
        (lastKnownPower := some 1)
     (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
       (namedPermanent g "Hill Giant").status.plusOnePlusOne == 0)

#guard heroicFeastUpToLifeOk

/-- Hellcat returns with a +1/+1 counter as she enters. -/
def hellcatEntersWithCounterOk : Bool :=
  let g := addPermanent afterDraw hellcatUndyingVigilante ⟨0⟩ ⟨0⟩
  let old := (namedPermanent g "Hellcat, Undying Vigilante").id
  let g := g.destroyPermanent (namedPermanent g "Hellcat, Undying Vigilante")
  let g := g.applyTriggeredAbility ⟨0⟩ (.onDeath Effect.deathHellcatReturn) (some old)
  let cat := namedPermanent g "Hellcat, Undying Vigilante"
  cat.status.plusOnePlusOne == 1 && g.hasHaste cat &&
    logContains g "enters with"

#guard hellcatEntersWithCounterOk

/-- Hex Magic exiles the hand and draws that many. The exiled cards may be
played until the end of the next turn, paying their costs. -/
def hexMagicExileHandOk : Bool :=
  let g := addToHand (addToHand afterDraw shock ⟨0⟩) lightningBolt ⟨0⟩
  let g := addToLibraryTop (addToLibraryTop g forest ⟨0⟩) mountain ⟨0⟩
  let n := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ Effect.exileHandDrawPlayUntilNext #[]
  let permitted (name : String) :=
    g.objects.any (fun o =>
      o.zone == .exile && o.name == name &&
        g.playPermissionDuration o == some (.untilEndOfNextTurnOf ⟨0⟩) &&
        !((g.playPermission o).any (·.withoutManaCost)))
  permitted "Shock" && permitted "Lightning Bolt" &&
    (g.player ⟨0⟩).hand.size == n

#guard hexMagicExileHandOk

/-- Multiversal Incursion copies each nontoken creature and the copy is not
legendary. Tokens are not copied. -/
def multiversalCopyOk : Bool :=
  let g := addPermanent afterDraw thanosTheMadTitan ⟨0⟩ ⟨0⟩
  let (g, _) := g.createOneToken ⟨0⟩ grizzlyBears
  let g := g.applyEffect ⟨0⟩ Effect.copyNontokenCreaturesYouControl #[]
  let copies := g.battlefield.filter (fun o => o.printed.isToken && g.name o == "Thanos, the Mad Titan")
  copies.size == 1 && !g.isLegendary copies[0]! &&
    (g.battlefield.filter (fun o => o.printed.isToken && g.name o == "Grizzly Bears")).size == 1

#guard multiversalCopyOk

/-- Evil's Thrall lasts until the end of your next turn when you control a
Villain with greater mana value, and only until end of turn otherwise. -/
def evilsThrallDurationOk : Bool :=
  let g := addPermanent afterDraw thanosTheMadTitan ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := setTapped g bears.id true
  let g := g.applyEffect ⟨0⟩ Effect.gainControlUntilEotOrNextIfVillain #[Target.permanent (namedPermanent g "Grizzly Bears").id]
  let held := namedPermanent g "Grizzly Bears"
  g.controllerOf held == some ⟨0⟩ && g.controlTurnEndsLeft held == 2 &&
    !held.status.tapped && g.hasHaste held &&
    (let g := g.clearEOT
     g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨0⟩ &&
       g.controlTurnEndsLeft (namedPermanent g "Grizzly Bears") == 2 &&
       (let g := g.record (GameEvent.turnBegan (g.turnNumber + 1) ⟨0⟩)
        g.controlTurnEndsLeft (namedPermanent g "Grizzly Bears") == 1 &&
          (let g := g.clearEOT
           g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨1⟩ &&
             g.controlTurnEndsLeft (namedPermanent g "Grizzly Bears") == 0))) &&
    (let short := addPermanent afterDraw hillGiant ⟨1⟩ ⟨1⟩
     let short := short.applyEffect ⟨0⟩ Effect.gainControlUntilEotOrNextIfVillain #[Target.permanent (namedPermanent short "Hill Giant").id]
     short.controlUntilEot (namedPermanent short "Hill Giant") &&
       short.controlTurnEndsLeft (namedPermanent short "Hill Giant") == 0)

#guard evilsThrallDurationOk

/-- Rapid Rescue mills two, may return one permanent from among them, and
gains 2 life either way. -/
def rapidRescueMayReturnOk : Bool :=
  let g := addToLibraryTop (addToLibraryTop afterDraw lightningBolt ⟨0⟩) forest ⟨0⟩
  let g := g.applyEffect ⟨0⟩ rapidRescue.spellEffect.get! #[]
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { candidates := ids, action := .toHand, .. }) =>
    ids.size == 1 &&
      (let declined := mustApply g ⟨0⟩ .decline
       (declined.player ⟨0⟩).life == 22 &&
         (declined.player ⟨0⟩).graveyard.size == 2) &&
      (let accepted := mustApply g ⟨0⟩ (.choosePermanents ids)
       (accepted.player ⟨0⟩).life == 22 &&
         (accepted.player ⟨0⟩).hand.any (fun id => (accepted.object! id).name == "Forest") &&
         (accepted.player ⟨0⟩).graveyard.any (fun id =>
           (accepted.object! id).name == "Lightning Bolt"))
  | _ => false

#guard rapidRescueMayReturnOk

/-- Restorative Technique has the targeted player gain life and search, then
puts a counter on the creature. -/
def restorativeTechniqueOk : Bool :=
  let g := addPermanent (addToLibraryTop afterDraw forest ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.gainLifeSearchBasicPlusOne 2)
    #[Target.permanent bear.id, Target.player ⟨1⟩]
  (g.player ⟨1⟩).life == 22 &&
    match g.pending with
    | .resolutionChoice _ (.chooseObjects { action := .finishSearch .., .. }) =>
      let g := mustApply g ⟨1⟩ .decline
      (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
        logContains g "shuffles"
    | _ => false

#guard restorativeTechniqueOk

/-- Armor Wars may draw one card per artifact, and only then do opponents draw.
Artifact spells cost {1} less this turn. -/
def armorWarsChaptersOk : Bool :=
  let g := addPermanent (addToLibraryTop (addToLibraryTop afterDraw shock ⟨0⟩) shock ⟨1⟩)
    theMindStone ⟨0⟩ ⟨0⟩
  let mine := (g.player ⟨0⟩).hand.size
  let theirs := (g.player ⟨1⟩).hand.size
  let g := g.applyEffect ⟨0⟩ Effect.mayDrawPerArtifactOppsDraw #[]
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ none 1 .decline .interp ..) =>
    let declined := mustApply g ⟨0⟩ .decline
    (declined.player ⟨0⟩).hand.size == mine &&
      (declined.player ⟨1⟩).hand.size == theirs &&
      (let accepted := mustApply g ⟨0⟩ .accept
       (accepted.player ⟨0⟩).hand.size == mine + 1 &&
         (accepted.player ⟨1⟩).hand.size == theirs + 1)
  | _ => false

#guard armorWarsChaptersOk

def armorWarsCostLessOk : Bool :=
  let g := addToHand (addToHand afterDraw theMindStone ⟨0⟩) shock ⟨0⟩
  let stone := handCardNamed g ⟨0⟩ "The Mind Stone"
  let bolt := handCardNamed g ⟨0⟩ "Shock"
  let beforeStone := g.playManaCost stone stone.printed
  let beforeBolt := g.playManaCost bolt bolt.printed
  let g := g.grantTypeCostLessThisTurn ⟨0⟩ .artifact 1
  let stone := handCardNamed g ⟨0⟩ "The Mind Stone"
  let bolt := handCardNamed g ⟨0⟩ "Shock"
  g.playManaCost stone stone.printed == beforeStone.reduceGeneric 1 &&
    g.playManaCost bolt bolt.printed == beforeBolt &&
    (let g := g.clearTurnActivations
     let stone := handCardNamed g ⟨0⟩ "The Mind Stone"
     g.playManaCost stone stone.printed == beforeStone)

#guard armorWarsCostLessOk

/-- Origin of the Avengers may put a cheap Hero from hand onto the battlefield.
Declining draws a card. -/
def originHeroOrDrawOk : Bool :=
  let g := addToHand (addToLibraryTop afterDraw shock ⟨0⟩) reptilDinomorpher ⟨0⟩
  let reptil := handCardNamed g ⟨0⟩ "Reptil, Dinomorpher"
  let before := (g.player ⟨0⟩).hand.size
  let g := g.applyAbilityEffect ⟨0⟩ originOfTheAvengers.sagaChapters[1]!.effect #[]
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { candidates := ids, action := .putFromHand .., .. }) =>
    ids.contains reptil.id &&
      (let declined := mustApply g ⟨0⟩ .decline
       (declined.player ⟨0⟩).hand.size == before + 1 &&
         (declined.player ⟨0⟩).hand.any (fun id =>
           (declined.object! id).name == "Reptil, Dinomorpher") &&
         !declined.battlefield.any (fun o => o.name == "Reptil, Dinomorpher")) &&
      (let accepted := mustApply g ⟨0⟩ (.choosePermanents #[reptil.id])
       accepted.battlefield.any (fun o => o.name == "Reptil, Dinomorpher") &&
         !(accepted.player ⟨0⟩).hand.any (fun id =>
           (accepted.object! id).name == "Reptil, Dinomorpher"))
  | _ => false

#guard originHeroOrDrawOk

/-- Vision of Love draws two only after the artifact is sacrificed or a card
is discarded. -/
def visionOfLoveDrawTwoOk : Bool :=
  let g := addPermanent (addToHand afterDraw shock ⟨0⟩) theMindStone ⟨0⟩ ⟨0⟩
  let before := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ (Effect.maySacArtifactOrDiscardDraw 2) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .payPickThen .., .. }) =>
    let stone := namedPermanent g "The Mind Stone"
    let paid := mustApply g ⟨0⟩ (.sacrifice stone.id)
    (paid.player ⟨0⟩).hand.size == before + 2 &&
      !paid.battlefield.any (fun o => o.name == "The Mind Stone") &&
      (let declined := mustApply g ⟨0⟩ .decline
       (declined.player ⟨0⟩).hand.size == before &&
         declined.battlefield.any (fun o => o.name == "The Mind Stone"))
  | _ => false

#guard visionOfLoveDrawTwoOk

/-- Call Damage Control returns up to two graveyard cards of different modes,
including 0, 1, or 2 modes chosen at cast time (CR 601.2b / 700.2) and stack
copy mode preservation (CR 707.10). -/
def callDamageControlModesOk : Bool :=
  let g := addToGraveyard (addToGraveyard (addToGraveyard afterDraw theMindStone ⟨0⟩)
    grizzlyBears ⟨0⟩) theMindStone ⟨0⟩
  let arts := (g.player ⟨0⟩).graveyard.filter (fun id => (g.object! id).name == "The Mind Stone")
  let bear := ((g.player ⟨0⟩).graveyard.filter (fun id =>
    (g.object! id).name == "Grizzly Bears"))[0]!
  let gBoth :=
    (g.change (.pushContinuationFrame { resolvingModes := some #[0, 1] })).applyEffect ⟨0⟩
      callDamageControl.spellEffect.get! #[Target.card arts[0]!, Target.card bear]
  let gCastBase := withMana (addToHand g callDamageControl ⟨0⟩) ⟨0⟩ .green 2
  let cdcId := (handCardNamed gCastBase ⟨0⟩ "Call Damage Control").id
  -- 0 modes chosen via `.decline` on `"Choose up to two"`
  let gZero :=
    let g1 := mustApply gCastBase ⟨0⟩ (.cast cdcId)
    let g2 := mustApply g1 ⟨0⟩ .decline
    (mustApply g2 ⟨0⟩ .pay).resolveTop
  let zeroModesAnnounced := gZero.events.any fun e =>
    match e.change with
    | .rules (.cast (.announced _ ms _ _)) => ms.isEmpty
    | _ => false
  -- 1 mode chosen (`0` = artifact) then `.decline` second mode; wrong card type rejected
  let gOne :=
    let g1 := mustApply gCastBase ⟨0⟩ (.cast cdcId)
    let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline
    let wrongTypeRejected := !(g2.apply ⟨0⟩ (.target (.card bear))).isOk
    let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.card arts[0]!))) ⟨0⟩ .pay
    (wrongTypeRejected, g3.resolveTop)
  -- 2 modes chosen (`0` = artifact, `1` = creature), stack copy mode preservation, and resolution
  let gTwo :=
    let g1 := mustApply gCastBase ⟨0⟩ (.cast cdcId)
    let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
    let g2a := mustApply g2 ⟨0⟩ (.target (.card arts[0]!))
    let wrongSecondType := !(g2a.apply ⟨0⟩ (.target (.card arts[1]!))).isOk
    let gPaid := mustApply (mustApply g2a ⟨0⟩ (.target (.card bear))) ⟨0⟩ .pay
    let origSpellId := gPaid.stack.back!.objectId
    let gCopied := (gPaid.copyStackSpellWithId (gPaid.object! origSpellId) ⟨0⟩).1
    let copyTop := gCopied.stack.back!
    let copyModesOk :=
      copyTop.objectId != origSpellId &&
      copyTop.chosenMode == some 0 &&
      copyTop.extraModes == #[1] &&
      copyTop.targets == #[Target.card arts[0]!, Target.card bear]
    (wrongSecondType && copyModesOk, gPaid.resolveTop)
  (gBoth.player ⟨0⟩).hand.any (fun id => (gBoth.object! id).name == "The Mind Stone") &&
    (gBoth.player ⟨0⟩).hand.any (fun id => (gBoth.object! id).name == "Grizzly Bears") &&
    !(gBoth.player ⟨0⟩).graveyard.any (fun id => (gBoth.object! id).name == "Grizzly Bears") &&
    zeroModesAnnounced &&
    !(gZero.player ⟨0⟩).hand.any (fun id => (gZero.object! id).name == "The Mind Stone") &&
    gOne.1 &&
    (gOne.2.player ⟨0⟩).hand.any (fun id => (gOne.2.object! id).name == "The Mind Stone") &&
    (gOne.2.player ⟨0⟩).graveyard.any (fun id => (gOne.2.object! id).name == "Grizzly Bears") &&
    gTwo.1 &&
    (gTwo.2.player ⟨0⟩).hand.any (fun id => (gTwo.2.object! id).name == "The Mind Stone") &&
    (gTwo.2.player ⟨0⟩).hand.any (fun id => (gTwo.2.object! id).name == "Grizzly Bears") &&
    (let gDup :=
      (g.change (.pushContinuationFrame { resolvingModes := some #[0, 1] })).applyEffect ⟨0⟩
        callDamageControl.spellEffect.get! #[Target.card arts[0]!, Target.card arts[1]!]
     ((gDup.player ⟨0⟩).hand.filter (fun id =>
        (gDup.object! id).name == "The Mind Stone")).size == 1 &&
       (gDup.player ⟨0⟩).graveyard.any (fun id => (gDup.object! id).name == "The Mind Stone"))

#guard callDamageControlModesOk

/-- Vision Quest puts an artifact creature of mana value X or less onto the
battlefield with X +1/+1 counters, and haste when X is 4 or greater. -/
def visionQuestOk : Bool :=
  let vqEff := visionQuest.spellEffect.get!
  let g := addToLibraryTop afterDraw warMachineLegacyOfIron ⟨0⟩
  let top := (g.player ⟨0⟩).library.back!
  let g := retainLibrary g ⟨0⟩ #[top]
  let gSmall := g.applyEffect ⟨0⟩ vqEff #[] (chosenX := some 2)
  let smallChoiceOk :=
    match gSmall.pending with
    | .resolutionChoice _ (.chooseBool _ _ _ _
        (.maySearch { candidates := eligible, policy := .range 0 1 true _, action := .finishSearch (.battlefield false #[(.plusOnePlusOne, 2)]) .., .. } _ _ _) _ _) =>
      eligible.isEmpty &&
        (let beforeDecl := gSmall.log.size
         let gDecl := mustApply gSmall ⟨0⟩ .decline
         let declNew := gDecl.log.extract beforeDecl gDecl.log.size
         gDecl.pending == .none &&
           !declNew.any (fun s => mentions s "shuffles") &&
           declNew.any (fun s => mentions s "finds no artifact creature") &&
           (gDecl.player ⟨0⟩).library.any (fun id => (gDecl.object! id).name == "War Machine, Legacy of Iron")) &&
        (let beforeAcc := gSmall.log.size
         let gAcc := mustApply gSmall ⟨0⟩ .accept
         match gAcc.pending with
         | .resolutionChoice _ (.chooseObjects { candidates := ids, policy := .range 0 1 true _, action := .finishSearch (.battlefield false #[(.plusOnePlusOne, 2)]) .., .. }) =>
           ids.isEmpty &&
             (let gDone := mustApply gAcc ⟨0⟩ .decline
              let accNew := gDone.log.extract beforeAcc gDone.log.size
              gDone.pending == .none &&
                accNew.any (fun s => mentions s "shuffles") &&
                (gDone.player ⟨0⟩).library.any (fun id => (gDone.object! id).name == "War Machine, Legacy of Iron"))
         | _ => false)
    | _ => false
  smallChoiceOk &&
    (let g := g.applyEffect ⟨0⟩ vqEff #[] (chosenX := some 4)
     match g.pending with
     | .resolutionChoice _ (.chooseBool _ _ _ _
         (.maySearch { policy := .range 0 1 true _, action := .finishSearch (.battlefield false #[(.plusOnePlusOne, 4)]) .., .. } _ _ _) _ _) =>
       let g := mustApply g ⟨0⟩ .accept
       match g.pending with
       | .resolutionChoice _ (.chooseObjects { candidates := ids, policy := .range 0 1 true _, action := .finishSearch (.battlefield false #[(.plusOnePlusOne, 4)]) .., .. }) =>
         ids.contains top &&
           (let g := mustApply g ⟨0⟩ (.choosePermanents #[top])
            let machine := namedPermanent g "War Machine, Legacy of Iron"
            machine.status.plusOnePlusOne == 4 && g.hasHaste machine &&
              logContains g "shuffles")
       | _ => false
     | _ => false)

#guard visionQuestOk

/-- Quicksilver's power-up puts a +1/+1 counter and a double strike counter. -/
def quicksilverCountersOk : Bool :=
  let g := addPermanent afterDraw quicksilverBrashBlur ⟨0⟩ ⟨0⟩
  let q := namedPermanent g "Quicksilver, Brash Blur"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.plusOneAndDoubleStrikeCounter #[] (some q.id)
  let q := namedPermanent g "Quicksilver, Brash Blur"
  q.status.plusOnePlusOne == 1 && g.hasDoubleStrike q

#guard quicksilverCountersOk

/-- Abomination gets a +1/+1 counter, then fights up to one creature. -/
def abominationFightOk : Bool :=
  let g := addPermanent afterDraw abominationTerrifyingTitan ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let abom := namedPermanent g "Abomination, Terrifying Titan"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.plusOneThenFightUpToOne #[Target.permanent bears.id] (some abom.id)
  (namedPermanent g "Abomination, Terrifying Titan").status.plusOnePlusOne == 1 &&
    (namedPermanent g "Grizzly Bears").status.damage == 5 &&
    (namedPermanent g "Abomination, Terrifying Titan").status.damage == 2

#guard abominationFightOk

/-- Thanos chooses even or odd, then destroys each other creature of that
mana value. -/
def thanosOddEvenOk : Bool :=
  let g := addPermanent afterDraw thanosTheMadTitan ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g reptilDinomorpher ⟨1⟩ ⟨1⟩
  let thanos := namedPermanent g "Thanos, the Mad Titan"
  let g := g.applyUnifiedAbility ⟨0⟩ Effect.plusTwoThenOddEvenDestroy #[] (some thanos.id)
  (namedPermanent g "Thanos, the Mad Titan").status.plusOnePlusOne == 2 &&
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.parity _)) =>
      let g := mustApply g ⟨0⟩ (.chooseMode 0)
      !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
        g.battlefield.any (fun o => o.name == "Reptil, Dinomorpher") &&
        g.battlefield.any (fun o => o.name == "Thanos, the Mad Titan")
    | _ => false

#guard thanosOddEvenOk

/-- Winter Soldier returns with a finality counter, then may attach Equipment. -/
def winterSoldierFinalityAttachOk : Bool :=
  let g := addPermanent afterDraw hawkeyeSBow ⟨0⟩ ⟨0⟩
  let g := addPermanent g winterSoldierIcyAssassin ⟨0⟩ ⟨0⟩
  let soldier := namedPermanent g "Winter Soldier, Icy Assassin"
  let (g, gy) := g.move soldier.id (.graveyard ⟨0⟩) none
  let g := g.applyAbilityEffect ⟨0⟩ Effect.returnFromGyFinalityAttach #[] (some gy)
  (namedPermanent g "Winter Soldier, Icy Assassin").status.finality == 1 &&
    match g.pending with
    | .resolutionChoice _ (.chooseObjects { action := .attachEquipment host _ _, .. }) =>
      let bow := namedPermanent g "Hawkeye's Bow"
      let g := mustApply g ⟨0⟩ (.choosePermanents #[bow.id])
      (namedPermanent g "Hawkeye's Bow").attachedTo == some host
    | _ => false

#guard winterSoldierFinalityAttachOk

/-- Unliving Legionnaire returns up to one creature card, then gets two +1/+1 counters. -/
def unlivingLegionnaireOk : Bool :=
  let g := addPermanent (addToGraveyard afterDraw grizzlyBears ⟨0⟩) unlivingLegionnaire ⟨0⟩ ⟨0⟩
  let legion := namedPermanent g "Unliving Legionnaire"
  let bear := ((g.player ⟨0⟩).graveyard.filter (fun id =>
    (g.object! id).name == "Grizzly Bears"))[0]!
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.returnGyCreatureThenPlusOne 2) #[Target.card bear] (some legion.id)
  (namedPermanent g "Unliving Legionnaire").status.plusOnePlusOne == 2 &&
    (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Grizzly Bears")

#guard unlivingLegionnaireOk

/-- Iron Lad draws when the revealed top card is an artifact. -/
def ironLadRevealOk : Bool :=
  let gArt := addToLibraryTop afterDraw theMindStone ⟨0⟩
  let before := (gArt.player ⟨0⟩).hand.size
  let gArt := gArt.applyAbilityEffect ⟨0⟩ Effect.revealTopDrawIfArtifact #[]
  (gArt.player ⟨0⟩).hand.size == before + 1 &&
    (gArt.player ⟨0⟩).hand.any (fun id => (gArt.object! id).name == "The Mind Stone") &&
    (let gLand := addToLibraryTop afterDraw forest ⟨0⟩
     let n := (gLand.player ⟨0⟩).hand.size
     let gLand := gLand.applyAbilityEffect ⟨0⟩ Effect.revealTopDrawIfArtifact #[]
     (gLand.player ⟨0⟩).hand.size == n &&
       ((gLand.player ⟨0⟩).library.back?.bind (fun id => some (gLand.object! id).name)) ==
         some "Forest")

#guard ironLadRevealOk

/-- Powerful Broker adds one counter of each kind already on the target. -/
def powerfulBrokerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := (g.recordPutCounters bear.id .plusOnePlusOne 1).recordPutCounters bear.id .stun 2
  let g := g.proliferateTarget ⟨0⟩ #[Target.permanent (namedPermanent g "Grizzly Bears").id]
  let bear := namedPermanent g "Grizzly Bears"
  bear.status.plusOnePlusOne == 2 && bear.status.stun == 3 &&
    (let g := g.addPlayerCounters ⟨1⟩ .poison 1
     let g := g.proliferateTarget ⟨0⟩ #[Target.player ⟨1⟩]
     (g.player ⟨1⟩).poison == 2)

#guard powerfulBrokerOk

/-- Rick Jones may put a Hero or enchantment from among the milled cards into hand. -/
def rickJonesMillOk : Bool :=
  let g := addToLibraryTop (addToLibraryTop afterDraw lightningBolt ⟨0⟩) reptilDinomorpher ⟨0⟩
  let g := g.applyAbilityEffect ⟨0⟩ {
    body := .player (.inspectLibrary {
      source := .millCards .you (.const 2)
      action := .takeMatching (.any #[.hasSubtype (.literal .hero), .hasType .enchantment])
        (.upTo (.const 1)) (.hand .controller)
      rest := .leaveInPlace
    })
  } #[]
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { candidates := ids, action := .toHand, .. }) =>
    ids.size == 1 &&
      (let g := mustApply g ⟨0⟩ (.choosePermanents ids)
       (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Reptil, Dinomorpher") &&
         (g.player ⟨0⟩).graveyard.any (fun id => (g.object! id).name == "Lightning Bolt"))
  | _ => false

#guard rickJonesMillOk

end Mtg.Engine.MshRulingTests
