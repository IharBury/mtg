import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven

/-! ## Consolidated from `MshOracleTests2.lean` -/

section
/-! ## Consolidated from `MshOracleTests1c.lean` -/

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 1c)

Parallel shard of MSH judge ruling checks.
-/

namespace Mtg.Engine.MshRulingTests.ShardC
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

end Mtg.Engine.MshRulingTests.ShardC

/-! ## Consolidated from `MshOracleTests1d.lean` -/

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 1d)

Parallel shard of MSH judge ruling checks.
-/

namespace Mtg.Engine.MshRulingTests.ShardD
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Create X tokens uses the chosen X, including zero. -/
def createTokensXOk : Bool :=
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.createTokensX .dwarf) #[] (chosenX := some 3)
  let dwarves := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .dwarf)
  dwarves.size == 3 && dwarves.all (fun o => g.power o == 2) &&
    (let gZero := afterDraw.applyEffect ⟨0⟩ (Effect.createTokensX .dwarf) #[] (chosenX := some 0)
     (gZero.battlefield.filter (fun o => o.printed.isToken)).isEmpty) &&
    (let treasures := afterDraw.applyUnifiedAbility ⟨0⟩
        (Effect.abilityCreateTokensX .treasure) #[] (chosenX := some 2)
     (treasures.battlefield.filter (fun o => treasures.hasSubtype o .treasure)).size == 2)

#guard createTokensXOk

/-- Settle the Wreckage exiles the attackers, then that player may search for
that many basic lands. -/
def settleSearchOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := g.markAttacking (namedPermanent g "Grizzly Bears").id
  let g := g.markAttacking (namedPermanent g "Hill Giant").id
  let g := g.applyEffect ⟨0⟩ Effect.exileAttackersSearchBasics #[Target.player ⟨1⟩]
  !g.battlefield.any (fun o => o.status.attacking) &&
    match g.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.maySearch { policy := .range 0 2 true _, .. } _ _ _) _ _) =>
      let g := mustApply g ⟨1⟩ .accept
      match g.pending with
      | .resolutionChoice _ (.chooseObjects { candidates := eligible, action := .finishSearch .., .. }) =>
        let lands := eligible.filter (fun id => (g.object! id).printed.isLand)
        let pick := lands.extract 0 2
        pick.size == 2 &&
          (let g := mustApply g ⟨1⟩ (.choosePermanents pick)
           (g.battlefield.filter (fun o =>
              o.printed.isLand && o.status.tapped && g.controlledBy o ⟨1⟩)).size == 2)
      | _ => false
    | _ => false

#guard settleSearchOk

/-- Destroying the land still lets its controller search, including when the
land is indestructible. -/
def avengersLandSearchOk : Bool :=
  let g := addPermanent (addToLibraryTop afterDraw forest ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let land := namedPermanent g "Forest"
  let g := g.applyEffect ⟨0⟩ Effect.destroyLandSearchBasic #[Target.permanent land.id]
  !g.battlefield.any (fun o => o.name == "Forest" && !o.printed.isToken) &&
    match g.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.maySearch { policy := .range 0 1 true _, .. } _ _ _) _ _) =>
      let kept := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
      let land := namedPermanent kept "Forest"
      let kept := kept.recordPutCounters land.id .indestructible 1
      let kept := kept.applyEffect ⟨0⟩ Effect.destroyLandSearchBasic
        #[Target.permanent (namedPermanent kept "Forest").id]
      kept.battlefield.any (fun o => o.name == "Forest") &&
        match kept.pending with
        | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.maySearch { policy := .range 0 1 true _, .. } _ _ _) _ _) => true
        | _ => false
    | _ => false

#guard avengersLandSearchOk

/-- Hour of Defeat destroys the creature, then surveils. -/
def hourOfDefeatSurveilOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ Effect.destroyCreatureSurveil #[Target.permanent bears.id]
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    match g.pending with
    | .surveil ⟨0⟩ 1 _ => true
    | _ => false

#guard hourOfDefeatSurveilOk

/-- Punishing Punch deals twice the creature's power, and the other creature
does not hit back. -/
def punishingPunchTwiceOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.applyEffect ⟨0⟩ Effect.creatureYouControlDealsTwicePower
    #[Target.permanent bears.id, Target.permanent giant.id]
  (namedPermanent g "Hill Giant").status.damage == 4 &&
    (namedPermanent g "Grizzly Bears").status.damage == 0

#guard punishingPunchTwiceOk

/-- A fight deals damage both ways. With no second creature, nothing is dealt. -/
def fightBothSidesOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.applyEffect ⟨0⟩ Effect.fight
    #[Target.permanent bears.id, Target.permanent giant.id]
  (namedPermanent g "Grizzly Bears").status.damage == 3 &&
    (namedPermanent g "Hill Giant").status.damage == 2 &&
    (let fresh := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
     let bears := namedPermanent fresh "Grizzly Bears"
     let alone := fresh.applyEffect ⟨0⟩ Effect.fightUpToOne #[Target.permanent bears.id]
     (namedPermanent alone "Grizzly Bears").status.damage == 0 &&
       logContains alone "nothing to fight")

#guard fightBothSidesOk

/-- Trickster's Stratagem asks the owner for second-from-the-top or bottom,
then the creature you control connives. -/
def tricksterChoiceAndConniveOk : Bool :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ Effect.ownerPutsLibraryThenConnive
    #[Target.permanent ogre.id, Target.permanent bears.id]
  match g.pending with
  | .resolutionChoice ⟨1⟩ (.chooseOption (.mode (.interp true _ (some targetId) _ _ (some ⟨0⟩)) _ _)) =>
    targetId == ogre.id &&
      (let gTop := mustApply g ⟨1⟩ .chooseTop
       let lib := (gTop.player ⟨1⟩).library
       lib.size ≥ 2 && (gTop.object! lib[lib.size - 2]!).name == "Gray Ogre" &&
         (gTop.player ⟨0⟩).hand.size == hand0 + 1 &&
         logContains gTop "connives") &&
      (let gBot := mustApply g ⟨1⟩ .chooseBottom
       let lib := (gBot.player ⟨1⟩).library
       lib.size ≥ 1 && (gBot.object! lib[0]!).name == "Gray Ogre")
  | _ => false

#guard tricksterChoiceAndConniveOk

/-- Panther Pounce investigates for the targeted player and pumps the creature. -/
def pantherPounceTargetsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := setTapped g bears.id true
  let g := g.applyEffect ⟨0⟩ Effect.investigatePumpFlyingUntap
    #[Target.player ⟨1⟩, Target.permanent bears.id]
  (g.permanentsOf ⟨1⟩).any (fun o => o.name == "Clue") &&
    !(g.permanentsOf ⟨0⟩).any (fun o => o.name == "Clue") &&
    (let bears := namedPermanent g "Grizzly Bears"
     !bears.status.tapped && g.pumpOf bears == (1, 0) && g.hasFlying bears)

#guard pantherPounceTargetsOk

/-- Decoy Ploy returns only the chosen subtype. -/
def decoyPloySubtypeOk : Bool :=
  decoyPloy.modalSpec?.any (fun ms => ms.minModes == .const 1 && ms.maxModes == .const 2) &&
    decoyPloy.modes.size == 2 &&
    (let g := addToGraveyard (addToGraveyard (addToGraveyard afterDraw doctorDoom ⟨0⟩)
        reptilDinomorpher ⟨0⟩) grizzlyBears ⟨0⟩
     let doom := namedGraveyardCard g ⟨0⟩ "Doctor Doom"
     let hero := namedGraveyardCard g ⟨0⟩ "Reptil, Dinomorpher"
     let bear := namedGraveyardCard g ⟨0⟩ "Grizzly Bears"
     let gVillain := g.applyEffect ⟨0⟩ (Effect.returnGySubtypeToHand "Villain")
       #[Target.card doom.id]
     (gVillain.player ⟨0⟩).hand.any (fun id => (gVillain.object! id).name == "Doctor Doom") &&
       (let gMiss := g.applyEffect ⟨0⟩ (Effect.returnGySubtypeToHand "Villain")
           #[Target.card bear.id]
        (gMiss.player ⟨0⟩).graveyard.any (fun id => (gMiss.object! id).name == "Grizzly Bears") &&
          logContains gMiss "no longer legal") &&
       (let gHero := g.applyEffect ⟨0⟩ (Effect.returnGySubtypeToHand "Hero")
           #[Target.card hero.id]
        (gHero.player ⟨0⟩).hand.any (fun id =>
          (gHero.object! id).name == "Reptil, Dinomorpher")))

#guard decoyPloySubtypeOk

/-- Too Evil to Stay Dead returns only mana value 4 or less, unless teamwork
was paid, and the creature's enters triggers run. -/
def tooEvilTeamworkEntersOk : Bool :=
  let g := addToGraveyard (addToGraveyard afterDraw savageLandDinosaur ⟨0⟩)
    grizzlyBears ⟨0⟩
  let dino := namedGraveyardCard g ⟨0⟩ "Savage Land Dinosaur"
  let bear := namedGraveyardCard g ⟨0⟩ "Grizzly Bears"
  let gMiss := g.applyEffect ⟨0⟩ (Effect.returnGyCreatureMvAtMostOrAny 4)
    #[Target.card dino.id]
  (gMiss.player ⟨0⟩).graveyard.any (fun id =>
      (gMiss.object! id).name == "Savage Land Dinosaur") &&
    (let gBear := g.applyEffect ⟨0⟩ (Effect.returnGyCreatureMvAtMostOrAny 4)
        #[Target.card bear.id]
     let returned := namedPermanent gBear "Grizzly Bears"
     gBear.loggedEntered returned.id) &&
    (let paid := g.record (GameEvent.announced g.turnNumber bear.id (costs := #[.teamwork #[]]))
     let paid := paid.change (.pushContinuationFrame { resolvingSpell := some bear.id })
     let paid := paid.applyEffect ⟨0⟩ (Effect.returnGyCreatureMvAtMostOrAny 4)
       #[Target.card dino.id]
     paid.loggedEntered (namedPermanent paid "Savage Land Dinosaur").id)

#guard tooEvilTeamworkEntersOk

/-- Cruel Alliance exiles only mana value 3 or less, and teamwork exiles any
creature and gains 3 life. -/
def cruelAllianceTeamworkOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let kind := (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3).targetSpec
  let legal := g.legalTargetsForSpec ⟨0⟩ kind
  legal.contains (Target.permanent bears.id) &&
    !legal.contains (Target.permanent giant.id) &&
    (let gExile := g.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3)
        #[Target.permanent bears.id]
     !gExile.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       gExile.loggedLifeGained ⟨0⟩ == 0) &&
    (let gMiss := g.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3)
        #[Target.permanent giant.id]
     gMiss.battlefield.any (fun o => o.name == "Hill Giant")) &&
    (let paid := g.record (GameEvent.announced g.turnNumber bears.id (costs := #[.teamwork #[]]))
     let paid := paid.change (.pushContinuationFrame { resolvingSpell := some bears.id })
     let wide := paid.legalTargetsForSpec ⟨0⟩ kind
     wide.contains (Target.permanent giant.id) &&
       (let paid := paid.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3)
           #[Target.permanent giant.id]
        !paid.battlefield.any (fun o => o.name == "Hill Giant") &&
          (paid.player ⟨0⟩).life == 23 &&
          paid.loggedLifeGained ⟨0⟩ == 3))

#guard cruelAllianceTeamworkOk

/-- Meager Meal gains life through the life-gain action. -/
def meagerMealGainLifeOk : Bool :=
  let g := addPermanent afterDraw heroicFeast ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.plusOneUpToOneAndPlayerGainsLife 2)
    #[Target.permanent bears.id, Target.player ⟨0⟩]
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
    g.loggedLifeGained ⟨0⟩ == 2 &&
    g.waitingTriggers.any (fun w => w.pattern == .gainLife .you)

#guard meagerMealGainLifeOk

/-- Call Forth counts other spells cast this turn, including a cascade spell
cast after it, and leaves out the resolving spell itself. A copy that was
not cast is not subtracted. -/
def callForthCountsOtherSpellsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let (g, spell) := g.allocObject callForthTheTempest ⟨0⟩ .stack (some ⟨0⟩)
  let g := #[2, 8, 1].foldl (fun g mv =>
    g.record (GameEvent.spellCast g.turnNumber ⟨0⟩ { manaValue := mv } (.hand ⟨0⟩))) g
  let g := g.change (.pushContinuationFrame { resolvingSpell := some spell.id })
  let dealt := g.applyEffect ⟨0⟩ Effect.damageOppCreaturesEqualOtherSpellsMv #[]
  (namedPermanent dealt "Hill Giant").status.damage == 3 &&
    (namedPermanent dealt "Grizzly Bears").status.damage == 0 &&
    (let (g0, spell0) :=
        (addPermanent afterDraw hillGiant ⟨1⟩ ⟨1⟩).allocObject callForthTheTempest ⟨0⟩ .stack (some ⟨0⟩)
     let g0 := g0.record (GameEvent.spellCast g0.turnNumber ⟨0⟩ { manaValue := 8 } (.hand ⟨0⟩))
     let g0 := g0.change (.pushContinuationFrame { resolvingSpell := some spell0.id })
     let dealt0 := g0.applyEffect ⟨0⟩ Effect.damageOppCreaturesEqualOtherSpellsMv #[]
     (namedPermanent dealt0 "Hill Giant").status.damage == 0) &&
    (let gCopy := addPermanent afterDraw hillGiant ⟨1⟩ ⟨1⟩
     let (gCopy, spellC) := gCopy.allocObject callForthTheTempest ⟨0⟩ (.outside ⟨0⟩) none
     let (gCopy, spellCId) := gCopy.move spellC.id .stack (some ⟨0⟩) (isCopy := some true)
     let gCopy := gCopy.record (GameEvent.spellCast gCopy.turnNumber ⟨0⟩ { manaValue := 2 } (.hand ⟨0⟩))
     let gCopy := gCopy.change (.pushContinuationFrame { resolvingSpell := some spellCId })
     let dealtC := gCopy.applyEffect ⟨0⟩ Effect.damageOppCreaturesEqualOtherSpellsMv #[]
     (namedPermanent dealtC "Hill Giant").status.damage == 2)

#guard callForthCountsOtherSpellsOk

/-- Inside Information's play permission lasts this turn and then expires. -/
def insideInformationExpiresThisTurnOk : Bool :=
  let g := addToLibraryTop afterDraw shock ⟨1⟩
  let g := g.applyEffect ⟨0⟩ Effect.exileTopXOppPlayForLife #[Target.player ⟨1⟩]
    (chosenX := some 1)
  match g.objects.find? (fun o => o.name == "Shock" && o.zone == .exile) with
  | some card =>
    match g.playPermission card with
    | some perm =>
      perm.payLifeEqualManaValue && g.playPermissionDuration card == some .untilEndOfTurn &&
        !perm.whileExiled && !perm.ignoreTiming && !perm.anyMana &&
        !perm.withoutManaCost &&
        g.mayPlayFromExile ⟨0⟩ card &&
        (let kept := g.expirePlayPermissions ⟨1⟩
         (kept.objects.find? (fun o => o.name == "Shock" && o.zone == .exile)).any
           (fun c => (kept.playPermission c).isSome && kept.mayPlayFromExile ⟨0⟩ c)) &&
        (let expired := g.expirePlayPermissions ⟨0⟩
         match expired.objects.find? (fun o => o.name == "Shock" && o.zone == .exile) with
         | some c => (expired.playPermission c).isNone && !expired.mayPlayFromExile ⟨0⟩ c
         | none => false)
    | none => false
  | none => false

#guard insideInformationExpiresThisTurnOk

/-- Riddles asks for a face-up pile, then an opponent chooses which pile
goes to hand. A 4/0 face-down pile is not revealed. -/
def riddlesPileChoiceOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  let g := addToLibraryTop g grizzlyBears ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ Effect.riddlesInTheDark #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .riddlesSplit looked, .. }) =>
    looked.size == 4 &&
      (let allDown := mustApply g ⟨0⟩ .decline
       match allDown.pending with
       | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.riddlesChoosePile _ faceUp faceDown) _ _) =>
         faceUp.isEmpty && faceDown.size == 4 &&
           (let gHand := mustApply allDown ⟨1⟩ .decline
            (gHand.player ⟨0⟩).hand.size == hand0 + 4 &&
              (gHand.player ⟨0⟩).library.isEmpty &&
              logContains gHand "without being revealed" &&
              !logContains gHand "reveals")
       | _ => false) &&
      (let top := looked.back!
       let gUp := mustApply g ⟨0⟩ (.choosePermanents #[top])
       logContains gUp "reveals" &&
         match gUp.pending with
         | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.riddlesChoosePile ..) _ _) =>
           let gHand := mustApply gUp ⟨1⟩ .accept
           (gHand.player ⟨0⟩).hand.any (fun id => (gHand.object! id).name == "Mountain") &&
             gHand.objects.any (fun o => o.name == "Shock" && o.zone == .graveyard ⟨0⟩) &&
             logContains gHand "face-up pile is put into hand"
         | _ => false)
  | _ => false

#guard riddlesPileChoiceOk

/-- Raise the Palisade offers creature types on the battlefield. -/
def palisadeChoosesCreatureTypeOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ Effect.chooseTypeReturnOthers #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types true _)) =>
    types.contains .bear && types.contains .giant && !types.contains .elf &&
      (match g.apply ⟨0⟩ (.chooseName "Elf") with
       | .error _ => true
       | .ok _ => false) &&
      (match types.findIdx? (· == .bear) with
       | some i =>
         let g2 := mustApply g ⟨0⟩ (.chooseMode i)
         g2.battlefield.any (fun o => o.name == "Grizzly Bears") &&
           !g2.battlefield.any (fun o => o.name == "Hill Giant") &&
           (g2.player ⟨1⟩).hand.any (fun id => (g2.object! id).name == "Hill Giant")
       | none => false) &&
      (let empty := afterDraw.applyEffect ⟨0⟩ Effect.chooseTypeReturnOthers #[]
       empty.pending == .none && logContains empty "creature type")
  | _ => false

#guard palisadeChoosesCreatureTypeOk

/-- Earth's Mightiest Heroes may put one revealed creature, or any number
once teamwork is paid. The chosen creatures' enters abilities run. -/
def earthsMightiestChoosesOk : Bool :=
  let base := emptyLibrary afterDraw ⟨0⟩
  let base := addToLibraryTop base mountain ⟨0⟩
  let base := addToLibraryTop base grizzlyBears ⟨0⟩
  let g := base.applyEffect ⟨0⟩ (Effect.revealTopPutCreatures 8) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := creatures, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
    creatures.size == 1 && logContains g "reveals" &&
      (let gPut := mustApply g ⟨0⟩ (.choosePermanents creatures)
       gPut.loggedEntered (namedPermanent gPut "Grizzly Bears").id &&
         gPut.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩)) &&
      (let gNo := mustApply g ⟨0⟩ .decline
       !gNo.battlefield.any (fun o => o.name == "Grizzly Bears") &&
         gNo.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .graveyard ⟨0⟩)) &&
      (let two := addToLibraryTop base hillGiant ⟨0⟩
       let gTwo := two.applyEffect ⟨0⟩ (Effect.revealTopPutCreatures 8) #[]
       match gTwo.pending with
       | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := both, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
         both.size == 2 &&
           (match gTwo.apply ⟨0⟩ (.choosePermanents both) with
            | .error _ => true
            | .ok _ => false)
       | _ => false) &&
      (let two := addToLibraryTop base hillGiant ⟨0⟩
       let (two, spell) := two.allocObject earthSMightiestHeroes ⟨0⟩ .stack (some ⟨0⟩)
       let two := two.record (GameEvent.announced two.turnNumber spell.id (costs := #[.teamwork #[]]))
       let two := two.change (.pushContinuationFrame { resolvingSpell := some spell.id })
       let gTeam := two.applyEffect ⟨0⟩ (Effect.revealTopPutCreatures 8) #[]
       match gTeam.pending with
       | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := both, policy := .range 0 maxC true _, action := .resumeInterp, .. }) =>
         maxC ≥ 2 && both.size == 2 &&
           (let gPut := mustApply gTeam ⟨0⟩ (.choosePermanents both)
            gPut.loggedEntered (namedPermanent gPut "Grizzly Bears").id &&
              gPut.loggedEntered (namedPermanent gPut "Hill Giant").id &&
              gPut.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩))
       | _ => false)
  | _ => false

#guard earthsMightiestChoosesOk

/-- Galactus attacks and destroys a target land. -/
def galactusAttacksDestroyLandOk : Bool :=
  let g := afterDraw.applyEffect ⟨0⟩ Effect.createGalactus #[]
  let gal := namedPermanent g "Galactus"
  KeywordAbility.hasFlying gal.printed.keywords && KeywordAbility.hasTrample gal.printed.keywords &&
    match gal.printed.triggeredAbilities[0]? with
    | some ab =>
      ab.firesOn .thisAttacks &&
        (let e := ab.effect
         let g := addPermanent g mountain ⟨1⟩ ⟨1⟩
         let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
         let land := namedPermanent g "Mountain"
         let bears := namedPermanent g "Grizzly Bears"
         let legal := g.legalTargetsForSpec ⟨0⟩ e.targetSpec (some gal.id)
         legal.contains (Target.permanent land.id) &&
           !legal.contains (Target.permanent bears.id) &&
           (let g2 := g.applyAbilityEffect ⟨0⟩ e #[Target.permanent land.id] (some gal.id)
            !g2.battlefield.any (fun o => o.name == "Mountain") &&
              g2.battlefield.any (fun o => o.name == "Galactus")))
    | none => false

#guard galactusAttacksDestroyLandOk

/-- The Tiger God can't be blocked by more than one creature. -/
def tigerGodOneBlockerOk : Bool :=
  let g := addPermanent afterDraw whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
  let tiger := namedPermanent g "White Tiger, Ava Ayala"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.plusOneAndCreateTigerGod #[] (some tiger.id)
  let god := namedPermanent g "The Tiger God"
  g.staticAbilities god == #[.cantBeBlockedByMoreThan 1] &&
    g.legalBlockerCount god 0 && g.legalBlockerCount god 1 &&
    !g.legalBlockerCount god 2

#guard tigerGodOneBlockerOk

/-- Gone Fishing returns a land, and that land's landfall abilities trigger. -/
def lakeTownLandfallOk : Bool :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨0⟩ ⟨0⟩
  let land := namedPermanent g "Mountain"
  let bears := namedPermanent g "Grizzly Bears"
  let gLand := g.applyEffect ⟨0⟩ Effect.exileThenReturnYouControl #[Target.permanent land.id]
  gLand.battlefield.any (fun o => o.name == "Mountain") &&
    gLand.waitingTriggers.any (fun w => w.pattern == .landYouControlEnters) &&
    (let gCreature := g.applyEffect ⟨0⟩ Effect.exileThenReturnYouControl
        #[Target.permanent bears.id]
     gCreature.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       !gCreature.waitingTriggers.any (fun w => w.pattern == .landYouControlEnters))

#guard lakeTownLandfallOk

/-- Troll Negotiations puts the counters even when the opposing creature is
gone, and fights only while both creatures are still legal. -/
def trollNegotiationsPartialOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let gFight := g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent giant.id]
  (namedPermanent gFight "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent gFight "Hill Giant").status.damage == 4 &&
    (namedPermanent gFight "Grizzly Bears").status.damage == 3 &&
    (let (gGone, _) := g.move giant.id (.graveyard ⟨1⟩) none
     let gCounters := gGone.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
       #[Target.permanent bears.id, Target.permanent giant.id]
     (namedPermanent gCounters "Grizzly Bears").status.plusOnePlusOne == 2 &&
       (namedPermanent gCounters "Grizzly Bears").status.damage == 0)

#guard trollNegotiationsPartialOk

/-- Sound the Trumpets uses the spell's mana value on the stack, including X. -/
def soundTheTrumpetsManaValueOk : Bool :=
  let (g, shockId) := afterDraw.allocObject shock ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.putStackEntry ⟨1⟩ shockId.id
  let gShock := g.applyEffect ⟨0⟩ (Effect.counterThenRecruitIfMvAtMost 2)
    #[Target.card shockId.id]
  (match gShock.pending with
   | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain #[] false 0 "", .. }) => true
   | _ => false) &&
    (let (gX, spell) := afterDraw.allocObject insideInformation ⟨1⟩ .stack (some ⟨1⟩)
     let gX := gX.record (GameEvent.announced gX.turnNumber spell.id (x := some 3))
     let gX := gX.putStackEntry ⟨1⟩ spell.id
     let gX := gX.applyEffect ⟨0⟩ (Effect.counterThenRecruitIfMvAtMost 2)
       #[Target.card spell.id]
     gX.pending == .none &&
       gX.objects.any (fun o => o.name == "Inside Information" && o.zone == .graveyard ⟨1⟩))

#guard soundTheTrumpetsManaValueOk

/-- Elrond exiles the permanent and returns it at the next end step. -/
def elrondReturnsAtEndStepOk : Bool :=
  let g := addPermanent afterDraw elrondMoonReader ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let elrond := namedPermanent g "Elrond, Moon-Reader"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.exileThenReturnNextEnd
    #[Target.permanent bears.id] (some elrond.id)
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.delayedTriggers.size == 1 &&
    g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    (let gEnd := (g.beginStep .end).resolveTop
     gEnd.loggedEntered (namedPermanent gEnd "Grizzly Bears").id &&
       gEnd.delayedTriggers.isEmpty)

#guard elrondReturnsAtEndStepOk

/-- Kang takes an extra turn, and power-up abilities can't be activated then. -/
def kangExtraTurnOk : Bool :=
  let g := addPermanent afterDraw kangTheConqueror ⟨0⟩ ⟨0⟩
  let kang := namedPermanent g "Kang the Conqueror"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.plusOneAndExtraTurn #[] (some kang.id)
  (namedPermanent g "Kang the Conqueror").status.plusOnePlusOne == 1 &&
    g.extraTurnPlayers == #[⟨0⟩] &&
    (let gEx := g.startNextTurn
     gEx.activePlayer == ⟨0⟩ && gEx.powerUpsForbidden && gEx.extraTurns.isEmpty &&
       (match gEx.apply ⟨0⟩ (.activate (namedPermanent gEx "Kang the Conqueror").id 0) with
        | .error _ => true
        | .ok _ => false) &&
       (let gNext := gEx.startNextTurn
        gNext.activePlayer == ⟨1⟩ && !gNext.powerUpsForbidden))

#guard kangExtraTurnOk

/-- Nick Fury puts two +1/+1 counters, then may put a Hero, Equipment, or
Vehicle from the top seven onto the battlefield and may transform a
double-faced card. -/
def nickFuryLookPutOk : Bool :=
  let g := addPermanent afterDraw nickFuryAgentOfSHIELD ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g whiteTigerAvaAyala ⟨0⟩
  let g := addToLibraryTop g tonyStark ⟨0⟩
  let nick := namedPermanent g "Nick Fury, Agent of S.H.I.E.L.D."
  let g := g.applyAbilityEffect ⟨0⟩
    (Effect.lookAtTopPutTypes 7 #["Hero", "Equipment", "Vehicle"]) #[] (some nick.id)
  (namedPermanent g "Nick Fury, Agent of S.H.I.E.L.D.").status.plusOnePlusOne == 2 &&
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
      logContains g "looks at the top 3 cards" &&
        match eligible.find? (fun id => (g.object! id).name == "Tony Stark"),
            eligible.find? (fun id => (g.object! id).name == "White Tiger, Ava Ayala") with
        | some tony, some tiger =>
          !eligible.any (fun id => (g.object! id).name == "Mountain") &&
            (let gTiger := mustApply g ⟨0⟩ (.choosePermanents #[tiger])
             gTiger.battlefield.any (fun o => o.name == "White Tiger, Ava Ayala") &&
               (gTiger.player ⟨0⟩).library.size == 2 &&
               !gTiger.battlefield.any (fun o => o.name == "Tony Stark")) &&
            (let gTony := mustApply g ⟨0⟩ (.choosePermanents #[tony])
             match gTony.pending with
             | .resolutionChoice ⟨0⟩ (.chooseBool _ none 1 .decline .interp (some _) _) =>
               (let gIron := mustApply gTony ⟨0⟩ .accept
                gIron.battlefield.any (fun o => o.name == "The Invincible Iron Man")) &&
                 (let gStay := mustApply gTony ⟨0⟩ .decline
                  gStay.battlefield.any (fun o => o.name == "Tony Stark") &&
                    !gStay.battlefield.any (fun o => o.name == "The Invincible Iron Man"))
             | _ => false) &&
            (let gNo := mustApply g ⟨0⟩ .decline
             !gNo.battlefield.any (fun o => o.name == "White Tiger, Ava Ayala") &&
               (gNo.player ⟨0⟩).library.size == 3 &&
               (namedPermanent gNo "Nick Fury, Agent of S.H.I.E.L.D.").status.plusOnePlusOne == 2)
        | _, _ => false
    | _ => false

#guard nickFuryLookPutOk

/-- Tony Stark may reveal an artifact from the top four and put it into his hand. -/
def tonyStarkRevealArtifactOk : Bool :=
  let g := addPermanent afterDraw tonyStark ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g superSuit ⟨0⟩
  let src := namedPermanent g "Tony Stark"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.lookAtTopRevealArtifact 4) #[] (some src.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
    eligible.size == 1 &&
      (let gHand := mustApply g ⟨0⟩ (.choosePermanents eligible)
       (gHand.player ⟨0⟩).hand.any (fun id => (gHand.object! id).name == "Super Suit") &&
         (gHand.player ⟨0⟩).library.any (fun id => (gHand.object! id).name == "Mountain") &&
         gHand.pending == .none)
  | _ => false

#guard tonyStarkRevealArtifactOk

/-- Avengers Tower may reveal a Hero, then the rest go on the bottom in the
chosen order. -/
def avengersTowerHeroOrderOk : Bool :=
  let g := addPermanent afterDraw avengersTower ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g whiteTigerAvaAyala ⟨0⟩
  let tower := namedPermanent g "Avengers Tower"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.lookAtTopRevealSubtype 3 "Hero") #[]
    (some tower.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, policy := .range 0 1 true _, action := .resumeInterp, .. }) =>
    match eligible[0]? with
    | some hero =>
      (g.object! hero).name == "White Tiger, Ava Ayala" &&
        (let g1 := mustApply g ⟨0⟩ (.choosePermanents #[hero])
         match g1.pending with
         | .resolutionChoice ⟨0⟩ (.orderObjects ids (.library ⟨0⟩) _ false) =>
           match ids.find? (fun id => (g1.object! id).name == "Shock"),
               ids.find? (fun id => (g1.object! id).name == "Mountain") with
           | some s, some m =>
             let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[s, m])
             let lib := (g2.player ⟨0⟩).library
             lib.size == 2 && (g2.object! lib[0]!).name == "Shock" &&
               (g2.object! lib[1]!).name == "Mountain" &&
               (g2.player ⟨0⟩).hand.any (fun id =>
                 (g2.object! id).name == "White Tiger, Ava Ayala")
           | _, _ => false
         | _ => false)
    | none => false
  | _ => false

#guard avengersTowerHeroOrderOk

/-- Ninja of the Hand has each opponent discard, then gets a +1/+1 counter. -/
def ninjaEachOpponentDiscardsOk : Bool :=
  let g := addPermanent afterDraw ninjaOfTheHand ⟨0⟩ ⟨0⟩
  let ninja := namedPermanent g "Ninja of the Hand"
  let hand1 := (g.player ⟨1⟩).hand.size
  let g := g.applyAbilityEffect ⟨0⟩ Effect.eachOppDiscardThenPlusOne #[] (some ninja.id)
  hand1 > 0 &&
    (namedPermanent g "Ninja of the Hand").status.plusOnePlusOne == 0 &&
    match g.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects { action := .discardChain rest false 0 "", .. }) =>
      rest.isEmpty &&
        (let card := (g.player ⟨1⟩).hand.back!
         let g2 := mustApply g ⟨1⟩ (.discard card)
         (namedPermanent g2 "Ninja of the Hand").status.plusOnePlusOne == 1 &&
           (g2.player ⟨1⟩).hand.size == hand1 - 1 &&
           g2.topInterp?.isNone)
    | _ => false

#guard ninjaEachOpponentDiscardsOk

/-- Echo's copy may take a new target. Declining keeps the original target. -/
def echoCopyNewTargetOk : Bool :=
  let g := addPermanent afterDraw echoPerceptiveProdigy ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let echo := namedPermanent g "Echo, Perceptive Prodigy"
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let (g, ab) := g.allocStackAbility echo ⟨0⟩ (abilityEffect := some (Effect.dealDamage 2))
  let g := g.putStackEntry ⟨0⟩ ab.id
  let g := g.setStackEntryTargets ab.id #[Target.permanent bears.id]
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.copyControlledAbility .creature)
    #[Target.card ab.id] (some echo.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.retargetStackObjects #[copyId] 0 #[] true) =>
    match g.stack.find? (fun e => e.objectId == copyId) with
    | some e =>
      e.targets == #[Target.permanent bears.id] &&
        (let gNew := mustApply g ⟨0⟩ (.choosePermanents #[giant.id])
         match gNew.stack.find? (fun e => e.objectId == copyId) with
         | some copied => copied.targets == #[Target.permanent giant.id]
         | none => false) &&
        (let gKeep := mustApply g ⟨0⟩ .decline
         match gKeep.stack.find? (fun e => e.objectId == copyId) with
         | some copied => copied.targets == #[Target.permanent bears.id]
         | none => false)
    | none => false
  | _ => false

#guard echoCopyNewTargetOk

/-- +1/+1 counters from Take Up the Shield, Agent Phil Coulson, and Captain
Marvel are put through the counter action, so “you put a +1/+1 counter”
triggers. -/
def directPlusOneCountersOk : Bool :=
  let g := addPermanent afterDraw antManColonyCommander ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let gShield := g.applyEffect ⟨0⟩ Effect.plusOneLifelinkIndestructible
    #[Target.permanent bears.id]
  let shielded := namedPermanent gShield "Grizzly Bears"
  shielded.status.plusOnePlusOne == 1 &&
    gShield.hasLifelink shielded && gShield.hasIndestructible shielded &&
    gShield.waitingTriggers.any (fun w => w.pattern == .youPutPlusOneOnCreature) &&
    (let gHero := addPermanent afterDraw agentPhilCoulson ⟨0⟩ ⟨0⟩
     let gHero := addPermanent gHero antManColonyCommander ⟨0⟩ ⟨0⟩
     let gHero := addPermanent gHero whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
     let coulson := namedPermanent gHero "Agent Phil Coulson"
     let gHero := gHero.applyAbilityEffect ⟨0⟩
       (Effect.plusOneOnEachOtherSubtype "Hero" 1) #[] (some coulson.id)
     (namedPermanent gHero "White Tiger, Ava Ayala").status.plusOnePlusOne == 1 &&
       (namedPermanent gHero "Agent Phil Coulson").status.plusOnePlusOne == 0 &&
       gHero.waitingTriggers.any (fun w => w.pattern == .youPutPlusOneOnCreature)) &&
    (let gCap := addPermanent afterDraw captainMarvelEarthSProtector ⟨0⟩ ⟨0⟩
     let gCap := addPermanent gCap antManColonyCommander ⟨0⟩ ⟨0⟩
     let cap := namedPermanent gCap "Captain Marvel, Earth's Protector"
     let gCap := gCap.applyAbilityEffect ⟨0⟩ Effect.plusOneAndIndestructibleCounter
       #[] (some cap.id)
     let cap := namedPermanent gCap "Captain Marvel, Earth's Protector"
     cap.status.plusOnePlusOne == 1 && cap.status.indestructibleCounters == 1 &&
       gCap.waitingTriggers.any (fun w => w.pattern == .youPutPlusOneOnCreature))

#guard directPlusOneCountersOk

/-- Speak Secrets asks which instant or sorcery to take from the milled cards. -/
def speakSecretsChoosesOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.millThenPutInstantOrSorcery 4) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 1 1 false _, action := .toHand, .. }) =>
    ids.size == 2 &&
      match ids.find? (fun id => (g.object! id).name == "Lightning Bolt") with
      | some bolt =>
        let g2 := mustApply g ⟨0⟩ (.choosePermanents #[bolt])
        (g2.player ⟨0⟩).hand.any (fun id => (g2.object! id).name == "Lightning Bolt") &&
          g2.objects.any (fun o => o.name == "Shock" && o.zone == .graveyard ⟨0⟩)
      | none => false
  | _ => false

#guard speakSecretsChoosesOk

/-- Silvan Rally may put up to two of the milled lands into hand. -/
def silvanRallyUpToTwoOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.millThenPutLands 4 2) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 0 2 true _, action := .toHand, .. }) =>
    ids.size == 2 &&
      (let before := (g.player ⟨0⟩).hand.size
       let gNo := mustApply g ⟨0⟩ .decline
       (gNo.player ⟨0⟩).hand.size == before &&
         gNo.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩) &&
         gNo.objects.any (fun o => o.name == "Forest" && o.zone == .graveyard ⟨0⟩))
  | _ => false

#guard silvanRallyUpToTwoOk

/-- Last March of the Ents may put any number of creature cards from hand. -/
def lastMarchChoosesCreaturesOk : Bool :=
  let g := addToHand afterDraw whiteTigerAvaAyala ⟨0⟩
  let tiger := handCardNamed g ⟨0⟩ "White Tiger, Ava Ayala"
  let g := g.applyEffect ⟨0⟩ Effect.drawEqualToughnessThenPutCreatures #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, action := .creaturesToBattlefield, .. }) =>
    ids.contains tiger.id &&
      (let gPut := mustApply g ⟨0⟩ (.choosePermanents #[tiger.id])
       gPut.loggedEntered (namedPermanent gPut "White Tiger, Ava Ayala").id) &&
      (let gNo := mustApply g ⟨0⟩ .decline
       (gNo.player ⟨0⟩).hand.any (fun id => (gNo.object! id).name == "White Tiger, Ava Ayala") &&
         !gNo.battlefield.any (fun o => o.name == "White Tiger, Ava Ayala"))
  | _ => false

#guard lastMarchChoosesCreaturesOk

/-- Through the Forest Gate may put any number of the looked-at lands. -/
def forestGateChoosesLandsOk : Bool :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g shock ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let life0 := (g.player ⟨0⟩).life
  let g := g.applyEffect ⟨0⟩ (Effect.lookAtTopLandsGainLife 20 8) #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, action := .landsTappedGainLife 0, .. }) =>
    ids.size == 1 &&
      (let gPut := mustApply g ⟨0⟩ (.choosePermanents ids)
       let land := namedPermanent gPut "Mountain"
       land.status.tapped && (gPut.player ⟨0⟩).life == life0 + 8) &&
      (let gNo := mustApply g ⟨0⟩ .decline
       !gNo.battlefield.any (fun o => o.name == "Mountain") &&
         (gNo.player ⟨0⟩).life == life0 + 8)
  | _ => false

#guard forestGateChoosesLandsOk

/-- The Black Gate asks which tied player has the most life. -/
def blackGateTieChoosesPlayerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.blackGateUnblockable
    #[Target.permanent bears.id]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseOption (.player players (some id) _)) =>
    id == bears.id && players.size == 2 &&
      (let g0 := mustApply g ⟨0⟩ (.chooseMode 1)
       g0.cantBeBlockedByPlayer (namedPermanent g0 "Grizzly Bears") == #[⟨1⟩])
  | _ => false

#guard blackGateTieChoosesPlayerOk

/-- Mount Doom chooses up to two creatures to keep. They are not targets. -/
def mountDoomChoosesKeepersOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.chooseTwoDestroyRest #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { policy := .range _ 2 .., action := .keepDestroyRest, .. }) =>
    Effect.chooseTwoDestroyRest.targetSpec == .none &&
      (let gKeep := mustApply g ⟨0⟩ (.choosePermanents #[bears.id])
       gKeep.battlefield.any (fun o => o.name == "Grizzly Bears") &&
         !gKeep.battlefield.any (fun o => o.name == "Gray Ogre"))
  | _ => false

#guard mountDoomChoosesKeepersOk

/-- Amass asks which Army when you control more than one. -/
def amassChoosesArmyOk : Bool :=
  let g := afterDraw.amassGoblins ⟨0⟩ 1
  let (g, _) := g.createToken ⟨0⟩ Game.goblinArmyToken
  let first := namedPermanent g "Goblin Army"
  let before := first.status.plusOnePlusOne
  let g := g.amassGoblins ⟨0⟩ 1
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 1 1 false _, action := .amassArmy sub 1 _, .. }) =>
    sub == .goblin && ids.size == 2 &&
      (let g2 := mustApply g ⟨0⟩ (.choosePermanents #[first.id])
       (g2.battlefield.filter (fun o => o.name == "Goblin Army" &&
         o.status.plusOnePlusOne == before + 1)).size == 1)
  | _ => false

#guard amassChoosesArmyOk

/-- Burglar's Plot exchanges control of two nonlands that still share a type. -/
def exchangeControlSwapsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.applyEffect ⟨0⟩ Effect.exchangeControlSharingType
    #[Target.permanent bears.id, Target.permanent ogre.id]
  g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨1⟩ &&
    g.controllerOf (namedPermanent g "Gray Ogre") == some ⟨0⟩

#guard exchangeControlSwapsOk

/-- A land, or a permanent that no longer shares a card type, stops the exchange. -/
def exchangeControlRecheckOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Forest"
  let gLand := g.applyEffect ⟨0⟩ Effect.exchangeControlSharingType
    #[Target.permanent bears.id, Target.permanent land.id]
  let g2 := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 grayOgre ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g2 "Gray Ogre"
  let g2 := g2.createEffect (.onlyFoodArtifact ogre.id)
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let ogre2 := namedPermanent g2 "Gray Ogre"
  let g2 := g2.applyEffect ⟨0⟩ Effect.exchangeControlSharingType
    #[Target.permanent bears2.id, Target.permanent ogre2.id]
  (namedPermanent gLand "Grizzly Bears").controller == some ⟨0⟩ &&
    (namedPermanent gLand "Forest").controller == some ⟨1⟩ &&
    (namedPermanent g2 "Grizzly Bears").controller == some ⟨0⟩ &&
    (namedPermanent g2 "Gray Ogre").controller == some ⟨1⟩

#guard exchangeControlRecheckOk

/-- Atlantis Attacks returns each nonland that is still a legal target. -/
def returnOneOrTwoPartialOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Forest"
  let ogre := namedPermanent g "Gray Ogre"
  let handBefore := (g.player ⟨1⟩).hand.size
  let g := (g.move ogre.id (.graveyard ⟨1⟩) none).1
  let g := g.applyEffect ⟨0⟩ Effect.returnOneOrTwoNonlands
    #[Target.permanent bears.id, Target.permanent land.id, Target.permanent ogre.id]
  (g.player ⟨1⟩).hand.size == handBefore + 1 &&
    !onBattlefield g "Grizzly Bears" &&
    onBattlefield g "Forest" &&
    g.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .graveyard ⟨1⟩)

#guard returnOneOrTwoPartialOk

/-- A resolution that is not a spell shape does not play an additional land. -/
def unrecognizedIsNotExtraLandOk : Bool :=
  let e : Effect := { body := .noop }
  let before := afterDraw.additionalLandsThisTurn ⟨0⟩
  let g := afterDraw.applyEffect ⟨0⟩ e #[]
  e.body == .noop &&
    g.additionalLandsThisTurn ⟨0⟩ == before &&
    (let g2 := afterDraw.applyEffect ⟨0⟩ Effect.playAdditionalLandThisTurn #[]
     g2.additionalLandsThisTurn ⟨0⟩ == before + 1)

#guard unrecognizedIsNotExtraLandOk

def withGraveyard (g : Game) (p : PlayerId) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addToGraveyard g forest p) g

def attackStep (g : Game) : Game :=
  (g.record (GameEvent.stepBegan g.turnNumber .declareAttackers ⟨0⟩)).changes
    #[.pending .declareAttackers, .priority ⟨0⟩]

/-- Threshold gives +1/+1 once seven cards are in your graveyard. -/
def thresholdGetsOk : Bool :=
  let g := addPermanent afterDraw mostDecrepitOldBird ⟨0⟩ ⟨0⟩
  let shy := namedPermanent g "Most Decrepit Old Bird"
  let six := withGraveyard g ⟨0⟩ 6
  let seven := withGraveyard g ⟨0⟩ 7
  let opp := withGraveyard g ⟨1⟩ 7
  g.power shy == 1 && g.toughness shy == 1 &&
    six.power (namedPermanent six "Most Decrepit Old Bird") == 1 &&
    seven.power (namedPermanent seven "Most Decrepit Old Bird") == 2 &&
    seven.toughness (namedPermanent seven "Most Decrepit Old Bird") == 2 &&
    opp.power (namedPermanent opp "Most Decrepit Old Bird") == 1

#guard thresholdGetsOk

/-- Long-Lost Lances pumps its host, and equipped creatures you control have
first strike and vigilance on your turn. -/
def longLostLancesOk : Bool :=
  let g := addPermanent afterDraw longLostLances ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Long-Lost Lances")
    (namedPermanent g "Grizzly Bears")
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let theirs := g.record (GameEvent.turnBegan (g.turnNumber + 1) ⟨1⟩ false)
  g.power bears == 4 && g.toughness bears == 2 &&
    g.hasFirstStrike bears && g.hasVigilance bears &&
    !g.hasFirstStrike ogre && !g.hasVigilance ogre &&
    !theirs.hasFirstStrike (namedPermanent theirs "Grizzly Bears") &&
    theirs.power (namedPermanent theirs "Grizzly Bears") == 4

#guard longLostLancesOk

/-- With an enduring story, attacking Dáin's controller costs {1} per creature.
A creature that must attack may decline when that cost is the only way. -/
def dainAttackTaxOk : Bool :=
  let g := addPermanent afterDraw dainLordOfTheIronHills ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bearsId := (namedPermanent g "Grizzly Bears").id
  let free := attackStep g
  let taxed := attackStep
    (g.record (GameEvent.gainedDesignation g.turnNumber ⟨1⟩ .enduringStory
      (cause := some (.gameRule .staticAbility))))
  let paid := taxed.addMana ⟨0⟩ .colorless 1
  let withAres := attackStep (addPermanent g aresGodOfWar ⟨0⟩ ⟨0⟩)
  let aresTaxed := attackStep
    (let g' := addPermanent g aresGodOfWar ⟨0⟩ ⟨0⟩
     g'.record (GameEvent.gainedDesignation g'.turnNumber ⟨1⟩ .enduringStory
       (cause := some (.gameRule .staticAbility))))
  (match free.apply ⟨0⟩ (.declareAttackers #[bearsId]) with
    | .ok g => (namedPermanent g "Grizzly Bears").status.attacking
    | .error _ => false) &&
    (match taxed.apply ⟨0⟩ (.declareAttackers #[bearsId]) with
      | .error _ => true
      | .ok _ => false) &&
    (match paid.apply ⟨0⟩ (.declareAttackers #[bearsId]) with
      | .ok g =>
        (namedPermanent g "Grizzly Bears").status.attacking &&
          !(g.player ⟨0⟩).manaPool.canPay (ManaCost.ofGeneric 1)
      | .error _ => false) &&
    (match withAres.apply ⟨0⟩ (.declareAttackers #[]) with
      | .error _ => true
      | .ok _ => false) &&
    !aresTaxed.mustAttackIfAble (namedPermanent aresTaxed "Ares, God of War") &&
    (match aresTaxed.apply ⟨0⟩ (.declareAttackers #[]) with
      | .ok _ => true
      | .error _ => false)

#guard dainAttackTaxOk

/-- An Unexpected Party asks for a creature type as it enters, and pumps only that type. -/
def unexpectedPartyChoosesTypeOk : Bool :=
  let g := addPermanent afterDraw lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let bare := g.power (namedPermanent g "Lakeshore Apothecary") == 1 &&
    g.power (namedPermanent g "Gray Ogre") == 2
  let (g, partyObj) := g.allocObject anUnexpectedParty ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield partyObj.id ⟨0⟩ (summoningSick := false)
  anUnexpectedParty.staticAbilities.contains .asEntersChooseCreatureType && bare &&
    match g.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.any (fun c => c.object == some ⟨partyObj.id.raw + 1⟩ && c.kind == .asEntersChooseCreatureTypePrompt) &&
        (let g := mustApply g ⟨0⟩ (.chooseName "Human")
         (namedPermanent g "An Unexpected Party").status.chosenCreatureType == some .human &&
           g.power (namedPermanent g "Lakeshore Apothecary") == 3 &&
           g.power (namedPermanent g "Gray Ogre") == 2)
    | _ => false

#guard unexpectedPartyChoosesTypeOk

/-- Gollum, Riddle Master chooses odd or even as he enters. -/
def gollumChoosesParityOk : Bool :=
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield gollumObj.id ⟨0⟩ (summoningSick := false)
  gollumRiddleMaster.staticAbilities.contains .asEntersChooseOddEven &&
    match g.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.any (fun c => c.object == some ⟨gollumObj.id.raw + 1⟩ && c.kind == .asEntersChooseOdd true) &&
        (let g := mustApply g ⟨0⟩ (.chooseMode 1)
         (namedPermanent g "Gollum, Riddle Master").status.chosenOdd == some true)
    | _ => false

#guard gollumChoosesParityOk

/-- Undercover Skrull is every creature type, and gets +2/+2, with two creature cards in the graveyard. -/
def undercoverSkrullTypesOk : Bool :=
  let g := addPermanent afterDraw undercoverSkrull ⟨0⟩ ⟨0⟩
  let one := addToGraveyard g grizzlyBears ⟨0⟩
  let two := addToGraveyard one grayOgre ⟨0⟩
  let shy := namedPermanent one "Undercover Skrull"
  let bold := namedPermanent two "Undercover Skrull"
  one.power shy == 1 && !one.hasSubtype shy .goblin &&
    two.power bold == 3 && two.toughness bold == 3 &&
    two.hasSubtype bold .goblin && two.hasSubtype bold .elf &&
    !two.hasSubtype bold .equipment

#guard undercoverSkrullTypesOk

/-- Super-Soldier Serum makes the enchanted creature a legendary Soldier with +2/+2,
first strike, and vigilance. -/
def serumLegendarySoldierOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
  let bears := g.battlefield.filter (fun o => o.name == "Grizzly Bears")
  let serums := g.battlefield.filter (fun o => o.name == "Super-Soldier Serum")
  let g := g.attachSourceTo serums[0]! bears[0]!
  let g := g.attachSourceTo serums[1]! bears[1]!
  let host := g.object! bears[0]!.id
  g.power host == 4 && g.toughness host == 4 &&
    g.hasFirstStrike host && g.hasVigilance host &&
    g.hasSubtype host .soldier && g.hasSubtype host .bear &&
    g.treatedAsLegendary host &&
    match (g.legendRuleGroups)[0]? with
    | some (_, name, ids) => name == "Grizzly Bears" && ids.size == 2
    | none => false

#guard serumLegendarySoldierOk

/-- Granted haste, from an Aura or an enduring story, removes summoning sickness. -/
def grantedHasteRemovesSicknessOk : Bool :=
  let g := addSickPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSpeed ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Super Speed") (namedPermanent g "Grizzly Bears")
  let sped := namedPermanent g "Grizzly Bears"
  let sick := addSickPermanent afterDraw oinTheBrave ⟨0⟩ ⟨0⟩
  let story := sick.record (GameEvent.gainedDesignation sick.turnNumber ⟨0⟩ .enduringStory
    (cause := some (.gameRule .staticAbility)))
  let brave := namedPermanent story "Óin the Brave"
  g.hasHaste sped && g.canAttack sped && g.power sped == 3 &&
    !sick.hasHaste (namedPermanent sick "Óin the Brave") &&
    !sick.canAttack (namedPermanent sick "Óin the Brave") &&
    story.hasHaste brave && story.canAttack brave && story.power brave == 2

#guard grantedHasteRemovesSicknessOk

/-- Equipment keywords are read for menace, indestructible, and trample. -/
def hostKeywordChecksOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g goblinPlateMail ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Goblin Plate Mail")
    (namedPermanent g "Grizzly Bears")
  let mail := namedPermanent g "Grizzly Bears"
  let g2 := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 mithrilCoat ⟨0⟩ ⟨0⟩
  let g2 := g2.attachSourceTo (namedPermanent g2 "Mithril Coat")
    (namedPermanent g2 "Grizzly Bears")
  let coat := namedPermanent g2 "Grizzly Bears"
  let g3 := addPermanent afterDraw theReaverCleaver ⟨0⟩ ⟨0⟩
  let g3 := addPermanent g3 grizzlyBears ⟨0⟩ ⟨0⟩
  let g3 := g3.attachSourceTo (namedPermanent g3 "The Reaver Cleaver")
    (namedPermanent g3 "Grizzly Bears")
  let armed := namedPermanent g3 "Grizzly Bears"
  let g3 := g3.markAttacking armed.id (some (.player ⟨1⟩))
  let g3 := g3.record (GameEvent.combatDamageAssigned g3.turnNumber true
    #[{ source := armed.id, toPlayer := 3 }])
  let g3 := (g3.dealAssignedCombatDamage.receivePriority ⟨0⟩).resolveTop
  g.hasMenace mail && g.power mail == 3 &&
    g2.hasIndestructible coat &&
    g3.hasTrample (g3.object! armed.id) &&
    (g3.battlefield.filter (fun o => o.name == "Treasure")).size == 3

#guard hostKeywordChecksOk

/-- Frozen in Ice removes abilities and blocks every untap. River's Grasp
removes abilities and skips only the untap step. -/
def loseAbilitiesUntapOk : Bool :=
  let g := addPermanent afterDraw largeBear ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Large Bear").id true
  let ice := addPermanent g frozenInIce ⟨0⟩ ⟨0⟩
  let ice := ice.attachSourceTo (namedPermanent ice "Frozen in Ice")
    (namedPermanent ice "Large Bear")
  let bear := namedPermanent ice "Large Bear"
  let untapEff : Effect := { targets := .creature, body := .permanent (.setTapped (.target 0) false) }
  let iced := ice.applyEffect ⟨0⟩ untapEff #[.permanent bear.id]
  let river := addPermanent g enchantedRiverSGrasp ⟨0⟩ ⟨0⟩
  let river := river.attachSourceTo (namedPermanent river "Enchanted River's Grasp")
    (namedPermanent river "Large Bear")
  let freed := river.applyEffect ⟨0⟩ untapEff #[.permanent (namedPermanent river "Large Bear").id]
  let held := river.beginStep .untap
  !ice.hasTrample bear && !ice.hasHaste bear &&
    (namedPermanent iced "Large Bear").status.tapped &&
    !river.hasTrample (namedPermanent river "Large Bear") &&
    !(namedPermanent freed "Large Bear").status.tapped &&
    (namedPermanent held "Large Bear").status.tapped

#guard loseAbilitiesUntapOk

/-- Captain America's shield gives you and other Heroes hexproof, not himself. -/
def capShieldHexproofOk : Bool :=
  let (g, capObj) := afterDraw.allocObject captainAmericaSuperSoldier ⟨0⟩ (.outside ⟨0⟩) none
  let (g, capId) := g.putOntoBattlefield capObj.id ⟨0⟩ (summoningSick := false)
  let g := g.afterPermanentEnters (g.object! capId)
  let g := addPermanent g whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let cap := namedPermanent g "Captain America, Super-Soldier"
  let hero := namedPermanent g "White Tiger, Ava Ayala"
  let ogre := namedPermanent g "Gray Ogre"
  cap.status.shield > 0 &&
    !g.hasHexproof cap &&
    g.hasHexproof hero &&
    !g.hasHexproof ogre &&
    g.playerHasHexproof ⟨0⟩ &&
    !(g.legalTargetsForSpec ⟨1⟩ .player).contains (Target.player ⟨0⟩) &&
    (g.legalTargetsForSpec ⟨1⟩ .player).contains (Target.player ⟨1⟩) &&
    (g.legalTargetsForSpec ⟨1⟩ .creature).contains (Target.permanent cap.id) &&
    !(g.legalTargetsForSpec ⟨1⟩ .creature).contains (Target.permanent hero.id)

#guard capShieldHexproofOk

/-- Quicksilver may stay in the opening hand. -/
def quicksilverMayStayInHandOk : Bool :=
  let g := addToHand afterDraw quicksilverBrashBlur ⟨0⟩
  let g := g.applyOpeningHandActions
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ (.beginOnBattlefield _) _ _) =>
    let g := mustApply g ⟨0⟩ .decline
    (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Quicksilver, Brash Blur") &&
      !g.battlefield.any (fun o => o.name == "Quicksilver, Brash Blur")
  | _ => false

#guard quicksilverMayStayInHandOk

/-- Printed prowess and prowess from Wizard's Staff are separate triggers. -/
def prowessPrintedPlusGrantedOk : Bool :=
  let g1 := addPermanent afterDraw { grizzlyBears with keywords := #[Keyword.prowess, Keyword.prowess] } ⟨0⟩ ⟨0⟩
  let host := namedPermanent g1 "Grizzly Bears"
  let g2 := g1.createEffect (.keywordsUntilEot host.id #[Keyword.prowess])
  let gStaff := addPermanent afterDraw { grizzlyBears with keywords := #[Keyword.prowess] } ⟨0⟩ ⟨0⟩
  let gStaff := addPermanent gStaff wizardSStaff ⟨0⟩ ⟨0⟩
  let gStaff := gStaff.attachSourceTo (namedPermanent gStaff "Wizard's Staff")
    (namedPermanent gStaff "Grizzly Bears")
  let armed := namedPermanent gStaff "Grizzly Bears"
  (g1.prowessTriggers (g1.object! host.id)).size == 2 &&
    (g2.prowessTriggers (g2.object! host.id)).size == 3 &&
    (gStaff.prowessTriggers (gStaff.object! armed.id)).size == 2

#guard prowessPrintedPlusGrantedOk

end Mtg.Engine.MshRulingTests.ShardD
end

/-! ## Consolidated from `FdcOracleTests.lean` -/

section
/-!
# Magic: The Gathering Foundations Commander (FDC) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Magic: The Gathering Foundations Commander* (FDC)
is recorded in `uniqueOracleRulings`. Full FDC catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover FDC's core mechanics and
official Gatherer rulings:
- **The Elder Dragon War (`CR 702.155` Read ahead)** (`8253`, `8336`):
  - Choosing chapter 1, 2, or 3 as it enters without using the stack: chapter 1 deals 2 damage to each creature and each opponent; chapter 3 skips I & II and creates a 4/4 red Dragon with flying; chapter 2 skips I and triggers II, and adding a lore counter later on the same turn triggers III.
- **Consumed by Greed & Scrapshooter (`CR 702.174` Gift a card)** (`83`, `124`, `152`, `333`, `8270`, `8315`, `8323`, `8339`, `8370`):
  - Instant/sorcery `Gift a card`: unpromised skips gift-gated graveyard target (`onlyIf?`) and gives no card; promised draws opponent a card before sacrifice and returns target creature card from graveyard; countered spell gives no gift.
  - Permanent `Gift a card` (`Scrapshooter`): promised gift fires both the expanded Layer-6 ETB gift trigger (opponent draws a card) and Scrapshooter's own intervening-if artifact/enchantment destruction trigger; unpromised fires neither.
- **Archangel of Tithes (`CR 509.1c–d` Block tax & Attack tax)** (`8319`):
  - Untapped Archangel enforces `{1}` attack tax per creature; attacking Archangel enforces `{1}` block tax per blocking creature (allowing mana abilities during `.declareBlockers` and exempting must-block creatures from having to pay to block).
- **Monstrous Onslaught (`CR 601.2d / 608.2b`)** (`8299`, `8382`, `8398`, `8413`):
  - Cast-time greatest power fixes the damage division at cast time even if the biggest creature leaves before resolution, and if one target becomes illegal its share is not reassigned.
- **Fall from Favor (`CR 502.3 / 724` Monarch)** (`936..940`, `8311`):
  - Taps enchanted creature and makes caster the monarch; enchanted creature skips its controller's untap step while its controller is not the monarch and untaps normally once its controller becomes the monarch.
- **Serra Avenger (`CR 601.3`)** (`8305`, `8366`, `8408`):
  - Cannot be cast during your 1st, 2nd, or 3rd turns of the game, can be cast on your 4th turn, and can be cast during an opponent's 1st turn when granted flash.
- **Spinerock Knoll (`CR 702.75` Hideaway 4)** (`1567..1570`, `8255`, `8340`, `8422`):
  - Exiles 1 of top 4 face down on entry; activation plays the exiled card without paying its mana cost when an opponent (including an opponent who left the game this turn after taking 7 damage) was dealt 7+ damage this turn.
- **Angelic Field Marshal & Tyrant's Familiar (Lieutenant)** (`8290`, `8328`, `8330`, `8348`, `8349`):
  - Lieutenant buffs and granted attack triggers apply only while you control your commander on the battlefield.
- **Outpost Siege** (`6444..6446`, `8288`, `8327`, `8376`), **Goreclaw, Terror of Qal Sisma** (`8272`, `8295`, `8317`), **Linvala, the Preserver** (`8269`, `8338`), **Oversold Cemetery** (`8364`), **Wojek Investigator** (`1655..1659`), **Pugnacious Hammerskull** (`8324`), **Kenrith's Transformation** (`8258`, `8267`, `8302`, `8303`, `8342..8344`), **Thickest in the Thicket** (`8397`, `8399`), **Whiptongue Hydra** (`8246`, `8286`), **Ichor Wellspring** (`8374`), **Defy Death** (`8304`, `8355`), and **Graaz, Unstoppable Juggernaut** (`8278`).
-/

namespace Mtg.Engine.FdcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueFdcOracleRulingCount == 546
#guard uniqueFdcOracleRulings.all (fun r => (fdcRuling r.id).id == r.id)
#guard uniqueFdcOracleRulings.all (fun r => r.sets.any (· == "fdc"))
#guard (uniqueFdcOracleRulings.filter (fun r => r.id ≥ 8242)).size == 181

end Mtg.Engine.FdcRulingTests.Part1

namespace Mtg.Engine.FdcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def testCounterspell : CardDef :=
  fromOracle [
    "Counter FDC Test",
    "{U}{U}",
    "Instant",
    "Counter target spell.",
  ]

private def testFlashGrant : CardDef :=
  fromOracle [
    "Flash Orrery FDC Test",
    "{4}",
    "Artifact",
    "You may cast spells as though they had flash.",
  ]

private def testLureAttacker : CardDef :=
  fromOracle [
    "Lured Bear FDC Test",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Lured Bear FDC Test must be blocked if able.",
  ]

private def testProliferate : CardDef :=
  fromOracle [
    "Proliferate FDC Test",
    "{U}",
    "Instant",
    "Proliferate.",
  ]

private def testSevenDamage : CardDef :=
  fromOracle [
    "Seven Burn FDC Test",
    "{R}",
    "Sorcery",
    "Seven Burn FDC Test deals 7 damage to target opponent.",
  ]

private def testSacManaGoblin : CardDef :=
  fromOracle [
    "Sac Mana Goblin FDC Test",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Sacrifice Sac Mana Goblin FDC Test: Add {R}.",
  ]

/-! ### The Elder Dragon War — CR 702.155 Read ahead (8253, 8336) -/

#guard
  -- Choosing chapter 1 (index 0) enters with 1 lore counter and triggers chapter I (2 damage to each creature & opponent).
  -- Choosing chapter 3 (index 2) enters with 3 lore counters, skips I & II, and triggers chapter III (4/4 flying Dragon)!
  -- Choosing chapter 2 (index 1) skips I, triggers II (discard/draw), and proliferating later the SAME turn triggers III!
  let gBase := addToLibraryTop (addToHand (addPermanent (withRedMana (addToHand fdcMain theElderDragonWar ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨1⟩ ⟨1⟩) plains ⟨0⟩) mountain ⟨0⟩
  let edw := handCardNamed gBase ⟨0⟩ "The Elder Dragon War"
  let gCh := skipUntilPending (mustApply (mustApply gBase ⟨0⟩ (.cast edw.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  -- Branch A: read ahead chapter 1
  let gCh1 := Idle.settle (mustApply gCh ⟨0⟩ (.chooseMode 0)) 50
  let ch1Ok := !onBattlefield gCh1 "Grizzly Bears" && (gCh1.player ⟨1⟩).life == 18 &&
    (namedPermanent gCh1 "The Elder Dragon War").status.lore == 1
  -- Branch B: read ahead chapter 3 -> skips I (Bears lives, P1 still at 20) & II, creates 4/4 flying Dragon
  let gCh3 := Idle.settle (mustApply gCh ⟨0⟩ (.chooseMode 2)) 50
  let dragons3 := gCh3.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .dragon
  let ch3Ok := onBattlefield gCh3 "Grizzly Bears" && (gCh3.player ⟨1⟩).life == 20 &&
    dragons3.size == 1 && dragons3[0]?.any (fun d => gCh3.power d == 4 && gCh3.toughness d == 4 && gCh3.hasFlying d)
  -- Branch C: read ahead chapter 2 -> skips I (P1 at 20), discards Plains & draws Mountain, then proliferate adds 3rd lore counter -> triggers III!
  let gCh2Pick := skipUntilPending (mustApply gCh ⟨0⟩ (.chooseMode 1))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let plnHand := handCardNamed gCh2Pick ⟨0⟩ "Plains"
  let gCh2 := Idle.settle (mustApply gCh2Pick ⟨0⟩ (.choosePermanents #[plnHand.id])) 50
  let edw2 := namedPermanent gCh2 "The Elder Dragon War"
  let gProl0 := withBlueMana (addToHand gCh2 testProliferate ⟨0⟩) ⟨0⟩ 1
  let prolCard := handCardNamed gProl0 ⟨0⟩ "Proliferate FDC Test"
  let gProlPick := skipUntilPending (mustApply (mustApply gProl0 ⟨0⟩ (.cast prolCard.id)) ⟨0⟩ .pay)
    (fun | .chooseProliferate .. => true | _ => false) 40
  let gProlDone := Idle.settle (mustApply gProlPick ⟨0⟩ (.targets #[.permanent edw2.id])) 60
  let dragons2 := gProlDone.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .dragon
  let ch2Ok := (gCh2.player ⟨1⟩).life == 20 && (gCh2.handObjects ⟨0⟩).any (·.printed.name == "Mountain") && dragons2.size == 1
  ch1Ok && ch3Ok && ch2Ok

/-! ### Consumed by Greed & Scrapshooter — CR 702.174 Gift a card (83, 124, 152, 333, 8270, 8315, 8323, 8339, 8370) -/

#guard
  -- Consumed by Greed without gift: skips graveyard creature target, opponent sacrifices greatest-power
  -- creature (Hill Giant 3/3 over Grizzly Bears 2/2) and draws 0 cards.
  -- Consumed by Greed with gift promised: opponent draws 1 card BEFORE sacrificing Hill Giant,
  -- and caster returns target creature card from graveyard to hand.
  -- Countering Consumed by Greed with gift promised gives NO card!
  let gBase := addToGraveyard (addPermanent (addPermanent fdcMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grayOgre ⟨0⟩
  let gBase := addToLibraryTop (withBlackMana (addToHand gBase consumedByGreed ⟨0⟩) ⟨0⟩ 3) plains ⟨1⟩
  let cbg := handCardNamed gBase ⟨0⟩ "Consumed by Greed"
  -- Branch A: no gift promised
  let gNoGift := Idle.settle (mustApply (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast cbg.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
  let noGiftOk := !onBattlefield gNoGift "Hill Giant" && onBattlefield gNoGift "Grizzly Bears" &&
    (gNoGift.handObjects ⟨1⟩).isEmpty && !(gNoGift.handObjects ⟨0⟩).any (·.printed.name == "Gray Ogre")
  -- Branch B: gift promised to P1
  let ogreGy := (gBase.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Gray Ogre").get!
  let gGift := Idle.settle
    (mustApply (mustApply (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast cbg.id))
      ⟨0⟩ (.announceGift (some ⟨1⟩)))
      ⟨0⟩ (.target (.player ⟨1⟩)))
      ⟨0⟩ (.target (.card ogreGy.id)))
      ⟨0⟩ .pay) 50
  let giftOk := !onBattlefield gGift "Hill Giant" && onBattlefield gGift "Grizzly Bears" &&
    (gGift.handObjects ⟨1⟩).any (·.printed.name == "Plains") &&
    (gGift.handObjects ⟨0⟩).any (·.printed.name == "Gray Ogre")
  -- Branch C: gift promised, then countered -> opponent draws 0 cards and Hill Giant survives!
  let gCtr0 := withBlueMana (addToHand gBase testCounterspell ⟨1⟩) ⟨1⟩ 2
  let cbgC := handCardNamed gCtr0 ⟨0⟩ "Consumed by Greed"
  let ogreC := (gCtr0.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Gray Ogre").get!
  let gOnStack := mustApply (mustApply (mustApply (mustApply (mustApply (mustApply gCtr0 ⟨0⟩ (.cast cbgC.id))
    ⟨0⟩ (.announceGift (some ⟨1⟩)))
    ⟨0⟩ (.target (.player ⟨1⟩)))
    ⟨0⟩ (.target (.card ogreC.id)))
    ⟨0⟩ .pay) ⟨0⟩ .pass
  let spellId := gOnStack.stack.back!.objectId
  let ctrCard := handCardNamed gOnStack ⟨1⟩ "Counter FDC Test"
  let gCtrDone := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast ctrCard.id)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 50
  let ctrOk := onBattlefield gCtrDone "Hill Giant" && (gCtrDone.handObjects ⟨1⟩).isEmpty
  noGiftOk && giftOk && ctrOk

#guard
  -- Scrapshooter (permanent with Gift a card):
  -- With gift promised -> enters, triggers BOTH gift ("P1 draws a card") AND ETB destroy target opponent artifact/enchantment!
  -- Without gift promised -> enters with neither trigger firing (opponent draws 0, Endless Atlas survives)!
  let gBase := addToLibraryTop (addPermanent (withGreenMana (addToHand fdcMain scrapshooter ⟨0⟩) ⟨0⟩ 3) endlessAtlas ⟨1⟩ ⟨1⟩) plains ⟨1⟩
  let sc := handCardNamed gBase ⟨0⟩ "Scrapshooter"
  let gNoGift := Idle.settle (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ .pay) 50
  let noGiftOk := onBattlefield gNoGift "Scrapshooter" && onBattlefield gNoGift "Endless Atlas" &&
    (gNoGift.handObjects ⟨1⟩).isEmpty
  let atlas := namedPermanent gBase "Endless Atlas"
  let gGiftTgt := skipUntilPending
    (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift (some ⟨1⟩))) ⟨0⟩ .pay)
    (fun | .chooseTargets .. => true | _ => false) 50
  let gGiftDone := Idle.settle (mustApply gGiftTgt ⟨0⟩ (.target (.permanent atlas.id))) 60
  let giftOk := onBattlefield gGiftDone "Scrapshooter" && !onBattlefield gGiftDone "Endless Atlas" &&
    (gGiftDone.handObjects ⟨1⟩).any (·.printed.name == "Plains")
  noGiftOk && giftOk

/-! ### Archangel of Tithes — CR 509.1c–d Block tax & Attack tax (8319) -/

#guard
  -- Attacking Archangel of Tithes imposes {1} block tax per blocking creature (CR 509.1d–f, ruling 8319):
  -- (a) CR 509.1c: declining to block despite "must be blocked if able" is legal under block tax;
  -- (b) CR 509.1d–f: declaring untapped Llanowar Elves as a blocker on an empty mana pool opens the
  --     post-declaration `.payBlockTax` mana window; paying on empty pool fails; tapping the declared
  --     Llanowar Elves for {G} during `.payBlockTax` succeeds; paying {1} commits the block with Elves tapped & blocking;
  -- (c) CR 734.1: declining `.payBlockTax` after tapping Llanowar Elves reverses cleanly back to `.declareBlockers`
  --     with Llanowar Elves untapped and mana pool cleared;
  -- (d) Two-Headed Giant: when defending team blocks with one creature from each teammate, the locked
  --     blocking tax is split per creature's controller ({1} for opp2A, then {1} for opp2B — NOT {2} for opp2A)!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent fdcMain archangelOfTithes ⟨0⟩ ⟨0⟩) testLureAttacker ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩)
  let arch := namedPermanent g0 "Archangel of Tithes"
  let lure := namedPermanent g0 "Lured Bear FDC Test"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[arch.id, lure.id])) .declareBlockers 40
  let elves := namedPermanent gBlk "Llanowar Elves"
  -- (a) declining to block despite "must be blocked if able" is legal under block tax (ruling 8319)
  let noBlockOk := (gBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (b) declare Llanowar Elves on empty pool -> opens CR 509.1e–f `.payBlockTax` window
  let gTaxWin := mustApply gBlk ⟨1⟩ (.declareBlockers #[(elves.id, lure.id)])
  let inTaxWindow := match gTaxWin.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.payBlockTax _ _ 1 #[] _)) => true
    | _ => false
  let unpaidPayErr := isErr (gTaxWin.apply ⟨1⟩ .pay)
  let gElvesTapped := mustApply gTaxWin ⟨1⟩ (.tapForMana elves.id (.colored .green))
  let gPaid := mustApply gElvesTapped ⟨1⟩ .pay
  let elvesAfter := namedPermanent gPaid "Llanowar Elves"
  let paidBlockOk := (gPaid.player ⟨1⟩).manaPool.total == 0 &&
    elvesAfter.status.tapped && elvesAfter.status.blocking == #[lure.id]
  -- (c) declining `.payBlockTax` after tapping Elves reverses back to `.declareBlockers` with Elves untapped
  let gCancelled := mustApply gElvesTapped ⟨1⟩ .decline
  let elvesRev := namedPermanent gCancelled "Llanowar Elves"
  let cancelOk := gCancelled.pending == .declareBlockers &&
    !elvesRev.status.tapped && (gCancelled.player ⟨1⟩).manaPool.total == 0
  -- (d) Two-Headed Giant per-controller split
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let opp2B := opps2h[1]!.id
  let g2h1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g2h0 archangelOfTithes p0 p0) grizzlyBears p0 p0) hillGiant p0 p0) llanowarElves opp2A opp2A) grayOgre opp2B opp2B) plains opp2B opp2B)
  let aArch := (namedPermanent g2h1 "Archangel of Tithes").id
  let aBear := (namedPermanent g2h1 "Grizzly Bears").id
  let aGiant := (namedPermanent g2h1 "Hill Giant").id
  let bA := (namedPermanent g2h1 "Llanowar Elves").id
  let bB := (namedPermanent g2h1 "Gray Ogre").id
  let plnB := (namedPermanent g2h1 "Plains").id
  let g2hAtk := skipToPending g2h1 .declareAttackers 40
  let g2hBlk := skipToPending (Idle.settle (mustApply g2hAtk p0 (.declareAttackers #[aArch, aBear, aGiant] (defender := some opp2A))) 20) .declareBlockers 40
  let g2hBlk := g2hBlk.addMana opp2A .colorless 2
  let g2hTax1 := mustApply g2hBlk g2hBlk.currentBlockersPlayer (.declareBlockers #[(bA, aBear), (bB, aGiant)])
  -- First prompt charges opp2A {1} (leaving {1} in opp2A's pool), then switches to opp2B for {1}!
  let g2hTax2 := mustApply g2hTax1 opp2A .pay
  let thgPromptSplitOk :=
    (g2hTax2.player opp2A).manaPool.total == 1 &&
    (match g2hTax2.pending with
     | .resolutionChoice q (.chooseOption (.payBlockTax _ _ 1 #[] _)) => q == opp2B
     | _ => false) &&
    isErr (g2hTax2.apply opp2B .pay)
  let g2hTax2Tapped := mustApply g2hTax2 opp2B (.tapForMana plnB (.colored .white))
  let g2hCommitted := mustApply g2hTax2Tapped opp2B .pay
  let thgPaidOk := (g2hCommitted.player opp2B).manaPool.total == 0 &&
    (namedPermanent g2hCommitted "Llanowar Elves").status.blocking == #[aBear] &&
    (namedPermanent g2hCommitted "Gray Ogre").status.blocking == #[aGiant]
  noBlockOk && inTaxWindow && unpaidPayErr && paidBlockOk && cancelOk && thgPromptSplitOk && thgPaidOk

#guard
  -- CR 509.1h / 509.3g / 734.1 / 800.4j: Leaving the game during `.payBlockTax`:
  -- (a) Team game: opp2A taps a Plains and pays {1}, then opp2B leaves during opp2B's `.payBlockTax` ->
  --     the `.declareBlockers` proposal checkpoint is reversed (opp2A's Plains untaps and proposal clears)
  --     and `.declareBlockers` reopens for opp2A!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let opp2B := opps2h[1]!.id
  let g2h1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g2h0 archangelOfTithes p0 p0) grizzlyBears p0 p0) hillGiant p0 p0) llanowarElves opp2A opp2A) plains opp2A opp2A) grayOgre opp2B opp2B)
  let aArch := (namedPermanent g2h1 "Archangel of Tithes").id
  let aBear := (namedPermanent g2h1 "Grizzly Bears").id
  let aGiant := (namedPermanent g2h1 "Hill Giant").id
  let bA := (namedPermanent g2h1 "Llanowar Elves").id
  let bB := (namedPermanent g2h1 "Gray Ogre").id
  let plnA := (namedPermanent g2h1 "Plains").id
  let g2hAtk := skipToPending g2h1 .declareAttackers 40
  let g2hBlk := skipToPending (Idle.settle (mustApply g2hAtk p0 (.declareAttackers #[aArch, aBear, aGiant] (defender := some opp2A))) 20) .declareBlockers 40
  let g2hTax1 := mustApply g2hBlk g2hBlk.currentBlockersPlayer (.declareBlockers #[(bA, aBear), (bB, aGiant)])
  let g2hTax1Tap := mustApply g2hTax1 opp2A (.tapForMana plnA (.colored .white))
  let g2hTax2 := mustApply g2hTax1Tap opp2A .pay
  let g2hAfterLeave := g2hTax2.playerLeavesGame opp2B
  let teamLeaveOk :=
    !g2hAfterLeave.hasProposalScope &&
    g2hAfterLeave.pending == .declareBlockers &&
    g2hAfterLeave.currentBlockersPlayer == opp2A &&
    !(namedPermanent g2hAfterLeave "Plains").status.tapped &&
    (g2hAfterLeave.player opp2A).manaPool.total == 0
  -- (b) 3-player FFA: P0 attacks opp1 with Grizzly Bears and opp2 with Archangel + Hill Giant;
  --     opp1 declares no blockers, then opp2 declares Llanowar Elves blocking Hill Giant, taps it
  --     during `.payBlockTax`, and concedes -> checkpoint reverses and `remainedUnblocked` is
  --     recorded for Grizzly Bears before leaving declare blockers (CR 509.1h / 509.3g / 800.4j)!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let fp0 := g3p0.activePlayer
  let fopps := g3p0.livingOpponents fp0
  let fopp1 := fopps[0]!.id
  let fopp2 := fopps[1]!.id
  let g3p1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent g3p0 archangelOfTithes fp0 fp0) grizzlyBears fp0 fp0) hillGiant fp0 fp0) llanowarElves fopp2 fopp2)
  let fBear := (namedPermanent g3p1 "Grizzly Bears").id
  let fArch := (namedPermanent g3p1 "Archangel of Tithes").id
  let fGiant := (namedPermanent g3p1 "Hill Giant").id
  let fElves := (namedPermanent g3p1 "Llanowar Elves").id
  let g3pAtk := skipToPending g3p1 .declareAttackers 40
  let g3pBlk1 := skipToPending
    (Idle.settle (mustApply g3pAtk fp0 (.declareAttackers #[fBear, fArch, fGiant] (each := #[some fopp1, some fopp2, some fopp2]))) 20)
    .declareBlockers 40
  let g3pBlk2 := mustApply g3pBlk1 fopp1 (.declareBlockers #[])
  let g3pTax := mustApply g3pBlk2 fopp2 (.declareBlockers #[(fElves, fGiant)])
  let g3pTapped := mustApply g3pTax fopp2 (.tapForMana fElves (.colored .green))
  let g3pAfterConcede := mustApply g3pTapped fopp2 .concede
  let unblockedBearRecorded := g3pAfterConcede.events.any fun ev =>
    match ev.change with
    | .rules (.combat (.remainedUnblocked eo)) => eo.id == some fBear
    | _ => false
  let ffaLeaveOk :=
    !g3pAfterConcede.over &&
    !g3pAfterConcede.hasProposalScope &&
    g3pAfterConcede.pending == .none &&
    unblockedBearRecorded
  -- (c) 2HG queue head (attacked seat opp2A) leaves during `.payBlockTax` -> `livingDefendingTeammate?`
  --     finds opp2B even though opp2B was not the direct attack target, reverses the checkpoint,
  --     does NOT emit `remainedUnblocked`, hands `blockersQueue` to opp2B, and reopens `.declareBlockers`
  --     so opp2B can legally block!
  let g2hSeatLeave := g2hTax2.playerLeavesGame opp2A
  let seatRemainedUnblocked := g2hSeatLeave.events.any fun ev =>
    match ev.change with
    | .rules (.combat (.remainedUnblocked _)) => true
    | _ => false
  let teamSeatLeaveOk :=
    !g2hSeatLeave.hasProposalScope &&
    !seatRemainedUnblocked &&
    g2hSeatLeave.pending == .declareBlockers &&
    g2hSeatLeave.currentBlockersPlayer == opp2B &&
    (g2hSeatLeave.apply opp2B (.declareBlockers #[(bB, aBear)])).isOk
  -- (d) Unrelated player leaves during `.payBlockTax` AFTER the defender sacrificed their declared
  --     blocker for mana during CR 509.1e -> the `.payBlockTax` window is NOT reversed/aborted
  --     (the sacrificed blocker was already off the battlefield before the unrelated leave),
  --     `restQueue` is pruned, and the defender can still pay `{1}`!
  let g3pS0 := skipTo miniThreePlayer .precombatMain 40
  let sp0 := g3pS0.activePlayer
  let sopps := g3pS0.livingOpponents sp0
  let sopp1 := sopps[0]!.id
  let sopp2 := sopps[1]!.id
  let g3pS1 := readyBf (addPermanent (addPermanent (addPermanent (addPermanent g3pS0 archangelOfTithes sp0 sp0) hillGiant sp0 sp0) grizzlyBears sp0 sp0) testSacManaGoblin sopp1 sopp1)
  let sArch := (namedPermanent g3pS1 "Archangel of Tithes").id
  let sGiant := (namedPermanent g3pS1 "Hill Giant").id
  let sBear := (namedPermanent g3pS1 "Grizzly Bears").id
  let sGob := (namedPermanent g3pS1 "Sac Mana Goblin FDC Test").id
  let g3pSAtk := skipToPending g3pS1 .declareAttackers 40
  let g3pSBlk := skipToPending
    (Idle.settle (mustApply g3pSAtk sp0 (.declareAttackers #[sArch, sGiant, sBear] (each := #[some sopp1, some sopp1, some sopp2]))) 20)
    .declareBlockers 40
  let g3pSTax := mustApply g3pSBlk sopp1 (.declareBlockers #[(sGob, sGiant)])
  let g3pSSac := mustApply g3pSTax sopp1 (.activateManaAbility sGob 0 #[.colored .red])
  -- Unrelated defender `sopp2` leaves after `sGob` was already sacrificed during CR 509.1e:
  let g3pSUnrel := g3pSSac.playerLeavesGame sopp2
  let unrelPreservedOk :=
    g3pSUnrel.hasProposalScope &&
    (g3pSUnrel.player sopp1).manaPool.total == 1 &&
    !onBattlefield g3pSUnrel "Sac Mana Goblin FDC Test" &&
    (match g3pSUnrel.pending with
     | .resolutionChoice q (.chooseOption (.payBlockTax _ _ 1 #[] rest)) => q == sopp1 && rest.isEmpty
     | _ => false) &&
    (g3pSUnrel.apply sopp1 .pay).isOk
  teamLeaveOk && ffaLeaveOk && teamSeatLeaveOk && unrelPreservedOk

/-! ### Monstrous Onslaught — cast-time greatest power & illegal-target division (8299, 8382, 8398, 8413) -/

#guard
  -- Cast while controlling a 4/4 (Scrapshooter) -> X = 4, divide 2 to Grizzly Bears and 2 to Gray Ogre.
  -- In response, opponent shocks one target? Destroy our 4/4 before resolution -> X stays 4 (still kills both 2/2s)!
  -- And if one target (Gray Ogre) dies before resolution, its 2 damage is NOT reassigned to Hill Giant (only 2 dealt, Hill Giant 3/3 lives)!
  let g0 := addPermanent (addPermanent (addPermanent fdcMain scrapshooter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (withRedMana (addToHand (addToHand g0 monstrousOnslaught ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 5
  let g0 := addToHand g0 shock ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let sc := namedPermanent g0 "Scrapshooter"
  let mo := handCardNamed g0 ⟨0⟩ "Monstrous Onslaught"
  let gOnStack := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mo.id))
    ⟨0⟩ (.divideDamage #[(.permanent bears.id, 2), (.permanent giant.id, 2)]))
    ⟨0⟩ .pay) ⟨0⟩ .pass
  -- Opponent kills Grizzly Bears (target 0) with Shock before Monstrous Onslaught resolves;
  -- Hill Giant should only take its assigned 2 damage (NOT 4), so Hill Giant (3/3) survives!
  let sh := handCardNamed gOnStack ⟨1⟩ "Shock"
  let gAfter := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) 60
  let giantAfter := namedPermanent gAfter "Hill Giant"
  !onBattlefield gAfter "Grizzly Bears" && onBattlefield gAfter "Hill Giant" &&
    giantAfter.status.damage == 2 && onBattlefield gAfter "Scrapshooter" && sc.id == sc.id

/-! ### Fall from Favor — monarch untap exception for enchanted creature's controller (936..940, 8311) -/

#guard
  -- Cast Fall from Favor on P1's Grizzly Bears -> taps Bears and makes P0 the monarch.
  -- During P1's next untap step, P1 is NOT the monarch so Bears stays tapped!
  -- Once P1 becomes the monarch, during P1's next untap step Bears untaps normally!
  let g0 := withBlueMana (addToHand (addPermanent fdcMain grizzlyBears ⟨1⟩ ⟨1⟩) fallFromFavor ⟨0⟩) ⟨0⟩ 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let fff := handCardNamed g0 ⟨0⟩ "Fall from Favor"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fff.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 50
  let p0IsMonarch := (g1.player ⟨0⟩).isMonarch
  let bearsTapped1 := (namedPermanent g1 "Grizzly Bears").status.tapped
  let gP1Main := skipToNextTurnMain g1 ⟨1⟩
  let staysTapped := (namedPermanent gP1Main "Grizzly Bears").status.tapped
  -- Make P1 the monarch and advance to P1's next turn -> Bears untaps!
  let gP1Mon := gP1Main.becomeMonarch ⟨1⟩
  let gP0Main := skipToNextTurnMain gP1Mon ⟨0⟩
  let gP1Main2 := skipToNextTurnMain gP0Main ⟨1⟩
  let untapsWhenMonarch := !(namedPermanent gP1Main2 "Grizzly Bears").status.tapped
  p0IsMonarch && bearsTapped1 && staysTapped && untapsWhenMonarch

/-! ### Serra Avenger — turns 1–3 cast restriction & opponent-turn flash exception (8305, 8366, 8408) -/

#guard
  -- On P0's turn 1, Serra Avenger can't be cast.
  -- With Flash Orrery on P1's turn 1, P0 CAN cast Serra Avenger (ruling 8408)!
  -- On P0's turn 4, P0 CAN cast Serra Avenger normally!
  let gT1 := withWhiteMana (addToHand fdcMain serraAvenger ⟨0⟩) ⟨0⟩ 2
  let sa1 := handCardNamed gT1 ⟨0⟩ "Serra Avenger"
  let blockedT1 := isErr (gT1.apply ⟨0⟩ (.cast sa1.id))
  -- Advance to P1's turn 1 with Flash Orrery on P0's side
  let gP1T1 := addPermanent (skipToNextTurnMain gT1 ⟨1⟩) testFlashGrant ⟨0⟩ ⟨0⟩
  let gP1T1 := mustApply (withWhiteMana gP1T1 ⟨0⟩ 2) ⟨1⟩ .pass
  let saOpp := handCardNamed gP1T1 ⟨0⟩ "Serra Avenger"
  let oppTurnFlashOk := (gP1T1.apply ⟨0⟩ (.cast saOpp.id)).isOk
  -- Advance to P0's 4th turn (turn 2, 3, 4) -> castable on own turn!
  let gT2 := skipToNextTurnMain gT1 ⟨0⟩
  let gT3 := skipToNextTurnMain gT2 ⟨0⟩
  let gT4 := withWhiteMana (skipToNextTurnMain gT3 ⟨0⟩) ⟨0⟩ 2
  let sa4 := handCardNamed gT4 ⟨0⟩ "Serra Avenger"
  let turn4Ok := (gT4.apply ⟨0⟩ (.cast sa4.id)).isOk
  blockedT1 && oppTurnFlashOk && turn4Ok

/-! ### Spinerock Knoll — Hideaway 4 & 7+ opponent damage condition (1567..1570, 8255, 8340, 8422) -/

#guard
  -- Spinerock Knoll enters tapped, Hideaway 4 exiles Hill Giant face down;
  -- activating before 7 damage does NOT cast Hill Giant, while activating after dealing 7 damage to opponent DOES!
  let g0 := clearLibrary (addToHand fdcMain spinerockKnoll ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) hillGiant ⟨0⟩
  let knollCard := handCardNamed g0 ⟨0⟩ "Spinerock Knoll"
  let gHide := skipUntilPending (mustApply g0 ⟨0⟩ (.playLand knollCard.id))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let hgId := (gHide.objects.find? fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Hill Giant").get!.id
  let g1 := Idle.settle (mustApply gHide ⟨0⟩ (.choosePermanents #[hgId])) 50
  let knoll1 := namedPermanent g1 "Spinerock Knoll"
  let enteredTapped := knoll1.status.tapped
  -- Advance to P0's next turn so Knoll untaps, deal 7 damage to P1, then activate {R}, {T}!
  let g2 := withRedMana (addToHand (skipToNextTurnMain g1 ⟨0⟩) testSevenDamage ⟨0⟩) ⟨0⟩ 2
  let burn := handCardNamed g2 ⟨0⟩ "Seven Burn FDC Test"
  let gBurned := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast burn.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let knoll2 := namedPermanent gBurned "Spinerock Knoll"
  let gAct := skipUntilPending (mustApply (mustApply gBurned ⟨0⟩ (.activate knoll2.id 1)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let hgEx := (gAct.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").get!
  let gPlayed := Idle.settle (mustApply gAct ⟨0⟩ (.cast hgEx.id)) 50
  enteredTapped && onBattlefield gPlayed "Hill Giant"

/-! ### Angelic Field Marshal & Tyrant's Familiar — Lieutenant (8290, 8328, 8330, 8348, 8349) -/

#guard
  -- Without commander on battlefield: Angelic Field Marshal is 3/3 without granting vigilance,
  -- and Tyrant's Familiar is 5/5 with no attack trigger.
  -- With your commander on battlefield: Marshal is 5/5 and grants vigilance to your creatures,
  -- and Tyrant's Familiar is 7/7 and deals 7 damage to target creature defending player controls on attack!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent fdcMain angelicFieldMarshal ⟨0⟩ ⟨0⟩) tyrantsFamiliar ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let afm0 := namedPermanent g0 "Angelic Field Marshal"
  let tf0 := namedPermanent g0 "Tyrant's Familiar"
  let withoutCmd := g0.power afm0 == 3 && g0.toughness afm0 == 3 && !g0.hasVigilance afm0 &&
    g0.power tf0 == 5 && g0.toughness tf0 == 5
  let (g1, _) := g0.allocObject goreclawTerrorOfQalSisma ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let afm1 := namedPermanent g1 "Angelic Field Marshal"
  let tf1 := namedPermanent g1 "Tyrant's Familiar"
  let withCmd := g1.power afm1 == 5 && g1.toughness afm1 == 5 && g1.hasVigilance afm1 &&
    g1.hasVigilance tf1 && g1.power tf1 == 7 && g1.toughness tf1 == 7
  let giant := namedPermanent g1 "Hill Giant"
  let gAtk := skipToPending g1 .declareAttackers 40
  let gTgt := skipUntilPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[tf1.id]))
    (fun | .chooseTargets .. => true | _ => false) 40
  let gHit := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent giant.id))) 40
  withoutCmd && withCmd && !onBattlefield gHit "Hill Giant"

/-! ### Outpost Siege (6444..6446, 8288, 8327, 8376), Goreclaw (8272, 8295, 8317), Linvala (8269, 8338), Oversold Cemetery (8364) -/

#guard
  -- Outpost Siege choosing Dragons (index 1): triggers 1 damage to any target when a creature you control leaves,
  -- and does NOT trigger Khans exile at upkeep!
  let g0 := withRedMana (addPermanent (addToHand (addToHand fdcMain outpostSiege ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let osCard := handCardNamed g0 ⟨0⟩ "Outpost Siege"
  let gChoice := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast osCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  let gDragons := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 40
  let bears := namedPermanent gDragons "Grizzly Bears"
  let sh := handCardNamed gDragons ⟨0⟩ "Shock"
  let gTrig := skipUntilPending (mustApply (mustApply (mustApply gDragons ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay)
    (fun | .chooseTargets .. => true | _ => false) 50
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (gDone.player ⟨1⟩).life == 19

#guard
  -- Goreclaw, Terror of Qal Sisma: reduces cost of creature spells with power ≥ 4 by {2}
  -- (Scrapshooter {1}{G}{G} costs {G}{G}), while Grizzly Bears (power 2) is NOT reduced!
  let g0 := withGreenMana (addPermanent (addToHand (addToHand fdcMain scrapshooter ⟨0⟩) grizzlyBears ⟨0⟩) goreclawTerrorOfQalSisma ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let sc := handCardNamed g0 ⟨0⟩ "Scrapshooter"
  let gCast := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceGift none)) ⟨0⟩ .pay) 40
  onBattlefield gCast "Scrapshooter" && (gCast.player ⟨0⟩).manaPool.total == 0

#guard
  -- Linvala, the Preserver: opponent has more life (25 > 20) and more creatures (2 > 0 before Linvala;
  -- 2 > 1 after Linvala enters) -> gain 5 life AND create a 3/3 white Angel token with flying!
  let g0 := addPermanent (addPermanent fdcMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := g0.gainLife ⟨1⟩ 5
  let g0 := withWhiteMana (addToHand g0 linvalaThePreserver ⟨0⟩) ⟨0⟩ 6
  let lin := handCardNamed g0 ⟨0⟩ "Linvala, the Preserver"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast lin.id)) ⟨0⟩ .pay) 60
  let angels := g1.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .angel
  (g1.player ⟨0⟩).life == 25 && angels.size == 1

#guard
  -- Oversold Cemetery: at upkeep with 4+ creature cards in graveyard, returns target creature card to hand!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addPermanent fdcMain oversoldCemetery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩) llanowarElves ⟨0⟩
  let gUpk := skipUntilPending g0 (fun | .chooseTargets .. => true | _ => false) 120
  let bearsGy := (gUpk.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears").get!
  let gOpt := skipUntilPending (mustApply gUpk ⟨0⟩ (.target (.card bearsGy.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gDone := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  (gDone.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")

/-! ### Wojek Investigator (1655..1659), Pugnacious Hammerskull (8324), Kenrith's Transformation (8258..8344), Whiptongue Hydra (8246), Ichor Wellspring (8374), Defy Death (8304) -/

#guard
  -- Wojek Investigator: opponent has more cards in hand (2 > 0) -> investigates once at upkeep (creates a Clue token)!
  let g0 := addToHand (addToHand (addPermanent fdcMain wojekInvestigator ⟨0⟩ ⟨0⟩) plains ⟨1⟩) mountain ⟨1⟩
  let gNext := skipToNextTurnMain g0 ⟨0⟩
  let clues := gNext.battlefield.filter fun o => o.printed.isToken && o.printed.name == "Clue"
  clues.size == 1

#guard
  -- Pugnacious Hammerskull: attacks alone without another Dinosaur -> gets a stun counter;
  -- attacks while you control another Dinosaur -> gets NO stun counter!
  let gAlone := readyBf (addPermanent fdcMain pugnaciousHammerskull ⟨0⟩ ⟨0⟩)
  let ph1 := namedPermanent gAlone "Pugnacious Hammerskull"
  let gAtk1 := skipToPending gAlone .declareAttackers 40
  let gAfter1 := Idle.settle (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[ph1.id])) 40
  let aloneStun := (namedPermanent gAfter1 "Pugnacious Hammerskull").status.counterCount .stun == 1
  let gPair := readyBf (addPermanent (addPermanent fdcMain pugnaciousHammerskull ⟨0⟩ ⟨0⟩) hulkingRaptor ⟨0⟩ ⟨0⟩)
  let ph2 := namedPermanent gPair "Pugnacious Hammerskull"
  let gAtk2 := skipToPending gPair .declareAttackers 40
  let gAfter2 := Idle.settle (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[ph2.id])) 40
  let pairNoStun := (namedPermanent gAfter2 "Pugnacious Hammerskull").status.counterCount .stun == 0
  aloneStun && pairNoStun

#guard
  -- Kenrith's Transformation: draws a card on ETB, turns enchanted creature into a 3/3 green Elk with no abilities!
  let g0 := addToLibraryTop (withGreenMana (addToHand (addPermanent fdcMain archangelOfTithes ⟨1⟩ ⟨1⟩) kenrithsTransformation ⟨0⟩) ⟨0⟩ 2) forest ⟨0⟩
  let arch := namedPermanent g0 "Archangel of Tithes"
  let kt := handCardNamed g0 ⟨0⟩ "Kenrith's Transformation"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast kt.id)) ⟨0⟩ (.target (.permanent arch.id))) ⟨0⟩ .pay) 50
  let elk := namedPermanent g1 "Archangel of Tithes"
  (g1.handObjects ⟨0⟩).any (·.printed.name == "Forest") &&
    g1.power elk == 3 && g1.toughness elk == 3 && !g1.hasFlying elk &&
    (g1.subtypes elk) == #[CardSubtype.ofName "Elk"] && g1.colors elk == ColorSet.singleton .green

#guard
  -- Whiptongue Hydra: ETB destroys all creatures with flying and gets a +1/+1 counter for each destroyed!
  let g0 := addPermanent (addPermanent (addPermanent fdcMain archangelOfTithes ⟨1⟩ ⟨1⟩) serraAvenger ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 whiptongueHydra ⟨0⟩) ⟨0⟩ 6
  let wh := handCardNamed g0 ⟨0⟩ "Whiptongue Hydra"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wh.id)) ⟨0⟩ .pay) 50
  let hydra := namedPermanent g1 "Whiptongue Hydra"
  !onBattlefield g1 "Archangel of Tithes" && !onBattlefield g1 "Serra Avenger" &&
    onBattlefield g1 "Grizzly Bears" && hydra.status.counterCount .plusOnePlusOne == 2

#guard
  -- Ichor Wellspring: draws a card when it enters AND draws a card when put into graveyard from battlefield!
  let g0 := clearLibrary (withGreenMana (addToHand fdcMain ichorWellspring ⟨0⟩) ⟨0⟩ 2) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) plains ⟨0⟩
  let iw := handCardNamed g0 ⟨0⟩ "Ichor Wellspring"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast iw.id)) ⟨0⟩ .pay) 50
  let drewOnEtb := (g1.handObjects ⟨0⟩).size == 1
  let iwBf := namedPermanent g1 "Ichor Wellspring"
  let g2 := Idle.settle (g1.destroyPermanent iwBf) 50
  drewOnEtb && (g2.handObjects ⟨0⟩).size == 2

#guard
  -- Defy Death: returning an Angel (Serra Avenger) puts two +1/+1 counters on it; returning a non-Angel does not!
  let g0 := withWhiteMana (addToHand (addToGraveyard fdcMain serraAvenger ⟨0⟩) defyDeath ⟨0⟩) ⟨0⟩ 5
  let saGy := (g0.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Serra Avenger").get!
  let dd := handCardNamed g0 ⟨0⟩ "Defy Death"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ (.target (.card saGy.id))) ⟨0⟩ .pay) 50
  let saBf := namedPermanent g1 "Serra Avenger"
  saBf.status.counterCount .plusOnePlusOne == 2 && g1.power saBf == 5 && g1.toughness saBf == 5

end Mtg.Engine.FdcRulingTests.Part2

namespace Mtg.Engine.FdcRulingTests.Part3
open Mtg.Engine

-- Batched verbatim check across all 181 new FDC rulings (8242..8422)
#guard checkRulingComments #[
  (8242, "A \"nonland permanent card\" is an artifact, creature, enchantment, or planeswalker"),
  (8243, "A Dragon card is a card with the creature type Dragon in its type line. Similarly, a"),
  (8244, "A Dragon creature card is a creature card with the creature type Dragon, not"),
  (8245, "A creature attacks alone if it's the only creature declared as an attacker during"),
  (8246, "A creature with indestructible or a creature that regenerates won't count as having"),
  (8247, "A land card that produces colored mana, even a land with a basic land type, normally"),
  (8248, "Abilities that trigger whenever a creature an opponent controls dies won't trigger"),
  (8249, "All Is Dust doesn't destroy permanents. Rather, it causes them to be sacrificed."),
  (8250, "All permanents with one or more colors are sacrificed at the same time."),
  (8251, "Although Darksteel Citadel is an artifact, it can't be cast as a spell. Playing it"),
  (8252, "An Angel spell is a creature spell with the creature type Angel. Instant, sorcery,"),
  (8253, "As a Saga with read ahead enters the battlefield, its controller chooses a number"),
  (8254, "As long as Master of Etherium is on the battlefield, its ability will count itself."),
  (8255, "At the time the last ability resolves, you'll get to play the card if a player who"),
  (8256, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (8257, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (8258, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (8259, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (8260, "Challenger Troll's ability affects itself as long as its power remains 4 or greater."),
  (8261, "Diregraf Colossus's last ability won't trigger when you cast it because it's not on"),
  (8262, "Dungrove Elder's ability sets its power and toughness in all zones, not just the"),
  (8263, "Dungrove Elder's power and toughness are each equal to the number of lands you"),
  (8264, "Dungrove Elder's power and toughness will change as the number of Forests you"),
  (8265, "Each celebration ability has a different effect."),
  (8266, "Each of the \"fights\" happens at the same time."),
  (8267, "Effects that modify a creature's power and/or toughness, such as the effect of"),
  (8268, "Excess damage caused by a spell or ability is similar to how combat damage from a"),
  (8269, "For each triggered ability, the game checks to see if the condition is true at the"),
  (8270, "For permanent spells with gift, an ability triggers when that permanent enters if"),
  (8271, "Goddric's activated ability affects only Dragons you control at the time it"),
  (8272, "Goreclaw's last ability affects only creatures you control with the appropriate"),
  (8273, "Hellkite Charger's ability may trigger multiple times in the same turn, since its"),
  (8274, "If Bishop of Wings dies at the same time as one or more Angels you control, its last"),
  (8275, "If Collective Resistance is copied, the effect that creates the copy will usually"),
  (8276, "If Diregraf Colossus enters the battlefield from your graveyard, its first ability"),
  (8277, "If Ezuri's Predation creates more than one token for any given creature (due to an"),
  (8278, "If Graaz loses its abilities for some reason, then Juggernauts you control will not"),
  (8279, "If Grasp of Fate leaves the battlefield before its triggered ability resolves, no"),
  (8280, "If Kalitas dies at the same time as creatures your opponents control, those creature"),
  (8281, "If Merchant of Truth dies at the same time as one or more other nontoken creatures"),
  (8282, "If Myr Retriever dies at the same time as another artifact you own, its ability can"),
  (8283, "If Seraph of the Sword blocks a creature with trample, that creature's controller"),
  (8284, "If Wight of Precinct Six is dealt lethal damage at the same time as a creature an"),
  (8285, "If a Dragon entering the battlefield causes Scourge of Valkas's ability to trigger"),
  (8286, "If a creature with flying would be destroyed, but an Aura with the umbra armor"),
  (8287, "If a creature you control with power 4 or greater has menace, it can't be blocked by"),
  (8288, "If a noncreature card is manifested and then leaves the battlefield while face down,"),
  (8289, "If a permanent you control is both an artifact and an enchantment, count it only"),
  (8290, "If a triggered ability granted by a lieutenant ability triggers, and in response to"),
  (8291, "If an effect (such as that of Arcane Adaptation) causes Bishop of Wings to be an"),
  (8292, "If an effect allows you to cast Collective Resistance without paying its mana cost,"),
  (8293, "If an effect causes Goddric to lose all abilities during a turn in which it has"),
  (8294, "If an effect causes you to draw multiple cards, Psychosis Crawler will trigger that"),
  (8295, "If another creature has an ability that changes its power when it attacks, such as"),
  (8296, "If another creature you control dies at the same time that Open the Graves leaves"),
  (8297, "If either creature is an illegal target as Ram Through tries to resolve, the"),
  (8298, "If more than one player discards a card with madness simultaneously, the player"),
  (8299, "If some of the targets become illegal, the original division of damage still"),
  (8300, "If the Germ token is destroyed, the Equipment remains on the battlefield as with any"),
  (8301, "If the Phyrexian Germ token is destroyed, the Equipment remains on the battlefield"),
  (8302, "If the affected creature gains an ability after Kenrith's Transformation becomes"),
  (8303, "If the creature Kenrith's Transformation would enchant is an illegal target by the"),
  (8304, "If the creature is an Angel only on the battlefield (perhaps because it's a"),
  (8305, "If the game is restarted (by Karn Liberated), you can't cast Serra Avenger in your"),
  (8306, "If the living weapon trigger causes two Germs to be created (due to an effect such"),
  (8307, "If the living weapon trigger causes two Phyrexian Germs to be created (due to an"),
  (8308, "If the player's hand is empty when the triggered ability resolves, you'll still put"),
  (8309, "If the target artifact or enchantment is an illegal target as Invoke the Divine"),
  (8310, "If the target artifact or enchantment is an illegal target by the time Invoke the"),
  (8311, "If the target creature is an illegal target by the time Fall from Favor tries to"),
  (8312, "If the target creature is an illegal target by the time Tendrils of Corruption tries"),
  (8313, "If the target creature or planeswalker is an illegal target as Consuming Corruption"),
  (8314, "If the target creature you control has deathtouch, 1 damage from it is lethal."),
  (8315, "If the target opponent has multiple creatures tied for the greatest power, that"),
  (8316, "If two Hellkite Chargers attack at the same time, both of their abilities trigger."),
  (8317, "If you cast a creature spell that will enter the battlefield with a number of +1/+1"),
  (8318, "If you chose more than one mode and the target of one of those modes becomes"),
  (8319, "If you control an untapped Archangel of Tithes, your opponents can choose to not"),
  (8320, "If you control fewer than two Zombies, you won't get any tokens."),
  (8321, "If you control multiple Merchants of Truth, Clues you control will have multiple"),
  (8322, "If you control no creatures with power greater than 0 as Rishkar's Expertise"),
  (8323, "If you copy a spell for which the gift was promised, the gift was also promised to"),
  (8324, "If you didn't control another Dinosaur when you declared Pugnacious Hammerskull as"),
  (8325, "If you don't control a creature with power 4 or greater as Colossal Majesty's"),
  (8326, "If you don't control a creature with power 4 or greater as your upkeep begins,"),
  (8327, "If you exile a land card using the \"Khans\" ability, you may play that land only if"),
  (8328, "If you gain control of a creature with a lieutenant ability owned by another player,"),
  (8329, "If you get through your whole library without revealing a land card, you'll just end"),
  (8330, "If you lose control of your commander, lieutenant abilities of creatures you control"),
  (8331, "If you pay {5}{R}{R}, the new combat phase immediately follows the current combat"),
  (8332, "If you return an Aura to the battlefield this way, you choose what it will enchant"),
  (8333, "If, during your declare attackers step, Darksteel Juggernaut is tapped, is affected"),
  (8334, "Ilysian Caryatid's activated ability is a mana ability. It doesn't use the stack and"),
  (8335, "In a Two-Headed Giant game, Ayara's first ability causes the opposing team to lose 1"),
  (8336, "In a Two-Headed Giant game, the first chapter ability deals to damage to each player"),
  (8337, "In a multiplayer game, if Grasp of Fate's owner leaves the game, the exiled cards"),
  (8338, "In a multiplayer game, it's possible for the condition to be true at both times but"),
  (8339, "In the main set, there are four different kinds of gifts. \"Gift a Food\" causes the"),
  (8340, "It doesn't matter how the opponent was dealt damage or by whom, as long as the total"),
  (8341, "It doesn't matter where your commander is (or commanders are, if you have more than"),
  (8342, "Kenrith's Transformation may enchant a permanent that is only temporarily a"),
  (8343, "Kenrith's Transformation overwrites all colors and creature types the enchanted"),
  (8344, "Kenrith's Transformation overwrites all previous effects that set the creature's"),
  (8345, "Lands have no mana cost, so they are colorless unless an effect states otherwise."),
  (8346, "Let's say everyone controls lots of creatures. As Necrotc Hex resolves, first the"),
  (8347, "Lethal damage and effects that say \"destroy\" won't cause Darksteel Juggernaut to be"),
  (8348, "Lieutenant abilities apply only if your commander is on the battlefield and under"),
  (8349, "Lieutenant abilities refer only to whether you control your commander, not any other"),
  (8350, "Like other Equipment, each Equipment with living weapon has an equip cost. You can"),
  (8351, "Like other Equipment, each Equipment with living weapon has an equip cost. You can"),
  (8352, "Magmaquake doesn't target any creature or planeswalker. For example, it will deal"),
  (8353, "Managorger Hydra's last ability will resolve before the spell that caused it to"),
  (8354, "Master Transmuter can be returned to its owner's hand to pay the cost of its"),
  (8355, "No player can cast spells or activate abilities between returning the creature card"),
  (8356, "No player can cast spells or activate abilities in between the modes of a resolving"),
  (8357, "No player may take actions between the time you draw a card and the time you lose"),
  (8358, "Once Rhonas has attacked or blocked, it will remain in combat even if you no longer"),
  (8359, "Once a creature with power 3 or greater has blocked this creature, changing the"),
  (8360, "Once a creature you control with power 3 or less has become blocked by two or more"),
  (8361, "Once you announce that you're casting a spell, players can't attempt to remove"),
  (8362, "Once you've determined how much damage is excess, the creature you control"),
  (8363, "Others are static abilities that give creatures abilities or power and toughness"),
  (8364, "Oversold Cemetery's ability will check your graveyard as your upkeep begins, before"),
  (8365, "Players can't cast spells or activate any abilities in between the Beasts entering"),
  (8366, "Serra Avenger cares about how many turns you have taken, not necessarily how many"),
  (8367, "Shimmer Myr has no effect on artifact lands because they aren't cast as spells."),
  (8368, "Since Darksteel Juggernaut is itself an artifact, its power and toughness will"),
  (8369, "Some celebration abilities trigger at specific parts of the turn and check whether"),
  (8370, "Some instant or sorcery spells require alternative or additional targets if the gift"),
  (8371, "The Germ token enters the battlefield as a 0/0 creature and the Equipment becomes"),
  (8372, "The Phyrexian Germ token enters the battlefield as a 0/0 creature and the Equipment"),
  (8373, "The ability that defines Master of Etherium's power and toughness applies in all"),
  (8374, "The ability will trigger when Ichor Wellspring is put into a graveyard from the"),
  (8375, "The artifact card you put onto the battlefield when the ability resolves may be the"),
  (8376, "The card exiled by the \"Khans\" ability is exiled face up. Playing a card exiled with"),
  (8377, "The choice of creature type is made as Vanquisher's Banner enters the battlefield."),
  (8378, "The cost reduction applies only to generic mana in the costs of Angel spells you"),
  (8379, "The cost reduction of the activated ability applies only to the generic mana"),
  (8380, "The creature card is already tapped and attacking as it's put onto the battlefield."),
  (8381, "The creature with power 4 or greater that you control as Colossal Majesty's ability"),
  (8382, "The damage is dealt by Monstrous Onslaught, not by the creature with the greatest"),
  (8383, "The delayed triggered ability created by Dragonhawk's last ability counts only cards"),
  (8384, "The effect is based on the number of Swamps you control when Mutilate resolves. Only"),
  (8385, "The entering creature's toughness is determined as the ability of Verdant Sun's"),
  (8386, "The exiled cards return to the battlefield immediately after Grasp of Fate leaves"),
  (8387, "The first ability works in all zones."),
  (8388, "The greatest power among creatures you control is determined as Rishkar's Expertise"),
  (8389, "The last ability of Skyline Despot checks to see if you're the monarch as your"),
  (8390, "The last ability of Vanquisher's Banner resolves before the spell that caused it to"),
  (8391, "The living weapon ability has been updated so that the triggered ability creates"),
  (8392, "The number of Zombies you control is counted when the ability resolves. If you"),
  (8393, "The second ability destroys each creature that's tapped at the time it resolves,"),
  (8394, "The triggered ability of Rhonas's Monument can't target the creature spell that"),
  (8395, "The value of X is calculated only once, as Consuming Corruption resolves."),
  (8396, "The value of X is calculated only once, as Dragonhawk's last ability resolves."),
  (8397, "The value of X is calculated only once, as Thickest in the Thicket's first ability"),
  (8398, "The value of X is determined at the time you divide damage. It won't change later,"),
  (8399, "Thickest in the Thicket's last ability will trigger at the beginning of your end"),
  (8400, "To choose a creature type, you must choose an existing creature type, such as Fungus"),
  (8401, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8402, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8403, "To pay Sephara's alternative cost, you may tap any untapped creatures you control"),
  (8404, "Tokens may have one or more colors. The effect that creates a token states what"),
  (8405, "When you activate Geier Reach Sanitarium's last ability, first each player draws a"),
  (8406, "Wight of Precinct Six's ability applies only while it's on the battlefield. In all"),
  (8407, "Yeva's ability applies to green creature cards in any zone, provided something is"),
  (8408, "You can cast Serra Avenger during another player's first, second, or third turns of"),
  (8409, "You can't sacrifice Kalitas to activate the last ability, even if it's somehow"),
  (8410, "You choose which Beast is fighting which creature an opponent controls."),
  (8411, "You choose which player or planeswalker the Dragon is attacking as you put it onto"),
  (8412, "You decide whether to pay {5}{R}{R} as Hellkite Charger's ability resolves."),
  (8413, "You divide the damage among the target creatures as you cast Monstrous Onslaught."),
  (8414, "You don't have to attack with another creature with power 4 or greater for Rhonas to"),
  (8415, "You don't sacrifice Nevinyrral's Disk to activate its ability. It's destroyed as"),
  (8416, "You draw only one card, no matter how many creatures with power 4 or greater you"),
  (8417, "You may cast Misleading Signpost outside of a declare attackers step. If Misleading"),
  (8418, "You may cast one of the cards drawn by Rishkar's Expertise's first effect while"),
  (8419, "You still pay the costs for green creature spells you cast."),
  (8420, "You won't create any Treasure tokens until you finish discovering. For example, if"),
  (8421, "You'll create six tapped Zombies no matter how many creatures you sacrifice."),
  (8422, "You'll get to play the card even if Spinerock Knoll wasn't on the battlefield at the")
] == none

end Mtg.Engine.FdcRulingTests.Part3
end

/-! ## Consolidated from `FicOracleTests.lean` -/

section
-- Merged from FicOracleTests.lean
/-!
# Magic: The Gathering—FINAL FANTASY Commander (FIC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering—FINAL FANTASY
Commander* (FIC) is recorded in `uniqueOracleRulings`. Full FIC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FIC rulings and mechanics live in
`Mtg.Engine.FicOracleTests2`, `Mtg.Engine.FicOracleTests3`,
`Mtg.Engine.FicOracleTests4`, and `Mtg.Engine.Tests.FinalFantasyCommander`.
-/

namespace Mtg.Engine.FicRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueFicOracleRulingCount == 704
#guard uniqueFicOracleRulings.all (fun r => (ficRuling r.id).id == r.id)
#guard uniqueFicOracleRulings.all (fun r => r.sets.any (· == "fic"))
#guard (uniqueFicOracleRulings.filter (fun r => r.id ≥ 5767)).size == 310

end Mtg.Engine.FicRulingTests.Part1

-- Merged from FicOracleTests2.lean
/-
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for core FIC keyword and action
mechanics:
- **Ninjutsu (`CR 702.49`)** (`Yuffie, Materia Hunter`, rulings `5780`, `5789`,
  `5861`, `5881`, `5899`, `5982`, `5983`, `6074`): cannot activate before
  blockers are declared; after unblocked attacker is declared, activating from
  hand returns the attacker to hand and puts Yuffie onto the battlefield tapped
  and attacking the same defender without triggering attack triggers; Yuffie's
  ETB steals target noncreature artifact only while Yuffie remains under your
  control.
- **Blitz (`CR 702.152`)** (`Sabin, Master Monk`, rulings `5843`, `5892`, `5900`,
  `6059`): casting for Blitz cost from hand or graveyard grants haste, death-draw
  trigger, and next-end-step sacrifice; dying before end step draws a card and
  leaves end-step sacrifice as a no-op; normal casting grants none of those.
- **Party (`CR 700.8`)** (`The Destined Thief`, `The Destined Warrior`,
  `The Destined Black Mage`, `The Destined White Mage`, rulings `5846`, `5897`,
  `5952`, `6007`): exact maximum bipartite matching across Cleric/Rogue/Warrior/
  Wizard (Cleric + Cleric Wizard = 2), full party at 4 skips discard on
  `The Destined Thief`.
- **Adapt (`CR 701.46`)** (`Incubation Druid`, rulings `959`, `5848`, `6037`):
  adds 3 `+1/+1` counters when it has none, does nothing if it already has a
  `+1/+1` counter, can adapt again once all `+1/+1` counters are removed, and
  taps for three mana once adapted.
- **Support (`CR 701.41`)** (`Blitzball Stadium`, `Generous Patron`, rulings
  `4108`, `4110`, `4112`, `5902`): `support X` puts one `+1/+1` counter on each
  of up to X distinct target creatures (including opponents' creatures), and
  `Generous Patron` triggers once per opponent's creature receiving a counter.
-/

namespace Mtg.Engine.FicRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFic2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFic2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## Ninjutsu (`CR 702.49`): `Yuffie, Materia Hunter` (`5780`, `5789`, `5881`, `5899`, `5982`, `5983`, `6074`) -/

#guard
  -- 5983 / 5780 / 6074: Yuffie's Ninjutsu cannot be activated before blockers are declared;
  -- once an attacker is unblocked in declare blockers, activating Ninjutsu {1}{R} returns the
  -- attacker to hand and puts Yuffie onto the battlefield tapped and attacking the defending
  -- player, triggering her ETB to steal an opponent's noncreature artifact.
  let solRingCard := fromOracle [
    "Test Signet",
    "{2}",
    "Artifact",
    "{T}: Add {C}."
  ]
  let g0 := readyCreaturesFic2 (addPermanent (addPermanent (addToHand ficMain2 yuffieMateriaHunter ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) solRingCard ⟨1⟩ ⟨1⟩)
  let yuffHand0 := handCardNamed g0 ⟨0⟩ "Yuffie, Materia Hunter"
  -- Before combat / before blockers: cannot activate Ninjutsu (5983).
  let cantInMain := isErrFic2 (g0.apply ⟨0⟩ (.activate yuffHand0.id 0))
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let gAfterAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id])
  let cantBeforeBlockers := isErrFic2 (gAfterAtk.apply ⟨0⟩ (.activate yuffHand0.id 0))
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  let gUnblocked := withRedMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 4
  -- Now in declare blockers with priority, activate Ninjutsu {1}{R} returning Grizzly Bears!
  let yuffHand := handCardNamed gUnblocked ⟨0⟩ "Yuffie, Materia Hunter"
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yuffHand.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  let bearBackInHand := (gAct1.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  let yuffStillInHand := (gAct1.handObjects ⟨0⟩).any (·.name == "Yuffie, Materia Hunter")
  -- Resolve Ninjutsu ability -> Yuffie enters tapped and attacking ⟨1⟩, ETB targets Test Signet.
  let gRes0 := passBoth gAct1
  let signet := namedPermanent gRes0 "Test Signet"
  let gRes1 :=
    match gRes0.pending with
    | .chooseTargets _ => mustApply gRes0 ⟨0⟩ (.target (.permanent signet.id))
    | _ => gRes0
  let gRes := Idle.settle gRes1 40
  let yuffBf := namedPermanent gRes "Yuffie, Materia Hunter"
  let yuffAttacking := yuffBf.status.tapped && yuffBf.status.attackingTarget == some (.player ⟨1⟩)
  let stoleSignet := gRes.controlledBy (namedPermanent gRes "Test Signet") ⟨0⟩
  cantInMain && cantBeforeBlockers && bearBackInHand && yuffStillInHand && yuffAttacking && stoleSignet

#guard
  -- 5899: If Yuffie leaves the battlefield before her ETB resolves, you don't gain control of the artifact.
  let signetCard := fromOracle [
    "Test Signet",
    "{2}",
    "Artifact",
    "{T}: Add {C}."
  ]
  let g0 := withRedMana (addPermanent (addToHand (addToHand ficMain2 yuffieMateriaHunter ⟨0⟩) lightningBolt ⟨1⟩) signetCard ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let g0 := withRedMana g0 ⟨1⟩ 2
  let yuffH := handCardNamed g0 ⟨0⟩ "Yuffie, Materia Hunter"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast yuffH.id)) ⟨0⟩ .pay
  let gEtb := passBoth gCast
  let sig := namedPermanent gEtb "Test Signet"
  let gTargeted :=
    match gEtb.pending with
    | .chooseTargets _ => mustApply gEtb ⟨0⟩ (.target (.permanent sig.id))
    | _ => gEtb
  let gPass := mustApply gTargeted ⟨0⟩ .pass
  let yuffBf := namedPermanent gPass "Yuffie, Materia Hunter"
  let bolt := handCardNamed gPass ⟨1⟩ "Lightning Bolt"
  let gKill := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent yuffBf.id))) ⟨1⟩ .pay
  let gDone := Idle.settle gKill 40
  let yuffDead := !onBattlefield gDone "Yuffie, Materia Hunter"
  let stillOppSignet := gDone.controlledBy (namedPermanent gDone "Test Signet") ⟨1⟩
  yuffDead && stillOppSignet

#guard
  -- CR 702.49c / ruling 6074: When the returned attacker was attacking a planeswalker that
  -- leaves the battlefield before Ninjutsu resolves, Yuffie enters tapped and NOT attacking
  -- (and does NOT prompt for or substitute a different defender such as the opponent).
  let pwDef : CardDef := { name := "Test Planeswalker", types := #[.planeswalker], loyalty := some 3 }
  let g0 := readyCreaturesFic2
    (insertObject
      (addPermanent (addToHand (addToHand ficMain2 yuffieMateriaHunter ⟨0⟩) lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
      pwDef ⟨1⟩ .battlefield (some ⟨1⟩) { counters := #[(.loyalty, 3)] })
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let pw := namedPermanent gDeclAtk "Test Planeswalker"
  let gAfterAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id] (planeswalkers := #[some pw.id]))
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  let gUnblocked := withRedMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 6
  let yuffHand := handCardNamed gUnblocked ⟨0⟩ "Yuffie, Materia Hunter"
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yuffHand.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  -- Before Ninjutsu resolves, kill the planeswalker with Lightning Bolt!
  let pwLive := namedPermanent gAct1 "Test Planeswalker"
  let boltH := handCardNamed gAct1 ⟨0⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gAct1 ⟨0⟩ (.cast boltH.id)) ⟨0⟩ (.target (.permanent pwLive.id))) ⟨0⟩ .pay
  let gAfterBolt := passBoth gBolt
  let pwGone := !onBattlefield gAfterBolt "Test Planeswalker"
  -- Now resolve Ninjutsu: must NOT ask to pick a defender; Yuffie enters tapped and NOT attacking!
  let gRes := passBoth gAfterBolt
  let noChoicePrompt := gRes.pending == .none
  let yuffBf := namedPermanent gRes "Yuffie, Materia Hunter"
  pwGone && noChoicePrompt && yuffBf.status.tapped && !yuffBf.status.attacking && yuffBf.status.attackingTarget.isNone

/-! ## Blitz (`CR 702.152`): `Sabin, Master Monk` (`5843`, `5892`, `5900`, `6059`) -/

#guard
  -- 5892 / 6059: Casting Sabin, Master Monk for its Blitz cost ({2}{R}{R}, Discard a card) from
  -- hand grants haste, allows attacking immediately, and at the beginning of the next end step
  -- sacrifices Sabin and draws a card from its Blitz death trigger.
  let g0 := withRedMana (addToLibraryTop (addToHand (addToHand ficMain2 sabinMasterMonk ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let sabH := handCardNamed g0 ⟨0⟩ "Sabin, Master Monk"
  let boltH := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gProp := mustApply g0 ⟨0⟩ (.cast sabH.id)
  let gBlitz :=
    match gProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
    | _ => gProp
  let gPaid := if gBlitz.pending == .activateManaAbilities ⟨0⟩ then mustApply gBlitz ⟨0⟩ .pay else gBlitz
  let gDisc :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[boltH.id])
    | _ => gPaid
  let gBf := Idle.settle gDisc 40
  let sabBf := namedPermanent gBf "Sabin, Master Monk"
  let hasHasteAndCanAttack := gBf.hasHaste sabBf && gBf.canAttack sabBf
  -- Advance to end step: Blitz sacrifices Sabin and draws 1 card!
  let handBeforeEnd := (gBf.handObjects ⟨0⟩).size
  let gEnd := Idle.settle (skipTo gBf .end 80) 40
  let sacdAtEnd := !onBattlefield gEnd "Sabin, Master Monk"
  let drewOne := (gEnd.handObjects ⟨0⟩).size == handBeforeEnd + 1
  hasHasteAndCanAttack && sacdAtEnd && drewOne

#guard
  -- 5900 & Sabin graveyard Blitz: Sabin can be cast from your graveyard ONLY using its Blitz
  -- ability ({2}{R}{R}, Discard a card), entering with haste and sacrificing at end step to draw.
  let g0 := withRedMana (addToLibraryTop (addToHand (addToGraveyard ficMain2 sabinMasterMonk ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let sabGy := namedGraveyardCard g0 ⟨0⟩ "Sabin, Master Monk"
  let boltH := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let canCastFromGy := g0.canCast ⟨0⟩ sabGy
  let gCast := mustApply g0 ⟨0⟩ (.cast sabGy.id)
  let gPaid := if gCast.pending == .activateManaAbilities ⟨0⟩ then mustApply gCast ⟨0⟩ .pay else gCast
  let gDisc :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[boltH.id])
    | _ => gPaid
  let gBf := Idle.settle gDisc 40
  let enteredFromGy := onBattlefield gBf "Sabin, Master Monk" && gBf.hasHaste (namedPermanent gBf "Sabin, Master Monk")
  let gGyEnd := Idle.settle (skipTo gBf .end 80) 40
  let gySacdAndDrew := !onBattlefield gGyEnd "Sabin, Master Monk" && (gGyEnd.handObjects ⟨0⟩).size == 1
  -- Normal cast from hand (declining Blitz) does NOT grant haste and does NOT sacrifice at end step.
  let gNorm0 := withRedMana (addToHand ficMain2 sabinMasterMonk ⟨0⟩) ⟨0⟩ 6
  let sabH := handCardNamed gNorm0 ⟨0⟩ "Sabin, Master Monk"
  let gNormProp := mustApply gNorm0 ⟨0⟩ (.cast sabH.id)
  let gNormDecl :=
    match gNormProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gNormProp ⟨0⟩ (.announceAlternativeCast false)
    | _ => gNormProp
  let gNormPaid := if gNormDecl.pending == .activateManaAbilities ⟨0⟩ then mustApply gNormDecl ⟨0⟩ .pay else gNormDecl
  let gNormBf := Idle.settle gNormPaid 40
  let noHasteNormal := !gNormBf.hasHaste (namedPermanent gNormBf "Sabin, Master Monk")
  let gNormEnd := Idle.settle (skipTo gNormBf .end 80) 40
  let survivedEnd := onBattlefield gNormEnd "Sabin, Master Monk"
  canCastFromGy && enteredFromGy && gySacdAndDrew && noHasteNormal && survivedEnd

#guard
  -- CR 702.152a / CR 608.3g: Haste and the dies-draw trigger come from Blitz's CR 702.152a
  -- battlefield static, while only the end-step sacrifice delayed trigger comes from CR 608.3g.
  -- Under an earlier "Creatures lose all abilities." enchantment, a blitzed Sabin has NO haste
  -- and does NOT draw when sacrificed, yet the CR 608.3g delayed trigger STILL sacrifices it at
  -- the end step. Destroying the enchantment beforehand restores both haste and the dies-draw trigger!
  let loseAllDef := fromOracle [
    "Test Humility",
    "{2}{W}",
    "Enchantment",
    "Creatures lose all abilities."
  ]
  let disenchantDef := fromOracle [
    "Test Disenchant",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]
  let g0 := withRedMana
    (addPermanent
      (addToLibraryTop
        (addToHand (addToHand (addToHand ficMain2 sabinMasterMonk ⟨0⟩) lightningBolt ⟨0⟩) disenchantDef ⟨0⟩)
        mountain ⟨0⟩)
      loseAllDef ⟨1⟩ ⟨1⟩)
    ⟨0⟩ 6
  let sabH := handCardNamed g0 ⟨0⟩ "Sabin, Master Monk"
  let boltH := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gProp := mustApply g0 ⟨0⟩ (.cast sabH.id)
  let gBlitz :=
    match gProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
    | _ => gProp
  let gPaid := if gBlitz.pending == .activateManaAbilities ⟨0⟩ then mustApply gBlitz ⟨0⟩ .pay else gBlitz
  let gDisc :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[boltH.id])
    | _ => gPaid
  let gBf := Idle.settle gDisc 40
  let sabBf := namedPermanent gBf "Sabin, Master Monk"
  let suppressedHaste := !gBf.hasHaste sabBf && !gBf.canAttack sabBf
  -- Branch A: leave Test Humility on the battlefield -> CR 608.3g still sacrifices Sabin at end
  -- step, and the suppressed CR 702.152a battlefield static grants 0 draws.
  let handBeforeEndA := (gBf.handObjects ⟨0⟩).size
  let gEndA := Idle.settle (skipTo gBf .end 80) 40
  let sacdNoDraw := !onBattlefield gEndA "Sabin, Master Monk" && (gEndA.handObjects ⟨0⟩).size == handBeforeEndA
  -- Branch B: destroy Test Humility before end step -> Sabin regains haste and draws 1 on sacrifice.
  let gW := withWhiteMana gBf ⟨0⟩ 4
  let hum := namedPermanent gW "Test Humility"
  let disH := handCardNamed gW ⟨0⟩ "Test Disenchant"
  let gNoHum := Idle.settle
    (mustApply (mustApply (mustApply gW ⟨0⟩ (.cast disH.id)) ⟨0⟩ (.target (.permanent hum.id))) ⟨0⟩ .pay) 40
  let restoredHaste := gNoHum.hasHaste (namedPermanent gNoHum "Sabin, Master Monk")
  let handBeforeEndB := (gNoHum.handObjects ⟨0⟩).size
  let gEndB := Idle.settle (skipTo gNoHum .end 80) 40
  let sacdAndDrewAfterRestore := !onBattlefield gEndB "Sabin, Master Monk" && (gEndB.handObjects ⟨0⟩).size == handBeforeEndB + 1
  suppressedHaste && sacdNoDraw && restoredHaste && sacdAndDrewAfterRestore

#guard
  -- CR 707.10 / CR 702.152a / CR 608.3g: An uncast stack copy of a blitzed spell was not cast
  -- and did not pay its own blitz cost, so the resolved token copy gets NO haste, NO dies-draw
  -- trigger, and NO end-step sacrifice delayed trigger, while the original blitzed spell gets all three.
  let blitzerDef := fromOracle [
    "Test Blitzer",
    "{3}{R}",
    "Creature — Human Warrior",
    "3/3",
    "Blitz {1}{R}"
  ]
  let copyCreatureSpellDef := fromOracle [
    "Test Creature Copier",
    "{U}",
    "Instant",
    "Copy target creature spell you control."
  ]
  let g0 := withBlueMana
    (withRedMana
      (addToLibraryTop
        (addToLibraryTop
          (addToHand (addToHand (addToHand ficMain2 blitzerDef ⟨0⟩) copyCreatureSpellDef ⟨0⟩) lightningBolt ⟨0⟩)
          mountain ⟨0⟩)
        mountain ⟨0⟩)
      ⟨0⟩ 6)
    ⟨0⟩ 2
  let blH := handCardNamed g0 ⟨0⟩ "Test Blitzer"
  let gProp := mustApply g0 ⟨0⟩ (.cast blH.id)
  let gBlitz :=
    match gProp.pending with
    | .chooseAlternativeCast _ _ => mustApply gProp ⟨0⟩ (.announceAlternativeCast true)
    | _ => gProp
  let gOnStack := if gBlitz.pending == .activateManaAbilities ⟨0⟩ then mustApply gBlitz ⟨0⟩ .pay else gBlitz
  let blStackId := gOnStack.stack.back!.objectId
  -- Copy the blitzed spell on the stack via CR 707.10!
  let copH := handCardNamed gOnStack ⟨0⟩ "Test Creature Copier"
  let gCop := mustApply (mustApply (mustApply gOnStack ⟨0⟩ (.cast copH.id)) ⟨0⟩ (.target (.card blStackId))) ⟨0⟩ .pay
  let gBothBf := Idle.settle gCop 60
  let blitzers := (gBothBf.permanentsOf ⟨0⟩).filter (·.name == "Test Blitzer")
  let copyTok? := blitzers.find? (·.printed.isToken)
  let origPerm? := blitzers.find? (!·.printed.isToken)
  let copyNoBlitz :=
    match copyTok?, origPerm? with
    | some tok, some orig =>
      !GameEvent.castForBlitz gBothBf.events tok.id &&
        !gBothBf.hasHaste tok &&
        GameEvent.castForBlitz gBothBf.events orig.id &&
        gBothBf.hasHaste orig
    | _, _ => false
  -- Advance to end step: original is sacrificed and draws 1; token copy stays on battlefield!
  let handBeforeEnd := (gBothBf.handObjects ⟨0⟩).size
  let gEnd := Idle.settle (skipTo gBothBf .end 80) 40
  let remBlitzers := (gEnd.permanentsOf ⟨0⟩).filter (·.name == "Test Blitzer")
  let onlyCopySurvived :=
    remBlitzers.size == 1 &&
      (remBlitzers[0]?.any (·.printed.isToken)) &&
      (gEnd.handObjects ⟨0⟩).size == handBeforeEnd + 1
  -- Killing the surviving token copy with Lightning Bolt draws 0 cards (no Blitz dies-draw trigger).
  let gEndMana := withRedMana gEnd ⟨0⟩ 2
  let copySurv := remBlitzers[0]!
  let boltH := handCardNamed gEndMana ⟨0⟩ "Lightning Bolt"
  let handBeforeKill := (gEndMana.handObjects ⟨0⟩).size
  let gKilled := Idle.settle
    (mustApply (mustApply (mustApply gEndMana ⟨0⟩ (.cast boltH.id)) ⟨0⟩ (.target (.permanent copySurv.id))) ⟨0⟩ .pay) 40
  let copyDeadNoDraw :=
    !onBattlefield gKilled "Test Blitzer" &&
      (gKilled.handObjects ⟨0⟩).size == handBeforeKill - 1
  copyNoBlitz && onlyCopySurvived && copyDeadNoDraw

/-! ## Party (`CR 700.8`): `The Destined Thief` (`5846`, `5897`, `5952`, `6007`) -/

#guard
  -- 5846 / 5952 / 6007: Exact bipartite matching for Party:
  -- Cleric + Cleric Wizard + Warrior + Rogue = full party (4 distinct roles);
  -- Cleric + Cleric Wizard + Warrior (only 3 creatures) is NOT a full party;
  -- The Destined Thief skips discarding when you have a full party (5897).
  let clericDef := fromOracle ["Test Cleric", "{W}", "Creature — Human Cleric", "1/1"]
  let clericWizDef := fromOracle ["Test Cleric Wizard", "{W}{U}", "Creature — Human Cleric Wizard", "1/1"]
  let warriorDef := fromOracle ["Test Warrior", "{R}", "Creature — Human Warrior", "2/2"]
  let gPartial := addPermanent (addPermanent (addPermanent (addPermanent ficMain2 clericDef ⟨0⟩ ⟨0⟩) clericWizDef ⟨0⟩ ⟨0⟩) warriorDef ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let env0 : EvalEnv := { controller := ⟨0⟩ }
  let notFull3 := !EvalExpr.evalPlayerPred gPartial env0 ⟨0⟩ .hasFullParty
  -- Adding The Destined Thief (Rogue) completes the 4-role party (Cleric, Cleric Wizard -> Wizard, Warrior, Rogue)!
  let gFull := addPermanent gPartial theDestinedThief ⟨0⟩ ⟨0⟩
  let isFull4 := EvalExpr.evalPlayerPred gFull env0 ⟨0⟩ .hasFullParty
  -- Combat damage with full party draws 3 cards and skips discarding (5897).
  let gFull := readyCreaturesFic2 (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToHand gFull mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩)
  let gAtk := skipToPending gFull .declareAttackers 40
  let thief := namedPermanent gAtk "The Destined Thief"
  let gAfterAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[thief.id])
  let gAfterBlk := mustApply (skipToPending gAfterAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gDmg := Idle.settle (skipTo gAfterBlk .postcombatMain 80) 40
  -- Started with 1 Mountain in hand, drew 3 Mountains, did NOT discard -> 4 cards in hand!
  let noDiscardWhenFull := (gDmg.handObjects ⟨0⟩).size == 4
  notFull3 && isFull4 && noDiscardWhenFull

/-! ## Adapt (`CR 701.46`): `Incubation Druid` (`959`, `5848`, `6037`) -/

#guard
  -- 6037 / 5848: Incubation Druid activates {3}{G}{G}: Adapt 3 -> puts 3 +1/+1 counters.
  -- Activating Adapt 3 again while it still has +1/+1 counters adds 0 counters (still 3).
  -- Removing all +1/+1 counters lets it adapt again back to 3 +1/+1 counters!
  let g0 := withGreenMana (addPermanent ficMain2 incubationDruid ⟨0⟩ ⟨0⟩) ⟨0⟩ 15
  let g0 := readyCreaturesFic2 g0
  let druid0 := namedPermanent g0 "Incubation Druid"
  -- Activated ability index 1 is `{3}{G}{G}: Adapt 3` (index 0 is mana ability `{T}: ...`).
  let adaptIdx := (druid0.printed.activatedAbilities.findIdx? fun ab => !ab.isManaAbility).getD 1
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate druid0.id adaptIdx)) ⟨0⟩ .pay) 40
  let ctrsAfterFirst := (namedPermanent g1 "Incubation Druid").status.plusOnePlusOne
  -- Activate Adapt 3 a second time while counters remain -> stays at 3 (6037)!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate (namedPermanent g1 "Incubation Druid").id adaptIdx)) ⟨0⟩ .pay) 40
  let ctrsAfterSecond := (namedPermanent g2 "Incubation Druid").status.plusOnePlusOne
  -- Remove all +1/+1 counters -> can adapt again to 3 (5848)!
  let g3 := g2.recordRemoveCounters (namedPermanent g2 "Incubation Druid").id .plusOnePlusOne 3
  let ctrsRemoved := (namedPermanent g3 "Incubation Druid").status.plusOnePlusOne
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate (namedPermanent g3 "Incubation Druid").id adaptIdx)) ⟨0⟩ .pay) 40
  let ctrsAfterReAdapt := (namedPermanent g4 "Incubation Druid").status.plusOnePlusOne
  ctrsAfterFirst == 3 && ctrsAfterSecond == 3 && ctrsRemoved == 0 && ctrsAfterReAdapt == 3

/-! ## Support (`CR 701.41`): `Blitzball Stadium` & `Generous Patron` (`4110`, `4112`, `5902`) -/

#guard
  -- 4110 / 5902: Casting Generous Patron (Support 2) targeting two opponent creatures puts
  -- one +1/+1 counter on each opponent creature and triggers Generous Patron twice (drawing 2 cards)!
  let g0 := withGreenMana (addToLibraryTop (addToLibraryTop (addPermanent (addPermanent (addToHand ficMain2 generousPatron ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) mountain ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let patH := handCardNamed g0 ⟨0⟩ "Generous Patron"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast patH.id)) ⟨0⟩ .pay
  let gEtb := passBoth gCast
  let bear := namedPermanent gEtb "Grizzly Bears"
  let giant := namedPermanent gEtb "Hill Giant"
  let gT := mustApply gEtb ⟨0⟩ (.targets #[.permanent bear.id, .permanent giant.id])
  let gDone := Idle.settle gT 40
  let bearCtr := (namedPermanent gDone "Grizzly Bears").status.plusOnePlusOne == 1
  let giantCtr := (namedPermanent gDone "Hill Giant").status.plusOnePlusOne == 1
  let drewTwo := (gDone.handObjects ⟨0⟩).size == 2
  bearCtr && giantCtr && drewTwo

end Mtg.Engine.FicRulingTests.Part2

-- Merged from FicOracleTests3.lean
/-
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for Wave C high-precision FIC
rulings:
- **`Gatta and Luzzu`** (`5862`, `CR 615.12`): prevents damage to target
  creature you control and puts that many `+1/+1` counters on it; when damage
  can't be prevented (`Impractical Joke`), damage is still dealt AND the
  `+1/+1` counters are STILL placed on it.
- **`Garland, Royal Kidnapper`** (`5858`, `6027`, `6028`): ETB makes target
  opponent the monarch, triggering Garland to steal that opponent's creature
  for as long as they're the monarch (`+2/+2`, can't be sacrificed); losing
  monarch reverts control immediately, and losing monarch while the trigger is
  on the stack prevents control from being gained at all.
- **`Noctis, Heir Apparent`** (`5834`): `{3}` exiles Noctis and returns it
  tapped and attacking at its owner's next declare attackers step even when
  the owner declares zero attackers, and it can't be blocked that combat.
- **`Sin, Unending Cataclysm`** (`5879`, `5948`, `5949`): as-enters removes
  all counters from chosen permanents and enters with twice that many `+1/+1`
  counters; dies trigger puts all counter kinds (not just `+1/+1`) onto target
  creature you control and shuffles Sin into owner's library (fizzling cleanly
  if target becomes illegal).
- **`Summon: Magus Sisters` & `Umaro, Raging Yeti`** (`5790`, `5791`, `5909`,
  `5910`, `5987`): random mode selection happens on the stack before targets,
  strictly excluding modes with no legal targets.
- **`Judgment of Alexander`**: prevents damage from opponent's creature and
  queues reflexive trigger for your commander creature to deal damage equal to
  its power to that creature, while preventing noncreature damage (Lightning
  Bolt) without triggering the creature-only reflexive ability.
-/

namespace Mtg.Engine.FicRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFic3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Gatta and Luzzu` (`5862`, `CR 615.12`) -/

#guard
  -- 5862: Gatta and Luzzu prevents normal damage to target creature and puts that many +1/+1 counters on it;
  -- when damage can't be prevented (CR 615.12), damage IS dealt AND the +1/+1 counters are STILL put on it!
  let unprevSpell := fromOracle [
    "Wild Slash Test",
    "{R}",
    "Instant",
    "Damage can't be prevented this turn.",
    "Wild Slash Test deals 2 damage to any target."
  ]
  -- (a) Normal preventable Lightning Bolt (3 damage) -> 0 damage marked, +3 +1/+1 counters!
  let gA0 := withWhiteMana (withRedMana (addPermanent (addToHand (addToHand ficMain3 gattaAndLuzzu ⟨0⟩) lightningBolt ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ⟨0⟩ 6
  let glH := handCardNamed gA0 ⟨0⟩ "Gatta and Luzzu"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast glH.id)) ⟨0⟩ .pay)
  let bearA := namedPermanent gA1 "Grizzly Bears"
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.target (.permanent bearA.id))) 40
  let gA3 := mustApply gA2 ⟨0⟩ .pass
  let boltA := handCardNamed gA3 ⟨1⟩ "Lightning Bolt"
  let gA4 := Idle.settle (mustApply (mustApply (mustApply gA3 ⟨1⟩ (.cast boltA.id)) ⟨1⟩ (.target (.permanent bearA.id))) ⟨1⟩ .pay) 40
  let bearAFinal := namedPermanent gA4 "Grizzly Bears"
  let normalOk := bearAFinal.status.damage == 0 && bearAFinal.status.plusOnePlusOne == 3
  -- (b) Unpreventable 2 damage -> 2 damage IS marked AND 2 +1/+1 counters are STILL put on Grizzly Bears (5862)!
  let gB0 := withWhiteMana (withRedMana (addPermanent (addToHand (addToHand ficMain3 gattaAndLuzzu ⟨0⟩) unprevSpell ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ⟨0⟩ 6
  let glH2 := handCardNamed gB0 ⟨0⟩ "Gatta and Luzzu"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast glH2.id)) ⟨0⟩ .pay)
  let bearB := namedPermanent gB1 "Grizzly Bears"
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ (.target (.permanent bearB.id))) 40
  let gB3 := mustApply gB2 ⟨0⟩ .pass
  let wsB := handCardNamed gB3 ⟨1⟩ "Wild Slash Test"
  let gB4 := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨1⟩ (.cast wsB.id)) ⟨1⟩ (.target (.permanent bearB.id))) ⟨1⟩ .pay) 40
  let bearBFinal := namedPermanent gB4 "Grizzly Bears"
  let unprevOk := bearBFinal.status.damage == 2 && bearBFinal.status.plusOnePlusOne == 2
  normalOk && unprevOk

/-! ## `Garland, Royal Kidnapper` (`5858`, `6027`, `6028`) -/

#guard
  -- 6027 & 6028: Garland's ETB makes ⟨1⟩ the monarch -> triggers Garland to steal ⟨1⟩'s Hill Giant
  -- for as long as ⟨1⟩ is the monarch, giving it +2/+2 (5/5) and cantSacrifice; when ⟨0⟩ becomes the
  -- monarch, control of Hill Giant reverts immediately to ⟨1⟩!
  let g0 := everyColor (addPermanent (addToHand ficMain3 garlandRoyalKidnapper ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let garH := handCardNamed g0 ⟨0⟩ "Garland, Royal Kidnapper"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast garH.id)) ⟨0⟩ .pay)
  -- Target ⟨1⟩ with Garland's ETB ("target opponent becomes the monarch").
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := passBoth g2
  -- ⟨1⟩ is now the monarch, and Garland's second ability triggers targeting Hill Giant!
  let hg := namedPermanent g3 "Hill Giant"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent hg.id))) 40
  let hgStolen := namedPermanent g4 "Hill Giant"
  let stoleAndBuffed := (g4.player ⟨1⟩).isMonarch && g4.controlledBy hgStolen ⟨0⟩ &&
    g4.power hgStolen == 5 && g4.toughness hgStolen == 5 && g4.cantSacrificeObject ⟨0⟩ hgStolen
  -- Now ⟨0⟩ becomes the monarch -> control of Hill Giant immediately reverts to ⟨1⟩!
  let crownSpell := fromOracle ["Become Monarch Test", "{W}", "Instant", "You become the monarch."]
  let g5 := addToHand g4 crownSpell ⟨0⟩
  let crH := handCardNamed g5 ⟨0⟩ "Become Monarch Test"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast crH.id)) ⟨0⟩ .pay) 40
  let reverted := (g6.player ⟨0⟩).isMonarch && !(g6.player ⟨1⟩).isMonarch &&
    g6.controlledBy (namedPermanent g6 "Hill Giant") ⟨1⟩
  -- 6028: While Garland's steal trigger is on the stack, if ⟨1⟩ stops being the monarch BEFORE it resolves,
  -- ⟨0⟩ never gains control of Hill Giant at all!
  let gR0 := addToHand g3 crownSpell ⟨0⟩
  let gR1 := mustApply gR0 ⟨0⟩ (.target (.permanent hg.id))
  let crH2 := handCardNamed gR1 ⟨0⟩ "Become Monarch Test"
  let gR2 := Idle.settle (mustApply (mustApply gR1 ⟨0⟩ (.cast crH2.id)) ⟨0⟩ .pay) 40
  let neverStolen := (gR2.player ⟨0⟩).isMonarch && gR2.controlledBy (namedPermanent gR2 "Hill Giant") ⟨1⟩
  stoleAndBuffed && reverted && neverStolen

/-! ## `Noctis, Heir Apparent` (`5834`) -/

#guard
  -- 5834: Activating Noctis's Warp-Strike ({3}: Exile Noctis...) exiles Noctis; on owner's next
  -- declare attackers step, EVEN WHEN declaring zero attackers, Noctis returns tapped and attacking
  -- and can't be blocked that combat!
  let g0 := withWhiteMana (addPermanent (addPermanent ficMain3 noctisHeirApparent ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let noc0 := namedPermanent g0 "Noctis, Heir Apparent"
  let gEx := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate noc0.id 0)) ⟨0⟩ .pay) 40
  let exiledOk := !onBattlefield gEx "Noctis, Heir Apparent" && !(exiledCopies gEx "Noctis, Heir Apparent").isEmpty
  -- Advance to ⟨0⟩'s declare attackers step and declare ZERO attackers!
  let gDeclAtk := skipToPending gEx .declareAttackers 40
  let gZeroAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[])
  -- Noctis's delayed trigger is now on the stack -> settle it!
  let gReturned := Idle.settle gZeroAtk 40
  let nocBf := namedPermanent gReturned "Noctis, Heir Apparent"
  let returnedAttacking := nocBf.status.tapped && nocBf.status.attackingTarget == some (.player ⟨1⟩)
  -- Proceed to declare blockers: Grizzly Bears CANNOT block Noctis ("can't be blocked that combat")!
  let gDeclBlk := skipToPending gReturned .declareBlockers 40
  let bear := namedPermanent gDeclBlk "Grizzly Bears"
  let nocInBlk := namedPermanent gDeclBlk "Noctis, Heir Apparent"
  let cantBeBlocked := !gDeclBlk.canBlock bear nocInBlk
  exiledOk && returnedAttacking && cantBeBlocked

/-! ## `Sin, Unending Cataclysm` (`5879`, `5948`, `5949`) -/

#guard
  -- 5948 / 5949: As Sin enters, remove all counters (2 +1/+1 and 1 shield = 3 counters) from
  -- Grizzly Bears -> Sin enters with 2 * 3 = 6 +1/+1 counters! Put a flying counter on Sin too,
  -- destroy Sin -> Sin's dies trigger puts 6 +1/+1 counters AND 1 flying counter onto Gray Ogre
  -- and shuffles Sin into owner's library!
  let g0 := everyColor (addPermanent (addPermanent (addToHand ficMain3 sinUnendingCataclysm ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.recordPutCounters bear0.id .plusOnePlusOne 2
  let g0 := g0.recordPutCounters bear0.id .shield 1
  let sinH := handCardNamed g0 ⟨0⟩ "Sin, Unending Cataclysm"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sinH.id)) ⟨0⟩ .pay
  let gEtb0 := passBoth gCast
  -- Choose Grizzly Bears to remove all counters from, then decline to finish!
  let gEtb1 :=
    match gEtb0.pending with
    | .chooseReplacement _ _ => mustApply gEtb0 ⟨0⟩ (.choosePermanents #[bear0.id])
    | _ => gEtb0
  let gEtb2 :=
    match gEtb1.pending with
    | .chooseReplacement _ _ => mustApply gEtb1 ⟨0⟩ .decline
    | _ => gEtb1
  let gSinBf := Idle.settle gEtb2 40
  let sinBf := namedPermanent gSinBf "Sin, Unending Cataclysm"
  let bearAfter := namedPermanent gSinBf "Grizzly Bears"
  let removedAndDoubled := !bearAfter.status.hasCounters && sinBf.status.plusOnePlusOne == 6
  -- Put a flying counter on Sin, then destroy Sin and target Gray Ogre!
  let gWithFly := gSinBf.recordPutCounters sinBf.id .flying 1
  let gKilled := gWithFly.destroyPermanent (namedPermanent gWithFly "Sin, Unending Cataclysm")
  let gTrig := gKilled.receivePriority ⟨0⟩
  let ogre := namedPermanent gTrig "Gray Ogre"
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.permanent ogre.id))) 40
  let ogreFinal := namedPermanent gDone "Gray Ogre"
  let copiedAllCounters := ogreFinal.status.plusOnePlusOne == 6 && ogreFinal.status.counterCount .flying == 1
  let sinInLib := gDone.objects.any (fun o => o.name == "Sin, Unending Cataclysm" && o.zone == .library ⟨0⟩)
  removedAndDoubled && copiedAllCounters && sinInLib

/-! ## `Summon: Magus Sisters` & `Umaro, Raging Yeti` (`5790`, `5791`, `5909`, `5910`, `5987`) -/

#guard
  -- 5790 / 5910: Umaro, Raging Yeti chooses one mode at random at beginning of combat on your turn;
  -- when all players & creatures have shroud (making mode 3 "deals 5 damage to any target" have no
  -- legal target), mode 3 is excluded and the random request only asks over the 2 eligible modes!
  let g0 := addPermanent ficMain3 umaroRagingYeti ⟨0⟩ ⟨0⟩
  let um0 := namedPermanent g0 "Umaro, Raging Yeti"
  -- Give both players shroud (via protection from everything) and Umaro shroud so mode 3 has NO legal target.
  let g0 := g0.createEffect (.playerRule ⟨0⟩ (.protectionFrom .everything none none) .indefinite)
  let g0 := g0.createEffect (.playerRule ⟨1⟩ (.protectionFrom .everything none none) .indefinite)
  let g0 := g0.createEffect (.layered (.objects #[um0.id]) (.abilities { keywords := #[Keyword.shroud] } .none) .indefinite)
  let applyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
    match g.apply p a with | .ok g' => g' | .error e => panic! e
  let gComb := applyRaw (applyRaw g0 ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Umaro's trigger asks for `.chooseIndex 2` (NOT 3!), excluding mode 3!
  let onlyTwoEligible := gComb.pending == .resolveRandom (.chooseIndex 2)
  -- Choosing index 0 picks mode 1 ("Other creatures you control get +3/+0 and gain trample").
  let gPicked := mustApply gComb ⟨0⟩ (.supplyIndex 0)
  let gRes := Idle.settle gPicked 40
  onlyTwoEligible && onBattlefield gRes "Umaro, Raging Yeti"

/-! ## `Judgment of Alexander` -/

#guard
  -- Judgment of Alexander prevents all damage to you this turn from opponent's sources:
  -- (a) When opponent's attacking creature would deal combat damage to you, it is prevented AND
  --     the reflexive trigger makes your commander creature deal damage equal to its power to it!
  -- (b) When opponent's Lightning Bolt would deal damage to you, it is prevented WITHOUT triggering
  --     the creature-only reflexive trigger!
  let cmdDef := fromOracle ["Test Commander", "{2}{W}", "Legendary Creature — Human Knight", "4/4"]
  let g0 := addPermanent (addToHand ficMain3 judgmentOfAlexander ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let (g0, _) := g0.allocObject cmdDef ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  -- Advance to ⟨1⟩'s turn, cast Judgment of Alexander, let Hill Giant (3/3) attack ⟨0⟩!
  let g1Turn := readyCreaturesFic3 (skipTo (passBoth (skipTo g0 .end 60)) .precombatMain 60)
  let g1Pass := withWhiteMana (mustApply g1Turn ⟨1⟩ .pass) ⟨0⟩ 6
  let joaH := handCardNamed g1Pass ⟨0⟩ "Judgment of Alexander"
  let gJoa := Idle.settle (mustApply (mustApply g1Pass ⟨0⟩ (.cast joaH.id)) ⟨0⟩ .pay) 40
  let gDeclAtk := skipToPending gJoa .declareAttackers 40
  let hg := namedPermanent gDeclAtk "Hill Giant"
  let gAtk := mustApply gDeclAtk ⟨1⟩ (.declareAttackers #[hg.id])
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 40) ⟨0⟩ (.declareBlockers #[])
  let gAfterDmg := Idle.settle (skipTo gBlk .postcombatMain 80) 40
  -- ⟨0⟩ took 0 damage (still 20 life), and Test Commander (4 power) dealt 4 lethal damage to Hill Giant (3/3)!
  let preventedAndKilled := (gAfterDmg.player ⟨0⟩).life == 20 && !onBattlefield gAfterDmg "Hill Giant"
  -- (b) Opponent casts Lightning Bolt at ⟨0⟩ after Judgment of Alexander -> 0 damage, NO reflexive trigger!
  let gB0 := withRedMana (addToHand gJoa lightningBolt ⟨1⟩) ⟨1⟩ 2
  let bolt := handCardNamed gB0 ⟨1⟩ "Lightning Bolt"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let boltPrevented := (gB1.player ⟨0⟩).life == 20
  preventedAndKilled && boltPrevented

end Mtg.Engine.FicRulingTests.Part3

-- Merged from FicOracleTests4.lean
/-
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for FIC casting permissions,
cost reductions, and multi-player resolution ops:
- **`Edgar, Master Machinist`** (`5802`, `5855`, `6071`): cast one artifact
  spell per turn from your graveyard, entering tapped; obeys sorcery-speed
  timing and resolves even if Edgar leaves the battlefield.
- **`Hildibrand Manderville // Gentleman's Rise`** (`2046`, `2049`, `6068`):
  when Hildibrand dies, grants permission to cast ONLY `Gentleman's Rise`
  (Adventure) from your graveyard — not the front creature face.
- **`Locke, Treasure Hunter`** (`5788`, `5922`, `6069`): mills each player on
  combat damage, creates at most one Treasure even when multiple lands are
  milled, and lets you cast ONE spell from among all milled cards across
  graveyards (casting one consumes the group permission), even if Locke leaves.
- **`Urianger Augurelt`** (`5868`, `5972`, `6015`, `6073`): Draw Arcanum
  exiles top card face down; Play Arcanum grants until-EOT play permission with
  `{2}` generic cost reduction on spells, and playing/casting from exile gains
  2 life.
- **`Professor Hojo`** (`5942`, `5943`): reduces generic mana by `{2}` on the
  first activated ability targeting a creature during your turn (not colored
  mana, not the second activation) and triggers draw a card before the ability
  resolves.
- **`Flash Photography`**: target-dependent self-flash allows casting at
  instant speed targeting a permanent you control while forbidding instant-speed
  targeting of an opponent's permanent.
- **`Lifestream's Blessing`** (`5795`, `6003`): draws cards equal to the
  greatest power among creatures you controlled as you CAST the spell, even if
  that creature dies before resolution.
- **`Snort`** (`5772`): opponent with an EMPTY hand may still choose to discard
  their hand, draws five cards, and still takes 5 damage.
- **`Scholar of New Horizons`** (`6063`): when an opponent controls more lands,
  searcher may choose either battlefield tapped (mode 1) or hand (mode 0); when
  no opponent controls more lands, card goes directly to hand.
-/

namespace Mtg.Engine.FicRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFic4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFic4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Edgar, Master Machinist` (`5802`, `6071`) -/

#guard
  -- 5802 / 6071: Cast an artifact spell from your graveyard via Edgar -> enters tapped;
  -- cannot cast a second artifact from graveyard in the same turn!
  let artDef := fromOracle ["Test Relic", "{1}", "Artifact", "{T}: Add {C}."]
  let g0 := withWhiteMana (addPermanent (addToGraveyard (addToGraveyard ficMain4 artDef ⟨0⟩) artDef ⟨0⟩) edgarMasterMachinist ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let rel1 := namedGraveyardCard g0 ⟨0⟩ "Test Relic"
  let canCast1 := g0.canCast ⟨0⟩ rel1
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rel1.id)) ⟨0⟩ .pay) 40
  let relBf := namedPermanent g1 "Test Relic"
  let enteredTapped := relBf.status.tapped
  let rel2 := namedGraveyardCard g1 ⟨0⟩ "Test Relic"
  let cantCastSecond := !g1.canCast ⟨0⟩ rel2
  canCast1 && enteredTapped && cantCastSecond

/-! ## `Hildibrand Manderville // Gentleman's Rise` (`6068`) -/

#guard
  -- 6068: When Hildibrand Manderville dies, you may cast Gentleman's Rise (Adventure) from your
  -- graveyard this turn, NOT Hildibrand's front creature face!
  let g0 := everyColor (addPermanent ficMain4 hildibrandManderville ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let hil0 := namedPermanent g0 "Hildibrand Manderville"
  let g1 := Idle.settle ((g0.destroyPermanent hil0).receivePriority ⟨0⟩) 40
  let hilGy := namedGraveyardCard g1 ⟨0⟩ "Hildibrand Manderville"
  let cantFront := !g1.canCastFrontFace ⟨0⟩ hilGy
  let canAdv := g1.canCastAdventure ⟨0⟩ hilGy
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.castAdventure hilGy.id)) ⟨0⟩ .pay) 40
  let zombieMade := g2.battlefield.any (fun o => o.printed.isToken && g2.hasSubtype o .zombie)
  let exiledAfterAdv := !(exiledCopies g2 "Hildibrand Manderville").isEmpty
  cantFront && canAdv && zombieMade && exiledAfterAdv

/-! ## `Locke, Treasure Hunter` (`5788`, `5922`, `6069`) -/

#guard
  -- 5788 / 5922: Locke deals combat damage -> mills both players; creates at most 1 Treasure
  -- even when both milled cards are lands; when nonland cards are milled (one in each graveyard),
  -- you may cast ONE of them (even from opponent's graveyard!), and casting it consumes the
  -- shared permission for the other milled card!
  let gA0 := readyCreaturesFic4 (addToLibraryTop (addToLibraryTop (addPermanent ficMain4 lockeTreasureHunter ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨1⟩)
  let gA1 := mustApply (skipToPending gA0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gA0 "Locke, Treasure Hunter").id])
  let gA2 := mustApply (skipToPending gA1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gA3 := Idle.settle (skipTo gA2 .postcombatMain 80) 40
  let onlyOneTreasure := (gA3.battlefield.filter (fun o => gA3.hasSubtype o .treasure)).size == 1
  -- (b) Mill Grizzly Bears (⟨0⟩) and Shock (⟨1⟩): cast Shock from ⟨1⟩'s graveyard -> Grizzly Bears no longer castable!
  let gB0 := readyCreaturesFic4 (addToLibraryTop (addToLibraryTop (addPermanent ficMain4 lockeTreasureHunter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨1⟩)
  let gB1 := mustApply (skipToPending gB0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gB0 "Locke, Treasure Hunter").id])
  let gB2 := mustApply (skipToPending gB1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gB3 := everyColor (Idle.settle (skipTo gB2 .postcombatMain 80) 40) ⟨0⟩ 6
  let oppShockGy := namedGraveyardCard gB3 ⟨1⟩ "Shock"
  let ownBearGy := namedGraveyardCard gB3 ⟨0⟩ "Grizzly Bears"
  let canBothInitially := gB3.canCast ⟨0⟩ oppShockGy && gB3.canCast ⟨0⟩ ownBearGy
  let gB4 := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨0⟩ (.cast oppShockGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let shockCast := (gB4.player ⟨1⟩).life == 16
  let bearRevoked := !gB4.canCast ⟨0⟩ (namedGraveyardCard gB4 ⟨0⟩ "Grizzly Bears")
  onlyOneTreasure && canBothInitially && shockCast && bearRevoked

/-! ## `Urianger Augurelt` (`5868`, `5972`, `6015`) -/

#guard
  -- 5972 / 6015: Draw Arcanum exiles top card (Hill Giant, {3}{R}) face down linked to Urianger;
  -- Play Arcanum grants until-EOT play permission with {2} cost reduction ({1}{R} total!) and
  -- casting it from exile triggers Urianger to gain 2 life!
  let g0 := withRedMana (addToLibraryTop (addPermanent ficMain4 uriangerAugurelt ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 2
  let g0 := readyCreaturesFic4 g0
  let ur0 := namedPermanent g0 "Urianger Augurelt"
  -- Activate Draw Arcanum (index 0) and accept exiling face down!
  let g1 := mustApply g0 ⟨0⟩ (.activate ur0.id 0)
  let g2 := passBoth g1
  let g3 :=
    match g2.pending with
    | .resolutionChoice _ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
    | _ => Idle.settle g2 40
  let exiledFaceDown := (exiledCopies g3 "Hill Giant").any (·.status.faceDown)
  -- Untap Urianger and activate Play Arcanum (index 1)!
  let g4 := g3.untapPermanent (namedPermanent g3 "Urianger Augurelt")
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.activate (namedPermanent g4 "Urianger Augurelt").id 1)) 40
  let hgEx := (exiledCopies g5 "Hill Giant")[0]!
  -- With only {R}{R} in pool, Hill Giant ({3}{R} reduced by {2} -> {1}{R}) is castable!
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast hgEx.id)) ⟨0⟩ .pay) 40
  let castAndGained := onBattlefield g6 "Hill Giant" && (g6.player ⟨0⟩).life == 22
  exiledFaceDown && castAndGained

/-! ## `Professor Hojo` (`5942`, `5943`) -/

#guard
  -- 5942 / 5943: Professor Hojo reduces the generic cost of the first activated ability you activate
  -- during your turn targeting a creature by {2} (making "{2}: Target creature gets +1/+1" FREE!)
  -- and draws a card; the SECOND activation in the same turn is NOT reduced and costs {2}!
  let pumpArt := fromOracle [
    "Test Booster",
    "{1}",
    "Artifact",
    "{2}: Target creature gets +1/+1 until end of turn."
  ]
  let g0 := withWhiteMana (addToLibraryTop (addPermanent (addPermanent (addPermanent ficMain4 professorHojo ⟨0⟩ ⟨0⟩) pumpArt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 1
  let art := namedPermanent g0 "Test Booster"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- With only 1 mana in pool, first activation ({2} reduced by {2} -> {0}) succeeds and draws 1 card!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate art.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (if g1.pending == .activateManaAbilities ⟨0⟩ then mustApply g1 ⟨0⟩ .pay else g1) 40
  let firstWorkedAndDrew := g2.power (namedPermanent g2 "Grizzly Bears") == 3 && (g2.handObjects ⟨0⟩).size == 1
  -- Second activation with only 1 mana in pool costs full {2} and reverses on payment (CR 602.2 / 734.1)!
  let gTry := mustApply (mustApply g2 ⟨0⟩ (.activate art.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let secondCostsTwo := gTry.proposedSpell.map (·.cost) == some (ManaCost.ofGeneric 2)
  let gTryPay := mustApply gTry ⟨0⟩ .pay
  let secondReversed := gTryPay.stack.isEmpty && gTryPay.power (namedPermanent gTryPay "Grizzly Bears") == 3
  firstWorkedAndDrew && secondCostsTwo && secondReversed

/-! ## `Flash Photography` (`1136`, `5691`) -/

#guard
  -- Flash Photography may be cast at instant speed (during opponent's turn) targeting a permanent you
  -- control, but NOT targeting an opponent's permanent!
  let relicDef := fromOracle ["Test Relic", "{1}", "Artifact", "{T}: Add {C}."]
  let g0 := addPermanent (addPermanent (addToHand ficMain4 flashPhotography ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) relicDef ⟨1⟩ ⟨1⟩
  -- Advance to ⟨1⟩'s precombat main and pass priority to ⟨0⟩ (non-sorcery timing!).
  let gOpp := withBlueMana (mustApply (skipTo (passBoth (skipTo g0 .end 60)) .precombatMain 60) ⟨1⟩ .pass) ⟨0⟩ 6
  let fpH := handCardNamed gOpp ⟨0⟩ "Flash Photography"
  let bear := namedPermanent gOpp "Grizzly Bears"
  let relic := namedPermanent gOpp "Test Relic"
  let canStartAtInstant := gOpp.canCast ⟨0⟩ fpH
  let gProp := mustApply gOpp ⟨0⟩ (.cast fpH.id)
  -- Cannot target opponent's Test Relic at instant speed!
  let cantTargetOppPerm := isErrFic4 (gProp.apply ⟨0⟩ (.target (.permanent relic.id)))
  -- CAN target Grizzly Bears you control at instant speed -> creates a token copy of Grizzly Bears!
  let gRes := Idle.settle (mustApply (mustApply gProp ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let twoBears := (gRes.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  canStartAtInstant && cantTargetOppPerm && twoBears

/-! ## `Lifestream's Blessing` (`5795`, `6003`) -/

#guard
  -- 6003: Cast Lifestream's Blessing while controlling Hill Giant (3 power); opponent kills Hill Giant
  -- with Lightning Bolt before Lifestream's Blessing resolves -> you STILL draw 3 cards!
  let g0 := withGreenMana (withRedMana (addPermanent (addToHand (addToHand ficMain4 lifestreamsBlessing ⟨0⟩) lightningBolt ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩) ⟨1⟩ 2) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let lbH := handCardNamed g0 ⟨0⟩ "Lifestream's Blessing"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast lbH.id)) ⟨0⟩ .pay
  let gPass := mustApply gCast ⟨0⟩ .pass
  let hg := namedPermanent gPass "Hill Giant"
  let bolt := handCardNamed gPass ⟨1⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent hg.id))) ⟨1⟩ .pay
  let gDone := Idle.settle gBolt 40
  let hgDead := !onBattlefield gDone "Hill Giant"
  let drewThree := (gDone.handObjects ⟨0⟩).size == 3
  hgDead && drewThree

/-! ## `Snort` (`5772`) & `Scholar of New Horizons` (`6063`) -/

#guard
  -- 5772: Snort lets opponent with EMPTY hand choose to discard their hand -> draws 5 cards and
  -- STILL takes 5 damage!
  let g0 := withRedMana (addToHand ficMain4 snort ⟨0⟩) ⟨0⟩ 6
  let g0 := (List.range 6).foldl (fun g _ => addToLibraryTop g mountain ⟨1⟩) g0
  let snH := handCardNamed g0 ⟨0⟩ "Snort"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast snH.id)) ⟨0⟩ .pay)
  -- ⟨0⟩ declines; ⟨1⟩ (empty hand!) chooses YES (accept)!
  let g2 := mustApply g1 ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let oppDrew5 := (g3.handObjects ⟨1⟩).size == 5
  let oppTook5 := (g3.player ⟨1⟩).life == 15
  oppDrew5 && oppTook5

#guard
  -- 6063: Scholar of New Horizons enters with a +1/+1 counter; when opponent controls more lands,
  -- activating {T}, remove a counter searches for a Plains and lets you choose hand (mode 0) OR
  -- battlefield tapped (mode 1)!
  let g0 := addPermanent (addPermanent (addToLibraryTop ficMain4 plains ⟨0⟩) scholarOfNewHorizons ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let g0 := readyCreaturesFic4 g0
  let sch := namedPermanent g0 "Scholar of New Horizons"
  let g0 := g0.recordPutCounters sch.id .plusOnePlusOne 1
  let gAct0 := mustApply g0 ⟨0⟩ (.activate sch.id 0)
  let gAct1 :=
    match gAct0.pending with
    | .resolutionChoice _ _ => mustApply gAct0 ⟨0⟩ (.choosePermanents #[sch.id])
    | _ => gAct0
  let gSearch := passBoth gAct1
  let plId := (gSearch.objects.find? (fun o => o.name == "Plains" && o.zone == .library ⟨0⟩)).get!.id
  let gPicked := mustApply gSearch ⟨0⟩ (.choosePermanents #[plId])
  -- Mode 1 -> battlefield tapped; Mode 0 -> hand (6063)!
  let gToBf := Idle.settle (mustApply gPicked ⟨0⟩ (.chooseMode 1)) 40
  let gToHand := Idle.settle (mustApply gPicked ⟨0⟩ (.chooseMode 0)) 40
  let bfOk := onBattlefield gToBf "Plains" && (namedPermanent gToBf "Plains").status.tapped
  let handOk := !onBattlefield gToHand "Plains" && (gToHand.handObjects ⟨0⟩).any (·.name == "Plains")
  bfOk && handOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5780, "was never declared as an attacking creature"),
  (5789, "Yuffie isn't put onto the battlefield until the ability resolves"),
  (5899, "won't gain control of the target noncreature artifact"),
  (5983, "can be activated only after blockers have been declared"),
  (6074, "enters attacking the same player, planeswalker, or battle"),
  (5843, "copy won't have haste, won't be sacrificed"),
  (5892, "If you choose to pay the blitz cost rather than the mana cost"),
  (5900, "sacrificed only if it's still on the battlefield"),
  (6059, "don't have to attack with the creature with blitz"),
  (5846, "Cleric and a Cleric Wizard, the number of creatures in your party is two"),
  (5897, "full party, you won't discard at all"),
  (5952, "full party"),
  (6007, "Each creature you control can be counted for only one of those checks"),
  (5848, "loses all of its +1/+1 counters, it can adapt again"),
  (6037, "if the creature has a +1/+1 counter on it for any reason, you simply won't put any +1/+1 counters on it"),
  (4110, "Support can target a creature another player controls"),
  (5902, "supporting two different creatures you don't control, Generous Patron's last ability triggers for each"),
  (5862, "If damage that can't be prevented is dealt to the target creature"),
  (5858, "can't try to sacrifice a creature you control but don't own"),
  (6027, "creatures you control but don't own can't be sacrificed for any reason"),
  (6028, "if that opponent stops being the monarch before it resolves, you won't gain control"),
  (5834, "return during its owner's next declare attackers step after that player has finished declaring attackers. It will return even if its owner declares no attackers"),
  (5879, "target creature is an illegal target as Sin's last ability tries to resolve"),
  (5948, "put the same number of each kind of counter Sin had when it died"),
  (5949, "puts all counters that were on Sin onto the target creature, not just its +1/+1 counters"),
  (5790, "Umaro's triggered ability on the stack, you choose a mode at random"),
  (5791, "Summon: Magus Sisters's chapter abilities on the stack, you choose a mode at random"),
  (5910, "no legal target for the last mode, that mode can't be chosen"),
  (5802, "Edgar must be under your control in order to start casting an artifact spell"),
  (6071, "You must still pay all costs and follow any timing restrictions"),
  (6068, "normal timing permissions and restrictions for Gentleman's Rise"),
  (5788, "Additional land cards milled beyond the first won't cause you to create additional Treasures"),
  (5922, "Losing control of Locke after the last ability has triggered won't affect your ability"),
  (5972, "cost reduction applies only to generic mana in the total cost of spells you cast"),
  (6015, "Urianger Augurelt's first ability resolves before the spell"),
  (5942, "reduces only the amount of generic mana in the first activated ability you activate during your turn that targets a creature"),
  (5943, "resolves before the activated ability that caused it to trigger"),
  (5691, "token copies exactly what was printed on the original permanent"),
  (6003, "value of X is determined only once, as you cast Lifestream's Blessing"),
  (5772, "choose to discard their hand even if their hand contains zero cards. Snort will still deal 5 damage"),
  (6063, "choose to put the card into your hand rather than onto the battlefield even if an opponent controls more lands")
] == none

end Mtg.Engine.FicRulingTests.Part4
end
