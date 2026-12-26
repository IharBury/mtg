import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.MysteryBooster2

/-! ## Consolidated from `MshOracleTests.lean` -/

section
/-! ## Consolidated from `MshOracleTests.lean` -/

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 1a)

Parallel shard of MSH judge ruling checks.
-/

namespace Mtg.Engine.MshRulingTests.ShardA
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.Tests.Idle

#guard uniqueMshOracleRulingCount == 376
#guard uniqueOracleRulingCount == 14747
#guard uniqueMshOracleRulings.all (fun r => (mshRuling r.id).id == r.id)
#guard uniqueMshOracleRulings.all (fun r => r.sets.any (· == "msh"))

/-!
## 360–362 — Power-up
-/

/-- Ruling 360 / 2: Power-up is an activated ability; cost is reduced by the
permanent's mana cost if it entered this turn. Aerial Doombot `{5}{U}`
minus `{U}` is `{5}`. -/
def aerialPowerUpEntered : Game := mshEnter afterDraw aerialDoombot

def powerUpReductionOk : Bool :=
  let o := namedPermanent aerialPowerUpEntered "Aerial Doombot"
  let ab := o.printed.activatedAbilities[0]!
  ab.isPowerUp && aerialPowerUpEntered.loggedEntered o.id &&
    aerialPowerUpEntered.activationManaCost ⟨0⟩ ab (some o) ==
      ({ symbols := #[.generic 5] } : ManaCost) &&
    (mshRuling 360).comment.contains "Activate only once" &&
    (mshRuling 361).comment.contains "reduced by that permanent's mana cost"

#guard powerUpReductionOk

/-- Ruling 361: without the enters-this-turn flag the printed cost is used. -/
def aerialPowerUpLater : Game := addPermanent afterDraw aerialDoombot ⟨0⟩ ⟨0⟩

#guard
  let o := namedPermanent aerialPowerUpLater "Aerial Doombot"
  let ab := o.printed.activatedAbilities[0]!
  aerialPowerUpLater.activationManaCost ⟨0⟩ ab (some o) ==
    ({ symbols := #[.generic 5, .colored .blue] } : ManaCost)

/-- Ruling 362: activating power-up marks it used, so it cannot be activated
again even if the ability does not resolve. -/
def powerUpOnceOk : Bool :=
  let g := mshEnter afterDraw braveBrawler
  let o := namedPermanent g "Brave Brawler"
  let ab := o.printed.activatedAbilities[0]!
  let g := g.record (GameEvent.abilityActivated g.turnNumber o.id (g.snapshot o) ⟨0⟩
    (.nonMana none false true false))
  let o := namedPermanent g "Brave Brawler"
  !g.canActivate ⟨0⟩ o ab &&
    (mshRuling 362).comment.contains "can't be activated again"

#guard powerUpOnceOk

/-!
## 363–369 — Teamwork
-/

def teamworkPaidOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bears.id
  let g := insertObject g grayOgre ⟨1⟩ .battlefield (some ⟨1⟩)
    { attackingTarget := some (.player ⟨0⟩), summoningSick := false }
  let g := addToHand g helicarrierStrike ⟨0⟩
  let g := withMana g ⟨0⟩ .white 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Helicarrier Strike").id)
  let g := mustApply g ⟨0⟩ (.announceTeamwork true)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Grizzly Bears").id])
  let untappedAt6012b := !(namedPermanent g "Grizzly Bears").status.tapped
  let g := mustApply g ⟨0⟩ (.target (Target.permanent (namedPermanent g "Gray Ogre").id))
  let g := mustApply g ⟨0⟩ .pay
  untappedAt6012b &&
    (namedPermanent g "Grizzly Bears").status.tapped &&
    (namedPermanent g "Grizzly Bears").status.attacking &&
    g.log.any (fun s => mentions s "pays a teamwork cost") &&
    (mshRuling 363).comment.contains "cast using teamwork" &&
    (mshRuling 367).comment.contains "won't cause that creature to stop attacking" &&
    (mshRuling 368).comment.contains "doesn't let you pay a teamwork cost more than once" &&
    (mshRuling 369).comment.contains "haven't controlled continuously" &&
    (mshRuling 416).comment.contains "total cost of a spell" &&
    (mshRuling 418).comment.contains "additional costs" &&
    (mshRuling 665).comment.contains "total cost of a spell"

#guard teamworkPaidOk

/-- Ruling 365: a copy of a teamwork spell is also cast using teamwork. -/
def teamworkCopyOk : Bool :=
  let (g, src) := afterDraw.allocObject helicarrierStrike ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber src.id (costs := #[.teamwork #[]]))
  let g := (g.copyStackSpellWithId (g.object! src.id) ⟨0⟩).1
  let copies := g.objects.filter (fun o =>
    o.name == "Helicarrier Strike" && o.zone == .stack && o.isCopy)
  copies.size == 1 && g.teamworkPaid copies[0]!.id &&
    (mshRuling 365).comment.contains "copy was also cast using teamwork"

#guard teamworkCopyOk

/-- Ruling 366: putting a teamwork permanent onto the battlefield does not
let you pay teamwork. Helicarrier Strike is an instant, so the flag is
only on spells that were cast. -/
def teamworkNotPaidWhenNotCastOk : Bool :=
  let g := addPermanent afterDraw helicarrierStrike ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Helicarrier Strike"
  !g.teamworkPaid o.id &&
    helicarrierStrike.teamwork == some 2 &&
    (match g.apply ⟨0⟩ (.announceTeamwork true) with
     | .error _ => true
     | .ok _ => false) &&
    (mshRuling 366).comment.contains "without casting it"

#guard teamworkNotPaidWhenNotCastOk

/-- Ruling 364: casting without paying the mana cost still allows optional
additional costs such as teamwork. -/
def teamworkOptionalOnFreeCastOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bears.id
  let g := addToHand g helicarrierStrike ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Helicarrier Strike"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  let card := handCardNamed g ⟨0⟩ "Helicarrier Strike"
  !(g.playManaCost card helicarrierStrike).includesManaPayment &&
    (let g := mustApply g ⟨0⟩ (.cast card.id)
     let g := mustApply g ⟨0⟩ (.announceTeamwork true)
     let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Grizzly Bears").id])
     let untappedAtAnnounce :=
       !(namedPermanent g "Grizzly Bears").status.tapped &&
         g.log.any (fun s => mentions s "announces teamwork")
     let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
     untappedAtAnnounce &&
       (namedPermanent g "Grizzly Bears").status.tapped &&
       g.log.any (fun s => mentions s "pays a teamwork cost")) &&
    (mshRuling 364).comment.contains "without paying its mana cost" &&
    helicarrierStrike.teamwork.isSome &&
    (mshRuling 582).comment.contains "teamwork costs"

#guard teamworkOptionalOnFreeCastOk

/-- Ruling 582: Titania's mandatory additional cost is still paid when the
spell is cast without paying its mana cost. -/
def titaniaFreeCastViaDiscard : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  let g := addToHand (addToHand g titaniaRuggedRumbler ⟨0⟩) forest ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Titania, Rugged Rumbler"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  let g := mustApply g ⟨0⟩
    (.cast (handCardNamed g ⟨0⟩ "Titania, Rugged Rumbler").id)
  let g := mustApply g ⟨0⟩ (.chooseAdditionalCost false)
  let g := mustApply g ⟨0⟩ .pay
  mustApply g ⟨0⟩ (.discard (handCardNamed g ⟨0⟩ "Forest").id)

def titaniaMandatoryOnFreeCastOk : Bool :=
  titaniaFreeCastViaDiscard.log.any (fun s => mentions s "casts Titania") &&
    titaniaFreeCastViaDiscard.log.any (fun s =>
      mentions s "chooses to discard a card as an additional cost") &&
    (mshRuling 582).comment.contains "Titania, Rugged Rumbler"

#guard titaniaMandatoryOnFreeCastOk

/-!
## 370–371, 422 — Connive
-/

/-- Run idle actions until a discard is pending or the stack is idle. -/
def settleToDiscard (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ (.chooseObjects { action := .discardChain .., .. }) => g
    | _ =>
      if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then g
      else settleToDiscard (applyIdle g) n

/-- Ruling 371: connive is atomic — draw, then discard, then the counter.
A discarded nonland puts a +1/+1 counter on the conniving creature. -/
def conniveNonland : Game :=
  let g := addToHand afterDraw lightningBolt ⟨0⟩
  discardNamed (settleToDiscard (mshEnter g aIMScientists) 24) ⟨0⟩ "Lightning Bolt"

def conniveNonlandOk : Bool :=
  (namedPermanent conniveNonland "A.I.M. Scientists").status.plusOnePlusOne == 1 &&
    conniveNonland.log.any (fun s => mentions s "connives") &&
    (mshRuling 371).comment.contains "no player may take any other actions"

#guard conniveNonlandOk

/-- Ruling 538: if no nonland is discarded, no +1/+1 counter. -/
def conniveLand : Game :=
  let g := addToHand afterDraw mountain ⟨0⟩
  discardNamed (settleToDiscard (mshEnter g aIMScientists) 24) ⟨0⟩ "Mountain"

def conniveLandOk : Bool :=
  (namedPermanent conniveLand "A.I.M. Scientists").status.plusOnePlusOne == 0 &&
    (conniveLand.log.any (fun s => mentions s "land was discarded") ||
      conniveLand.log.any (fun s => mentions s "does not receive")) &&
    (mshRuling 538).comment.contains "does not receive a +1/+1 counter"

#guard conniveLandOk

/-- Ruling 370: the creature still connives after it has left; no counter. -/
def conniveAfterLeaveOk : Bool :=
  let g := addPermanent afterDraw aIMScientists ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "A.I.M. Scientists"
  let g := addToHand g lightningBolt ⟨0⟩
  let g := (g.move o.id (.graveyard ⟨0⟩) none).1
  let g := g.applyConnive ⟨0⟩ (some o.id)
  let g := discardNamed g ⟨0⟩ "Lightning Bolt"
  !g.battlefield.any (fun x => x.name == "A.I.M. Scientists") &&
    g.log.any (fun s => mentions s "left the battlefield") &&
    (mshRuling 370).comment.contains "still connives"

#guard conniveAfterLeaveOk

/-!
## 372–381 — Modal double-faced cards
-/

def mdfcFacesOk : Bool :=
  bruceBanner.otherFace.isSome &&
    bruceBanner.otherFace.get!.name == "The Incredible Hulk" &&
    bruceBanner.manaValue == 1 &&
    theIncredibleHulk.manaValue == 6 &&
    bruceBanner.isCreature && theIncredibleHulk.isCreature &&
    (let g := addPermanent afterDraw bruceBanner ⟨0⟩ ⟨0⟩
     let banner := namedPermanent g "Bruce Banner"
     g.objectManaValue banner == 1 &&
       (let g := g.applyAbilityEffect ⟨0⟩ (Effect.transform) #[] (some banner.id)
        g.objectManaValue (namedPermanent g "The Incredible Hulk") == 6)) &&
    (mshRuling 374).comment.contains "on the stack or battlefield" &&
    (mshRuling 379).comment.contains "mana value of a modal double-faced card" &&
    (mshRuling 381).comment.contains "front face" &&
    (mshRuling 372).comment.contains "can be transformed"

#guard mdfcFacesOk

/-- Ruling 372 / 15 / 21: transforming uses the other face on the battlefield;
leaving play restores the front face. -/
def mdfcTransformLeave : Game :=
  let g := addPermanent afterDraw bruceBanner ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Bruce Banner"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.transform) #[] (some o.id)
  match g.battlefield.find? (fun x => x.name == "The Incredible Hulk") with
  | none => g
  | some hulk =>
    (g.move hulk.id (.graveyard ⟨0⟩) none).1

def mdfcTransformLeaveOk : Bool :=
  let gy :=
    match mdfcTransformLeave.objects.find? (fun o =>
      o.zone == .graveyard ⟨0⟩ &&
        (o.name == "Bruce Banner" || o.name == "The Incredible Hulk")) with
    | some o => o
    | none => namedPermanent afterDraw "Grizzly Bears"
  gy.name == "Bruce Banner" &&
    gy.printed.manaValue == 1 &&
    (mshRuling 381).comment.contains "Bruce Banner in the graveyard"

#guard mdfcTransformLeaveOk

/-- Ruling 375 / 17: legality uses the face being played; putting onto the
battlefield without casting uses the front face. -/
def mdfcFrontFacePutOk : Bool :=
  let g := addPermanent afterDraw bruceBanner ⟨0⟩ ⟨0⟩
  let faces : Array CardDef :=
    match bruceBanner.otherFace with
    | none => #[bruceBanner]
    | some back => #[bruceBanner, back]
  let greenFaces :=
    faces.filter (fun c => c.colors.contains .green) |>.map (fun c => c.name)
  (namedPermanent g "Bruce Banner").printed.name == "Bruce Banner" &&
    !(namedPermanent g "Bruce Banner").status.transformed &&
    greenFaces == #["The Incredible Hulk"] &&
    (mshRuling 375).comment.contains "cast green spells" &&
    (mshRuling 376).comment.contains "front face"

#guard mdfcFrontFacePutOk

/-- Ruling 373 / 18 / 19: reminder icons have no rules; Commander color
identity of an MDFC is both faces combined, and that does not change the
front face's battlefield color. -/
def mdfcReminderOk : Bool :=
  let id := bruceBanner.colorIdentity
  bruceBanner.colors.contains .blue &&
    !bruceBanner.colors.contains .red &&
    !bruceBanner.colors.contains .green &&
    id.contains .blue &&
    id.contains .red &&
    id.contains .green &&
    !theIncredibleHulk.colors.contains .blue &&
    theIncredibleHulk.faceColorIdentity.contains .red &&
    theIncredibleHulk.faceColorIdentity.contains .green &&
    !theIncredibleHulk.faceColorIdentity.contains .blue &&
    (mshRuling 373).comment.contains "icon in the top-left corner" &&
    (mshRuling 377).comment.contains "color identity" &&
    (mshRuling 378).comment.contains "reminder text has no effect" &&
    (mshRuling 527).comment.contains "only the chosen name"

#guard mdfcReminderOk

/-!
## 382 — Plan
-/

def planTypeOk : Bool :=
  claimTheKingdom.subtypes.any (· == "Plan") &&
    claimTheKingdom.hasType .enchantment &&
    (mshRuling 382).comment.contains "no rules meaning"

#guard planTypeOk

/-!
## 423, 455, 671 — Harness / Infinity
-/

def mindStoneHarness : Game :=
  let g := addPermanent afterDraw theMindStone ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "The Mind Stone"
  g.applyAbilityEffect ⟨0⟩ (Effect.harnessInfinityStone) #[] (some o.id)

def harnessOk : Bool :=
  (namedPermanent mindStoneHarness "The Mind Stone").status.harnessed &&
    mindStoneHarness.log.any (fun s => mentions s "harnessed") &&
    (mshRuling 423).comment.contains "Harnessed" &&
    (mshRuling 455).comment.contains "isn't copiable" &&
    (mshRuling 671).comment.contains "Until it is harnessed"

#guard harnessOk

/-- Ruling 455: the ∞ trigger is not active until the Stone is harnessed. -/
def infinityInactiveUntilHarnessedOk : Bool :=
  let g := addPermanent afterDraw theMindStone ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "The Mind Stone"
  let before := g.record (GameEvent.stepBegan g.turnNumber .end ⟨0⟩)
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.harnessInfinityStone) #[] (some o.id)
  let after := g.record (GameEvent.stepBegan g.turnNumber .end ⟨0⟩)
  before.waitingTriggers.isEmpty && after.waitingTriggers.size > 0

#guard infinityInactiveUntilHarnessedOk

/-!
## 424, 434 — Shield counters
-/

def shieldOk : Bool :=
  let g := mshEnter afterDraw captainAmericaSuperSoldier
  let o := namedPermanent g "Captain America, Super-Soldier"
  o.status.shield == 1 &&
    ((mshRuling 424).comment.contains "shield counter" ||
      (mshRuling 434).comment.contains "shield")

#guard shieldOk

/-!
## 19–20, 21 — Landfall (Claim the Kingdom)
-/

def landfallPlayOk : Bool :=
  let g := mshEnter afterDraw claimTheKingdom
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := settle (mshEnter g forest) 24
  (namedPermanent g "Claim the Kingdom").status.plan == 1 &&
    (mshRuling 19).comment.contains "doesn't trigger if a permanent already" &&
    (mshRuling 20).comment.contains "triggers whenever a land you control enters"

#guard landfallPlayOk

/-- Ruling 19: a nonland entering does not trigger landfall. -/
def landfallNonlandOk : Bool :=
  let g := mshEnter afterDraw claimTheKingdom
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  (namedPermanent g "Claim the Kingdom").status.plan == 0

#guard landfallNonlandOk

/-!
## 430–433, 435 — Attacks alone
-/

def attacksAloneOk : Bool :=
  agent13SharonCarter.triggeredAbilities.any (fun ab =>
    ab == .onCreatureYouControlAttacksAloneInvestigate) &&
    ((mshRuling 430).comment.contains "attacks alone" ||
      (mshRuling 433).comment.contains "declared as an attacker")

#guard attacksAloneOk

/-!
## 534, 537 — Enrage (The Incredible Hulk)
-/

def hulkEnrageOnce : Game :=
  let g := addPermanent afterDraw theIncredibleHulk ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.markAttacking o.id
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.dealDamageToPermanent o 1 (source := some (g.snapshot o))
  settle g 24

def enrageOnceOk : Bool :=
  (namedPermanent hulkEnrageOnce "The Incredible Hulk").status.plusOnePlusOne == 1 &&
    hulkEnrageOnce.additionalCombatPhases == 1 &&
    hulkEnrageOnce.log.any (fun s => mentions s "additional combat") &&
    (mshRuling 537).comment.contains "enrage ability will trigger only once" &&
    (mshRuling 534).comment.contains "additional combat phase"

#guard enrageOnceOk

/-- Ruling 534: simultaneous damage (two marks before priority) is one trigger. -/
def enrageSimultaneous : Game :=
  let g := addPermanent afterDraw theIncredibleHulk ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.markAttacking o.id
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.dealDamageToPermanent o 1 (source := some (g.snapshot o))
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.dealDamageToPermanent o 1 (source := some (g.snapshot o))
  settle g 24

#guard (namedPermanent enrageSimultaneous "The Incredible Hulk").status.plusOnePlusOne == 1

/-- Ruling 537: lethal damage still grants the extra combat if he was attacking. -/
def enrageLethalExtraCombatOk : Bool :=
  let g := addPermanent afterDraw theIncredibleHulk ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.markAttacking o.id
  let o := namedPermanent g "The Incredible Hulk"
  let g := g.dealDamageToPermanent o 8 (source := some (g.snapshot o))
  let g := settle g 24
  !g.battlefield.any (fun x => x.name == "The Incredible Hulk") &&
    g.additionalCombatPhases == 1 &&
    (mshRuling 534).comment.contains "no longer on the battlefield"

#guard enrageLethalExtraCombatOk

/-!
## 708, 724–726 — Blazing Crescendo timing / illegal target
-/

def blazingCrescendoOk : Bool :=
  blazingCrescendo.spellEffect.isSome &&
    (mshRuling 567).comment.contains "illegal target" &&
    (mshRuling 388).comment.contains "normal timing rules" &&
    (mshRuling 724).comment.contains "You pay all costs"

#guard blazingCrescendoOk

/-- Ruling 696: Thirst for Knowledge may discard one artifact or two cards. -/
def thirstDiscardUnlessArtifactOk : Bool :=
  let g0 := addToHand afterDraw theMindStone ⟨0⟩
  let g0 := addToHand g0 lightningBolt ⟨0⟩
  let g0 := addToHand g0 mountain ⟨0⟩
  let gArt := g0.applyEffect ⟨0⟩ (Effect.drawThreeDiscardUnlessArtifact) #[]
  gArt.thirstDiscardsLeft == 2 &&
    (match gArt.pending with
     | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain .., .. }) => true
     | _ => false) &&
    (let gArt := mustApply gArt ⟨0⟩
        (.discard (handCardNamed gArt ⟨0⟩ "The Mind Stone").id)
     gArt.thirstDiscardsLeft == 0 &&
       gArt.pending == .none &&
       (gArt.player ⟨0⟩).graveyard.any (fun id =>
         (gArt.object! id).name == "The Mind Stone")) &&
    (let gTwo := g0.applyEffect ⟨0⟩ (Effect.drawThreeDiscardUnlessArtifact) #[]
     let gTwo := mustApply gTwo ⟨0⟩
       (.discard (handCardNamed gTwo ⟨0⟩ "Lightning Bolt").id)
     gTwo.thirstDiscardsLeft == 1 &&
       (let gTwo := mustApply gTwo ⟨0⟩
          (.discard (handCardNamed gTwo ⟨0⟩ "Mountain").id)
        gTwo.thirstDiscardsLeft == 0 &&
          gTwo.pending == .none &&
          gTwo.discardBatch.isNone)) &&
    -- CR 118.12a / Ruling 696: declining the optional 1-artifact escape or selecting 2 cards at once
    -- allows discarding two artifacts instead of one:
    (let gTwoArts0 := addToHand g0 theMindStone ⟨0⟩
     let gDec := mustApply (gTwoArts0.applyEffect ⟨0⟩ Effect.drawThreeDiscardUnlessArtifact #[]) ⟨0⟩ .decline
     let stoneIds := (gDec.player ⟨0⟩).hand.filter (fun id => (gDec.object! id).name == "The Mind Stone")
     let gDec1 := mustApply gDec ⟨0⟩ (.discard stoneIds[0]!)
     let gDec2 := mustApply gDec1 ⟨0⟩ (.discard stoneIds[1]!)
     let gSim0 := gTwoArts0.applyEffect ⟨0⟩ Effect.drawThreeDiscardUnlessArtifact #[]
     let simIds := ((gSim0.player ⟨0⟩).hand.filter (fun id => (gSim0.object! id).name == "The Mind Stone")).extract 0 2
     let gSim := mustApply gSim0 ⟨0⟩ (.choosePermanents simIds)
     gDec1.pending != .none && gDec2.pending == .none && gDec2.discardBatch.isNone &&
       gSim.pending == .none && gSim.discardBatch.isNone &&
       ((gSim.player ⟨0⟩).graveyard.filter (fun id => (gSim.object! id).name == "The Mind Stone")).size == 2) &&
    (mshRuling 696).comment.contains "one artifact card or two cards"

#guard thirstDiscardUnlessArtifactOk

/-!
## Shared CR principles cited by many MSH card notes
-/

def fizzleIllegalTargetOk : Bool :=
  giantGrowth.spellEffect == some (Effect.pump 3 3) &&
    uniqueMshOracleRulings.any (fun r => r.comment.contains "illegal target")

#guard fizzleIllegalTargetOk

def xIsZeroOffStackOk : Bool :=
  bruceBanner.activatedAbilities.any (fun ab =>
    ab.cost.mana.symbols.any (fun s => match s with | .x => true | _ => false)) &&
    ((mshRuling 397).comment.contains "X is 0" ||
      uniqueMshOracleRulings.any (fun r => r.comment.contains "X is 0"))

#guard xIsZeroOffStackOk

def tokenExileCeasesOk : Bool :=
  (mshRuling 159).comment.contains "token is exiled" &&
    treasureToken.isToken

#guard tokenExileCeasesOk

/-- Rulings 72–73: Hero / Villain source mana cannot pay unrestricted costs,
but can pay Hero / Villain spells and activations in any zone, including
changeling. -/
def heroSourceOk : Bool :=
  let g := addPermanent afterDraw avengersTower ⟨0⟩ ⟨0⟩
  let g := addPermanent g captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let tower := namedPermanent g "Avengers Tower"
  let cap := namedPermanent g "Captain America, Super-Soldier"
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply (g.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)) ⟨0⟩ (.chooseMode 0)
  let pool := (g.player ⟨0⟩).manaPool
  let capPay := dummyProposal g .activatedAbility cap (ManaCost.ofColor .white)
  let bearPay := dummyProposal g .activatedAbility bears (ManaCost.ofColor .white)
  let gCh := addPermanent (addPermanent afterDraw avengersTower ⟨0⟩ ⟨0⟩)
    { grizzlyBears with keywords := #[Keyword.changeling] } ⟨0⟩ ⟨0⟩
  let chameleon := namedPermanent gCh "Grizzly Bears"
  let gCh :=
    mustApply (gCh.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[]
      (some (namedPermanent gCh "Avengers Tower").id)) ⟨0⟩ (.chooseMode 0)
  let gGy := addToGraveyard g braveBrawler ⟨0⟩
  let gy := graveyardCardNamed gGy ⟨0⟩ "Brave Brawler"
  let gGy :=
    mustApply (gGy.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)) ⟨0⟩ (.chooseMode 0)
  let gHand := addToHand g braveBrawler ⟨0⟩
  let hand := handCardNamed gHand ⟨0⟩ "Brave Brawler"
  let gHand :=
    mustApply (gHand.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)) ⟨0⟩ (.chooseMode 0)
  let (gSp, spell) := g.allocObject captainAmericaSuperSoldier ⟨0⟩ .stack (some ⟨0⟩)
  let gSp :=
    mustApply (gSp.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)) ⟨0⟩ (.chooseMode 0)
  pool.heroWhite == 1 &&
    !pool.canPay (ManaCost.ofColor .white) &&
    pool.canPay (ManaCost.ofColor .white) (ManaSpend.forSpell (subtypes := #[.hero])) &&
    paidOk g capPay &&
    reversedPay g bearPay &&
    gCh.hasSubtype chameleon .hero &&
    paidOk gCh (dummyProposal gCh .activatedAbility chameleon (ManaCost.ofColor .white)) &&
    paidOk gGy (dummyProposal gGy .activatedAbility gy (ManaCost.ofColor .white)) &&
    paidOk gHand (dummyProposal gHand .activatedAbility hand (ManaCost.ofColor .white)
      (discardSource := true)) &&
    paidOk gSp (dummyProposal gSp .spell spell (ManaCost.ofColor .white)) &&
    captainAmericaSuperSoldier.hasSubtype .hero &&
    (mshRuling 425).comment.contains "Hero source"

#guard heroSourceOk

def villainSourceOk : Bool :=
  let g := addPermanent afterDraw villainousHideout ⟨0⟩ ⟨0⟩
  let g := addPermanent g elektraDaughterOfTheHand ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let hideout := namedPermanent g "Villainous Hideout"
  let elektra := namedPermanent g "Elektra, Daughter of the Hand"
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply (g.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyVillain) #[] (some hideout.id)) ⟨0⟩ (.chooseMode 2)
  let pool := (g.player ⟨0⟩).manaPool
  let gCh := addPermanent (addPermanent afterDraw villainousHideout ⟨0⟩ ⟨0⟩)
    { grizzlyBears with keywords := #[Keyword.changeling] } ⟨0⟩ ⟨0⟩
  let chameleon := namedPermanent gCh "Grizzly Bears"
  let gCh :=
    mustApply (gCh.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyVillain) #[]
      (some (namedPermanent gCh "Villainous Hideout").id)) ⟨0⟩ (.chooseMode 2)
  let gGy := addToGraveyard g elektraDaughterOfTheHand ⟨0⟩
  let gy := graveyardCardNamed gGy ⟨0⟩ "Elektra, Daughter of the Hand"
  let gGy :=
    mustApply (gGy.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyVillain) #[] (some hideout.id)) ⟨0⟩ (.chooseMode 2)
  pool.villainBlack == 1 &&
    !pool.canPay (ManaCost.ofColor .black) &&
    pool.canPay (ManaCost.ofColor .black) (ManaSpend.forSpell (subtypes := #[.villain])) &&
    paidOk g (dummyProposal g .activatedAbility elektra (ManaCost.ofColor .black)) &&
    reversedPay g (dummyProposal g .activatedAbility bears (ManaCost.ofColor .black)) &&
    gCh.hasSubtype chameleon .villain &&
    paidOk gCh (dummyProposal gCh .activatedAbility chameleon (ManaCost.ofColor .black)) &&
    paidOk gGy (dummyProposal gGy .activatedAbility gy (ManaCost.ofColor .black)) &&
    elektraDaughterOfTheHand.hasSubtype .villain &&
    (mshRuling 426).comment.contains "Villain source"

#guard villainSourceOk

/-- Rulings 27–31: a finality counter exiles instead of the graveyard, does
not stop other zones, works on any permanent, and stacks redundantly. -/
def finalityExileOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Grizzly Bears"
  let g := g.addCounters o .finality 2
  let o := namedPermanent g "Grizzly Bears"
  o.status.finality == 2 &&
    (let g := g.destroyPermanent o
     !g.battlefield.any (fun x => x.name == "Grizzly Bears") &&
       g.objects.any (fun x => x.name == "Grizzly Bears" && x.zone == .exile) &&
       !g.objects.any (fun x =>
         x.name == "Grizzly Bears" && x.zone == .graveyard ⟨0⟩) &&
       g.log.any (fun s => mentions s "finality counter")) &&
    (mshRuling 383).comment.contains "exiled instead" &&
    (mshRuling 385).comment.contains "any permanent" &&
    (mshRuling 387).comment.contains "redundant"

#guard finalityExileOk

def finalityOtherZoneOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Grizzly Bears"
  let g := g.addCounters o .finality 1
  let o := namedPermanent g "Grizzly Bears"
  let g := g.returnToHand o.id ⟨0⟩
  (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Grizzly Bears") &&
    (mshRuling 384).comment.contains "owner's hand"

#guard finalityOtherZoneOk

def winterSoldierFinalityOk : Bool :=
  let g := addToGraveyard afterDraw winterSoldierIcyAssassin ⟨0⟩
  let o :=
    match g.objects.find? (fun x =>
      x.name == "Winter Soldier, Icy Assassin" && x.zone == .graveyard ⟨0⟩) with
    | some x => x
    | none => namedPermanent afterDraw "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.returnFromGyFinalityAttach) #[] (some o.id)
  (namedPermanent g "Winter Soldier, Icy Assassin").status.finality ≥ 1

#guard winterSoldierFinalityOk

def daredevilLookOk : Bool :=
  daredevilManWithoutFear.staticAbilities.contains .mayLookAtTopAnytime &&
    (mshRuling 466).comment.contains "look at the top card"

#guard daredevilLookOk

/-- Ruling 443: Ant-Man's second ability triggers on any +1/+1 counter. -/
def antManAnyCounterOk : Bool :=
  let g := addPermanent afterDraw antManColonyCommander ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.addPlusOnePlusOneTo bears 1
  let insect :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.youPutPlusOneOnCreature)).size
  insect == 1 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (let ant := namedPermanent g "Ant-Man, Colony Commander"
     g.loggedSourceTriggeredThisTurn ant.id &&
       (let g := g.addPlusOnePlusOneTo (namedPermanent g "Grizzly Bears") 1
        (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
          t.pattern == TriggerPattern.youPutPlusOneOnCreature)).size == 1)) &&
    (mshRuling 443).comment.contains "for any reason"

#guard antManAnyCounterOk

/-!
## 393, 407–409, 609, 683 — Improvise
-/

def improviseReduceOk : Bool :=
  let cost : ManaCost := { symbols := #[.generic 3, .colored .blue] }
  let reduced := Game.improviseReduce cost 2
  reduced == ({ symbols := #[.generic 1, .colored .blue] } : ManaCost) &&
    (Game.improviseReduce cost 3) == ({ symbols := #[.colored .blue] } : ManaCost) &&
    arcReactor.hasImprovise &&
    ironheartCleverChampion.grantsImproviseToNoncreature &&
    (mshRuling 407).comment.contains "cost of casting the spell" &&
    (mshRuling 408).comment.contains "Improvise can't pay" &&
    (mshRuling 409).comment.contains "doesn't change a spell's mana cost" &&
    (mshRuling 609).comment.contains "Multiple instances of improvise" &&
    (mshRuling 683).comment.contains "first choose the value for X" &&
    (mshRuling 393).comment.contains "isn't an alternative cost"

#guard improviseReduceOk

def improviseTapOk : Bool :=
  let (g, _) := afterDraw.createToken ⟨0⟩ treasureToken
  let (g, _) := g.createToken ⟨0⟩ treasureToken
  let arts := g.battlefield.filter (fun o => o.printed.isArtifact)
  match g.tapArtifactsForImprovise ⟨0⟩ (arts.map (·.id)) with
  | .ok g =>
    arts.size == 2 &&
      (g.battlefield.filter (fun o => o.printed.isArtifact && o.status.tapped)).size == 2 &&
      g.log.any (fun s => mentions s "improvise")
  | .error _ => false

#guard improviseTapOk

/-- Ruling 399: a tapped artifact cannot be tapped again for improvise. -/
def improviseAlreadyTappedOk : Bool :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ treasureToken
  let g := setTapped g tok.id true
  match g.tapArtifactsForImprovise ⟨0⟩ #[tok.id] with
  | .error msg =>
    msg.contains "already tapped" &&
      (mshRuling 399).comment.contains "won't be able to tap it again"
  | .ok _ => false

#guard improviseAlreadyTappedOk

/-!
## 429, 511, 526, 533 — Boast
-/

def boastWindowOk : Bool :=
  baronHelmutZemo.hasBoast &&
    let g := addPermanent afterDraw baronHelmutZemo ⟨0⟩ ⟨0⟩
    let o := namedPermanent g "Baron Helmut Zemo"
    !g.canActivateBoast o &&
      (let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot o, .player ⟨1⟩)])
       let o := namedPermanent g "Baron Helmut Zemo"
       g.canActivateBoast o &&
         (let g := g.markBoastUsed o
          !g.canActivateBoast (namedPermanent g "Baron Helmut Zemo"))) &&
    (mshRuling 429).comment.contains "declared as an attacker" &&
    (mshRuling 511).comment.contains "never declared as an attacker" &&
    (mshRuling 526).comment.contains "only once" &&
    (mshRuling 533).comment.contains "hasn't been activated yet that turn"

#guard boastWindowOk

/-- Ruling 511: entering attacking does not unlock boast. -/
def boastEnteredAttackingOk : Bool :=
  let g := addPermanent afterDraw baronHelmutZemo ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Baron Helmut Zemo"
  let g := g.markAttacking o.id
  !g.canActivateBoast (namedPermanent g "Baron Helmut Zemo")

#guard boastEnteredAttackingOk

/-!
## 510, 636 — Sneak
-/

def sneakCostOk : Bool :=
  elektraDaughterOfTheHand.sneakCost ==
      some ({ symbols := #[.generic 1, .colored .black, .colored .black] } : ManaCost) &&
    !afterDraw.canCastForSneak ⟨0⟩ &&
    (let g := afterDraw.record (GameEvent.stepBegan afterDraw.turnNumber .declareBlockers ⟨0⟩)
     g.canCastForSneak ⟨0⟩ && !g.canCastForSneak ⟨1⟩) &&
    (let g := afterDraw.record (GameEvent.stepBegan afterDraw.turnNumber .declareAttackers ⟨0⟩)
     !g.canCastForSneak ⟨0⟩) &&
    (mshRuling 510).comment.contains "enters tapped and attacking" &&
    (mshRuling 636).comment.contains "declare blockers step"

#guard sneakCostOk

def sneakPayOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.record (GameEvent.stepBegan g.turnNumber .declareBlockers ⟨0⟩)
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bears.id (some (.player ⟨1⟩))
  let (g, spell) := g.allocObject elektraDaughterOfTheHand ⟨0⟩ .stack (some ⟨0⟩)
  match g.paySneak ⟨0⟩ spell.id (namedPermanent g "Grizzly Bears").id with
  | .error _ => false
  | .ok g =>
    g.sneakPaid spell.id &&
      g.sneakAttackWhom? spell.id == some ⟨1⟩ &&
      (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Grizzly Bears") &&
      g.canCastForSneak ⟨0⟩ &&
      g.log.any (fun s => mentions s "sneak cost")

#guard sneakPayOk

def sneakWrongStepOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bears.id
  let (g, spell) := g.allocObject elektraDaughterOfTheHand ⟨0⟩ .stack (some ⟨0⟩)
  match g.paySneak ⟨0⟩ spell.id (namedPermanent g "Grizzly Bears").id with
  | .error msg => msg.contains "declare blockers"
  | .ok _ => false

#guard sneakWrongStepOk

/-!
## 471–472 — Equip worthy
-/

def equipWorthyOk : Bool :=
  mjLnirHammerOfThor.hasEquipWorthy &&
    mjLnirHammerOfThor.allActivatedAbilities[1]!.isEquipWorthy &&
    captainAmericaSuperSoldier.isWorthy &&
    !elektraDaughterOfTheHand.isWorthy &&
    !lokiGodOfMischief.isWorthy &&
    !grizzlyBears.isWorthy &&
    (let ab := mjLnirHammerOfThor.allActivatedAbilities[1]!
     let gCap := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
     let gCap := addPermanent gCap captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
     let gCap := withRedMana gCap ⟨0⟩ 1
     let gLoki := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
     let gLoki := addPermanent gLoki lokiGodOfMischief ⟨0⟩ ⟨0⟩
     let gLoki := withRedMana gLoki ⟨0⟩ 1
     gCap.canActivate ⟨0⟩ (namedPermanent gCap "Mjölnir, Hammer of Thor") ab &&
       !gLoki.canActivate ⟨0⟩ (namedPermanent gLoki "Mjölnir, Hammer of Thor") ab &&
       (let g := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
        let g := addPermanent g captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
        let g := addPermanent g lokiGodOfMischief ⟨0⟩ ⟨0⟩
        let g := withRedMana g ⟨0⟩ 1
        let hammer := namedPermanent g "Mjölnir, Hammer of Thor"
        let cap := namedPermanent g "Captain America, Super-Soldier"
        let loki := namedPermanent g "Loki, God of Mischief"
        let gEq := mustApply g ⟨0⟩ (.activate hammer.id 1)
        match gEq.pending, gEq.objectAwaitingTargets with
        | .chooseTargets ⟨0⟩, some awaiting =>
          let legal := gEq.legalProposedTargets ⟨0⟩ awaiting
          legal.contains (Target.permanent cap.id) &&
            !legal.contains (Target.permanent loki.id) &&
            (match gEq.apply ⟨0⟩ (.target (Target.permanent loki.id)) with
             | .error msg => mentions msg "Illegal target"
             | .ok _ => false)
        | _, _ => false) &&
       (let g := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
        let g := addPermanent g lokiGodOfMischief ⟨0⟩ ⟨0⟩
        let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
        let hammer := namedPermanent g "Mjölnir, Hammer of Thor"
        let loki := namedPermanent g "Loki, God of Mischief"
        let serum := namedPermanent g "Super-Soldier Serum"
        let g := g.attachSourceTo serum loki
        let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchEnchantedAttachEquipment)
          (some (namedPermanent g "Super-Soldier Serum").id)
          #[Target.permanent hammer.id]
        (namedPermanent g "Mjölnir, Hammer of Thor").attachedTo == some loki.id)) &&
    (mshRuling 471).comment.contains "isn't worthy" &&
    (mshRuling 472).comment.contains "Equip worthy"

#guard equipWorthyOk

/-!
## 672, 699 — Vibranium tokens
-/

def vibraniumTokenOk : Bool :=
  let g := afterDraw.createKindTokens ⟨0⟩ .vibranium 1
  let o := namedPermanent g "Vibranium"
  o.printed.isToken && o.printed.hasSubtype .vibranium &&
    KeywordAbility.hasIndestructible o.printed.keywords &&
    g.hasIndestructible o &&
    (mshRuling 672).comment.contains "predefined token" &&
    (mshRuling 699).comment.contains "isn't a nonartifact spell"

#guard vibraniumTokenOk

def vibraniumManaOk : Bool :=
  let g := afterDraw.createKindTokens ⟨0⟩ .vibranium 1
  let o := namedPermanent g "Vibranium"
  match g.tapForMana ⟨0⟩ o.id .colorless with
  | .error _ => false
  | .ok g =>
    let pool := (g.player ⟨0⟩).manaPool
    pool.cantNonartifact == 1 &&
      !pool.canPay (ManaCost.ofGeneric 1) (ManaSpend.forSpell (types := #[.creature])) &&
      pool.canPay (ManaCost.ofGeneric 1) (ManaSpend.forSpell (types := #[.artifact])) &&
      pool.canPay (ManaCost.ofGeneric 1)

#guard vibraniumManaOk

/-- Ruling 515 / 274 / 281: one shield counter prevents one damage or destroy. -/
def shieldPreventsDestroyOk : Bool :=
  let g := mshEnter afterDraw captainAmericaSuperSoldier
  let o := namedPermanent g "Captain America, Super-Soldier"
  let g := g.destroyPermanent o
  g.battlefield.any (fun x => x.name == "Captain America, Super-Soldier") &&
    (namedPermanent g "Captain America, Super-Soldier").status.shield == 0 &&
    (mshRuling 626).comment.contains "isn't the same as regenerating" &&
    (mshRuling 633).comment.contains "sacrificing"

#guard shieldPreventsDestroyOk

/-- Ruling 397 / 161: {X} is 0 off the stack. -/
def xOffStackIsZeroOk : Bool :=
  photonBlastBarrage.manaCost.symbols.any (fun
    | .x => true
    | _ => false) &&
    photonBlastBarrage.manaValue == 2 &&
    ((mshRuling 397).comment.contains "X is 0" ||
      (mshRuling 513).comment.contains "X is 0")

#guard xOffStackIsZeroOk

/-- Ruling 159 / 158: an exiled token ceases to exist. -/
def tokenExileCeasesToExistOk : Bool :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ treasureToken
  let (g, _) := g.move tok.id .exile none
  let g := g.checkSBA
  !g.objects.any (fun o => o.name == "Treasure") &&
    g.log.any (fun s => mentions s "ceases to exist") &&
    (mshRuling 159).comment.contains "cease to exist" &&
    (mshRuling 149).comment.contains "ceases to exist"

#guard tokenExileCeasesToExistOk

/-!
## 456, 480, 689, 693–694 — Power-up interactions
-/

/-- Ruling 456: Bold Biochemist's power-up still draws if it has left. -/
def boldBiochemistDrawsAfterLeaveOk : Bool :=
  let g := addPermanent afterDraw boldBiochemist ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Bold Biochemist"
  let hand0 := (g.player ⟨0⟩).hand.size
  let (g, _) := g.move o.id (.graveyard ⟨0⟩) none
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.plusOneAndDraw 1 2) #[] (some o.id)
  (g.player ⟨0⟩).hand.size == hand0 + 2 &&
    !g.battlefield.any (fun x => x.name == "Bold Biochemist") &&
    (mshRuling 456).comment.contains "you'll still draw two cards"

#guard boldBiochemistDrawsAfterLeaveOk

/-- Ruling 480: Hulk reduces only generic mana on other creatures' power-up. -/
def hulkPowerUpGenericOnlyOk : Bool :=
  let g := addPermanent afterDraw hulkGammaGoliath ⟨0⟩ ⟨0⟩
  let g := addPermanent g aerialDoombot ⟨0⟩ ⟨0⟩
  let bot := namedPermanent g "Aerial Doombot"
  let ab := bot.printed.activatedAbilities[0]!
  let cost := g.activationManaCost ⟨0⟩ ab (some bot)
  cost.coloredCount .blue == 1 &&
    cost.manaValue == ab.cost.mana.manaValue - 3 &&
    (mshRuling 480).comment.contains "only the amount of generic mana"

#guard hulkPowerUpGenericOnlyOk

/-- Ruling 689 / 342: Wonder Man lets each power-up be activated twice,
including his own. -/
def wonderManExtraPowerUpOk : Bool :=
  let g := addPermanent afterDraw wonderManHollywoodHero ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Wonder Man, Hollywood Hero"
  let ab := o.printed.activatedAbilities[0]!
  g.powerUpActivationLimit ⟨0⟩ == 2 &&
    g.canActivate ⟨0⟩ o ab &&
    (let g := g.record (GameEvent.abilityActivated g.turnNumber o.id (g.snapshot o) ⟨0⟩
       (.nonMana none false true false))
     let o := namedPermanent g "Wonder Man, Hollywood Hero"
     g.canActivate ⟨0⟩ o ab &&
       (let g := g.record (GameEvent.abilityActivated g.turnNumber o.id (g.snapshot o) ⟨0⟩
          (.nonMana none false true false))
        !g.canActivate ⟨0⟩ (namedPermanent g "Wonder Man, Hollywood Hero") ab)) &&
    (mshRuling 689).comment.contains "twice rather than once" &&
    (mshRuling 694).comment.contains "own power-up ability"

#guard wonderManExtraPowerUpOk

/-- Ruling 693: each Wonder Man adds one extra activation. -/
def twoWonderMenThreeActivationsOk : Bool :=
  let g := addPermanent afterDraw wonderManHollywoodHero ⟨0⟩ ⟨0⟩
  let g := addPermanent g wonderManHollywoodHero ⟨0⟩ ⟨0⟩
  let n :=
    (g.permanentsOf ⟨0⟩).filter g.grantsExtraPowerUp |>.size
  n == 2 &&
    g.powerUpActivationLimit ⟨0⟩ == 3 &&
    (mshRuling 693).comment.contains "two of him"

#guard twoWonderMenThreeActivationsOk

/-!
## 380, 390, 396, 398, 404, 413, 416–418, 420, 427–428, 436, 440, 444,
## 481, 505–507, 514, 520, 528, 665 — Shared CR on MSH cards
-/

def mdfcPlayFaceOk : Bool :=
  let g := addToHand afterDraw bruceBanner ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Bruce Banner"
  g.canCast ⟨0⟩ card &&
    g.objectManaValue card == 1 &&
    bruceBanner.manaValue <= 2 &&
    theIncredibleHulk.manaValue > 2 &&
    (mshRuling 380).comment.contains "face you're playing"

#guard mdfcPlayFaceOk

def activatedVsTriggeredWordingOk : Bool :=
  aerialDoombot.activatedAbilities.any (·.isPowerUp) &&
    claimTheKingdom.triggeredAbilities.size > 0 &&
    (mshRuling 390).comment.contains "colon" &&
    (mshRuling 417).comment.contains "when"

#guard activatedVsTriggeredWordingOk

def equipmentTapIndependentOk : Bool :=
  let g := addPermanent afterDraw captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
  let g := addPermanent g captainAmericaSShield ⟨0⟩ ⟨0⟩
  let cap := namedPermanent g "Captain America, Super-Soldier"
  let sh := namedPermanent g "Captain America's Shield"
  let g := g.attachSourceTo sh cap
  let cap := namedPermanent g "Captain America, Super-Soldier"
  let g := setTapped g cap.id true
  let sh := namedPermanent g "Captain America's Shield"
  !sh.status.tapped &&
    (mshRuling 396).comment.contains "doesn't become tapped"

#guard equipmentTapIndependentOk

def xZeroWithoutPayingOk : Bool :=
  let g := addToHand afterDraw photonBlastBarrage ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Photon Blast Barrage"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  let card := g.object! card.id
  g.playManaCost card photonBlastBarrage == ManaCost.zero &&
    (mshRuling 398).comment.contains "choose 0"

#guard xZeroWithoutPayingOk

def copyKeepsXAndIsNotCastOk : Bool :=
  let (g, src) := afterDraw.allocObject photonBlastBarrage ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber src.id (x := some 3))
  let g := (g.copyStackSpellWithId (g.object! src.id) ⟨0⟩).1
  let copies := g.objects.filter (fun o =>
    o.name == "Photon Blast Barrage" && o.zone == .stack && o.isCopy)
  copies.size == 1 && copies[0]!.chosenX == some 3 &&
    copies[0]!.isCopy &&
    (mshRuling 404).comment.contains "same value of X" &&
    (mshRuling 413).comment.contains "not \"cast.\"" &&
    (mshRuling 420).comment.contains "additional costs for the copy"

#guard copyKeepsXAndIsNotCastOk

def totalCostIncludesAdditionalOk : Bool :=
  helicarrierStrike.teamwork == some 2 &&
    helicarrierStrike.manaCost.manaValue == 1 &&
    (mshRuling 416).comment.contains "total cost of a spell" &&
    (mshRuling 418).comment.contains "additional costs" &&
    (mshRuling 665).comment.contains "total cost of a spell"

#guard totalCostIncludesAdditionalOk

def creatureAndArtifactSourceOk : Bool :=
  let g := addPermanent afterDraw echoPerceptiveProdigy ⟨0⟩ ⟨0⟩
  let g := addPermanent g shangChiMasterOfKungFu ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g theMindStone ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let stone := namedPermanent g "The Mind Stone"
  let shang := namedPermanent g "Shang-Chi, Master of Kung Fu"
  let (g, bearAb) := g.putStackAbility bears ⟨0⟩
    (abilityEffect := some (Effect.abilityDraw 1))
  let (g, stoneAb) := g.putStackAbility stone ⟨0⟩
    (abilityEffect := some (Effect.abilityDraw 1))
  let creatureLegal :=
    g.legalTargetsForSpec ⟨0⟩ (.stackAbilityFromSource .creature)
  let artifactLegal :=
    g.legalTargetsForSpec ⟨0⟩ (.stackAbilityFromSource .artifact)
  let gMana :=
    mustApply (g.applyAbilityEffect ⟨0⟩ (Effect.addTwoAnyColorCreatureSources) #[] (some shang.id))
      ⟨0⟩ (.chooseMode 4)
  let pool := (gMana.player ⟨0⟩).manaPool
  creatureLegal.contains (Target.card bearAb.id) &&
    !creatureLegal.contains (Target.card stoneAb.id) &&
    artifactLegal.contains (Target.card stoneAb.id) &&
    !artifactLegal.contains (Target.card bearAb.id) &&
    echoPerceptiveProdigy.activatedAbilities[0]!.effect.targetSpec ==
      .stackAbilityFromSource .creature &&
    pool.creatureGreen == 2 &&
    !pool.canPay (ManaCost.ofGeneric 2) &&
    pool.canPay (ManaCost.ofGeneric 2) (ManaSpend.forAbility (sourceTypes := #[.creature])) &&
    paidOk gMana (dummyProposal gMana .activatedAbility bears (ManaCost.ofGeneric 2)) &&
    reversedPay gMana (dummyProposal gMana .activatedAbility stone (ManaCost.ofGeneric 2)) &&
    (let gGy := addToGraveyard gMana grizzlyBears ⟨0⟩
     let gy := graveyardCardNamed gGy ⟨0⟩ "Grizzly Bears"
     paidOk gGy (dummyProposal gGy .activatedAbility gy (ManaCost.ofGeneric 2))) &&
    (let (gSp, spell) := gMana.allocObject grizzlyBears ⟨0⟩ .stack (some ⟨0⟩)
     reversedPay gSp (dummyProposal gSp .spell spell (ManaCost.ofGeneric 2))) &&
    (mshRuling 427).comment.contains "creature source" &&
    (mshRuling 428).comment.contains "creature" &&
    (mshRuling 440).comment.contains "artifact source"

#guard creatureAndArtifactSourceOk

def poisonTenLosesOk : Bool :=
  let g := afterDraw.addPlayerCounters ⟨0⟩ .poison 10
  let g := g.checkSBA
  (g.player ⟨0⟩).lost &&
    g.log.any (fun s => mentions s "poison") &&
    (mshRuling 436).comment.contains "ten or more poison"

#guard poisonTenLosesOk

def copiesYouDontCastCeaseOk : Bool :=
  let (g, src) := afterDraw.allocObject helicarrierStrike ⟨0⟩ .stack (some ⟨0⟩)
  let g := (g.copyStackSpellWithId src ⟨0⟩).1
  let copy := (g.objects.filter (fun o => o.isCopy))[0]!
  let (g, _) := g.move copy.id .exile none
  let g := g.checkSBA
  !g.objects.any (fun o => o.isCopy) &&
    (mshRuling 444).comment.contains "cease to exist"

#guard copiesYouDontCastCeaseOk

def hybridBlackCountsOk : Bool :=
  bullseyeDeathDealer.manaCost.symbolsIncludingColor .black == 1 &&
    ghostSpectralSaboteur.manaCost.symbolsIncludingColor .black == 1 &&
    baronHelmutZemo.manaCost.symbolsIncludingColor .black == 3 &&
    lightningBolt.manaCost.symbolsIncludingColor .black == 0 &&
    (let g15 :=
      (List.range 15).foldl (fun g _ => addToGraveyard g bullseyeDeathDealer ⟨0⟩)
        afterDraw
     let ids15 :=
       g15.objects.filter (fun o =>
         o.name == "Bullseye, Death Dealer" && o.zone == .graveyard ⟨0⟩) |>.map (·.id)
     g15.canPayZemoBoast ⟨0⟩ ids15 &&
       g15.zemoBoastBlackSymbols ids15 == 15) &&
    (let g14 :=
      (List.range 14).foldl (fun g _ => addToGraveyard g bullseyeDeathDealer ⟨0⟩)
        afterDraw
     let ids14 :=
       g14.objects.filter (fun o =>
         o.name == "Bullseye, Death Dealer" && o.zone == .graveyard ⟨0⟩) |>.map (·.id)
     !g14.canPayZemoBoast ⟨0⟩ ids14 &&
       g14.zemoBoastBlackSymbols ids14 == 14) &&
    (let gMix := addToGraveyard afterDraw lightningBolt ⟨0⟩
     let gMix :=
       (List.range 14).foldl (fun g _ => addToGraveyard g bullseyeDeathDealer ⟨0⟩)
         gMix
     let idsMix :=
       gMix.objects.filter (fun o =>
         o.zone == .graveyard ⟨0⟩) |>.map (·.id)
     !gMix.canPayZemoBoast ⟨0⟩ idsMix) &&
    (mshRuling 481).comment.contains "Hybrid mana symbols that include black"

#guard hybridBlackCountsOk

def xIsZeroInZonesOk : Bool :=
  let g := addToHand afterDraw photonBlastBarrage ⟨0⟩
  let g := addToGraveyard g photonBlastBarrage ⟨0⟩
  let g := addToLibraryTop g photonBlastBarrage ⟨0⟩
  let g := addPermanent g photonBlastBarrage ⟨0⟩ ⟨0⟩
  let hand := handCardNamed g ⟨0⟩ "Photon Blast Barrage"
  let gy :=
    match g.objects.find? (fun o =>
      o.name == "Photon Blast Barrage" && o.zone == .graveyard ⟨0⟩) with
    | some o => o
    | none => hand
  let lib :=
    match g.objects.find? (fun o =>
      o.name == "Photon Blast Barrage" && match o.zone with | .library _ => true | _ => false) with
    | some o => o
    | none => hand
  let bf := namedPermanent g "Photon Blast Barrage"
  g.objectManaValue hand == 2 &&
    g.objectManaValue gy == 2 &&
    g.objectManaValue lib == 2 &&
    g.objectManaValue bf == 2 &&
    (mshRuling 397).comment.contains "X is 0" &&
    (mshRuling 505).comment.contains "X is 0" &&
    (mshRuling 506).comment.contains "X is 0" &&
    (mshRuling 507).comment.contains "X is 0" &&
    (mshRuling 513).comment.contains "X is 0" &&
    (mshRuling 514).comment.contains "X is 0" &&
    (mshRuling 520).comment.contains "value chosen for X"

#guard xIsZeroInZonesOk

/-- Ruling 528: tapping an already-tapped creature is not becoming tapped. -/
def tapAlreadyTappedOk : Bool :=
  let g := addPermanent afterDraw captainAmericaLivingLegend ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Captain America, Living Legend"
  let g := setTapped g o.id true
  let o := g.object! o.id
  let g := g.becomeTapped o
  let o2 := g.object! o.id
  o.status.tapped && o2.status.tapped &&
    logContains g "already tapped" &&
    !logContains g "becomes tapped" &&
    (mshRuling 528).comment.contains "already tapped"

#guard tapAlreadyTappedOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (360, "Power-up"),
  (363, "cast using teamwork"),
  (382, "Plan is an enchantment type")
] == none

end Mtg.Engine.MshRulingTests.ShardA

/-! ## Consolidated from `MshOracleTests1b.lean` -/

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 1b)

Parallel shard of MSH judge ruling checks.
-/

namespace Mtg.Engine.MshRulingTests.ShardB
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.Tests.Idle

/-!
## 392–89, 411, 453–454 — Exile leaves Auras and Equipment behind
-/

def exileUnattachesOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
  let g := addPermanent g captainAmericaSShield ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Super-Soldier Serum"
  let eq := namedPermanent g "Captain America's Shield"
  let g := g.attachSourceTo aura host
  let g := g.attachSourceTo eq host
  let (g, _) := g.move (namedPermanent g "Grizzly Bears").id .exile none
  let g := g.checkSBA
  let aura := namedGraveyardCard g ⟨0⟩ "Super-Soldier Serum"
  let eq := namedPermanent g "Captain America's Shield"
  aura.zone == .graveyard ⟨0⟩ &&
    eq.isOnBattlefield && eq.attachedTo.isNone &&
    (mshRuling 392).comment.contains "Equipment will become unattached" &&
    (mshRuling 89).comment.contains "remain on the battlefield" &&
    (mshRuling 453).comment.contains "Auras attached" &&
    (mshRuling 454).comment.contains "Equipment attached"

#guard exileUnattachesOk

def returnedIsNewObjectOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let old := namedPermanent g "Grizzly Bears"
  let oldId := old.id
  let g := (g.recordPutCounters old.id .plusOnePlusOne 2).markAttacking old.id
  let (g, _) := g.move oldId .exile none
  let gy :=
    match g.objects.find? (fun o => o.name == "Grizzly Bears") with
    | some o => o
    | none => old
  let (g, newId) := g.putOntoBattlefield gy.id ⟨0⟩
  let back := g.object! newId
  back.id != oldId &&
    back.status.plusOnePlusOne == 0 &&
    !back.status.attacking &&
    (mshRuling 411).comment.contains "new object"

#guard returnedIsNewObjectOk

/-!
## 21, 422, 431–432, 435, 438–439, 464 — Landfall / once each turn / attacks
-/

def landfallEachAbilityOk : Bool :=
  let g := mshEnter afterDraw claimTheKingdom
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := settle (mshEnter g forest) 24
  (namedPermanent g "Claim the Kingdom").status.plan == 1 &&
    (mshRuling 21).comment.contains "each landfall ability"

#guard landfallEachAbilityOk

/-- Ruling 422: declining the optional connive does not lock the ability;
choosing it does, and already-stacked instances then do nothing. -/
def onceEachTurnConniveWordingOk : Bool :=
  let villainWait (g : Game) : Nat :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.anotherSubtypeYouControlEnters .villain)).size
  let enterVillain (g : Game) (c : CardDef) : Game :=
    let (g, obj) := g.allocObject c ⟨0⟩ (.outside ⟨0⟩) none
    let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
    g.afterPermanentEnters (g.object! newId)
  let g0 := addPermanent afterDraw baronStruckerHYDRAOverlord ⟨0⟩ ⟨0⟩
  let struckerId := (namedPermanent g0 "Baron Strucker, HYDRA Overlord").id
  let g := enterVillain g0 redGuardianSuperSoldier
  let rg := namedPermanent g "Red Guardian, Super-Soldier"
  let w1 := villainWait g
  let strucker := namedPermanent g "Baron Strucker, HYDRA Overlord"
  w1 == 1 &&
    !g.optionalOnceUsedThisTurn strucker.id &&
    (let gAsk := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainConniveOnce)
       (some struckerId)
     match gAsk.pending with
     | .resolutionChoice ⟨0⟩ (.chooseBool _ none 1 _ .interp (some src) _) =>
       src == struckerId && gAsk.topInterp?.bind (·.ctx.triggerSubjectId) == some rg.id &&
         (let gDec := mustApply gAsk ⟨0⟩ .decline
          let strucker := namedPermanent gDec "Baron Strucker, HYDRA Overlord"
          !gDec.optionalOnceUsedThisTurn strucker.id &&
            (gDec.player ⟨0⟩).hand.size == (g.player ⟨0⟩).hand.size &&
            (let g2 := enterVillain gDec baronHelmutZemo
             villainWait g2 == w1 + 1))
     | _ => false) &&
    (let hand0 := (g.player ⟨0⟩).hand.size
     let gAsk := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainConniveOnce)
       (some struckerId) #[Target.permanent rg.id]
     match gAsk.pending with
     | .resolutionChoice ⟨0⟩ (.chooseBool _ none 1 _ .interp (some _) _) =>
       let gYes := mustApply gAsk ⟨0⟩ .accept
       let strucker := namedPermanent gYes "Baron Strucker, HYDRA Overlord"
       gYes.optionalOnceUsedThisTurn strucker.id &&
         (gYes.player ⟨0⟩).hand.size == hand0 + 1 &&
         (let wYes := villainWait gYes
          let g3 := enterVillain gYes baronHelmutZemo
          villainWait g3 == wYes) &&
         (let gNo := gYes.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainConniveOnce)
            (some struckerId) #[Target.permanent rg.id]
          (gNo.player ⟨0⟩).hand.size == (gYes.player ⟨0⟩).hand.size &&
            gNo.log.any (fun s => mentions s "no effect"))
     | _ => false) &&
    (mshRuling 422).comment.contains "Do this only once each turn"

#guard onceEachTurnConniveWordingOk

def enterAttackingNotDeclaredOk : Bool :=
  let g := addPermanent afterDraw baronHelmutZemo ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Baron Helmut Zemo"
  let g := g.markAttacking o.id
  !g.canActivateBoast (namedPermanent g "Baron Helmut Zemo") &&
    (mshRuling 438).comment.contains "never declared as an attacking creature" &&
    (mshRuling 439).comment.contains "never declared" &&
    (mshRuling 464).comment.contains "enter attacking"

#guard enterAttackingNotDeclaredOk

def attacksAloneWordingOk : Bool :=
  (mshRuling 431).comment.contains "attacks alone" &&
    (mshRuling 432).comment.contains "declare attackers step" &&
    (mshRuling 435).comment.contains "currently attacking"

#guard attacksAloneWordingOk

/-!
## 561–571 — Illegal targets cause the spell or ability to do nothing
-/

/-- Rulings 209–219: an illegal creature target fizzles the whole spell or
ability, including untargeted extras (life, draw, surveil, exile, damage). -/
def illegalTargetDoesNothingOk : Bool :=
  let g0 := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let (gGone, _) := g0.move bears.id (.graveyard ⟨0⟩) none
  let gone := #[Target.permanent bears.id]
  let hand0 := (gGone.player ⟨0⟩).hand.size
  let life0 := (gGone.player ⟨0⟩).life
  let lib0 := (gGone.player ⟨0⟩).library.size
  let plan0 :=
    let g := addPermanent gGone claimTheKingdom ⟨0⟩ ⟨0⟩
    (namedPermanent g "Claim the Kingdom").status.plan
  let gDepower := gGone.applyEffect ⟨0⟩ (Effect.pumpThenDraw (-4) 0) gone
  let gHour := gGone.applyEffect ⟨0⟩ (Effect.destroyCreatureSurveil) gone
  let gPym := gGone.applyEffect ⟨0⟩ (Effect.grantVigilanceUnblockable) gone
  let gCrescendo :=
    gGone.applyEffect ⟨0⟩ (Effect.pumpThenExileTopPlay 3 1) gone
  let gRepulsor :=
    gGone.applyEffect ⟨0⟩ (Effect.dealDamageThenControllerIfTeamwork 5 2) gone
  let gCruel :=
    gGone.applyEffect ⟨0⟩ (Effect.exileCreatureMvAtMostOrAnyIfTeamwork 3 3) gone
  let gCrowd :=
    gGone.applyAbilityEffect ⟨0⟩ (Effect.pumpAttackingAloneGainLife) gone
  let gLandfall :=
    let g := addPermanent gGone claimTheKingdom ⟨0⟩ ⟨0⟩
    let plan := namedPermanent g "Claim the Kingdom"
    g.applyTriggeredAbility ⟨0⟩ (.onLandYouControlEntersPlusOneAndPlan) (some plan.id)
      gone
  let gAbsorb :=
    let g := addPermanent gGone absorbingMan ⟨0⟩ ⟨0⟩
    g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepCopyAbsorbingMan)
      (some (namedPermanent g "Absorbing Man").id) gone
  let gTask :=
    let g := addPermanent gGone taskmasterMercenaryMimic ⟨0⟩ ⟨0⟩
    g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepCopyTaskmaster)
      (some (namedPermanent g "Taskmaster, Mercenary Mimic").id) gone
  (gDepower.player ⟨0⟩).hand.size == hand0 &&
    (gHour.player ⟨0⟩).library.size == lib0 &&
    gHour.pending == .none &&
    (gPym.player ⟨0⟩).hand.size == hand0 &&
    (gCrescendo.player ⟨0⟩).library.size == lib0 &&
    (gRepulsor.player ⟨1⟩).life == (gGone.player ⟨1⟩).life &&
    (gCruel.player ⟨0⟩).life == life0 &&
    (gCrowd.player ⟨0⟩).life == life0 &&
    (namedPermanent gLandfall "Claim the Kingdom").status.plan == plan0 &&
    !(namedPermanent gAbsorb "Absorbing Man").printed.subtypes.any (· == "Bear") &&
    !(namedPermanent gTask "Taskmaster, Mercenary Mimic").printed.subtypes.any
      (· == "Bear") &&
    (mshRuling 561).comment.contains "won't gain life" &&
    (mshRuling 562).comment.contains "Cruel Alliance" &&
    (mshRuling 563).comment.contains "Depower" &&
    (mshRuling 564).comment.contains "Hour of Defeat" &&
    (mshRuling 565).comment.contains "Pym Particles" &&
    (mshRuling 566).comment.contains "Repulsor Blast" &&
    (mshRuling 567).comment.contains "illegal target" &&
    (mshRuling 568).comment.contains "will not resolve" &&
    (mshRuling 569).comment.contains "Taskmaster" &&
    (mshRuling 570).comment.contains "landfall ability" &&
    (mshRuling 571).comment.contains "Absorbing Man"

#guard illegalTargetDoesNothingOk

/-- Giant Growth does nothing if its target has left (shared CR / ruling 180). -/
def fizzleWhenTargetLeftOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let host := namedPermanent g "Grizzly Bears"
  let (g, _) := g.move host.id (.graveyard ⟨1⟩) none
  g.legalTargets ⟨0⟩ (Effect.pump 3 3) |>.isEmpty &&
    (mshRuling 532).comment.contains "illegal target"

#guard fizzleWhenTargetLeftOk

/-!
## 386, 466, 592, 595 — Look at the top card
-/

def lookAtTopRestrictionOk : Bool :=
  let g := addPermanent afterDraw daredevilManWithoutFear ⟨0⟩ ⟨0⟩
  let g := addPermanent g ironLadDivergingDestiny ⟨0⟩ ⟨0⟩
  let g := addPermanent g kaZarOfTheSavageLand ⟨0⟩ ⟨0⟩
  g.canLookAtLibraryTop ⟨0⟩ &&
    !(g.change (.castingFromTop true)).canLookAtLibraryTop ⟨0⟩ &&
    daredevilManWithoutFear.staticAbilities.contains .mayLookAtTopAnytime &&
    ironLadDivergingDestiny.staticAbilities.contains .mayLookAtTopAnytime &&
    kaZarOfTheSavageLand.staticAbilities.contains .mayLookAtTopAnytime &&
    (mshRuling 386).comment.contains "can't look at the n" &&
    (mshRuling 466).comment.contains "look at the top card" &&
    (mshRuling 592).comment.contains "look at the top card" &&
    (mshRuling 595).comment.contains "look at the top card"

#guard lookAtTopRestrictionOk

/-!
## 672 already covered; 697–699 Vibranium spend
-/

def vibraniumSpendNotOnNonartifactOk : Bool :=
  let g := afterDraw.createKindTokens ⟨0⟩ .vibranium 1
  let vib := namedPermanent g "Vibranium"
  match g.tapForMana ⟨0⟩ vib.id .colorless with
  | .error _ => false
  | .ok g =>
    let p := (g.player ⟨0⟩).manaPool
    let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
    let g := addPermanent g theMindStone ⟨0⟩ ⟨0⟩
    let bears := namedPermanent g "Grizzly Bears"
    let stone := namedPermanent g "The Mind Stone"
    let (gArt, artSpell) := g.allocObject theMindStone ⟨0⟩ .stack (some ⟨0⟩)
    let (gBolt, bolt) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
    p.cantNonartifact == 1 &&
      !p.canPay (ManaCost.ofGeneric 1) (ManaSpend.forSpell (types := #[.creature])) &&
      p.canPay (ManaCost.ofGeneric 1) (ManaSpend.forSpell (types := #[.artifact])) &&
      p.canPay (ManaCost.ofGeneric 1) &&
      paidOk g (dummyProposal g .activatedAbility bears (ManaCost.ofGeneric 1)) &&
      paidOk g (dummyProposal g .activatedAbility stone (ManaCost.ofGeneric 1)) &&
      paidOk gArt (dummyProposal gArt .spell artSpell (ManaCost.ofGeneric 1)) &&
      reversedPay gBolt (dummyProposal gBolt .spell bolt (ManaCost.ofGeneric 1)) &&
      (mshRuling 697).comment.contains "isn't a nonartifact spell" &&
      (mshRuling 699).comment.contains "isn't a nonartifact spell"

#guard vibraniumSpendNotOnNonartifactOk

/-!
## 728 — Maximum hand size is checked only in cleanup
-/

def maxHandSizeCleanupOnlyOk : Bool :=
  let gTen := addPermanent afterDraw theTenRings ⟨0⟩ ⟨0⟩
  let gMarvel := addPermanent afterDraw msMarvelKamalaKhan ⟨0⟩ ⟨0⟩
  let gBoth := addPermanent gTen msMarvelKamalaKhan ⟨0⟩ ⟨0⟩
  let gRev := addPermanent (addPermanent afterDraw msMarvelKamalaKhan ⟨0⟩ ⟨0⟩)
    theTenRings ⟨0⟩ ⟨0⟩
  gTen.effectiveMaxHandSize ⟨0⟩ == some 10 &&
    gMarvel.effectiveMaxHandSize ⟨0⟩ == none &&
    gBoth.effectiveMaxHandSize ⟨0⟩ == none &&
    gRev.effectiveMaxHandSize ⟨0⟩ == some 10 &&
    (let g := addToHand afterDraw grizzlyBears ⟨0⟩
     let g := addToHand g grayOgre ⟨0⟩
     let g := addToHand g lightningBolt ⟨0⟩
     let before := (g.player ⟨0⟩).hand.size
     let gMain := g.discardToMaxHandSize
     let gKeep := addToHand gTen grizzlyBears ⟨0⟩
     let gKeep := addToHand gKeep grayOgre ⟨0⟩
     let gKeep := addToHand gKeep lightningBolt ⟨0⟩
     before > 7 &&
       (gMain.player ⟨0⟩).hand.size == 7 &&
       (gKeep.discardToMaxHandSize.player ⟨0⟩).hand.size == before) &&
    (mshRuling 728).comment.contains "cleanup step" &&
    (mshRuling 536).comment.contains "maximum hand size"

#guard maxHandSizeCleanupOnlyOk

/-- Ruling 640: Ms. Marvel's granted set-power overwrites a previous set P/T. -/
def msMarvelOverwritesSetPowerOk : Bool :=
  let g := addPermanent afterDraw msMarvelKamalaKhan ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Ms. Marvel, Kamala Khan"
  let g := g.createEffects #[
    .setBasePTUntilEot o.id (8, 4),
    .grantedStatic o.id .powerEqualCardsInHand
  ]
  let o := namedPermanent g "Ms. Marvel, Kamala Khan"
  let fromHand := Int.ofNat (g.player ⟨0⟩).hand.size
  g.power o == fromHand + (o.status.plusOnePlusOne : Int) &&
    (mshRuling 640).comment.contains "overwrite any previous effects"

#guard msMarvelOverwritesSetPowerOk

/-!
## Card-specific engine matches (remaining unique MSH rulings)
-/

def docSamsonExtraCountersOk : Bool :=
  let g := addPermanent afterDraw docSamsonSuperPsychiatrist ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.addPlusOnePlusOneTo bears 1
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (let g2 := addPermanent g docSamsonSuperPsychiatrist ⟨0⟩ ⟨0⟩
     let b := namedPermanent g2 "Grizzly Bears"
     let g2 := g2.addPlusOnePlusOneTo b 1
     (namedPermanent g2 "Grizzly Bears").status.plusOnePlusOne == 5) &&
    (mshRuling 517).comment.contains "that many plus one" &&
    (mshRuling 576).comment.contains "two or more effects" &&
    (mshRuling 590).comment.contains "two Doc Samsons"

#guard docSamsonExtraCountersOk

/-- Doc Samson adds one of each kind you put on a permanent you control,
including enters-with and proliferate, and not counters an opponent puts
or counters you put on their permanent. -/
def docSamsonYouPutAllKindsOk : Bool :=
  let g := addPermanent afterDraw docSamsonSuperPsychiatrist ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.addCounters bears .indestructible 1
  let g := g.addCounters (g.object! bears.id) .burden 1
  let g := g.addCounters (g.object! bears.id) .lifelink 1
  let g := g.applyEffect ⟨0⟩
    { targets := .creature
      body := .seq #[.permanent (.setTapped (.target 0) true),
        .permanent (.modifyCounters (.put .stun (.const 1)) (.target 0))] }
    #[.permanent bears.id]
  let marked := g.object! bears.id
  let kinds :=
    marked.status.indestructibleCounters == 2 &&
      marked.status.burden == 2 &&
      marked.status.lifelinkCounters == 2 &&
      marked.status.stun == 2
  let (gSpell, spell) := g.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
  let gOpp := gSpell.change (.pushContinuationFrame { resolvingSpell := some spell.id })
  let gOpp := gOpp.addPlusOnePlusOneTo (gOpp.object! bears.id) 1
  let opponentPuts := (gOpp.object! bears.id).status.plusOnePlusOne == 1
  let gTheirs := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let oppId :=
    ((gTheirs.battlefield.filter (fun o =>
      o.name == "Grizzly Bears" && gTheirs.controlledBy o ⟨1⟩)).map
        (fun (o : GameObject) => o.id))[0]!
  let gTheirs := gTheirs.addPlusOnePlusOneTo (gTheirs.object! oppId) 1 (byPlayer := some ⟨0⟩)
  let notTheirs := (gTheirs.object! oppId).status.plusOnePlusOne == 1
  let gPlan := addPermanent g claimTheKingdom ⟨0⟩ ⟨0⟩
  let plan := namedPermanent gPlan "Claim the Kingdom"
  let gPlan := gPlan.addCounters (gPlan.object! plan.id) .plan 1 (byPlayer := some ⟨0⟩)
  let planOk := (gPlan.object! plan.id).status.plan == 2
  let gCap := addPermanent afterDraw docSamsonSuperPsychiatrist ⟨0⟩ ⟨0⟩
  let (gCap, capObj) := gCap.allocObject captainAmericaSuperSoldier ⟨0⟩ (.outside ⟨0⟩) none
  let (gCap, capId) := gCap.putOntoBattlefield capObj.id ⟨0⟩ (summoningSick := false)
  let gCap := gCap.afterPermanentEnters (gCap.object! capId)
  let shieldOk :=
    (namedPermanent gCap "Captain America, Super-Soldier").status.shield == 2
  let gPro := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent gPro "Grizzly Bears"
  let gPro := (gPro.recordPutCounters bear.id .plusOnePlusOne 1).recordPutCounters bear.id .stun 2
  let gPro := addPermanent gPro docSamsonSuperPsychiatrist ⟨0⟩ ⟨0⟩
  let gPro := gPro.proliferateTarget ⟨0⟩ #[Target.permanent bear.id]
  let grown := gPro.object! bear.id
  let proliferateOk := grown.status.plusOnePlusOne == 3 && grown.status.stun == 4
  let gCon := addPermanent afterDraw docSamsonSuperPsychiatrist ⟨0⟩ ⟨0⟩
  let gCon := addPermanent gCon grizzlyBears ⟨0⟩ ⟨0⟩
  let gCon := addToHand gCon lightningBolt ⟨0⟩
  let gCon := gCon.applyConnive ⟨0⟩ (some (namedPermanent gCon "Grizzly Bears").id)
  let gCon := discardNamed gCon ⟨0⟩ "Lightning Bolt"
  let conniveOk := (namedPermanent gCon "Grizzly Bears").status.plusOnePlusOne == 2
  kinds && opponentPuts && notTheirs && planOk && shieldOk && proliferateOk && conniveOk &&
    (mshRuling 517).comment.contains "that many plus one" &&
    (mshRuling 590).comment.contains "plus two"

#guard docSamsonYouPutAllKindsOk

/-- Each Leader is its own replacement, so two of them draw two extra cards. -/
def leaderExtraDrawPerReplacementOk : Bool :=
  let one := addPermanent afterDraw leaderSuperGenius ⟨0⟩ ⟨0⟩
  let one := addPermanent one grizzlyBears ⟨0⟩ ⟨0⟩
  let before1 := (one.player ⟨0⟩).hand.size
  let one := one.applyConnive ⟨0⟩ (some (namedPermanent one "Grizzly Bears").id)
  let two := addPermanent afterDraw leaderSuperGenius ⟨0⟩ ⟨0⟩
  let two := addPermanent two leaderSuperGenius ⟨0⟩ ⟨0⟩
  let two := addPermanent two grizzlyBears ⟨0⟩ ⟨0⟩
  let before2 := (two.player ⟨0⟩).hand.size
  let two := two.applyConnive ⟨0⟩ (some (namedPermanent two "Grizzly Bears").id)
  (one.player ⟨0⟩).hand.size == before1 + 2 &&
    (two.player ⟨0⟩).hand.size == before2 + 3

#guard leaderExtraDrawPerReplacementOk

def namorPowerAllZonesOk : Bool :=
  let g := addPermanent afterDraw namorTheSubMariner ⟨0⟩ ⟨0⟩
  let namor := namedPermanent g "Namor the Sub-Mariner"
  g.characteristicBasePower namor == 1 &&
    (let g := addPermanent g attumaAtlanteanWarlord ⟨0⟩ ⟨0⟩
     let namor := namedPermanent g "Namor the Sub-Mariner"
     g.characteristicBasePower namor == 2 &&
       (let (g, _) := g.move namor.id (.graveyard ⟨0⟩) none
        let gy := namedGraveyardCard g ⟨0⟩ "Namor the Sub-Mariner"
        g.characteristicBasePower gy == 1)) &&
    (mshRuling 641).comment.contains "works in all zones"

#guard namorPowerAllZonesOk

def superAdaptoidPowerAllZonesOk : Bool :=
  let g := addPermanent afterDraw superAdaptoid ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Super-Adaptoid"
  g.power o == 1 &&
    (mshRuling 642).comment.contains "works in all zones"

#guard superAdaptoidPowerAllZonesOk

def iAmIronManSetsPTOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.becomeArtifactCreature44Flying)
    #[Target.permanent host.id]
  let o := namedPermanent g "Grizzly Bears"
  g.power o == 4 && g.toughness o == 4 &&
    g.isCreature o && (g.types o).any (· == .artifact) &&
    (mshRuling 482).comment.contains "overwrite any previous effects" &&
    (mshRuling 488).comment.contains "doesn't count as \"crewing\"" &&
    (mshRuling 442).comment.contains "artifact creature"

#guard iAmIronManSetsPTOk

def frozenInIceCantUntapOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g frozenInIce ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Frozen in Ice"
  let g := g.attachSourceTo aura host
  let g := setTapped g (namedPermanent g "Grizzly Bears").id true
  let host := namedPermanent g "Grizzly Bears"
  g.hostCantBecomeUntapped host &&
    (let g := g.applyEffect ⟨0⟩
       { targets := .creature, body := .permanent (.setTapped (.target 0) false) }
       #[.permanent host.id]
     (namedPermanent g "Grizzly Bears").status.tapped &&
       logContains g "can't become untapped") &&
    (mshRuling 518).comment.contains "won't untap" &&
    (mshRuling 554).comment.contains "can't be paid"

#guard frozenInIceCantUntapOk

def spiderWomanCantUntapOk : Bool :=
  let g := addPermanent afterDraw spiderWomanSecretAgent ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let wasp := namedPermanent g "Spider-Woman, Secret Agent"
  let host := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterTapOppCantUntapWhileControl)
    (some wasp.id) #[Target.permanent host.id]
  let host := namedPermanent g "Grizzly Bears"
  host.status.tapped && g.hostCantBecomeUntapped host &&
    (mshRuling 519).comment.contains "won't untap" &&
    (mshRuling 555).comment.contains "can't be paid"

#guard spiderWomanCantUntapOk

def hulklingGreaterStatOk : Bool :=
  let g := mshEnter afterDraw hulklingBurgeoningBruiser
  let (g, giantObj) := g.allocObject hillGiant ⟨0⟩ (.outside ⟨0⟩) none
  let (g, giantId) := g.putOntoBattlefield giantObj.id ⟨0⟩ (summoningSick := false)
  let g := g.afterPermanentEnters (g.object! giantId)
  let giant := namedPermanent g "Hill Giant"
  let hulkling := namedPermanent g "Hulkling, Burgeoning Bruiser"
  let fires := g.waitingTriggers.any (fun t =>
    t.source.name == "Hulkling, Burgeoning Bruiser")
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
    (some hulkling.id) #[Target.permanent giant.id]
  (namedPermanent g "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 1 &&
    fires &&
    (mshRuling 509).comment.contains "+1/+1 counters on it" &&
    (mshRuling 680).comment.contains "power to power" &&
    (mshRuling 684).comment.contains "won't trigger at all"

#guard hulklingGreaterStatOk

def hulklingSmallerDoesNotTriggerOk : Bool :=
  let g := mshEnter afterDraw hulklingBurgeoningBruiser
  let (g, botObj) := g.allocObject aerialDoombot ⟨0⟩ (.outside ⟨0⟩) none
  let (g, botId) := g.putOntoBattlefield botObj.id ⟨0⟩ (summoningSick := false)
  let g := g.afterPermanentEnters (g.object! botId)
  !g.waitingTriggers.any (fun t =>
    t.source.name == "Hulkling, Burgeoning Bruiser") &&
    (mshRuling 684).comment.contains "neither stat"

#guard hulklingSmallerDoesNotTriggerOk

def wolverineHealsOtherDamageOk : Bool :=
  let g := addPermanent afterDraw wolverineFierceFighter ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Wolverine, Fierce Fighter"
  let g := setMarkedDamage g o.id 3
  let o := namedPermanent g "Wolverine, Fierce Fighter"
  let g := g.markDamageOn o 2 "Wolverine is dealt 2 damage" (source := some (g.snapshot o))
  (namedPermanent g "Wolverine, Fierce Fighter").status.damage == 2 &&
    (mshRuling 668).comment.contains "remove all damage" &&
    (mshRuling 692).comment.contains "replacement effect"

#guard wolverineHealsOtherDamageOk

def shieldRemovesOneOk : Bool :=
  let g := addPermanent afterDraw captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Captain America, Super-Soldier"
  let g := g.recordPutCounters o.id .shield 2
  let o := namedPermanent g "Captain America, Super-Soldier"
  let g := g.markDamageOn o 5 "Cap is dealt 5 damage" (source := some (g.snapshot o))
  let o := namedPermanent g "Captain America, Super-Soldier"
  o.status.shield == 1 && o.status.damage == 0 &&
    (mshRuling 515).comment.contains "only one shield counter" &&
    (mshRuling 424).comment.contains "not keyword counters" &&
    (mshRuling 626).comment.contains "isn't the same as regenerating" &&
    (mshRuling 633).comment.contains "sacrificing"

#guard shieldRemovesOneOk

def shieldUnpreventableStillRemovesOk : Bool :=
  let g := addPermanent afterDraw captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Captain America, Super-Soldier"
  let g := g.recordPutCounters o.id .shield 1
  let o := namedPermanent g "Captain America, Super-Soldier"
  let g := g.markDamageOn o 3 "unpreventable" (unpreventable := true) (source := some (g.snapshot o))
  let o := namedPermanent g "Captain America, Super-Soldier"
  o.status.shield == 0 && o.status.damage == 3 &&
    (mshRuling 516).comment.contains "unpreventable damage" &&
    (mshRuling 434).comment.contains "unpreventable damage"

#guard shieldUnpreventableStillRemovesOk

def powerUpStillHappensIfSourceLeftOk : Bool :=
  let g := addPermanent afterDraw whiteTigerAvaAyala ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "White Tiger, Ava Ayala"
  let (g, _) := g.move o.id (.graveyard ⟨0⟩) none
  let g := g.applyAbilityEffect ⟨0⟩
    (Effect.plusOneAndCreateTigerGod) #[] (some o.id)
  g.battlefield.any (fun x => x.name == "The Tiger God") &&
    (mshRuling 690).comment.contains "you'll still create The Tiger God" &&
    (mshRuling 653).comment.contains "you'll still create" &&
    (mshRuling 670).comment.contains "You'll create" &&
    (mshRuling 613).comment.contains "each opponent will still discard"

#guard powerUpStillHappensIfSourceLeftOk

def doublePowerAndToughnessOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let p0 := g.power host
  let t0 := g.toughness host
  let g := g.applyEffect ⟨0⟩ (Effect.doublePowerAndToughness)
    #[Target.permanent host.id]
  let o := namedPermanent g "Grizzly Bears"
  g.power o == p0 + p0 && g.toughness o == t0 + t0 &&
    (mshRuling 666).comment.contains "gets +X/+Y" &&
    (mshRuling 667).comment.contains "gets +X/+Y"

#guard doublePowerAndToughnessOk

def hydraulicHelperRestrictedBlueOk : Bool :=
  let g := addPermanent afterDraw hydraulicHelper ⟨0⟩ ⟨0⟩
  let helper := namedPermanent g "Hydraulic Helper"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.addBlueCantNonartifact) #[] (some helper.id)
  let p := (g.player ⟨0⟩).manaPool
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let (gArt, artSpell) := g.allocObject theMindStone ⟨0⟩ .stack (some ⟨0⟩)
  let (gBolt, bolt) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  p.cantNonartifactBlue == 1 &&
    !p.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.instant])) &&
    p.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.artifact])) &&
    p.canPay (ManaCost.ofColor .blue) &&
    paidOk g (dummyProposal g .activatedAbility bears (ManaCost.ofColor .blue)) &&
    paidOk gArt (dummyProposal gArt .spell artSpell (ManaCost.ofColor .blue)) &&
    reversedPay gBolt (dummyProposal gBolt .spell bolt (ManaCost.ofColor .blue)) &&
    (mshRuling 697).comment.contains "isn't a nonartifact spell"

#guard hydraulicHelperRestrictedBlueOk

def copyKeepsChosenXOk : Bool :=
  let (g, src) := afterDraw.allocObject photonBlastBarrage ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber src.id (x := some 4))
  let g := g.execStack { controller := ⟨0⟩, targetSlots := #[#[.card src.id]] }
    (.copyStackObject (.target 0) (.const 1) false)
  let copies := g.objects.filter (fun o =>
    o.name == "Photon Blast Barrage" && o.zone == .stack && o.isCopy)
  copies.size == 1 && copies[0]!.chosenX == some 4 &&
    (mshRuling 467).comment.contains "same target as the original" &&
    (mshRuling 560).comment.contains "same targets unless" &&
    (mshRuling 646).comment.contains "same targets unless" &&
    (mshRuling 676).comment.contains "creates X copies" &&
    (mshRuling 620).comment.contains "creates copies even if" &&
    (mshRuling 403).comment.contains "division and number of targets" &&
    (mshRuling 405).comment.contains "same mode or modes"

#guard copyKeepsChosenXOk

def capLivingLegendFirstTapUntapsOk : Bool :=
  let g := addPermanent afterDraw captainAmericaLivingLegend ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.becomeTapped bears
  let bears := namedPermanent g "Grizzly Bears"
  bears.status.tapped && g.becameTappedThisTurn bears.id &&
    g.waitingTriggers.any (fun t =>
      t.source.name == "Captain America, Living Legend") &&
    (let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchFirstTapUntap)
       none #[]
     !(namedPermanent g "Grizzly Bears").status.tapped) &&
    (mshRuling 457).comment.contains "became tapped earlier" &&
    (mshRuling 477).comment.contains "already tapped"

#guard capLivingLegendFirstTapUntapsOk

/-- Ruling 477: Hawkeye's Bow triggers only when the equipped creature
actually changes from untapped to tapped. -/
def hawkeyeBowBecomesTappedOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g hawkeyeSBow (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let gTap := g.becomeTapped host
  let fired :=
    gTap.waitingTriggers.any (fun t => t.source.name == "Hawkeye's Bow")
  let host := namedPermanent gTap "Grizzly Bears"
  let gAgain := gTap.becomeTapped host
  let life1 := (g.player ⟨1⟩).life
  let bow := namedPermanent gTap "Hawkeye's Bow"
  let gDmg :=
    gTap.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchEquippedTappedDamage)
      (some bow.id)
  fired &&
    gAgain.waitingTriggers.size == gTap.waitingTriggers.size &&
    gAgain.log.any (fun s => mentions s "already tapped") &&
    (gDmg.player ⟨1⟩).life + 1 == life1 &&
    (mshRuling 477).comment.contains "already tapped"

#guard hawkeyeBowBecomesTappedOk

/-- Rulings 98 / 110 / 244–246 / 249 / 255 / 277: second-card triggers fire
even if the permanent entered after the first draw. -/
def secondCardDrawnAfterEnterOk : Bool :=
  let g := afterDraw.record (GameEvent.drew afterDraw.turnNumber ⟨0⟩ ⟨70⟩ 1
    (cause := .turnBased .drawStepDraw))
  let g := addPermanent g kangTemporalTyrant ⟨0⟩ ⟨0⟩
  let g := addPermanent g kidLoki ⟨0⟩ ⟨0⟩
  let g := g.draw ⟨0⟩ 1
  g.waitingTriggers.any (fun t => t.source.name == "Kang, Temporal Tyrant") &&
    g.waitingTriggers.any (fun t => t.source.name == "Kid Loki") &&
    (mshRuling 451).comment.contains "second card" &&
    (mshRuling 463).comment.contains "second card" &&
    (mshRuling 596).comment.contains "second card" &&
    (mshRuling 597).comment.contains "second card" &&
    (mshRuling 598).comment.contains "second card" &&
    (mshRuling 601).comment.contains "second card" &&
    (mshRuling 607).comment.contains "second card" &&
    (mshRuling 629).comment.contains "second card"

#guard secondCardDrawnAfterEnterOk

/-- Ruling 450: Kid Loki hexproof applies to creatures that got +1/+1 earlier. -/
def kidLokiHexproofAfterCountersOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.addPlusOnePlusOneTo bears 1
  let bears := namedPermanent g "Grizzly Bears"
  !g.hasHexproof bears &&
    (let g := addPermanent g kidLoki ⟨0⟩ ⟨0⟩
     let bears := namedPermanent g "Grizzly Bears"
     g.hasHexproof bears &&
       (mshRuling 450).comment.contains "Kid Loki")

#guard kidLokiHexproofAfterCountersOk

/-- Rulings 149 / 141: leave-before-resolve exile does nothing. -/
def leaveBeforeResolveExileOk : Bool :=
  let g := addPermanent afterDraw webUp ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let web := namedPermanent g "Web Up"
  let bears := namedPermanent g "Grizzly Bears"
  let (g, _) := g.move web.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterExileOppNonlandUntilLeaves
    (some web.id) #[Target.permanent bears.id]
  onBattlefield g "Grizzly Bears" &&
    !g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    (let g := addPermanent afterDraw superVillainLockup ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
     let lock := namedPermanent g "Super Villain Lockup"
     let bears := namedPermanent g "Grizzly Bears"
     let (g, _) := g.move lock.id (.graveyard ⟨0⟩) none
     let g := g.applyTriggeredAbility ⟨0⟩ .onEnterExileOppTappedUntilLeaves
       (some lock.id) #[Target.permanent bears.id]
     onBattlefield g "Grizzly Bears" &&
       !g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile)) &&
    (mshRuling 502).comment.contains "won't be exiled" &&
    (mshRuling 494).comment.contains "won't be exiled"

#guard leaveBeforeResolveExileOk

/-- Ruling 485 / 204 / 225: Cloak and Dagger still reveal if they left. -/
def cloakAndDaggerRevealIfLeftOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let g := addPermanent g cloakAndDaggerEntwined ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let cloak := namedPermanent g "Cloak and Dagger, Entwined"
  let bears := namedPermanent g "Grizzly Bears"
  let (g, _) := g.move cloak.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ cloakAndDaggerEntwined.triggeredAbilities[0]!
    (some cloak.id) #[Target.player ⟨1⟩, Target.permanent bears.id]
  logContains g "reveals their hand" &&
    onBattlefield g "Grizzly Bears" &&
    !g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    (mshRuling 485).comment.contains "still reveal" &&
    (mshRuling 577).comment.contains "still do as much as it can"

#guard cloakAndDaggerRevealIfLeftOk

/-- Rulings 140 / 325 / 329: Secret Invasion leaving skips exile and the copy. -/
def secretInvasionLeaveOk : Bool :=
  let g := addPermanent afterDraw secretInvasion ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let aura := namedPermanent g "Secret Invasion"
  let host := namedPermanent g "Grizzly Bears"
  let tgt := namedPermanent g "Hill Giant"
  let g := g.attachSourceTo aura host
  let (g, _) := g.move aura.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterExileOtherCopyEnchanted
    (some aura.id) #[Target.permanent tgt.id]
  onBattlefield g "Hill Giant" &&
    onBattlefield g "Grizzly Bears" &&
    (namedPermanent g "Grizzly Bears").printed.name == "Grizzly Bears" &&
    (mshRuling 493).comment.contains "won't be exiled"

#guard secretInvasionLeaveOk

/-- Rulings 121 / 200 / 201 / 322: Absorbing Man copies printed values, no ETB. -/
def absorbingManCopyOk : Bool :=
  let g := addPermanent afterDraw absorbingMan ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g doctorDoom ⟨0⟩ ⟨0⟩
  let am := namedPermanent g "Absorbing Man"
  let land := namedPermanent g "Mountain"
  let doom := namedPermanent g "Doctor Doom"
  let before := g.waitingTriggers.size
  let rejected :=
    g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepCopyAbsorbingMan) (some am.id)
      #[Target.permanent doom.id]
  let g := g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepCopyAbsorbingMan) (some am.id)
    #[Target.permanent land.id]
  let am := namedPermanent g "Absorbing Man"
  !rejected.isLand (namedPermanent rejected "Absorbing Man") &&
    g.name am == "Absorbing Man" &&
    g.power am == 4 &&
    g.isCreature am &&
    g.isLand am &&
    !am.printed.isLand &&
    (g.copyRestore am).isSome &&
    g.copyUntilNextTurn am &&
    g.waitingTriggers.size == before &&
    (mshRuling 474).comment.contains "exactly what was printed" &&
    (mshRuling 674).comment.contains "neither entering nor leaving"

#guard absorbingManCopyOk

/-- Rulings 122 / 196 / 198 / 326: Taskmaster copies a creature or graveyard card. -/
def taskmasterCopyOk : Bool :=
  let g := addPermanent afterDraw taskmasterMercenaryMimic ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let tm := namedPermanent g "Taskmaster, Mercenary Mimic"
  let giant := namedPermanent g "Hill Giant"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepCopyTaskmaster) (some tm.id)
    #[Target.permanent giant.id]
  let tm := namedPermanent g "Taskmaster, Mercenary Mimic"
  g.name tm == "Taskmaster, Mercenary Mimic" &&
    some (g.power tm) == hillGiant.powerValue &&
    g.copyUntilNextTurn tm &&
    (let g2 := addPermanent afterDraw taskmasterMercenaryMimic ⟨0⟩ ⟨0⟩
     let g2 := addPermanent g2 hillGiant ⟨1⟩ ⟨1⟩
     let giant := namedPermanent g2 "Hill Giant"
     let (g2, _) := g2.move giant.id (.graveyard ⟨1⟩) none
     let gy := namedGraveyardCard g2 ⟨1⟩ "Hill Giant"
     let tm := namedPermanent g2 "Taskmaster, Mercenary Mimic"
     let g2 := g2.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepCopyTaskmaster)
       (some tm.id) #[Target.card gy.id]
     some (g2.power (namedPermanent g2 "Taskmaster, Mercenary Mimic")) ==
       hillGiant.powerValue) &&
    (mshRuling 475).comment.contains "exactly what was printed" &&
    (mshRuling 678).comment.contains "neither entering nor leaving"

#guard taskmasterCopyOk

/-- Rulings 120 / 188 / 193 / 194 / 330: Shuri copies until EOT and isn't legendary. -/
def shuriCopyUntilEotOk : Bool :=
  let g := addPermanent afterDraw shuriWakandanInventor ⟨0⟩ ⟨0⟩
  let g := addPermanent g aerialDoombot ⟨0⟩ ⟨0⟩
  let g := addPermanent g sHIELDDeploymentDrone ⟨0⟩ ⟨0⟩
  let destId := (namedPermanent g "Aerial Doombot").id
  let src := namedPermanent g "S.H.I.E.L.D. Deployment Drone"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.copyArtifactYouControlNotLegendary)
    #[Target.permanent destId, Target.permanent src.id]
  let dest := g.object! destId
  g.name dest == "S.H.I.E.L.D. Deployment Drone" &&
    g.copyUntilEot dest &&
    !g.isLegendary dest &&
    (g.copyRestore dest).isSome &&
    ((g.copyRestore dest).getD dest.printed).name == "Aerial Doombot" &&
    (let g := g.clearEOT
     g.name (g.object! destId) == "Aerial Doombot") &&
    (let g2 := addPermanent afterDraw shuriWakandanInventor ⟨0⟩ ⟨0⟩
     let g2 := addPermanent g2 aerialDoombot ⟨0⟩ ⟨0⟩
     let dest := namedPermanent g2 "Aerial Doombot"
     let destName := dest.printed.name
     let g2 := g2.applyAbilityEffect ⟨0⟩ (Effect.copyArtifactYouControlNotLegendary)
       #[Target.permanent dest.id]
     g2.name (g2.object! dest.id) == destName) &&
    (mshRuling 473).comment.contains "exactly what was printed" &&
    (mshRuling 540).comment.contains "won't have any effect" &&
    (mshRuling 682).comment.contains "neither entering nor leaving"

#guard shuriCopyUntilEotOk

/-- Rulings 197 / 199 / 325: Secret Invasion copies until the Aura leaves. -/
def secretInvasionCopyOk : Bool :=
  let g := addPermanent afterDraw secretInvasion ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let aura := namedPermanent g "Secret Invasion"
  let host := namedPermanent g "Grizzly Bears"
  let tgt := namedPermanent g "Hill Giant"
  let g := g.attachSourceTo aura host
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterExileOtherCopyEnchanted
    (some aura.id) #[Target.permanent tgt.id]
  let host := g.object! host.id
  (g.copyRestore host).isSome &&
    ((g.copyRestore host).getD host.printed).name == "Grizzly Bears" &&
    g.name host == "Hill Giant" &&
    host.printed.name == "Grizzly Bears" &&
    (let aura := namedPermanent g "Secret Invasion"
     let (g, _) := g.move aura.id (.graveyard ⟨0⟩) none
     g.name (namedPermanent g "Grizzly Bears") == "Grizzly Bears") &&
    (mshRuling 677).comment.contains "exactly what was printed" &&
    (mshRuling 681).comment.contains "neither entering nor leaving"

#guard secretInvasionCopyOk

/-- Rulings 95 / 142 / 160: She-Hulk may deal the total even if she left; once. -/
def sheHulkDamageOnceOk : Bool :=
  let g := addPermanent afterDraw theSensationalSheHulk ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let she := namedPermanent g "The Sensational She-Hulk"
  let bears := namedPermanent g "Grizzly Bears"
  let giant := namedPermanent g "Hill Giant"
  let g := g.recordPutCounters giant.id .indestructible 1
  let giant := namedPermanent g "Hill Giant"
  let g := g.markDamageOn bears 3 "Bears are dealt 3 damage" (source := some (g.snapshot giant))
  g.waitingTriggers.any (fun t =>
    t.source.name == "The Sensational She-Hulk") &&
    (let (g, _) := g.move she.id (.graveyard ⟨0⟩) none
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchSheHulkRedirectOnce)
       (some she.id) #[Target.permanent giant.id]
       #[] (some 3)
     match g.pending with
     | .resolutionChoice _ (.chooseBool _ none 1 .decline .interp ..) =>
       let g := mustApply g ⟨0⟩ .accept
       let giant := namedPermanent g "Hill Giant"
       giant.status.damage == 3 &&
         g.loggedSheHulkDealtDamage &&
         (let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchSheHulkRedirectOnce)
            (some she.id) #[Target.permanent giant.id]
            #[] (some 5)
          (namedPermanent g "Hill Giant").status.damage == 3 &&
            logContains g "no effect")
     | _ => false) &&
    (mshRuling 448).comment.contains "won't trigger again that turn" &&
    (mshRuling 495).comment.contains "may still have her deal damage" &&
    (mshRuling 512).comment.contains "total amount of damage"

#guard sheHulkDamageOnceOk

/-- Rulings 34 / 40 / 47 / 61 / 62 / 302: copying a stack ability is not
casting and keeps the same source and X. -/
def copyStackAbilityOk : Bool :=
  let g := addPermanent afterDraw aerialDoombot ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Aerial Doombot"
  let (g, ab) := g.putStackAbility src ⟨0⟩
    (triggeredAbility := some (.onEnterDraw 1)) (lastKnownPower := some 4)
  let g := g.record (GameEvent.announced g.turnNumber ab.id (x := some 2))
  let origId := ab.id
  let g := g.execStack { controller := ⟨0⟩, targetSlots := #[#[.card origId]] }
    (.copyStackObject (.target 0) (.const 1) false)
  let copies := g.objects.filter (fun o =>
    o.zone == .stack && o.isCopy && o.sourceId == some src.id)
  copies.size == 1 &&
    copies[0]!.chosenX == some 2 &&
    g.lastKnownPowerOf? copies[0]!.id == some 4 &&
    copies[0]!.triggeredAbility.isSome &&
    g.stack.size == 2 &&
    g.stack.back!.objectId == copies[0]!.id &&
    (mshRuling 389).comment.contains "won't apply to copying" &&
    (mshRuling 394).comment.contains "won't cause abilities that trigger" &&
    (mshRuling 401).comment.contains "same value of X" &&
    (mshRuling 414).comment.contains "same targets as the ability" &&
    (mshRuling 415).comment.contains "resolve before the original" &&
    (mshRuling 654).comment.contains "same as the source of the original"

#guard copyStackAbilityOk

/-- Ruling 449: Worlds Within Worlds exiles creatures, then hand creatures
enter, then the exiled cards return to hands. -/
def worldsWithinWorldsOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := addToHand g aerialDoombot ⟨0⟩
  let g := addToHand g grayOgre ⟨1⟩
  let doom := handCardNamed g ⟨0⟩ "Aerial Doombot"
  let (g, spell) := g.allocObject worldsWithinWorlds ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.applyEffect ⟨0⟩ worldsWithinWorlds.spellEffect.get! #[] (sourceId := some spell.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := eligible, action := .resumeInterp, liveZone? := some .hand, .. }) =>
    eligible.contains doom.id &&
      (let g1 := mustApply g ⟨0⟩ (.choosePermanents #[doom.id])
       match g1.pending with
       | .resolutionChoice ⟨1⟩ (.chooseObjects { candidates := ogres, action := .resumeInterp, liveZone? := some .hand, .. }) =>
         ogres.any (fun id => (g1.object! id).name == "Gray Ogre") &&
           (let g2 := mustApply g1 ⟨1⟩ .decline
            g2.pending == .none &&
              g2.loggedEntered (namedPermanent g2 "Aerial Doombot").id &&
              !g2.battlefield.any (fun o => o.name == "Gray Ogre") &&
              !g2.battlefield.any (fun o => o.name == "Grizzly Bears") &&
              !g2.battlefield.any (fun o => o.name == "Hill Giant") &&
              (g2.player ⟨0⟩).hand.any (fun id => (g2.object! id).name == "Grizzly Bears") &&
              (g2.player ⟨1⟩).hand.any (fun id => (g2.object! id).name == "Hill Giant") &&
              (g2.player ⟨1⟩).hand.any (fun id => (g2.object! id).name == "Gray Ogre") &&
              g2.objects.any (fun o => o.name == "Worlds Within Worlds" && o.zone == .exile) &&
              (mshRuling 449).comment.contains "Worlds Within Worlds")
       | _ => false)
  | _ => false

#guard worldsWithinWorldsOk

/-- Ruling 484: Captain America's attack pump uses last-known toughness. -/
def capWingsLastKnownToughnessOk : Bool :=
  let g := addPermanent afterDraw captainAmericaWingsOfFreedom ⟨0⟩ ⟨0⟩
  let g := addPermanent g sheHulkJadeDefender ⟨0⟩ ⟨0⟩
  let cap := namedPermanent g "Captain America, Wings of Freedom"
  let g := g.createEffect (.pump cap.id 0 4)
  let cap := namedPermanent g "Captain America, Wings of Freedom"
  let tw := g.toughness cap
  let she0 := g.toughness (namedPermanent g "She-Hulk, Jade Defender")
  let (g, _) := g.move cap.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onAttackOthersOfSubtypeGetEqualToughness "Hero") (some cap.id)
    #[] #[] none (some tw)
  g.toughness (namedPermanent g "She-Hulk, Jade Defender") == she0 + tw &&
    (mshRuling 484).comment.contains "last existed on the battlefield" &&
    (mshRuling 662).comment.contains "determined only once"

#guard capWingsLastKnownToughnessOk

/-- Ruling 500 / 321: Viv Vision draws using last-known power if she left. -/
def vivVisionLastKnownPowerOk : Bool :=
  let g := addPermanent afterDraw vivVisionTeenSynthezoid ⟨0⟩ ⟨0⟩
  let viv := namedPermanent g "Viv Vision, Teen Synthezoid"
  let g := g.addPlusOnePlusOneTo viv 2
  let viv := namedPermanent g "Viv Vision, Teen Synthezoid"
  let pw := g.power viv
  let hand0 := (g.player ⟨0⟩).hand.size
  let (g, _) := g.move viv.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackDrawIfPower4) (some viv.id)
    #[] #[] (some pw)
  pw >= 4 &&
    (g.player ⟨0⟩).hand.size == hand0 + 1 &&
    (mshRuling 500).comment.contains "last existed on the battlefield" &&
    (mshRuling 673).comment.contains "checks Viv Vision's power only as it resolves"

#guard vivVisionLastKnownPowerOk

/-- Ruling 501: War Machine's combat pump uses last-known power. -/
def warMachineLastKnownPowerOk : Bool :=
  let g := addPermanent afterDraw warMachineLegacyOfIron ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let wm := namedPermanent g "War Machine, Legacy of Iron"
  let g := g.addPlusOnePlusOneTo wm 3
  let wm := namedPermanent g "War Machine, Legacy of Iron"
  let pw := g.power wm
  let bears := namedPermanent g "Grizzly Bears"
  let p0 := g.power bears
  let (g, _) := g.move wm.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatAnotherGetsSourcePower (some wm.id)
    #[Target.permanent bears.id] #[] (some pw)
  g.power (namedPermanent g "Grizzly Bears") == p0 + pw &&
    (mshRuling 501).comment.contains "last existed on the battlefield" &&
    (mshRuling 660).comment.contains "calculated only once"

#guard warMachineLastKnownPowerOk

/-- Leader's combat trigger connives the targeted creature, not Leader. -/
def leaderCombatConniveTargetsOtherOk : Bool :=
  let g := addPermanent afterDraw leaderSuperGenius ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToHand g lightningBolt ⟨0⟩
  let leader := namedPermanent g "Leader, Super-Genius"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatTargetYouControlConnives (some leader.id)
    #[Target.permanent bears.id]
  let g := discardNamed g ⟨0⟩ "Lightning Bolt"
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (namedPermanent g "Leader, Super-Genius").status.plusOnePlusOne == 0

#guard leaderCombatConniveTargetsOtherOk

/-- Alien Invasion creates a hasty Alien, then grows later tokens from invasion. -/
def alienInvasionCombatTokenOk : Bool :=
  let g := addPermanent afterDraw alienInvasion ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Alien Invasion"
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatCreateAlienPerInvasion (some src.id)
  let tok := namedPermanent g "Alien"
  let firstOk :=
    tok.printed.isToken && tok.status.plusOnePlusOne == 0 &&
      KeywordAbility.hasHaste tok.printed.keywords &&
      (g.staticAbilities tok).contains .attacksEachCombatIfAble &&
      (namedPermanent g "Alien Invasion").status.invasion == 1
  let src := namedPermanent g "Alien Invasion"
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatCreateAlienPerInvasion (some src.id)
  let aliens := g.battlefield.filter (fun o => o.name == "Alien")
  firstOk &&
    aliens.size == 2 &&
    aliens.any (fun o => o.status.plusOnePlusOne == 0) &&
    aliens.any (fun o => o.status.plusOnePlusOne == 1) &&
    (namedPermanent g "Alien Invasion").status.invasion == 2

#guard alienInvasionCombatTokenOk

/-- Iron Man may put Equipment from hand onto the battlefield attached to him. -/
def ironManCombatPutEquipmentOk : Bool :=
  let g := addPermanent afterDraw theInvincibleIronMan ⟨0⟩ ⟨0⟩
  let g := addToHand g hawkeyeSBow ⟨0⟩
  let iron := namedPermanent g "The Invincible Iron Man"
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatMayPutArtifactAttachEquipment
    (some iron.id)
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .putFromHand false true, .. }) =>
    let bow := handCardNamed g ⟨0⟩ "Hawkeye's Bow"
    let g := mustApply g ⟨0⟩ (.cast bow.id)
    let bow := namedPermanent g "Hawkeye's Bow"
    bow.isOnBattlefield &&
      bow.attachedTo == some iron.id &&
      g.pending == .none &&
      g.topInterp?.isNone
  | _ => false

#guard ironManCombatPutEquipmentOk

/-- Iron Man may decline the optional put. -/
def ironManCombatDeclinePutOk : Bool :=
  let g := addPermanent afterDraw theInvincibleIronMan ⟨0⟩ ⟨0⟩
  let g := addToHand g hawkeyeSBow ⟨0⟩
  let iron := namedPermanent g "The Invincible Iron Man"
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatMayPutArtifactAttachEquipment
    (some iron.id)
  let g := mustApply g ⟨0⟩ .decline
  (handCardNamed g ⟨0⟩ "Hawkeye's Bow").zone == .hand ⟨0⟩ &&
    !g.battlefield.any (fun o => o.name == "Hawkeye's Bow") &&
    g.pending == .none &&
    g.topInterp?.isNone

#guard ironManCombatDeclinePutOk

/-- Iron Man puts a non-Equipment artifact without attaching it. -/
def ironManCombatPutNonEquipmentOk : Bool :=
  let g := addPermanent afterDraw theInvincibleIronMan ⟨0⟩ ⟨0⟩
  let g := addToHand g theMindStone ⟨0⟩
  let iron := namedPermanent g "The Invincible Iron Man"
  let g := g.applyTriggeredAbility ⟨0⟩ .onCombatMayPutArtifactAttachEquipment
    (some iron.id)
  let stone := handCardNamed g ⟨0⟩ "The Mind Stone"
  let g := mustApply g ⟨0⟩ (.cast stone.id)
  let stone := namedPermanent g "The Mind Stone"
  stone.isOnBattlefield && stone.attachedTo.isNone &&
    g.topInterp?.isNone

#guard ironManCombatPutNonEquipmentOk

end Mtg.Engine.MshRulingTests.ShardB
end

/-! ## Consolidated from `InrOracleTests.lean` -/

section
/-!
# Innistrad Remastered (INR) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Innistrad Remastered* (INR) is
recorded in `uniqueOracleRulings`. Full INR catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover INR's core mechanics and
official rulings:
- **Madness (`CR 702.35a`)** (`6871`, `6880`, `6912`, `6928`, `6945`, `7017`, `7029`, `7030`):
  - Discarding a card with madness exiles it (counts as discarded, not in graveyard); madness trigger casts it ignoring sorcery timing (`Alchemist's Greeting`, `Fiery Temper`) or puts it into graveyard on decline.
  - `Falkenrath Gorger`: grants madness equal to mana cost to other Vampire cards (not itself when discarded), and cast permission persists if Gorger leaves before the trigger resolves.
- **Emerge (`CR 702.119a`)** (`6876`, `6916`, `6925`, `7014`):
  - `Abundant Maw` & `Elder Deep-Fiend`: sacrifices a creature to reduce generic mana of emerge cost by its mana value while preserving colored mana requirements.
- **Disturb (`CR 702.146a`)** (`6865`, `6881`, `6920`):
  - `Lunarch Veteran // Luminous Phantom`: cast transformed from graveyard for disturb cost, enters back-face up, and exiles instead of going to graveyard from anywhere (battlefield or countered on stack).
- **Soulbond (`CR 702.95`)** (`7011`):
  - `Deadeye Navigator`: pairs on ETB, grants flicker ability, breaks pairing immediately on exile, and re-triggers soulbond on return.
- **Exploit (`CR 702.110`)**:
  - `Overcharged Amalgam`: may sacrifice itself or another creature on ETB to counter a target spell or ability.
- **Splice onto Arcane (`CR 702.47a`)** (`6870`):
  - `Through the Breach`: cannot splice onto itself, can splice a second copy in hand onto the spell on the stack while keeping the spliced card in hand.
- **Escalate discard (`CR 702.120a`)** (`7029`):
  - `Collective Brutality`: discarding a madness card for escalate resolves the madness trigger before `Collective Brutality` resolves.
- **Siege Battles (`CR 310.12`)** (`6866`–`6869`, `6897`, `6902`, `6919`, `6963`):
  - `Invasion of Innistrad // Deluge of the Dead`: enters with 5 defense counters and opponent protector, takes damage from spells and combat, exiles and casts transformed on defeat, cannot attack/block, and 0-defense SBA without trigger sends to graveyard.
- **Meld (`CR 701.42 / 713`)**:
  - `Bruna, the Fading Light` + `Gisela, the Broken Blade` → `Brisela, Voice of Nightmares`;
  - `Graf Rats` + `Midnight Scavengers` → `Chittering Host`;
  - `Hanweir Battlements` + `Hanweir Garrison` → `Hanweir, the Writhing Township`.
- **Emrakul, the Promised End** (`7005`), **Liliana of the Veil** (`6878`), **Garruk Relentless** (`6934`),
  **Sigarda, Host of Herons** + **Killing Wave** (`6879`, `6898`, `7012`), **Vexing Devil** (`6896`),
  **Triskaidekaphobia** (`7016`), **Summary Dismissal**, **Soul Separator** (`6884`, `6889`),
  **Delver of Secrets**, **Wedding Announcement**, **Werewolves** (`Huntmaster of the Fells`, `Mayor of Avabruck` `6872`),
  **Cultivator Colossus**, **Tamiyo, Field Researcher** (`6955`), **Hermit Druid** (`7037`), and **Edgar Markov** (`6923`).
-/

namespace Mtg.Engine.InrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14747
#guard uniqueInrOracleRulingCount == 495
#guard uniqueInrOracleRulings.all (fun r => (inrRuling r.id).id == r.id)
#guard uniqueInrOracleRulings.all (fun r => r.sets.any (· == "inr"))
#guard (uniqueInrOracleRulings.filter (fun r => r.id ≥ 6865)).size == 364

end Mtg.Engine.InrRulingTests.Part1

namespace Mtg.Engine.InrRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def inrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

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

private def addLoyalty (g : Game) (name : String) (n : Nat) : Game :=
  g.addCounters (namedPermanent g name) .loyalty n

/-! ## Madness (`CR 702.35a`): `Fiery Temper`, `Alchemist's Greeting`, `Falkenrath Gorger` (`6871`, `6880`, `6912`, `6928`, `6945`, `7017`, `7029`, `7030`) -/

#guard
  -- 6871, 6880, 7017, 7030: Discarding Fiery Temper via Liliana of the Veil +1 exiles it into madness.
  -- Accepting madness casts Fiery Temper for {R} targeting P1 (20 -> 17) and puts it into GY on resolution!
  -- Declining madness puts Fiery Temper from exile into owner's graveyard.
  let g0 := addLoyalty (addPermanent inrMain lilianaOfTheVeil ⟨0⟩ ⟨0⟩) "Liliana of the Veil" 3
  let g0 := withRedMana (addToHand g0 fieryTemper ⟨0⟩) ⟨0⟩ 1
  let lili := namedPermanent g0 "Liliana of the Veil"
  let ft := handCardNamed g0 ⟨0⟩ "Fiery Temper"
  let gDisc := skipUntilPending (mustApply g0 ⟨0⟩ (.activate lili.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gEx := mustApply gDisc ⟨0⟩ (.choosePermanents #[ft.id])
  -- Immediately exiled (not in GY!) while Liliana's ability finishes
  let exiledBeforeTrigger := inExile gEx "Fiery Temper" && !inGraveyard gEx ⟨0⟩ "Fiery Temper"
  -- Madness trigger resolves -> cast choice
  let gMad := skipUntilPending gEx (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  -- Branch A: cast Fiery Temper for {R} targeting P1!
  let gCast := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let castOk := (gRes.player ⟨1⟩).life == 17 && inGraveyard gRes ⟨0⟩ "Fiery Temper"
  -- Branch B: decline madness -> moves from exile to P0's graveyard!
  let gDec := Idle.settle (mustApply gMad ⟨0⟩ .decline) 40
  let decOk := (gDec.player ⟨1⟩).life == 20 && inGraveyard gDec ⟨0⟩ "Fiery Temper" && !inExile gDec "Fiery Temper"
  exiledBeforeTrigger && castOk && decOk

#guard
  -- 6912: Casting a sorcery (`Alchemist's Greeting`) with madness ignores sorcery timing (works during P1's turn!).
  let gP1 := emptyHand (emptyHand (skipToNextTurnMain inrMain ⟨1⟩ 140) ⟨0⟩) ⟨1⟩
  let g0 := addPermanent (addPermanent (addToHand gP1 alchemistsGreeting ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    (Catalog.card "Blood" #[.artifact] ManaCost.empty #[.blood]
      "{1}, {T}, Discard a card, Sacrifice this token: Draw a card." (isToken := true)) ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToLibraryTop g0 plains ⟨0⟩) ⟨0⟩ 3
  let blood := namedPermanent g0 "Blood"
  let ag := handCardNamed g0 ⟨0⟩ "Alchemist's Greeting"
  let giant := namedPermanent g0 "Hill Giant"
  -- Activate Blood token during P1's turn (after P1 passes priority), discarding sorcery Alchemist's Greeting
  let gAct := mustApply (mustApply g0 ⟨1⟩ .pass) ⟨0⟩ (.activate blood.id 0)
  let gPaid := mustApply gAct ⟨0⟩ .pay
  let gDisc := mustApply gPaid ⟨0⟩ (.discard ag.id)
  -- Madness trigger resolves during P1's turn and casts sorcery Alchemist's Greeting for {1}{R}, killing 3/3 Hill Giant!
  let gMad := skipUntilPending gDisc (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let gCast := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply (mustApply gCast ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  !onBattlefield gRes "Hill Giant" && inGraveyard gRes ⟨0⟩ "Alchemist's Greeting"

#guard
  -- 6928, 6945: Falkenrath Gorger gives Vampire creature cards in hand madness equal to mana cost,
  -- does NOT give itself madness when discarded, and persists even if Gorger dies before the madness trigger resolves!
  let g0 := addLoyalty (addPermanent inrMain lilianaOfTheVeil ⟨0⟩ ⟨0⟩) "Liliana of the Veil" 3
  let g0 := addPermanent (addToHand g0 bloodtitheHarvester ⟨0⟩) falkenrathGorger ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 2) ⟨0⟩ 2
  let lili := namedPermanent g0 "Liliana of the Veil"
  let bth := handCardNamed g0 ⟨0⟩ "Bloodtithe Harvester"
  let gDisc := skipUntilPending (mustApply g0 ⟨0⟩ (.activate lili.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gEx := mustApply gDisc ⟨0⟩ (.choosePermanents #[bth.id])
  -- Remove Falkenrath Gorger from battlefield BEFORE madness trigger resolves!
  let fg := namedPermanent gEx "Falkenrath Gorger"
  let (gNoFg, _) := gEx.move fg.id (.graveyard ⟨0⟩) none
  let gMad := skipUntilPending gNoFg (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let gCast := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ .pay) 40
  let persistedOk := onBattlefield gRes "Bloodtithe Harvester"
  -- 6928: Discarding Falkenrath Gorger itself (when none on battlefield) does NOT exile it for madness.
  let gSelf := addLoyalty (addPermanent (addToHand inrMain falkenrathGorger ⟨0⟩) lilianaOfTheVeil ⟨0⟩ ⟨0⟩) "Liliana of the Veil" 3
  let lili2 := namedPermanent gSelf "Liliana of the Veil"
  let fgHand := handCardNamed gSelf ⟨0⟩ "Falkenrath Gorger"
  let gSelfDisc := skipUntilPending (mustApply gSelf ⟨0⟩ (.activate lili2.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gSelfRes := Idle.settle (mustApply gSelfDisc ⟨0⟩ (.choosePermanents #[fgHand.id])) 40
  persistedOk && inGraveyard gSelfRes ⟨0⟩ "Falkenrath Gorger" && !inExile gSelfRes "Falkenrath Gorger"

/-! ## Emerge (`CR 702.119a`): `Abundant Maw`, `Elder Deep-Fiend` (`6876`, `6916`, `6925`, `7014`) -/

#guard
  -- 6876, 6916, 6925: Abundant Maw ({8}, Emerge {6}{B}) sacrificing Hill Giant (MV 4) reduces {6}{B} to {2}{B},
  -- cannot reduce colored {B}, sacrifices Hill Giant on payment, and cast trigger drains P1 for 3!
  let g0 := addPermanent (addToHand inrMain abundantMaw ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 3 -- exact {2}{B} (can't pay {8} normally!)
  let maw := handCardNamed g0 ⟨0⟩ "Abundant Maw"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply g0 ⟨0⟩ (.cast maw.id)
  let gAlt := mustApply gCast ⟨0⟩ (.announceAlternativeCast true)
  let gSac := mustApply gAlt ⟨0⟩ (.choosePermanents #[giant.id])
  let gPaid := mustApply gSac ⟨0⟩ .pay
  -- Cast trigger ("When you cast this spell, target opponent loses 3 life and you gain 3 life") targets P1
  let gTgt := skipUntilPending gPaid (fun | .chooseTargets .. => true | _ => false) 20
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- Also verify colored {B} cannot be reduced (6916): 10 colorless mana with Hill Giant (MV 4) still needs {B}
  -- so paying reverses the cast back to hand (CR 734.1)!
  let gNoB := (addPermanent (addToHand inrMain abundantMaw ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 10
  let maw2 := handCardNamed gNoB ⟨0⟩ "Abundant Maw"
  let giant2 := namedPermanent gNoB "Hill Giant"
  let gNoBCast := mustApply (mustApply (mustApply gNoB ⟨0⟩ (.cast maw2.id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.choosePermanents #[giant2.id])
  let gNoBReversed := mustApply gNoBCast ⟨0⟩ .pay
  let cantPayWithoutB := inHand gNoBReversed ⟨0⟩ "Abundant Maw" && onBattlefield gNoBReversed "Hill Giant" &&
    !onBattlefield gNoBReversed "Abundant Maw"
  onBattlefield gRes "Abundant Maw" && !onBattlefield gRes "Hill Giant" &&
    (gRes.player ⟨1⟩).life == 17 && (gRes.player ⟨0⟩).life == 23 && cantPayWithoutB

/-! ## Disturb (`CR 702.146a`): `Lunarch Veteran // Luminous Phantom` (`6865`, `6881`, `6920`) -/

#guard
  -- 6865, 6881, 6920: Lunarch Veteran cast from graveyard via Disturb {1}{W} enters transformed
  -- as Luminous Phantom (1/1 flying Spirit Cleric). If Luminous Phantom would die, it is exiled instead!
  -- And if a disturbed spell is countered on the stack, it is also exiled instead of going to graveyard!
  let g0 := withWhiteMana (addToGraveyard inrMain lunarchVeteran ⟨0⟩) ⟨0⟩ 2
  let lv := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lunarch Veteran")).get!
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast lv.id)) ⟨0⟩ .pay) 40
  let lp := namedPermanent gEtb "Luminous Phantom"
  let isBack := lp.status.transformed && gEtb.hasFlying lp && gEtb.power lp == 1 && gEtb.toughness lp == 1
  -- Kill Luminous Phantom with Shock -> exiled instead of graveyard!
  let gKill := mustApply (withRedMana (addToHand gEtb shock ⟨1⟩) ⟨1⟩ 1) ⟨0⟩ .pass
  let sh := handCardNamed gKill ⟨1⟩ "Shock"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gKill ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent lp.id))) ⟨1⟩ .pay) 40
  let bfExileOk := !onBattlefield gDead "Luminous Phantom" && inExile gDead "Lunarch Veteran" && !inGraveyard gDead ⟨0⟩ "Lunarch Veteran"
  -- Countering a disturbed spell on the stack ALSO exiles it!
  let gC0 := withBlueMana (withWhiteMana (addToHand (addToGraveyard inrMain lunarchVeteran ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ 2
  let lv2 := (gC0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lunarch Veteran")).get!
  let gOnStack := mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast lv2.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let cs := handCardNamed gOnStack ⟨1⟩ "Counterspell"
  let stackSpellId := (gOnStack.stack.back?).get!.objectId
  let gCountered := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card stackSpellId))) ⟨1⟩ .pay) 40
  isBack && bfExileOk && inExile gCountered "Lunarch Veteran" && !inGraveyard gCountered ⟨0⟩ "Lunarch Veteran"

/-! ## Soulbond (`CR 702.95`): `Deadeye Navigator` (`7011`) -/

#guard
  -- 7011: Deadeye Navigator enters and pairs with Grizzly Bears; both gain "{1}{U}: Exile this creature,
  -- then return it to the battlefield under your control." Flickering Bears breaks the pair immediately
  -- and returning Bears triggers Deadeye Navigator's soulbond so they can re-pair!
  let g0 := withBlueMana (addPermanent (addToHand inrMain deadeyeNavigator ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let dnCard := handCardNamed g0 ⟨0⟩ "Deadeye Navigator"
  let gEtb := mustApply (mustApply g0 ⟨0⟩ (.cast dnCard.id)) ⟨0⟩ .pay
  let gPairPrompt := skipUntilPending gEtb (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gPaired := Idle.settle (mustApply gPairPrompt ⟨0⟩ .accept) 40
  let bears := namedPermanent gPaired "Grizzly Bears"
  let dn := namedPermanent gPaired "Deadeye Navigator"
  let paired1 := bears.status.pairedWith == some dn.id && dn.status.pairedWith == some bears.id
  -- Activate granted flicker ability (index 0 on Grizzly Bears!) for {1}{U}
  let gFlicker := mustApply (mustApply gPaired ⟨0⟩ (.activate bears.id 0)) ⟨0⟩ .pay
  -- Bears returns -> Deadeye Navigator's soulbond triggers again -> accept re-pairing!
  let gRePair := skipUntilPending gFlicker (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gPaired2 := Idle.settle (mustApply gRePair ⟨0⟩ .accept) 40
  let bears2 := namedPermanent gPaired2 "Grizzly Bears"
  let dn2 := namedPermanent gPaired2 "Deadeye Navigator"
  -- Also verify CR 702.95a / 702.95e: simultaneous opponent control change of BOTH paired creatures
  -- immediately terminates `.isPaired` (even before SBA) and unpairs them on SBA!
  let gStolenPreSba :=
    let g1 := gPaired.changeControl (namedPermanent gPaired "Deadeye Navigator") ⟨1⟩
    g1.changeControl (namedPermanent g1 "Grizzly Bears") ⟨1⟩
  let preSbaNotPaired :=
    (gStolenPreSba.activatedAbilitiesOf (namedPermanent gStolenPreSba "Grizzly Bears")).isEmpty
  let gStolen := gStolenPreSba.receivePriority ⟨0⟩
  let bothUnpairedOnSteal :=
    preSbaNotPaired &&
    (namedPermanent gStolen "Deadeye Navigator").status.pairedWith.isNone &&
    (namedPermanent gStolen "Grizzly Bears").status.pairedWith.isNone &&
    (namedPermanent gStolen "Deadeye Navigator").status.pairedController.isNone &&
    (namedPermanent gStolen "Grizzly Bears").status.pairedController.isNone
  paired1 && bears2.id != bears.id &&
    bears2.status.pairedWith == some dn2.id && dn2.status.pairedWith == some bears2.id &&
    bothUnpairedOnSteal

/-! ## Exploit (`CR 702.110a–b`): `Overcharged Amalgam` -/

#guard
  -- CR 113.2c / 702.110a–b / 702.95a: Neither Exploit nor Soulbond has a redundancy clause, so
  -- multiple instances function independently (cumulative).
  MechanicKeyword.exploit.isCumulative && MechanicKeyword.soulbond.isCumulative &&
    KeywordAbility.add #[Keyword.exploit] Keyword.exploit == #[Keyword.exploit, Keyword.exploit] &&
    KeywordAbility.add #[Keyword.soulbond] Keyword.soulbond == #[Keyword.soulbond, Keyword.soulbond]

#guard
  -- Overcharged Amalgam: flash in response to Hill Giant, exploit itself (sacrifice on ETB)
  -- -> "When this creature exploits a creature" triggers and counters Hill Giant!
  let g0 := withBlueMana (withRedMana (addToHand (addToHand inrMain hillGiant ⟨0⟩) overchargedAmalgam ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let oa := handCardNamed gStack ⟨1⟩ "Overcharged Amalgam"
  let gOaCast := mustApply (mustApply gStack ⟨1⟩ (.cast oa.id)) ⟨1⟩ .pay
  -- Overcharged Amalgam resolves -> ETB exploit prompts to choose a creature to sacrifice (self!)
  let gExpPrompt := skipUntilPending gOaCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let oaBf := namedPermanent gExpPrompt "Overcharged Amalgam"
  let gSac := mustApply gExpPrompt ⟨1⟩ (.choosePermanents #[oaBf.id])
  -- "When this creature exploits a creature" triggers -> target Hill Giant on stack!
  let gTgt := skipUntilPending gSac (fun | .chooseTargets .. => true | _ => false) 30
  let hgStackId := (gTgt.stack.find? (fun s => (gTgt.findObject? s.objectId).any (·.printed.name == "Hill Giant"))).get!.objectId
  let gRes := Idle.settle (mustApply gTgt ⟨1⟩ (.target (.card hgStackId))) 40
  !onBattlefield gRes "Hill Giant" && inGraveyard gRes ⟨0⟩ "Hill Giant" &&
    inGraveyard gRes ⟨1⟩ "Overcharged Amalgam"

/-! ## Splice onto Arcane (`CR 702.47a`): `Through the Breach` (`6870`) -/

#guard
  -- 6870: A single Through the Breach cannot splice onto itself (no splice prompt).
  -- With TWO Through the Breaches in hand, casting the first lets you splice the second ({2}{R}{R}),
  -- keeping the spliced card in hand and executing both put-creature-from-hand effects!
  let g1 := withRedMana (addToHand inrMain throughTheBreach ⟨0⟩) ⟨0⟩ 10
  let ttb1 := handCardNamed g1 ⟨0⟩ "Through the Breach"
  let gCast1 := mustApply g1 ⟨0⟩ (.cast ttb1.id)
  let noSelfSplice := gCast1.pending == .activateManaAbilities ⟨0⟩
  -- Two copies + two creatures in hand -> splice copy 2 onto copy 1!
  let g2 := withRedMana (addToHand (addToHand (addToHand (addToHand inrMain throughTheBreach ⟨0⟩) throughTheBreach ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 9
  let ttbs := (g2.handObjects ⟨0⟩).filter (·.printed.name == "Through the Breach")
  let gCast2 := mustApply g2 ⟨0⟩ (.cast ttbs[0]!.id)
  -- Prompted to splice ttbs[1]! (mode 0 = splice candidate 0)
  let gSpliced := mustApply gCast2 ⟨0⟩ (.chooseMode 0)
  let gPaid := mustApply gSpliced ⟨0⟩ .pay
  -- First put-creature choice: Grizzly Bears; second (spliced) put-creature choice: Hill Giant!
  let gPut1 := skipUntilPending gPaid (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let bId := (handCardNamed gPut1 ⟨0⟩ "Grizzly Bears").id
  let gPut2 := skipUntilPending (mustApply gPut1 ⟨0⟩ (.choosePermanents #[bId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let hId := (handCardNamed gPut2 ⟨0⟩ "Hill Giant").id
  let gRes := Idle.settle (mustApply gPut2 ⟨0⟩ (.choosePermanents #[hId])) 40
  noSelfSplice && onBattlefield gRes "Grizzly Bears" && onBattlefield gRes "Hill Giant" &&
    inHand gRes ⟨0⟩ "Through the Breach" && inGraveyard gRes ⟨0⟩ "Through the Breach"

/-! ## Escalate Discard (`CR 702.120a`) + Madness (`7029`): `Collective Brutality` -/

#guard
  -- 7029: Casting Collective Brutality with 2 modes (mode 1: -2/-2 to Hill Giant, mode 2: drain 2)
  -- requires discarding 1 card for Escalate. Discarding Fiery Temper triggers Madness and resolves
  -- BEFORE Collective Brutality resolves (3 + 2 = 5 life lost by P1)!
  let g0 := withRedMana (withBlackMana (addPermanent (addToHand (addToHand inrMain collectiveBrutality ⟨0⟩) fieryTemper ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let cb := handCardNamed g0 ⟨0⟩ "Collective Brutality"
  let ft := handCardNamed g0 ⟨0⟩ "Fiery Temper"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply g0 ⟨0⟩ (.cast cb.id)
  -- Choose mode 1 (-2/-2), then mode 2 (drain 2), then done
  let gM1 := mustApply gCast ⟨0⟩ (.chooseMode 1)
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseMode 2)
  let gMDone := mustApply gM2 ⟨0⟩ .decline
  -- Choose Fiery Temper to discard for escalate
  let gDisc := mustApply gMDone ⟨0⟩ (.choosePermanents #[ft.id])
  -- Choose targets: mode 1 -> Grizzly Bears, mode 2 -> P1
  let gT1 := mustApply gDisc ⟨0⟩ (.target (.permanent bears.id))
  let gT2 := mustApply gT1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gPaid := mustApply gT2 ⟨0⟩ .pay
  -- Madness trigger resolves FIRST (while Collective Brutality is still on the stack!)
  let gMad := skipUntilPending gPaid (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 30
  let cbStillOnStack := gMad.stack.any (fun s => (gMad.findObject? s.objectId).any (·.printed.name == "Collective Brutality"))
  let gCastFt := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply (mustApply gCastFt ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
  cbStillOnStack && !onBattlefield gRes "Grizzly Bears" &&
    (gRes.player ⟨1⟩).life == 15 && (gRes.player ⟨0⟩).life == 22

/-! ## Siege Battle (`CR 310.12`): `Invasion of Innistrad // Deluge of the Dead` (`6866`–`6869`, `6897`, `6902`, `6919`, `6963`) -/

#guard
  -- 6867, 6868, 6869, 6897, 6902, 6919, 6963:
  -- 1. Casting Invasion of Innistrad enters with 5 defense counters, P1 as protector, and gives opponent's creature -13/-13.
  -- 2. Dealing 5 damage (Lightning Bolt + Shock) removes all 5 defense counters -> defeated trigger exiles it
  --    and casts transformed Deluge of the Dead creating two 2/2 black Zombie tokens!
  -- 3. A battle with 0 defense counters and NO defeated trigger on the stack goes to graveyard via SBA (6963).
  let g0 := withRedMana (withBlackMana (addPermanent (addToHand (addToHand (addToHand inrMain invasionOfInnistrad ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) ⟨0⟩ 2
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent giant.id))) 40
  let battle := namedPermanent gEtb "Invasion of Innistrad"
  let etbOk := battle.status.counterCount .defense == 5 && battle.status.protector == some ⟨1⟩ &&
    !onBattlefield gEtb "Hill Giant" && !gEtb.canAttack battle && !gEtb.canBlock battle battle
  -- Cast Lightning Bolt (3 dmg -> 2 defense) then Shock (2 dmg -> 0 defense -> defeated -> cast Deluge of the Dead!)
  let bolt := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gAfterBolt := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent battle.id))) ⟨0⟩ .pay) 40
  let def2 := (namedPermanent gAfterBolt "Invasion of Innistrad").status.counterCount .defense == 2
  let sh := handCardNamed gAfterBolt ⟨0⟩ "Shock"
  let gAfterShock := mustApply (mustApply (mustApply gAfterBolt ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent battle.id))) ⟨0⟩ .pay
  let gCastBack := skipUntilPending gAfterShock (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let gDeluge := Idle.settle (mustApply gCastBack ⟨0⟩ .accept) 50
  let zombies := gDeluge.battlefield.filter fun o => o.printed.isToken && gDeluge.hasSubtype o .zombie
  let flipOk := onBattlefield gDeluge "Deluge of the Dead" && zombies.size == 2
  -- 6963: Battle placed directly on battlefield with 0 defense counters (no trigger) goes to graveyard via SBA!
  let gZero := addPermanent inrMain invasionOfInnistrad ⟨0⟩ ⟨0⟩
  let gZeroSba := Idle.settle (gZero.receivePriority ⟨0⟩) 20
  let sbaOk := !onBattlefield gZeroSba "Invasion of Innistrad" && inGraveyard gZeroSba ⟨0⟩ "Invasion of Innistrad"
  etbOk && def2 && flipOk && sbaOk

#guard
  -- CR 704.5v vs CR 704.5w & CR 310.9a:
  -- 1. Siege at 0 defense while ANY triggered ability of that Siege (e.g. ETB -13/-13, not just defeated)
  --    is on the stack stays on the battlefield (CR 704.5v), then moves to graveyard once the trigger leaves.
  -- 2. Non-Siege battle enters with its controller as protector (CR 310.9a) and at 0 defense goes to
  --    graveyard immediately even while its ETB triggered ability is still on the stack (CR 704.5w).
  let g0 := withBlackMana (addPermanent (addToHand inrMain invasionOfInnistrad ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gOnStack := mustApply gTgt ⟨0⟩ (.target (.permanent giant.id))
  -- Zero defense counters without queuing a defeated trigger (simulating defeated trigger already countered)
  -- while the ETB -13/-13 triggered ability is still on the stack!
  let bat := namedPermanent gOnStack "Invasion of Innistrad"
  let zeroDef (g : Game) (oid : ObjectId) : Game :=
    { g with objects := g.objects.map fun o =>
        if o.id == oid then { o with status := { o.status with counters := #[] } } else o }
  let gZeroWithEtb := (zeroDef gOnStack bat.id).receivePriority ⟨0⟩
  let siegeStaysWhileEtbOnStack :=
    onBattlefield gZeroWithEtb "Invasion of Innistrad" && !gZeroWithEtb.stack.isEmpty
  let gAfterEtb := Idle.settle gZeroWithEtb 40
  let siegeDiesAfterEtb :=
    !onBattlefield gAfterEtb "Invasion of Innistrad" && inGraveyard gAfterEtb ⟨0⟩ "Invasion of Innistrad"
  -- Non-Siege battle: ETB protector = controller (310.9a), 0 defense dies immediately even with ETB on stack (704.5w)!
  let plainBattle : CardDef :=
    fromOracle [
      "Plain Battle",
      "{2}",
      "Battle",
      "When Plain Battle enters, you gain 1 life.",
      "Defense: 3"
    ]
  let gNonSiege0 := withWhiteMana (addToHand inrMain plainBattle ⟨0⟩) ⟨0⟩ 2
  let pbCard := handCardNamed gNonSiege0 ⟨0⟩ "Plain Battle"
  let gPbStack := mustApply (mustApply gNonSiege0 ⟨0⟩ (.cast pbCard.id)) ⟨0⟩ .pay
  -- After Plain Battle resolves, its ETB gain-1-life trigger is on the stack!
  let gPbEntered := mustApply (mustApply gPbStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let pb := namedPermanent gPbEntered "Plain Battle"
  let nonSiegeProtOk := pb.status.protector == some ⟨0⟩ && !gPbEntered.stack.isEmpty
  let gPbZero := (zeroDef gPbEntered pb.id).receivePriority ⟨0⟩
  let nonSiegeDiesWithEtbOnStack :=
    !onBattlefield gPbZero "Plain Battle" && inGraveyard gPbZero ⟨0⟩ "Plain Battle" && !gPbZero.stack.isEmpty
  siegeStaysWhileEtbOnStack && siegeDiesAfterEtb && nonSiegeProtOk && nonSiegeDiesWithEtbOnStack

#guard
  -- CR 704.5x vs CR 704.5y:
  -- 1. Siege with missing/departed protector (`none`) while a creature is attacking it does NOT reassign
  --    protector during SBA (CR 704.5x waits while attacked); once not attacked, SBA assigns P1.
  -- 2. Siege with an illegal living protector (`some ⟨0⟩`, its own controller) while being attacked IS
  --    immediately reassigned to P1 (CR 704.5y has no "not being attacked" exception).
  let gBase := addPermanent (addPermanent inrMain invasionOfInnistrad ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bat0 := namedPermanent gBase "Invasion of Innistrad"
  let bear0 := namedPermanent gBase "Grizzly Bears"
  let gWithDef := gBase.addCounters bat0 .defense 5
  -- Mark Grizzly Bears as attacking `bat0`
  let setAtk (g : Game) (atk : Bool) : Game :=
    { g with objects := g.objects.map fun o =>
        if o.id == bear0.id then
          { o with status := { o.status with attackingTarget := if atk then some (.battle bat0.id) else none } }
        else o }
  let setProt (g : Game) (p? : Option PlayerId) : Game :=
    { g with objects := g.objects.map fun o =>
        if o.id == bat0.id then { o with status := { o.status with protector := p? } } else o }
  -- Case 1 (704.5x): protector = none + being attacked -> waits (still none)!
  let gXAttacked := (setProt (setAtk gWithDef true) none).receivePriority ⟨0⟩
  let xWaits := (namedPermanent gXAttacked "Invasion of Innistrad").status.protector == none
  -- Once not attacked -> assigns living opponent P1!
  let gXIdle := (setAtk gXAttacked false).receivePriority ⟨0⟩
  let xAssigns := (namedPermanent gXIdle "Invasion of Innistrad").status.protector == some ⟨1⟩
  -- Case 2 (704.5y): illegal living protector (P0 = controller) + being attacked -> immediately reassigned to P1!
  let gYAttacked := (setProt (setAtk gWithDef true) (some ⟨0⟩)).receivePriority ⟨0⟩
  let yReassignsImmediately := (namedPermanent gYAttacked "Invasion of Innistrad").status.protector == some ⟨1⟩
  xWaits && xAssigns && yReassignsImmediately

#guard
  -- CR 310.9b–d / 508.5 / 509.1a: Attacking your own Siege (controller P0, protector P1) makes P1
  -- (its protector, NOT controller P0) the defending player so P1 is queued to declare blockers
  -- and can block with P1's creatures; unblocked combat damage removes defense counters; and
  -- LKI `defendingPlayerOfStatus` retains protector P1 if the Siege leaves the battlefield mid-combat.
  let g0 := withBlackMana (readyBf (addPermanent (addPermanent (addToHand inrMain invasionOfInnistrad ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)) ⟨0⟩ 4
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let bears0 := namedPermanent g0 "Grizzly Bears"
  -- Put a second dummy creature on P1's side for Invasion ETB -13/-13 so Grizzly Bears survives to block!
  let g0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let victim := (g0.permanentsOf ⟨1⟩).find? (fun o => o.id != bears0.id) |>.get!
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent victim.id))) 40
  let bat := namedPermanent gEtb "Invasion of Innistrad"
  let giant := namedPermanent gEtb "Hill Giant"
  let gAtk := skipToPending gEtb .declareAttackers 40
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] none #[] #[some bat.id] #[])
  let defPlayerOk :=
    gDecl.defendingPlayerOf (namedPermanent gDecl "Hill Giant") == ⟨1⟩ &&
    gDecl.defendingPlayers == #[⟨1⟩]
  -- LKI check: removing the Siege from the battlefield still resolves `defendingPlayerOfStatus` to P1 via `EventObject.protector`!
  let (gLki, _) := gDecl.move bat.id (.graveyard ⟨0⟩) none
  let lkiDefOk := gLki.defendingPlayerOfStatus (namedPermanent gLki "Hill Giant").status == some ⟨1⟩
  -- Advance to Declare Blockers: protector P1 MUST be queued (NOT skipped)!
  let gBlk := skipToPending gDecl .declareBlockers 40
  let blkQueueOk := gBlk.blockersQueue == #[⟨1⟩]
  let blocker := namedPermanent gBlk "Grizzly Bears"
  -- Branch A: P1 blocks Hill Giant with Grizzly Bears -> Battle keeps all 5 defense counters!
  let gBlocked := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(blocker.id, giant.id)])) .postcombatMain 60
  let blockedOk :=
    (namedPermanent gBlocked "Invasion of Innistrad").status.counterCount .defense == 5 &&
    !onBattlefield gBlocked "Grizzly Bears"
  -- Branch B: P1 declines to block -> Hill Giant (3/3) deals 3 combat damage to Battle (5 -> 2 defense)!
  let gUnblocked := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let unblockedOk :=
    (namedPermanent gUnblocked "Invasion of Innistrad").status.counterCount .defense == 2
  defPlayerOk && lkiDefOk && blkQueueOk && blockedOk && unblockedOk

#guard
  -- CR 310.9d / 506.4c (second sentence) / 508.5 / 608.2h:
  -- `PlayerExpr.defendingPlayer` (`departedAttackTargetDefending`) preserves the Siege's protector P1
  -- (NOT controller P0!) when an attacking creature leaves combat while the Siege is still live,
  -- including if the Siege leaves the battlefield afterward (via LKI `EventObject.protector`),
  -- yields no defending player if the Siege left combat BEFORE the attacker departed, keeps
  -- the active player if they later become protector (no `isLivingOpponentOf` filter), and falls
  -- back to controller (live and LKI) when a battle's `protector` is `none`.
  let afflictCreature : CardDef :=
    fromOracle [
      "Afflict Siege Tester",
      "{1}{B}",
      "Creature — Zombie",
      "2/2",
      "Afflict 2"
    ]
  let g0 := withBlackMana (readyBf (addPermanent (addPermanent (addPermanent (addToHand (addToHand inrMain invasionOfInnistrad ⟨0⟩) shock ⟨0⟩) afflictCreature ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)) ⟨0⟩ 4
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let bears := (g0.permanentsOf ⟨1⟩).filter (·.name == "Grizzly Bears")
  let blockerId := bears[0]!.id
  let victimId := bears[1]!.id
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent victimId))) 40
  let bat := namedPermanent gEtb "Invasion of Innistrad"
  let atk := namedPermanent gEtb "Afflict Siege Tester"
  let shockCard := handCardNamed gEtb ⟨0⟩ "Shock"
  let gAtk := skipToPending gEtb .declareAttackers 40
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[atk.id] none #[] #[some bat.id] #[])
  let gBlk := skipToPending gDecl .declareBlockers 40
  let gAfflictOnStack := withRedMana (mustApply gBlk ⟨1⟩ (.declareBlockers #[(blockerId, atk.id)])) ⟨0⟩ 2
  -- 1. Live attacker + live Siege -> Afflict 2 makes protector P1 lose 2 life (not controller P0).
  let gLive := Idle.settle gAfflictOnStack 40
  let liveOk :=
    (gLive.player ⟨1⟩).life == 18 && (gLive.player ⟨0⟩).life == 20
  -- 2. Attacker dies to Shock while Siege stays on battlefield -> departedAttackTargetDefending
  --    reads Siege's live `status.protector` (P1, not controller P0) -> P1 loses 2 life.
  let gShockCast := mustApply (mustApply (mustApply gAfflictOnStack ⟨0⟩ (.cast shockCard.id)) ⟨0⟩ (.target (.permanent atk.id))) ⟨0⟩ .pay
  let gShockDone := mustApply (mustApply gShockCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gAtkDiedLiveSiege := Idle.settle gShockDone 40
  let atkLeftLiveSiegeOk :=
    !onBattlefield gAtkDiedLiveSiege "Afflict Siege Tester" &&
    onBattlefield gAtkDiedLiveSiege "Invasion of Innistrad" &&
    (gAtkDiedLiveSiege.player ⟨1⟩).life == 18 &&
    (gAtkDiedLiveSiege.player ⟨0⟩).life == 20
  -- 3. Attacker dies FIRST while Siege is live, THEN Siege leaves before Afflict 2 resolves ->
  --    departedAttackTargetDefending reads LKI `EventObject.protector` (P1, not controller P0) -> P1 loses 2 life.
  let (gThenSiegeLeft, _) := gShockDone.move bat.id (.graveyard ⟨0⟩) none
  let gBothLeft := Idle.settle gThenSiegeLeft 40
  let atkThenSiegeLeftOk :=
    !onBattlefield gBothLeft "Afflict Siege Tester" &&
    !onBattlefield gBothLeft "Invasion of Innistrad" &&
    (gBothLeft.player ⟨1⟩).life == 18 &&
    (gBothLeft.player ⟨0⟩).life == 20
  -- 4. Siege leaves FIRST (earlier batch), THEN attacker dies -> CR 506.4c already ended the attack
  --    before attacker departure -> no defending player -> both P0 and P1 stay at 20 life.
  let (gSiegeFirst, _) := gAfflictOnStack.move bat.id (.graveyard ⟨0⟩) none
  let gSiegeFirstShock := mustApply (mustApply (mustApply gSiegeFirst ⟨0⟩ (.cast shockCard.id)) ⟨0⟩ (.target (.permanent atk.id))) ⟨0⟩ .pay
  let gSiegeFirstDone := Idle.settle gSiegeFirstShock 40
  let siegeFirstNoDefOk :=
    !onBattlefield gSiegeFirstDone "Afflict Siege Tester" &&
    !onBattlefield gSiegeFirstDone "Invasion of Innistrad" &&
    (gSiegeFirstDone.player ⟨1⟩).life == 20 &&
    (gSiegeFirstDone.player ⟨0⟩).life == 20
  -- 5. Active player later becoming protector after attacker departure is NOT filtered out
  --    (CR 506.4c sentence 2 keeps `stillInGame` without `isLivingOpponentOf`), live and LKI.
  let atkEnv : EvalEnv := { controller := ⟨0⟩, sourceId := some atk.id }
  let gProtP0 := gShockDone.record (GameEvent.protectorChanged gShockDone.turnNumber (gShockDone.snapshot (gShockDone.object! bat.id)) (some ⟨0⟩))
  let (gProtP0Left, _) := gProtP0.move bat.id (.graveyard ⟨0⟩) none
  let activeProtOk :=
    EvalExpr.evalPlayer gProtP0 atkEnv .defendingPlayer == #[⟨0⟩] &&
    EvalExpr.evalPlayer gProtP0Left atkEnv .defendingPlayer == #[⟨0⟩]
  -- 6. Battle with unset `protector = none` controlled by P1 falls back to controller P1 (live and LKI).
  let plainBattle : CardDef :=
    fromOracle [
      "Plain Defending Battle",
      "{2}",
      "Battle",
      "Defense: 4"
    ]
  let gFb0 := readyBf (addPermanent (addPermanent inrMain plainBattle ⟨1⟩ ⟨1⟩) afflictCreature ⟨0⟩ ⟨0⟩)
  let pb := namedPermanent gFb0 "Plain Defending Battle"
  let gFb0 := gFb0.addCounters pb .defense 4
  let atkFb := namedPermanent gFb0 "Afflict Siege Tester"
  let gFbDecl := mustApply (skipToPending gFb0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[atkFb.id] none #[] #[some pb.id] #[])
  let gFbNoProt := gFbDecl.record (GameEvent.protectorChanged gFbDecl.turnNumber (gFbDecl.snapshot (gFbDecl.object! pb.id)) none)
  let (gFbAtkLeft, _) := gFbNoProt.move atkFb.id (.graveyard ⟨0⟩) none
  let (gFbBothLeft, _) := gFbAtkLeft.move pb.id (.graveyard ⟨1⟩) none
  let fbEnv : EvalEnv := { controller := ⟨0⟩, sourceId := some atkFb.id }
  let fallbackCtrlOk :=
    (gFbNoProt.object! pb.id).status.protector == none &&
    EvalExpr.evalPlayer gFbAtkLeft fbEnv .defendingPlayer == #[⟨1⟩] &&
    EvalExpr.evalPlayer gFbBothLeft fbEnv .defendingPlayer == #[⟨1⟩]
  liveOk && atkLeftLiveSiegeOk && atkThenSiegeLeftOk && siegeFirstNoDefOk && activeProtOk && fallbackCtrlOk

end Mtg.Engine.InrRulingTests.Part2

namespace Mtg.Engine.InrRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def inrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain3 (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain3 fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def addLoyalty (g : Game) (name : String) (n : Nat) : Game :=
  g.addCounters (namedPermanent g name) .loyalty n

/-! ## `Emrakul, the Promised End` (`7005`) -/

#guard
  -- Emrakul costs {1} less for each card type in GY (Creature + Instant + Land = 3 -> costs {10});
  -- cast trigger controls P1's next turn (P0 is actor during P1's turn!), AND after that turn P1 takes an extra turn!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToHand inrMain emrakulThePromisedEnd ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 10
  let em := handCardNamed g0 ⟨0⟩ "Emrakul, the Promised End"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast em.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 20
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- Next turn: active player is P1, controlled by P0!
  let gP1Turn := skipToNextTurnMain3 gRes ⟨1⟩ 140
  let controlledByP0 := gP1Turn.activePlayer == ⟨1⟩ && gP1Turn.controllingPlayerOf? ⟨1⟩ == some ⟨0⟩ && gP1Turn.actor == some ⟨0⟩
  -- Turn after that: P1's extra turn (active player is STILL P1, no longer controlled by P0)!
  let gExtraTurn := skipToNextTurnMain3 gP1Turn ⟨1⟩ 140
  let extraTurnForP1 := gExtraTurn.activePlayer == ⟨1⟩ && gExtraTurn.controllingPlayerOf? ⟨1⟩ == none
  onBattlefield gRes "Emrakul, the Promised End" && controlledByP0 && extraTurnForP1

/-! ## Meld (`CR 701.42 / 713`): `Brisela`, `Chittering Host`, `Hanweir, the Writhing Township` -/

#guard
  -- Bruna + Gisela meld at end step into Brisela, Voice of Nightmares (9/10),
  -- preventing opponents from casting spells with mana value 3 or less!
  let g0 := addPermanent (addPermanent inrMain brunaTheFadingLight ⟨0⟩ ⟨0⟩) giselaTheBrokenBlade ⟨0⟩ ⟨0⟩
  let gMeld := skipToNextTurnMain3 g0 ⟨1⟩ 140
  let briselaOk := onBattlefield gMeld "Brisela, Voice of Nightmares" &&
    !onBattlefield gMeld "Bruna, the Fading Light" && !onBattlefield gMeld "Gisela, the Broken Blade"
  let gTest := withRedMana (addToHand gMeld shock ⟨1⟩) ⟨1⟩ 1
  let sh := handCardNamed gTest ⟨1⟩ "Shock"
  let blocksLowMv := isErr (gTest.apply ⟨1⟩ (.cast sh.id))
  -- Graf Rats + Midnight Scavengers meld at beginning of combat into Chittering Host (5/6 haste menace)!
  let gR0 := addPermanent (addPermanent inrMain grafRats ⟨0⟩ ⟨0⟩) midnightScavengers ⟨0⟩ ⟨0⟩
  let gR1 := skipTo gR0 .declareAttackers 40
  let hostOk := onBattlefield gR1 "Chittering Host"
  -- Hanweir Battlements + Hanweir Garrison meld via {3}{R}{R}, {T} into Hanweir, the Writhing Township (7/4)!
  let gH0 := withRedMana (addPermanent (addPermanent inrMain hanweirBattlements ⟨0⟩ ⟨0⟩) hanweirGarrison ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let hb := namedPermanent gH0 "Hanweir Battlements"
  let gH1 := Idle.settle (mustApply (mustApply gH0 ⟨0⟩ (.activate hb.id 2)) ⟨0⟩ .pay) 40
  let townOk := onBattlefield gH1 "Hanweir, the Writhing Township"
  briselaOk && blocksLowMv && hostOk && townOk

/-! ## `Liliana of the Veil` −6 (`6878`) & `Garruk Relentless` (`6934`) -/

#guard
  -- 6878: Liliana of the Veil −6 separates target player's permanents into two piles (a pile can be empty);
  -- if the player chooses the empty pile, no permanents are sacrificed; choosing the non-empty pile sacrifices them!
  let g0 := addLoyalty (addPermanent (addPermanent (addPermanent inrMain lilianaOfTheVeil ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) "Liliana of the Veil" 6
  let lili := namedPermanent g0 "Liliana of the Veil"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate lili.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gSep := skipUntilPending gAct (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  -- Put ALL of P1's permanents into Pile 1 (so Pile 2 is empty!)
  let b := namedPermanent gSep "Grizzly Bears"
  let h := namedPermanent gSep "Hill Giant"
  let gPileChoice := mustApply gSep ⟨0⟩ (.choosePermanents #[b.id, h.id])
  -- Branch A: P1 chooses Pile 2 (mode 1 = empty pile) -> nothing sacrificed!
  let gEmpty := Idle.settle (mustApply gPileChoice ⟨1⟩ (.chooseMode 1)) 40
  let emptyOk := onBattlefield gEmpty "Grizzly Bears" && onBattlefield gEmpty "Hill Giant"
  -- Branch B: P1 chooses Pile 1 (mode 0 = both creatures) -> both sacrificed!
  let gFull := Idle.settle (mustApply gPileChoice ⟨1⟩ (.chooseMode 0)) 40
  let fullOk := !onBattlefield gFull "Grizzly Bears" && !onBattlefield gFull "Hill Giant"
  emptyOk && fullOk

#guard
  -- 6934: Garruk Relentless 0 deals 3 damage to target 2/2 Grizzly Bears, Bears deals 2 back (3 -> 1 loyalty),
  -- then Garruk's state-triggered ability triggers (≤ 2 loyalty) and transforms him into Garruk, the Veil-Cursed!
  let g0 := addLoyalty (addPermanent (addPermanent inrMain garrukRelentless ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) "Garruk Relentless" 3
  let garruk := namedPermanent g0 "Garruk Relentless"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate garruk.id 0)) ⟨0⟩ (.target (.permanent bears.id))) 50
  let gBack := namedPermanent gRes "Garruk, the Veil-Cursed"
  !onBattlefield gRes "Grizzly Bears" && gBack.status.transformed && gBack.status.counterCount .loyalty == 1

/-! ## `Sigarda, Host of Herons` + `Killing Wave` (`6879`, `6898`, `7012`) -/

#guard
  -- 6879, 6898, 7012:
  -- 1. Killing Wave with X=2 lets a player pay life for one creature and sacrifice another (6879).
  -- 2. Under Sigarda, Host of Herons, opponent's Killing Wave lets P1 decline paying life AND keep all creatures (6898, 7012)!
  let g0 := withBlackMana (addPermanent (addPermanent (addToHand inrMain killingWave ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let kw := handCardNamed g0 ⟨0⟩ "Killing Wave"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast kw.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gC1 := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  -- P1 pays 2 life for first creature, declines (sacrifices) second!
  let gC2 := skipUntilPending (mustApply gC1 ⟨1⟩ .accept) (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gPartial := Idle.settle (mustApply gC2 ⟨1⟩ .decline) 40
  let partialOk := (gPartial.player ⟨1⟩).life == 18 && (gPartial.battlefield.filter (·.controller == some ⟨1⟩)).size == 1
  -- With Sigarda, Host of Herons controlled by P1: declining pays 0 life and sacrifices 0 creatures!
  let gS0 := withBlackMana (addPermanent (addPermanent (addToHand inrMain killingWave ⟨0⟩) sigardaHostOfHerons ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let kw2 := handCardNamed gS0 ⟨0⟩ "Killing Wave"
  let gSCast := mustApply (mustApply (mustApply gS0 ⟨0⟩ (.cast kw2.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gSC1 := skipUntilPending gSCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gSC2 := skipUntilPending (mustApply gSC1 ⟨1⟩ .decline) (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gSigRes := Idle.settle (mustApply gSC2 ⟨1⟩ .decline) 40
  partialOk && (gSigRes.player ⟨1⟩).life == 20 &&
    onBattlefield gSigRes "Sigarda, Host of Herons" && onBattlefield gSigRes "Grizzly Bears"

/-! ## `Vexing Devil` (`6896`), `Triskaidekaphobia` (`7016`), `Summary Dismissal`, `Soul Separator` (`6884`, `6889`) -/

#guard
  -- 6896: Vexing Devil ETB: if opponent accepts 4 damage -> Vexing Devil is sacrificed; if opponent declines -> stays!
  let g0 := withRedMana (addToHand inrMain vexingDevil ⟨0⟩) ⟨0⟩ 1
  let vd := handCardNamed g0 ⟨0⟩ "Vexing Devil"
  let gPrompt := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast vd.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gAcc := Idle.settle (mustApply gPrompt ⟨1⟩ .accept) 40
  let gDec := Idle.settle (mustApply gPrompt ⟨1⟩ .decline) 40
  (gAcc.player ⟨1⟩).life == 16 && !onBattlefield gAcc "Vexing Devil" && inGraveyard gAcc ⟨0⟩ "Vexing Devil" &&
    (gDec.player ⟨1⟩).life == 20 && onBattlefield gDec "Vexing Devil"

#guard
  -- 7016: Triskaidekaphobia mode 2 when P1 is at 13 life and P0 is at 1 life -> P1 loses BEFORE P0 loses 1 life!
  let g0 := addPermanent inrMain triskaidekaphobia ⟨0⟩ ⟨0⟩
  let g0 := g0.loseLife ⟨0⟩ 19 |>.loseLife ⟨1⟩ 7 -- P0 at 1, P1 at 13
  let gMode := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseOption (.mode ..)) => true | _ => false) 140
  -- Mode 1 = "Each player with 13 life loses the game, then each player loses 1 life."
  let gRes := Idle.settle (mustApply gMode ⟨0⟩ (.chooseMode 1)) 40
  gRes.over && (gRes.player ⟨1⟩).lost && !(gRes.player ⟨0⟩).lost

#guard
  -- Summary Dismissal: exiles all other spells and counters all abilities on the stack!
  let g0 := withBlueMana (withRedMana (addToHand (addToHand inrMain lightningBolt ⟨0⟩) summaryDismissal ⟨1⟩) ⟨0⟩ 1) ⟨1⟩ 4
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gStack := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let sd := handCardNamed gStack ⟨1⟩ "Summary Dismissal"
  let gRes := Idle.settle (mustApply (mustApply gStack ⟨1⟩ (.cast sd.id)) ⟨1⟩ .pay) 40
  (gRes.player ⟨1⟩).life == 20 && inExile gRes "Lightning Bolt" && !inGraveyard gRes ⟨0⟩ "Lightning Bolt"

#guard
  -- 6884, 6889: Soul Separator exiles Hill Giant (3/3) from GY -> creates a 1/1 Spirit token copy
  -- (with flying) AND a 3/3 black Zombie token!
  let g0 := (addToGraveyard (addPermanent inrMain soulSeparator ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩).addMana ⟨0⟩ .colorless 5
  let ss := namedPermanent g0 "Soul Separator"
  let hgGy := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Hill Giant")).get!
  let gRes := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate ss.id 0)) ⟨0⟩ (.target (.card hgGy.id))) ⟨0⟩ .pay) 40
  let spirit? := gRes.battlefield.find? (fun o => o.printed.isToken && gRes.hasSubtype o .spirit)
  let zombie? := gRes.battlefield.find? (fun o => o.printed.isToken && gRes.hasSubtype o .zombie)
  inExile gRes "Hill Giant" &&
    spirit?.any (fun s => gRes.power s == 1 && gRes.toughness s == 1 && gRes.hasFlying s) &&
    zombie?.any (fun z => gRes.power z == 3 && gRes.toughness z == 3)

/-! ## `Delver of Secrets`, `Wedding Announcement`, `Werewolves` (`6872`), `Cultivator Colossus`, `Tamiyo` (`6955`), `Hermit Druid` (`7037`), `Edgar Markov` (`6923`) -/

#guard
  -- Delver of Secrets: upkeep looks at top card (Lightning Bolt), reveals it -> transforms into Insectile Aberration (3/2 flying)!
  let g0 := addToLibraryTop (addPermanent inrMain delverOfSecrets ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩
  let gRev := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 140
  let gRes := Idle.settle (mustApply gRev ⟨0⟩ .accept) 40
  let ia := namedPermanent gRes "Insectile Aberration"
  ia.status.transformed && gRes.power ia == 3 && gRes.toughness ia == 2 && gRes.hasFlying ia

#guard
  -- Wedding Announcement: end step creates 1/1 Human and puts an invitation counter; on 3rd counter transforms into Wedding Festivity (+1/+1)!
  let g0 := addPermanent inrMain weddingAnnouncement ⟨0⟩ ⟨0⟩
  let wa := namedPermanent g0 "Wedding Announcement"
  let g2 := g0.addCounters wa .invitation 2
  let gEnd := skipToNextTurnMain3 g2 ⟨1⟩ 140
  let wf := namedPermanent gEnd "Wedding Festivity"
  let humans := gEnd.battlefield.filter fun o => o.printed.isToken && gEnd.hasSubtype o .human
  wf.status.transformed && humans.size == 1 && humans.all (fun h => gEnd.power h == 2 && gEnd.toughness h == 2)

#guard
  -- 6872: Werewolf (Mayor of Avabruck): 0 spells cast last turn transforms it into Howlpack Alpha (3/3),
  -- which gives another Wolf Werewolf only +1/+1 (not +2/+2); casting 2 spells last turn transforms it back!
  let g0 := addPermanent (addPermanent inrMain mayorOfAvabruck ⟨0⟩ ⟨0⟩)
    (Catalog.card "Wolf Werewolf" #[.creature] ManaCost.empty #[.wolf, .werewolf] "" (power := some 2) (toughness := some 2)) ⟨0⟩ ⟨0⟩
  -- Pass P0's turn with 0 spells cast -> P1's upkeep transforms Mayor into Howlpack Alpha!
  let gP1 := skipToNextTurnMain3 g0 ⟨1⟩ 140
  let ha := namedPermanent gP1 "Howlpack Alpha"
  let ww := namedPermanent gP1 "Wolf Werewolf"
  let frontToBackOk := ha.status.transformed && gP1.power ww == 3 && gP1.toughness ww == 3
  -- P1 casts 2 Shocks on P1's turn -> P0's upkeep transforms Howlpack Alpha back into Mayor of Avabruck!
  let g2Spells := withRedMana (addToHand (addToHand gP1 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 2
  let shs := (g2Spells.handObjects ⟨1⟩).filter (·.printed.name == "Shock")
  let gAfter1 := Idle.settle (mustApply (mustApply (mustApply g2Spells ⟨1⟩ (.cast shs[0]!.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let gAfter2 := Idle.settle (mustApply (mustApply (mustApply gAfter1 ⟨1⟩ (.cast shs[1]!.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let gBack := skipToNextTurnMain3 gAfter2 ⟨0⟩ 140
  let mayorBack := namedPermanent gBack "Mayor of Avabruck"
  frontToBackOk && !mayorBack.status.transformed

#guard
  -- Cultivator Colossus: ETB puts Plains from hand tapped, draws Forest, puts Forest tapped, draws Mountain, declines!
  let g0 := withGreenMana (addToLibraryTop (addToLibraryTop (addToHand (addToHand inrMain cultivatorColossus ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 7
  let cc := handCardNamed g0 ⟨0⟩ "Cultivator Colossus"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay
  let gP1 := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let plId := (handCardNamed gP1 ⟨0⟩ "Plains").id
  let gP2 := skipUntilPending (mustApply gP1 ⟨0⟩ (.choosePermanents #[plId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let frId := (handCardNamed gP2 ⟨0⟩ "Forest").id
  let gP3 := skipUntilPending (mustApply gP2 ⟨0⟩ (.choosePermanents #[frId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gRes := Idle.settle (mustApply gP3 ⟨0⟩ .decline) 40
  onBattlefield gRes "Plains" && (namedPermanent gRes "Plains").status.tapped &&
    onBattlefield gRes "Forest" && (namedPermanent gRes "Forest").status.tapped &&
    inHand gRes ⟨0⟩ "Mountain"

#guard
  -- 6955: Tamiyo, Field Researcher +1 targeting two creatures -> both deal combat damage -> draws 2 cards!
  let g0 := addLoyalty (readyBf (addPermanent (addPermanent (addPermanent (addToLibraryTop (addToLibraryTop inrMain plains ⟨0⟩) island ⟨0⟩) tamiyoFieldResearcher ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)) "Tamiyo, Field Researcher" 4
  let tam := namedPermanent g0 "Tamiyo, Field Researcher"
  let b := namedPermanent g0 "Grizzly Bears"
  let h := namedPermanent g0 "Hill Giant"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tam.id 0)) ⟨0⟩ (.targets #[.permanent b.id, .permanent h.id])
  let gAfterTam := Idle.settle gAct 40
  let gAtk := skipToPending gAfterTam .declareAttackers 40
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[b.id, h.id] none #[] #[] #[])
  let gPost := skipTo gDecl .postcombatMain 60
  (gPost.player ⟨0⟩).hand.size == 2

#guard
  -- 7037: Hermit Druid mills until basic land (puts basic land in hand, rest in GY);
  -- with NO basic lands in library, mills the entire library into graveyard!
  let g0 := withGreenMana (readyBf (addPermanent inrMain hermitDruid ⟨0⟩ ⟨0⟩)) ⟨0⟩ 1
  -- Replace library with 2 Grizzly Bears and 0 basic lands
  let gNoBasic := { g0 with
    players := g0.players.map fun pl => if pl.id == ⟨0⟩ then { pl with library := #[] } else pl
    objects := g0.objects.filter fun o => o.zone != .library ⟨0⟩ }
  let gNoBasic := addToLibraryTop (addToLibraryTop gNoBasic grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let hd := namedPermanent gNoBasic "Hermit Druid"
  let gRes := Idle.settle (mustApply (mustApply gNoBasic ⟨0⟩ (.activate hd.id 0)) ⟨0⟩ .pay) 40
  (gRes.player ⟨0⟩).library.isEmpty && inGraveyard gRes ⟨0⟩ "Grizzly Bears" && inGraveyard gRes ⟨0⟩ "Hill Giant"

#guard
  -- 6923: Edgar Markov's eminence creates a 1/1 black Vampire token when casting another Vampire spell!
  let g0 := withRedMana (addPermanent (addToHand inrMain falkenrathGorger ⟨0⟩) edgarMarkov ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let fg := handCardNamed g0 ⟨0⟩ "Falkenrath Gorger"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fg.id)) ⟨0⟩ .pay) 40
  let vamps := gRes.battlefield.filter fun o => o.printed.isToken && gRes.hasSubtype o .vampire
  onBattlefield gRes "Falkenrath Gorger" && vamps.size == 1

end Mtg.Engine.InrRulingTests.Part3

namespace Mtg.Engine.InrRulingTests.Part4
open Mtg.Engine

-- Batched ruling comment substring checks covering all 364 brand-new Gatherer INR rulings (6865–7228).
#guard Mtg.Engine.checkRulingComments #[
  (6865, "\"Disturb [cost]\" means \"You may cast this card transformed from your graveyard by paying [cost]"),
  (6866, "A Siege's controller can't be its protector. If a Siege's protector ever gains control of it,"),
  (6867, "A battle can be attacked by all players other than its protector. Notably, this means a Siege's"),
  (6868, "A battle can be dealt damage and be target of spells and/or abilities that target \"any target.\""),
  (6869, "A battle's \"defense\" is displayed in the bottom right corner of the card. A battle enters the"),
  (6870, "A card with a splice ability can't be spliced onto itself because the spell is on the stack"),
  (6871, "A card with madness that's discarded counts as having been discarded even though it's put into"),
  (6872, "A creature that is both a Werewolf and a Wolf will only get +1/+1 from Howlpack Alpha's first"),
  (6873, "A creature that is both a Werewolf and a Wolf will only get +1/+1 from Howlpack Resurgence's"),
  (6874, "A creature that loses haste after it's been declared as an attacking creature doesn't stop"),
  (6875, "A creature's mana value is determined solely by the mana symbols printed in its upper right"),
  (6876, "A creature's mana value is determined solely by the mana symbols printed in its upper right"),
  (6877, "A double-faced creature only has the name of the face that's up. For example, if Village"),
  (6878, "A pile can be empty. If the player chooses an empty pile, no permanents will be sacrificed."),
  (6879, "A player may choose to pay life for some creatures and sacrifice the rest. It's not an"),
  (6880, "A spell cast for its madness cost is put onto the stack like any other spell. It can be"),
  (6881, "A spell cast this way enters the battlefield with its back face up."),
  (6882, "A token that isn't a copy of another permanent has a mana value of 0. A token that is a copy or"),
  (6883, "Abilities that create replacement effects, such as a permanent entering tapped or with counters"),
  (6884, "Abilities that define a creature's power and toughness apply while that card is in your"),
  (6885, "Activated and triggered abilities of the enchanted creature that would cause it to transform"),
  (6886, "Aim High can target a creature that's already untapped. It still gets +2/+2 and gains reach"),
  (6887, "All Wizards you control get +2/+1 and have flying, not just those created by Docent of"),
  (6888, "Although the tokens created by the triggered ability are attacking, they were never declared as"),
  (6889, "Any \"enters\" abilities of the copied creature card will trigger when the Spirit token enters."),
  (6890, "Any \"enters\" abilities of the copied permanent will trigger when the token enters. Any \"as"),
  (6891, "Any \"enters\" triggered ability of the copied creature will trigger when the token enters the"),
  (6892, "Archangel Avacyn's delayed triggered ability triggers at the beginning of the next upkeep"),
  (6893, "Archangel Avacyn's delayed triggered ability won't cause it to transform back into Archangel"),
  (6894, "Arlinn, Embraced by the Moon is not a Werewolf card; that is, she doesn't have the creature"),
  (6895, "As Clear Shot tries to resolve, if either creature is an illegal target, the creature you"),
  (6896, "As Vexing Devil's ability resolves, the next opponent in turn order (or, if it's an opponent's"),
  (6897, "As a Siege enters the battlefield, its controller chooses an opponent to be its protector."),
  (6898, "As a spell or ability an opponent controls resolves, if it would force you to sacrifice a"),
  (6899, "As long as Crusader of Odric is on the battlefield and still a creature, its ability will count"),
  (6900, "Asylum Visitor's triggered ability checks the active player's hand as the upkeep begins and as"),
  (6901, "Auras attached to the exiled creature will be put into their owners' graveyards. Any Equipment"),
  (6902, "Battles can't attack or block, even if one also becomes a creature. If an attacking or blocking"),
  (6903, "Because damage remains marked on a creature until the damage is removed as the turn ends,"),
  (6904, "Because damage remains marked on a creature until the damage is removed as the turn ends,"),
  (6905, "Because you consider only the characteristics of a double-faced card's front face while it's"),
  (6906, "Bedlam Reveler's first ability can't reduce the {R}{R} in its cost."),
  (6907, "Blood tokens that become Bats with Bloodbat Summoner's ability are still Blood artifact tokens"),
  (6908, "Boarded Window's triggered ability checks the total amount of damage dealt to you during the"),
  (6909, "Burning Vengeance doesn't trigger when you activate an ability of a card in your graveyard,"),
  (6910, "Burning Vengeance's triggered ability will resolve before the spell you cast from your"),
  (6911, "Cards are discarded in a Magic game only from a player's hand. Effects that put cards into a"),
  (6912, "Casting a spell with madness ignores the timing rules based on the card's card type. For"),
  (6913, "Chandra's first ability uses the stack and can be responded to, even if no targets were chosen."),
  (6914, "Chandra's last ability, by contrast, only allows you to cast spells that are red when you cast"),
  (6915, "Chandra's second ability checks the characteristics of the card you exiled to see if it's red."),
  (6916, "Colored mana components of emerge costs can't be reduced with emerge."),
  (6917, "Compelling Deterrence checks to see if you control a Zombie after the target nonland permanent"),
  (6918, "Cryptolith Fragment's second ability is a mana ability. Players can't respond to it or to the"),
  (6919, "Damage dealt to a battle causes that many defense counters to be removed from it."),
  (6920, "Disturb is found only on the front faces of some double-faced cards."),
  (6921, "Each creature with lifelink dealing combat damage causes a separate life-gaining event. For"),
  (6922, "Each creature's controller still chooses the player, planeswalker, or battle it attacks. The"),
  (6923, "Edgar Markov's eminence ability is a triggered ability. Edgar must be on the battlefield or in"),
  (6924, "Effects setting Angel's Tomb's base power and toughness to specific values that begin to apply"),
  (6925, "Emerge represents two static abilities that function while the spell with emerge is on the"),
  (6926, "Erupting Dreadwolf's triggered ability resolves before blockers are chosen. A creature dealt"),
  (6927, "Essence Flux checks whether the creature is a Spirit after it has returned from exile."),
  (6928, "Falkenrath Gorger's ability only applies while it's on the battlefield. If you discard it, it"),
  (6929, "First, the active player chooses whether to pay X life for each creature they control. Then"),
  (6930, "For more information on meld cards, see the Eldritch Moon mechanics article"),
  (6931, "For spells with {X} in their mana costs, use the value chosen for X to determine if the spell's"),
  (6932, "Gaining control of a creature doesn't cause you gain control of any Auras or Equipment attached"),
  (6933, "Gaining flying after it has become blocked won't cause Voice of the Blessed to become unblocked."),
  (6934, "Garruk Relentless's first ability is a state-triggered ability. It triggers once Garruk has two"),
  (6935, "Geistlight Snare costs {2} less if you control a Spirit and an enchantment. It also costs {2}"),
  (6936, "Ghoultree's ability can't reduce the total cost to cast the spell below {G}."),
  (6937, "Haunted Dead's last ability can only be activated while it's in your graveyard."),
  (6938, "Heartless Summoning's first ability can only reduce the generic mana portion of a creature"),
  (6939, "Helvault's first and third abilities are linked. Similarly, Helvault's second and third"),
  (6940, "If Angel's Tomb is already a creature when a creature enters under your control, you may choose"),
  (6941, "If Archghoul of Thraben and another Zombie you control die at the same time, this ability will"),
  (6942, "If Conduit of Storms attacks and you transform it into Conduit of Emrakul in response, you'll"),
  (6943, "If Demonic Taskmaster leaves the battlefield after its ability triggers but before it resolves,"),
  (6944, "If Faith Unbroken leaves the battlefield before its triggered ability resolves, the targeted"),
  (6945, "If Falkenrath Gorger leaves the battlefield before the madness trigger has resolved for a"),
  (6946, "If Grimgrin's last ability resolves, but the targeted creature isn't destroyed (perhaps because"),
  (6947, "If Jace's emblem's triggered ability doesn't counter the first spell an opponent casts (perhaps"),
  (6948, "If Kruin Outlaw somehow transforms after blockers have been declared but before combat ends,"),
  (6949, "If Memory Deluge is copied, no mana was spent to cast the copy, so X will be 0. The amount of"),
  (6950, "If Nebelgast Herald and another Spirit enter at the same time, Nebelgast Herald's last ability"),
  (6951, "If Olivia Voldaren deals lethal damage to a creature with its first activated ability, that"),
  (6952, "If Spell Queller leaves the battlefield before its \"enters\" ability resolves, its"),
  (6953, "If Splinterfright's controller has only one card in their library when its triggered ability"),
  (6954, "If Stitcher's Graft's last triggered ability triggers, but you don't control the permanent it"),
  (6955, "If Tamiyo's first ability targets two creatures, and both deal combat damage at the same time,"),
  (6956, "If Thalia enters the battlefield at the same time as an opponent's creatures or nonbasic lands,"),
  (6957, "If The Meathook Massacre enters the battlefield and it wasn't cast (or it was cast without"),
  (6958, "If Travel Preparations targets two creatures, and one of them is an illegal target by the time"),
  (6959, "If Voice of the Blessed is dealt lethal damage at the same time that you gain life, it won't"),
  (6960, "If a Blazing Torch controlled by one player somehow winds up equipping a creature a different"),
  (6961, "If a Siege never had defense counters on it (perhaps because a permanent became a copy of one),"),
  (6962, "If a Zombie card is put into your graveyard during your main phase and the stack is empty, you"),
  (6963, "If a battle has no defense counters, and it isn't the source of a triggered ability that has"),
  (6964, "If a battle that's being attacked somehow stops being a battle, it is removed from combat."),
  (6965, "If a card in a library has {X} in its mana cost, X is considered to be 0. If you find such a"),
  (6966, "If a card in a player's hand has {X} in its mana cost, X is considered to be 0."),
  (6967, "If a creature affected by Grisly Anglerfish's effect hasn't been under its controller's control"),
  (6968, "If a creature can't attack or block unless you return a permanent to your hand, and your hand"),
  (6969, "If a creature has multiple mana abilities with a cost of {T}, such as if you control two"),
  (6970, "If a creature with haste transforms and no longer has haste on the same turn that it comes"),
  (6971, "If a non-battle permanent that is already on the battlefield become a copy of a Siege, its"),
  (6972, "If a nontoken creature dies at the same time as Ulvenwald Mysteries leaves the battlefield, the"),
  (6973, "If a permanent that is represented by a double-faced card becomes a copy of a Siege, it will be"),
  (6974, "If a permanent that isn't a double-faced card becomes a copy of Biolume Egg and then is"),
  (6975, "If a player casts a card \"without paying its mana cost,\" they can't choose to cast it for any"),
  (6976, "If a player chooses to have Vexing Devil deal 4 damage to them, but some or all of that damage"),
  (6977, "If a replacement effect causes the top card of your library to go to a zone other than your"),
  (6978, "If a spell or ability an opponent controls states that something happens unless you sacrifice a"),
  (6979, "If a token or a card that isn't represented by a double-faced card becomes a copy of a Siege,"),
  (6980, "If all of the spell's targets are illegal when the spell tries to resolve, it won't resolve and"),
  (6981, "If an effect allows you to cast Memory Deluge without paying its mana cost, X will be 0. Memory"),
  (6982, "If an effect refers to a Blood token, it means any artifact token with the subtype Blood, even"),
  (6983, "If an effect requires you to pay some amount of mana to prevent Memory Deluge from being"),
  (6984, "If an effect states that a creature or land enters the battlefield tapped unless a condition is"),
  (6985, "If another ability of a source you control triggers when attackers are declared, such as that"),
  (6986, "If any player has 11 or more life as your upkeep begins, Cryptolith Fragment's last ability"),
  (6987, "If each player has 13 life as Triskaidekaphobia's ability resolves, the game ends in a draw."),
  (6988, "If multiple effects allow you to cast a Zombie creature spell from your graveyard, such as"),
  (6989, "If multiple effects say that a creature doesn't untap during your next untap step, those"),
  (6990, "If one of those creatures has one or more variants of the listed keywords (for example,"),
  (6991, "If the card has {X} in its mana cost, the player must choose 0 as the value of X when casting"),
  (6992, "If the copied creature card has an ability that defines its power and toughness, such as that"),
  (6993, "If the copied creature card has {X} in its mana cost, X is considered to be 0."),
  (6994, "If the defending player controls no creatures when Grimgrin attacks, the last ability will be"),
  (6995, "If the exiled card's owner casts it, the spell has no relation to the spell that player"),
  (6996, "If the player casts the exiled card, they do so as part of the resolution of Spell Queller's"),
  (6997, "If the target creature is an illegal target by the time Sever the Bloodline tries to resolve,"),
  (6998, "If the target creature is attacking, the defending player must assign at least one blocker to"),
  (6999, "If the target nonland permanent is an illegal target as Compelling Deterrence tries to resolve,"),
  (7000, "If the target of the reflexive triggered ability is an illegal target as that ability tries to"),
  (7001, "If the target permanent is an illegal target by the time Maelstrom Pulse tries to resolve, the"),
  (7002, "If the targeted creature is an illegal target by the time Grimgrin's last ability resolves, the"),
  (7003, "If the targeted creature is an illegal target by the time Sever the Bloodline resolves, it"),
  (7004, "If the targeted player loses the game while you control their turn during a multiplayer game,"),
  (7005, "If the targeted player skips their next turn, you'll control the next turn the affected player"),
  (7006, "If there are no other creatures on the battlefield when the morbid ability triggers, the"),
  (7007, "If there aren't two appropriate cards to choose, choose whichever you can and that player"),
  (7008, "If there's only one card in your library when Tower Geist enters, you'll look at that card and"),
  (7009, "If you activate Gryff's Boon's last ability and the target creature becomes an illegal target"),
  (7010, "If you activate Olivia Voldaren's last ability, and before that ability resolves you lose"),
  (7011, "If you activate the ability granted by Deadeye Navigator, the creature will be exiled, the pair"),
  (7012, "If you can't sacrifice a creature (perhaps because of Sigarda, Host of Herons), you can choose"),
  (7013, "If you cast Seize the Storm with no instant or sorcery cards in your graveyard and no cards"),
  (7014, "If you cast a spell for another cost \"rather than paying its mana cost,\" such as an emerge"),
  (7015, "If you cast one Zombie creature spell from your graveyard and then have a new Gisa and Geralf"),
  (7016, "If you choose Triskaidekaphobia's second mode and begin to resolve it while an opponent's life"),
  (7017, "If you choose not to cast a card with madness when the madness triggered ability resolves, it's"),
  (7018, "If you choose the second and third modes, and the targeted creature is controlled by the"),
  (7019, "If you control a creature that is both a Wolf and a Werewolf, it's counted only once for"),
  (7020, "If you control both a Wolf and a Werewolf, Hungry Ridgewolf still only gets +1/+0."),
  (7021, "If you control no other creatures, you won't sacrifice anything."),
  (7022, "If you control the only Vampire, Werewolf, or Zombie, you must target it with Slayer of the"),
  (7023, "If you control three Vildin-Pack Alphas and a Werewolf enters the battlefield under your"),
  (7024, "If you control three or more Wizards while you control Docent of Perfection, it won't transform"),
  (7025, "If you control three or more creatures with different powers and the target creature you"),
  (7026, "If you copy a double-faced creature card with Soul Separator's ability, the resulting Spirit"),
  (7027, "If you copy a permanent spell cast this way (perhaps with a card like Double Major), the copy"),
  (7028, "If you discard a Vampire creature card that already has a madness ability, you'll choose which"),
  (7029, "If you discard a card with madness to pay the cost of a spell or activated ability, that card's"),
  (7030, "If you discard a card with madness while a spell or ability is resolving, it moves immediately"),
  (7031, "If you gain an amount of life \"for each\" of something, that life is gained as one event and the"),
  (7032, "If you have a card in hand at the moment the trigger condition occurs, Bloodhall Priest's"),
  (7033, "If you have a colorless creature card in your graveyard while you control Grizzled Angler, it"),
  (7034, "If you have multiple opponents, Jace's emblem can trigger once each turn for each opponent."),
  (7035, "If you have no cards in hand when Bedlam Reveler's enters ability resolves, you just draw three"),
  (7036, "If you haven't gained life during the turn when your end step begins, Restless Bloodseeker's"),
  (7037, "If you reveal all of the cards in your library without revealing any basic land cards, you'll"),
  (7038, "If you sacrifice a Clue as part of casting a spell or activating an ability, the last ability"),
  (7039, "If you sacrifice a creature with {X} in its mana cost, that X is 0."),
  (7040, "If you transform Smoldering Werewolf into Erupting Dreadwolf after it has attacked, Erupting"),
  (7041, "If, during its controller's declare attackers step, Incited Rabble is tapped or is affected by"),
  (7042, "In a Commander game, your commander may be Bruna, the Fading Light or Gisela, the Broken Blade,"),
  (7043, "In a Two-Headed Giant game, Aurora of Emrakul's last ability causes each opponent to lose 3"),
  (7044, "In a Two-Headed Giant game, Cryptolith Fragment's last ability checks whether each team's life"),
  (7045, "In a Two-Headed Giant game, Cryptolith Fragment's mana ability causes each player to lose 1"),
  (7046, "In a Two-Headed Giant game, Thermo-Alchemist's activated ability deals 1 damage to each of your"),
  (7047, "In a Two-Headed Giant game, each team with 13 life loses the game, then each player on each"),
  (7048, "In a Two-Headed Giant game, life gained by your teammate won't cause the first ability to"),
  (7049, "In a multiplayer game, if Faith Unbroken's owner leaves the game, the exiled card will return"),
  (7050, "In a multiplayer game, if the protector of a battle leaves the game and that battle is not"),
  (7051, "Incited Rabble's controller still chooses which player, planeswalker, or battle it attacks."),
  (7052, "Inspiring Captain's triggered ability affects only creatures you control at the time it"),
  (7053, "Krallenhorde Howler's first ability can only reduce the generic mana portion of a creature"),
  (7054, "Krallenhorde Howler's first ability can reduce alternative costs such as madness costs."),
  (7055, "Losing or gaining first strike after first-strike damage has been dealt won't cause a creature"),
  (7056, "Lupine Prototype's restriction applies only at the moment that attackers and blockers are"),
  (7057, "Madness works independently of why you're discarding the card. You could discard it to pay a"),
  (7058, "Maelstrom Pulse has only one target. Other permanents with the same name will be destroyed even"),
  (7059, "Mana produced by Somberwald Sage can be spent on any part of a creature spell's total cost."),
  (7060, "Mana produced by Somberwald Sage can't be spent on activated abilities, even ones that put a"),
  (7061, "Mana produced by Somberwald Sage can't be spent on noncreature spells that would put creature"),
  (7062, "Memory Deluge cares about the mana you actually paid to cast it, not its mana cost. If you cast"),
  (7063, "Mist Raven's ability is mandatory. If Mist Raven is the only creature on the battlefield when"),
  (7064, "Moldgraf Millipede gets a +1/+1 counter for every creature card in your graveyard, including"),
  (7065, "Morkrut Banshee's morbid ability triggers only once, not once for each creature that has died"),
  (7066, "Multiple instances of any of the abilities Odric can grant your creatures are redundant."),
  (7067, "Multiple instances of deathtouch and/or lifelink on the same creature are redundant."),
  (7068, "Multiple player-controlling effects that affect the same player overwrite each other. The last"),
  (7069, "Mystic Retrieval can't target itself. It's on the stack when you choose its target."),
  (7070, "No player may take actions between the time an opponent chooses to be dealt damage by Vexing"),
  (7071, "No player may take any action between the two steps of Aberrant Researcher's triggered ability."),
  (7072, "Notably, if Edgar Markov is on the battlefield and its eminence ability triggers, but it's put"),
  (7073, "Odric's ability triggers at the beginning of each combat, not just combat on your turn, whether"),
  (7074, "On an opponent's turn, triggered abilities you control will resolve before any triggered"),
  (7075, "Once Deadeye Navigator or the creature it's paired with is exiled, the other creature will no"),
  (7076, "Once Deranged Assistant's ability has been activated, it can't be reversed for any reason. If"),
  (7077, "Once you begin to cast Eldritch Evolution, no player may take actions until you're done."),
  (7078, "Once you begin to cast Ghoultree, no player may take actions until you're done. Notably,"),
  (7079, "Once you begin to cast a spell with emerge, no player may take actions until you're done."),
  (7080, "Once you begin to cast the Zombie spell, losing control of Gisa and Geralf won't affect the"),
  (7081, "Only activated and triggered abilities on the stack are countered. Static abilities of objects"),
  (7082, "Only creatures controlled by a battle's protector can block creatures that are attacking that"),
  (7083, "Only creatures on the battlefield will be exiled. In other zones, they're \"creature cards,\" not"),
  (7084, "Only creatures you control when Rally the Peasants resolves will be affected. Creatures that"),
  (7085, "Only creatures you control when the third ability of Garruk, the Veil-Cursed resolves will"),
  (7086, "Only the +1/+1 counter is contingent on having three or more creatures with different powers."),
  (7087, "Only the player who controls the enchanted creature can activate the ability it gains from"),
  (7088, "Overcharged Amalgam's exploit ability can't target mana abilities. An activated mana ability is"),
  (7089, "Protection abilities only apply while the object with the ability is on the battlefield."),
  (7090, "Protection from instants means that Emrakul can't be the target of instant spells or activated"),
  (7091, "Removing all ice counters from Thing in the Ice some other way will not cause it to transform."),
  (7092, "Rise from the Tides is still on the stack while you count the number of instant and sorcery"),
  (7093, "Runebound Wolf's activated ability counts the number of Wolves and Werewolves you control at"),
  (7094, "Sacrificing a creature is part of Eldritch Evolution's cost. You can't sacrifice more creatures"),
  (7095, "Second Harvest copies all tokens, not only creature tokens."),
  (7096, "Second Harvest copies the original characteristics of each token as stated by the effect that"),
  (7097, "Sever the Bloodline has only one target. Other creatures with the same name will be exiled even"),
  (7098, "Sieges each have an intrinsic triggered ability. That ability is \"When the last defense counter"),
  (7099, "Sigarda's ability affects only sacrifices. It won't stop a creature from dying due to lethal"),
  (7100, "Since Captivating Vampire's activated ability doesn't have a tap symbol in its cost, you can"),
  (7101, "Since Siege Zombie's activated ability doesn't have a tap symbol in its cost, you can tap"),
  (7102, "Some delirium abilities that appear on instants and sorceries use the word \"instead.\" These"),
  (7103, "Some triggered abilities trigger \"whenever you sacrifice a Blood token.\" These abilities"),
  (7104, "Soulcipher Board's last ability triggers when a creature card is put into a graveyard from"),
  (7105, "Spells that can't be countered are exiled by Summary Dismissal. They won't resolve."),
  (7106, "Spells that can't be countered can be exiled by Spell Queller's ability. They won't resolve."),
  (7107, "Stitcher's Graft becomes unattached from the creature it's equipping if you equip it to a new"),
  (7108, "Tamiyo's first ability can target creatures you don't control. You'll draw a card, not their"),
  (7109, "Tamiyo's first ability sets up a delayed triggered ability that triggers even if Tamiyo has"),
  (7110, "The Human Soldier token that you'll create can't be the target to get +2/+2."),
  (7111, "The Spirit token has the color and mana cost (and thus mana value) of the original card; the"),
  (7112, "The Spirit token will be on the battlefield before the Zombie token enters."),
  (7113, "The abilities that transform a Werewolf back and forth look at the entire previous turn, even"),
  (7114, "The ability checks whether the sacrificed creature as it last existed on the battlefield was a"),
  (7115, "The ability that defines Crusader of Odric's power and toughness works in all zones, not just"),
  (7116, "The ability that defines Splinterfright's power and toughness works in all zones, not just the"),
  (7117, "The back face of each card with disturb has an ability that instructs its controller to exile"),
  (7118, "The card returned to its owner's hand may be the card they discard. If it's the only card in"),
  (7119, "The card types that could appear in your graveyard are artifact, battle, creature, enchantment,"),
  (7120, "The card types that could appear in your graveyard are artifact, battle, creature, enchantment,"),
  (7121, "The controller of the enchanted creature creates the Human token, even if they aren't the"),
  (7122, "The creature chosen to be sacrificed is still on the battlefield as the cost of the emerge"),
  (7123, "The creature that entered and caused the ability to trigger will also get a +1/+1 counter,"),
  (7124, "The damage dealt by Balefire Dragon's triggered ability isn't combat damage."),
  (7125, "The delirium ability of Traverse the Ulvenwald allows you to find a nonbasic land card."),
  (7126, "The effect of Captivating Vampire's activated ability has no duration. You retain control of"),
  (7127, "The emblem grants the activated ability to your creatures. Use the power of the creature as the"),
  (7128, "The emblem's triggered ability counters the first spell an opponent casts on each turn, not"),
  (7129, "The emblem's triggered ability looks for the actual amount of mana spent to cast the spell. If"),
  (7130, "The exiled card returns to the battlefield immediately after Faith Unbroken leaves the"),
  (7131, "The first ability of Voice of the Blessed triggers just once for each life-gaining event, no"),
  (7132, "The first ability of both Restless Bloodseeker and Bloodsoaked Reveler will trigger if you"),
  (7133, "The land card you return to your hand can be one you just milled or it can be one that was"),
  (7134, "The last ability is a triggered ability, not an activated ability. It doesn't allow you to"),
  (7135, "The mana cost and mana value of the spell are unchanged. Rooftop Storm only changes what you"),
  (7136, "The mana value of Lightning Axe is 1, no matter which additional cost you paid."),
  (7137, "The mana value of a creature spell with emerge isn't affected by whether its emerge cost is"),
  (7138, "The mana value of a permanent that's a double-faced card with its back face up is the mana"),
  (7139, "The mana value of the back face of a double-faced card is the mana value of its front face. The"),
  (7140, "The number of card types matters, not the number of cards. For example, Epitaph Golem (an"),
  (7141, "The number of creature cards in your graveyard is counted when Spider Spawning resolves."),
  (7142, "The number of creature cards in your graveyard is counted when the third ability of Garruk, the"),
  (7143, "The power and toughness of the Elemental token will change as the number of instant and sorcery"),
  (7144, "The power and toughness of the Zombie token are set as it's created based on the card as it"),
  (7145, "The power of the blocking creature and that of Howling Chorus are compared only at the moment"),
  (7146, "The power of the blocking creature and that of Shrill Howler are compared only at the moment"),
  (7147, "The process is repeated until you decline to put a land card onto the battlefield."),
  (7148, "The second ability of Garruk, the Veil-Cursed doesn't target a creature. However, when that"),
  (7149, "The set of creatures affected by Chittering Host's triggered ability is determined as the"),
  (7150, "The set of creatures affected by Inspiring Captain's ability is determined as the ability"),
  (7151, "The set of creatures affected by Odric's ability and how they are affected is determined as the"),
  (7152, "The set of creatures affected by the first ability of Arlinn, Embraced by the Moon is"),
  (7153, "The set of creatures affected by the triggered ability is determined as the ability resolves."),
  (7154, "The source of the damage is Blazing Torch, not the equipped creature. However, the equipped"),
  (7155, "The target creature with flying is chosen when the ability triggers and goes on the stack. You"),
  (7156, "The token copies exactly what was printed on the original permanent and nothing else (unless"),
  (7157, "The triggered ability can target any permanent, including one that's untapped or one that you"),
  (7158, "The triggered ability resolves before Decimator of the Provinces enters the battlefield, so it"),
  (7159, "The upkeep step is before the draw step, after the untap step. Asylum Visitor's first ability"),
  (7160, "The value of X is determined only once, as Bloodtithe Harvester's last ability resolves."),
  (7161, "The value of X will constantly update as the number of cards in your graveyard changes."),
  (7162, "Thermo-Alchemist's triggered ability resolves before the spell that caused it to trigger. It"),
  (7163, "To determine the total cost of a spell, start with the mana cost or alternative cost (such as a"),
  (7164, "To determine the total cost of a spell, start with the mana cost or alternative cost (such as a"),
  (7165, "To determine the total cost of a spell, start with the mana cost or alternative cost you're"),
  (7166, "To trigger the Werewolf's back face's transform ability, a single player must have cast two or"),
  (7167, "Token creatures dying never cause Soulcipher Board's last ability to trigger."),
  (7168, "Transforming is part of the triggered ability that puts invitation counters on Wedding"),
  (7169, "Unless a token is a copy of another permanent or was explicitly given a name by the effect that"),
  (7170, "Unlike Skirsdag High Priest itself, the two other creatures you tap to activate its ability"),
  (7171, "Untapping an attacking creature doesn't cause it to be removed from combat."),
  (7172, "Voldaren Ambusher's ability cares whether an opponent lost life this turn, not how their life"),
  (7173, "Voldaren Ambusher's ability counts the number of Vampires you control as it resolves. If"),
  (7174, "Voldaren Bloodcaster's last ability checks how many Blood tokens you have both as it triggers"),
  (7175, "Wedding Announcement keeps its invitation counters as it transforms into Wedding Festivity."),
  (7176, "Wedding Announcement's ability looks back in time to the combat phase of this turn, even if it"),
  (7177, "When Docent of Perfection transforms into Final Iteration, the instant or sorcery spell that's"),
  (7178, "When Liliana's first ability resolves, first the player whose turn it is chooses a card in hand"),
  (7179, "When Liliana's third ability resolves, you put each permanent the player controls into one of"),
  (7180, "When Neglected Heirloom transforms, it remains attached to the creature it's attached to. If"),
  (7181, "When Thing in the Ice's triggered ability transforms it, Awoken Horror's ability will trigger"),
  (7182, "When an effect returns the exiled card \"under your control,\" you control it indefinitely after"),
  (7183, "When determining how much damage a creature with trample may assign to the player or"),
  (7184, "When the ability that transforms Arlinn Kord into Arlinn, Embraced by the Moon (or vice versa)"),
  (7185, "When you cast a spell using a card's disturb ability, the card is put onto the stack with its"),
  (7186, "While a spell is on the stack, it is neither in your graveyard nor in exile, so it won't"),
  (7187, "While resolving Furyblade Vampire's triggered ability, you can't discard multiple cards to"),
  (7188, "You can activate Duskwatch Recruiter's first ability in response to its triggered ability."),
  (7189, "You can activate Liliana's first ability even if some or all players will be unable to discard"),
  (7190, "You can activate the ability Lunarch Mantle grants to your enchanted creature by sacrificing"),
  (7191, "You can activate the ability of Olivia's Dragoon more than once in a turn, even if it already"),
  (7192, "You can control two of this permanent, one front-face up and the other back-face up, at the"),
  (7193, "You can sacrifice Falkenrath Torturer itself to activate its ability."),
  (7194, "You can sacrifice Indulgent Aristocrat to pay the cost of its own activated ability."),
  (7195, "You can sacrifice the creature Demonmail Hauberk is equipping in order to equip it to another"),
  (7196, "You can tap any untapped creature you control, including one you haven't controlled"),
  (7197, "You can't activate Griselbrand's ability if you have 6 or less life."),
  (7198, "You can't activate a loyalty ability of Arlinn Kord and later that turn after she transforms"),
  (7199, "You can't activate a loyalty ability of Garruk Relentless and later that turn after he"),
  (7200, "You can't cast Clear Shot unless you choose a creature you control and a creature you don't"),
  (7201, "You can't discard Edgar's Awakening just because you want to. In order to discard it, a rule or"),
  (7202, "You can't pay more life than you have."),
  (7203, "You can't sacrifice Biolume Egg unless another effect allows you to."),
  (7204, "You can't sacrifice a Blood token to pay multiple costs."),
  (7205, "You can't target the same creature twice to put two +1/+1 counters on it."),
  (7206, "You check your life total to see if Chalice of Life transforms only when its ability resolves."),
  (7207, "You choose all targets for the spell after revealing cards you want to splice, including any"),
  (7208, "You choose one of the modes even if no player will lose the game. Players will still gain or"),
  (7209, "You choose which player, planeswalker, or battle each token is attacking as you create the"),
  (7210, "You control Bound by Moonsilver even while it enchants an opponent's creature. Only you can"),
  (7211, "You don't add or remove loyalty counters from Garruk Relentless when he transforms into Garruk,"),
  (7212, "You don't choose a target for Sorin's second ability at the time you activate it. Rather, a"),
  (7213, "You may reveal the card even if it's not an instant or sorcery. Whether or not you reveal it,"),
  (7214, "You may sacrifice a creature with a mana value of 0, such as a token creature that's not a copy"),
  (7215, "You may sacrifice a creature with mana value greater than or equal to the emerge cost. If you"),
  (7216, "You may sacrifice any two lands with the subtype Island to activate Biolume Serpent's ability,"),
  (7217, "You must choose two appropriate cards if able."),
  (7218, "You must follow the normal timing permissions and restrictions of the Zombie spell you cast"),
  (7219, "You must pay all costs for spells cast via Chandra's last two abilities. For the middle"),
  (7220, "You must pay the costs to cast that Zombie spell. If it has an alternative cost, you may cast"),
  (7221, "You must sacrifice exactly one creature to cast this spell; you can't cast it without"),
  (7222, "You must still pay any mandatory additional costs, such as exiling a creature card from your"),
  (7223, "You repeat the process as part of Cultivator Colossus's triggered ability's resolution. If the"),
  (7224, "You reveal all cards you intend to splice at the same time. Each individual card can be spliced"),
  (7225, "You'll add mana at the beginning of the next main phase whether or not Conduit of Storms (or"),
  (7226, "You'll create a Human Soldier token if you control any Equipment, not just one attached to the"),
  (7227, "You'll create only one token, no matter how many Equipment you control beyond the first."),
  (7228, "Your starting life total is the life total you began the game with. For most two-player")
] == none

end Mtg.Engine.InrRulingTests.Part4
end

/-! ## Consolidated from `Mb2OracleTests.lean` -/

section
/-!
# Mystery Booster 2 (MB2) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Mystery Booster 2* (MB2) is recorded
in `uniqueOracleRulings`. Full MB2 catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover MB2's core mechanics and
official Gatherer rulings:
- **Spirit of the Labyrinth** (`8507`, `8543`, `8550`, `8679`):
  - Caps every player to at most one card drawn per turn (multi-draw draws only one) and sees cards drawn earlier in the turn before Spirit entered.
- **Narset, Parter of Veils** (`8516`, `8594`, `8610`, `8707`):
  - Caps opponents to one draw per turn (including seeing earlier draws that turn) while its controller draws freely.
- **Karn, the Great Creator** (`8433`, `8584`, `8585`):
  - Locks opponents' battlefield artifact activated abilities (including mana abilities) while permitting its controller's; `+1` animates a noncreature artifact into an MV/MV artifact creature until your next turn.
- **Giver of Runes** (`8428`, `8608`, `8618`):
  - Grants protection from a chosen color (fizzling an in-flight red spell) or protection from colorless (blocking colorless blockers/targeting).
- **Dryad Arbor** (`8455`, `8456`, `8471`, `8484`, `8485`, `8497`):
  - Played as a land without using the stack, green via color indicator in all zones, Forest Dryad land creature with summoning sickness, taps for `{G}` once ready.
- **Final Fortune** (`8544`):
  - Grants an extra turn with a delayed end-step trigger that causes the caster to lose the game at that extra turn's end step.
- **Dead Ringers** (`8447`, `8451`):
  - Destroys both nonblack target creatures iff they have the exact same color set (both mono-green or both colorless) and destroys neither if their color sets differ.
- **Torpor Orb** (`8431`, `8495`, `8590`, `8611`, `8655`, `8661`):
  - Suppresses creature ETB triggered abilities while leaving "as enters" counter replacement effects intact.
- **Pact of Negation** (`8491`, `8492`):
  - `{0}` blue instant countering a spell and creating a next-upkeep pay `{3}{U}{U}` or lose trigger; countered Pact creates no delayed trigger.
- **Urza's Saga** (`8436`, `8468`, `8667`, `8668`, `8673`):
  - Played as an Enchantment Land — Urza's Saga; chapter I grants `{T}: Add {C}`, chapter II grants the Construct token ability, and chapter III searches for a `{0}` or `{1}` artifact card before sacrificing.
- **Abrupt Decay** (`8430`), **Archon of Emeria** (`8440`), **Containment Priest** (`8452`, `8482`, `8483`), **Death's Shadow** (`8454`), **Hollow One** (`8476`, `8477`), and **Hydroblast** (`8480`).
-/

namespace Mtg.Engine.Mb2RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14747
#guard uniqueMb2OracleRulingCount == 564
#guard uniqueMb2OracleRulings.all (fun r => (mb2Ruling r.id).id == r.id)
#guard uniqueMb2OracleRulings.all (fun r => r.sets.any (· == "mb2"))
#guard (uniqueMb2OracleRulings.filter (fun r => r.id ≥ 8423)).size == 285

end Mtg.Engine.Mb2RulingTests.Part1

namespace Mtg.Engine.Mb2RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mb2Main : Game :=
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

private def testDrawTwo : CardDef :=
  fromOracle [
    "Draw Two MB2 Test",
    "{U}",
    "Instant",
    "Draw two cards."
  ]

private def testDrawOne : CardDef :=
  fromOracle [
    "Draw One MB2 Test",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def testCounterspell : CardDef :=
  fromOracle [
    "Counter MB2 Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testEntersWithCounter : CardDef :=
  fromOracle [
    "Counter Golem MB2 Test",
    "{2}",
    "Artifact Creature — Golem",
    "1/1",
    "This creature enters with a +1/+1 counter on it."
  ]

private def testReanimate : CardDef :=
  fromOracle [
    "Reanimate MB2 Test",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def testReanimateArtifact : CardDef :=
  fromOracle [
    "Reanimate Artifact MB2 Test",
    "{W}",
    "Sorcery",
    "Return target artifact card from your graveyard to the battlefield."
  ]

private def testMarchOfTheMachines : CardDef := {
  name := "March Animation MB2 Test"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none
      { zones := .battlefield, pred := .all #[.hasType .artifact, .not (.hasType .creature)] }
      (.modifyTypes { mode := .add, types := #[.creature] })
  ]
}

private def testNonbasicLand : CardDef :=
  fromOracle [
    "Nonbasic Test Land MB2",
    "Land",
    "{T}: Add {C}."
  ]

private def testCycleCard : CardDef :=
  fromOracle [
    "Cycle Pebble MB2 Test",
    "{1}",
    "Artifact",
    "Cycling {0} ({0}, Discard this card: Draw a card.)"
  ]

/-! ### Spirit of the Labyrinth (8507, 8543, 8550, 8679) -/

#guard
  -- Branch A: With Spirit of the Labyrinth on the battlefield, "Draw two cards" draws only 1 card!
  let gA := addPermanent mb2Main spiritOfTheLabyrinth ⟨0⟩ ⟨0⟩
  let gA := withBlueMana (addToHand gA testDrawTwo ⟨0⟩) ⟨0⟩ 1
  let d2 := handCardNamed gA ⟨0⟩ "Draw Two MB2 Test"
  let gA1 := Idle.settle (mustApply (mustApply gA ⟨0⟩ (.cast d2.id)) ⟨0⟩ .pay) 50
  let multiDrawOk := (gA1.handObjects ⟨0⟩).size == 1
  -- Branch B: P0 draws 1 card BEFORE Spirit enters, then Spirit enters, then "Draw a card" draws 0!
  let gB := withWhiteMana (withBlueMana (addToHand (addToHand (addToHand mb2Main testDrawOne ⟨0⟩) spiritOfTheLabyrinth ⟨0⟩) testDrawOne ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let d1a := handCardNamed gB ⟨0⟩ "Draw One MB2 Test"
  let gB1 := Idle.settle (mustApply (mustApply gB ⟨0⟩ (.cast d1a.id)) ⟨0⟩ .pay) 50
  let handAfterFirst := (gB1.handObjects ⟨0⟩).size
  let sp := handCardNamed gB1 ⟨0⟩ "Spirit of the Labyrinth"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 50
  let d1b := handCardNamed gB2 ⟨0⟩ "Draw One MB2 Test"
  let gB3 := Idle.settle (mustApply (mustApply gB2 ⟨0⟩ (.cast d1b.id)) ⟨0⟩ .pay) 50
  -- After casting Spirit (-1) and Draw One (-1) with 0 drawn, hand shrinks by 2 from `handAfterFirst`
  let retroactiveOk := (gB3.handObjects ⟨0⟩).size + 2 == handAfterFirst
  multiDrawOk && retroactiveOk

/-! ### Narset, Parter of Veils (8516, 8594, 8610, 8707) -/

#guard
  -- Narset under P0's control caps P1 to 1 draw/turn while P0 draws both cards of "Draw two cards"!
  let g0 := FraRulingTests.enterPermanent mb2Main narsetParterOfVeils ⟨0⟩
  let g0 := withBlueMana (addToHand g0 testDrawTwo ⟨0⟩) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand g0 testDrawTwo ⟨1⟩) ⟨1⟩ 1
  -- P0 casts Draw Two -> draws 2 cards
  let d0 := handCardNamed g0 ⟨0⟩ "Draw Two MB2 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast d0.id)) ⟨0⟩ .pay) 50
  let p0Ok := (g1.handObjects ⟨0⟩).size == 2
  -- P0 passes priority so P1 casts instant Draw Two -> draws ONLY 1 card!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let d1 := handCardNamed gP1 ⟨1⟩ "Draw Two MB2 Test"
  let g2 := Idle.settle (mustApply (mustApply gP1 ⟨1⟩ (.cast d1.id)) ⟨1⟩ .pay) 50
  let p1Ok := (g2.handObjects ⟨1⟩).size == 1
  p0Ok && p1Ok

/-! ### Karn, the Great Creator (8433, 8584, 8585) -/

#guard
  -- P0 controls Karn: P1's artifact activated abilities (including mana abilities like Sol Ring!)
  -- cannot be activated, while P0's Sol Ring CAN be activated; and Karn's +1 animates a
  -- noncreature artifact (Torpor Orb, MV 2) into a 2/2 artifact creature until P0's next turn!
  let g0 := addPermanent (addPermanent (addPermanent (FraRulingTests.enterPermanent mb2Main karnTheGreatCreator ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) solRing ⟨1⟩ ⟨1⟩) torporOrb ⟨0⟩ ⟨0⟩
  let p0Ring := (g0.battlefield.find? fun o => o.printed.name == "Sol Ring" && g0.controlledBy o ⟨0⟩).get!
  let p1Ring := (g0.battlefield.find? fun o => o.printed.name == "Sol Ring" && g0.controlledBy o ⟨1⟩).get!
  let p0CanTap := (g0.apply ⟨0⟩ (.tapForMana p0Ring.id .colorless)).isOk
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let p1Blocked := isErr (gP1.apply ⟨1⟩ (.tapForMana p1Ring.id .colorless))
  let karn := namedPermanent g0 "Karn, the Great Creator"
  let orb := namedPermanent g0 "Torpor Orb"
  let gAnim := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate karn.id 0)) ⟨0⟩ (.target (.permanent orb.id))) 50
  let orbAnim := namedPermanent gAnim "Torpor Orb"
  let animOk := gAnim.isCreature orbAnim && gAnim.isArtifact orbAnim &&
    gAnim.power orbAnim == 2 && gAnim.toughness orbAnim == 2
  p0CanTap && p1Blocked && animOk

/-! ### Giver of Runes (8428, 8608, 8618) -/

#guard
  -- Branch A (ruling 8428): In response to P1's Shock targeting Grizzly Bears, P0 activates
  -- Giver of Runes choosing Red (mode 3) -> Bears gains protection from red and Shock fizzles!
  let g0 := readyBf (addPermanent (addPermanent mb2Main giverOfRunes ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let bears := namedPermanent gP1 "Grizzly Bears"
  let gStack := mustApply (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) ⟨1⟩ .pass
  let giver := namedPermanent gStack "Giver of Runes"
  let gAct := mustApply (mustApply gStack ⟨0⟩ (.activate giver.id 0)) ⟨0⟩ (.target (.permanent bears.id))
  let gColor := skipUntilPending gAct
    (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.color ..)) => true | _ => false) 40
  let gRedDone := Idle.settle (mustApply gColor ⟨0⟩ (.chooseMode 3)) 50
  let redProtOk := onBattlefield gRedDone "Grizzly Bears" &&
    (namedPermanent gRedDone "Grizzly Bears").status.damage == 0
  -- Branch B: Choosing colorless (.decline) grants protection from colorless (cannot be blocked by Hollow One!)
  let gB0 := readyBf (addPermanent (addPermanent (addPermanent mb2Main giverOfRunes ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hollowOne ⟨1⟩ ⟨1⟩)
  let giverB := namedPermanent gB0 "Giver of Runes"
  let bearsB := namedPermanent gB0 "Grizzly Bears"
  let gBColor := skipUntilPending (mustApply (mustApply gB0 ⟨0⟩ (.activate giverB.id 0)) ⟨0⟩ (.target (.permanent bearsB.id)))
    (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.color ..)) => true | _ => false) 40
  let gBProt := Idle.settle (mustApply gBColor ⟨0⟩ .decline) 50
  let hollowB := namedPermanent gBProt "Hollow One"
  let gBlk := skipToPending (mustApply (skipToPending gBProt .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bearsB.id])) .declareBlockers 40
  let colorlessProtOk := isErr (gBlk.apply ⟨1⟩ (.declareBlockers #[(hollowB.id, bearsB.id)]))
  redProtOk && colorlessProtOk

/-! ### Dryad Arbor (8455, 8456, 8471, 8484, 8485, 8497) -/

#guard
  -- Dryad Arbor is green via color indicator in hand & on battlefield, played as a land with
  -- zero stack, has Forest + Dryad subtypes, enters summoning-sick, and taps for {G} once ready!
  let g0 := addToHand mb2Main dryadArbor ⟨0⟩
  let daHand := handCardNamed g0 ⟨0⟩ "Dryad Arbor"
  let greenInHand := (g0.colors daHand).green
  let g1 := mustApply g0 ⟨0⟩ (.playLand daHand.id)
  let daBf := namedPermanent g1 "Dryad Arbor"
  let playedAsLand := g1.stack.isEmpty && (g1.colors daBf).green &&
    g1.isLand daBf && g1.isCreature daBf &&
    (g1.subtypes daBf).contains .forest && (g1.subtypes daBf).contains .dryad &&
    daBf.status.summoningSick
  let sickBlocked := isErr (g1.apply ⟨0⟩ (.tapForMana daBf.id (.colored .green)))
  let gReady := readyBf g1
  let daReady := namedPermanent gReady "Dryad Arbor"
  let tapsForGreen := (gReady.apply ⟨0⟩ (.tapForMana daReady.id (.colored .green))).isOk
  greenInHand && playedAsLand && sickBlocked && tapsForGreen

/-! ### Final Fortune (8544) -/

#guard
  -- Branch A: Single Final Fortune grants an extra turn and loses at that extra turn's end step.
  let g0 := withRedMana (addToHand mb2Main finalFortune ⟨0⟩) ⟨0⟩ 2
  let ff := handCardNamed g0 ⟨0⟩ "Final Fortune"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id)) ⟨0⟩ .pay) 50
  let gExtraMain := skipToNextTurnMain g1 ⟨0⟩ 120
  let gotExtraTurn := gExtraMain.activePlayer == ⟨0⟩ && gExtraMain.turnNumber == g1.turnNumber + 1 && !gExtraMain.over
  let gExtraEnd := Idle.settle (skipTo gExtraMain .end 80) 50
  let branchA := gotExtraTurn && gExtraEnd.over && (gExtraEnd.player ⟨0⟩).lost && !(gExtraEnd.player ⟨1⟩).lost
  -- Branch B (CR 500.7 LIFO): Final Fortune followed by Temporal Manipulation in the same turn:
  -- Temporal Manipulation's extra turn happens FIRST (end step survives!), and Final Fortune's
  -- extra turn happens SECOND (loses at THAT turn's end step!).
  let gB0 := withBlueMana (withRedMana (addToHand (addToHand mb2Main finalFortune ⟨0⟩) temporalManipulation ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 5
  let ffB := handCardNamed gB0 ⟨0⟩ "Final Fortune"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.cast ffB.id)) ⟨0⟩ .pay) 50
  let tmB := handCardNamed gB1 ⟨0⟩ "Temporal Manipulation"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast tmB.id)) ⟨0⟩ .pay) 50
  let gBExtra1 := skipToNextTurnMain gB2 ⟨0⟩ 120
  let gBExtra2 := skipToNextTurnMain gBExtra1 ⟨0⟩ 140
  let survivedFirstExtra := !gBExtra2.over && gBExtra2.activePlayer == ⟨0⟩ &&
    gBExtra2.turnNumber == gB2.turnNumber + 2
  let gBExtra2End := Idle.settle (skipTo gBExtra2 .end 80) 50
  let branchB := survivedFirstExtra && gBExtra2End.over && (gBExtra2End.player ⟨0⟩).lost
  -- Branch C: Ending the Final Fortune extra turn early with Time Stop skips its end step;
  -- the delayed trigger expires and does NOT fire on any future turn!
  let gC0 := withRedMana (addToHand (addToHand mb2Main finalFortune ⟨0⟩) timeStop ⟨0⟩) ⟨0⟩ 2
  let ffC := handCardNamed gC0 ⟨0⟩ "Final Fortune"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast ffC.id)) ⟨0⟩ .pay) 50
  let gCExtra := withBlueMana (skipToNextTurnMain gC1 ⟨0⟩ 120) ⟨0⟩ 6
  let tsC := handCardNamed gCExtra ⟨0⟩ "Time Stop"
  let gCStopped := Idle.settle (mustApply (mustApply gCExtra ⟨0⟩ (.cast tsC.id)) ⟨0⟩ .pay) 60
  let gCNextP0 := skipToNextTurnMain gCStopped ⟨0⟩ 200
  let gCNextP0End := Idle.settle (skipTo gCNextP0 .end 80) 50
  let branchC := !gCNextP0End.over && !(gCNextP0End.player ⟨0⟩).lost
  -- Branch D: Two Final Fortunes in the same turn: Stifling the first extra turn's end-step
  -- trigger lets P0 survive turn 1, and the second extra turn STILL creates its own end-step loss!
  let gD0 := withRedMana (addToHand (addToHand (addToHand mb2Main finalFortune ⟨0⟩) finalFortune ⟨0⟩) stifle ⟨0⟩) ⟨0⟩ 4
  let ffD1 := handCardNamed gD0 ⟨0⟩ "Final Fortune"
  let gD1 := Idle.settle (mustApply (mustApply gD0 ⟨0⟩ (.cast ffD1.id)) ⟨0⟩ .pay) 50
  let ffD2 := handCardNamed gD1 ⟨0⟩ "Final Fortune"
  let gD2 := Idle.settle (mustApply (mustApply gD1 ⟨0⟩ (.cast ffD2.id)) ⟨0⟩ .pay) 50
  let gDExtra1 := skipToNextTurnMain gD2 ⟨0⟩ 120
  let gDTrig := withBlueMana (skipTo gDExtra1 .end 80) ⟨0⟩ 1
  let trigStackId := gDTrig.stack.back!.objectId
  let stf := handCardNamed gDTrig ⟨0⟩ "Stifle"
  let gDStifled := Idle.settle (mustApply (mustApply (mustApply gDTrig ⟨0⟩ (.cast stf.id)) ⟨0⟩ (.target (.card trigStackId))) ⟨0⟩ .pay) 50
  let gDExtra2 := skipToNextTurnMain gDStifled ⟨0⟩ 120
  let survivedTurn1 := !gDExtra2.over && gDExtra2.activePlayer == ⟨0⟩
  let gDExtra2End := Idle.settle (skipTo gDExtra2 .end 80) 50
  let branchD := survivedTurn1 && gDExtra2End.over && (gDExtra2End.player ⟨0⟩).lost
  branchA && branchB && branchC && branchD

/-! ### Dead Ringers (8447, 8451) -/

#guard
  -- Dead Ringers destroys both nonblack target creatures iff they share the exact same color set!
  -- Branch A: two mono-green creatures (Grizzly Bears + Llanowar Elves) -> both destroyed
  let gA := withBlackMana (addToHand (addPermanent (addPermanent mb2Main grizzlyBears ⟨1⟩ ⟨1⟩) llanowarElves ⟨1⟩ ⟨1⟩) deadRingers ⟨0⟩) ⟨0⟩ 5
  let drA := handCardNamed gA ⟨0⟩ "Dead Ringers"
  let bA := namedPermanent gA "Grizzly Bears"
  let eA := namedPermanent gA "Llanowar Elves"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA ⟨0⟩ (.cast drA.id)) ⟨0⟩ (.targets #[.permanent bA.id, .permanent eA.id])) ⟨0⟩ .pay) 50
  let sameGreenOk := !onBattlefield gA1 "Grizzly Bears" && !onBattlefield gA1 "Llanowar Elves"
  -- Branch B: two colorless creatures (two Hollow Ones) -> both destroyed
  let gB := withBlackMana (addToHand (addPermanent (addPermanent mb2Main hollowOne ⟨1⟩ ⟨1⟩) hollowOne ⟨1⟩ ⟨1⟩) deadRingers ⟨0⟩) ⟨0⟩ 5
  let drB := handCardNamed gB ⟨0⟩ "Dead Ringers"
  let hollows := gB.battlefield.filter (·.printed.name == "Hollow One")
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB ⟨0⟩ (.cast drB.id)) ⟨0⟩ (.targets #[.permanent hollows[0]!.id, .permanent hollows[1]!.id])) ⟨0⟩ .pay) 50
  let bothColorlessOk := !onBattlefield gB1 "Hollow One"
  -- Branch C: mono-green Grizzly Bears + mono-red Hill Giant -> different colors, NEITHER destroyed!
  let gC := withBlackMana (addToHand (addPermanent (addPermanent mb2Main grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) deadRingers ⟨0⟩) ⟨0⟩ 5
  let drC := handCardNamed gC ⟨0⟩ "Dead Ringers"
  let bC := namedPermanent gC "Grizzly Bears"
  let hC := namedPermanent gC "Hill Giant"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.cast drC.id)) ⟨0⟩ (.targets #[.permanent bC.id, .permanent hC.id])) ⟨0⟩ .pay) 50
  let diffColorOk := onBattlefield gC1 "Grizzly Bears" && onBattlefield gC1 "Hill Giant"
  sameGreenOk && bothColorlessOk && diffColorOk

/-! ### Torpor Orb (8431, 8495, 8590, 8611, 8655, 8661) -/

#guard
  -- Torpor Orb suppresses creature ETB triggers (Rusko does NOT conjure Midnight Clock),
  -- while "as enters" replacement effects (entering with a +1/+1 counter) still apply!
  let g0 := addPermanent mb2Main torporOrb ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withBlackMana (addToHand (addToHand g0 ruskoClockmaker ⟨0⟩) testEntersWithCounter ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4
  let rusko := handCardNamed g0 ⟨0⟩ "Rusko, Clockmaker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rusko.id)) ⟨0⟩ .pay) 50
  let etbSuppressed := onBattlefield g1 "Rusko, Clockmaker" && !onBattlefield g1 "Midnight Clock"
  let golem := handCardNamed g1 ⟨0⟩ "Counter Golem MB2 Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast golem.id)) ⟨0⟩ .pay) 50
  let golemBf := namedPermanent g2 "Counter Golem MB2 Test"
  let replacementIntact := golemBf.status.plusOnePlusOne == 1 && g2.power golemBf == 2
  etbSuppressed && replacementIntact

/-! ### Pact of Negation (8491, 8492) -/

#guard
  -- Branch A: Pact of Negation counters P1's Shock for {0}, creating next-upkeep trigger to pay {3}{U}{U}:
  -- declining at next upkeep loses the game!
  let g0 := withRedMana (addToHand (addToHand mb2Main pactOfNegation ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 1
  let pactHand := handCardNamed g0 ⟨0⟩ "Pact of Negation"
  let isBlue := (g0.colors pactHand).blue
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let gOnStack := mustApply (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) ⟨1⟩ .pass
  let shStackId := gOnStack.stack.back!.objectId
  let gPactDone := Idle.settle (mustApply (mustApply gOnStack ⟨0⟩ (.cast pactHand.id)) ⟨0⟩ (.target (.card shStackId))) 50
  let counteredOk := (gPactDone.player ⟨0⟩).life == 20
  let gUpkeepPay := skipUntilPending gPactDone
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 180
  let gLost := Idle.settle (mustApply gUpkeepPay ⟨0⟩ .decline) 50
  let upkeepLossOk := gLost.over && (gLost.player ⟨0⟩).lost && !(gLost.player ⟨1⟩).lost
  -- Branch B (ruling 8491): If Pact of Negation is countered, NO delayed upkeep trigger is created!
  let gC0 := withBlueMana (addToHand gOnStack testCounterspell ⟨1⟩) ⟨1⟩ 2
  let gC1 := mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast pactHand.id)) ⟨0⟩ (.target (.card shStackId))) ⟨0⟩ .pass
  let pactStackId := gC1.stack.back!.objectId
  let ctr := handCardNamed gC1 ⟨1⟩ "Counter MB2 Test"
  let gC2 := Idle.settle (mustApply (mustApply (mustApply gC1 ⟨1⟩ (.cast ctr.id)) ⟨1⟩ (.target (.card pactStackId))) ⟨1⟩ .pay) 50
  let gNextMain := skipToNextTurnMain gC2 ⟨0⟩ 200
  let noTriggerWhenCountered := !gNextMain.over && (gC2.player ⟨0⟩).life == 18
  isBlue && counteredOk && upkeepLossOk && noTriggerWhenCountered

/-! ### Urza's Saga (8436, 8468, 8667, 8668, 8673) -/

#guard
  -- Urza's Saga is played as a land, enters with 1 lore counter granting `{T}: Add {C}`,
  -- advances to chapter II on next turn (gaining Construct creation), and on chapter III searches
  -- for a `{0}` or `{1}` artifact (`Sol Ring`) onto the battlefield and sacrifices itself!
  let g0 := clearLibrary (addToHand mb2Main urzasSaga ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 solRing ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) forest ⟨0⟩
  let sagaHand := handCardNamed g0 ⟨0⟩ "Urza's Saga"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand sagaHand.id)) 50
  let saga1 := namedPermanent g1 "Urza's Saga"
  let ch1Ok := saga1.status.lore == 1 && (g1.apply ⟨0⟩ (.tapForMana saga1.id .colorless)).isOk
  let gTurn2 := skipToNextTurnMain g1 ⟨0⟩ 180
  let saga2 := namedPermanent gTurn2 "Urza's Saga"
  let ch2Ok := saga2.status.lore == 2
  let gTurn3Search := skipUntilPending gTurn2
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 180
  let ringLib := (gTurn3Search.objects.find? fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Sol Ring").get!
  let gTurn3Done := Idle.settle (mustApply gTurn3Search ⟨0⟩ (.choosePermanents #[ringLib.id])) 60
  let ch3Ok := onBattlefield gTurn3Done "Sol Ring" && !onBattlefield gTurn3Done "Urza's Saga"
  ch1Ok && ch2Ok && ch3Ok

/-! ### Abrupt Decay (8430) -/

#guard
  -- Counterspell can legally target Abrupt Decay on the stack, resolves without countering it,
  -- and Abrupt Decay still resolves and destroys Torpor Orb (MV 2)!
  let g0 := addPermanent mb2Main torporOrb ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withGreenMana (addToHand g0 abruptDecay ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand g0 testCounterspell ⟨1⟩) ⟨1⟩ 2
  let ad := handCardNamed g0 ⟨0⟩ "Abrupt Decay"
  let orb := namedPermanent g0 "Torpor Orb"
  let gStack := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ad.id)) ⟨0⟩ (.target (.permanent orb.id))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let adStackId := gStack.stack.back!.objectId
  let ctr := handCardNamed gStack ⟨1⟩ "Counter MB2 Test"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gStack ⟨1⟩ (.cast ctr.id)) ⟨1⟩ (.target (.card adStackId))) ⟨1⟩ .pay) 50
  !onBattlefield gDone "Torpor Orb"

/-! ### Archon of Emeria (8440) -/

#guard
  -- Archon of Emeria looks at the ENTIRE turn: after P0 casts one spell and Archon enters,
  -- P0 cannot cast another spell that turn; and opponents' nonbasic lands enter tapped!
  let g0 := addPermanent (addToHand (addToHand mb2Main indicate ⟨0⟩) indicate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let ind1 := handCardNamed g0 ⟨0⟩ "Indicate"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ind1.id)) ⟨0⟩ (.target (.permanent bears.id))) 50
  let g2 := addPermanent g1 archonOfEmeria ⟨1⟩ ⟨1⟩
  let ind2 := handCardNamed g2 ⟨0⟩ "Indicate"
  let blockedSecond := isErr (g2.apply ⟨0⟩ (.cast ind2.id))
  let g3 := addToHand g2 testNonbasicLand ⟨0⟩
  let nbl := handCardNamed g3 ⟨0⟩ "Nonbasic Test Land MB2"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.playLand nbl.id)) 40
  let nonbasicTapped := (namedPermanent g4 "Nonbasic Test Land MB2").status.tapped
  blockedSecond && nonbasicTapped

/-! ### Containment Priest (8452, 8482, 8483, 8504) -/

#guard
  -- Branch A & B: Cast creature enters normally; reanimated creature without being cast is exiled!
  let g0 := addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToGraveyard (addToHand (addToHand g0 grizzlyBears ⟨0⟩) testReanimate ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) 50
  let castEntered := onBattlefield g1 "Grizzly Bears"
  let g1 := withBlackMana g1 ⟨0⟩ 1
  let rean := handCardNamed g1 ⟨0⟩ "Reanimate MB2 Test"
  let hgGy := namedGraveyardCard g1 ⟨0⟩ "Hill Giant"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast rean.id)) ⟨0⟩ (.target (.card hgGy.id))) ⟨0⟩ .pay) 50
  let noncastExiled := !onBattlefield g2 "Hill Giant" &&
    g2.objects.any fun o => o.zone == .exile && o.printed.name == "Hill Giant"
  -- Branch C (ruling 8504, CR 614.12 lookahead): Noncreature artifact (`Torpor Orb`) entering
  -- without being cast while static artifact animation is on board enters AS a creature -> EXILED!
  let gC0 := addPermanent (addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩) testMarchOfTheMachines ⟨0⟩ ⟨0⟩
  let gC0 := withWhiteMana (addToGraveyard (addToHand gC0 testReanimateArtifact ⟨0⟩) torporOrb ⟨0⟩) ⟨0⟩ 1
  let reanArt := handCardNamed gC0 ⟨0⟩ "Reanimate Artifact MB2 Test"
  let orbGy := namedGraveyardCard gC0 ⟨0⟩ "Torpor Orb"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast reanArt.id)) ⟨0⟩ (.target (.card orbGy.id))) ⟨0⟩ .pay) 50
  let animatedArtExiled := !onBattlefield gC1 "Torpor Orb" &&
    gC1.objects.any fun o => o.zone == .exile && o.printed.name == "Torpor Orb"
  -- Branch D (ruling 8504, CR 614.12 lookahead — exact devotion boundary!):
  -- Purphoros, God of the Forge (`{3}{R}`) isn't a creature while devotion to red < 5.
  -- With FOUR red pips already on board (4x Goblin Guide `{R}`), devotion BEFORE Purphoros enters
  -- is 4 (< 5, NOT counting Purphoros's own `{R}`), so Containment Priest lets Purphoros enter
  -- (and once on the battlefield, Purphoros's own `{R}` brings devotion to 5 so it IS a creature!).
  -- With FIVE red pips already on board (5x Goblin Guide), devotion before entry is already 5,
  -- so Purphoros would enter as a creature and Containment Priest EXILES it!
  let gD4 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩)
    goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩
  let gD4 := withBlackMana (addToGraveyard (addToHand gD4 testReanimate ⟨0⟩) purphorosGodOfTheForge ⟨0⟩) ⟨0⟩ 1
  let reanGod4 := handCardNamed gD4 ⟨0⟩ "Reanimate MB2 Test"
  let purphGy4 := namedGraveyardCard gD4 ⟨0⟩ "Purphoros, God of the Forge"
  let gD4Done := Idle.settle (mustApply (mustApply (mustApply gD4 ⟨0⟩ (.cast reanGod4.id)) ⟨0⟩ (.target (.card purphGy4.id))) ⟨0⟩ .pay) 50
  let godAtFourPipsEnters := onBattlefield gD4Done "Purphoros, God of the Forge" &&
    gD4Done.isCreature (namedPermanent gD4Done "Purphoros, God of the Forge")
  let gD5 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩)
    goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩
  let gD5 := withBlackMana (addToGraveyard (addToHand gD5 testReanimate ⟨0⟩) purphorosGodOfTheForge ⟨0⟩) ⟨0⟩ 1
  let reanGod5 := handCardNamed gD5 ⟨0⟩ "Reanimate MB2 Test"
  let purphGy5 := namedGraveyardCard gD5 ⟨0⟩ "Purphoros, God of the Forge"
  let gD5Done := Idle.settle (mustApply (mustApply (mustApply gD5 ⟨0⟩ (.cast reanGod5.id)) ⟨0⟩ (.target (.card purphGy5.id))) ⟨0⟩ .pay) 50
  let godAtFivePipsExiled := !onBattlefield gD5Done "Purphoros, God of the Forge" &&
    gD5Done.objects.any fun o => o.zone == .exile && o.printed.name == "Purphoros, God of the Forge"
  -- Branch E (`wasCast` vs stack zone): A nontoken creature object placed on `.stack` without a
  -- `GameEvent.cast` is NOT considered cast and is EXILED when moving from stack to battlefield!
  let gE0 := addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩
  let (gE1, stackObj) := gE0.allocObject grizzlyBears ⟨0⟩ .stack (controller := some ⟨0⟩)
  let (gE2, _) := gE1.move stackObj.id .battlefield (some ⟨0⟩)
  let uncastStackExiled := !onBattlefield gE2 "Grizzly Bears" &&
    gE2.objects.any fun o => o.zone == .exile && o.printed.name == "Grizzly Bears"
  castEntered && noncastExiled && animatedArtExiled && godAtFourPipsEnters && godAtFivePipsExiled && uncastStackExiled

/-! ### Death's Shadow (8454) -/

#guard
  -- Death's Shadow gets -X/-X equal to your life total on the battlefield:
  -- dies to 0 toughness SBA at 20 life, survives as 3/3 at 10 life!
  let g20 := withBlackMana (addToHand mb2Main deathsShadow ⟨0⟩) ⟨0⟩ 1
  let ds20 := handCardNamed g20 ⟨0⟩ "Death's Shadow"
  let g20Done := Idle.settle (mustApply (mustApply g20 ⟨0⟩ (.cast ds20.id)) ⟨0⟩ .pay) 50
  let diesAt20 := !onBattlefield g20Done "Death's Shadow"
  let g10 := withBlackMana (addToHand (mb2Main.setLife ⟨0⟩ 10 "set life to 10") deathsShadow ⟨0⟩) ⟨0⟩ 1
  let ds10 := handCardNamed g10 ⟨0⟩ "Death's Shadow"
  let g10Done := Idle.settle (mustApply (mustApply g10 ⟨0⟩ (.cast ds10.id)) ⟨0⟩ .pay) 50
  let dsBf := namedPermanent g10Done "Death's Shadow"
  diesAt20 && g10Done.power dsBf == 3 && g10Done.toughness dsBf == 3

/-! ### Hollow One (8476, 8477) & Hydroblast (8480) -/

#guard
  -- Hollow One: cycling 2 cards this turn reduces `{5}` by `{4}` down to `{1}`!
  let g0 := addToHand (addToHand (addToHand mb2Main testCycleCard ⟨0⟩) testCycleCard ⟨0⟩) hollowOne ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 1
  let c1 := handCardNamed g0 ⟨0⟩ "Cycle Pebble MB2 Test"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate c1.id 0)) 40
  let c2 := handCardNamed g1 ⟨0⟩ "Cycle Pebble MB2 Test"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate c2.id 0)) 40
  let h1 := handCardNamed g2 ⟨0⟩ "Hollow One"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast h1.id)) ⟨0⟩ .pay) 50
  onBattlefield g3 "Hollow One"

#guard
  -- Hydroblast (8480): can legally target a non-red permanent (checked on resolution: Grizzly Bears
  -- survives), and destroys a red permanent (Hill Giant)!
  let g0 := addPermanent (addPermanent mb2Main grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand (addToHand g0 hydroblast ⟨0⟩) hydroblast ⟨0⟩) ⟨0⟩ 2
  let hb1 := handCardNamed g0 ⟨0⟩ "Hydroblast"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hb1.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 50
  let hb2 := handCardNamed g1 ⟨0⟩ "Hydroblast"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle (mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast hb2.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 50
  onBattlefield g1 "Grizzly Bears" && !onBattlefield g2 "Hill Giant"

end Mtg.Engine.Mb2RulingTests.Part2

namespace Mtg.Engine.Mb2RulingTests.Part3
open Mtg.Engine

/-! ### Complete verbatim check for all 285 new MB2 rulings (8423–8707) -/

#guard checkRulingComments #[
  (8423, "A \"creature spell\" is any spell with the type Creature, even if it has other types"),
  (8424, "A Goblin permanent card is an artifact, creature, land, and/or enchantment card with"),
  (8425, "A creature's level is based on how many level counters it has on it, not how many"),
  (8426, "A mana ability is an ability that (1) isn't a loyalty ability, (2) doesn't target,"),
  (8427, "A maximum of one nonbanding creature can join an attacking band no matter how many"),
  (8428, "A permanent gaining protection may cause a spell or ability on the stack to have an"),
  (8429, "A player attacked you if that player declared a creature as an attacking creature"),
  (8430, "A spell or ability that counters spells can still target Abrupt Decay. When that"),
  (8431, "Abilities that apply \"as [this creature] enters the battlefield,\" including many"),
  (8432, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (8433, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (8434, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (8435, "Adding a counter is optional. If you forget to add one during your upkeep, you"),
  (8436, "Although Urza's Saga has the Urza's land type, it doesn't interact with Urza's"),
  (8437, "Although you may want to include Lessons in your sideboard if you're playing with"),
  (8438, "An activated ability has a \"Cost: Effect\" format. Look for the colon. A triggered"),
  (8439, "Any creature can be equipped with Sword of the Meek, not just 1/1 creatures."),
  (8440, "Archon of Emeria looks at the entire turn to see if a player has cast a spell, even"),
  (8441, "As Chain Lightning resolves, either the original or one of the copies, the targeted"),
  (8442, "Auras attached to the exiled permanents will be put into their owners' graveyards."),
  (8443, "Basalt Monolith's last ability can untap it as often as you can pay for it. If you"),
  (8444, "Because Snow-Covered Wastes is a basic land, you can include as many of them as you"),
  (8445, "Because damage remains marked on a creature until the cleanup step or an effect"),
  (8446, "Because the first ability requires a target, it is not a mana ability. It uses the"),
  (8447, "Both of the target creatures must be exactly the same color or combination of"),
  (8448, "Can't acquire cards that are phased out."),
  (8449, "Can't acquire the Ante cards. They are considered still \"in the game\" as are cards"),
  (8450, "Collector Ouphe's ability affects only artifacts on the battlefield. Activated"),
  (8451, "Colors are checked on resolution."),
  (8452, "Containment Priest's last ability won't affect any creatures that were cast,"),
  (8453, "Creatures in the same band must all attack the same player or planeswalker."),
  (8454, "Death's Shadow's ability applies only while Death's Shadow is on the battlefield. In"),
  (8455, "Dryad Arbor is played as a land. It doesn't use the stack, it's not a spell, it"),
  (8456, "Due to its color indicator (appearing to the left of its type line), Dryad Arbor is"),
  (8457, "Each + loyalty symbol in Comet's abilities means to put the indicated number of"),
  (8458, "Each of these Equipment has a triggered ability that says \"Whenever a [creature"),
  (8459, "Each of these Equipment has two subtypes listed on its type line. The first one is a"),
  (8460, "Each part of Pox's effect is processed separately. For each part, first the player"),
  (8461, "Each turn, each player can cast any number of artifact spells plus a maximum of one"),
  (8462, "Effects that modify a leveler's power or toughness, such as the effects of Giant"),
  (8463, "Effects that modify or replace the cost to cast a spell (such as flashback or"),
  (8464, "Effects that set a leveler's power or toughness to a specific value, including the"),
  (8465, "Either or both creatures can be tapped prior to using the ability and it still works."),
  (8466, "Ensnaring Bridge's effect checks the number of cards in your hand only while a"),
  (8467, "Ethersworn Canonist takes into account spells that were cast earlier in the turn"),
  (8468, "Even though Urza's Saga is a land, it is also still a Saga, and it will be"),
  (8469, "Exiling the Soul from your graveyard is part of the last ability's activation cost."),
  (8470, "External effects that generate more mana still generate their additional mana as"),
  (8471, "Forest is a land type and Dryad is a creature type."),
  (8472, "Gerrard's triggered ability returns artifact and creature cards even if Gerrard"),
  (8473, "Gerrard's triggered ability returns artifact and creature cards even if they were"),
  (8474, "Gives one life for each and every Forest tapped."),
  (8475, "Goblin King now has the Goblin creature type and its ability has been reworded to"),
  (8476, "Hollow One's cost is reduced even if the cards you've cycled or discarded aren't in"),
  (8477, "Hollow One's first ability doesn't give you permission to discard cards. You'll need"),
  (8478, "Hostage Taker has received errata to prevent it from targeting itself. The correct"),
  (8479, "Hunting Cheetah's ability allows you to search your library for any card with the"),
  (8480, "Hydroblast can target any spell or permanent, not just a red one. It checks the"),
  (8481, "If Aether Vial leaves the battlefield while its second ability is on the stack, use"),
  (8482, "If Containment Priest enters the battlefield at the same time as other creatures,"),
  (8483, "If Containment Priest enters the battlefield without being cast, its ability won't"),
  (8484, "If Dryad Arbor is changed into another basic land type (such as by Sea's Claim), it"),
  (8485, "If Dryad Arbor is changed into another basic land type, it continues to be a green"),
  (8486, "If Gerrard is your commander and you can exile it from your graveyard as its"),
  (8487, "If Goblin Guide is attacking a planeswalker, that planeswalker's controller is the"),
  (8488, "If Hostage Taker leaves the battlefield before its triggered ability resolves, the"),
  (8489, "If Isochron Scepter leaves the battlefield while the activated ability is on the"),
  (8490, "If O-Kagachi deals lethal damage to a blocking creature and also deals damage to its"),
  (8491, "If Pact of Negation is countered or otherwise doesn't resolve (perhaps because its"),
  (8492, "If Pact of Negation resolves with a legal target but fails to counter that spell"),
  (8493, "If Summoner's Pact is countered, the delayed triggered ability that threatens you"),
  (8494, "If Sword of the Meek can't be attached to the creature that caused its last ability"),
  (8495, "If Torpor Orb and a creature enter the battlefield at the same time, that creature"),
  (8496, "If Xantcha can't attack for any reason (such as being tapped or having come under"),
  (8497, "If a Dryad Arbor gains flash, or you have the ability to play Dryad Arbor as though"),
  (8498, "If a card in a player's deck or a permanent on the battlefield has {X} in its mana"),
  (8499, "If a creature in combat has banding, its controller assigns damage for creatures"),
  (8500, "If a creature is entering the battlefield under your control, consider static"),
  (8501, "If a creature with an {Q} ability hasn't been under your control since your most"),
  (8502, "If a creature with banding attacks, it can team up with any number of other"),
  (8503, "If a melded or merged permanent is returned to your hand this way, you'll draw a"),
  (8504, "If a noncreature card wasn't cast and is entering the battlefield as a creature (due"),
  (8505, "If a player creates a token that's a copy of Xantcha, the player who creates the"),
  (8506, "If a player does not have enough permanents, they sacrifice all the ones they have."),
  (8507, "If a replacement effect would try to replace a card that you can't draw, that effect"),
  (8508, "If a spell or ability's cost includes returning a creature to your hand and paying"),
  (8509, "If a token is exiled this way, it will cease to exist and won't return to the"),
  (8510, "If an effect allows a player to cast a spell without paying its mana cost, that"),
  (8511, "If an effect allows opponents to cast a spell as though it had flash (for example,"),
  (8512, "If an effect exiles a card from a library and allows a player to cast it, that"),
  (8513, "If an effect says that a land enters tapped unless a condition is met or a cost is"),
  (8514, "If an opponent casts a spell with X in its mana cost, the mana value of that spell"),
  (8515, "If an opponent casts half of a split card (for example, Hit), it won't be countered"),
  (8516, "If an opponent hasn't drawn any cards in a turn and a spell or ability instructs"),
  (8517, "If another creature becomes a copy of a leveler, all of the leveler's printed"),
  (8518, "If either target is illegal at the time the ability resolves (whether because it has"),
  (8519, "If it's still in exile, the exiled card returns to the battlefield immediately after"),
  (8520, "If multiple replacement effects apply to the same card draw, the player drawing the"),
  (8521, "If the chosen player has four or fewer cards in their hand as Black Vise's ability"),
  (8522, "If the defending player reveals a nonland card, it remains on top of their library."),
  (8523, "If the only nonland permanents on the battlefield are Scalelord Reckoners and"),
  (8524, "If the permanent is already untapped, you can't activate its {Q} ability. That's"),
  (8525, "If the target of any of Deathrite Shaman's three abilities is an illegal target when"),
  (8526, "If the target player skips their next turn, you'll control the next turn the"),
  (8527, "If the targeted land is an illegal target by the time Ghost Quarter's ability"),
  (8528, "If the targeted player or permanent is an illegal target as Chain Lightning tries to"),
  (8529, "If the top card of your library changes while you're casting a spell, playing a"),
  (8530, "If the top card of your library is a land, you may play that land only if you have"),
  (8531, "If there are fewer than twenty cards in the targeted player's library, that player"),
  (8532, "If there are no creatures your opponent controls to target at the beginning of your"),
  (8533, "If there are two of these on the battlefield, they do not add together. The result"),
  (8534, "If there is no legal target for the reflexive trigger in Minsc & Boo's second"),
  (8535, "If this card's ability is activated by one player, then another player takes control"),
  (8536, "If you activate Relic of Progenitus's first ability, the targeted player chooses"),
  (8537, "If you attach an Equipment you control to another player's creature, you retain"),
  (8538, "If you cast a spell that was countered, you can't cast another spell during the same"),
  (8539, "If you control Collector Ouphe, you can't activate any abilities of your artifacts,"),
  (8540, "If you control but don't own some of the target permanents, they won't count when"),
  (8541, "If you control multiple Hullbreachers while an opponent would draw a card except"),
  (8542, "If you don't reveal the named card (perhaps because it was in the top six cards of"),
  (8543, "If you draw a card, and then Spirit of the Labyrinth enters the battlefield, you"),
  (8544, "If you end up skipping the extra turn that is gained, you do not lose the game."),
  (8545, "If you gain control of a permanent another player owns, and that player leaves the"),
  (8546, "If you gain control of a permanent, and you leave the game, the control-changing"),
  (8547, "If you have five or fewer cards in your library, you can pay 1 life as many times as"),
  (8548, "If you have less than 1 life and somehow haven't lost the game, damage dealt to you"),
  (8549, "If you have more than one Djinn, you can have all of them target the same creature"),
  (8550, "If you haven't drawn any cards in a turn, and a spell or ability would cause you to"),
  (8551, "If you pay no life, you shuffle the rest of your library and then put the top five"),
  (8552, "If you play Mana Short in response to a spell, it will have no effect on that spell"),
  (8553, "If you reveal no land cards, Goblin Charbelcher deals damage equal to the number of"),
  (8554, "If you roll a 3 but there aren't any cards with mana value 2 or less in your"),
  (8555, "If you roll a 4 or 5 while Comet has one loyalty counter on him, Comet will deal 1"),
  (8556, "If you target Ghost Quarter with its own ability, the ability won't resolve because"),
  (8557, "If you target a creature with ward, you may still pay the ward cost, but Abrupt"),
  (8558, "If your devotion to blue is zero at the time the triggered ability of Thassa's"),
  (8559, "If your life total is negative, X is considered to be 0."),
  (8560, "If your opponent discards a card while you control Leyline of the Void, abilities"),
  (8561, "In Limited events (including Sealed Deck and Booster Draft), Snow-Covered Wastes"),
  (8562, "In a Limited event (usually Booster Draft or Sealed Deck), you can't add basic snow"),
  (8563, "In a Two-Headed Giant game, damage dealt to you and/or your teammate that would"),
  (8564, "In a Two-Headed Giant game, your life total is your team's life total."),
  (8565, "In a casual game, a card you choose from outside the game comes from your personal"),
  (8566, "In a multiplayer game, if Hostage Taker's owner leaves the game while the card is"),
  (8567, "In a multiplayer game, if Xantcha's owner leaves the game, Xantcha leaves the game"),
  (8568, "In a multiplayer game, if a player leaves the game, all cards that player owns leave"),
  (8569, "In a sanctioned event, a card that's \"outside the game\" is one that's in your"),
  (8570, "In most cases, you'll need to exile five cards named Dragon's Approach (the"),
  (8571, "In multi-player games it affects all opponents."),
  (8572, "In multiplayer games you can choose a different player's creature each upkeep. You"),
  (8573, "In multiplayer games, you can choose a different opposing player each time it the"),
  (8574, "In other words: — Step 1: Look at the top five cards of your library. — Step 2: If"),
  (8575, "In some unusual cases, Comet may gain loyalty abilities other than the one he"),
  (8576, "In the Commander variant, combat damage you're dealt by a commander is still"),
  (8577, "Iona's third ability includes permanent spells (artifacts, creatures, enchantments,"),
  (8578, "It can redirect damage to itself."),
  (8579, "It can target delayed triggered abilities. For example, a card that says \"Whenever a"),
  (8580, "It can use its tap ability to untap itself."),
  (8581, "It even taps lands that do not produce mana."),
  (8582, "It is possible to redirect more damage to a creature than that creature's toughness."),
  (8583, "It untaps during the resolution of its ability."),
  (8584, "Karn's first ability affects only artifacts on the battlefield. Activated abilities"),
  (8585, "Karn's last ability can't get a face-down card in exile, even if you know it's an"),
  (8586, "Karn's last ability isn't a mana ability, even though it adds mana. It uses the"),
  (8587, "Lesson is a spell subtype found on some instant and sorcery cards in the Strixhaven"),
  (8588, "Lethal damage and effects that say \"destroy\" won't cause a creature with"),
  (8589, "Look at the card as it exists in your graveyard to determine whether it can enter"),
  (8590, "Look at the permanent as it exists on the battlefield, taking into account"),
  (8591, "Mana Flare doesn't care about any restrictions or riders your lands put on the mana"),
  (8592, "Manifesting a card from a graveyard or library is an impossible action while"),
  (8593, "Minsc & Boo's second loyalty ability won't deal extra damage if you shout \"Go for"),
  (8594, "Narset will \"see\" cards drawn by opponents earlier in the turn she entered the"),
  (8595, "No abilities of artifacts can be activated, including mana abilities."),
  (8596, "None of Comet's abilities require a target. All choices for cards, creatures, or"),
  (8597, "O-Kagachi's last ability exiles only one nonland permanent, no matter how many"),
  (8598, "Objects with no mana cost, including lands that could produce colored mana, are"),
  (8599, "Once the color is chosen, it's too late for opponents to respond by casting spells"),
  (8600, "Once the last ability has triggered, changing the power or toughness of the creature"),
  (8601, "Once you announce that you're casting a spell or activating an ability, no player"),
  (8602, "Once you begin to cast the exiled card, it's considered a new object. You'll control"),
  (8603, "Once you've discarded three cards during one turn, Hollow One costs {0} to cast. It"),
  (8604, "Permanent spells that were countered earlier in the turn never entered the"),
  (8605, "Players can respond to this spell only after it's been cast and all its costs have"),
  (8606, "Players can still play lands from graveyards or libraries if an effect allows them"),
  (8607, "Players may cast spells that they know Lavinia's second ability will counter. Any"),
  (8608, "Protection from a color means that the target creature can't be blocked by creatures"),
  (8609, "Putting a land onto the battlefield does not count as playing a land."),
  (8610, "Replacement effects (such as that of Underrealm Lich or the first ability of Jace,"),
  (8611, "Replacement effects are unaffected by Torpor Orb's ability. For example, a creature"),
  (8612, "Sacrificing a green creature is part of Natural Order's cost. You can't sacrifice"),
  (8613, "Scalelord Reckoner's triggered ability resolves before the spell or ability that"),
  (8614, "Serenity's triggered ability destroys itself too."),
  (8615, "Serra's emblem doesn't prevent damage. It only changes the result of damage dealt to"),
  (8616, "Serra's emblem doesn't stop loss of life from effects that say that you lose life."),
  (8617, "Serra's first ability affects only creatures you control with flying at the time it"),
  (8618, "Similarly, protection from colorless means that the target creature can't be blocked"),
  (8619, "Since this is an instant, your opponent may use instants in response to the casting"),
  (8620, "Snow is a supertype, not a card type. It has no rules meaning or function by itself,"),
  (8621, "Snow isn't a type of mana. If an effect says you may spend mana as though it were"),
  (8622, "Some cards have additional effects for each {S} spent to cast them. You can cast"),
  (8623, "Stony Silence's ability affects only artifacts on the battlefield. Activated"),
  (8624, "Sword of the Meek's last ability triggers only if it's in your graveyard immediately"),
  (8625, "The Kaldheim set doesn't have any cards with mana costs that include {S}, but some"),
  (8626, "The abilities a leveler grants to itself don't overwrite any other abilities it may"),
  (8627, "The ability can only target an opponent of the current player."),
  (8628, "The ability is put on the stack immediately after you cast a creature spell, which"),
  (8629, "The ability of Dack's emblem will resolve before the spell that caused it to trigger."),
  (8630, "The ability of this card does not do anything to stop Trample damage from being"),
  (8631, "The ability that defines Karn's power and toughness works in all zones, not just the"),
  (8632, "The ability will still resolve even if the spell that triggered it gets countered."),
  (8633, "The card types that can appear in a graveyard are artifact, battle, creature,"),
  (8634, "The cards in your hand are exiled for the rest of the game; they aren't shuffled"),
  (8635, "The copy of Chain Lightning is created on the stack, so it's not cast. Abilities"),
  (8636, "The earliest opportunity you have to cast Once Upon a Time is during the first"),
  (8637, "The effect of Dack's second ability and the effect of the emblem's ability last"),
  (8638, "The lands are put onto the battlefield during the resolution of the ability."),
  (8639, "The last ability of Dragon's Approach lets you ignore the \"four-of\" rule. It doesn't"),
  (8640, "The losses, discards, and sacrifices are rounded up. For example, if you have 5"),
  (8641, "The mana ability of Cabal Coffers counts each land you control with the subtype"),
  (8642, "The mana produced by Karn's last ability can be spent on anything that isn't a"),
  (8643, "The number you need to lose, discard, or sacrifice isn't calculated until it's time"),
  (8644, "The player putting the copy of the spell on the stack controls that copy."),
  (8645, "The player who draws a card when Xantcha's last ability resolves is the player who"),
  (8646, "The player whose turn it is searches their library (or chooses not to), then each"),
  (8647, "The power of the creatures when the effect resolves is used to determine how much"),
  (8648, "The second ability includes your own creatures as well."),
  (8649, "The second ability of this card is a replacement effect, not a triggered ability."),
  (8650, "The target land's controller gets to search for a basic land card even if that land"),
  (8651, "The targeted player controlling more creatures than the current player is a part of"),
  (8652, "The targeted player draws two cards and discards two cards all while Dack's first"),
  (8653, "The targeted player may have no cards in their hand. You'll still draw a card."),
  (8654, "The top card of your library isn't in your hand, so you can't suspend it, cycle it,"),
  (8655, "The trigger event doesn't have to specify \"creatures\" entering the battlefield. For"),
  (8656, "The value of X changes as you gain and lose life. It's not locked in as Death's"),
  (8657, "The {S} symbol is a generic mana symbol. It represents a cost that can be paid by"),
  (8658, "There is no way to make this card affect your opponent. It affects \"you\", and \"you\""),
  (8659, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8660, "Tokens can still die while Leyline of the Void is on the battlefield."),
  (8661, "Torpor Orb stops a creature's own enters-the-battlefield triggered abilities as well"),
  (8662, "Triumph of Ferocity's ability will trigger at the beginning of each of your upkeeps"),
  (8663, "Turn-based actions and special actions like the normal card draw, combat damage, or"),
  (8664, "Uro's effect doesn't count as playing a land. It can put a land card onto the"),
  (8665, "Uro's first ability causes you to sacrifice it if you didn't cast it, or if it was"),
  (8666, "Uro's second ability triggers when it enters the battlefield, even if it didn't"),
  (8667, "Urza's Saga gains an ability from its first and second chapters. It keeps those"),
  (8668, "Urza's Saga is a land, so it can only be played as a land. It cannot be cast as a"),
  (8669, "When the card returns to the battlefield, it will be a new object with no connection"),
  (8670, "When you activate an {Q} ability, you untap the creature with that ability as a"),
  (8671, "When you redirect combat damage it is still combat damage."),
  (8672, "While Leyline of the Void is on the battlefield, nontoken creatures your opponents"),
  (8673, "While resolving the chapter III ability, you can find only a card with actual mana"),
  (8674, "Xantcha's controller may activate its last ability. In this case, the same player"),
  (8675, "Xantcha's first ability is a replacement effect that modifies how it enters the"),
  (8676, "You can activate Relic of Progenitus's second ability even if no players have any"),
  (8677, "You can activate the ability whether or not Eater of the Dead is tapped. However, if"),
  (8678, "You can activate the last ability only if the Soul is in your graveyard."),
  (8679, "You can draw a maximum of one card on each player's turn. Subsequent card draws are"),
  (8680, "You can search for any card with the creature type Goblin, including creature or"),
  (8681, "You can use Serum Powder's second ability only while it's in your hand. If this card"),
  (8682, "You can use this ability as much as you want prior to damage being dealt."),
  (8683, "You can't acquire exiled cards because those cards are still in one of the game's"),
  (8684, "You can't exile permanents you control but don't own, or permanents that you own but"),
  (8685, "You can't make any illegal decisions or illegal choices—you can't do anything that"),
  (8686, "You can't make the affected player concede. That player may choose to concede at any"),
  (8687, "You choose one opposing player as it enters and it only affects that one player."),
  (8688, "You choose one opposing player as this card enters, and it only affects that one"),
  (8689, "You choose the card to play from outside the game at the time you are playing it,"),
  (8690, "You choose the target for the triggered ability of Teferi's emblem after you've seen"),
  (8691, "You choose whether to sacrifice a creature or not on resolution. If not, then you"),
  (8692, "You choose which permanents to exile as Yorion's triggered ability resolves. No"),
  (8693, "You could gain control of yourself using Worst Fears, but unless you do so to"),
  (8694, "You discard all the cards still in your hand after you put the lands onto the"),
  (8695, "You don't decide which two lands to untap until the next end step."),
  (8696, "You don't name a card until Demonic Consultation resolves."),
  (8697, "You may activate Teferi's last ability without choosing any target. You'll just draw"),
  (8698, "You may sacrifice Thopter Foundry to pay the cost of its own ability."),
  (8699, "You must choose a creature type that already exists in Magic."),
  (8700, "You must choose a target for Goblin Charbelcher's ability as you activate it, before"),
  (8701, "You must follow the normal timing permissions and restrictions for the top card of"),
  (8702, "You must name a card that actually exists in the game of Magic."),
  (8703, "You only control the player. You don't control any of their permanents, spells, or"),
  (8704, "You only get an extra turn if an opponent cast a blue spell this turn prior to this"),
  (8705, "You still need to pay all costs to play a card this way, and you must follow all"),
  (8706, "Your minimum deck size is forty cards for Limited events (such as Booster Draft and"),
  (8707, "Your opponents can each draw a maximum of one card each on each player's turn.")
] == none

end Mtg.Engine.Mb2RulingTests.Part3
end
