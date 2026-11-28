import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Abilities
import Mtg.Engine.Tests.Adventures
import Mtg.Engine.Tests.AttackTriggers
import Mtg.Engine.Tests.Auras
import Mtg.Engine.Tests.Effects
import Mtg.Engine.Tests.Elves
import Mtg.Engine.Tests.Equipment
import Mtg.Engine.Tests.Helpers
import Mtg.Engine.Tests.Pathmaker
import Mtg.Engine.Tests.Removal
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Engine.Tests.Turns


/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings

These tests check official MSH release-note and Gatherer / Scryfall `wotc`
comments — rulings issued by judges — not the rules text printed on the
cards. Each `#guard` is tagged with the ruling id from `uniqueOracleRulings`.
Comments that also appear on HOB or HOC cards keep that shared id so the
same ruling applies across sets.

This module is the first slice of those checks. `Mtg.Engine.MshOracleTests2`
and `Mtg.Engine.MshOracleTests3` hold the rest, in `Mtg.Engine.MshRulingTests`,
so the slices compile in parallel.
-/

namespace Mtg.Engine.MshRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

#guard uniqueMshOracleRulingCount == 376
#guard uniqueOracleRulingCount == 1329
#guard uniqueMshOracleRulings.all (fun r => (mshRuling r.id).id == r.id)
#guard (mshRuling 360).comment.contains "Power-up"
#guard (mshRuling 363).comment.contains "cast using teamwork"
#guard (mshRuling 382).comment.contains "Plan is an enchantment type"
#guard uniqueMshOracleRulings.all (fun r => r.sets.any (· == "msh"))

/-- Snapshot used to exercise `finishProposedSpell` restricted-mana payment. -/
def dummyProposal (_g : Game) (kind : ProposalKind) (src : GameObject) (cost : ManaCost)
    (discardSource : Bool := false) : ProposedSpell :=
  { caster := ⟨0⟩
    cost
    spellId := src.id
    original := src
    kind
    sourceId := if kind == .spell then none else some src.id
    activation :=
      if kind == .activatedAbility && src.zone == .graveyard ⟨0⟩ then
        some { cost := CostSpec.empty, activeZones := #[.graveyard], effect := default }
      else none
    discardSource }

/-- True when the proposed cost is paid (not reversed). -/
def paidOk (g : Game) (prop : ProposedSpell) : Bool :=
  let g := g.changes #[.saveProposalCheckpoint, .proposedSpell (some prop)]
  match g.finishProposedSpell with
  | .error _ => false
  | .ok g' => !g'.log.any (fun s => mentions s "reversed")

/-- True when the engine reverses the proposal for lack of payable mana. -/
def reversedPay (g : Game) (prop : ProposedSpell) : Bool :=
  let g := g.changes #[.saveProposalCheckpoint, .proposedSpell (some prop)]
  match g.finishProposedSpell with
  | .error _ => true
  | .ok g' => g'.log.any (fun s => mentions s "reversed")

def graveyardCardNamed (g : Game) (p : PlayerId) (name : String) : GameObject :=
  match g.objects.find? (fun o => o.name == name && o.zone == .graveyard p) with
  | some o => o
  | none => panic! s!"expected {name} in graveyard"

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
    { attacking := true, summoningSick := false }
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
  let g := g.copyStackSpell (g.object! src.id) ⟨0⟩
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
    | .chooseDiscardCard _ _ => g
    | _ =>
      if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then g
      else settleToDiscard (applyIdle g) n

/-- Discard `name` from `p`'s hand if a discard is pending. -/
def discardNamed (g : Game) (p : PlayerId) (name : String) : Game :=
  match g.pending with
  | .chooseDiscardCard q _ =>
    if q == p then mustApply g p (.discard (handCardNamed g p name).id) else g
  | _ => g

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
     | .chooseDiscardCard ⟨0⟩ _ => true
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
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)
  let pool := (g.player ⟨0⟩).manaPool
  let capPay := dummyProposal g .activatedAbility cap (ManaCost.ofColor .white)
  let bearPay := dummyProposal g .activatedAbility bears (ManaCost.ofColor .white)
  let gCh := addPermanent (addPermanent afterDraw avengersTower ⟨0⟩ ⟨0⟩)
    { grizzlyBears with keywords := #[Keyword.changeling] } ⟨0⟩ ⟨0⟩
  let chameleon := namedPermanent gCh "Grizzly Bears"
  let gCh :=
    gCh.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[]
      (some (namedPermanent gCh "Avengers Tower").id)
  let gGy := addToGraveyard g braveBrawler ⟨0⟩
  let gy := graveyardCardNamed gGy ⟨0⟩ "Brave Brawler"
  let gGy :=
    gGy.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)
  let gHand := addToHand g braveBrawler ⟨0⟩
  let hand := handCardNamed gHand ⟨0⟩ "Brave Brawler"
  let gHand :=
    gHand.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)
  let (gSp, spell) := g.allocObject captainAmericaSuperSoldier ⟨0⟩ .stack (some ⟨0⟩)
  let gSp :=
    gSp.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyHero) #[] (some tower.id)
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
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyVillain) #[] (some hideout.id)
  let pool := (g.player ⟨0⟩).manaPool
  let gCh := addPermanent (addPermanent afterDraw villainousHideout ⟨0⟩ ⟨0⟩)
    { grizzlyBears with keywords := #[Keyword.changeling] } ⟨0⟩ ⟨0⟩
  let chameleon := namedPermanent gCh "Grizzly Bears"
  let gCh :=
    gCh.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyVillain) #[]
      (some (namedPermanent gCh "Villainous Hideout").id)
  let gGy := addToGraveyard g elektraDaughterOfTheHand ⟨0⟩
  let gy := graveyardCardNamed gGy ⟨0⟩ "Elektra, Daughter of the Hand"
  let gGy :=
    gGy.applyAbilityEffect ⟨0⟩ (Effect.addAnyColorSpendOnlyVillain) #[] (some hideout.id)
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
  let g := g.addFinalityTo o 2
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
  let g := g.addFinalityTo o 1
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
  let g := g.copyStackSpell (g.object! src.id) ⟨0⟩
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
    g.applyAbilityEffect ⟨0⟩ (Effect.addTwoAnyColorCreatureSources) #[] (some shang.id)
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
  let g := g.copyStackSpell src ⟨0⟩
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
     | .mayHaveVillainConnive ⟨0⟩ src vid =>
       src == struckerId && vid == rg.id &&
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
     | .mayHaveVillainConnive ⟨0⟩ _ _ =>
       let gYes := mustApply gAsk ⟨0⟩ .haveVillainConnive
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
  let g := g.addIndestructibleCounter bears
  let g := g.addBurdenCounter (g.object! bears.id)
  let g := g.addLifelinkCounter (g.object! bears.id)
  let g := g.tapAndStunPermanent (g.object! bears.id)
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
  let gPlan := gPlan.incrementPlanSource ⟨0⟩ (some plan.id)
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
    (let g := g.untapPermanentLogged host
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
  let g := g.copyStackSpell (g.object! src.id) ⟨0⟩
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
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterRevealHandExileUntilLeaves)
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
     | .resolutionChoice _ (.sheHulkMayDamage ..) =>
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
  let g := g.copyStackAbility (g.object! origId) ⟨0⟩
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
  | .resolutionChoice ⟨0⟩ (.worldsPutCreatures eligible) =>
    eligible.contains doom.id &&
      (let g1 := mustApply g ⟨0⟩ (.choosePermanents #[doom.id])
       match g1.pending with
       | .resolutionChoice ⟨1⟩ (.worldsPutCreatures ogres) =>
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
  | .mayPutArtifactFromHand ⟨0⟩ hostId =>
    let bow := handCardNamed g ⟨0⟩ "Hawkeye's Bow"
    let g := mustApply g ⟨0⟩ (.cast bow.id)
    let bow := namedPermanent g "Hawkeye's Bow"
    hostId == some iron.id &&
      bow.isOnBattlefield &&
      bow.attachedTo == some iron.id &&
      g.pending == .none &&
      g.currentInterpWait?.isNone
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
    g.pending == .none &&
    g.currentInterpWait?.isNone &&
    g.log.any (fun s => mentions s "declines to put an artifact")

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
    g.currentInterpWait?.isNone

#guard ironManCombatPutNonEquipmentOk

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
       g.hasModeledReflexiveOnStack &&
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
  !nonePaid.hasModeledReflexiveOnStack &&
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
  | .resolutionChoice _ (.sheHulkMayDamage ..) =>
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
  let g := g.untapPermanentLogged (namedPermanent g "Grizzly Bears")
  let g := addPermanent g captainAmericaLivingLegend ⟨0⟩ ⟨0⟩
  let before := (g.waitingTriggers.filter (fun t =>
    t.source.name == "Captain America, Living Legend")).size
  let g := g.becomeTapped (namedPermanent g "Grizzly Bears")
  let afterEarly := (g.waitingTriggers.filter (fun t =>
    t.source.name == "Captain America, Living Legend")).size
  let g := g.untapPermanentLogged (namedPermanent g "Grizzly Bears")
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
     | .resolutionChoice _ (.widowMayCounter _ (some _)) =>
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
     | .resolutionChoice _ (.widowMayCounter ..) => (g.player ⟨1⟩).library.size == 1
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
  | .resolutionChoice _ (.ultronMayPay _) =>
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
  | .resolutionChoice _ (.triggerModes _ 1 _) =>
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
  | .resolutionChoice _ (.mayChangeSpellTarget _ 0 _) =>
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
  | .resolutionChoice _ (.daredevilMayExile _) =>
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
  | .resolutionChoice _ (.visionMode _ available) =>
    available == #[0, 1, 2] &&
      (let g := mustApply g ⟨0⟩ (.chooseMode 0)
       let vis := namedPermanent g "The Vision"
       g.hasDoubleStrike vis && g.modesChosenThisTurn vis.id == #[0] &&
         (let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingVisionModes) (some vis.id)
          match g.pending with
          | .resolutionChoice _ (.visionMode _ available) =>
            available == #[1, 2] &&
              (let g := mustApply g ⟨0⟩ (.chooseMode 1)
               let vis := namedPermanent g "The Vision"
               g.hasIndestructible vis &&
                 (let g := g.record (GameEvent.turnBegan (g.turnNumber + 1) ⟨1⟩)
                  (g.modesChosenThisTurn (namedPermanent g "The Vision").id).isEmpty &&
                    (let g := g.applyTriggeredAbility ⟨0⟩
                       (.onCasting Effect.castingVisionModes) (some vis.id)
                     match g.pending with
                     | .resolutionChoice _ (.visionMode _ available) => available == #[0, 1, 2]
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
  | .resolutionChoice _ (.moonstoneMayExile _) =>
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
  | .resolutionChoice _ (.mayPutMilledPermanent ids _) =>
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
    | .resolutionChoice _ (.searchLibrary _ _ _ _ _) =>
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
  | .resolutionChoice _ (.mayDrawThenEachOpponentDraws 1) =>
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
  | .resolutionChoice _ (.mayPutHeroFromHandOrDraw ids) =>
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
  | .maySacArtifactOrDiscard _ 2 =>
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
    let gCopied := gPaid.copyStackSpell (gPaid.object! origSpellId) ⟨0⟩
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
  let g := addToLibraryTop afterDraw warMachineLegacyOfIron ⟨0⟩
  let top := (g.player ⟨0⟩).library.back!
  let g := retainLibrary g ⟨0⟩ #[top]
  let gSmall := g.beginVisionQuest ⟨0⟩ 2
  let smallChoiceOk :=
    match gSmall.pending with
    | .resolutionChoice _ (.visionQuestZones lib gy 2) =>
      lib.isEmpty && gy.isEmpty &&
        (let beforeDecl := gSmall.log.size
         let gDecl := mustApply gSmall ⟨0⟩ .decline
         let declNew := gDecl.log.extract beforeDecl gDecl.log.size
         gDecl.pending == .none &&
           !declNew.any (fun s => mentions s "shuffles") &&
           declNew.any (fun s => mentions s "finds no artifact creature card") &&
           (gDecl.player ⟨0⟩).library.any (fun id => (gDecl.object! id).name == "War Machine, Legacy of Iron")) &&
        (let beforeAcc := gSmall.log.size
         let gAcc := mustApply gSmall ⟨0⟩ .accept
         match gAcc.pending with
         | .resolutionChoice _ (.visionQuestPick ids 2 true) =>
           ids.isEmpty &&
             (let gDone := mustApply gAcc ⟨0⟩ .decline
              let accNew := gDone.log.extract beforeAcc gDone.log.size
              gDone.pending == .none &&
                accNew.any (fun s => mentions s "shuffles") &&
                (gDone.player ⟨0⟩).library.any (fun id => (gDone.object! id).name == "War Machine, Legacy of Iron"))
         | _ => false)
    | _ => false
  smallChoiceOk &&
    (let g := g.beginVisionQuest ⟨0⟩ 4
     match g.pending with
     | .resolutionChoice _ (.visionQuestZones _ _ 4) =>
       let g := mustApply g ⟨0⟩ .accept
       match g.pending with
       | .resolutionChoice _ (.visionQuestPick ids 4 true) =>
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
    | .resolutionChoice _ (.oddOrEvenDestroy _) =>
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
    | .mayAttachEquipment _ host .. =>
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
  | .resolutionChoice _ (.chooseCards ids _ (.toHand _)) =>
    ids.size == 1 &&
      (let g := mustApply g ⟨0⟩ (.choosePermanents ids)
       (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Reptil, Dinomorpher") &&
         (g.player ⟨0⟩).graveyard.any (fun id => (g.object! id).name == "Lightning Bolt"))
  | _ => false

#guard rickJonesMillOk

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
    | .resolutionChoice ⟨1⟩ (.maySearchLibrary _ 2 _ _ _) =>
      let g := mustApply g ⟨1⟩ .accept
      match g.pending with
      | .resolutionChoice _ (.searchLibrary eligible _ _ _ _) =>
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
    | .resolutionChoice ⟨1⟩ (.maySearchLibrary _ 1 _ _ _) =>
      let kept := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
      let land := namedPermanent kept "Forest"
      let kept := kept.recordPutCounters land.id .indestructible 1
      let kept := kept.applyEffect ⟨0⟩ Effect.destroyLandSearchBasic
        #[Target.permanent (namedPermanent kept "Forest").id]
      kept.battlefield.any (fun o => o.name == "Forest") &&
        match kept.pending with
        | .resolutionChoice ⟨1⟩ (.maySearchLibrary _ 1 _ _ _) => true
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
  | .resolutionChoice ⟨1⟩ (.tricksterLibrary _ _ (some connive) ..) =>
    connive == bears.id &&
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
  | .resolutionChoice ⟨0⟩ (.riddlesSplit looked) =>
    looked.size == 4 &&
      (let allDown := mustApply g ⟨0⟩ .decline
       match allDown.pending with
       | .resolutionChoice ⟨1⟩ (.riddlesChoosePile _ faceUp faceDown) =>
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
         | .resolutionChoice ⟨1⟩ (.riddlesChoosePile ..) =>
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
  | .resolutionChoice ⟨0⟩ (.palisadeCreatureType types) =>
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
  | .resolutionChoice ⟨0⟩ (.revealPutCreatures _ creatures false) =>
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
       | .resolutionChoice ⟨0⟩ (.revealPutCreatures _ both false) =>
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
       | .resolutionChoice ⟨0⟩ (.revealPutCreatures _ both true) =>
         both.size == 2 &&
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
  (match gShock.pending with | .recruitDiscard ⟨0⟩ => true | _ => false) &&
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
    g.extraTurns == #[⟨0⟩] &&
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
    | .resolutionChoice ⟨0⟩ (.nickFuryPut looked eligible) =>
      looked.size == 3 &&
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
             | .resolutionChoice ⟨0⟩ (.nickFuryMayTransform _ _) =>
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
  | .resolutionChoice ⟨0⟩ (.mayRevealToHand _ eligible false) =>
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
  | .resolutionChoice ⟨0⟩ (.mayRevealToHand _ eligible true) =>
    match eligible[0]? with
    | some hero =>
      (g.object! hero).name == "White Tiger, Ava Ayala" &&
        (let g1 := mustApply g ⟨0⟩ (.choosePermanents #[hero])
         match g1.pending with
         | .resolutionChoice ⟨0⟩ (.orderLibraryBottom ids) =>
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
    | .chooseDiscardCard ⟨1⟩ rest =>
      rest.isEmpty &&
        (let card := (g.player ⟨1⟩).hand.back!
         let g2 := mustApply g ⟨1⟩ (.discard card)
         (namedPermanent g2 "Ninja of the Hand").status.plusOnePlusOne == 1 &&
           (g2.player ⟨1⟩).hand.size == hand1 - 1 &&
           g2.currentInterpWait?.isNone)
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
  | .resolutionChoice ⟨0⟩ (.newTargetsForCopies #[copyId]) =>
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
  | .resolutionChoice ⟨0⟩ (.chooseCards ids 1 (.toHand true)) =>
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
  | .resolutionChoice ⟨0⟩ (.chooseCards ids 2 (.toHand false)) =>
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
  | .resolutionChoice ⟨0⟩ (.chooseCards ids _ .creaturesToBattlefield) =>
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
  | .resolutionChoice ⟨0⟩ (.chooseCards ids _ (.landsTappedGainLife 8)) =>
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
  | .resolutionChoice ⟨0⟩ (.blackGatePlayer id players) =>
    id == bears.id && players.size == 2 &&
      (let g0 := mustApply g ⟨0⟩ (.chooseMode 1)
       g0.cantBeBlockedByPlayer (namedPermanent g0 "Grizzly Bears") == some ⟨1⟩)
  | _ => false

#guard blackGateTieChoosesPlayerOk

/-- Mount Doom chooses up to two creatures to keep. They are not targets. -/
def mountDoomChoosesKeepersOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ Effect.chooseTwoDestroyRest #[]
  match g.pending with
  | .resolutionChoice ⟨0⟩ (.chooseCards _ 2 .keepDestroyRest) =>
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
  | .resolutionChoice ⟨0⟩ (.chooseCards ids 1 (.amassArmy .goblin 1 _)) =>
    ids.size == 2 &&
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
  let iced := ice.untapPermanentLogged bear
  let river := addPermanent g enchantedRiverSGrasp ⟨0⟩ ⟨0⟩
  let river := river.attachSourceTo (namedPermanent river "Enchanted River's Grasp")
    (namedPermanent river "Large Bear")
  let freed := river.untapPermanentLogged (namedPermanent river "Large Bear")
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
  | .resolutionChoice ⟨0⟩ (.mayBeginOnBattlefield _) =>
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

end Mtg.Engine.MshRulingTests
