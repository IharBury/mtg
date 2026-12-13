import Mtg.Engine.Tests.Builders
import Mtg.Engine.Fixture
import Mtg.Engine.Catalog.MarvelSuperHeroes

/-! ## Consolidated from `Draw.lean` -/

/-!
# Unified `PlayerOp.drawCards`

A fixed count, one card per tapped Human, one card per fat graveyard, the
discarded hand, mana spent to cast the triggering spell, and the opponent's
offer to have you draw.
-/

namespace Mtg.Engine.DrawTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opponent : PlayerId := ⟨1⟩

def pebble : CardDef := { name := "Pebble", types := #[.artifact] }
def humanDef : CardDef :=
  { name := "Town Human", types := #[.creature], subtypes := #[.human], power := some (.fixed 1), toughness := some (.fixed 1) }

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def pebbleOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Pebble") with
  | some o => o
  | none => panic! "missing Pebble"

/-- A resolving ability whose cause recorded `spent` mana. -/
def withSpent (spent : Nat) : Game :=
  let g := addPermanent afterDraw pebble caster caster
  let src := pebbleOf g
  let causeId : ObjectId := ⟨911⟩
  let g := g.record (GameEvent.manaSpent g.turnNumber caster (Array.replicate spent { mana := .colorless }) (forObject := some causeId))
  let g := g.record (GameEvent.spellCast g.turnNumber caster
    { id := some causeId, controller := some caster, owner := caster } (.hand caster))
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot src) caster
    (spec := { sourceId := some src.id, triggerCauseId := some causeId, triggerCauseStatus := some {} }))
  g.change (.resolvingAbility (some abId))

def drawStep (g : Game) (i : Instruction) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.ofPattern .thisEnters i) none

/- The controller draws the printed count. -/
#guard
  let before := handSize afterDraw caster
  let g := afterDraw.applyTriggeredAbility caster (.onEnterDraw 2) none
  handSize g caster == before + 2

/- Each Human tapped by the previous step is one card. Zero taps draw nothing. -/
#guard
  let g0 := addPermanent (addPermanent afterDraw humanDef caster caster) humanDef caster caster
  let humans := (g0.permanentsOf caster).filter (fun o => g0.hasSubtype o .human) |>.map (·.id)
  let before := handSize g0 caster
  let g1 := g0.applyTriggeredAbility caster .onAttackTapHumansDraw none
  let g2 := mustApply g1 caster (.choosePermanents humans)
  (match g1.pending with | .resolutionChoice p (.chooseObjects ..) => p == caster | _ => false) &&
    handSize g2 caster == before + 2

#guard
  let g0 := addPermanent afterDraw humanDef caster caster
  let before := handSize g0 caster
  let g1 := g0.applyTriggeredAbility caster .onAttackTapHumansDraw none
  let g2 := mustApply g1 caster .decline
  (match g1.pending with | .resolutionChoice p (.chooseObjects ..) => p == caster | _ => false) &&
    handSize g2 caster == before

/- One card for each graveyard with seven or more cards. -/
#guard
  let before := handSize afterDraw caster
  let g := (afterDraw.mill caster 7).applyTriggeredAbility caster
    .onDiesDrawPerFatGraveyard none
  handSize g caster == before + 1

#guard
  let before := handSize afterDraw caster
  let g := afterDraw.applyTriggeredAbility caster .onDiesDrawPerFatGraveyard none
  handSize g caster == before && logContains g "draws no cards"

/- Balin's discarded-hand count is the draw count. A declined discard draws nothing. -/
#guard
  let before := handSize afterDraw caster
  let g1 := afterDraw.applyTriggeredAbility caster (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf") none
  let g2 := mustApply g1 caster .accept
  handSize g2 caster == before

#guard
  let before := handSize afterDraw caster
  let g1 := afterDraw.applyTriggeredAbility caster (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf") none
  let g2 := mustApply g1 caster .decline
  handSize g2 caster == before

/- Mana spent to cast the triggering spell is the draw count. -/
#guard
  let g0 := withSpent 4
  let before := handSize g0 caster
  let g := drawStep g0 (Instruction.draw (.manaSpent .triggerSubject))
  handSize g caster == before + 4

#guard
  let g0 := withSpent 0
  let g := drawStep g0 (Instruction.draw (.manaSpent .triggerSubject))
  handSize g caster == handSize g0 caster

/- Palantír offers the targeted opponent to let you draw (after scrying 2). -/
#guard
  let g0 := addPermanent afterDraw pebble caster caster
  let sid := (pebbleOf g0).id
  let g1 := g0.applyTriggeredAbility caster .onYourEndStepPalantir (some sid) #[.player opponent]
  let lib := (g1.player caster).library
  let top2 := #[lib[lib.size - 1]!, lib[lib.size - 2]!]
  let g2 := mustApply g1 caster (.scry top2 #[])
  match g2.pending with
  | .resolutionChoice p (.chooseBool ..) => p == opponent
  | _ => false

/- You may draw X and discard two when mana was spent. -/
#guard
  let g := (withSpent 4).applyTriggeredAbility caster
    .onCastNoncreatureMayDrawXDiscard2 none
  match g.pending with
  | .resolutionChoice p (.chooseBool ..) => p == caster
  | _ => false

#guard
  let g := (withSpent 0).applyTriggeredAbility caster
    .onCastNoncreatureMayDrawXDiscard2 none
  g.pending == .none && logContains g "No mana was spent to cast that spell"

/- CR 101.4 / 121.2 / 121.2c: triggered multi-opponent draws are unbatched
per card, share one `.oneShotEffect` cause, and draw in APNAP order. -/
#guard
  let g3 :=
    match Start.start {
      seats := #[{ name := "P0", deck := testRedDeck },
                 { name := "P1", deck := testRedDeck },
                 { name := "P2", deck := testRedDeck }]
      startingPlayer := some 2
      seed := 11 } with
    | .ok g => keepOpeningHands g 16
    | .error e => panic! e
  let startIdx := g3.events.size
  let gAfter := g3.applyAbilityEffect ⟨0⟩ { body := Instruction.drawFixed 1 .opponents } #[] none
  let drawEvs := (gAfter.events.extract startIdx gAfter.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  let drawers := drawEvs.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) p _ _)) => p
    | _ => none
  drawEvs.size == 2 &&
    drawers == #[⟨2⟩, ⟨1⟩] &&
    drawEvs[0]!.batch.isSome &&
    drawEvs[0]!.batch != drawEvs[1]!.batch &&
    drawEvs[0]!.cause?.isSome &&
    drawEvs[0]!.cause? == drawEvs[1]!.cause?

end Mtg.Engine.DrawTests

/-! ## Consolidated from `Discard.lean` -/

/-!
# Unified discard instructions (`Instruction.discard*`)

The controller's cards, each opponent, the announced opponent, and the
controller's hand. Optional discard-to-draw and discard-after-mana-spent
execute through unified `Instruction.optional` and `Instruction.ifCond`.
-/

namespace Mtg.Engine.DiscardTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def pebble : CardDef := { name := "Pebble", types := #[.artifact] }

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def pebbleOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Pebble") with
  | some o => o
  | none => panic! "missing Pebble"

/-- A resolving ability whose cause recorded `spent` mana. -/
def withSpent (spent : Nat) : Game :=
  let g := addPermanent afterDraw pebble caster caster
  let src := pebbleOf g
  let causeId : ObjectId := ⟨910⟩
  let g := g.record (GameEvent.manaSpent g.turnNumber caster (Array.replicate spent { mana := .colorless }) (forObject := some causeId))
  let g := g.record (GameEvent.spellCast g.turnNumber caster
    { id := some causeId, controller := some caster, owner := caster } (.hand caster))
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot src) caster
    (spec := { sourceId := some src.id, triggerCauseId := some causeId, triggerCauseStatus := some {} }))
  g.change (.resolvingAbility (some abId))

/- The controller discards the printed count. One card leaves the hand.
An empty hand skips the choice. -/
#guard
  let g0 := step afterDraw (Instruction.discardFixed 1)
  match g0.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) =>
    p == caster && handSize g0 caster == handSize afterDraw caster
  | _ => false

#guard
  let g0 := step afterDraw (Instruction.discardFixed 1)
  let id := (g0.player caster).hand.back!
  let g := mustApply g0 caster (.discard id)
  handSize g caster == handSize g0 caster - 1 &&
    (g.player caster).graveyard.size == (g0.player caster).graveyard.size + 1 &&
    g.pending == .none

#guard
  let g := step afterDraw (Instruction.discardFixed 2)
  g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g := step (emptyHand afterDraw caster) (Instruction.discardFixed 1)
  g.pending == .none && handSize g caster == 0

/- Optional discard to draw 2 cards; empty hand skips cleanly. -/
#guard
  let g := step afterDraw (Effect.triggerMayDiscardDraw 2).body
  match g.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain _ false n _, .. }) => p == caster && n == 2
  | .resolutionChoice p _ => p == caster
  | _ => false

#guard
  let g := step (emptyHand afterDraw caster) (Effect.triggerMayDiscardDraw 2).body
  g.pending == .none && handSize g caster == 0

/- Each opponent discards. An empty hand skips that opponent. -/
#guard
  let g := step afterDraw Effect.triggerEachOpponentDiscards.body
  match g.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) =>
    p == opp && handSize g opp == handSize afterDraw opp
  | _ => false

#guard
  let g := step (emptyHand afterDraw opp) Effect.triggerEachOpponentDiscards.body
  g.pending == .none && handSize g opp == 0

/- The announced opponent discards. No target, or an illegal one, discards nothing. -/
#guard
  let g := step afterDraw (Effect.triggerTargetOpponentDiscards 2).body none #[Target.player opp] .opponent
  g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == opp
    | _ => false

#guard
  let g := step afterDraw (Effect.triggerTargetOpponentDiscards 2).body none #[] .opponent
  g.pending == afterDraw.pending && handSize g opp == handSize afterDraw opp

#guard
  let g := step afterDraw (Effect.triggerTargetOpponentDiscards 1).body none #[Target.player caster] .opponent
  handSize g caster == handSize afterDraw caster &&
    match g.pending with
    | .resolutionChoice _ (.chooseObjects { action := .discardChain .., .. }) => false
    | _ => true

/- Optional discard hand to draw a fixed number offers a choice; accepting discards hand and draws 4. -/
#guard
  let g := step afterDraw (Effect.triggerMayDiscardHandDraw 4).body
  let accepted := mustApply g caster .accept
  let declined := mustApply g caster .decline
  handSize declined caster == handSize afterDraw caster &&
    handSize accepted caster == 4

/- Balin: optional discard hand, draw that many, damage if storied. -/
#guard
  let g0 := addPermanent afterDraw pebble caster caster
  let sid := (pebbleOf g0).id
  let g := step g0 Effect.triggerDiscardHandDrawDamageIfStory.body (some sid)
  handSize g caster == handSize g0 caster && g.pending != .none

/- Conditional discard when mana was spent to cast the causing spell. -/
def discardIfManaSpent : Instruction :=
  Instruction.ifThen (.cmp .gt (.manaSpent .triggerSubject) (.const 0)) (Instruction.discardFixed 2)

#guard
  let g0 := withSpent 3
  let g := step g0 discardIfManaSpent
  g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g0 := withSpent 0
  let g := step g0 discardIfManaSpent
  g.pending == g0.pending && handSize g caster == handSize g0 caster

/- Draw X equal to mana spent, then if mana was spent, discard 2. -/
def drawXThenDiscardTwo : Instruction :=
  .seq #[
    Instruction.draw (.manaSpent .triggerSubject),
    discardIfManaSpent
  ]

#guard
  let g0 := withSpent 4
  let before := handSize g0 caster
  let g := step g0 drawXThenDiscardTwo
  handSize g caster == before + 4 && g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g0 := withSpent 0
  let g := step g0 drawXThenDiscardTwo
  g.pending == .none && handSize g caster == handSize g0 caster

/- Printed phrases stay intact. -/
#guard TriggeredAbility.resolutionPhrase Effect.triggerEachOpponentDiscards ==
  "for each an opponent, that player discards a card"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerTargetOpponentDiscards 2) ==
  "target opponent discards 2 cards"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerMayDiscardDraw 2) ==
  "you may discard a card. If you do, draw 2 cards"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerMayDiscardHandDraw 4) ==
  "you may discard your hand. If you do, draw 4 cards"

/- CR 118.12a / 701.9b: Thirst for Knowledge's two-card discard shares a single
batch whether paid one card at a time after declining or chosen simultaneously. -/
#guard
  let g0 := insertObject (insertObject Mtg.Engine.Tests.afterDraw pebble caster (.hand caster)) pebble caster (.hand caster)
  let g1 := g0.applyEffect caster Effect.drawThreeDiscardUnlessArtifact #[]
  let pebbles := ((g1.player caster).hand.filter (fun id => (g1.object! id).name == pebble.name)).extract 0 2
  let gSim := mustApply g1 caster (.choosePermanents pebbles)
  let moves := (gSim.events.extract g0.events.size gSim.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  gSim.pending == .none && gSim.discardBatch.isNone &&
    moves.size == 2 && moves[0]!.batch.isSome && moves[0]!.batch == moves[1]!.batch

end Mtg.Engine.DiscardTests

/-! ## Consolidated from `Mill.lean` -/

/-!
# Unified mill instructions (`Instruction.mill` / `PlayerInstr.inspectLibrary`)

The controller, the announced player, the player who lost life, and each
opponent mill cards. Mill-then-put-subtype-into-hand and mill-then-copy-reflexive
execute via unified `Instruction.bind` and `PlayerInstr.inspectLibrary`.
-/

namespace Mtg.Engine.MillTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def elf : CardDef := {
  name := "Mill Elf"
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def relic : CardDef := {
  name := "Mill Relic"
  types := #[.artifact]
}

def bolt : CardDef := {
  name := "Mill Bolt"
  types := #[.instant]
}

def plot : CardDef := {
  name := "Mill Plot"
  types := #[.land]
}

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Replace `p`'s library. The last card is on top. -/
def onlyLibrary (g : Game) (p : PlayerId) (cards : List CardDef) : Game :=
  cards.foldl (fun g c => putOnLibrary g c p)
    (emptyLibrary g p)

def libSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).library.size

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any (fun id => (g.findObject? id).any (·.name == name))

def permanentId (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def step (g : Game) (ab : TriggeredAbility)
    (targets : Array Target := #[])
    (lastKnownPower : Option Int := none)
    (causeController : Option PlayerId := none) : Game :=
  let g :=
    match causeController with
    | none => g
    | some pid =>
      let abId : ObjectId := ⟨g.nextObjectId⟩
      let srcSnap : EventObject := {
        owner := caster, controller := some caster, name := "Mill Source", zone := .battlefield }
      let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId srcSnap caster
        (spec := { triggeredAbility := some ab, triggerCauseController := some pid }))
      let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
      g.changes #[.popStack, .resolvingAbility (some abId)]
  g.applyTriggeredAbility caster ab none targets (lastKnownPower := lastKnownPower)

def stepBody (g : Game) (body : Instruction) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    none targets

def playerMill : TriggeredAbility := .onDrawSecondMillPlayer 1

/- The controller mills the top cards. -/
#guard
  let g0 := putOnLibrary (putOnLibrary afterDraw elf caster) bolt caster
  let g := stepBody g0 (Instruction.mill (.const 2) .you)
  inGraveyard g caster "Mill Bolt" && inGraveyard g caster "Mill Elf" &&
    libSize g caster == libSize g0 caster - 2 &&
    libSize g opp == libSize g0 opp &&
    logContains g "Chandra mills Mill Bolt" &&
    logContains g "Chandra mills Mill Elf"

/- Milling zero cards changes nothing. A short library mills what it has. -/
#guard
  let g0 := putOnLibrary afterDraw elf caster
  let g := stepBody g0 (Instruction.mill (.const 0) .you)
  libSize g caster == libSize g0 caster && g.log.size == g0.log.size

#guard
  let g0 := onlyLibrary afterDraw caster [elf]
  let g := stepBody g0 (Instruction.mill (.const 3) .you)
  inGraveyard g caster "Mill Elf" && libSize g caster == 0 &&
    logContains g "Chandra mills Mill Elf" &&
    logContains g "Chandra mills nothing (empty library)"

#guard
  let g0 := onlyLibrary afterDraw caster []
  let g := stepBody g0 (Instruction.mill (.const 2) .you)
  libSize g caster == 0 &&
    logContains g "Chandra mills nothing (empty library)"

/- The announced player mills, including the controller. Illegal targets are skipped. -/
#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g := step g0 playerMill #[Target.player opp]
  inGraveyard g opp "Mill Bolt" && libSize g caster == libSize g0 caster &&
    logContains g "Nissa mills Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw elf caster
  let g := step g0 playerMill #[Target.player caster]
  inGraveyard g caster "Mill Elf" && logContains g "Chandra mills Mill Elf"

#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g := step g0 playerMill
  !inGraveyard g opp "Mill Bolt" && libSize g opp == libSize g0 opp

#guard
  let g0 := addPermanent (putOnLibrary afterDraw bolt opp) relic caster caster
  let g := step g0 playerMill #[Target.permanent (permanentId g0 "Mill Relic")]
  !inGraveyard g opp "Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g0 := g0.record (GameEvent.playerLost g0.turnNumber opp .conceded)
  let g := step g0 playerMill #[Target.player opp]
  !inGraveyard g opp "Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g0 := g0.createEffect (.protectionFromEverything opp)
  let g := step g0 playerMill #[Target.player opp]
  !inGraveyard g opp "Mill Bolt"

/- The player who lost life mills that many. -/
#guard
  let g0 := putOnLibrary (putOnLibrary afterDraw elf opp) bolt opp
  let g := step g0 .onPlayerLosesLifeMillThatMany
    (lastKnownPower := some 2) (causeController := some opp)
  inGraveyard g opp "Mill Bolt" && inGraveyard g opp "Mill Elf" &&
    libSize g opp == libSize g0 opp - 2 &&
    libSize g caster == libSize g0 caster &&
    logContains g "Nissa mills Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw elf caster
  let g := step g0 .onPlayerLosesLifeMillThatMany
    (lastKnownPower := some 1) (causeController := some caster)
  inGraveyard g caster "Mill Elf" && logContains g "Chandra mills Mill Elf"

#guard
  let g0 := putOnLibrary afterDraw elf opp
  let missingPower := step g0 .onPlayerLosesLifeMillThatMany (causeController := some opp)
  let zero := step g0 .onPlayerLosesLifeMillThatMany (lastKnownPower := some 0) (causeController := some opp)
  let negative := step g0 .onPlayerLosesLifeMillThatMany (lastKnownPower := some (-1)) (causeController := some opp)
  !inGraveyard missingPower opp "Mill Elf" &&
    !inGraveyard zero opp "Mill Elf" &&
    !inGraveyard negative opp "Mill Elf"

/- Mill then put matching subtype cards into hand: already-in-graveyard cards stay there. -/
#guard
  let g0 := putInGraveyard (onlyLibrary afterDraw caster [relic, elf]) elf caster
  let g := step g0 (.onEnterMillThenSubtypeToHand 2 "Elf")
  inHand g caster "Mill Elf" &&
    inGraveyard g caster "Mill Relic" &&
    inGraveyard g caster "Mill Elf"

#guard
  let g0 := onlyLibrary afterDraw caster [relic]
  let g := step g0 (.onEnterMillThenSubtypeToHand 1 "Elf")
  !inHand g caster "Mill Relic" && inGraveyard g caster "Mill Relic"

/- Each opponent mills; reflexive trigger fires only if at least one card was milled. -/
#guard
  let g0 := onlyLibrary afterDraw opp [plot]
  let g := step g0 .onCastSecondSpellMillThenCopy
  inGraveyard g opp "Mill Plot"

#guard
  let g0 := onlyLibrary afterDraw opp []
  let g := step g0 .onCastSecondSpellMillThenCopy
  g.stack.isEmpty

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation (.onDrawSecondMillPlayer 3) ==
  "Whenever you draw your second card each turn, target player mills 3 cards."
#guard TriggeredAbility.toNotation .onPlayerLosesLifeMillThatMany ==
  "Whenever a player loses life, that player mills that much cards."
#guard TriggeredAbility.toNotation (.onEnterMillThenSubtypeToHand 4 "Elf") ==
  "When this permanent enters, mill 4 cards. Put any number of Elf card(s) from among them into your hand."
#guard TriggeredAbility.toNotation .onCastSecondSpellMillThenCopy ==
  "Whenever you cast your second spell each turn, each opponent mills 2 cards. If the number of cards moved this way is 1 or greater, when you do, exile target enchantment, instant, or sorcery card with mana value that object's mana value or less from an opponent's graveyard; copy the objects from step 1. you may cast up to 1 of the objects from step 1 now without paying their mana costs."

end Mtg.Engine.MillTests

/-! ## Consolidated from `RevealFromHand.lean` -/

/-!
# Unified reveal-from-hand instructions (`PlayerInstr.reveal`)

Cloak and Dagger reveals an opponent's hand and exiles a nonland card from
it or the chosen creature until the source leaves. Klaw reveals 1 + creature
cards in your graveyard from target player's hand and discards one.
-/

namespace Mtg.Engine.RevealFromHandTests

open Mtg.Engine
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def sourceCard : CardDef := {
  name := "Cloak Source"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def bear : CardDef := {
  name := "Reveal Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def spell : CardDef := {
  name := "Reveal Bolt"
  types := #[.instant]
}

def plot : CardDef := {
  name := "Reveal Plot"
  types := #[.land]
}

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def clearHand (g : Game) (p : PlayerId) : Game :=
  (g.player p).hand.foldl (fun g id => (g.move id (.library p) none).1) g

def withSource (g : Game) : Game :=
  addPermanent g sourceCard caster caster

def cloakAbility : TriggeredAbility :=
  Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]!

def klawAbility : TriggeredAbility :=
  .onEnter Effect.enterRevealDiscardFromHand

/- The chosen creature an opponent controls is exiled until the source
leaves, and returns when the source leaves. Declining only reveals. -/
#guard
  let g0 := addPermanent (withSource afterDraw) bear opp opp
  let src := obj g0 "Cloak Source"
  let victim := obj g0 "Reveal Bear"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp, Target.permanent victim.id]
  let g := mustApply gPrompt caster (.choosePermanents #[victim.id])
  inExile g "Reveal Bear" && !onBattlefield g "Reveal Bear" &&
    (obj g "Cloak Source").linkedExile.size == 1 &&
    logContains g "reveals their hand" &&
    (let (g, _) := g.move (obj g "Cloak Source").id (.graveyard caster) none
     onBattlefield g "Reveal Bear" && logContains g "returns to the battlefield")

#guard
  let g0 := addPermanent (withSource afterDraw) bear opp opp
  let src := obj g0 "Cloak Source"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id) #[Target.player opp]
  let g := if gPrompt.pending == .none then gPrompt else mustApply gPrompt caster .decline
  onBattlefield g "Reveal Bear" && !inExile g "Reveal Bear" &&
    (obj g "Cloak Source").linkedExile.isEmpty &&
    logContains g "reveals their hand"

/- A source that has already left still reveals; nothing is exiled. -/
#guard
  let g0 := addPermanent (withSource afterDraw) bear opp opp
  let src := obj g0 "Cloak Source"
  let victim := obj g0 "Reveal Bear"
  let (g1, _) := g0.move src.id (.graveyard caster) none
  let g := g1.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp, Target.permanent victim.id]
  onBattlefield g "Reveal Bear" && !inExile g "Reveal Bear" &&
    logContains g "reveals their hand"

/- A creature the announced opponent does not control is not exiled. -/
#guard
  let g0 := addPermanent (withSource afterDraw) bear caster caster
  let src := obj g0 "Cloak Source"
  let victim := obj g0 "Reveal Bear"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp, Target.permanent victim.id]
  let bearOffered :=
    match gPrompt.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.contains victim.id
    | _ => false
  let g := if gPrompt.pending == .none then gPrompt else mustApply gPrompt caster .decline
  !bearOffered && onBattlefield g "Reveal Bear" && !inExile g "Reveal Bear" &&
    logContains g "reveals their hand"

/- A nonland card from the announced player's hand is exiled until the
source leaves, then returns to that hand. A land stays put. -/
#guard
  let g0 := putInHand (withSource afterDraw) spell opp
  let src := obj g0 "Cloak Source"
  let card := anyObj g0 "Reveal Bolt"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp]
  let g := mustApply gPrompt caster (.choosePermanents #[card.id])
  inExile g "Reveal Bolt" && !inHand g opp "Reveal Bolt" &&
    (obj g "Cloak Source").linkedExile.size == 1 &&
    (let (g, _) := g.move (obj g "Cloak Source").id (.graveyard caster) none
     inHand g opp "Reveal Bolt")

#guard
  let g0 := clearHand (withSource afterDraw) opp
  let g0 := putInHand g0 plot opp
  let src := obj g0 "Cloak Source"
  let g := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp]
  g.pending == .none && inHand g opp "Reveal Plot" && !inExile g "Reveal Plot" &&
    (obj g "Cloak Source").linkedExile.isEmpty

/- The announced player interactively chooses 1 + creature cards in the controller's graveyard
to reveal from hand, then the controller chooses one of the revealed cards to discard. -/
#guard
  let g0 := afterDraw
  let n := handSize g0 opp
  let g := g0.applyTriggeredAbility caster klawAbility none #[Target.player opp]
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == opp && n > 1 && spec.candidates.size == n && spec.policy == .range 1 1 false &&
      let pick := spec.candidates[0]!
      let g1 := mustApply g opp (.choosePermanents #[pick])
      g1.pending == .none && handSize g1 opp == n - 1 &&
        (g1.followMovedToZone? pick (· == .graveyard opp)).isSome
  | _ => false

#guard
  let g0 := putInGraveyard (putInGraveyard afterDraw bear caster) bear caster
  let g0 := putInGraveyard g0 spell caster
  let n := handSize g0 opp
  let g := g0.applyTriggeredAbility caster klawAbility none #[Target.player opp]
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == opp && n > 3 && spec.candidates.size == n && spec.policy == .range 3 3 false &&
      let rev := spec.candidates.extract 0 3
      let g1 := mustApply g opp (.choosePermanents rev)
      match g1.pending with
      | .resolutionChoice q (.chooseObjects spec2) =>
        q == caster && spec2.candidates == rev && spec2.policy == .range 1 1 false &&
          let disc := rev[1]!
          let g2 := mustApply g1 caster (.choosePermanents #[disc])
          g2.pending == .none && handSize g2 opp == n - 1 &&
            (g2.followMovedToZone? disc (· == .graveyard opp)).isSome &&
            (g2.player opp).hand.contains rev[0]! &&
            (g2.player opp).hand.contains rev[2]!
      | _ => false
  | _ => false

#guard
  let g0 := clearHand afterDraw opp
  let g0 := putInHand g0 spell opp
  let g0 := putInGraveyard (putInGraveyard g0 bear caster) bear caster
  let g := g0.applyTriggeredAbility caster klawAbility none #[Target.player opp]
  g.pending == .none && handSize g opp == 0 && !inHand g opp "Reveal Bolt" &&
    (g.player opp).graveyard.any (fun id => (g.findObject? id).any (·.name == "Reveal Bolt")) &&
    logContains g "reveals 1 card(s) (all, if fewer than 3)"

#guard
  let g := afterDraw.applyTriggeredAbility caster klawAbility none #[]
  handSize g opp == handSize afterDraw opp

/- Printed notations and target metadata stay intact. -/
#guard TriggeredAbility.toNotation klawAbility ==
  "When this permanent enters, target player reveals a number of cards from their hand equal to 1 plus the number of creature cards in your graveyard. You choose one of them. That player discards that card."
#guard cloakAbility.effect.targets.slots.size == 2 &&
  !cloakAbility.effect.targets.slots[0]!.allowsZero &&
  cloakAbility.effect.targets.slots[1]!.allowsZero
#guard !Effect.enterRevealDiscardFromHand.allowsZeroTargets

end Mtg.Engine.RevealFromHandTests

/-! ## Consolidated from `RevealLibrary.lean` -/

/-!
# Unified library inspection instructions (`PlayerInstr.inspectLibrary`)

Reveal top N and put a random creature onto the battlefield, reveal until a
creature (battlefield if MV ≤ lands, else hand), reveal until a Saga,
Gríma's exile until instant/sorcery for free cast, and Black Widow's exile
until nonland all execute through `PlayerInstr.inspectLibrary`.
-/

namespace Mtg.Engine.RevealLibraryTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def bear : CardDef := {
  name := "Reveal Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def elf : CardDef := {
  name := "Reveal Elf"
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def costly : CardDef := {
  name := "Costly Bear"
  manaCost := ManaCost.ofGeneric 2
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def plot : CardDef := {
  name := "Reveal Plot"
  types := #[.land]
}

def relic : CardDef := {
  name := "Reveal Relic"
  types := #[.artifact]
}

def bolt : CardDef := {
  name := "Reveal Bolt"
  types := #[.instant]
}

def tale : CardDef := {
  name := "Reveal Tale"
  types := #[.enchantment]
  subtypes := #[.saga]
  triggeredAbilities := #[TriggeredAbility.sagaChapter 1 (Effect.gainLife 1)]
}

def spy : CardDef := {
  name := "Widow Source"
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 2)
}

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Replace `p`'s library. The last card is on top. -/
def onlyLibrary (g : Game) (p : PlayerId) (cards : List CardDef) : Game :=
  cards.foldl (fun g c => putOnLibrary g c p)
    (emptyLibrary g p)

def withLands (g : Game) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addPermanent g plot caster caster) g

def stepRaw (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster ab sourceId targets

def step (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  (stepRaw g ab sourceId targets).resolveRandom

def libNames (g : Game) (p : PlayerId) : List String :=
  (g.player p).library.toList.map fun id =>
    (g.findObject? id).map (·.name) |>.getD ""

def inLib (g : Game) (p : PlayerId) (name : String) : Bool :=
  libNames g p |>.contains name

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def libId (g : Game) (p : PlayerId) (name : String) : ObjectId :=
  match (g.player p).library.find? (fun id => (g.findObject? id).any (·.name == name)) with
  | some id => id
  | none => panic! s!"missing {name}"

def ordered (g : Game) (ids : Array ObjectId := #[]) : Game :=
  match g.supplyOrder ids with
  | .ok g => g
  | .error e => panic! e

def spyId (g : Game) : ObjectId :=
  match g.battlefield.find? (·.name == "Widow Source") with
  | some o => o.id
  | none => panic! "missing Widow Source"

def noteHit (g : Game) (p : PlayerId) : Game :=
  let g :=
    if onBattlefield g "Widow Source" then g
    else addPermanent g spy caster caster
  g.noteCombatDamageTo p (g.snapshot (g.object! (spyId g)))

/- Reveal top N, put a random creature onto the battlefield, rest on bottom. -/
#guard
  let g0 := onlyLibrary (onlyLibrary afterDraw caster [relic, plot, bear]) opp [bolt]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 2)
  onBattlefield g "Reveal Bear" && !inLib g caster "Reveal Bear" &&
    libNames g caster == ["Reveal Plot", "Reveal Relic"] &&
    libNames g opp == ["Reveal Bolt"]

#guard
  let g0 := onlyLibrary afterDraw caster [relic, plot]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 1)
  !onBattlefield g "Reveal Plot" &&
    libNames g caster == ["Reveal Plot", "Reveal Relic"]

#guard
  let g0 := onlyLibrary afterDraw caster [plot, bear]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 5)
  onBattlefield g "Reveal Bear" && libNames g caster == ["Reveal Plot"]

#guard
  let g0 := onlyLibrary afterDraw caster [plot, bear, elf]
  let g := stepRaw g0 (.onDiesRevealTopPutRandomCreature 3)
  let bearId := libId g caster "Reveal Bear"
  let elfId := libId g caster "Reveal Elf"
  let waiting :=
    match g.pending with
    | .resolveRandom (.chooseObject ids) =>
      ids == #[bearId, elfId] && !onBattlefield g "Reveal Bear" && !onBattlefield g "Reveal Elf"
    | _ => false
  let g := ordered g #[elfId]
  waiting && onBattlefield g "Reveal Elf" && !onBattlefield g "Reveal Bear"

#guard
  let g0 := onlyLibrary afterDraw caster [plot, bear, elf]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 3)
  let bears := onBattlefield g "Reveal Bear"
  let elves := onBattlefield g "Reveal Elf"
  bears != elves && inLib g caster "Reveal Plot"

/- Reveal until a creature: MV ≤ lands enters battlefield, otherwise hand. -/
#guard
  let g0 := onlyLibrary afterDraw caster [elf, plot, bear]
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  onBattlefield g "Reveal Bear" && !inHand g caster "Reveal Bear" &&
    libNames g caster == ["Reveal Elf", "Reveal Plot"]

#guard
  let g0 := onlyLibrary afterDraw caster [plot, costly]
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  inHand g caster "Costly Bear" && !onBattlefield g "Costly Bear" &&
    libNames g caster == ["Reveal Plot"]

#guard
  let g0 := withLands (onlyLibrary afterDraw caster [plot, costly]) 2
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  onBattlefield g "Costly Bear" && !inHand g caster "Costly Bear"

#guard
  let g0 := withLands (onlyLibrary afterDraw caster [costly]) 1
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  inHand g caster "Costly Bear" && !onBattlefield g "Costly Bear"

#guard
  let g0 := onlyLibrary afterDraw caster []
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  (g.player caster).library.isEmpty

/- Reveal until a Saga: Saga enters battlefield, rest on bottom. -/
#guard
  let g0 := onlyLibrary afterDraw caster [relic, plot, tale]
  let g := step g0 .onFinalSagaChapterRevealSaga
  onBattlefield g "Reveal Tale" &&
    libNames g caster == ["Reveal Relic", "Reveal Plot"]

#guard
  let g0 := onlyLibrary afterDraw caster [tale]
  let g := step g0 .onFinalSagaChapterRevealSaga
  onBattlefield g "Reveal Tale" && (g.player caster).library.isEmpty

#guard
  let g0 := onlyLibrary afterDraw caster [bolt, plot]
  let g := step g0 .onFinalSagaChapterRevealSaga
  !onBattlefield g "Reveal Bolt" && !onBattlefield g "Reveal Plot" &&
    inLib g caster "Reveal Bolt" && inLib g caster "Reveal Plot"

/- Gríma: damaged player exiles until instant or sorcery and offers free cast. -/
#guard
  let g0 := onlyLibrary (onlyLibrary afterDraw opp [relic, bolt]) caster [bear]
  let g0 := noteHit g0 opp
  let g := step g0 .onCombatDamageImpulseInstantSorcery
  inExile g "Reveal Bolt" && inLib g opp "Reveal Relic" &&
    libNames g caster == ["Reveal Bear"] &&
    g.pending != .none

#guard
  let g0 := onlyLibrary afterDraw opp [plot, bolt]
  let g0 := noteHit g0 opp
  let g := step g0 .onCombatDamageImpulseInstantSorcery
  inExile g "Reveal Bolt" && g.pending != .none

/- Black Widow: damaged player exiles until nonland; may put +1/+1 counter or cast exiled card. -/
#guard
  let g0 := onlyLibrary (addPermanent afterDraw spy caster caster) opp [plot, bolt]
  let src := spyId g0
  let g := step g0 (.onWatch Effect.watchCombatDamageExileUntilNonland) (some src) #[Target.player opp]
  let declined := mustApply g caster .decline
  inExile g "Reveal Bolt" && libNames g opp == ["Reveal Plot"] &&
    (declined.objects.any fun o =>
      o.name == "Reveal Bolt" && o.zone == .exile && (declined.playPermission o).isSome)

#guard
  let g0 := onlyLibrary afterDraw opp [plot, bolt]
  let g := step g0 (.onWatch Effect.watchCombatDamageExileUntilNonland) none #[Target.player opp]
  inExile g "Reveal Bolt" && libNames g opp == ["Reveal Plot"] &&
    (g.objects.any fun o =>
      o.name == "Reveal Bolt" && o.zone == .exile && (g.playPermission o).isSome)

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation (.onDiesRevealTopPutRandomCreature 4) ==
  "When this creature dies, reveal the top four cards of your library. Put a creature card(s) from among them at random onto the battlefield under your control. Put the rest on the bottom of your library in a random order."
#guard TriggeredAbility.toNotation .onNontokenYouControlDiesRevealCreature ==
  "Whenever a nontoken creature you control dies, reveal cards from the top of your library until you reveal a creature card. Put the rest on the bottom of your library in a random order. If there is those objects matching permanent with mana value the number of lands you control or less, return those cards onto the battlefield under your control. Otherwise, put those cards into its owner's hand. This ability triggers only once each turn."
#guard TriggeredAbility.toNotation .onFinalSagaChapterRevealSaga ==
  "Whenever the final chapter ability of a Saga you control resolves, reveal cards from the top of your library until you reveal a Saga card. Put all of them onto the battlefield under your control. Put the rest on the bottom of your library in a random order. This ability triggers only once each turn."
#guard TriggeredAbility.toNotation .onCombatDamageImpulseInstantSorcery ==
  "Whenever this deals combat damage to a player, exile cards from the top of that player's library until you exile an instant or sorcery card. You may cast those cards matching instant or sorcery now without paying their mana costs. Put those cards on the bottom of its owner's library in a random order."

end Mtg.Engine.RevealLibraryTests

/-! ## Consolidated from `SearchLibrary.lean` -/

/-!
# Unified library-search instructions (`PlayerOp.searchLibrary`)

A Forest onto the battlefield, a basic land into hand, a basic land you
may put on top, and a Dragon from hand or library all execute via
`PlayerOp.searchLibrary` in `Game/Interpreter.lean`. Printed phrases stay
intact and changeling cards match creature subtypes in hand and library
(CR 702.73a).
-/

namespace Mtg.Engine.SearchLibraryTests

open Mtg.Engine
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def forest : CardDef := {
  name := "Search Forest"
  types := #[.land]
  supertypes := #[.basic]
  subtypes := #[.forest]
}

def mountain : CardDef := {
  name := "Search Mountain"
  types := #[.land]
  supertypes := #[.basic]
  subtypes := #[.mountain]
}

def canopy : CardDef := {
  name := "Search Canopy"
  types := #[.land]
  subtypes := #[.forest, .island]
}

def dragon : CardDef := {
  name := "Search Dragon"
  types := #[.creature]
  subtypes := #[.dragon]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
}

def handDragon : CardDef := {
  name := "Hand Dragon"
  types := #[.creature]
  subtypes := #[.dragon]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
}

def drake : CardDef := {
  name := "Search Drake"
  types := #[.creature]
  subtypes := #[.drake]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def light : CardDef := {
  name := "Search Light"
  types := #[.enchantment]
}

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Replace `p`'s library. The last card is on top. -/
def onlyLibrary (g : Game) (p : PlayerId) (cards : List CardDef) : Game :=
  cards.foldl (fun g c => putOnLibrary g c p)
    (emptyLibrary g p)

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inLibrary (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).library.any (fun id => (g.findObject? id).any (·.name == name))

def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any (fun id => (g.findObject? id).any (·.name == name))

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def permanent (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def shuffledSince (before : Nat) (g : Game) : Bool :=
  (g.log.extract before g.log.size).any (fun s => mentions s "shuffles their library")

def searchForestTapped : Effect :=
  { body := .player (.searchLibrary {
      zones := .libraryOf .you
      filter := .hasSubtype (.literal .forest)
      count := .upTo (.const 1)
      dest := .battlefield .controller
      mods := { tapped := true }
      reveal := false
      shuffle := true
    }) }

def searchBasicOnTop : Effect :=
  { body := .optional .you none (.player (.searchLibrary {
      zones := .libraryOf .you
      filter := .all #[.hasSupertype .basic, .hasType .land]
      count := .upTo (.const 1)
      dest := .library .owner .top
      reveal := true
      shuffle := true
    })) .noop }

def searchDragon (tapped : Bool := false) : Effect :=
  { body := .player (.searchLibrary {
      zones := { zones := #[.hand, .library], owner := .ofPlayer .you }
      filter := .hasSubtype (.literal .dragon)
      count := .upTo (.const 1)
      dest := .battlefield .controller
      mods := { tapped }
      reveal := false
      shuffle := true
    }) }

def stepEffect (g : Game) (e : Effect) (sourceId : Option ObjectId := none) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId #[]

/-- Answer an optional or multi-zone search, then take the first eligible card
(or decline if none are eligible). For hand-and/or-library searches, declines
searching the library when a matching card is already in hand. -/
def takeSearch (g : Game) : Game :=
  match g.pending, g.actor with
  | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch searchSpec _ _ zones) ..), some p =>
    let eligible := searchSpec.candidates
    let handElig := eligible.filter (fun id => (g.findObject? id).any (·.zone == .hand p))
    if zones.contains .hand && !handElig.isEmpty then
      let g := mustApply g p .decline
      match g.pending, g.actor with
      | .resolutionChoice _ (.chooseObjects spec), some q =>
        let n := match spec.policy with | .range _ hi _ _ => hi | _ => 1
        if spec.candidates.isEmpty then mustApply g q .decline
        else mustApply g q (.choosePermanents (spec.candidates.extract 0 n))
      | _, _ => g
    else if eligible.isEmpty then mustApply g p .decline
    else
      let g := mustApply g p .accept
      match g.pending, g.actor with
      | .resolutionChoice _ (.chooseObjects spec), some q =>
        let n := match spec.policy with | .range _ hi _ _ => hi | _ => 1
        if spec.candidates.isEmpty then mustApply g q .decline
        else mustApply g q (.choosePermanents (spec.candidates.extract 0 n))
      | _, _ => g
  | .resolutionChoice _ (.chooseObjects spec), some p =>
    let count := match spec.policy with | .range _ hi _ _ => hi | _ => 1
    if spec.candidates.isEmpty then mustApply g p .decline
    else mustApply g p (.choosePermanents (spec.candidates.extract 0 count))
  | _, _ => g

def declineSearch (g : Game) : Game :=
  match g.pending, g.actor with
  | .resolutionChoice _ _, some p => mustApply g p .decline
  | _, _ => g

def withQuest (n : Nat) : Game :=
  let g := addPermanent afterDraw light caster caster
  let o := lastPermanent g
  g.recordPutCounters o.id .quest n

#guard isForestCard forest && isBasicLandCard forest
#guard isBasicLandCard mountain && !isForestCard mountain
#guard isForestCard canopy && !isBasicLandCard canopy
#guard dragon.subtypes.contains .dragon && !drake.subtypes.contains .dragon

/- A Forest enters untapped, without summoning sickness, and without
spending a land play. A Mountain stays in the library. The library is
shuffled. A non-empty library with no matching cards still pauses so the
player can look at the entire library (CR 701.23a), then shuffles on decline. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [mountain, forest]
  let played := g0.loggedLandsPlayed caster
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 Effect.triggerSearchForest)
  onBattlefield g "Search Forest" && !onBattlefield g "Search Mountain" &&
    inLibrary g caster "Search Mountain" && !inLibrary g caster "Search Forest" &&
    !(permanent g "Search Forest").status.tapped &&
    !g.hasSummoningSickness (permanent g "Search Forest") &&
    g.loggedLandsPlayed caster == played &&
    shuffledSince before g &&
    logContains g "puts Search Forest onto the battlefield" &&
    !logContains g "onto the battlefield tapped"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [canopy]
  let g := takeSearch (stepEffect g0 Effect.triggerSearchForest)
  onBattlefield g "Search Canopy" &&
    !(permanent g "Search Canopy").status.tapped &&
    logContains g "puts Search Canopy onto the battlefield"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [mountain]
  let before := g0.log.size
  let offered := stepEffect g0 Effect.triggerSearchForest
  let g := declineSearch offered
  (match offered.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.isEmpty | _ => false) &&
    g.pending == .none && !onBattlefield g "Search Mountain" &&
    inLibrary g caster "Search Mountain" && shuffledSince before g &&
    logContains g "finds no Forest card"

/- Failing to find still shuffles. The Forest stays in the library. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest]
  let before := g0.log.size
  let g := declineSearch (stepEffect g0 Effect.triggerSearchForest)
  !onBattlefield g "Search Forest" && inLibrary g caster "Search Forest" &&
    shuffledSince before g

/- A basic land is revealed and put into hand. A nonbasic Forest is not
a basic land, so searching pauses with no eligible cards (CR 701.23a),
then declining finds nothing and shuffles. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest, mountain]
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 Effect.triggerSearchBasicLandToHand)
  inHand g caster "Search Forest" && !onBattlefield g "Search Forest" &&
    inLibrary g caster "Search Mountain" && shuffledSince before g &&
    logContains g "reveals Search Forest and puts it into their hand"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [canopy]
  let before := g0.log.size
  let offered := stepEffect g0 Effect.triggerSearchBasicLandToHand
  let g := declineSearch offered
  (match offered.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.isEmpty | _ => false) &&
    g.pending == .none && inLibrary g caster "Search Canopy" &&
    !inHand g caster "Search Canopy" && shuffledSince before g &&
    logContains g "finds no basic land card"

/- You may put a basic land on top. Declining does not shuffle. Accepting
with a non-empty library pauses to look at the entire library even when no
basic land is present, and shuffles on decline. Accepting an empty library
finds nothing and does shuffle. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest, mountain]
  let found := (g0.player caster).library[0]!
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 searchBasicOnTop)
  (g.player caster).library.back? == some found &&
    inLibrary g caster "Search Mountain" && inLibrary g caster "Search Forest" &&
    !onBattlefield g "Search Forest" && shuffledSince before g &&
    logContains g "reveals Search Forest" &&
    logContains g "on top of their library"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest, mountain]
  let lib := (g0.player caster).library
  let before := g0.log.size
  let g := declineSearch (stepEffect g0 searchBasicOnTop)
  (g.player caster).library == lib && !shuffledSince before g &&
    logContains g "doesn't search their library"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [canopy]
  let before := g0.log.size
  let offered := stepEffect g0 searchBasicOnTop
  let looking := mustApply offered caster .accept
  let g := declineSearch looking
  (match looking.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.isEmpty | _ => false) &&
    g.pending == .none && shuffledSince before g &&
    logContains g "finds no basic land card"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster []
  let before := g0.log.size
  let offered := stepEffect g0 searchBasicOnTop
  let g := mustApply offered caster .accept
  g.pending == .none && shuffledSince before g

/- Hand-and/or-library search: declining the library search looks only at hand
and does not shuffle; accepting looks at the entire library and always shuffles
afterward (even if the chosen card came from hand or nothing was found). -/
#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster [drake]) dragon caster
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 (searchDragon))
  onBattlefield g "Search Dragon" && !inHand g caster "Search Dragon" &&
    inLibrary g caster "Search Drake" && !onBattlefield g "Search Drake" &&
    (permanent g "Search Dragon").status.summoningSick &&
    !(permanent g "Search Dragon").status.tapped &&
    !shuffledSince before g &&
    logContains g "puts Search Dragon onto the battlefield"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [drake, dragon]
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 (searchDragon))
  onBattlefield g "Search Dragon" && inLibrary g caster "Search Drake" &&
    shuffledSince before g &&
    logContains g "puts Search Dragon onto the battlefield"

#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster [dragon])
    handDragon caster
  let libId := (g0.player caster).library.back!
  let handId := (g0.player caster).hand.back!
  let before := g0.log.size
  let offered := stepEffect g0 (searchDragon)
  let fromHandOnly := takeSearch offered
  let searchingBoth := mustApply offered caster .accept
  let fromLib := mustApply searchingBoth caster (.choosePermanents #[libId])
  let fromHandAfterLibSearch := mustApply searchingBoth caster (.choosePermanents #[handId])
  onBattlefield fromHandOnly "Hand Dragon" && inLibrary fromHandOnly caster "Search Dragon" &&
    !shuffledSince before fromHandOnly &&
    onBattlefield fromLib "Search Dragon" && inHand fromLib caster "Hand Dragon" &&
    shuffledSince before fromLib &&
    onBattlefield fromHandAfterLibSearch "Hand Dragon" &&
    inLibrary fromHandAfterLibSearch caster "Search Dragon" &&
    shuffledSince before fromHandAfterLibSearch

#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster []) dragon opp
  let g0 := onlyLibrary g0 opp [dragon]
  let before := g0.log.size
  let offered := stepEffect g0 (searchDragon)
  let gDecline := declineSearch offered
  let gAccept := mustApply offered caster .accept
  gDecline.pending == .none && !shuffledSince before gDecline &&
    gAccept.pending == .none && !onBattlefield gAccept "Search Dragon" &&
    inHand gAccept opp "Search Dragon" && inLibrary gAccept opp "Search Dragon" &&
    shuffledSince before gAccept

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [dragon]
  let before := g0.log.size
  let offered := stepEffect g0 (searchDragon)
  let gSkip := declineSearch offered
  let gFail := declineSearch (mustApply offered caster .accept)
  !onBattlefield gSkip "Search Dragon" && inLibrary gSkip caster "Search Dragon" &&
    !shuffledSince before gSkip &&
    !onBattlefield gFail "Search Dragon" && inLibrary gFail caster "Search Dragon" &&
    shuffledSince before gFail

/- Six quest counters sacrifice the source and search. Fewer than six
do not. A missing source does not search. -/
#guard
  let g0 := onlyLibrary (emptyHand (withQuest 5) caster) caster [dragon]
  let src := lastPermanent g0
  let before := g0.log.size
  let g := takeSearch (g0.applyTriggeredAbility caster .onMountainEntersQuestThenDragon
    (some src.id))
  !onBattlefield g "Search Light" && inGraveyard g caster "Search Light" &&
    onBattlefield g "Search Dragon" && shuffledSince before g &&
    logContains g "Search Light is sacrificed"

#guard
  let g0 := onlyLibrary (emptyHand (withQuest 4) caster) caster [dragon]
  let src := lastPermanent g0
  let before := g0.log.size
  let g := g0.applyTriggeredAbility caster .onMountainEntersQuestThenDragon (some src.id)
  onBattlefield g "Search Light" && (permanent g "Search Light").status.quest == 5 &&
    inLibrary g caster "Search Dragon" && !shuffledSince before g &&
    g.pending == .none

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [dragon]
  let before := g0.log.size
  let g := g0.applyTriggeredAbility caster .onMountainEntersQuestThenDragon none
  !onBattlefield g "Search Dragon" && inLibrary g caster "Search Dragon" &&
    !shuffledSince before g

/- Tapped search variants put the found permanent onto the battlefield tapped. -/
#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster
    [forest, mountain, dragon]) handDragon caster
  let g := takeSearch (stepEffect g0 searchForestTapped)
  onBattlefield g "Search Forest" && (permanent g "Search Forest").status.tapped &&
    inLibrary g caster "Search Mountain" && !onBattlefield g "Search Mountain"

/- Printed phrases and notations stay intact. -/
#guard TriggeredAbility.resolutionPhrase Effect.triggerSearchForest ==
  "search your library for a Forest card, put it onto the battlefield, then shuffle"
#guard TriggeredAbility.resolutionPhrase Effect.triggerSearchBasicLandToHand ==
  "search your library for a basic land card, reveal it, put it into your hand, then shuffle"
#guard TriggeredAbility.toNotation .onEnterSearchForest ==
  "When this permanent enters, search your library for a Forest card, put it onto the battlefield, then shuffle."
#guard TriggeredAbility.toNotation .onEnterSearchBasicToHand ==
  "When this permanent enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle."
#guard TriggeredAbility.toNotation (.onEnterGainLifeSearchBasicOnTop 2) ==
  "When this permanent enters, you gain 2 life. You may search your library for a basic land card, reveal it, then shuffle and put that card on top."
#guard TriggeredAbility.toNotation .onMountainEntersQuestThenDragon ==
  "Whenever a Mountain you control enters, put a quest counter on this permanent. If the number of quest counters on this permanent is 6 or greater, sacrifice this permanent; if you do, search your hand and/or library for a Dragon card, put it onto the battlefield under your control, then shuffle."

/- CR 702.73a: Off-battlefield changeling creature cards have all creature types
in library and hand (such as Dragon), and do not have noncreature land subtypes
(such as Forest). -/
def changelingCard : CardDef := {
  name := "Search Changeling"
  types := #[.creature]
  subtypes := #[.shapeshifter]
  keywords := #[Keyword.changeling]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

#guard changelingCard.hasSubtype .dragon && !changelingCard.hasSubtype .forest

#guard
  let gLib0 := onlyLibrary (emptyHand afterDraw caster) caster [mountain, changelingCard]
  let gLib := takeSearch (stepEffect gLib0 (searchDragon))
  let gHand0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster [mountain]) changelingCard caster
  let gHand := takeSearch (stepEffect gHand0 (searchDragon))
  let gForest := takeSearch (stepEffect gLib0 Effect.triggerSearchForest)
  onBattlefield gLib "Search Changeling" &&
    !inLibrary gLib caster "Search Changeling" &&
    onBattlefield gHand "Search Changeling" &&
    !inHand gHand caster "Search Changeling" &&
    !onBattlefield gForest "Search Changeling" &&
    inLibrary gForest caster "Search Changeling"

end Mtg.Engine.SearchLibraryTests

/-! ## Consolidated from `MayCast.lean` -/

/-!
# Unified `StackOp.mayCastOrPlay` triggers

Graveyard casts, hand casts limited by legendary Wizards, hand casts limited
by last-known damage, and the impulse cast after revealing until an instant or
sorcery card from the damaged player's library.
-/

namespace Mtg.Engine.MayCastTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def victim : PlayerId := ⟨1⟩

def wizard : CardDef := {
  name := "Test Wizard"
  types := #[.creature]
  supertypes := #[.legendary]
  subtypes := #[.human, .wizard]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def costly : CardDef := {
  name := "Costly Sorcery"
  manaCost := ManaCost.ofGeneric 4
  types := #[.sorcery]
}

def bauble : CardDef := {
  name := "Test Bauble"
  types := #[.artifact]
}

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

def namedId (g : Game) (ids : Array ObjectId) (name : String) : Option ObjectId :=
  ids.find? (fun id => (g.findObject? id).any (·.name == name))

def permanentId (g : Game) (name : String) : Option ObjectId :=
  match g.battlefield.find? (fun o => o.name == name) with
  | some o => some o.id
  | none => none

def inList (g : Game) (ids : Array ObjectId) (name : String) : Bool :=
  (namedId g ids name).isSome

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def onStack (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .stack)

def onBattlefield (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .battlefield)

def withRed (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .red) n

/- One legendary Wizard makes the hand limit 2. Shock is offered; a
mana value 4 sorcery is not. Declining leaves both in hand. -/
#guard
  let g := putInHand (putInHand (addPermanent afterDraw wizard caster caster) shock caster)
    costly caster
  let src := permanentId g "Test Wizard"
  let g := g.applyTriggeredAbility caster .onYourBeginCombatCastInstantSorceryFromHand src
  let shockId := namedId g (g.player caster).hand "Shock"
  let offered :=
    match shockId, g.pending with
    | some id, .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
      eligible.contains id &&
        !eligible.any (fun i => (g.object! i).name == "Costly Sorcery")
    | _, _ => false
  let logged := g.log.any (fun s => mentions s "mana value 2 or less")
  let g := mustApply g caster .decline
  offered && logged && inList g (g.player caster).hand "Shock" &&
    inList g (g.player caster).hand "Costly Sorcery" && !onStack g "Shock"

/- Accepting casts Shock from hand without paying and leaves the sorcery. -/
#guard
  let g := putInHand (putInHand (addPermanent afterDraw wizard caster caster) shock caster)
    costly caster
  let src := permanentId g "Test Wizard"
  let g := g.applyTriggeredAbility caster .onYourBeginCombatCastInstantSorceryFromHand src
  match namedId g (g.player caster).hand "Shock" with
  | none => false
  | some shockId =>
    let g := mustApply g caster (.choosePermanents #[shockId])
    onStack g "Shock" && inList g (g.player caster).hand "Costly Sorcery" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)

/- Last-known damage 1 offers Shock and not a mana value 4 sorcery. -/
#guard
  let g := putInHand (putInHand afterDraw shock caster) costly caster
  let g := g.applyTriggeredAbility caster .onEquippedCombatDamageCastInstantSorcery
    none (lastKnownPower := some 1)
  match namedId g (g.player caster).hand "Shock", g.pending with
  | some id, .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
    eligible.contains id &&
      !eligible.any (fun i => (g.object! i).name == "Costly Sorcery") &&
      g.log.any (fun s => mentions s "mana value 1 or less")
  | _, _ => false

/- A graveyard creature is not offered. Declining leaves the instant there. -/
#guard
  let g := putInGraveyard (putInGraveyard afterDraw shock caster) grizzlyBears caster
  let g := g.applyTriggeredAbility caster .onAttackCastFromGyArtifactInstantSorcery none
  match namedId g (g.player caster).graveyard "Shock" with
  | none => false
  | some shockId =>
    let offered :=
      match g.pending with
      | .resolutionChoice _ (.castDuringResolution { eligible := ids, filter := .fromGraveyardArtifactInstantOrSorcery, .. }) =>
        ids.contains shockId &&
          !ids.any (fun i => (g.object! i).name == "Grizzly Bears")
      | _ => false
    let g := mustApply g caster .decline
    offered && inList g (g.player caster).graveyard "Shock" && g.stack.isEmpty

/- Paying for that instant exiles it instead of putting it in the graveyard. -/
#guard
  let g := putInGraveyard afterDraw shock caster
  let g := withRed g caster 1
  let g := g.applyTriggeredAbility caster .onAttackCastFromGyArtifactInstantSorcery none
  match namedId g (g.player caster).graveyard "Shock" with
  | none => false
  | some shockId =>
    let g := mustApply g caster (.cast shockId)
    let g := mustApply g caster (.target (.player victim))
    let g := passBoth (mustApply g caster .pay)
    inExile g "Shock" && !inList g (g.player caster).graveyard "Shock" &&
      (g.player victim).life == 18

/- An artifact cast from the graveyard enters the battlefield. -/
#guard
  let g := putInGraveyard afterDraw bauble caster
  let g := g.applyTriggeredAbility caster .onAttackCastFromGyArtifactInstantSorcery none
  match namedId g (g.player caster).graveyard "Test Bauble" with
  | none => false
  | some id =>
    let g := passBoth (mustApply g caster (.cast id))
    onBattlefield g "Test Bauble" && !inExile g "Test Bauble"

/- Declining the impulse returns every exiled card. Accepting casts the
instant and bottoms only the cards that were not cast. -/
#guard
  let g := addPermanent (putOnLibrary (putOnLibrary afterDraw lightningBolt victim) mountain victim)
    wizard caster caster
  let g := g.noteCombatDamageTo victim (g.snapshot (g.object! (permanentId g "Test Wizard").get!))
  let g := g.applyTriggeredAbility caster .onCombatDamageImpulseInstantSorcery none
  let offered :=
    match g.pending with
    | .resolutionChoice p (.castDuringResolution { cleanup := .bottomExiledRandom v _, .. }) =>
      p == caster && v == victim
    | _ => false
  let g := mustApply g caster .decline
  offered &&
    inList g (g.player victim).library "Lightning Bolt" &&
    inList g (g.player victim).library "Mountain" &&
    !inExile g "Lightning Bolt" && !inExile g "Mountain" &&
    !onStack g "Lightning Bolt" &&
    g.log.any (fun s => mentions s "face up")

#guard
  let g := addPermanent (putOnLibrary (putOnLibrary afterDraw lightningBolt victim) mountain victim)
    wizard caster caster
  let g := g.noteCombatDamageTo victim (g.snapshot (g.object! (permanentId g "Test Wizard").get!))
  let g := g.applyTriggeredAbility caster .onCombatDamageImpulseInstantSorcery none
  let g := mustApply g caster .accept
  let midProposalOk :=
    onStack g "Lightning Bolt" &&
      g.log.any (fun s => mentions s "as the ability resolves") &&
      inExile g "Mountain" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)
  let g := mustApply g caster (.target (.player victim))
  midProposalOk &&
    onStack g "Lightning Bolt" &&
    (g.object! (g.player victim).library[0]!).name == "Mountain" &&
    !inExile g "Mountain" &&
    g.pending == .none

end Mtg.Engine.MayCastTests
