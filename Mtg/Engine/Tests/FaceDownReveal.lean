import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Face-Down Reveal Rules (CR 708.9) & Merged Face-Down Status (CR 731.2e–f)

End-to-end gameplay tests verifying all four sentences of **CR 708.9** plus
companion **CR 731.2e–f** merged-component face-down tracking:

1. **Clause 1 — Face-down permanents moving from the battlefield to any other zone**:
   - Morph (*Akroma, Angel of Fury*) dies to graveyard (destroy / lethal damage / sacrifice)
   - Disguise (*Arno Dorian*) exiled face up (*Swords to Plowshares*)
   - Manifest (including a manifested Instant *Lightning Bolt*) bounced to hand (*Unsummon*)
   - Cloak tucked to library
   - Face-down Forest (*Yedora, Grave Gardener*) sacrificed / destroyed
   - Permanent turned face down on the battlefield (`PermanentEvent.turnedFaceDown`) leaving play,
     including face-down **tokens** (e.g. a turned-face-down Treasure token, Bear token, or a
     face-down 2/2 token created by a resolving copy of a face-down spell, CR 111.1 / 111.6 / 707.10f)
   - Face-down permanent exiled **face down** (`faceDown? := some true`): revealed as it moves
     while remaining face down in exile
   - Destination-changing replacements (*Rest in Peace* → exile) still reveal;
     departure-preventing replacements (regeneration shield) do **not** reveal
   - Owner vs. controller: stolen face-down permanent leaving play is revealed by its **owner**,
     not its controller
   - CR 603.10a look-back non-interference: a face-down green creature with a printed dies
     trigger neither triggers its own dies trigger nor triggers a green-creature dies watcher
   - CR 608.2c `StepOutcome` non-interference: administrative CR 708.9 reveals do not pollute
     `StepOutcome.{objects, players, succeeded}`
   - Negative guards: turning face up first (CR 708.8) then leaving does **not** emit a CR 708.9
     reveal; phasing out on the battlefield does **not** reveal; mass removal (*Wrath of God*)
     reveals each owner's face-down permanents independently
2. **Clause 1 & CR 731.2e–f — Merged permanents (Mutate) with face-down components**:
   - Mutating a face-up creature (*Gemrazer*) **over** a face-down creature: becomes face up
     without firing `"turned face up"` triggers (CR 731.2e), masks the face-down under-component's
     abilities (CR 708.2a), and on leaving the battlefield reveals **only** the face-down
     under-component (not the face-up top card)
   - Mutating a face-up creature **under** a face-down creature: stays face down (CR 731.2e) and
     on leaving reveals **only** the face-down top card (not the face-up under-component)
   - Copy of a mutating creature spell (token top, CR 707.10f / 731.2d) merged **over** a
     face-down card: while top is face up, only the face-down under-card is revealed; once turned
     face down (CR 731.2f), **both** the face-down token top and under-card are revealed
   - Face-up creature mutated **over** a turned-face-down token (CR 731.2e): on leaving, the
     face-down **token** under-component is revealed while the face-up top card is not
   - Turning a merged permanent face down (`PermanentEvent.turnedFaceDown`, CR 731.2f): both top
     and under components become face down and both are revealed on leaving play
   - Turning a face-down merged permanent face up (`PermanentEvent.turnedFaceUp`, CR 731.2f): all
     components turn face up and leaving play afterwards emits no CR 708.9 reveal
3. **Clause 2 — Face-down spells moving from the stack**:
   - Morph / Disguise spell resolving from `.stack` → `.battlefield`: **no** CR 708.9 reveal
   - Countered to graveyard (*Counterspell*): owner reveals
   - Countered to hand (*Remand*): owner reveals
   - Exiled from stack (*Summary Dismissal*): owner reveals
   - Put into library from stack: owner reveals
   - Copy of a face-down spell on the stack (`isCopy = true`) countered / exiled: **no** CR 708.9 reveal
   - Face-up spell countered: **no** CR 708.9 reveal
4. **Clause 3 — Player leaves the game (3-player FFA & CR 800.4a)**:
   - Leaving player's face-down permanents (phased-in, phased-out, and opponent-controlled),
     face-down merged components, and face-down spells on the stack are revealed with
     `owner = leavingPlayer`, while surviving players' face-down objects remain unrevealed
   - CR 603.10a look-back on departure still sees the leaving permanent as a face-down 2/2
   - Opponent-owned face-down permanent controlled by leaving player: reverting control to its
     owner emits **no** reveal; exiling under CR 800.4a reveals it under its **owner**
   - Mid-proposal concession + CR 734.1 reversal preserves the leaving player's CR 708.9 reveal
5. **Clause 4 — End of game (all game-end paths) & Replay Determinism**:
   - 2-player concession: conceding player reveals on leave, surviving winner reveals at game end,
     with zero duplicate reveals
   - Alternate win condition (`PlayerOp.winGame`) & empty-library win (*Laboratory Maniac*):
     reveals both players' face-down permanents (including phased-out), face-down merged
     components, and face-down spells
   - Simultaneous draw (`decideGameIfFinished` `.draw`): both players reveal cleanly
   - Non-play zone exclusions: face-down non-foretold exiled cards and command-zone Schemes are
     **not** revealed by CR 708.9, while Foretold cards still reveal via CR 702.143f
   - Two-Headed Giant (CR 810.8): losing team reveals per owner on leave, winning team reveals
     per owner at game end
   - `Game.replayEvents g.events == g` determinism verified across all key scenarios
-/

namespace Mtg.Engine.Tests.FaceDownReveal

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fdrEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def fdrPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:20] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

private def fdrAddPerm (g : Game) (c : CardDef) (owner ctrl : PlayerId)
    (faceDown : Bool := false) (manifested : Bool := false)
    (faceDownWard : Bool := false) (faceDownForest : Bool := false)
    (phasedOut : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject c owner .battlefield (some ctrl)
    (status := {
      summoningSick := false
      faceDown := faceDown
      manifested := manifested
      faceDownWard := faceDownWard
      faceDownForest := faceDownForest
      phasedOut := phasedOut
    })
  (g1, obj.id)

private def fdrPassUntilPending (g : Game) (maxSteps : Nat := 12) : Game := Id.run do
  let mut cur := g
  for _ in [0:maxSteps] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

private def cr7089RevealsSince (g : Game) (sinceIdx : Nat) : Array (PlayerId × Array ObjectId) :=
  (g.events.extract sinceIdx g.events.size).filterMap fun e =>
    match e.change, e.cause? with
    | .rules (.player (.revealed p ids)), some (.gameRule .faceDownReveal) => some (p, ids)
    | _, _ => none

private def hasCr7089RevealFor (g : Game) (sinceIdx : Nat) (p : PlayerId) (id : ObjectId) : Bool :=
  (cr7089RevealsSince g sinceIdx).any fun (q, ids) => q == p && ids.contains id

private def hasCr7089Log (g : Game) (sinceIdx : Nat) (needle : String) : Bool :=
  (g.events.extract sinceIdx g.events.size).any fun e =>
    match e.change with
    | .engine (.logMsg msg) =>
      (msg.splitOn "(CR 708.9)").length > 1 && (msg.splitOn needle).length > 1
    | _ => false

private def fdrGreenDiesCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Verdant Secret",
    "{2}{G}",
    "Creature — Elf",
    "3/3",
    "When this creature dies, draw a card."
  ])

private def fdrGreenDiesWatcher : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Emerald Sentinel",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "Whenever a green creature dies, you gain 5 life."
  ])

private def fdrTurnedFaceUpWatcher : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Unmasking Watcher",
    "{2}{U}",
    "Creature — Wizard",
    "2/2",
    "Whenever a permanent you control is turned face up, you gain 4 life."
  ])

private def fdrGreenLtbWatcher : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Emerald Observer",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "Whenever a green creature leaves the battlefield, you gain 5 life."
  ])

private def fdrWinSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Instant Victory",
    "{U}",
    "Instant",
    "You win the game."
  ])

private def fdrExileAndGainSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Banish and Reward",
    "{W}",
    "Instant",
    "Exile target creature. If you do, you gain 3 life."
  ])

/-! ### 1. Clause 1: Face-Down Permanents Leaving the Battlefield -/

#guard
  -- 1a. Morph (Akroma), Disguise (Arno Dorian), Manifested Instant (Lightning Bolt),
  --     Cloaked creature, Yedora face-down Forest, and turned-face-down creature leaving play
  --     to graveyard / exile / hand / library / face-down exile all emit CR 708.9 reveals
  --     attributed to their owners with unmasked card names.
  let g0 := fdrEveryColor fdrMain ⟨0⟩ 6
  let g0 := fdrEveryColor g0 ⟨1⟩ 6
  -- Morph dies via Lightning Bolt (graveyard)
  let (gM, akId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let gM := addToHand gM lightningBolt ⟨0⟩
  let bolt := handCardNamed gM ⟨0⟩ "Lightning Bolt"
  let evM := gM.events.size
  let gMDone := fdrPassAll (mustApply (mustApply (mustApply gM ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.permanent akId))) ⟨0⟩ .pay)
  let akGyId := gMDone.followMoved akId
  let morphOk :=
    (gMDone.object! akGyId).zone == .graveyard ⟨0⟩ &&
    hasCr7089RevealFor gMDone evM ⟨0⟩ akGyId &&
    hasCr7089Log gMDone evM "Akroma, Angel of Fury" &&
    Game.replayEvents gMDone.events == gMDone
  -- Disguise exiled via Swords to Plowshares (note ward {2} paid from mana pool)
  let (gD, arnoId) := fdrAddPerm g0 arnoDorian ⟨1⟩ ⟨1⟩ (faceDown := true) (faceDownWard := true)
  let gD := addToHand gD swordsToPlowshares ⟨0⟩
  let stp := handCardNamed gD ⟨0⟩ "Swords to Plowshares"
  let evD := gD.events.size
  let gDCast := mustApply (mustApply (mustApply gD ⟨0⟩ (.cast stp.id))
    ⟨0⟩ (.target (.permanent arnoId))) ⟨0⟩ .pay
  let gDRes := fdrPassUntilPending gDCast 10
  let gDRes := if gDRes.pending != .none then mustApply gDRes ⟨0⟩ .payGeneric else gDRes
  let gDDone := fdrPassAll gDRes
  let arnoExId := gDDone.followMoved arnoId
  let disguiseOk :=
    (gDDone.object! arnoExId).zone == .exile &&
    hasCr7089RevealFor gDDone evD ⟨1⟩ arnoExId &&
    hasCr7089Log gDDone evD "Arno Dorian" &&
    Game.replayEvents gDDone.events == gDDone
  -- Manifested Instant (Lightning Bolt) bounced to hand via Unsummon
  let (gB, manBoltId) := fdrAddPerm g0 lightningBolt ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let gB := addToHand gB unsummon ⟨0⟩
  let uns := handCardNamed gB ⟨0⟩ "Unsummon"
  let evB := gB.events.size
  let gBDone := fdrPassAll (mustApply (mustApply (mustApply gB ⟨0⟩ (.cast uns.id))
    ⟨0⟩ (.target (.permanent manBoltId))) ⟨0⟩ .pay)
  let manHandId := gBDone.followMoved manBoltId
  let manifestBounceOk :=
    (gBDone.object! manHandId).zone == .hand ⟨0⟩ &&
    hasCr7089RevealFor gBDone evB ⟨0⟩ manHandId &&
    hasCr7089Log gBDone evB "Lightning Bolt" &&
    Game.replayEvents gBDone.events == gBDone
  -- Cloaked creature tucked to library
  let (gC, clkId) := fdrAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩
    (faceDown := true) (manifested := true) (faceDownWard := true)
  let evC := gC.events.size
  let (gCDone, clkLibId) := gC.move clkId (.library ⟨0⟩) none (libraryPosition := some .bottom)
  let cloakTuckOk :=
    (gCDone.object! clkLibId).zone == .library ⟨0⟩ &&
    hasCr7089RevealFor gCDone evC ⟨0⟩ clkLibId &&
    hasCr7089Log gCDone evC "Grizzly Bears" &&
    Game.replayEvents gCDone.events == gCDone
  -- Yedora face-down Forest leaving play
  let (gY, yedId) := fdrAddPerm g0 llanowarElves ⟨0⟩ ⟨0⟩
    (faceDown := true) (faceDownForest := true)
  let evY := gY.events.size
  let (gYDone, yedGyId) := gY.move yedId (.graveyard ⟨0⟩) none (verb := some .sacrifice)
  let yedoraOk :=
    (gYDone.object! yedGyId).zone == .graveyard ⟨0⟩ &&
    hasCr7089RevealFor gYDone evY ⟨0⟩ yedGyId &&
    hasCr7089Log gYDone evY "Llanowar Elves"
  -- Face-down permanent exiled FACE DOWN: revealed as it moves, remains faceDown in exile!
  let (gExFd, fdId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let evExFd := gExFd.events.size
  let (gExFdDone, exId) := gExFd.move fdId .exile none (faceDown? := some true)
  let exileFaceDownOk :=
    (gExFdDone.object! exId).zone == .exile &&
    (gExFdDone.object! exId).status.faceDown &&
    hasCr7089RevealFor gExFdDone evExFd ⟨0⟩ exId &&
    hasCr7089Log gExFdDone evExFd "Akroma, Angel of Fury" &&
    Game.replayEvents gExFdDone.events == gExFdDone
  -- Permanent turned face down on battlefield then leaving play
  let (gTd0, tdId) := fdrAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let gTd1 := gTd0.record (GameEvent.turnedFaceDown gTd0.turnNumber
    (gTd0.snapshot (gTd0.object! tdId)) (cause := .gameRule .continuousEffect))
  let evTd := gTd1.events.size
  let (gTdDone, tdGyId) := gTd1.move tdId (.graveyard ⟨0⟩) none
  let turnedFaceDownOk :=
    hasCr7089RevealFor gTdDone evTd ⟨0⟩ tdGyId &&
    hasCr7089Log gTdDone evTd "Grizzly Bears"
  morphOk && disguiseOk && manifestBounceOk && cloakTuckOk && yedoraOk &&
    exileFaceDownOk && turnedFaceDownOk

#guard
  -- 1b. Replacements (Rest in Peace still reveals; regeneration prevents leave -> no reveal),
  --     owner vs. controller attribution, CR 603.10a look-back LTB non-interference,
  --     StepOutcome non-interference, turned-face-up-first negative guard, phasing non-reveal,
  --     and Wrath of God simultaneous multi-owner reveal.
  let g0 := fdrEveryColor fdrMain ⟨0⟩ 10
  -- Rest in Peace redirects graveyard -> exile, still reveals!
  let (gRip, ripId) := fdrAddPerm g0 restInPeace ⟨0⟩ ⟨0⟩
  let (gRip, fdRipId) := fdrAddPerm gRip akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let _ := ripId
  let evRip := gRip.events.size
  let (gRipDone, ripExId) := gRip.move fdRipId (.graveyard ⟨0⟩) none (verb := some .destroy)
  let ripOk :=
    (gRipDone.object! ripExId).zone == .exile &&
    hasCr7089RevealFor gRipDone evRip ⟨0⟩ ripExId &&
    hasCr7089Log gRipDone evRip "Akroma, Angel of Fury"
  -- Regeneration prevents leaving the battlefield -> stays on battlefield, NO CR 708.9 reveal!
  let (gReg, regId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let gReg := gReg.record (GameEvent.regenerationShieldAdded gReg.turnNumber
    (gReg.snapshot (gReg.object! regId)) (cause := .gameRule .continuousEffect))
  let evReg := gReg.events.size
  let gRegDone := gReg.destroyPermanent (gReg.object! regId)
  let regenOk :=
    (gRegDone.findObject? regId).any (fun o => o.isOnBattlefield && o.status.faceDown) &&
    (cr7089RevealsSince gRegDone evReg).isEmpty
  -- Stolen face-down permanent (owned by P0, controlled by P1): owner P0 reveals, NOT P1!
  let (gStolen, stId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨1⟩ (faceDown := true)
  let evSt := gStolen.events.size
  let (gStDone, stGyId) := gStolen.move stId (.graveyard ⟨0⟩) none (verb := some .sacrifice)
  let stolenOk :=
    hasCr7089RevealFor gStDone evSt ⟨0⟩ stGyId &&
    !hasCr7089RevealFor gStDone evSt ⟨1⟩ stGyId
  -- CR 603.10a look-back: face-down Verdant Secret (green, "When this creature dies, draw a card")
  -- dying beside Emerald Sentinel ("Whenever a green creature dies, gain 5 life") fires NEITHER
  -- trigger (still a colorless textless 2/2 when it leaves!) AND emits CR 708.9 reveal!
  let (gLki, _) := fdrAddPerm g0 fdrGreenDiesWatcher ⟨0⟩ ⟨0⟩
  let (gLki, vsId) := fdrAddPerm gLki fdrGreenDiesCard ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let gLki := addToHand gLki lightningBolt ⟨0⟩
  let bolt := handCardNamed gLki ⟨0⟩ "Lightning Bolt"
  let handBefore := (gLki.player ⟨0⟩).hand.size
  let lifeBefore := (gLki.player ⟨0⟩).life
  let evLki := gLki.events.size
  let gLkiDone := fdrPassAll (mustApply (mustApply (mustApply gLki ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.permanent vsId))) ⟨0⟩ .pay)
  let vsGyId := gLkiDone.followMoved vsId
  let lkiOk :=
    (gLkiDone.object! vsGyId).zone == .graveyard ⟨0⟩ &&
    (gLkiDone.player ⟨0⟩).hand.size == handBefore - 1 &&
    (gLkiDone.player ⟨0⟩).life == lifeBefore &&
    hasCr7089RevealFor gLkiDone evLki ⟨0⟩ vsGyId &&
    hasCr7089Log gLkiDone evLki "Verdant Secret"
  -- StepOutcome non-interference: "Exile target creature. If you do, you gain 3 life."
  let (gSo, soFdId) := fdrAddPerm g0 akromaAngelOfFury ⟨1⟩ ⟨1⟩ (faceDown := true)
  let gSo := addToHand gSo fdrExileAndGainSpell ⟨0⟩
  let exSpell := handCardNamed gSo ⟨0⟩ "Banish and Reward"
  let evSo := gSo.events.size
  let gSoDone := fdrPassAll (mustApply (mustApply (mustApply gSo ⟨0⟩ (.cast exSpell.id))
    ⟨0⟩ (.target (.permanent soFdId))) ⟨0⟩ .pay)
  let soExId := gSoDone.followMoved soFdId
  let stepOutcomeOk :=
    (gSoDone.player ⟨0⟩).life == (gSo.player ⟨0⟩).life + 3 &&
    hasCr7089RevealFor gSoDone evSo ⟨1⟩ soExId
  -- Turned face up first (CR 708.8), then destroyed -> NO CR 708.9 reveal!
  let (gFu, fuId) := fdrAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let gFu1 := gFu.turnPermanentFaceUp ⟨0⟩ fuId
  let evFu := gFu1.events.size
  let (gFuDone, _) := gFu1.move fuId (.graveyard ⟨0⟩) none (verb := some .destroy)
  let turnedUpFirstOk :=
    (cr7089RevealsSince gFuDone evFu).isEmpty
  -- Phasing out on the battlefield does NOT leave the battlefield -> NO CR 708.9 reveal!
  let (gPh, phId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let evPh := gPh.events.size
  let gPhDone := gPh.record (GameEvent.phasedOut gPh.turnNumber
    (gPh.snapshot (gPh.object! phId)) (cause := .gameRule .continuousEffect))
  let phaseOutOk :=
    (gPhDone.object! phId).status.phasedOut &&
    (cr7089RevealsSince gPhDone evPh).isEmpty
  -- Wrath of God simultaneously destroys two P0 face-down creatures and one P1 face-down creature
  let (gW, w0a) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let (gW, w0b) := fdrAddPerm gW grizzlyBears ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let (gW, w1a) := fdrAddPerm gW arnoDorian ⟨1⟩ ⟨1⟩ (faceDown := true) (faceDownWard := true)
  let gW := addToHand gW wrathOfGod ⟨0⟩
  let wrath := handCardNamed gW ⟨0⟩ "Wrath of God"
  let evW := gW.events.size
  let gWDone := fdrPassAll (mustApply (mustApply gW ⟨0⟩ (.cast wrath.id)) ⟨0⟩ .pay)
  let wrathOk :=
    hasCr7089RevealFor gWDone evW ⟨0⟩ (gWDone.followMoved w0a) &&
    hasCr7089RevealFor gWDone evW ⟨0⟩ (gWDone.followMoved w0b) &&
    hasCr7089RevealFor gWDone evW ⟨1⟩ (gWDone.followMoved w1a) &&
    Game.replayEvents gWDone.events == gWDone
  ripOk && regenOk && stolenOk && lkiOk && stepOutcomeOk &&
    turnedUpFirstOk && phaseOutOk && wrathOk

#guard
  -- 1c. Face-down tokens (CR 111.1 / 111.6 / 708.9):
  --     - Turned-face-down Treasure token moving to graveyard -> reveals "Treasure"
  --     - Turned-face-down Bear token exiled -> reveals "Bear"
  --     - Face-down 2/2 token created by resolving a copy of a face-down Morph spell
  --       (CR 707.10f) destroyed -> reveals "a face-down token"
  let g0 := fdrEveryColor fdrMain ⟨0⟩ 10
  let treasureDef := Game.treasureToken
  let bearDef := Game.bearToken
  let (gTr, trId) := fdrAddPerm g0 treasureDef ⟨0⟩ ⟨0⟩
  let gTrFd := gTr.record (GameEvent.turnedFaceDown gTr.turnNumber
    (gTr.snapshot (gTr.object! trId)) (cause := .gameRule .continuousEffect))
  let evTr := gTrFd.events.size
  let (gTrGy, trGyId) := gTrFd.move trId (.graveyard ⟨0⟩) none (verb := some .sacrifice)
  let treasureLeaveOk :=
    (gTrFd.object! trId).printed.isToken &&
    (gTrFd.object! trId).status.faceDown &&
    hasCr7089RevealFor gTrGy evTr ⟨0⟩ trGyId &&
    hasCr7089Log gTrGy evTr "Treasure" &&
    Game.replayEvents gTrGy.events == gTrGy
  -- Turned-face-down Bear token exiled
  let (gBr, brId) := fdrAddPerm g0 bearDef ⟨0⟩ ⟨0⟩
  let gBrFd := gBr.record (GameEvent.turnedFaceDown gBr.turnNumber
    (gBr.snapshot (gBr.object! brId)) (cause := .gameRule .continuousEffect))
  let evBr := gBrFd.events.size
  let (gBrEx, brExId) := gBrFd.move brId .exile none (verb := some .exile)
  let bearLeaveOk :=
    hasCr7089RevealFor gBrEx evBr ⟨0⟩ brExId &&
    hasCr7089Log gBrEx evBr "Bear" &&
    Game.replayEvents gBrEx.events == gBrEx
  -- Copy of face-down Morph spell resolving onto battlefield as a face-down 2/2 token
  -- (CR 707.10f), then destroyed -> reveals as a face-down token under CR 708.9
  let gCp0 := addToHand (addToHand g0 akromaAngelOfFury ⟨0⟩) choreographedSparks ⟨0⟩
  let akC := handCardNamed gCp0 ⟨0⟩ "Akroma, Angel of Fury"
  let spC := handCardNamed gCp0 ⟨0⟩ "Choreographed Sparks"
  let gCp1 := mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast akC.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let akStackId := gCp1.stack.back!.objectId
  let gCp2 := mustApply (mustApply (mustApply (mustApply gCp1 ⟨0⟩ (.cast spC.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.card akStackId))) ⟨0⟩ .pay
  let gCpRes := fdrPassAll gCp2
  let fdTok? := gCpRes.battlefield.find? (fun o => o.printed.isToken && o.status.faceDown)
  let spellCopyTokOk :=
    match fdTok? with
    | none => false
    | some tok =>
      let evTok := gCpRes.events.size
      let gTokDead := gCpRes.destroyPermanent tok
      let tokGyId := gTokDead.followMoved tok.id
      hasCr7089RevealFor gTokDead evTok ⟨0⟩ tokGyId &&
      hasCr7089Log gTokDead evTok "a face-down token" &&
      Game.replayEvents gTokDead.events == gTokDead
  treasureLeaveOk && bearLeaveOk && spellCopyTokOk

/-! ### 2. Clause 1 & CR 731.2e–f: Merged Permanents (Mutate) with Face-Down Components -/

#guard
  -- 2a. Mutate Gemrazer OVER a face-down manifested Verdant Secret (CR 731.2e):
  --     - Merged permanent becomes face up without firing "turned face up" triggers
  --     - Face-down under-component contributes no printed abilities
  --     - No reveal while still on the battlefield
  --     - When destroyed, ONLY the face-down under-component (Verdant Secret) is revealed,
  --       NOT the face-up top card (Gemrazer)!
  let g0 := fdrEveryColor fdrMain ⟨0⟩ 10
  let (g0, _) := fdrAddPerm g0 fdrTurnedFaceUpWatcher ⟨0⟩ ⟨0⟩
  let (g0, fdId) := fdrAddPerm g0 fdrGreenDiesCard ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let g0 := addToHand g0 gemrazer ⟨0⟩
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let lifeBefore := (g0.player ⟨0⟩).life
  let evPreMerge := g0.events.size
  let gCast := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent fdId))) ⟨0⟩ .pay
  let gChoice := passBoth gCast
  -- Choose mode 0: put Gemrazer ON TOP of the face-down permanent
  let gMerged := fdrPassAll (mustApply gChoice ⟨0⟩ (.chooseMode 0))
  let mergedPerm := gMerged.object! fdId
  let mergeOverOk :=
    !mergedPerm.status.faceDown &&
    gMerged.name mergedPerm == "Gemrazer" &&
    mergedPerm.mergedUnder.size == 1 &&
    mergedPerm.mergedUnder[0]!.faceDown &&
    -- CR 731.2e: becoming face up via merge does NOT trigger "turned face up" watcher
    (gMerged.player ⟨0⟩).life == lifeBefore &&
    -- CR 708.2a / 731.2e: face-down under-component contributes no printed dies trigger
    (gMerged.triggeredAbilities mergedPerm).all (fun t =>
      match t.pattern with | .zoneChange .. => false | _ => true) &&
    -- Still on battlefield -> no CR 708.9 reveal yet
    (cr7089RevealsSince gMerged evPreMerge).isEmpty
  -- Now destroy the merged permanent (Gemrazer is 4/4, move to graveyard via destroy)
  let evKill := gMerged.events.size
  let gKilled := gMerged.destroyPermanent (gMerged.object! fdId)
  let topGyId := gKilled.followMoved fdId
  let underGyId :=
    (((gKilled.player ⟨0⟩).graveyard.filterMap gKilled.findObject?).find?
      (fun o => o.printed.name == "Verdant Secret") |>.map (·.id)).getD ⟨0⟩
  let killOverOk :=
    (gKilled.object! topGyId).zone == .graveyard ⟨0⟩ &&
    underGyId != ⟨0⟩ &&
    !hasCr7089RevealFor gKilled evKill ⟨0⟩ topGyId &&
    hasCr7089RevealFor gKilled evKill ⟨0⟩ underGyId &&
    hasCr7089Log gKilled evKill "Verdant Secret" &&
    !hasCr7089Log gKilled evKill "Gemrazer" &&
    Game.replayEvents gKilled.events == gKilled
  mergeOverOk && killOverOk

#guard
  -- 2b. Mutate Gemrazer UNDER a face-down Akroma (CR 731.2e):
  --     - Merged permanent stays face down (topmost component is face down)
  --     - When destroyed, ONLY the face-down top card (Akroma) is revealed,
  --       NOT the face-up under-component (Gemrazer)!
  let g0 := fdrEveryColor fdrMain ⟨0⟩ 10
  let (g0, fdId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let g0 := addToHand g0 gemrazer ⟨0⟩
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let gCast := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gem.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent fdId))) ⟨0⟩ .pay
  let gChoice := passBoth gCast
  -- Choose mode 1: put Gemrazer UNDER the face-down permanent
  let gMerged := fdrPassAll (mustApply gChoice ⟨0⟩ (.chooseMode 1))
  let mergedPerm := gMerged.object! fdId
  let mergeUnderOk :=
    mergedPerm.status.faceDown &&
    gMerged.name mergedPerm == "" &&
    mergedPerm.mergedUnder.size == 1 &&
    !mergedPerm.mergedUnder[0]!.faceDown
  let evKill := gMerged.events.size
  let gKilled := gMerged.destroyPermanent (gMerged.object! fdId)
  let topGyId := gKilled.followMoved fdId
  let underGyId :=
    (((gKilled.player ⟨0⟩).graveyard.filterMap gKilled.findObject?).find?
      (fun o => o.printed.name == "Gemrazer") |>.map (·.id)).getD ⟨0⟩
  let killUnderOk :=
    hasCr7089RevealFor gKilled evKill ⟨0⟩ topGyId &&
    !hasCr7089RevealFor gKilled evKill ⟨0⟩ underGyId &&
    hasCr7089Log gKilled evKill "Akroma, Angel of Fury" &&
    !hasCr7089Log gKilled evKill "Gemrazer"
  -- 2c. CR 731.2f: Turning a merged permanent face down turns ALL components face down
  --     (both revealed on leaving play); turning it back face up clears ALL components
  --     (neither revealed on leaving play).
  let (gF, baseId) := fdrAddPerm g0 llanowarElves ⟨0⟩ ⟨0⟩
  let gF := addToHand gF gemrazer ⟨0⟩
  let gem2 := handCardNamed gF ⟨0⟩ "Gemrazer"
  let gFCast := mustApply (mustApply (mustApply (mustApply gF ⟨0⟩ (.cast gem2.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent baseId))) ⟨0⟩ .pay
  let gFMerged := fdrPassAll (mustApply (passBoth gFCast) ⟨0⟩ (.chooseMode 0))
  -- Turn the 2-card face-up merged permanent face down (CR 731.2f)
  let gFTd := gFMerged.record (GameEvent.turnedFaceDown gFMerged.turnNumber
    (gFMerged.snapshot (gFMerged.object! baseId)) (cause := .gameRule .continuousEffect))
  let bothFaceDownOk :=
    (gFTd.object! baseId).status.faceDown &&
    (gFTd.object! baseId).mergedUnder.all (·.faceDown)
  -- Kill while both components are face down -> BOTH revealed!
  let evBoth := gFTd.events.size
  let gFBothKilled := gFTd.destroyPermanent (gFTd.object! baseId)
  let bothRevealedOk :=
    hasCr7089RevealFor gFBothKilled evBoth ⟨0⟩ (gFBothKilled.followMoved baseId) &&
    hasCr7089Log gFBothKilled evBoth "Gemrazer" &&
    hasCr7089Log gFBothKilled evBoth "Llanowar Elves" &&
    Game.replayEvents gFBothKilled.events == gFBothKilled
  -- Alternatively, turn the face-down merged permanent face up first (CR 731.2f) -> NEITHER revealed!
  let gFTu := gFTd.turnPermanentFaceUp ⟨0⟩ baseId
  let allFaceUpOk :=
    !(gFTu.object! baseId).status.faceDown &&
    (gFTu.object! baseId).mergedUnder.all (!·.faceDown)
  let evAfterTu := gFTu.events.size
  let gFTuKilled := gFTu.destroyPermanent (gFTu.object! baseId)
  let noneRevealedAfterTuOk :=
    (cr7089RevealsSince gFTuKilled evAfterTu).isEmpty
  -- 2d. Token copy of mutating creature spell merged OVER a face-down creature
  --     (CR 707.10f / 731.2d–f):
  --     - While face up on top, only the face-down under-card (Grizzly Bears) is revealed;
  --     - Once turned face down (CR 731.2f), BOTH the face-down token top (Gemrazer)
  --       and the face-down under-card (Grizzly Bears) are revealed!
  let (gTok, tokFdId) := fdrAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let gTok := addToHand (addToHand gTok gemrazer ⟨0⟩) choreographedSparks ⟨0⟩
  let gemTok := handCardNamed gTok ⟨0⟩ "Gemrazer"
  let sparks := handCardNamed gTok ⟨0⟩ "Choreographed Sparks"
  let gT1 := mustApply (mustApply (mustApply (mustApply gTok ⟨0⟩ (.cast gemTok.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent tokFdId))) ⟨0⟩ .pay
  let gemStackId := gT1.stack[0]!.objectId
  let gT2 := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast sparks.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.card gemStackId))) ⟨0⟩ .pay
  let gTCopyChoice := passBoth (passBoth gT2)
  let gTTokMerged := fdrPassAll (mustApply gTCopyChoice ⟨0⟩ (.chooseMode 0))
  let gTTokMerged :=
    if gTTokMerged.pending != .none then
      fdrPassAll (mustApply gTTokMerged ⟨0⟩ (.chooseMode 1))
    else gTTokMerged
  let evTokKill := gTTokMerged.events.size
  let gTTokKilled := gTTokMerged.destroyPermanent (gTTokMerged.object! tokFdId)
  let tokOverOk :=
    (gTTokMerged.object! tokFdId).printed.isToken &&
    hasCr7089Log gTTokKilled evTokKill "Grizzly Bears" &&
    !hasCr7089Log gTTokKilled evTokKill "Gemrazer"
  -- Turn the token-top merged permanent face down (CR 731.2f) -> BOTH token top & under-card reveal!
  let gTTokFd := gTTokMerged.record (GameEvent.turnedFaceDown gTTokMerged.turnNumber
    (gTTokMerged.snapshot (gTTokMerged.object! tokFdId)) (cause := .gameRule .continuousEffect))
  let evTokFdKill := gTTokFd.events.size
  let gTTokFdKilled := gTTokFd.destroyPermanent (gTTokFd.object! tokFdId)
  let tokTopFdRevealOk :=
    hasCr7089RevealFor gTTokFdKilled evTokFdKill ⟨0⟩ (gTTokFdKilled.followMoved tokFdId) &&
    hasCr7089Log gTTokFdKilled evTokFdKill "Gemrazer" &&
    hasCr7089Log gTTokFdKilled evTokFdKill "Grizzly Bears" &&
    Game.replayEvents gTTokFdKilled.events == gTTokFdKilled
  -- 2e. Face-up Gemrazer mutated OVER a turned-face-down Bear token (CR 731.2e / 708.9):
  --     on leaving play, the face-down token under-component (Bear) IS revealed while
  --     the face-up top card (Gemrazer) is NOT!
  let bearTokDef := Game.bearToken
  let (gUt, utId) := fdrAddPerm g0 bearTokDef ⟨0⟩ ⟨0⟩
  let gUt := gUt.record (GameEvent.turnedFaceDown gUt.turnNumber
    (gUt.snapshot (gUt.object! utId)) (cause := .gameRule .continuousEffect))
  let gUt := addToHand gUt gemrazer ⟨0⟩
  let gemUt := handCardNamed gUt ⟨0⟩ "Gemrazer"
  let gUtCast := mustApply (mustApply (mustApply (mustApply gUt ⟨0⟩ (.cast gemUt.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent utId))) ⟨0⟩ .pay
  let gUtMerged := fdrPassAll (mustApply (passBoth gUtCast) ⟨0⟩ (.chooseMode 0))
  let evUtKill := gUtMerged.events.size
  let gUtKilled := gUtMerged.destroyPermanent (gUtMerged.object! utId)
  let underTokGyId :=
    (((gUtKilled.player ⟨0⟩).graveyard.filterMap gUtKilled.findObject?).find?
      (fun o => o.printed.name == "Bear") |>.map (·.id)).getD ⟨0⟩
  let tokUnderFdRevealOk :=
    !(gUtMerged.object! utId).status.faceDown &&
    (gUtMerged.object! utId).mergedUnder.size == 1 &&
    (gUtMerged.object! utId).mergedUnder[0]!.isToken &&
    (gUtMerged.object! utId).mergedUnder[0]!.faceDown &&
    underTokGyId != ⟨0⟩ &&
    hasCr7089RevealFor gUtKilled evUtKill ⟨0⟩ underTokGyId &&
    !hasCr7089RevealFor gUtKilled evUtKill ⟨0⟩ (gUtKilled.followMoved utId) &&
    hasCr7089Log gUtKilled evUtKill "Bear" &&
    !hasCr7089Log gUtKilled evUtKill "Gemrazer" &&
    Game.replayEvents gUtKilled.events == gUtKilled
  mergeUnderOk && killUnderOk && bothFaceDownOk && bothRevealedOk &&
    allFaceUpOk && noneRevealedAfterTuOk && tokOverOk && tokTopFdRevealOk && tokUnderFdRevealOk

/-! ### 3. Clause 2: Face-Down Spells Moving from the Stack -/

#guard
  -- 3a. Morph/Disguise spell resolving to battlefield -> NO reveal.
  -- 3b. Countered to graveyard (Counterspell) -> owner reveals.
  -- 3c. Countered to hand (Remand) -> owner reveals.
  -- 3d. Exiled from stack (Summary Dismissal) -> owner reveals.
  -- 3e. Put into library from stack -> owner reveals.
  -- 3f. Copy of face-down spell countered/exiled -> NO reveal.
  -- 3g. Face-up spell countered -> NO reveal.
  let g0 := fdrEveryColor fdrMain ⟨0⟩ 10
  let g0 := fdrEveryColor g0 ⟨1⟩ 10
  -- Cast Akroma face down via Morph
  let gCast0 := addToHand g0 akromaAngelOfFury ⟨0⟩
  let akHand := handCardNamed gCast0 ⟨0⟩ "Akroma, Angel of Fury"
  let evCast := gCast0.events.size
  let gOnStack := mustApply (mustApply (mustApply gCast0 ⟨0⟩ (.cast akHand.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let stackSpellId := gOnStack.stack.back!.objectId
  -- (a) Resolve to battlefield -> NO CR 708.9 reveal!
  let gResolved := fdrPassAll gOnStack
  let resolveOk :=
    (gResolved.object! (gResolved.followMoved stackSpellId)).zone == .battlefield &&
    (gResolved.object! (gResolved.followMoved stackSpellId)).status.faceDown &&
    (cr7089RevealsSince gResolved evCast).isEmpty
  -- (b) Countered by P1's Counterspell -> owner P0 reveals!
  let gCtr := addToHand gOnStack counterspell ⟨1⟩
  let gCtr := mustApply gCtr ⟨0⟩ .pass
  let cs := handCardNamed gCtr ⟨1⟩ "Counterspell"
  let evCtr := gCtr.events.size
  let gCtrDone := fdrPassAll (mustApply (mustApply (mustApply gCtr ⟨1⟩ (.cast cs.id))
    ⟨1⟩ (.target (.card stackSpellId))) ⟨1⟩ .pay)
  let ctrGyId := gCtrDone.followMoved stackSpellId
  let counterOk :=
    (gCtrDone.object! ctrGyId).zone == .graveyard ⟨0⟩ &&
    hasCr7089RevealFor gCtrDone evCtr ⟨0⟩ ctrGyId &&
    !hasCr7089RevealFor gCtrDone evCtr ⟨1⟩ ctrGyId &&
    hasCr7089Log gCtrDone evCtr "Akroma, Angel of Fury" &&
    Game.replayEvents gCtrDone.events == gCtrDone
  -- (c) Countered to hand by P1's Remand -> owner P0 reveals!
  let gRem := addToHand gOnStack remand ⟨1⟩
  let gRem := mustApply gRem ⟨0⟩ .pass
  let rem := handCardNamed gRem ⟨1⟩ "Remand"
  let evRem := gRem.events.size
  let gRemDone := fdrPassAll (mustApply (mustApply (mustApply gRem ⟨1⟩ (.cast rem.id))
    ⟨1⟩ (.target (.card stackSpellId))) ⟨1⟩ .pay)
  let remHandId := gRemDone.followMoved stackSpellId
  let remandOk :=
    (gRemDone.object! remHandId).zone == .hand ⟨0⟩ &&
    hasCr7089RevealFor gRemDone evRem ⟨0⟩ remHandId &&
    hasCr7089Log gRemDone evRem "Akroma, Angel of Fury" &&
    Game.replayEvents gRemDone.events == gRemDone
  -- (d) Exiled from stack by P1's Summary Dismissal -> owner P0 reveals!
  let gSd := addToHand gOnStack summaryDismissal ⟨1⟩
  let gSd := mustApply gSd ⟨0⟩ .pass
  let sd := handCardNamed gSd ⟨1⟩ "Summary Dismissal"
  let evSd := gSd.events.size
  let gSdDone := fdrPassAll (mustApply (mustApply gSd ⟨1⟩ (.cast sd.id)) ⟨1⟩ .pay)
  let sdExId := gSdDone.followMoved stackSpellId
  let exileStackOk :=
    (gSdDone.object! sdExId).zone == .exile &&
    hasCr7089RevealFor gSdDone evSd ⟨0⟩ sdExId &&
    hasCr7089Log gSdDone evSd "Akroma, Angel of Fury"
  -- (e) Put into library from stack -> owner P0 reveals!
  let evLib := gOnStack.events.size
  let (gLibDone, libId) := gOnStack.move stackSpellId (.library ⟨0⟩) none (libraryPosition := some .top)
  let tuckStackOk :=
    (gLibDone.object! libId).zone == .library ⟨0⟩ &&
    hasCr7089RevealFor gLibDone evLib ⟨0⟩ libId &&
    hasCr7089Log gLibDone evLib "Akroma, Angel of Fury"
  -- (f) Copy of face-down spell on stack (Choreographed Sparks mode 1) countered -> NO CR 708.9 reveal!
  let gCopy0 := addToHand gOnStack choreographedSparks ⟨0⟩
  let sp := handCardNamed gCopy0 ⟨0⟩ "Choreographed Sparks"
  let gCopy1 := passBoth (mustApply (mustApply (mustApply (mustApply gCopy0 ⟨0⟩ (.cast sp.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.card stackSpellId))) ⟨0⟩ .pay)
  let copyStackId := gCopy1.stack.back!.objectId
  let evCopyMove := gCopy1.events.size
  let (gCopyMoved, _) := gCopy1.move copyStackId (.graveyard ⟨0⟩) none (verb := some .counter)
  let copyNoRevealOk :=
    (gCopy1.object! copyStackId).isCopy &&
    (cr7089RevealsSince gCopyMoved evCopyMove).isEmpty
  -- (g) Face-up spell countered -> NO CR 708.9 reveal!
  let gFu0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) counterspell ⟨1⟩
  let gbHand := handCardNamed gFu0 ⟨0⟩ "Grizzly Bears"
  let gFu1 := mustApply (mustApply (mustApply gFu0 ⟨0⟩ (.cast gbHand.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let fuStackId := gFu1.stack.back!.objectId
  let csFu := handCardNamed gFu1 ⟨1⟩ "Counterspell"
  let evFuCtr := gFu1.events.size
  let gFuDone := fdrPassAll (mustApply (mustApply (mustApply gFu1 ⟨1⟩ (.cast csFu.id))
    ⟨1⟩ (.target (.card fuStackId))) ⟨1⟩ .pay)
  let faceUpNoRevealOk :=
    (cr7089RevealsSince gFuDone evFuCtr).isEmpty
  resolveOk && counterOk && remandOk && exileStackOk && tuckStackOk &&
    copyNoRevealOk && faceUpNoRevealOk

/-! ### 4. Clause 3: Player Leaves the Game (3-Player FFA, CR 800.4a, CR 603.10a, CR 734.1) -/

#guard
  -- 4a. 3-player FFA:
  --     - P0 has a face-down permanent (Grizzly Bears)
  --     - P1 owns:
  --         (i) a phased-in face-down permanent (Akroma)
  --         (ii) a phased-out face-down permanent (Arno Dorian)
  --         (iii) a face-down permanent controlled by P2 (Verdant Secret)
  --         (iv) a face-up-top merged permanent with a face-down under-component (Llanowar Elves)
  --         (v) a face-down spell on the stack (Lightning Bolt)
  --     - P2 has a face-down permanent (Grizzly Bears)
  --     When P1 concedes: ALL 5 of P1's face-down items reveal under P1;
  --     P0's and P2's face-down permanents are NOT revealed yet!
  --     When P2 then concedes: P2 reveals upon leaving, then game ends and P0 reveals at game end!
  let g0 := fdrMain.change (.addPlayer { id := ⟨2⟩, name := "Liliana" })
  let g0 := fdrEveryColor (fdrEveryColor (fdrEveryColor g0 ⟨0⟩ 6) ⟨1⟩ 6) ⟨2⟩ 6
  let (g0, p0Fd) := fdrAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let (g0, _) := fdrAddPerm g0 fdrGreenLtbWatcher ⟨0⟩ ⟨0⟩
  let lifeBeforeP1 := (g0.player ⟨0⟩).life
  let (g0, p1FdIn) := fdrAddPerm g0 akromaAngelOfFury ⟨1⟩ ⟨1⟩ (faceDown := true)
  let (g0, p1FdOut) := fdrAddPerm g0 arnoDorian ⟨1⟩ ⟨1⟩ (faceDown := true) (phasedOut := true)
  let (g0, p1OwnedP2Ctrl) := fdrAddPerm g0 fdrGreenDiesCard ⟨1⟩ ⟨2⟩ (faceDown := true) (manifested := true)
  let (g0, p1MergedId) := fdrAddPerm g0 serraAngel ⟨1⟩ ⟨1⟩
  let g0 := g0.changeObject p1MergedId (.mergedUnder #[
    { card := llanowarElves, owner := ⟨1⟩, isToken := false, isCommander := false, faceDown := true },
    { card := Game.bearToken, owner := ⟨1⟩, isToken := true, isCommander := false, faceDown := true }
  ])
  let (g0, p1TokId) := fdrAddPerm g0 Game.treasureToken ⟨1⟩ ⟨1⟩
  let g0 := g0.record (GameEvent.turnedFaceDown g0.turnNumber
    (g0.snapshot (g0.object! p1TokId)) (cause := .gameRule .continuousEffect))
  let (g0, p1FdSpellObj) := g0.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
    (status := { faceDown := true })
  let p1FdSpell := p1FdSpellObj.id
  let g0 := g0.change (.pushStack { objectId := p1FdSpell, controller := ⟨1⟩, targets := #[] })
  let (g0, p2Fd) := fdrAddPerm g0 grizzlyBears ⟨2⟩ ⟨2⟩ (faceDown := true) (manifested := true)
  let evBeforeP1 := g0.events.size
  let gAfterP1 := mustApply g0 ⟨1⟩ .concede
  let p1LeaveOk :=
    !gAfterP1.over &&
    hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨1⟩ p1FdIn &&
    hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨1⟩ p1FdOut &&
    hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨1⟩ p1OwnedP2Ctrl &&
    hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨1⟩ p1MergedId &&
    hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨1⟩ p1TokId &&
    hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨1⟩ p1FdSpell &&
    hasCr7089Log gAfterP1 evBeforeP1 "Akroma, Angel of Fury" &&
    hasCr7089Log gAfterP1 evBeforeP1 "Arno Dorian" &&
    hasCr7089Log gAfterP1 evBeforeP1 "Verdant Secret" &&
    hasCr7089Log gAfterP1 evBeforeP1 "Llanowar Elves" &&
    hasCr7089Log gAfterP1 evBeforeP1 "Bear" &&
    hasCr7089Log gAfterP1 evBeforeP1 "Treasure" &&
    !hasCr7089Log gAfterP1 evBeforeP1 "Serra Angel" &&
    hasCr7089Log gAfterP1 evBeforeP1 "Lightning Bolt" &&
    !hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨0⟩ p0Fd &&
    !hasCr7089RevealFor gAfterP1 evBeforeP1 ⟨2⟩ p2Fd &&
    -- CR 603.10a look-back on departure: Emerald Observer did NOT trigger on P1's
    -- leaving face-down Verdant Secret (still seen as colorless face-down 2/2).
    gAfterP1.stack.isEmpty &&
    (gAfterP1.player ⟨0⟩).life == lifeBeforeP1 &&
    (cr7089RevealsSince gAfterP1 evBeforeP1).all (fun (q, _) => q == ⟨1⟩) &&
    Game.replayEvents gAfterP1.events == gAfterP1
  -- Now P2 concedes -> P2 reveals on leave, then game ends -> P0 reveals at game end!
  let evBeforeP2 := gAfterP1.events.size
  let gAfterEnd := mustApply gAfterP1 ⟨2⟩ .concede
  let endOk :=
    gAfterEnd.over &&
    hasCr7089RevealFor gAfterEnd evBeforeP2 ⟨2⟩ p2Fd &&
    hasCr7089RevealFor gAfterEnd evBeforeP2 ⟨0⟩ p0Fd &&
    !hasCr7089RevealFor gAfterEnd evBeforeP2 ⟨1⟩ p1FdIn &&
    Game.replayEvents gAfterEnd.events == gAfterEnd
  p1LeaveOk && endOk

#guard
  -- 4b. Leaving player controls an OPPONENT-OWNED face-down permanent:
  --     (i) Stolen via Layer-2 control effect -> reverts to P0 on P1 leave -> NO reveal!
  --     (ii) Entered under P1's control -> exiled under CR 800.4a on P1 leave -> P0 reveals!
  -- 4c. Mid-proposal concession + CR 734.1 reversal preserves P1's CR 708.9 departure reveal!
  let g0 := fdrMain.change (.addPlayer { id := ⟨2⟩, name := "Liliana" })
  let g0 := fdrEveryColor g0 ⟨0⟩ 6
  -- (i) Owned by P0, defaultController P0, stolen by P1 via Layer-2 control effect
  let (gSt, revId) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let gSt := gSt.createEffect (.layered (.objects #[revId]) (.control ⟨1⟩) .indefinite)
  -- (ii) Owned by P0, entered directly under P1's control (defaultController = some ⟨1⟩)
  let (gSt, ex800Id) := fdrAddPerm gSt arnoDorian ⟨0⟩ ⟨1⟩ (faceDown := true)
  let evSt := gSt.events.size
  let gStAfter := mustApply gSt ⟨1⟩ .concede
  let ex800ExiledId := gStAfter.followMoved ex800Id
  let oppCtrlOk :=
    !gStAfter.over &&
    -- (i) reverted to P0, still face down on battlefield, NOT revealed!
    (gStAfter.findObject? revId).any (fun o => o.isOnBattlefield && o.status.faceDown && gStAfter.controlledBy o ⟨0⟩) &&
    !hasCr7089RevealFor gStAfter evSt ⟨0⟩ revId &&
    !hasCr7089RevealFor gStAfter evSt ⟨1⟩ revId &&
    -- (ii) exiled under CR 800.4a -> owner P0 reveals it as it moves to exile!
    (gStAfter.object! ex800ExiledId).zone == .exile &&
    hasCr7089RevealFor gStAfter evSt ⟨0⟩ ex800ExiledId &&
    !hasCr7089RevealFor gStAfter evSt ⟨1⟩ ex800ExiledId &&
    hasCr7089Log gStAfter evSt "Arno Dorian"
  -- (4c) Mid-proposal concession + CR 734.1 reversal preserves P1's CR 708.9 reveal
  let (gProp0, p1PropFd) := fdrAddPerm g0 akromaAngelOfFury ⟨1⟩ ⟨1⟩ (faceDown := true)
  let gProp0 := addToHand gProp0 grizzlyBears ⟨0⟩
  let gb := handCardNamed gProp0 ⟨0⟩ "Grizzly Bears"
  let evProp := gProp0.events.size
  let gProp1 := mustApply gProp0 ⟨0⟩ (.cast gb.id)
  let gProp2 := mustApply gProp1 ⟨1⟩ .concede
  let gPropRev := gProp2.reverseProposedSpell
  let propRevOk :=
    !gPropRev.over &&
    hasCr7089RevealFor gPropRev evProp ⟨1⟩ p1PropFd &&
    Game.replayEvents gPropRev.events == gPropRev
  oppCtrlOk && propRevOk

/-! ### 5. Clause 4: End of Game (Alternate Win, Lab Maniac, Draw, Non-Play Exclusions, 2HG) -/

#guard
  -- 5a. Alternate win condition (`You win the game.`) while both players have face-down
  --     permanents (incl. phased-out), a face-down merged component, and a face-down spell
  --     on the stack -> ALL revealed per owner at game end!
  --     Non-play zone exclusions: face-down Hideaway/non-foretold exiled card & command-zone
  --     Scheme are NOT revealed by CR 708.9; Foretold card still reveals via CR 702.143f!
  let g0 := fdrEveryColor (fdrEveryColor fdrMain ⟨0⟩ 6) ⟨1⟩ 6
  let (g0, p0Perm) := fdrAddPerm g0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let (g0, p0Phased) := fdrAddPerm g0 arnoDorian ⟨0⟩ ⟨0⟩ (faceDown := true) (phasedOut := true)
  let (g0, p1Perm) := fdrAddPerm g0 grizzlyBears ⟨1⟩ ⟨1⟩ (faceDown := true) (manifested := true)
  let (g0, p1Merged) := fdrAddPerm g0 gemrazer ⟨1⟩ ⟨1⟩
  let g0 := g0.changeObject p1Merged (.mergedUnder #[{
    card := llanowarElves, owner := ⟨1⟩, isToken := false, isCommander := false, faceDown := true
  }])
  let (g0, p1StackFdObj) := g0.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
    (status := { faceDown := true })
  let p1StackFd := p1StackFdObj.id
  let g0 := g0.change (.pushStack { objectId := p1StackFd, controller := ⟨1⟩, targets := #[] })
  -- Non-play face-down objects that CR 708.9 must NOT reveal:
  let (g0, exNonForetoldObj) := g0.allocObject fdrGreenDiesCard ⟨0⟩ .exile none
    (status := { faceDown := true })
  let exNonForetold := exNonForetoldObj.id
  let (g0, cmdSchemeObj) := g0.allocObject youAreUnworthyOfMercy ⟨0⟩ .command none
    (status := { faceDown := true })
  let cmdScheme := cmdSchemeObj.id
  -- Foretold card in exile (should reveal via CR 702.143f, NOT CR 708.9):
  let g0 := addToHand g0 hauntingVoyage ⟨0⟩
  let hv := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  let g0 := mustApply g0 ⟨0⟩ (.foretell hv.id)
  let hvExId := ((g0.zoneObjects .exile).find? (fun o => o.printed.name == "Haunting Voyage")
    |>.map (·.id)).getD ⟨0⟩
  -- Cast Instant Victory ("You win the game.")
  let g0 := addToHand g0 fdrWinSpell ⟨0⟩
  let winCard := handCardNamed g0 ⟨0⟩ "Instant Victory"
  let evWin := g0.events.size
  let gWon := fdrPassAll (mustApply (mustApply g0 ⟨0⟩ (.cast winCard.id)) ⟨0⟩ .pay)
  let foretoldRevealed := (gWon.events.extract evWin gWon.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.revealed p ids)), some (.gameRule .gameEnded) =>
      p == ⟨0⟩ && ids.contains hvExId
    | _, _ => false
  let altWinOk :=
    gWon.over &&
    hasCr7089RevealFor gWon evWin ⟨0⟩ p0Perm &&
    hasCr7089RevealFor gWon evWin ⟨0⟩ p0Phased &&
    hasCr7089RevealFor gWon evWin ⟨1⟩ p1Perm &&
    hasCr7089RevealFor gWon evWin ⟨1⟩ p1Merged &&
    hasCr7089RevealFor gWon evWin ⟨1⟩ p1StackFd &&
    -- Excluded non-play face-down cards:
    !hasCr7089RevealFor gWon evWin ⟨0⟩ exNonForetold &&
    !hasCr7089RevealFor gWon evWin ⟨0⟩ cmdScheme &&
    !hasCr7089RevealFor gWon evWin ⟨0⟩ hvExId &&
    -- Foretold still revealed under CR 702.143f:
    foretoldRevealed &&
    Game.replayEvents gWon.events == gWon
  -- 5b. Empty-library win replacement (Laboratory Maniac path in Library.lean)
  let (gLm, _) := fdrAddPerm fdrMain laboratoryManiac ⟨0⟩ ⟨0⟩
  let (gLm, lmFd0) := fdrAddPerm gLm akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let (gLm, lmFd1) := fdrAddPerm gLm arnoDorian ⟨1⟩ ⟨1⟩ (faceDown := true)
  let gLm := { gLm with players := gLm.players.modify 0 (fun pl => { pl with library := #[] }) }
  let evLm := gLm.events.size
  let gLmDone := gLm.draw ⟨0⟩ 1
  let labManiacOk :=
    gLmDone.over &&
    hasCr7089RevealFor gLmDone evLm ⟨0⟩ lmFd0 &&
    hasCr7089RevealFor gLmDone evLm ⟨1⟩ lmFd1
  -- 5c. Simultaneous draw (`decideGameIfFinished` `.draw` path)
  let (gDr, drFd0) := fdrAddPerm fdrMain akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let (gDr, drFd1) := fdrAddPerm gDr arnoDorian ⟨1⟩ ⟨1⟩ (faceDown := true)
  let gDr := gDr.record (GameEvent.life gDr.turnNumber ⟨0⟩ 20 (gained := false)
    (cause := .gameRule .continuousEffect))
  let gDr := gDr.record (GameEvent.life gDr.turnNumber ⟨1⟩ 20 (gained := false)
    (cause := .gameRule .continuousEffect))
  let evDr := gDr.events.size
  let gDrDone := gDr.checkSBA
  let drawOk :=
    gDrDone.over &&
    gDrDone.result == some .draw &&
    hasCr7089RevealFor gDrDone evDr ⟨0⟩ drFd0 &&
    hasCr7089RevealFor gDrDone evDr ⟨1⟩ drFd1 &&
    (cr7089RevealsSince gDrDone evDr).size == 2 &&
    Game.replayEvents gDrDone.events == gDrDone
  -- 5d. Two-Headed Giant (CR 810.8): losing team reveals per owner on leave,
  --     winning team reveals per owner at game end!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let (g2h0, fdA0) := fdrAddPerm g2h0 akromaAngelOfFury ⟨0⟩ ⟨0⟩ (faceDown := true)
  let (g2h0, fdA1) := fdrAddPerm g2h0 arnoDorian ⟨1⟩ ⟨1⟩ (faceDown := true)
  let (g2h0, fdB0) := fdrAddPerm g2h0 grizzlyBears ⟨2⟩ ⟨2⟩ (faceDown := true) (manifested := true)
  let (g2h0, fdB1) := fdrAddPerm g2h0 llanowarElves ⟨3⟩ ⟨3⟩ (faceDown := true) (manifested := true)
  let ev2h := g2h0.events.size
  let g2hDone := mustApply g2h0 ⟨2⟩ .concede
  let twoHgOk :=
    g2hDone.over &&
    hasCr7089RevealFor g2hDone ev2h ⟨0⟩ fdA0 &&
    hasCr7089RevealFor g2hDone ev2h ⟨1⟩ fdA1 &&
    hasCr7089RevealFor g2hDone ev2h ⟨2⟩ fdB0 &&
    hasCr7089RevealFor g2hDone ev2h ⟨3⟩ fdB1 &&
    (cr7089RevealsSince g2hDone ev2h).size == 4 &&
    Game.replayEvents g2hDone.events == g2hDone
  -- 5e. 2-player concede whose ONLY face-down permanent is a turned-face-down
  --     Treasure token (CR 111.1 / 111.6 / 708.9 sentences 3 & 4):
  --     both winner-owned and conceding-player-owned face-down Treasure tokens reveal!
  let treasureTok := Game.treasureToken
  let (gTr0, trWinId) := fdrAddPerm fdrMain treasureTok ⟨0⟩ ⟨0⟩
  let gTr0 := gTr0.record (GameEvent.turnedFaceDown gTr0.turnNumber
    (gTr0.snapshot (gTr0.object! trWinId)) (cause := .gameRule .continuousEffect))
  let evTrWin := gTr0.events.size
  let gTrWinDone := mustApply gTr0 ⟨1⟩ .concede
  let (gTr1, trLoseId) := fdrAddPerm fdrMain treasureTok ⟨1⟩ ⟨1⟩
  let gTr1 := gTr1.record (GameEvent.turnedFaceDown gTr1.turnNumber
    (gTr1.snapshot (gTr1.object! trLoseId)) (cause := .gameRule .continuousEffect))
  let evTrLose := gTr1.events.size
  let gTrLoseDone := mustApply gTr1 ⟨1⟩ .concede
  let tokenConcedeOk :=
    gTrWinDone.over &&
    hasCr7089RevealFor gTrWinDone evTrWin ⟨0⟩ trWinId &&
    hasCr7089Log gTrWinDone evTrWin "Treasure" &&
    (cr7089RevealsSince gTrWinDone evTrWin).size == 1 &&
    Game.replayEvents gTrWinDone.events == gTrWinDone &&
    gTrLoseDone.over &&
    hasCr7089RevealFor gTrLoseDone evTrLose ⟨1⟩ trLoseId &&
    hasCr7089Log gTrLoseDone evTrLose "Treasure" &&
    (cr7089RevealsSince gTrLoseDone evTrLose).size == 1 &&
    Game.replayEvents gTrLoseDone.events == gTrLoseDone
  altWinOk && labManiacOk && drawOk && twoHgOk && tokenConcedeOk

end Mtg.Engine.Tests.FaceDownReveal
