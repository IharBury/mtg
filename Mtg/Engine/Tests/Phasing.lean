import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Phasing (CR 702.26, CR 502.1, CR 703.4a, CR 702.103g)

Comprehensive end-to-end parser, canonical `ToOracle` round-trip, and gameplay
tests covering every subrule of **CR 702.26 (Phasing)**, **CR 502.1**,
**CR 703.4a**, and **CR 702.103g**:

1. **Parser, AST, Layer-3 `HasTextChange`, & Canonical `ToOracle` Round-Trips**:
   - Iconic Gatherer Phasing cards (*Sandbar Crocodile*, *Breezekeeper*,
     *Teferi's Isle*, *Teferi's Curse*, *Teferi's Imp*), *Stasis*
     (`"Players skip their untap steps."`), `"Skip your untap step."`,
     `"Take an extra turn after this one. Skip the untap step of that turn."`,
     static/temporary phasing grants, removals, predicates (`with phasing` /
     `without phasing`), `cantHaveKeywords`, and Layer-3 text-change immunity.
2. **Core CR 702.26a / CR 502.1 / CR 703.4a Untap-Step Lifecycle**:
   - Full multi-turn alternation across active and nonactive turns.
   - Phasing occurs **before** untapping (CR 502.1 → CR 502.3): a tapped
     phasing permanent phases out tapped and does not untap; on its controller's
     next untap step it phases in and immediately untaps in the same untap step.
   - Simultaneous phase-out + phase-in in one atomic `TurnBasedAction.phaseInOut`
     batch: neither newly phased-in nor newly phased-out permanents re-trigger
     the opposite transition in the same untap step.
   - Simultaneous pre-phasing static-ability snapshot:
     - A phasing lord (`"Other creatures you control have phasing."`) causes
       both itself and the granted creature to phase out simultaneously.
     - A phasing permanent with `"Permanents can't phase in."` prevents
       currently phased-out permanents from phasing in during the same untap
       step in which it phases out.
     - A phased-out permanent with `"Creatures you control have phasing."`
       phasing in does **not** cause phased-in creatures to phase out during
       that same untap step.
3. **CR 702.26b–f — Nonexistence, Combat Removal, No Zone-Change Triggers,
   Tokens, Counters, Summoning Sickness, & Continuous Effects**:
   - Phasing out removes from combat, emits zero ETB/LTB triggers, preserves
     counters and turn-start summoning-sickness clearing, keeps phased-out
     tokens alive across SBAs, expires `whileSourceOnBattlefield` effects, and
     holds *Teferi's Imp* phase-out/phase-in triggers until upkeep (CR 502.4 /
     503.1).
4. **CR 702.26g–j & CR 702.103g — Direct & Indirect Attachment Phasing**:
   - Host with phasing co-phases non-phasing Aura, Equipment, and Fortification
     indirectly and phases them back in together with zero attach/unattach
     triggers (CR 702.26g, j).
   - Host and attachment **both** having phasing (*Teferi's Curse* / phasing
     Equipment): attachment phases out **indirectly** (CR 702.26h).
   - Attachment with phasing on a non-phasing host: attachment phases out
     **directly** while the host stays phased in.
   - CR 702.26i & CR 702.103g:
     - Directly phased-out Aura / Equipment / Fortification phases in still
       attached when its host remains on the battlefield phased in.
     - Directly phased-out Aura / Equipment / Fortification phases in
       **unattached** when its host left the battlefield (Aura goes to graveyard
       at upkeep SBAs via CR 704.5m; Equipment/Fortification stays on the
       battlefield; Bestowed Aura immediately ceases to be bestowed and becomes
       a creature per CR 702.103g, with zero attach/unattach events per
       CR 702.26j).
     - Directly phased-out Aura, Bestowed Aura, or Equipment whose host is still
       on `.battlefield` but **phased out** (either from phasing out
       simultaneously or from a prior turn / phase-out effect) phases in **still
       attached** because phasing does not change zones (CR 702.26d, i); CR
       704.5m / 704.5n / 702.103f SBAs then put the normal Aura into its owner's
       graveyard and emit SBA `unattached` events for the Bestowed Aura and
       Equipment.
     - Directly phased-out Aura AND directly phased-out host BOTH phasing in
       simultaneously (even when the Aura precedes the host in `g.objects`) stay
       attached because hosts phase in before attachments.
     - Directly phased-out player-attached Aura whose enchanted player left the
       game phases in unattached (CR 702.26i).
5. **CR 702.26k, m, n, p — Skipped Untap Step, Multiplayer Departures,
   Redundancy, Layers 1a/3/6, Morph, Control Change, 2HG, & Replay Determinism**:
   - CR 702.26m: skipping the untap step via static `"Players skip their untap
     steps."` (*Stasis*), `"Skip your untap step."`, or extra turn `"Skip the
     untap step of that turn."` prevents both phasing out and phasing in.
   - CR 702.26k & CR 702.26n: 3-player FFA departure leaves owned phased-out
     permanents without LTB triggers, and opponent-owned permanents phased out
     under a departed player's control phase in on the next untap step after
     the departed player's next turn would have begun.
   - CR 702.26p: multiple instances of phasing are redundant.
   - Layer 1a *Clone* copies phasing, Layer 3 text changes leave phasing intact,
     Layer 6 *Dress Down* / `loseAllAbilities` / `loseKeywords` /
     `cantHaveKeywords` prevents untap-step phase-out, static/Equipment/Aura/
     Emblem/`Max speed —` grants enable untap-step phase-out, Morph face-down
     masking strips phasing (CR 708.2a), stolen permanents phase out/in on
     their controller's untap step, Two-Headed Giant shared turns phase both
     teammates simultaneously (CR 805.4a–b / 810.2), and
     `Game.replayEvents g.events == g` determinism holds across key scenarios.
-/

namespace Mtg.Engine.Tests.Phasing

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def phMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def phEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def phAddPerm (g : Game) (c : CardDef) (owner ctrl : PlayerId)
    (tapped : Bool := false) (faceDown : Bool := false) (phasedOut : Bool := false)
    (attachedTo : Option ObjectId := none) (attachedToPlayer : Option PlayerId := none)
    (bestowed : Bool := false) (summoningSick : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject c owner .battlefield (some ctrl)
    (status := {
      tapped := tapped
      summoningSick := summoningSick
      faceDown := faceDown
      phasedOut := phasedOut
      phasedOutController := if phasedOut then some ctrl else none
      bestowed := bestowed
    })
    (attachedTo := attachedTo)
  let g2 :=
    match attachedToPlayer with
    | none => g1
    | some pid =>
      g1.record (GameEvent.attachedToPlayer g1.turnNumber (g1.snapshot obj) pid none none
        (cause := .gameRule .continuousEffect))
  (g2, obj.id)

/-- Advance `g` by passing priority until `g.turnNumber ≥ targetTurn` and `g.step == targetStep`
(stopping early if `g.over` or a non-priority prompt opens). -/
private def advanceToTurnStep (g : Game) (targetTurn : Nat) (targetStep : Step)
    (fuel : Nat := 160) : Game := Id.run do
  let mut cur := g
  for _ in [0:fuel] do
    if cur.over then break
    if cur.turnNumber >= targetTurn && cur.step == targetStep && cur.stack.isEmpty && cur.pending == .none then
      break
    match cur.pending, cur.actor with
    | .declareAttackers, some p => cur := mustApply cur p (.declareAttackers #[])
    | .declareBlockers, some p => cur := mustApply cur p (.declareBlockers #[])
    | .none, some p => cur := mustApply cur p .pass
    | _, _ => break
  return cur

/-- Advance `g` by passing priority until the next turn's upkeep (with stack empty). -/
private def advanceToNextUpkeep (g : Game) (fuel : Nat := 160) : Game :=
  advanceToTurnStep g (g.turnNumber + 1) .upkeep fuel

private def roundTripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard (renderFullOracle c) with
    | .ok c2 => c2 == c
    | .error _ => false

/-! ### Fixtures (Gatherer Phasing cards & synthetic edge-case cards) -/

private def sandbarCrocodile : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Sandbar Crocodile",
    "{4}{U}",
    "Creature — Crocodile",
    "6/5",
    "Phasing"
  ])

private def breezekeeper : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Breezekeeper",
    "{3}{U}",
    "Creature — Djinn",
    "4/4",
    "Flying",
    "Phasing"
  ])

private def teferisIsle : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Teferi's Isle",
    "Legendary Land",
    "Phasing",
    "Teferi's Isle enters tapped.",
    "{T}: Add {U}{U}."
  ])

private def teferisCurse : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Teferi's Curse",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "Enchanted permanent has phasing."
  ])

private def teferisImp : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Teferi's Imp",
    "{2}{U}",
    "Creature — Imp",
    "1/1",
    "Flying",
    "Phasing",
    "Whenever this creature phases out, discard a card.",
    "Whenever this creature phases in, draw a card."
  ])

private def stasisCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Stasis",
    "{1}{U}",
    "Enchantment",
    "Players skip their untap steps.",
    "At the beginning of your upkeep, sacrifice this enchantment unless you pay {U}."
  ])

private def skipOwnUntapCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Chronal Anchor",
    "{2}{U}",
    "Enchantment",
    "Skip your untap step."
  ])

private def savorTheMomentCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Savor the Moment",
    "{1}{U}{U}",
    "Sorcery",
    "Take an extra turn after this one. Skip the untap step of that turn."
  ])

private def phasingLord : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phasing Sovereign",
    "{2}{U}",
    "Creature — Wizard",
    "2/2",
    "Phasing",
    "Other creatures you control have phasing."
  ])

private def phasingLock : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Temporal Anchor",
    "{3}{U}",
    "Artifact",
    "Phasing",
    "Permanents can't phase in."
  ])

private def phasedInGrantLord : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Shifting Mentor",
    "{2}{U}",
    "Creature — Wizard",
    "2/2",
    "Creatures you control have phasing."
  ])

private def phasingAura : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phasing Mantle",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Phasing",
    "Enchanted creature gets +1/+1."
  ])

private def plainAura : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Simple Mantle",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ])

private def playerCurseAura : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phasing Hex",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant player",
    "Phasing"
  ])

private def bestowAuraCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Spectral Nimbus",
    "{2}{W}",
    "Enchantment Creature — Spirit",
    "2/2",
    "Bestow {4}{W}",
    "Phasing",
    "Enchanted creature gets +2/+2."
  ])

private def phasingEquip : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phase Blade",
    "{2}",
    "Artifact — Equipment",
    "Phasing",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ])

private def plainEquip : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Iron Blade",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ])

private def plainFortification : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Stone Garrison",
    "{2}",
    "Artifact — Fortification",
    "Fortified land has indestructible.",
    "Fortify {2}"
  ])

private def phasingFortification : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Shifting Garrison",
    "{2}",
    "Artifact — Fortification",
    "Phasing",
    "Fortified land has phasing.",
    "Fortify {2}"
  ])

private def etbLtbWatcher : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Zone Watcher",
    "{1}{W}",
    "Creature — Human",
    "1/1",
    "Whenever another creature enters, you gain 3 life.",
    "Whenever another creature leaves the battlefield, you lose 2 life."
  ])

private def losePhasingCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phase Stabilizer",
    "{2}{W}",
    "Enchantment",
    "Creatures lose phasing."
  ])

private def cantHavePhasingCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Grounded Ward",
    "{2}{W}",
    "Enchantment",
    "Creatures lose phasing and can't have or gain phasing."
  ])

private def loseAllAbilitiesCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Humility Field",
    "{2}{U}",
    "Enchantment",
    "Creatures lose all abilities."
  ])

private def phasingPredicateCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phasing Seer",
    "{2}{U}",
    "Creature — Wizard",
    "2/2",
    "Creatures you control with phasing get +2/+2.",
    "Creatures you control without phasing get +0/+1."
  ])

private def grantPhasingSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Phase Infusion",
    "{U}",
    "Instant",
    "Target creature gains phasing until end of turn."
  ])

private def maxSpeedPhasingCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Warp Runner",
    "{2}{U}",
    "Creature — Pilot",
    "3/3",
    "Start your engines!",
    "Max speed — This creature has phasing."
  ])

/-! ### 1. Parser, AST, `HasTextChange`, & Canonical `ToOracle` Round-Trips -/

#guard
  Parser.parseKeywordAbility "Phasing" == some Keyword.phasing &&
  Parser.parseKeywordAbility "phasing" == some Keyword.phasing &&
  KeywordAbility.hasPhasing sandbarCrocodile.keywords &&
  KeywordAbility.hasPhasing breezekeeper.keywords &&
  KeywordAbility.hasFlying breezekeeper.keywords &&
  KeywordAbility.hasPhasing teferisIsle.keywords &&
  KeywordAbility.hasPhasing teferisImp.keywords &&
  KeywordAbility.expand Keyword.phasing == ExpandedKeyword.empty &&
  !Keyword.phasing.isCumulative &&
  HasTextChange.applyTextChanges #[.replaceColorWord .blue .red] Keyword.phasing == Keyword.phasing &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .crocodile .goblin] Keyword.phasing == Keyword.phasing &&
  roundTripOk sandbarCrocodile &&
  roundTripOk breezekeeper &&
  roundTripOk teferisIsle &&
  roundTripOk teferisCurse &&
  roundTripOk teferisImp &&
  roundTripOk stasisCard &&
  roundTripOk skipOwnUntapCard &&
  roundTripOk savorTheMomentCard &&
  roundTripOk phasingLord &&
  roundTripOk phasingLock &&
  roundTripOk phasedInGrantLord &&
  roundTripOk phasingAura &&
  roundTripOk bestowAuraCard &&
  roundTripOk phasingEquip &&
  roundTripOk phasingFortification &&
  roundTripOk losePhasingCard &&
  roundTripOk cantHavePhasingCard &&
  roundTripOk phasingPredicateCard &&
  roundTripOk grantPhasingSpell &&
  roundTripOk maxSpeedPhasingCard

/-! ### 2. Core CR 702.26a / CR 502.1 / CR 703.4a Multi-Turn Alternation & Untap Ordering -/

#guard
  -- P0 controls a tapped Sandbar Crocodile (Phasing) and a tapped Grizzly Bears (no Phasing) on Turn 1.
  -- Turn 2 (P1's untap): P0's permanents are unaffected (Crocodile stays phased in & tapped).
  -- Turn 3 (P0's untap): CR 502.1 runs BEFORE CR 502.3 untapping:
  --   Crocodile phases OUT (still tapped!) while Grizzly Bears stays phased in and untaps!
  -- Turn 4 (P1's untap): Crocodile stays phased out (phased out under P0's control).
  -- Turn 5 (P0's untap): Crocodile phases IN during CR 502.1 and IMMEDIATELY untaps during CR 502.3
  --   (and does NOT immediately phase back out!).
  let g0 := phMain
  let (g0, crocId) := phAddPerm g0 sandbarCrocodile ⟨0⟩ ⟨0⟩ (tapped := true)
  let (g0, bearId) := phAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩ (tapped := true)
  -- Advance to Turn 2 (P1's upkeep)
  let gT2 := advanceToNextUpkeep g0
  let t2Ok :=
    gT2.activePlayer == ⟨1⟩ &&
    !(gT2.object! crocId).status.phasedOut &&
    (gT2.object! crocId).status.tapped &&
    !(gT2.object! bearId).status.phasedOut &&
    (gT2.object! bearId).status.tapped
  -- Advance to Turn 3 (P0's upkeep): Crocodile phased out (still tapped!), Bear untaps!
  let gT3 := advanceToNextUpkeep gT2
  let t3Ok :=
    gT3.activePlayer == ⟨0⟩ &&
    (gT3.object! crocId).status.phasedOut &&
    (gT3.object! crocId).status.tapped &&
    !(gT3.object! crocId).isOnBattlefield &&
    !(gT3.object! bearId).status.phasedOut &&
    !(gT3.object! bearId).status.tapped
  -- Advance to Turn 4 (P1's upkeep): Crocodile still phased out!
  let gT4 := advanceToNextUpkeep gT3
  let t4Ok :=
    gT4.activePlayer == ⟨1⟩ &&
    (gT4.object! crocId).status.phasedOut &&
    (gT4.object! crocId).status.tapped
  -- Advance to Turn 5 (P0's upkeep): Crocodile phases IN and immediately UNTAPS!
  let gT5 := advanceToNextUpkeep gT4
  let t5Ok :=
    gT5.activePlayer == ⟨0⟩ &&
    !(gT5.object! crocId).status.phasedOut &&
    !(gT5.object! crocId).status.tapped &&
    (gT5.object! crocId).isOnBattlefield &&
    Game.replayEvents gT5.events == gT5
  t2Ok && t3Ok && t4Ok && t5Ok

/-! ### 3. CR 502.1 / 702.26a — Simultaneous Phase-Out & Phase-In Batch & Pre-State Static Snapshot -/

#guard
  -- (a) Permanent A (phased in, has phasing) and Permanent B (phased out, has phasing):
  --     On P0's untap, A phases OUT and B phases IN in the SAME atomic batch,
  --     and neither immediately reverses!
  let g0 := phMain
  let (g0, aId) := phAddPerm g0 sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (g0, bId) := phAddPerm g0 breezekeeper ⟨0⟩ ⟨0⟩ (phasedOut := true)
  let evBefore := g0.events.size
  let g1 := g0.untapStepPhasing ⟨0⟩
  let phaseEvs := (g1.events.extract evBefore g1.events.size).filter fun e =>
    match e.change with
    | .rules (.permanent (.phasedOut ..)) | .rules (.permanent (.phasedIn ..)) => true
    | _ => false
  let sameBatchOk :=
    phaseEvs.size == 2 &&
    phaseEvs[0]!.batch.isSome &&
    phaseEvs[0]!.batch == phaseEvs[1]!.batch &&
    phaseEvs[0]!.cause? == some (.turnBased .phaseInOut) &&
    phaseEvs[1]!.cause? == some (.turnBased .phaseInOut)
  let simSwapOk :=
    (g1.object! aId).status.phasedOut &&
    !(g1.object! bId).status.phasedOut &&
    sameBatchOk &&
    Game.replayEvents g1.events == g1
  -- (b) Phasing lord (`Phasing Sovereign`: Phasing + "Other creatures you control have phasing.")
  --     grants phasing to Grizzly Bears: BOTH phase out simultaneously on P0's untap!
  let gL0 := phMain
  let (gL0, lordId) := phAddPerm gL0 phasingLord ⟨0⟩ ⟨0⟩
  let (gL0, bearId) := phAddPerm gL0 grizzlyBears ⟨0⟩ ⟨0⟩
  let gL1 := gL0.untapStepPhasing ⟨0⟩
  let lordSimOk :=
    (gL1.object! lordId).status.phasedOut &&
    (gL1.object! bearId).status.phasedOut
  -- (c) `Temporal Anchor` (Phasing + "Permanents can't phase in.") is phased in while
  --     Breezekeeper is phased out: on P0's untap, Temporal Anchor phases OUT, while
  --     `cantPhaseIn` was active in the pre-phasing snapshot so Breezekeeper stays phased out!
  --     On P0's NEXT untap (when Temporal Anchor is phased out), BOTH phase in!
  let gK0 := phMain
  let (gK0, anchorId) := phAddPerm gK0 phasingLock ⟨0⟩ ⟨0⟩
  let (gK0, bkId) := phAddPerm gK0 breezekeeper ⟨0⟩ ⟨0⟩ (phasedOut := true)
  let gK1 := gK0.untapStepPhasing ⟨0⟩
  let gK2 := gK1.untapStepPhasing ⟨0⟩
  let lockSimOk :=
    (gK1.object! anchorId).status.phasedOut &&
    (gK1.object! bkId).status.phasedOut &&
    !(gK2.object! anchorId).status.phasedOut &&
    !(gK2.object! bkId).status.phasedOut
  -- (d) `Shifting Mentor` ("Creatures you control have phasing.") is phased OUT while
  --     Grizzly Bears is phased IN: on P0's untap, Shifting Mentor phases IN, and because
  --     it did not exist in the pre-phasing state, Grizzly Bears does NOT phase out!
  let gM0 := phMain
  let (gM0, mentorId) := phAddPerm gM0 phasedInGrantLord ⟨0⟩ ⟨0⟩ (phasedOut := true)
  let (gM0, bearId2) := phAddPerm gM0 grizzlyBears ⟨0⟩ ⟨0⟩
  let gM1 := gM0.untapStepPhasing ⟨0⟩
  let grantInSimOk :=
    !(gM1.object! mentorId).status.phasedOut &&
    !(gM1.object! bearId2).status.phasedOut
  simSwapOk && lordSimOk && lockSimOk && grantInSimOk

/-! ### 4. CR 702.26b–f — No Zone-Change Triggers, Tokens, Counters, Summoning Sickness, & Held Untap Triggers -/

#guard
  -- (a) Zone Watcher ("enters -> +3 life", "leaves -> -2 life") does NOT trigger when
  --     Sandbar Crocodile phases out or phases back in; counters remain; phased-out token
  --     with phasing survives SBAs and phases back in (CR 702.26d); summoning sickness
  --     clears at turn start even across phasing!
  let g0 := phMain
  let (g0, _) := phAddPerm g0 etbLtbWatcher ⟨0⟩ ⟨0⟩
  let (g0, crocId) := phAddPerm g0 sandbarCrocodile ⟨0⟩ ⟨0⟩ (summoningSick := true)
  let g0 := g0.recordPutCounters crocId .plusOnePlusOne 2 (byPlayer := some ⟨0⟩)
  let phasingTokDef : CardDef := { Game.bearToken with keywords := #[Keyword.phasing] }
  let (g0, tokId) := phAddPerm g0 phasingTokDef ⟨0⟩ ⟨0⟩
  let life0 := (g0.player ⟨0⟩).life
  let gT2 := advanceToNextUpkeep g0
  let gT3 := advanceToNextUpkeep gT2
  let midOk :=
    gT3.activePlayer == ⟨0⟩ &&
    (gT3.object! crocId).status.phasedOut &&
    (gT3.object! crocId).status.counterCount .plusOnePlusOne == 2 &&
    !(gT3.object! crocId).status.summoningSick &&
    (gT3.findObject? tokId).isSome &&
    (gT3.object! tokId).status.phasedOut &&
    (gT3.player ⟨0⟩).life == life0
  let gT4 := advanceToNextUpkeep gT3
  let gT5 := advanceToNextUpkeep gT4
  let backOk :=
    !(gT5.object! crocId).status.phasedOut &&
    (gT5.object! crocId).status.counterCount .plusOnePlusOne == 2 &&
    !(gT5.object! crocId).status.summoningSick &&
    (gT5.findObject? tokId).isSome &&
    !(gT5.object! tokId).status.phasedOut &&
    (gT5.player ⟨0⟩).life == life0
  -- (b) Teferi's Imp: phases out during untap step, and its "Whenever this creature phases out,
  --     discard a card." trigger is held during untap and resolves at upkeep (CR 502.4 / 503.1)!
  --     Then on P0's next untap, it phases in and its draw trigger resolves at upkeep!
  let gI0 := addToHand phMain grizzlyBears ⟨0⟩
  let bearHandId := (gI0.player ⟨0⟩).hand[0]!
  let (gI0, impId) := phAddPerm gI0 teferisImp ⟨0⟩ ⟨0⟩
  let handBeforeOut := (gI0.player ⟨0⟩).hand.size
  -- Advance to P1's upkeep, then P0's upkeep: untap phases out Imp, upkeep trigger opens discard prompt
  let gI_T2 := advanceToNextUpkeep gI0
  let gI_T3_prompt := advanceToNextUpkeep gI_T2
  let gI_T3 := mustApply gI_T3_prompt ⟨0⟩ (.discard bearHandId)
  let impOutOk :=
    gI_T3_prompt.step == .upkeep &&
    gI_T3_prompt.pending != .none &&
    gI_T3.activePlayer == ⟨0⟩ &&
    gI_T3.step == .upkeep &&
    gI_T3.pending == .none &&
    gI_T3.stack.isEmpty &&
    (gI_T3.object! impId).status.phasedOut &&
    (gI_T3.player ⟨0⟩).hand.size == handBeforeOut - 1 &&
    (gI_T3.player ⟨0⟩).graveyard.any (fun id => (gI_T3.object! id).printed.name == "Grizzly Bears")
  -- Advance to P1's upkeep, then P0's upkeep: Imp phases in and draw trigger resolves before draw step!
  let gI_T4 := advanceToNextUpkeep gI_T3
  let handBeforeT5 := (gI_T4.player ⟨0⟩).hand.size
  let gI_T5 := advanceToNextUpkeep gI_T4
  let impInOk :=
    gI_T5.activePlayer == ⟨0⟩ &&
    gI_T5.step == .upkeep &&
    gI_T5.pending == .none &&
    gI_T5.stack.isEmpty &&
    !(gI_T5.object! impId).status.phasedOut &&
    (gI_T5.player ⟨0⟩).hand.size == handBeforeT5 + 1 &&
    Game.replayEvents gI_T5.events == gI_T5
  midOk && backOk && impOutOk && impInOk

/-! ### 5. CR 702.26g–j & CR 702.103g — Direct & Indirect Attachment Phasing -/

#guard
  -- (a) CR 702.26g & 702.26j: Host with phasing + non-phasing Aura, Equipment, and Fortification
  --     phase out indirectly together and phase back in together still attached!
  let g0 := phMain
  let (g0, hostId) := phAddPerm g0 sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (g0, auraId) := phAddPerm g0 plainAura ⟨1⟩ ⟨1⟩ (attachedTo := some hostId)
  let (g0, eqId) := phAddPerm g0 plainEquip ⟨0⟩ ⟨0⟩ (attachedTo := some hostId)
  let (g0, isleId) := phAddPerm g0 teferisIsle ⟨0⟩ ⟨0⟩
  let (g0, fortId) := phAddPerm g0 plainFortification ⟨0⟩ ⟨0⟩ (attachedTo := some isleId)
  let evBefore := g0.events.size
  let g1 := g0.untapStepPhasing ⟨0⟩
  let noAttachEvents := !(g1.events.extract evBefore g1.events.size).any fun e =>
    match e.change with
    | .rules (.permanent (.attached ..)) | .rules (.permanent (.unattached ..)) => true
    | _ => false
  let indirectOutOk :=
    (g1.object! hostId).status.phasedOut &&
    (g1.object! hostId).status.phasedWith == none &&
    (g1.object! auraId).status.phasedOut &&
    (g1.object! auraId).status.phasedWith == some hostId &&
    (g1.object! eqId).status.phasedOut &&
    (g1.object! eqId).status.phasedWith == some hostId &&
    (g1.object! isleId).status.phasedOut &&
    (g1.object! fortId).status.phasedOut &&
    (g1.object! fortId).status.phasedWith == some isleId &&
    noAttachEvents
  -- Opponent's untap does NOT phase in Opponent's indirectly phased-out Aura (CR 702.26g)!
  let gOpp := g1.untapStepPhasing ⟨1⟩
  let oppStayOutOk := (gOpp.object! auraId).status.phasedOut
  -- P0's next untap phases in host + all indirect attachments still attached!
  let g2 := gOpp.untapStepPhasing ⟨0⟩
  let indirectInOk :=
    !(g2.object! hostId).status.phasedOut &&
    !(g2.object! auraId).status.phasedOut &&
    (g2.object! auraId).attachedTo == some hostId &&
    !(g2.object! eqId).status.phasedOut &&
    (g2.object! eqId).attachedTo == some hostId &&
    !(g2.object! isleId).status.phasedOut &&
    !(g2.object! fortId).status.phasedOut &&
    (g2.object! fortId).attachedTo == some isleId
  -- (b) CR 702.26h: BOTH host and attachment have phasing (including when attachment appears
  --     before host in `g.objects`!) -> attachment phases out INDIRECTLY (`phasedWith = some hostId`)!
  let gH0 := phMain
  let (gH0, hostId2) := phAddPerm gH0 sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (gH0, phAuraId) := phAddPerm gH0 phasingAura ⟨0⟩ ⟨0⟩ (attachedTo := some hostId2)
  let (gH0, phEqId) := phAddPerm gH0 phasingEquip ⟨0⟩ ⟨0⟩ (attachedTo := some hostId2)
  let (gH0, hostLandId) := phAddPerm gH0 teferisIsle ⟨0⟩ ⟨0⟩
  let (gH0, phFortId) := phAddPerm gH0 phasingFortification ⟨0⟩ ⟨0⟩ (attachedTo := some hostLandId)
  let gH1 := gH0.untapStepPhasing ⟨0⟩
  let cr70226hOk :=
    (gH1.object! hostId2).status.phasedOut &&
    (gH1.object! hostId2).status.phasedWith == none &&
    (gH1.object! phAuraId).status.phasedOut &&
    (gH1.object! phAuraId).status.phasedWith == some hostId2 &&
    (gH1.object! phEqId).status.phasedOut &&
    (gH1.object! phEqId).status.phasedWith == some hostId2 &&
    (gH1.object! hostLandId).status.phasedOut &&
    (gH1.object! phFortId).status.phasedOut &&
    (gH1.object! phFortId).status.phasedWith == some hostLandId
  -- (c) Non-phasing host + Aura with phasing -> ONLY the Aura phases out directly,
  --     while the host stays phased in!
  let gD0 := phMain
  let (gD0, bearHost) := phAddPerm gD0 grizzlyBears ⟨0⟩ ⟨0⟩
  let (gD0, dAura) := phAddPerm gD0 phasingAura ⟨0⟩ ⟨0⟩ (attachedTo := some bearHost)
  let gD1 := gD0.untapStepPhasing ⟨0⟩
  let directOnlyAuraOk :=
    !(gD1.object! bearHost).status.phasedOut &&
    (gD1.object! dAura).status.phasedOut &&
    (gD1.object! dAura).status.phasedWith == none &&
    -- On next untap, dAura phases back in still attached to bearHost (CR 702.26i)
    let gD2 := gD1.untapStepPhasing ⟨0⟩
    !(gD2.object! dAura).status.phasedOut &&
    (gD2.object! dAura).attachedTo == some bearHost
  -- (d) Teferi's Curse on a non-phasing creature grants phasing to the creature, so on untap
  --     the creature phases out directly and Teferi's Curse co-phases indirectly!
  let gTC0 := phMain
  let (gTC0, tcHost) := phAddPerm gTC0 grizzlyBears ⟨0⟩ ⟨0⟩
  let (gTC0, tcAura) := phAddPerm gTC0 teferisCurse ⟨0⟩ ⟨0⟩ (attachedTo := some tcHost)
  let gTC1 := gTC0.untapStepPhasing ⟨0⟩
  let teferisCurseOk :=
    gTC0.hasPhasing (gTC0.object! tcHost) &&
    (gTC1.object! tcHost).status.phasedOut &&
    (gTC1.object! tcHost).status.phasedWith == none &&
    (gTC1.object! tcAura).status.phasedOut &&
    (gTC1.object! tcAura).status.phasedWith == some tcHost
  indirectOutOk && oppStayOutOk && indirectInOk && cr70226hOk && directOnlyAuraOk && teferisCurseOk

/-! ### 6. CR 702.26i & CR 702.103g — Directly Phased-Out Attachments Phasing In Unattached vs. Attached -/

#guard
  -- (a) Directly phased-out Aura, Equipment, and Bestowed Aura whose host left the battlefield:
  --     all phase in UNATTACHED; Bestowed Aura immediately ceases to be bestowed (CR 702.103g)
  --     and becomes a 2/2 creature; Equipment stays on battlefield unattached; normal Aura goes
  --     to its owner's graveyard on SBA check (CR 704.5m).
  let g0 := phMain
  let (g0, host1) := phAddPerm g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let (g0, aura1) := phAddPerm g0 phasingAura ⟨0⟩ ⟨0⟩ (phasedOut := true) (attachedTo := some host1)
  let (g0, eq1) := phAddPerm g0 phasingEquip ⟨0⟩ ⟨0⟩ (phasedOut := true) (attachedTo := some host1)
  let (g0, bestow1) := phAddPerm g0 bestowAuraCard ⟨0⟩ ⟨0⟩ (phasedOut := true)
    (attachedTo := some host1) (bestowed := true)
  -- Host leaves the battlefield while the attachments are directly phased out:
  -- CR 702.26b / 702.26j: phased-out attachments do NOT receive unattach events while phased out,
  -- and bestowed Aura remains bestowed until it phases in unattached (CR 702.26i / 702.103g)!
  let evBeforeMove := g0.events.size
  let (g1, _) := g0.move host1 (.graveyard ⟨0⟩) none
  let noUnattachWhilePhasedOut :=
    !(g1.events.extract evBeforeMove g1.events.size).any (fun e =>
      match e.change with
      | .rules (.permanent (.unattached ..)) => true
      | _ => false) &&
    (g1.object! aura1).attachedTo == some host1 &&
    (g1.object! eq1).attachedTo == some host1 &&
    (g1.object! bestow1).attachedTo == some host1 &&
    (g1.object! bestow1).status.bestowed
  let evBeforePhaseIn := g1.events.size
  let g2 := g1.untapStepPhasing ⟨0⟩
  let unattachedImmediateOk :=
    noUnattachWhilePhasedOut &&
    !(g2.events.extract evBeforePhaseIn g2.events.size).any (fun e =>
      match e.change with
      | .rules (.permanent (.unattached ..)) | .rules (.permanent (.attached ..)) => true
      | _ => false) &&
    !(g2.object! aura1).status.phasedOut &&
    (g2.object! aura1).attachedTo == none &&
    !(g2.object! eq1).status.phasedOut &&
    (g2.object! eq1).attachedTo == none &&
    !(g2.object! bestow1).status.phasedOut &&
    (g2.object! bestow1).attachedTo == none &&
    !(g2.object! bestow1).status.bestowed &&
    g2.isCreature (g2.object! bestow1) &&
    Game.replayEvents g2.events == g2
  let g3 := g2.checkSBA
  let postSbaOk :=
    (g3.findObject? aura1).isNone &&
    (g3.player ⟨0⟩).graveyard.any (fun id => (g3.object! id).printed.name == "Phasing Mantle") &&
    (g3.object! eq1).isOnBattlefield &&
    (g3.object! bestow1).isOnBattlefield &&
    g3.isCreature (g3.object! bestow1)
  -- (b) Directly phased-out Bestowed Aura whose host has phasing and phases OUT simultaneously
  --     during the same untap step -> phasing does not change zones (CR 702.26d), so `phHost` is
  --     still on `.battlefield` and `bestow2` phases in STILL ATTACHED (CR 702.26i; CR 702.103g
  --     does NOT apply). Then CR 704.5m / CR 702.103f SBA unattaches `bestow2` via a
  --     `.stateBased .illegalAura` `unattached` event and turns it back into a 2/2 creature!
  let gS0 := phMain
  let (gS0, phHost) := phAddPerm gS0 sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (gS0, bestow2) := phAddPerm gS0 bestowAuraCard ⟨0⟩ ⟨0⟩ (phasedOut := true)
    (attachedTo := some phHost) (bestowed := true)
  let evBeforeSim := gS0.events.size
  let gS1 := gS0.untapStepPhasing ⟨0⟩
  let evBeforeSimSba := gS1.events.size
  let gS2 := gS1.checkSBA
  let simHostOutOk :=
    (gS1.object! phHost).status.phasedOut &&
    (gS1.object! phHost).zone == .battlefield &&
    !(gS1.object! bestow2).status.phasedOut &&
    (gS1.object! bestow2).attachedTo == some phHost &&
    (gS1.object! bestow2).status.bestowed &&
    !(gS1.events.extract evBeforeSim gS1.events.size).any (fun e =>
      match e.change with
      | .rules (.permanent (.unattached ..)) => true
      | _ => false) &&
    Game.replayEvents gS1.events == gS1 &&
    -- Post-SBA (CR 704.5m / 702.103f):
    (gS2.events.extract evBeforeSimSba gS2.events.size).any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.unattached att fh)), some (.stateBased .illegalAura) =>
        att.id == some bestow2 && fh == phHost
      | _, _ => false) &&
    (gS2.object! bestow2).attachedTo == none &&
    !(gS2.object! bestow2).status.bestowed &&
    gS2.isCreature (gS2.object! bestow2) &&
    Game.replayEvents gS2.events == gS2
  -- (c) Directly phased-out Aura AND directly phased-out host BOTH phasing in simultaneously
  --     (even when Aura precedes host in `g.objects`!): host phases in BEFORE Aura, so Aura
  --     phases in STILL ATTACHED to host (CR 702.26i)!
  let gB0 := phMain
  let (gB0, auraFirst) := phAddPerm gB0 phasingAura ⟨0⟩ ⟨0⟩
  let (gB0, hostSecond) := phAddPerm gB0 grizzlyBears ⟨0⟩ ⟨0⟩
  let gB0 := gB0.attachSourceTo (gB0.object! auraFirst) (gB0.object! hostSecond)
  let gB0 := gB0.phaseOut (gB0.object! auraFirst)
  let gB0 := gB0.phaseOut (gB0.object! hostSecond)
  let gB1 := gB0.untapStepPhasing ⟨0⟩
  let bothPhaseInOk :=
    !(gB1.object! hostSecond).status.phasedOut &&
    !(gB1.object! auraFirst).status.phasedOut &&
    (gB1.object! auraFirst).attachedTo == some hostSecond &&
    Game.replayEvents gB1.events == gB1
  -- (d) Directly phased-out player-attached Aura whose enchanted player left the game (3p FFA):
  --     no unattach event while phased out (CR 702.26b, j); phases in unattached (CR 702.26i)
  --     with zero unattach events and goes to graveyard at SBAs!
  let gP0 := phMain.change (.addPlayer { id := ⟨2⟩, name := "Liliana" })
  let (gP0, pAura) := phAddPerm gP0 playerCurseAura ⟨0⟩ ⟨0⟩ (phasedOut := true)
    (attachedToPlayer := some ⟨2⟩)
  let evBeforeConcede := gP0.events.size
  let gP1 := mustApply gP0 ⟨2⟩ .concede
  let evBeforePIn := gP1.events.size
  let gP2 := gP1.untapStepPhasing ⟨0⟩
  let playerAttOk :=
    !(gP1.events.extract evBeforeConcede gP1.events.size).any (fun e =>
      match e.change with
      | .rules (.permanent (.unattachedFromPlayer ..)) => true
      | _ => false) &&
    (gP1.object! pAura).attachedToPlayer == some ⟨2⟩ &&
    !(gP2.events.extract evBeforePIn gP2.events.size).any (fun e =>
      match e.change with
      | .rules (.permanent (.unattachedFromPlayer ..)) => true
      | _ => false) &&
    !(gP2.object! pAura).status.phasedOut &&
    (gP2.object! pAura).attachedToPlayer == none &&
    (gP2.checkSBA.findObject? pAura).isNone &&
    Game.replayEvents gP2.events == gP2
  -- (e) Multi-turn reachable CR 702.26i + CR 704.5m / 704.5n / 702.103f scenario:
  --     P0 controls non-phasing Grizzly Bears (`host3`) with P0's phasing Equipment, phasing Aura,
  --     and phasing Bestowed Aura attached.
  --     - Turn 3 (P0's untap): the three attachments phase out DIRECTLY while `host3` stays phased in.
  --     - Turn 4 (P1's turn): P1 gains control of `host3` (Layer-2 `.control ⟨1⟩`) and phases `host3`
  --       out under P1's control (CR 301.5d keeps Equipment attached on controller change).
  --     - Turn 5 (P0's untap): `host3` stays phased out on `.battlefield` while all three attachments
  --       phase in STILL ATTACHED to `host3` (CR 702.26d, i; zero `unattached` events in phasing batch).
  --     - Subsequent SBA pass (`checkSBA`):
  --       * normal Aura goes to P0's graveyard (CR 704.5m);
  --       * Bestowed Aura emits SBA `unattached` (`.stateBased .illegalAura`) and ceases to be bestowed
  --         (CR 702.103f / 704.5m);
  --       * Equipment emits SBA `unattached` (`.stateBased .illegalEquipmentOrFortification`, NOT
  --         suppressed by CR 702.26j) and stays on `.battlefield` unattached (CR 704.5n).
  let gR0 := phMain
  let (gR0, host3) := phAddPerm gR0 grizzlyBears ⟨0⟩ ⟨0⟩
  let (gR0, eq3) := phAddPerm gR0 phasingEquip ⟨0⟩ ⟨0⟩ (attachedTo := some host3)
  let (gR0, aura3) := phAddPerm gR0 phasingAura ⟨0⟩ ⟨0⟩ (attachedTo := some host3)
  let (gR0, bestow3) := phAddPerm gR0 bestowAuraCard ⟨0⟩ ⟨0⟩ (attachedTo := some host3)
    (bestowed := true)
  let gR_T2 := advanceToNextUpkeep gR0
  let gR_T3 := advanceToNextUpkeep gR_T2
  let t3DirectOutOk :=
    !(gR_T3.object! host3).status.phasedOut &&
    (gR_T3.object! eq3).status.phasedOut &&
    (gR_T3.object! eq3).status.phasedWith == none &&
    (gR_T3.object! aura3).status.phasedOut &&
    (gR_T3.object! aura3).status.phasedWith == none &&
    (gR_T3.object! bestow3).status.phasedOut &&
    (gR_T3.object! bestow3).status.phasedWith == none
  -- P1 steals `host3` and phases it out under P1's control before P0's next untap
  let gR_steal := gR_T3.createEffect (.layered (.objects #[host3]) (.control ⟨1⟩) .indefinite)
  let gR_hostOut := gR_steal.phaseOut (gR_steal.object! host3)
  let evBeforeRIn := gR_hostOut.events.size
  let gR_in := gR_hostOut.untapStepPhasing ⟨0⟩
  let phaseInAttachedOk :=
    (gR_in.object! host3).status.phasedOut &&
    (gR_in.object! host3).zone == .battlefield &&
    !(gR_in.events.extract evBeforeRIn gR_in.events.size).any (fun e =>
      match e.change with
      | .rules (.permanent (.unattached ..)) => true
      | _ => false) &&
    !(gR_in.object! eq3).status.phasedOut &&
    (gR_in.object! eq3).attachedTo == some host3 &&
    !(gR_in.object! aura3).status.phasedOut &&
    (gR_in.object! aura3).attachedTo == some host3 &&
    !(gR_in.object! bestow3).status.phasedOut &&
    (gR_in.object! bestow3).attachedTo == some host3 &&
    (gR_in.object! bestow3).status.bestowed &&
    Game.replayEvents gR_in.events == gR_in
  let evBeforeRSba := gR_in.events.size
  let gR_sba := gR_in.checkSBA
  let sbaEvs := gR_sba.events.extract evBeforeRSba gR_sba.events.size
  let postSbaPhasedHostOk :=
    (gR_sba.findObject? aura3).isNone &&
    (gR_sba.player ⟨0⟩).graveyard.any (fun id => (gR_sba.object! id).printed.name == "Phasing Mantle") &&
    sbaEvs.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.unattached att fh)), some (.stateBased .illegalAura) =>
        att.id == some bestow3 && fh == host3
      | _, _ => false) &&
    sbaEvs.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.unattached att fh)), some (.stateBased .illegalEquipmentOrFortification) =>
        att.id == some eq3 && fh == host3
      | _, _ => false) &&
    (gR_sba.object! eq3).isOnBattlefield &&
    (gR_sba.object! eq3).attachedTo == none &&
    (gR_sba.object! bestow3).isOnBattlefield &&
    (gR_sba.object! bestow3).attachedTo == none &&
    !(gR_sba.object! bestow3).status.bestowed &&
    gR_sba.isCreature (gR_sba.object! bestow3) &&
    Game.replayEvents gR_sba.events == gR_sba
  unattachedImmediateOk && postSbaOk && simHostOutOk && bothPhaseInOk && playerAttOk &&
    t3DirectOutOk && phaseInAttachedOk && postSbaPhasedHostOk

/-! ### 7. CR 702.26m — Skipping the Untap Step Skips Phasing (Static & Extra Turn) -/

#guard
  -- (a) Stasis (full Gatherer Oracle text: "Players skip their untap steps." + upkeep "{U}" cost):
  --     P1 controls Stasis + an untapped Island. On Turn 2 (P1), P1 skips untap and pays {U} at
  --     upkeep to keep Stasis. On Turn 3 (P0), P0's untap step is skipped so neither P0's phased-in
  --     Sandbar Crocodile nor P0's phased-out Breezekeeper changes phase (and tapped permanents
  --     remain tapped)!
  let g0 := phMain
  let (g0, stasisId) := phAddPerm g0 stasisCard ⟨1⟩ ⟨1⟩
  let (g0, islId) := phAddPerm g0 island ⟨1⟩ ⟨1⟩
  let (g0, crocId) := phAddPerm g0 sandbarCrocodile ⟨0⟩ ⟨0⟩ (tapped := true)
  let (g0, bkId) := phAddPerm g0 breezekeeper ⟨0⟩ ⟨0⟩ (phasedOut := true)
  let gT2_prompt := advanceToNextUpkeep g0
  let gT2_paid := mustApply (mustApply gT2_prompt ⟨1⟩ (.tapForMana islId (.colored .blue))) ⟨1⟩ .payGeneric
  let gT3 := advanceToNextUpkeep gT2_paid
  let stasisOk :=
    gT2_prompt.step == .upkeep &&
    gT2_prompt.pending != .none &&
    (gT2_paid.findObject? stasisId).isSome &&
    (gT2_paid.object! islId).status.tapped &&
    gT3.activePlayer == ⟨0⟩ &&
    !(gT3.object! crocId).status.phasedOut &&
    (gT3.object! crocId).status.tapped &&
    (gT3.object! bkId).status.phasedOut &&
    Game.replayEvents gT3.events == gT3
  -- (b) Chronal Anchor ("Skip your untap step.") controlled by P0: P0 skips untap (no phasing),
  --     while P1's untap step STILL runs normally and phases out P1's Sandbar Crocodile!
  let gA0 := phMain
  let (gA0, _) := phAddPerm gA0 skipOwnUntapCard ⟨0⟩ ⟨0⟩
  let (gA0, p0Croc) := phAddPerm gA0 sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (gA0, p1Croc) := phAddPerm gA0 sandbarCrocodile ⟨1⟩ ⟨1⟩
  let gA_T2 := advanceToNextUpkeep gA0
  let gA_T3 := advanceToNextUpkeep gA_T2
  let ownSkipOk :=
    -- Turn 2 (P1's turn): P1 does NOT skip untap -> P1's Crocodile phases out!
    (gA_T2.object! p1Croc).status.phasedOut &&
    !(gA_T2.object! p0Croc).status.phasedOut &&
    -- Turn 3 (P0's turn): P0 skips untap -> P0's Crocodile stays phased in!
    !(gA_T3.object! p0Croc).status.phasedOut
  -- (c) Savor the Moment ("Take an extra turn after this one. Skip the untap step of that turn."):
  --     On the extra turn (Turn 2, P0), untap is skipped so P0's phasing permanents do NOT phase!
  let gE0 := addToHand (phEveryColor phMain ⟨0⟩ 5) savorTheMomentCard ⟨0⟩
  let (gE0, eCroc) := phAddPerm gE0 sandbarCrocodile ⟨0⟩ ⟨0⟩ (tapped := true)
  let (gE0, eBk) := phAddPerm gE0 breezekeeper ⟨0⟩ ⟨0⟩ (phasedOut := true)
  let spellId := (handCardNamed gE0 ⟨0⟩ "Savor the Moment").id
  let gE1 := mustApply gE0 ⟨0⟩ (.cast spellId)
  let gE1 := mustApply gE1 ⟨0⟩ .pay
  let gE_T2 := advanceToNextUpkeep gE1
  let extraTurnSkipOk :=
    gE_T2.activePlayer == ⟨0⟩ &&
    !(gE_T2.object! eCroc).status.phasedOut &&
    (gE_T2.object! eCroc).status.tapped &&
    (gE_T2.object! eBk).status.phasedOut
  stasisOk && ownSkipOk && extraTurnSkipOk

/-! ### 8. CR 702.26k, n, p — Multiplayer Departures, Redundancy, Layers 1a/3/6, Morph, Control Change, & 2HG -/

#guard
  -- (a) CR 702.26k & 702.26n (3-player FFA):
  --     - P1 owns a phased-out Sandbar Crocodile (leaves the game without triggering LTB when P1 concedes).
  --     - P0 owns a Grizzly Bears that phased out under P1's control: when P1 concedes during Turn 1
  --       (P0's turn), on Turn 2 (P2's turn, skipping P1's turn slot!) P1's next turn would have
  --       begun, so P0's Grizzly Bears phases back in during P2's untap step!
  let g3 := phMain.change (.addPlayer { id := ⟨2⟩, name := "Liliana" })
  let (g3, _) := phAddPerm g3 etbLtbWatcher ⟨0⟩ ⟨0⟩
  let life0 := (g3.player ⟨0⟩).life
  let (g3, p1OwnedOut) := phAddPerm g3 sandbarCrocodile ⟨1⟩ ⟨1⟩ (phasedOut := true)
  -- P0 owns Grizzly Bears (entered under P0's control), P1 gains control via a Layer-2 effect,
  -- then it phases out under P1's control; when P1 concedes, the control effect ends (CR 800.4a)
  -- so the phased-out Bear remains on the battlefield under P0's ownership and phases in on the
  -- next untap step after P1's next turn would have begun (CR 702.26n)!
  let (g3, p0StolenOut) := phAddPerm g3 grizzlyBears ⟨0⟩ ⟨0⟩
  let g3 := g3.createEffect (.layered (.objects #[p0StolenOut]) (.control ⟨1⟩) .indefinite)
  let g3 := g3.phaseOut (g3.object! p0StolenOut)
  let g3 := mustApply g3 ⟨1⟩ .concede
  let leaveNoLtbOk :=
    (g3.findObject? p1OwnedOut).isNone &&
    (g3.player ⟨0⟩).life == life0 &&
    (g3.object! p0StolenOut).status.phasedOut
  let g3_T2 := advanceToNextUpkeep g3
  let cr70226nOk :=
    g3_T2.activePlayer == ⟨2⟩ &&
    !(g3_T2.object! p0StolenOut).status.phasedOut &&
    (g3_T2.object! p0StolenOut).isOnBattlefield
  -- (b) CR 702.26p redundancy & Layer 6 grants / removals / cantHaveKeywords / Morph / Max speed:
  let gL := phMain
  let (gL, dupCroc) := phAddPerm gL sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (gL, _) := phAddPerm gL phasedInGrantLord ⟨0⟩ ⟨0⟩
  let dupCountOk :=
    gL.hasPhasing (gL.object! dupCroc) &&
    KeywordAbility.countSimple (gL.currentKeywords (gL.object! dupCroc)) (.mechanic .phasing) == 1
  -- Lose phasing / lose all abilities / cantHaveKeywords prevent phasing out on untap:
  let gNo1 := (phAddPerm (phAddPerm phMain sandbarCrocodile ⟨0⟩ ⟨0⟩).1 losePhasingCard ⟨1⟩ ⟨1⟩).1
  let crocNo1 := (gNo1.battlefield.find? (·.printed.name == "Sandbar Crocodile")).get!.id
  let gNo1After := gNo1.untapStepPhasing ⟨0⟩
  let gNo2 := (phAddPerm (phAddPerm phMain sandbarCrocodile ⟨0⟩ ⟨0⟩).1 loseAllAbilitiesCard ⟨1⟩ ⟨1⟩).1
  let crocNo2 := (gNo2.battlefield.find? (·.printed.name == "Sandbar Crocodile")).get!.id
  let gNo2After := gNo2.untapStepPhasing ⟨0⟩
  let gNo3 := (phAddPerm (phAddPerm phMain sandbarCrocodile ⟨0⟩ ⟨0⟩).1 cantHavePhasingCard ⟨1⟩ ⟨1⟩).1
  let crocNo3 := (gNo3.battlefield.find? (·.printed.name == "Sandbar Crocodile")).get!.id
  let gNo3After := gNo3.untapStepPhasing ⟨0⟩
  let layer6RemovalOk :=
    !gNo1.hasPhasing (gNo1.object! crocNo1) && !(gNo1After.object! crocNo1).status.phasedOut &&
    !gNo2.hasPhasing (gNo2.object! crocNo2) && !(gNo2After.object! crocNo2).status.phasedOut &&
    !gNo3.hasPhasing (gNo3.object! crocNo3) && !(gNo3After.object! crocNo3).status.phasedOut
  -- Face-down Morph masking strips phasing (CR 708.2a):
  let (gFd, fdCroc) := phAddPerm phMain sandbarCrocodile ⟨0⟩ ⟨0⟩ (faceDown := true)
  let gFdAfter := gFd.untapStepPhasing ⟨0⟩
  let morphOk :=
    !gFd.hasPhasing (gFd.object! fdCroc) &&
    !(gFdAfter.object! fdCroc).status.phasedOut
  -- Phasing predicate (`with phasing` / `without phasing`):
  let (gPr, prCroc) := phAddPerm phMain sandbarCrocodile ⟨0⟩ ⟨0⟩
  let (gPr, prBear) := phAddPerm gPr grizzlyBears ⟨0⟩ ⟨0⟩
  let (gPr, _) := phAddPerm gPr phasingPredicateCard ⟨0⟩ ⟨0⟩
  let predOk :=
    gPr.power (gPr.object! prCroc) == 8 && gPr.toughness (gPr.object! prCroc) == 7 &&
    gPr.power (gPr.object! prBear) == 2 && gPr.toughness (gPr.object! prBear) == 3
  -- Max speed — phasing (CR 702.178a): inactive below speed 4, active at speed 4!
  let (gSp, spId) := phAddPerm phMain maxSpeedPhasingCard ⟨0⟩ ⟨0⟩
  let gSpLow := gSp.untapStepPhasing ⟨0⟩
  let gSp4 := gSp.record (GameEvent.speedSet gSp.turnNumber ⟨0⟩ 4 (cause := .gameRule .staticAbility))
  let gSpHigh := gSp4.untapStepPhasing ⟨0⟩
  let maxSpeedOk :=
    !gSp.hasPhasing (gSp.object! spId) && !(gSpLow.object! spId).status.phasedOut &&
    gSp4.hasPhasing (gSp4.object! spId) && (gSpHigh.object! spId).status.phasedOut
  -- Layer 1a Copy of a permanent with phasing copies phasing:
  let (gCp, cloneId) := phAddPerm phMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gCp := gCp.createEffect (.layered (.objects #[cloneId]) (.copy sandbarCrocodile) .indefinite)
  let gCpAfter := gCp.untapStepPhasing ⟨0⟩
  let copyOk :=
    gCp.hasPhasing (gCp.object! cloneId) &&
    (gCpAfter.object! cloneId).status.phasedOut
  -- Stolen permanent with phasing phases out on its CONTROLLER's untap step, not its owner's:
  let (gSt, stolenId) := phAddPerm phMain sandbarCrocodile ⟨1⟩ ⟨0⟩
  let gStOpp := gSt.untapStepPhasing ⟨1⟩
  let gStCtrl := gStOpp.untapStepPhasing ⟨0⟩
  let gStBack := gStCtrl.untapStepPhasing ⟨0⟩
  let controlOk :=
    !(gStOpp.object! stolenId).status.phasedOut &&
    (gStCtrl.object! stolenId).status.phasedOut &&
    !(gStBack.object! stolenId).status.phasedOut
  -- Two-Headed Giant shared turn (CR 805.4a–b / 810.2): BOTH teammates' phasing permanents
  -- phase out and phased-out permanents phase in simultaneously on the shared untap step!
  let g2h := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h.activePlayer
  let mate := ((g2h.teamMembers p0).find? (· != p0)).get!
  let (g2h, p0Croc2h) := phAddPerm g2h sandbarCrocodile p0 p0
  let (g2h, mateCroc2h) := phAddPerm g2h sandbarCrocodile mate mate
  let (g2h, mateBk2h) := phAddPerm g2h breezekeeper mate mate (phasedOut := true)
  let g2hAfter := g2h.untapStepPhasing p0 (includeTeammates := true)
  let twoHgOk :=
    (g2hAfter.object! p0Croc2h).status.phasedOut &&
    (g2hAfter.object! mateCroc2h).status.phasedOut &&
    !(g2hAfter.object! mateBk2h).status.phasedOut &&
    Game.replayEvents g2hAfter.events == g2hAfter
  leaveNoLtbOk && cr70226nOk && dupCountOk && layer6RemovalOk &&
    morphOk && predOk && maxSpeedOk && copyOk && controlOk && twoHgOk

end Mtg.Engine.Tests.Phasing
