import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `Unleash.lean` -/

section
/-!
# Unleash (CR 702.98)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.98 (`702.98a`):
- Parser, AST, `MechanicKeyword.unleash`, `Keyword.unleash`, `KeywordAbility.isCumulative`,
  `KeywordAbility.isUnleash`, `KeywordAbility.hasUnleash`, `KeywordAbility.unleashCount`,
  `KeywordAbility.isStackTransferableEtbKeyword`, `KeywordAbility.expand` (conditional
  `"can't block as long as it has a +1/+1 counter on it"` static ability with
  `ExpandedKeyword.hasCantBlock = false`), `KeywordAbility.displayOrder`, `HasTextChange`
  identity (CR 612.1 / 612.2 / 207.2a / 702.1), CR 122.1b non-keyword-counter guard, negative
  parse guards, and `renderFullOracle` structural `BEq CardDef` round-trips across standalone,
  reminder-text, inline, duplicate, noncreature, transforming DFC, Morph, static/global/tribal/
  Equipment/Aura/Emblem/token/mechanic-label (`Max speed —`, `Solved —`, `∞ —`)/Backup/temporary,
  triggered stack-spell, static spell, one-shot next-spell, keyword-predicate (`with` / `without
  unleash`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.98a core ETB replacement & blocking restriction semantics:
  - Interactive ETB choice (`Pending.chooseReplacement` with exact `[unleashPlusOneCounter 0,
    unleashDecline 0]`), accepted/declined via both `Action.chooseReplacement` and ergonomic
    `Action.accept` / `Action.decline`
  - Replacement-effect timing: no stack object, no priority window to respond or *Stifle*,
    choice made as permanent enters
  - Unleashed enters with 1 `+1/+1` counter, cannot block (`canBlock = false` and `declareBlockers`
    rejected), and can still attack; declined enters with 0 counters and CAN block
  - `0/0` Unleash creature survives CR 704.5f SBA when unleashed and dies when declined
  - CR 122.6 `+1/+1` counter-placement trigger reaction and post-Unleash ETB P/T visibility
  - Non-cast & noncreature entry paths (CR 702.98a `"this permanent"`): graveyard reanimation,
    blink (CR 400.7 fresh choice), library-to-battlefield, Flash on opponent's turn, single and
    multi-token creation, and noncreature Artifact / Enchantment / crewed Vehicle permanents
- CR 702.98a blocking restriction dynamics & official Gatherer rulings:
  - External `+1/+1` counter on a declined Unleash creature stops it from blocking
  - Non-`+1/+1` counters (`-1 / -1`, charge, shield, keyword counter) do NOT stop it from blocking
  - Removing `+1/+1` counters (or CR 704.5q `-1 / -1` annihilation) restores blocking legality,
    while keeping ≥ 1 `+1/+1` counter still prevents blocking
  - Gatherer ruling: adding a `+1/+1` counter to an Unleash creature that is already blocking
    does NOT remove it from combat
  - Layer 6 ability loss (`loseKeywords` / *Dress Down*) restores blocking while keeping counters;
    late Layer 6 grants restrict blocking without adding counters (and expire at cleanup CR 514.2)
  - CR 509.1c / 101.2 blocking requirements (`mustBeBlockedIfAble` / `mustBeBlockedByAll`) yield
    to Unleash's `"can't block"` restriction
- CR 113.2c cumulative multiple instances & CR 400.7a–b stack spell grants:
  - Duplicate printed `Unleash` and printed + battlefield static grant yielding independent `0`,
    `1`, or `2` `+1/+1` counters
  - CR 400.7a triggered stack-spell grant (indefinite persistence + CR 613.7b timestamp vs. *Dress Down*)
  - CR 400.7b static spell grant (`"Creature spells you cast have unleash."`, respecting source
    removal / phasing per CR 611.3a–b / 702.26f, no self-grant, and CR 613.7a timestamp)
  - CR 400.7a / 611.2a one-shot next-spell `.untilEndOfTurn` grant expiring cleanly at cleanup
- CR 614.12 / 616.1 ETB & counter-replacement interactions:
  - CR 616.1b control-change (`entersUnderControl`), CR 616.1c *Clone* (bidirectional & CR 707.2
    non-copied counters), CR 616.1d transforming DFCs (CR 712.11a / 712.15), CR 616.1e
    commutation with `entersTapped` / `Bloodthirst` / `Graft` / `Riot`, CR 616.1g *Doubling Season* /
    *Doc Samson* (single application across dual Unleash & non-commuting interactive choice) /
    *Solemnity* (`cantHaveCountersPutOn`, CR 101.2), and CR 614.12 *Dress Down* / animated-artifact
    / `cantHaveKeywords` lookahead
- Layers 1a/3/6, Morph (CR 708), Phasing (CR 702.26), `Max speed —` (CR 702.178b), multiplayer
  (3-player FFA incl. CR 800.4a departure & Two-Headed Giant CR 810.5 / 810.7 / 805.10d), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Unleash
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def ulMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ulEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def ulRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def ulIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def ulPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def ulResolveToReplacement (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none =>
          if g.stack.isEmpty then g
          else go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g 40

private def ulCastStart (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := ulPassTo g p
  let g1 := addToHand (ulEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  mustApply (mustApply g1 p (.cast cid)) p .pay

private def ulCastToReplacement (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  ulResolveToReplacement (ulCastStart g p card)

private def ulChooseUnleashYes (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .unleashPlusOneCounter _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def ulChooseUnleashNo (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .unleashDecline _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def ulCastUnleash (g : Game) (p : PlayerId) (card : CardDef) (unleash : Bool) : Game :=
  let gPrompt := ulCastToReplacement g p card
  let gDone := if unleash then ulChooseUnleashYes gPrompt p else ulChooseUnleashNo gPrompt p
  Idle.settle gDone 40

private def ulCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  Idle.settle (ulCastStart g p card) 50

private def ulCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := ulPassTo g p
  let g1 := addToHand (ulEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 50

private def ulCastTargetPermPrompt (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := ulPassTo g p
  let g1 := addToHand (ulEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  ulResolveToReplacement
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay)

private def ulCastTargetGyPrompt (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := ulPassTo g p
  let g1 := addToHand (ulEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  ulResolveToReplacement
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.card target))) p .pay)

private def ulAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "ulAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def ulToDeclareBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : Option PlayerId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let g2 := mustApply g1 g1.activePlayer (.declareAttackers attackerIds defender)
  skipToPending g2 .declareBlockers 20

private def ulBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

private def ulGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def ulHasUnleashPrompt (g : Game) : Bool :=
  match g.pending with
  | .chooseReplacement _ choices =>
    choices.size == 2 &&
      choices.any (fun c => match c.kind with | .unleashPlusOneCounter _ => true | _ => false) &&
      choices.any (fun c => match c.kind with | .unleashDecline _ => true | _ => false)
  | _ => false

-- Core iconic & synthetic Unleash test fixtures (Gatherer Oracle text)
private def ulRakdosCackler : CardDef :=
  fromOracle [
    "Rakdos Cackler Test", "{B/R}", "Creature — Devil", "1/1",
    "Unleash (You may have this creature enter with a +1/+1 counter on it. It can't block as long as it has a +1/+1 counter on it.)"
  ]

private def ulGoreHouse : CardDef :=
  fromOracle [
    "Gore-House Chainwalker Test", "{1}{R}", "Creature — Human Warrior", "2/1",
    "Unleash"
  ]

private def ulExava : CardDef :=
  fromOracle [
    "Exava, Rakdos Blood Witch Test", "{2}{B}{R}", "Legendary Creature — Human Cleric", "3/3",
    "First strike, haste",
    "Unleash",
    "Each other creature you control with a +1/+1 counter on it has haste."
  ]

private def ulCarnivalHellsteed : CardDef :=
  fromOracle [
    "Carnival Hellsteed Test", "{4}{B}{R}", "Creature — Nightmare Horse", "5/4",
    "First strike, haste",
    "Unleash"
  ]

private def ulInlineFirstStrikeUnleash : CardDef :=
  fromOracle [
    "Synthetic Striker Ul Test", "{2}{R}", "Creature — Human Warrior", "2/2",
    "First strike, unleash"
  ]

private def ulChaosImps : CardDef :=
  fromOracle [
    "Chaos Imps Test", "{4}{R}{R}", "Creature — Imp", "6/5",
    "Flying",
    "Unleash",
    "This creature has trample as long as it has a +1/+1 counter on it."
  ]

private def ulThrillKill : CardDef :=
  fromOracle [
    "Thrill-Kill Assassin Test", "{1}{B}", "Creature — Human Assassin", "1/2",
    "Deathtouch",
    "Unleash"
  ]

private def ulZeroZero : CardDef :=
  fromOracle [
    "Unleashed Ooze Test", "{1}{R}", "Creature — Ooze", "0/0",
    "Unleash"
  ]

private def ulFlash : CardDef :=
  fromOracle [
    "Ambush Devil Test", "{1}{R}", "Creature — Devil", "2/2",
    "Flash",
    "Unleash"
  ]

private def ulDoubleUnleash : CardDef :=
  fromOracle [
    "Double Rioter Test", "{2}{R}", "Creature — Devil", "2/2",
    "Unleash",
    "Unleash"
  ]

private def ulArtifact : CardDef :=
  fromOracle [
    "Unleashed Idol Test", "{2}", "Artifact",
    "Unleash"
  ]

private def ulVehicle : CardDef :=
  fromOracle [
    "Unleashed Chariot Test", "{2}", "Artifact — Vehicle", "3/3",
    "Unleash",
    "Crew 1"
  ]

private def ulEntersTapped : CardDef :=
  fromOracle [
    "Tapped Devil Test", "{1}{R}", "Creature — Devil", "2/2",
    "Unleash",
    "This creature enters tapped."
  ]

private def ulWithBloodthirst2 : CardDef :=
  fromOracle [
    "Thirsty Devil Test", "{2}{R}", "Creature — Devil", "2/2",
    "Unleash",
    "Bloodthirst 2"
  ]

private def ulWithGraft2 : CardDef :=
  fromOracle [
    "Grafted Devil Test", "{2}{R}", "Creature — Devil", "0/0",
    "Unleash",
    "Graft 2"
  ]

private def ulWithRiot : CardDef :=
  fromOracle [
    "Riotous Devil Test", "{2}{R}{G}", "Creature — Devil", "2/2",
    "Riot",
    "Unleash"
  ]

private def ulVanillaBear : CardDef :=
  fromOracle [
    "Vanilla Bear Ul Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def ulVanillaFlashBear : CardDef :=
  fromOracle [
    "Flash Bear Ul Test", "{1}{G}", "Creature — Bear", "2/2",
    "Flash"
  ]

private def ulVanillaGoblin : CardDef :=
  fromOracle [
    "Goblin Ul Test", "{R}", "Creature — Goblin", "2/2"
  ]

private def ulPlainArtifact : CardDef :=
  fromOracle [
    "Plain Relic Ul Test", "{1}", "Artifact"
  ]

private def ulAnimateArtifacts : CardDef :=
  fromOracle [
    "Animate Relics Ul Test", "{2}{U}", "Enchantment",
    "Artifacts are 2/2 creatures."
  ]

private def ulStaticLord : CardDef :=
  fromOracle [
    "Carnival Banner Ul Test", "{2}{R}", "Enchantment",
    "Creatures you control have unleash."
  ]

private def ulTribalLord : CardDef :=
  fromOracle [
    "Goblin Ringleader Ul Test", "{2}{R}", "Creature — Goblin", "2/2",
    "Goblin creatures you control have unleash."
  ]

private def ulEquipment : CardDef :=
  fromOracle [
    "Spiked Chain Ul Test", "{1}", "Artifact — Equipment",
    "Equipped creature has unleash.",
    "Equip {1}"
  ]

private def ulAuraGrant : CardDef :=
  fromOracle [
    "Carnival Mask Ul Test", "{R}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has unleash."
  ]

private def ulEmblem : CardDef :=
  fromOracle [
    "Rakdos Emblem Ul Test", "{2}{R}", "Sorcery",
    "You get an emblem with \"Creatures you control have unleash.\""
  ]

private def ulTempGrant : CardDef :=
  fromOracle [
    "Unleash Spark Test", "{R}", "Instant",
    "Target creature gains unleash until end of turn."
  ]

private def ulTokenMaker : CardDef :=
  fromOracle [
    "Create Devil Token Ul Test", "{1}{R}", "Sorcery",
    "Create a 1/1 red Devil creature token with unleash."
  ]

private def ulCloneCopyToken : CardDef :=
  fromOracle [
    "Duplicate Creature Ul Test", "{2}{U}", "Sorcery",
    "Create a token that's a copy of target creature."
  ]

private def ulTwoCopyTokens : CardDef :=
  fromOracle [
    "Double Duplicate Ul Test", "{3}{U}", "Sorcery",
    "Create two tokens that are copies of target creature you control."
  ]

private def ulMaxSpeed : CardDef :=
  fromOracle [
    "Nitro Devil Ul Test", "{1}{R}", "Creature — Devil", "2/2",
    "Max speed — Unleash"
  ]

private def ulSolvedCase : CardDef :=
  fromOracle [
    "Case of the Unleash Test", "{1}{R}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Unleash"
  ]

private def ulInfinity : CardDef :=
  fromOracle [
    "Infinite Carnival Ul Test", "{2}{R}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Infinite Carnival Ul Test.",
    "∞ — Unleash"
  ]

private def ulBackup : CardDef :=
  fromOracle [
    "Unleash Mentor Ul Test", "{2}{R}", "Creature — Human Warrior", "2/2",
    "Backup 1",
    "Unleash"
  ]

private def ulTriggeredSpellGrant : CardDef :=
  fromOracle [
    "Rakdos Patron Ul Test", "{3}{B}{R}", "Enchantment",
    "Whenever you cast a creature spell, it gains unleash."
  ]

private def ulStaticSpellGrant : CardDef :=
  fromOracle [
    "Riotous Stage Ul Test", "{2}{R}", "Enchantment",
    "Creature spells you cast have unleash."
  ]

private def ulStaticSpellGrantSelfCreature : CardDef :=
  fromOracle [
    "Self Stage Creature Ul Test", "{2}{R}", "Creature — Shaman", "2/2",
    "Creature spells you cast have unleash."
  ]

private def ulNextSpellGrant : CardDef :=
  fromOracle [
    "Next Spell Unleash Test", "{R}", "Sorcery",
    "The next creature spell you cast this turn has unleash."
  ]

private def ulMorph : CardDef :=
  fromOracle [
    "Veiled Devil Ul Test", "{2}{R}", "Creature — Devil", "3/3",
    "Unleash",
    "Morph {1}{R}"
  ]

private def ulDfcFront : CardDef :=
  fromOracle [
    "Front Devil DFC Test", "{2}{R}", "Creature — Devil", "2/2",
    "Unleash",
    "//",
    "Back Calm Spirit Test", "Creature — Spirit", "2/2",
    "Color indicator: Red",
    "Flying"
  ]

private def ulDfcBack : CardDef :=
  fromOracle [
    "Front Calm Human Test", "{2}{W}", "Creature — Human", "2/2",
    "//",
    "Back Unleash Demon Test", "Creature — Demon", "3/3",
    "Color indicator: Red",
    "Unleash"
  ]

private def ulPutPlusOne : CardDef :=
  fromOracle [
    "Boost Counter Ul Test", "{G}", "Instant",
    "Put a +1/+1 counter on target creature."
  ]

private def ulPutMinusOne : CardDef :=
  fromOracle [
    "Wither Counter Ul Test", "{B}", "Instant",
    "Put a -1/-1 counter on target creature."
  ]

private def ulPutCharge : CardDef :=
  fromOracle [
    "Charge Counter Ul Test", "{1}", "Instant",
    "Put a charge counter on target permanent."
  ]

private def ulPutShield : CardDef :=
  fromOracle [
    "Shield Counter Ul Test", "{W}", "Instant",
    "Put a shield counter on target creature."
  ]

private def ulPutFlyingCounter : CardDef :=
  fromOracle [
    "Flying Counter Ul Test", "{U}", "Instant",
    "Put a flying counter on target creature."
  ]

private def ulRemovePlusOne : CardDef :=
  fromOracle [
    "Strip Counter Ul Test", "{B}", "Instant",
    "Remove a +1/+1 counter from target creature."
  ]

private def ulLoseUnleash : CardDef :=
  fromOracle [
    "Calm Down Ul Test", "{W}", "Instant",
    "Target creature loses unleash until end of turn."
  ]

private def ulDressDown : CardDef :=
  fromOracle [
    "Dress Down Ul Test", "{1}{U}", "Enchantment",
    "Flash",
    "Creatures lose all abilities."
  ]

private def ulCantHaveUnleash : CardDef :=
  fromOracle [
    "Suppression Field Ul Test", "{1}{W}", "Enchantment",
    "Creatures you control can't have unleash."
  ]

private def ulWithUnleashPump : CardDef :=
  fromOracle [
    "Unleash Anthem Test", "{2}{R}", "Enchantment",
    "Creatures you control with unleash get +1/+1."
  ]

private def ulWithoutUnleashCantBlock : CardDef :=
  fromOracle [
    "Unleash Filter Test", "{2}{R}", "Enchantment",
    "Creatures without unleash can't block."
  ]

private def ulWithUnleashGainHaste : CardDef :=
  fromOracle [
    "Unleash Haste Dep Test", "{2}{R}", "Enchantment",
    "Creatures with unleash have haste."
  ]

private def ulMustBeBlocked : CardDef :=
  fromOracle [
    "Provoking Brute Ul Test", "{2}{G}", "Creature — Beast", "2/2",
    "This creature must be blocked if able."
  ]

private def ulLureSpell : CardDef :=
  fromOracle [
    "Taunting Challenge Ul Test", "{1}{G}{G}", "Sorcery",
    "All creatures able to block target creature this turn do so."
  ]

private def ulCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Ul Test", "{1}{G}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, draw a card."
  ]

private def ulPower2EtbWatcher : CardDef :=
  fromOracle [
    "Power Two Watcher Ul Test", "{2}{G}", "Enchantment",
    "Whenever a creature you control with power 2 or greater enters, draw a card."
  ]

private def ulReanimate : CardDef :=
  fromOracle [
    "Reanimate Ul Test", "{B}", "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def ulBlink : CardDef :=
  fromOracle [
    "Blink Ul Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def ulFromLibrary : CardDef :=
  fromOracle [
    "Summon From Library Ul Test", "{2}{G}", "Sorcery",
    "Search your library for a creature card, put it onto the battlefield, then shuffle."
  ]

private def ulClone : CardDef :=
  fromOracle [
    "Clone Ul Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Clone Ul Test enter as a copy of any creature on the battlefield."
  ]

private def ulUnleashClone : CardDef :=
  fromOracle [
    "Unleashed Clone Test", "{3}{U}", "Creature — Shapeshifter", "1/1",
    "Unleash",
    "You may have Unleashed Clone Test enter as a copy of any creature on the battlefield."
  ]

private def ulDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Ul Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def ulDocSamson : CardDef :=
  fromOracle [
    "Hardened Scales Ul Test", "{G}", "Enchantment",
    "If you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead."
  ]

private def ulSolemnity : CardDef :=
  fromOracle [
    "Solemnity Ul Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def ulRootMaze : CardDef :=
  fromOracle [
    "Root Maze Ul Test", "{G}", "Enchantment",
    "Creatures enter tapped."
  ]

private def ulDestroyPerm : CardDef :=
  fromOracle [
    "Vindicate Ul Test", "{1}{W}{B}", "Instant",
    "Destroy target permanent."
  ]

private def ulPhaseOut : CardDef :=
  fromOracle [
    "Slip Out Ul Test", "{U}", "Instant",
    "Target permanent phases out."
  ]

private def ulShock1 : CardDef :=
  fromOracle [
    "Ping Ul Test", "{R}", "Instant",
    "Ping Ul Test deals 1 damage to any target."
  ]

private def ulCounterspell : CardDef :=
  fromOracle [
    "Counterspell Ul Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def ulStifle : CardDef :=
  fromOracle [
    "Stifle Ul Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

-- ============================================================================
-- 1. Parser, AST, Expansion, HasTextChange, Negative Guards & Round-Trips
-- ============================================================================

#guard
  -- AST, MechanicKeyword, KeywordAbility helpers, expansion, CR 122.1b & HasTextChange
  MechanicKeyword.unleash.oracleName == "unleash" &&
  MechanicKeyword.ofName? "unleash" == some .unleash &&
  MechanicKeyword.ofName? "unleashed" == none &&
  SimpleKeyword.ofName? "Unleash" == some (.mechanic .unleash) &&
  Keyword.unleash == .simple (.mechanic .unleash) &&
  Keyword.unleash.isCumulative &&
  KeywordAbility.isUnleash Keyword.unleash &&
  !KeywordAbility.isUnleash Keyword.flying &&
  KeywordAbility.hasUnleash #[Keyword.unleash] &&
  !KeywordAbility.hasUnleash #[Keyword.flying] &&
  KeywordAbility.unleashCount #[Keyword.unleash, Keyword.flying, Keyword.unleash] == 2 &&
  KeywordAbility.isStackTransferableEtbKeyword Keyword.unleash &&
  KeywordAbility.merge #[Keyword.unleash] #[Keyword.unleash] == #[Keyword.unleash, Keyword.unleash] &&
  Keyword.unleash.matchesTag (.simple (.mechanic .unleash)) &&
  (KeywordAbility.expand Keyword.unleash).staticAbilities.size == 1 &&
  !(KeywordAbility.expand Keyword.unleash).hasCantBlock &&
  (KeywordAbility.expand Keyword.unleash).triggeredAbilities.isEmpty &&
  (KeywordAbility.expand Keyword.unleash).activatedAbilities.isEmpty &&
  CounterKind.all.all (fun k => k.grantedKeyword? != some Keyword.unleash) &&
  HasTextChange.applyTextChanges #[.replaceColorWord .red .blue, .replaceCreatureType .goblin .elf] Keyword.unleash == Keyword.unleash &&
  -- Iconic cards parse cleanly with expected keywords & zero modelling errors
  ulRakdosCackler.keywords == #[Keyword.unleash] &&
  ulGoreHouse.keywords == #[Keyword.unleash] &&
  ulExava.keywords == #[Keyword.firstStrike, Keyword.haste, Keyword.unleash] &&
  ulCarnivalHellsteed.subtypes.map (·.englishName) == #["Nightmare", "Horse"] &&
  ulCarnivalHellsteed.keywords == #[Keyword.firstStrike, Keyword.haste, Keyword.unleash] &&
  ulInlineFirstStrikeUnleash.keywords == #[Keyword.firstStrike, Keyword.unleash] &&
  ulChaosImps.keywords == #[Keyword.flying, Keyword.unleash] &&
  ulThrillKill.keywords == #[Keyword.deathtouch, Keyword.unleash] &&
  ulDoubleUnleash.keywords == #[Keyword.unleash, Keyword.unleash] &&
  ulArtifact.keywords == #[Keyword.unleash] &&
  ulVehicle.keywords == #[Keyword.unleash, .crew 1] &&
  -- Negative parse guards: non-keyword words/numbers do not parse as Unleash
  (parseOracleCard "Bad Unleash 1\n{R}\nCreature — Devil\n1/1\nUnleash 2").toOption.all
    (fun c => c.modellingError?.isSome || !KeywordAbility.hasUnleash c.keywords) &&
  (parseOracleCard "Bad Unleash 2\n{R}\nCreature — Devil\n1/1\nUnleashed").toOption.all
    (fun c => c.modellingError?.isSome || !KeywordAbility.hasUnleash c.keywords) &&
  -- Canonical ToOracle round-trips across every fixture form
  [ulRakdosCackler, ulGoreHouse, ulExava, ulCarnivalHellsteed, ulInlineFirstStrikeUnleash, ulChaosImps, ulThrillKill,
   ulZeroZero, ulFlash, ulDoubleUnleash, ulArtifact, ulVehicle, ulEntersTapped,
   ulWithBloodthirst2, ulWithGraft2, ulWithRiot, ulStaticLord, ulTribalLord,
   ulEquipment, ulAuraGrant, ulEmblem, ulTempGrant, ulTokenMaker, ulMaxSpeed,
   ulSolvedCase, ulInfinity, ulBackup, ulTriggeredSpellGrant, ulStaticSpellGrant,
   ulNextSpellGrant, ulMorph, ulDfcFront, ulDfcBack, ulLoseUnleash, ulCantHaveUnleash,
   ulWithUnleashPump, ulWithoutUnleashCantBlock, ulWithUnleashGainHaste].all ulRoundtripOk

-- ============================================================================
-- 2. Core CR 702.98a ETB Replacement & Blocking Restriction Semantics
-- ============================================================================

#guard
  -- (i) Replacement timing & explicit chooseReplacement vs. ergonomic accept/decline:
  -- Casting Rakdos Cackler resolves to Pending.chooseReplacement with exact 2 Unleash choices;
  -- no stack trigger is created (cannot be Stifled), choice happens on resolution (too late
  -- for Counterspell), unleashed enters 2/2 with 1 counter and can't block (canBlock = false,
  -- declareBlockers rejected) yet CAN attack, while declined enters 1/1 with 0 counters and CAN block.
  let gStart := ulCastStart ulMain ⟨0⟩ ulRakdosCackler
  -- Opponent passes priority -> spell begins resolving -> Unleash replacement prompt opens
  let gPrompt := ulResolveToReplacement gStart
  let promptOk := ulHasUnleashPrompt gPrompt && gPrompt.waitingTriggers.isEmpty
  -- Branch A: accept via explicit Action.chooseReplacement
  let gYes := Idle.settle (ulChooseUnleashYes gPrompt ⟨0⟩) 40
  let cackYes := namedPermanent gYes "Rakdos Cackler Test"
  let yesEntryOk :=
    gYes.stack.isEmpty && gYes.waitingTriggers.isEmpty &&
    cackYes.status.plusOnePlusOne == 1 &&
    gYes.power cackYes == 2 && gYes.toughness cackYes == 2
  -- Branch B: accept via ergonomic Action.accept
  let gAcc := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  let cackAcc := namedPermanent gAcc "Rakdos Cackler Test"
  let acceptOk := cackAcc.status.plusOnePlusOne == 1 && gAcc.power cackAcc == 2
  -- Branch C: decline via explicit Action.chooseReplacement AND via ergonomic Action.decline
  let gNo := Idle.settle (ulChooseUnleashNo gPrompt ⟨0⟩) 40
  let cackNo := namedPermanent gNo "Rakdos Cackler Test"
  let gDec := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let cackDec := namedPermanent gDec "Rakdos Cackler Test"
  let noEntryOk :=
    gNo.stack.isEmpty && gNo.waitingTriggers.isEmpty &&
    cackNo.status.plusOnePlusOne == 0 &&
    gNo.power cackNo == 1 && gNo.toughness cackNo == 1 &&
    cackDec.status.plusOnePlusOne == 0
  -- Attacking: unleashed creature CAN still attack next turn and deal 2 damage!
  let gP0Next := ulAdvanceToMainOf gYes ⟨0⟩
  let gAtk := ulToDeclareBlockers gP0Next #[(namedPermanent gP0Next "Rakdos Cackler Test").id]
  let gNoBlk := mustApply gAtk ⟨1⟩ (.declareBlockers #[])
  let gAfterAtk := skipTo gNoBlk .postcombatMain 40
  let canAttackOk := (gAfterAtk.player ⟨1⟩).life == 18
  -- Blocking: on P1's turn, P1 attacks with Vanilla Bear;
  -- unleashed Rakdos Cackler CANNOT block (canBlock = false, declareBlockers fails),
  -- whereas declined Rakdos Cackler CAN block (canBlock = true, declareBlockers succeeds).
  let gYesWithOpp := addPermanent gYes ulVanillaBear ⟨1⟩ ⟨1⟩
  let gYesP1 := ulAdvanceToMainOf gYesWithOpp ⟨1⟩
  let oppBearYes := (namedPermanent gYesP1 "Vanilla Bear Ul Test").id
  let gYesBlkStep := ulToDeclareBlockers gYesP1 #[oppBearYes]
  let cackYesBlk := namedPermanent gYesBlkStep "Rakdos Cackler Test"
  let yesCantBlockOk :=
    !gYesBlkStep.canBlock cackYesBlk (gYesBlkStep.object! oppBearYes) &&
    ulIsErr (gYesBlkStep.applyAction ⟨0⟩ (.declareBlockers #[(cackYesBlk.id, oppBearYes)]))
  let gNoWithOpp := addPermanent gNo ulVanillaBear ⟨1⟩ ⟨1⟩
  let gNoP1 := ulAdvanceToMainOf gNoWithOpp ⟨1⟩
  let oppBearNo := (namedPermanent gNoP1 "Vanilla Bear Ul Test").id
  let gNoBlkStep := ulToDeclareBlockers gNoP1 #[oppBearNo]
  let cackNoBlk := namedPermanent gNoBlkStep "Rakdos Cackler Test"
  let noCanBlockOk :=
    gNoBlkStep.canBlock cackNoBlk (gNoBlkStep.object! oppBearNo) &&
    match gNoBlkStep.applyAction ⟨0⟩ (.declareBlockers #[(cackNoBlk.id, oppBearNo)]) with
    | .ok gBlocked =>
      (gBlocked.object! cackNoBlk.id).status.blocking == #[oppBearNo]
    | .error _ => false
  -- Counterspell still works BEFORE resolution, while Stifle has no trigger to target
  let gCtr0 := addToHand (ulEveryColor gStart ⟨1⟩ 4) ulCounterspell ⟨1⟩
  let gCtr1 := mustApply gCtr0 ⟨0⟩ .pass
  let spId := gCtr1.stack[0]!.objectId
  let ctrCid := (handCardNamed gCtr1 ⟨1⟩ "Counterspell Ul Test").id
  let gCtr2 := Idle.settle (mustApply (mustApply (mustApply gCtr1 ⟨1⟩ (.cast ctrCid)) ⟨1⟩ (.target (.card spId))) ⟨1⟩ .pay) 40
  let counterOk := !ulBfHas gCtr2 "Rakdos Cackler Test" && ulGyHas gCtr2 ⟨0⟩ "Rakdos Cackler Test"
  let gStifle0 := addToHand (ulEveryColor gYes ⟨1⟩ 4) ulStifle ⟨1⟩
  let stCid := (handCardNamed gStifle0 ⟨1⟩ "Stifle Ul Test").id
  let stifleFail := ulIsErr (gStifle0.applyAction ⟨1⟩ (.cast stCid))
  promptOk && yesEntryOk && acceptOk && noEntryOk && canAttackOk &&
    yesCantBlockOk && noCanBlockOk && counterOk && stifleFail

#guard
  -- (ii) 0/0 Unleash survival boundary (CR 704.5f), CR 122.6 counter trigger, & post-Unleash ETB P/T:
  -- 0/0 Unleashed Ooze survives as 1/1 when unleashed and dies to 0-toughness SBA when declined.
  let gSurv := ulCastUnleash ulMain ⟨0⟩ ulZeroZero true
  let gDie := ulCastUnleash ulMain ⟨0⟩ ulZeroZero false
  let zeroZeroOk :=
    ulBfHas gSurv "Unleashed Ooze Test" &&
    (namedPermanent gSurv "Unleashed Ooze Test").status.plusOnePlusOne == 1 &&
    !ulBfHas gDie "Unleashed Ooze Test" && ulGyHas gDie ⟨0⟩ "Unleashed Ooze Test"
  -- CR 122.6 counter-placement trigger + power-2-or-greater ETB watcher both fire ONLY when unleashed!
  let gWatch0 := addPermanent (addPermanent ulMain ulCounterWatcher ⟨0⟩ ⟨0⟩) ulPower2EtbWatcher ⟨0⟩ ⟨0⟩
  let h0 := (gWatch0.player ⟨0⟩).hand.size
  let gWatchYes := ulCastUnleash gWatch0 ⟨0⟩ ulRakdosCackler true
  let gWatchNo := ulCastUnleash gWatch0 ⟨0⟩ ulRakdosCackler false
  let watchersOk :=
    (gWatchYes.player ⟨0⟩).hand.size == h0 + 2 &&
    (gWatchNo.player ⟨0⟩).hand.size == h0
  zeroZeroOk && watchersOk

#guard
  -- (iii) Origin independence & noncreature permanents (CR 702.98a "this permanent"):
  -- Graveyard reanimation, blink (CR 400.7 fresh choice), library-to-battlefield, Flash on
  -- opponent's turn, single & multi-token creation, noncreature Artifact, and crewed Vehicle!
  -- (a) Graveyard reanimation
  let gGy0 := addToGraveyard ulMain ulRakdosCackler ⟨0⟩
  let cackGy := namedGraveyardCard gGy0 ⟨0⟩ "Rakdos Cackler Test"
  let gGyPrompt := ulCastTargetGyPrompt gGy0 ⟨0⟩ ulReanimate cackGy.id
  let gGyYes := Idle.settle (ulChooseUnleashYes gGyPrompt ⟨0⟩) 40
  let reanimOk := ulHasUnleashPrompt gGyPrompt && (namedPermanent gGyYes "Rakdos Cackler Test").status.plusOnePlusOne == 1
  -- (b) Blink (CR 400.7): unleashed creature blinked can now decline -> 0 counters and CAN block!
  let gBlinkPrompt := ulCastTargetPermPrompt gGyYes ⟨0⟩ ulBlink (namedPermanent gGyYes "Rakdos Cackler Test").id
  let gBlinkNo := Idle.settle (ulChooseUnleashNo gBlinkPrompt ⟨0⟩) 40
  let blinkOk := ulHasUnleashPrompt gBlinkPrompt && (namedPermanent gBlinkNo "Rakdos Cackler Test").status.plusOnePlusOne == 0
  -- (c) Library-to-battlefield search
  let gLib0 := addToLibraryTop ulMain ulRakdosCackler ⟨0⟩
  let libObjId := (gLib0.player ⟨0⟩).library.back!
  let gLib1 := ulCastStart gLib0 ⟨0⟩ ulFromLibrary
  let gLibSearch := mustApply (mustApply gLib1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gLibPick :=
    match gLibSearch.pending with
    | .resolutionChoice _ _ => mustApply gLibSearch ⟨0⟩ (.choosePermanents #[libObjId])
    | _ => gLibSearch
  let gLibPrompt := ulResolveToReplacement gLibPick
  let gLibYes := Idle.settle (ulChooseUnleashYes gLibPrompt ⟨0⟩) 40
  let libraryOk := ulHasUnleashPrompt gLibPrompt && (namedPermanent gLibYes "Rakdos Cackler Test").status.plusOnePlusOne == 1
  -- (d) Flash on opponent's turn: declined can block immediately, unleashed cannot!
  let gOppTurn := ulAdvanceToMainOf (addPermanent ulMain ulVanillaBear ⟨1⟩ ⟨1⟩) ⟨1⟩
  let oppBearId := (namedPermanent gOppTurn "Vanilla Bear Ul Test").id
  let gOppAtk := skipToPending gOppTurn .declareAttackers 40
  let gOppDeclared := mustApply gOppAtk ⟨1⟩ (.declareAttackers #[oppBearId] none)
  let gFlashYes := ulCastUnleash gOppDeclared ⟨0⟩ ulFlash true
  let gFlashNo := ulCastUnleash gOppDeclared ⟨0⟩ ulFlash false
  let gFlashYesBlk := skipToPending gFlashYes .declareBlockers 20
  let gFlashNoBlk := skipToPending gFlashNo .declareBlockers 20
  let flashOk :=
    !gFlashYesBlk.canBlock (namedPermanent gFlashYesBlk "Ambush Devil Test") (gFlashYesBlk.object! oppBearId) &&
    gFlashNoBlk.canBlock (namedPermanent gFlashNoBlk "Ambush Devil Test") (gFlashNoBlk.object! oppBearId)
  -- (e) Token creation: single token with Unleash AND two token copies with independent choices!
  let gTokPrompt := ulCastToReplacement ulMain ⟨0⟩ ulTokenMaker
  let gTokYes := Idle.settle (ulChooseUnleashYes gTokPrompt ⟨0⟩) 40
  let tokObj := (gTokYes.permanentsOf ⟨0⟩).find? (·.printed.isToken) |>.get!
  let gTwoBase := ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler false
  let origCackId := (namedPermanent gTwoBase "Rakdos Cackler Test").id
  let gTwoP1 := ulCastTargetPermPrompt gTwoBase ⟨0⟩ ulTwoCopyTokens origCackId
  let gTwoP2 := ulResolveToReplacement (ulChooseUnleashYes gTwoP1 ⟨0⟩)
  let gTwoDone := Idle.settle (ulChooseUnleashNo gTwoP2 ⟨0⟩) 40
  let copyToks := (gTwoDone.permanentsOf ⟨0⟩).filter (·.printed.isToken)
  let tokenOk :=
    ulHasUnleashPrompt gTokPrompt && tokObj.status.plusOnePlusOne == 1 && gTokYes.hasUnleash tokObj &&
    ulHasUnleashPrompt gTwoP1 && ulHasUnleashPrompt gTwoP2 &&
    copyToks.size == 2 &&
    copyToks.any (·.status.plusOnePlusOne == 1) && copyToks.any (·.status.plusOnePlusOne == 0)
  -- (f) Noncreature Artifact & Vehicle (crewed after entering unleashed vs. declined):
  let gArtYes := ulCastUnleash ulMain ⟨0⟩ ulArtifact true
  let gArtNo := ulCastUnleash ulMain ⟨0⟩ ulArtifact false
  let artOk :=
    (namedPermanent gArtYes "Unleashed Idol Test").status.plusOnePlusOne == 1 &&
    !gArtYes.isCreature (namedPermanent gArtYes "Unleashed Idol Test") &&
    (namedPermanent gArtNo "Unleashed Idol Test").status.plusOnePlusOne == 0
  let gVehBase := addPermanent (addPermanent ulMain ulVanillaBear ⟨0⟩ ⟨0⟩) ulVanillaGoblin ⟨1⟩ ⟨1⟩
  let gVehYes := ulCastUnleash gVehBase ⟨0⟩ ulVehicle true
  let gVehNo := ulCastUnleash gVehBase ⟨0⟩ ulVehicle false
  let crewAndCheck (gV : Game) : Bool :=
    let gP1 := ulAdvanceToMainOf gV ⟨1⟩
    let oppId := (namedPermanent gP1 "Goblin Ul Test").id
    let gAtk := mustApply (skipToPending gP1 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[oppId] none)
    let gP0Prio := ulPassTo gAtk ⟨0⟩
    let vehId := (namedPermanent gP0Prio "Unleashed Chariot Test").id
    let bearId := (namedPermanent gP0Prio "Vanilla Bear Ul Test").id
    let gCrew0 := mustApply gP0Prio ⟨0⟩ (.activate vehId 0)
    let gCrew1 := mustApply gCrew0 ⟨0⟩ (.choosePermanents #[bearId])
    let gCrewDone := Idle.settle gCrew1 20
    let gBlk := skipToPending gCrewDone .declareBlockers 20
    gBlk.isCreature (gBlk.object! vehId) && gBlk.canBlock (gBlk.object! vehId) (gBlk.object! oppId)
  let vehicleOk := !crewAndCheck gVehYes && crewAndCheck gVehNo
  reanimOk && blinkOk && libraryOk && flashOk && tokenOk && artOk && vehicleOk

-- ============================================================================
-- 3. Blocking Restriction Dynamics & Official Gatherer Rulings
-- ============================================================================

#guard
  -- (i) External +1/+1 counter on declined Unleash stops blocking; non-+1/+1 counters do NOT!
  let g0 := addPermanent (ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler false) ulVanillaBear ⟨1⟩ ⟨1⟩
  let cackId := (namedPermanent g0 "Rakdos Cackler Test").id
  let gWithPlus1 := ulCastTargetPerm g0 ⟨0⟩ ulPutPlusOne cackId
  let gWithCharge := ulCastTargetPerm g0 ⟨0⟩ ulPutCharge cackId
  let gWithShield := ulCastTargetPerm g0 ⟨0⟩ ulPutShield cackId
  let gWithFlyCnt := ulCastTargetPerm g0 ⟨0⟩ ulPutFlyingCounter cackId
  let checkCanBlockOnP1Turn (gS : Game) : Bool :=
    let gP1 := ulAdvanceToMainOf gS ⟨1⟩
    let oppId := (namedPermanent gP1 "Vanilla Bear Ul Test").id
    let gBlk := ulToDeclareBlockers gP1 #[oppId]
    gBlk.canBlock (gBlk.object! cackId) (gBlk.object! oppId)
  let extCounterOk :=
    checkCanBlockOnP1Turn g0 &&
    !checkCanBlockOnP1Turn gWithPlus1 &&
    checkCanBlockOnP1Turn gWithCharge &&
    checkCanBlockOnP1Turn gWithShield &&
    checkCanBlockOnP1Turn gWithFlyCnt
  -- (ii) Removing +1/+1 counter restores blocking; 2 counters -> remove 1 still can't -> remove 2nd CAN!
  let gU1 := addPermanent (ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler true) ulVanillaBear ⟨1⟩ ⟨1⟩
  let u1Id := (namedPermanent gU1 "Rakdos Cackler Test").id
  let gU2 := ulCastTargetPerm gU1 ⟨0⟩ ulPutPlusOne u1Id -- now has 2 +1/+1 counters
  let gU2Rem1 := ulCastTargetPerm gU2 ⟨0⟩ ulRemovePlusOne u1Id -- still 1 counter
  let gU2Rem2 := ulCastTargetPerm gU2Rem1 ⟨0⟩ ulRemovePlusOne u1Id -- 0 counters
  let checkU1 (gS : Game) : Bool :=
    let gP1 := ulAdvanceToMainOf gS ⟨1⟩
    let oppId := (namedPermanent gP1 "Vanilla Bear Ul Test").id
    let gBlk := ulToDeclareBlockers gP1 #[oppId]
    gBlk.canBlock (gBlk.object! u1Id) (gBlk.object! oppId)
  let removeRestoresOk := !checkU1 gU1 && !checkU1 gU2Rem1 && checkU1 gU2Rem2
  -- (iii) CR 704.5q -1/-1 counter annihilation removes +1/+1 counter and restores blocking!
  let gAnn0 := ulCastTargetPerm gU1 ⟨0⟩ ulPutMinusOne u1Id
  let annihilateOk := (gAnn0.object! u1Id).status.plusOnePlusOne == 0 && checkU1 gAnn0
  -- (iv) Official Gatherer ruling: putting a +1/+1 counter on an Unleash creature that is ALREADY
  -- blocking does NOT remove it from combat; it stays blocking and deals boosted damage!
  let gAlrP1 := ulAdvanceToMainOf g0 ⟨1⟩
  let oppIdAlr := (namedPermanent gAlrP1 "Vanilla Bear Ul Test").id
  let gAlrBlkStep := ulToDeclareBlockers gAlrP1 #[oppIdAlr]
  let gAlrBlocked := mustApply gAlrBlkStep ⟨0⟩ (.declareBlockers #[(cackId, oppIdAlr)])
  let gAlrPumped := ulCastTargetPerm gAlrBlocked ⟨0⟩ ulPutPlusOne cackId
  let stillBlockingMidCombat :=
    (gAlrPumped.object! cackId).status.plusOnePlusOne == 1 &&
    (gAlrPumped.object! cackId).status.blocking == #[oppIdAlr]
  let gAlrAfterCombat := skipTo gAlrPumped .postcombatMain 40
  -- Both 2/2s traded in combat (P0 took 0 combat damage; opp's 2/2 died to boosted 2/2 Cackler!)
  let alreadyBlockingOk :=
    stillBlockingMidCombat &&
    (gAlrAfterCombat.player ⟨0⟩).life == 20 &&
    !ulBfHas gAlrAfterCombat "Vanilla Bear Ul Test"
  -- (v) Losing Unleash in Layer 6 restores blocking (keeping +1/+1 counter); late Layer 6 grant
  -- to a creature that already has a +1/+1 counter prevents blocking (and expires at cleanup)!
  let gLostP1 := ulAdvanceToMainOf gU1 ⟨1⟩
  let gLost := ulCastTargetPerm gLostP1 ⟨0⟩ ulLoseUnleash u1Id
  let oppIdLost := (namedPermanent gLost "Vanilla Bear Ul Test").id
  let gLostBlk := ulToDeclareBlockers gLost #[oppIdLost]
  let loseUnleashOk :=
    (gLostBlk.object! u1Id).status.plusOnePlusOne == 1 &&
    !gLostBlk.hasUnleash (gLostBlk.object! u1Id) &&
    gLostBlk.canBlock (gLostBlk.object! u1Id) (gLostBlk.object! oppIdLost)
  let gLateBase := addPermanent (addPermanent ulMain ulVanillaBear ⟨0⟩ ⟨0⟩) ulVanillaGoblin ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent gLateBase "Vanilla Bear Ul Test").id
  let gLateCnt := ulCastTargetPerm gLateBase ⟨0⟩ ulPutPlusOne bearId
  let gLateP1 := ulAdvanceToMainOf gLateCnt ⟨1⟩
  let gLateGrant := ulCastTargetPerm gLateP1 ⟨0⟩ ulTempGrant bearId
  let oppGobId := (namedPermanent gLateGrant "Goblin Ul Test").id
  let gLateBlk := ulToDeclareBlockers gLateGrant #[oppGobId]
  -- Next P1 turn after cleanup expiry -> can block again!
  let gLateNextP1 := ulAdvanceToMainOf (ulAdvanceToMainOf gLateGrant ⟨0⟩) ⟨1⟩
  let gLateNextBlk := ulToDeclareBlockers gLateNextP1 #[oppGobId]
  let lateGrantOk :=
    (gLateBlk.object! bearId).status.plusOnePlusOne == 1 &&
    gLateBlk.hasUnleash (gLateBlk.object! bearId) &&
    !gLateBlk.canBlock (gLateBlk.object! bearId) (gLateBlk.object! oppGobId) &&
    !gLateNextBlk.hasUnleash (gLateNextBlk.object! bearId) &&
    gLateNextBlk.canBlock (gLateNextBlk.object! bearId) (gLateNextBlk.object! oppGobId)
  -- (vi) CR 509.1c / 101.2: "can't block" overrides "must be blocked if able" & "all creatures able to block it do so"
  let checkReqExempt (attackerCard : CardDef) (lureSpell : Bool) (unleash : Bool) : Bool :=
    let gR0 := addPermanent (ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler unleash) attackerCard ⟨1⟩ ⟨1⟩
    let gRP1 := ulAdvanceToMainOf gR0 ⟨1⟩
    let atkId := (namedPermanent gRP1 attackerCard.name).id
    let gRLured := if lureSpell then ulCastTargetPerm gRP1 ⟨1⟩ ulLureSpell atkId else gRP1
    let gRBlk := ulToDeclareBlockers gRLured #[atkId]
    match gRBlk.applyAction ⟨0⟩ (.declareBlockers #[]) with
    | .ok _ => unleash
    | .error _ => !unleash
  let reqOk :=
    checkReqExempt ulMustBeBlocked false true && checkReqExempt ulMustBeBlocked false false &&
    checkReqExempt ulVanillaBear true true && checkReqExempt ulVanillaBear true false
  extCounterOk && removeRestoresOk && annihilateOk && alreadyBlockingOk &&
    loseUnleashOk && lateGrantOk && reqOk

-- ============================================================================
-- 4. CR 113.2c Cumulative Multiple Instances & CR 400.7a–b Stack Spell Grants
-- ============================================================================

#guard
  -- (i) Printed duplicate Unleash (2 instances) -> 0, 1 (accept+decline / decline+accept), or 2 counters!
  let gP1 := ulCastToReplacement ulMain ⟨0⟩ ulDoubleUnleash
  let gYesP2 := ulResolveToReplacement (ulChooseUnleashYes gP1 ⟨0⟩)
  let gNoP2 := ulResolveToReplacement (ulChooseUnleashNo gP1 ⟨0⟩)
  let g2 := Idle.settle (ulChooseUnleashYes gYesP2 ⟨0⟩) 40
  let g1a := Idle.settle (ulChooseUnleashNo gYesP2 ⟨0⟩) 40
  let g1b := Idle.settle (ulChooseUnleashYes gNoP2 ⟨0⟩) 40
  let g0 := Idle.settle (ulChooseUnleashNo gNoP2 ⟨0⟩) 40
  let dupOk :=
    ulHasUnleashPrompt gP1 && ulHasUnleashPrompt gYesP2 && ulHasUnleashPrompt gNoP2 &&
    (namedPermanent g2 "Double Rioter Test").status.plusOnePlusOne == 2 &&
    (namedPermanent g1a "Double Rioter Test").status.plusOnePlusOne == 1 &&
    (namedPermanent g1b "Double Rioter Test").status.plusOnePlusOne == 1 &&
    (namedPermanent g0 "Double Rioter Test").status.plusOnePlusOne == 0
  -- (ii) Printed Unleash + battlefield static grant -> 2 independent choices -> up to 2 counters!
  let gStBase := addPermanent ulMain ulStaticLord ⟨0⟩ ⟨0⟩
  let gStP1 := ulCastToReplacement gStBase ⟨0⟩ ulRakdosCackler
  let gStP2 := ulResolveToReplacement (ulChooseUnleashYes gStP1 ⟨0⟩)
  let gSt2 := Idle.settle (ulChooseUnleashYes gStP2 ⟨0⟩) 40
  let printedPlusLordOk :=
    ulHasUnleashPrompt gStP1 && ulHasUnleashPrompt gStP2 &&
    (namedPermanent gSt2 "Rakdos Cackler Test").status.plusOnePlusOne == 2
  -- (iii) CR 400.7a triggered stack-spell grant ("Whenever you cast a creature spell, it gains unleash."):
  -- Creature enters with Unleash choice AND keeps Unleash indefinitely on the battlefield;
  -- exact CR 613.7b timestamp ordering vs. Dress Down!
  let gTrigBase := addPermanent (addPermanent ulMain ulTriggeredSpellGrant ⟨0⟩ ⟨0⟩) ulVanillaGoblin ⟨1⟩ ⟨1⟩
  let gTrigYes := ulCastUnleash gTrigBase ⟨0⟩ ulVanillaBear true
  let trigBearId := (namedPermanent gTrigYes "Vanilla Bear Ul Test").id
  let gTrigP1 := ulAdvanceToMainOf gTrigYes ⟨1⟩
  let gTrigBlk := ulToDeclareBlockers gTrigP1 #[(namedPermanent gTrigP1 "Goblin Ul Test").id]
  -- Dress Down already on battlefield BEFORE trigger resolves -> trigger's later timestamp wins!
  let gDdEarly := addPermanent gTrigBase ulDressDown ⟨1⟩ ⟨1⟩
  let gDdEarlyYes := ulCastUnleash gDdEarly ⟨0⟩ ulVanillaBear true
  -- Dress Down flashed in AFTER trigger resolved -> Dress Down's later timestamp strips Unleash!
  let gTrigCast := ulCastStart gTrigBase ⟨0⟩ ulVanillaBear
  -- Resolve the cast trigger (top of stack), leaving Vanilla Bear on the stack with granted Unleash
  let gAfterTrig := mustApply (mustApply gTrigCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gFlashDd := ulCastToBf gAfterTrig ⟨1⟩ ulDressDown
  let gAfterLateDd := Idle.settle gFlashDd 40
  let trigSpellOk :=
    (gTrigYes.object! trigBearId).status.plusOnePlusOne == 1 &&
    gTrigYes.hasUnleash (gTrigYes.object! trigBearId) &&
    !gTrigBlk.canBlock (gTrigBlk.object! trigBearId) (namedPermanent gTrigBlk "Goblin Ul Test") &&
    (namedPermanent gDdEarlyYes "Vanilla Bear Ul Test").status.plusOnePlusOne == 1 &&
    gDdEarlyYes.hasUnleash (namedPermanent gDdEarlyYes "Vanilla Bear Ul Test") &&
    (namedPermanent gAfterLateDd "Vanilla Bear Ul Test").status.plusOnePlusOne == 0 &&
    !gAfterLateDd.hasUnleash (namedPermanent gAfterLateDd "Vanilla Bear Ul Test")
  -- (iv) CR 400.7b static spell grant ("Creature spells you cast have unleash."):
  -- Grants Unleash on entry and persists while source stays on battlefield; destroying OR phasing
  -- out the source removes Unleash (keeping the +1/+1 counter and restoring blocking per CR 611.3a–b / 702.26f),
  -- and a creature with that static ability does NOT grant Unleash to its own stack spell!
  let gStatBase := addPermanent (addPermanent ulMain ulStaticSpellGrant ⟨0⟩ ⟨0⟩) ulVanillaGoblin ⟨1⟩ ⟨1⟩
  let gStatYes := ulCastUnleash gStatBase ⟨0⟩ ulVanillaBear true
  let stBearId := (namedPermanent gStatYes "Vanilla Bear Ul Test").id
  let stSrcId := (namedPermanent gStatYes "Riotous Stage Ul Test").id
  let gStatP1 := ulAdvanceToMainOf gStatYes ⟨1⟩
  let gStatBlk := ulToDeclareBlockers gStatP1 #[(namedPermanent gStatP1 "Goblin Ul Test").id]
  -- Destroy the static source -> bear loses Unleash, keeps counter, and CAN block!
  let gStatDest := ulCastTargetPerm gStatYes ⟨0⟩ ulDestroyPerm stSrcId
  let gStatDestP1 := ulAdvanceToMainOf gStatDest ⟨1⟩
  let gStatDestBlk := ulToDeclareBlockers gStatDestP1 #[(namedPermanent gStatDestP1 "Goblin Ul Test").id]
  -- Phase out the static source -> bear loses Unleash while source is phased out (CR 702.26f)
  let gStatPh := ulCastTargetPerm gStatYes ⟨0⟩ ulPhaseOut stSrcId
  -- Self-grant guard: casting a creature that says "Creature spells you cast have unleash." gets NO Unleash!
  let gSelfStage := ulCastToBf ulMain ⟨0⟩ ulStaticSpellGrantSelfCreature
  let staticSpellOk :=
    (gStatYes.object! stBearId).status.plusOnePlusOne == 1 &&
    gStatYes.hasUnleash (gStatYes.object! stBearId) &&
    !gStatBlk.canBlock (gStatBlk.object! stBearId) (namedPermanent gStatBlk "Goblin Ul Test") &&
    !gStatDest.hasUnleash (gStatDest.object! stBearId) &&
    (gStatDest.object! stBearId).status.plusOnePlusOne == 1 &&
    gStatDestBlk.canBlock (gStatDestBlk.object! stBearId) (namedPermanent gStatDestBlk "Goblin Ul Test") &&
    !gStatPh.hasUnleash (gStatPh.object! stBearId) &&
    (namedPermanent gSelfStage "Self Stage Creature Ul Test").status.plusOnePlusOne == 0
  -- (v) CR 400.7a / 611.2a one-shot next-spell grant (".untilEndOfTurn"):
  -- Grants Unleash on entry and for the rest of this turn, then expires at cleanup (keeps counter & CAN block!).
  let gNext0 := ulCastToBf ulMain ⟨0⟩ ulNextSpellGrant
  let gNextYes := ulCastUnleash gNext0 ⟨0⟩ ulVanillaBear true
  let nextBearId := (namedPermanent gNextYes "Vanilla Bear Ul Test").id
  let gNextP1 := ulAdvanceToMainOf (addPermanent gNextYes ulVanillaGoblin ⟨1⟩ ⟨1⟩) ⟨1⟩
  let gNextBlk := ulToDeclareBlockers gNextP1 #[(namedPermanent gNextP1 "Goblin Ul Test").id]
  let nextSpellOk :=
    (gNextYes.object! nextBearId).status.plusOnePlusOne == 1 &&
    gNextYes.hasUnleash (gNextYes.object! nextBearId) &&
    !gNextP1.hasUnleash (gNextP1.object! nextBearId) &&
    (gNextP1.object! nextBearId).status.plusOnePlusOne == 1 &&
    gNextBlk.canBlock (gNextBlk.object! nextBearId) (namedPermanent gNextBlk "Goblin Ul Test")
  dupOk && printedPlusLordOk && trigSpellOk && staticSpellOk && nextSpellOk

-- ============================================================================
-- 5. CR 614.12 / 616.1 ETB & Counter-Replacement Interactions
-- ============================================================================

#guard
  -- (i) CR 616.1b control-change: putting P0's Unleash card onto the battlefield under P1's
  -- control prompts P1 (the entering controller) rather than P0 (the owner)!
  let gSteal0 := addToGraveyard ulMain ulRakdosCackler ⟨0⟩
  let stealObj := namedGraveyardCard gSteal0 ⟨0⟩ "Rakdos Cackler Test"
  let (gStealPrompt, _) := gSteal0.putOntoBattlefield stealObj.id ⟨1⟩
  let stealChooserOk :=
    match gStealPrompt.pending with
    | .chooseReplacement q choices =>
      q == ⟨1⟩ && choices.size == 2 &&
        ulIsErr (gStealPrompt.applyAction ⟨0⟩ (.chooseReplacement choices[0]!))
    | _ => false
  let gStealDone := Idle.settle (ulChooseUnleashYes gStealPrompt ⟨1⟩) 40
  let stealCtrlOk :=
    stealChooserOk &&
    gStealDone.controllerOf (namedPermanent gStealDone "Rakdos Cackler Test") == some ⟨1⟩ &&
    (namedPermanent gStealDone "Rakdos Cackler Test").status.plusOnePlusOne == 1
  -- (ii) CR 616.1c Clone (bidirectional & CR 707.2 non-copied counters):
  -- Clone copying an already-unleashed Rakdos Cackler gets its own fresh Unleash choice (can decline -> 0 counters!);
  -- Unleashed Clone copying Vanilla Bear loses Unleash in 616.1c -> NO Unleash prompt!
  let gCloneBase := ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler true
  let origId := (namedPermanent gCloneBase "Rakdos Cackler Test").id
  let gCloneP1 := ulCastToReplacement gCloneBase ⟨0⟩ ulClone
  let gCloneCopied := ulResolveToReplacement (mustApply gCloneP1 ⟨0⟩ (.choosePermanents #[origId]))
  let gCloneYes := Idle.settle (ulChooseUnleashYes gCloneCopied ⟨0⟩) 40
  let gCloneNo := Idle.settle (ulChooseUnleashNo gCloneCopied ⟨0⟩) 40
  let clonedYes := (gCloneYes.permanentsOf ⟨0⟩).find? (fun o => o.id != origId) |>.get!
  let clonedNo := (gCloneNo.permanentsOf ⟨0⟩).find? (fun o => o.id != origId) |>.get!
  let gUnlCloneBase := addPermanent ulMain ulVanillaBear ⟨0⟩ ⟨0⟩
  let bearIdC := (namedPermanent gUnlCloneBase "Vanilla Bear Ul Test").id
  let gUnlCloneP1 := ulCastToReplacement gUnlCloneBase ⟨0⟩ ulUnleashClone
  let gUnlCloneDone := Idle.settle (mustApply gUnlCloneP1 ⟨0⟩ (.choosePermanents #[bearIdC])) 40
  let copiedBear := (gUnlCloneDone.permanentsOf ⟨0⟩).find? (fun o => o.id != bearIdC) |>.get!
  let cloneOk :=
    ulHasUnleashPrompt gCloneCopied &&
    clonedYes.status.plusOnePlusOne == 1 && clonedNo.status.plusOnePlusOne == 0 &&
    copiedBear.status.plusOnePlusOne == 0 && !gUnlCloneDone.hasUnleash copiedBear
  -- (iii) CR 616.1d transforming DFCs (CR 712.11a / 712.15):
  -- Entering transformed checks the back face; transforming on battlefield updates blocking without re-unleashing!
  let gDfcGy0 := addToGraveyard ulMain ulDfcBack ⟨0⟩
  let dfcBackObj := namedGraveyardCard gDfcGy0 ⟨0⟩ "Front Calm Human Test"
  let (gDfcBackPrompt, _) := gDfcGy0.move dfcBackObj.id .battlefield (some ⟨0⟩) (nightBack := true)
  let gDfcBackYes := Idle.settle (ulChooseUnleashYes gDfcBackPrompt ⟨0⟩) 40
  let gDfcFrontYes := addPermanent (ulCastUnleash ulMain ⟨0⟩ ulDfcFront true) ulVanillaBear ⟨1⟩ ⟨1⟩
  let dfcFId := (namedPermanent gDfcFrontYes "Front Devil DFC Test").id
  let gDfcTrans := gDfcFrontYes.transformPermanent ⟨0⟩ (some dfcFId)
  let gDfcP1 := ulAdvanceToMainOf gDfcTrans ⟨1⟩
  let gDfcBlk := ulToDeclareBlockers gDfcP1 #[(namedPermanent gDfcP1 "Vanilla Bear Ul Test").id]
  -- Front calm DFC gets +1/+1 counter, can block -> transforms into back-face Unleash -> CANNOT block!
  let gDfcB0 := addPermanent (ulCastToBf ulMain ⟨0⟩ ulDfcBack) ulVanillaBear ⟨1⟩ ⟨1⟩
  let dfcBId := (namedPermanent gDfcB0 "Front Calm Human Test").id
  let gDfcBCnt := ulCastTargetPerm gDfcB0 ⟨0⟩ ulPutPlusOne dfcBId
  let gDfcBTrans := gDfcBCnt.transformPermanent ⟨0⟩ (some dfcBId)
  let gDfcBP1 := ulAdvanceToMainOf gDfcBTrans ⟨1⟩
  let gDfcBBlk := ulToDeclareBlockers gDfcBP1 #[(namedPermanent gDfcBP1 "Vanilla Bear Ul Test").id]
  let dfcOk :=
    ulHasUnleashPrompt gDfcBackPrompt &&
    (namedPermanent gDfcBackYes "Back Unleash Demon Test").status.plusOnePlusOne == 1 &&
    (gDfcTrans.object! dfcFId).status.plusOnePlusOne == 1 &&
    !gDfcTrans.hasUnleash (gDfcTrans.object! dfcFId) &&
    gDfcBlk.canBlock (gDfcBlk.object! dfcFId) (namedPermanent gDfcBlk "Vanilla Bear Ul Test") &&
    (gDfcBTrans.object! dfcBId).status.plusOnePlusOne == 1 &&
    gDfcBTrans.hasUnleash (gDfcBTrans.object! dfcBId) &&
    !gDfcBBlk.canBlock (gDfcBBlk.object! dfcBId) (namedPermanent gDfcBBlk "Vanilla Bear Ul Test")
  -- (iv) CR 616.1e commutation with enters-tapped, Root Maze, Bloodthirst, Graft, & Riot:
  let gTapPrompt := ulCastToReplacement ulMain ⟨0⟩ ulEntersTapped
  let gTapYes := Idle.settle (ulChooseUnleashYes gTapPrompt ⟨0⟩) 40
  let gRmPrompt := ulCastToReplacement (addPermanent ulMain ulRootMaze ⟨1⟩ ⟨1⟩) ⟨0⟩ ulRakdosCackler
  let gRmYes := Idle.settle (ulChooseUnleashYes gRmPrompt ⟨0⟩) 40
  let gBtBase := Idle.settle
    (let g0 := addToHand (ulEveryColor ulMain ⟨0⟩ 10) ulShock1 ⟨0⟩
     let sid := (handCardNamed g0 ⟨0⟩ "Ping Ul Test").id
     mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sid)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gBtPrompt := ulCastToReplacement gBtBase ⟨0⟩ ulWithBloodthirst2
  let gBtYes := Idle.settle (ulChooseUnleashYes gBtPrompt ⟨0⟩) 40
  let gGrPrompt := ulCastToReplacement ulMain ⟨0⟩ ulWithGraft2
  let gGrYes := Idle.settle (ulChooseUnleashYes gGrPrompt ⟨0⟩) 40
  let gRiotP1 := ulCastToReplacement ulMain ⟨0⟩ ulWithRiot
  let riotChoice := match gRiotP1.pending with
    | .chooseReplacement _ cs => cs.find? (fun c => match c.kind with | .riotPlusOneCounter _ => true | _ => false)
    | _ => none
  let gRiotP2 := match riotChoice with
    | some rid => ulResolveToReplacement (mustApply gRiotP1 ⟨0⟩ (.chooseReplacement rid))
    | none => gRiotP1
  let gRiotYes := Idle.settle (ulChooseUnleashYes gRiotP2 ⟨0⟩) 40
  let coexistOk :=
    ulHasUnleashPrompt gTapPrompt &&
    (namedPermanent gTapYes "Tapped Devil Test").status.tapped &&
    (namedPermanent gTapYes "Tapped Devil Test").status.plusOnePlusOne == 1 &&
    ulHasUnleashPrompt gRmPrompt &&
    (namedPermanent gRmYes "Rakdos Cackler Test").status.tapped &&
    (namedPermanent gRmYes "Rakdos Cackler Test").status.plusOnePlusOne == 1 &&
    ulHasUnleashPrompt gBtPrompt &&
    (namedPermanent gBtYes "Thirsty Devil Test").status.plusOnePlusOne == 3 &&
    ulHasUnleashPrompt gGrPrompt &&
    (namedPermanent gGrYes "Grafted Devil Test").status.plusOnePlusOne == 3 &&
    ulHasUnleashPrompt gRiotP2 &&
    (namedPermanent gRiotYes "Riotous Devil Test").status.plusOnePlusOne == 2
  -- (v) CR 616.1g counter replacements (Doubling Season, Hardened Scales/Doc Samson, non-commuting
  -- interactive ordering, and Solemnity cantHaveCountersPutOn CR 101.2):
  let gDs0 := addPermanent ulMain ulDoublingSeason ⟨0⟩ ⟨0⟩
  let gDsYes := ulCastUnleash gDs0 ⟨0⟩ ulRakdosCackler true
  let gDsNo := ulCastUnleash gDs0 ⟨0⟩ ulRakdosCackler false
  let gHs0 := addPermanent ulMain ulDocSamson ⟨0⟩ ⟨0⟩
  let gHsYes := ulCastUnleash gHs0 ⟨0⟩ ulRakdosCackler true
  let gHsNo := ulCastUnleash gHs0 ⟨0⟩ ulRakdosCackler false
  -- Dual Unleash + Hardened Scales: 2 + 1 = 3 (single combined CR 616.1g event, NOT 4!)
  let gHsDupP1 := ulCastToReplacement gHs0 ⟨0⟩ ulDoubleUnleash
  let gHsDupP2 := ulResolveToReplacement (ulChooseUnleashYes gHsDupP1 ⟨0⟩)
  let gHsDupDone := Idle.settle (ulChooseUnleashYes gHsDupP2 ⟨0⟩) 40
  -- Non-commuting Doubling Season (x2) + Hardened Scales (+1): (1+1)*2 = 4 vs. (1*2)+1 = 3!
  let gBoth0 := addPermanent gDs0 ulDocSamson ⟨0⟩ ⟨0⟩
  let gBothU := ulCastToReplacement gBoth0 ⟨0⟩ ulRakdosCackler
  let gBoth616g := ulResolveToReplacement (ulChooseUnleashYes gBothU ⟨0⟩)
  let bothChoices := match gBoth616g.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let gOrderA := if let some r0 := bothChoices[0]? then Idle.settle (mustApply gBoth616g ⟨0⟩ (.chooseReplacement r0)) 40 else gBoth616g
  let gOrderB := if let some r1 := bothChoices[1]? then Idle.settle (mustApply gBoth616g ⟨0⟩ (.chooseReplacement r1)) 40 else gBoth616g
  let cntA := (namedPermanent gOrderA "Rakdos Cackler Test").status.plusOnePlusOne
  let cntB := (namedPermanent gOrderB "Rakdos Cackler Test").status.plusOnePlusOne
  -- Solemnity (CR 101.2): auto-declines with no prompt, 0 counters, CAN block!
  let gSol0 := addPermanent (addPermanent ulMain ulSolemnity ⟨1⟩ ⟨1⟩) ulVanillaBear ⟨1⟩ ⟨1⟩
  let gSol1 := ulCastToReplacement gSol0 ⟨0⟩ ulRakdosCackler
  let gSolP1 := ulAdvanceToMainOf gSol1 ⟨1⟩
  let gSolBlk := ulToDeclareBlockers gSolP1 #[(namedPermanent gSolP1 "Vanilla Bear Ul Test").id]
  let repl616gOk :=
    (namedPermanent gDsYes "Rakdos Cackler Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gDsNo "Rakdos Cackler Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gHsYes "Rakdos Cackler Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gHsNo "Rakdos Cackler Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gHsDupDone "Double Rioter Test").status.plusOnePlusOne == 3 &&
    bothChoices.size == 2 && ((cntA == 3 && cntB == 4) || (cntA == 4 && cntB == 3)) &&
    gSol1.pending == .none &&
    (namedPermanent gSol1 "Rakdos Cackler Test").status.plusOnePlusOne == 0 &&
    gSolBlk.canBlock (namedPermanent gSolBlk "Rakdos Cackler Test") (namedPermanent gSolBlk "Vanilla Bear Ul Test")
  -- (vi) CR 614.12 lookahead: Dress Down suppresses Unleash on entry; Animate Relics + Static Lord
  -- grants Unleash to an entering plain Artifact; cantHaveKeywords suppresses Unleash on entry & battlefield!
  let gDdLook := ulCastToReplacement (addPermanent ulMain ulDressDown ⟨1⟩ ⟨1⟩) ⟨0⟩ ulRakdosCackler
  let gAnim0 := addPermanent (addPermanent ulMain ulAnimateArtifacts ⟨0⟩ ⟨0⟩) ulStaticLord ⟨0⟩ ⟨0⟩
  let gAnimPrompt := ulCastToReplacement gAnim0 ⟨0⟩ ulPlainArtifact
  let gAnimYes := Idle.settle (ulChooseUnleashYes gAnimPrompt ⟨0⟩) 40
  let gCant0 := addPermanent (addPermanent ulMain ulCantHaveUnleash ⟨0⟩ ⟨0⟩) ulVanillaBear ⟨1⟩ ⟨1⟩
  let gCantEntry := ulCastToReplacement gCant0 ⟨0⟩ ulRakdosCackler
  let gCantPut := ulCastTargetPerm gCantEntry ⟨0⟩ ulPutPlusOne (namedPermanent gCantEntry "Rakdos Cackler Test").id
  let gCantP1 := ulAdvanceToMainOf gCantPut ⟨1⟩
  let gCantBlk := ulToDeclareBlockers gCantP1 #[(namedPermanent gCantP1 "Vanilla Bear Ul Test").id]
  let lookaheadOk :=
    gDdLook.pending == .none &&
    (namedPermanent gDdLook "Rakdos Cackler Test").status.plusOnePlusOne == 0 &&
    ulHasUnleashPrompt gAnimPrompt &&
    (namedPermanent gAnimYes "Plain Relic Ul Test").status.plusOnePlusOne == 1 &&
    gCantEntry.pending == .none &&
    (namedPermanent gCantEntry "Rakdos Cackler Test").status.plusOnePlusOne == 0 &&
    !gCantEntry.hasUnleash (namedPermanent gCantEntry "Rakdos Cackler Test") &&
    gCantBlk.canBlock (namedPermanent gCantBlk "Rakdos Cackler Test") (namedPermanent gCantBlk "Vanilla Bear Ul Test")
  stealCtrlOk && cloneOk && dfcOk && coexistOk && repl616gOk && lookaheadOk

-- ============================================================================
-- 6. Layers 1a/3/6, Morph, Phasing, Max Speed, Multiplayer & Replay Determinism
-- ============================================================================

#guard
  -- (i) Layer 3 CR 612.2 text-change immunity: changing color/type words leaves Unleash intact!
  let gTc0 := ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler true
  let tcId := (namedPermanent gTc0 "Rakdos Cackler Test").id
  let gTc1 := (gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .red .blue)) .indefinite)).createEffect
    (.layered (.objects #[tcId]) (.text (.replaceCreatureType .goblin .elf)) .indefinite)
  let gTribal0 := addPermanent ulMain ulTribalLord ⟨0⟩ ⟨0⟩
  let gTribalPrompt := ulCastToReplacement gTribal0 ⟨0⟩ ulVanillaGoblin
  let textChangeOk := gTc1.hasUnleash (gTc1.object! tcId) && ulHasUnleashPrompt gTribalPrompt
  -- (ii) Layer 6 grants (Equipment, Aura, Emblem, Solved —, ∞ —, Backup CR 702.165),
  -- predicates ("with unleash" / "without unleash"), & CR 613.8 Layer 6 dependencies!
  let gEq0 := addPermanent (addPermanent ulMain ulVanillaBear ⟨0⟩ ⟨0⟩) ulEquipment ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Ul Test").id
  let eqId := (namedPermanent gEq0 "Spiked Chain Ul Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply (ulEveryColor gEq0 ⟨0⟩ 4) ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 40
  let gAuraBase := addPermanent ulMain ulVanillaBear ⟨0⟩ ⟨0⟩
  let gAura0 := ulCastTargetPerm gAuraBase ⟨0⟩ ulAuraGrant
    (namedPermanent gAuraBase "Vanilla Bear Ul Test").id
  let gEmb0 := ulCastToBf ulMain ⟨0⟩ ulEmblem
  let gEmbPrompt := ulCastToReplacement gEmb0 ⟨0⟩ ulVanillaBear
  -- Solved — Case & ∞ — Harnessed grant Unleash on battlefield once active
  let gCase0 := addPermanent (addPermanent (addPermanent ulMain ulSolvedCase ⟨0⟩ ⟨0⟩) ulVanillaBear ⟨0⟩ ⟨0⟩) ulVanillaBear ⟨0⟩ ⟨0⟩
  let caseId := (namedPermanent gCase0 "Case of the Unleash Test").id
  let gCaseSolved := ulAdvanceToMainOf gCase0 ⟨1⟩
  let gInf0 := addPermanent (ulEveryColor ulMain ⟨0⟩ 10) ulInfinity ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Infinite Carnival Ul Test").id
  let gInfHarnessed := Idle.settle (mustApply (mustApply gInf0 ⟨0⟩ (.activate infId 0)) ⟨0⟩ .pay) 40
  -- Backup 1 grants +1/+1 counter and Unleash until EOT -> target can't block this turn!
  let gBk0 := addPermanent (addPermanent ulMain ulVanillaBear ⟨0⟩ ⟨0⟩) ulVanillaGoblin ⟨1⟩ ⟨1⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Ul Test").id
  let gBkPrompt := ulCastToReplacement gBk0 ⟨0⟩ ulBackup
  let gBkDeclined := ulChooseUnleashNo gBkPrompt ⟨0⟩
  -- Backup trigger goes on stack targeting Vanilla Bear
  let gBkTargeted :=
    match gBkDeclined.pending with
    | .chooseTargets _ => Idle.settle (mustApply gBkDeclined ⟨0⟩ (.target (.permanent bkBearId))) 40
    | _ => Idle.settle gBkDeclined 40
  -- Predicates & CR 613.8 dependency ("Creatures you control have unleash." -> "Creatures with unleash have haste.")
  let gDep0 := addPermanent (addPermanent (addPermanent ulMain ulWithUnleashGainHaste ⟨0⟩ ⟨0⟩) ulStaticLord ⟨0⟩ ⟨0⟩) ulWithUnleashPump ⟨0⟩ ⟨0⟩
  let gDep1 := ulCastUnleash gDep0 ⟨0⟩ ulVanillaBear false
  let depBear := namedPermanent gDep1 "Vanilla Bear Ul Test"
  -- "Creatures without unleash can't block." allows declined Rakdos Cackler while blocking Vanilla Bear!
  let gWo0 := addPermanent (addPermanent (ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler false) ulVanillaBear ⟨0⟩ ⟨0⟩) ulWithoutUnleashCantBlock ⟨1⟩ ⟨1⟩
  let gWo1 := addPermanent gWo0 ulVanillaGoblin ⟨1⟩ ⟨1⟩
  let gWoP1 := ulAdvanceToMainOf gWo1 ⟨1⟩
  let gWoBlk := ulToDeclareBlockers gWoP1 #[(namedPermanent gWoP1 "Goblin Ul Test").id]
  let layer6Ok :=
    gEq1.hasUnleash (gEq1.object! eqBearId) &&
    gAura0.hasUnleash (namedPermanent gAura0 "Vanilla Bear Ul Test") &&
    ulHasUnleashPrompt gEmbPrompt &&
    gCaseSolved.hasUnleash (gCaseSolved.object! caseId) &&
    !gInf0.hasUnleash (gInf0.object! infId) &&
    gInfHarnessed.hasUnleash (gInfHarnessed.object! infId) &&
    (gBkTargeted.object! bkBearId).status.plusOnePlusOne == 1 &&
    gBkTargeted.hasUnleash (gBkTargeted.object! bkBearId) &&
    gDep1.hasUnleash depBear && gDep1.hasHaste depBear && gDep1.power depBear == 3 &&
    gWoBlk.canBlock (namedPermanent gWoBlk "Rakdos Cackler Test") (namedPermanent gWoBlk "Goblin Ul Test") &&
    !gWoBlk.canBlock (namedPermanent gWoBlk "Vanilla Bear Ul Test") (namedPermanent gWoBlk "Goblin Ul Test")
  -- (iii) Max speed — Unleash (CR 702.178b): off-battlefield hand guard is false; entering at speed 0
  -- gets NO Unleash prompt, entering at speed 4 DOES get Unleash prompt!
  let gMsHand0 := addToHand { ulMain with players := ulMain.players.map (fun pl => if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl) } ulMaxSpeed ⟨0⟩
  let msHandObj := handCardNamed gMsHand0 ⟨0⟩ "Nitro Devil Ul Test"
  let gMsNoSpeed := ulCastToReplacement ulMain ⟨0⟩ ulMaxSpeed
  let gMsAt4Base := { ulMain with players := ulMain.players.map (fun pl => if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl) }
  let gMsAt4Prompt := ulCastToReplacement gMsAt4Base ⟨0⟩ ulMaxSpeed
  let gMsAt4Yes := Idle.settle (ulChooseUnleashYes gMsAt4Prompt ⟨0⟩) 40
  let maxSpeedOk :=
    !gMsHand0.hasUnleash msHandObj &&
    gMsNoSpeed.pending == .none &&
    (namedPermanent gMsNoSpeed "Nitro Devil Ul Test").status.plusOnePlusOne == 0 &&
    ulHasUnleashPrompt gMsAt4Prompt &&
    (namedPermanent gMsAt4Yes "Nitro Devil Ul Test").status.plusOnePlusOne == 1 &&
    gMsAt4Yes.hasUnleash (namedPermanent gMsAt4Yes "Nitro Devil Ul Test")
  -- (iv) Face-down Morph masking (CR 708.2a / 708.8 / 116.2b):
  -- Printed Unleash masked on face-down entry (no prompt, 0 counters, can block even with +1/+1 counter);
  -- turning face up does NOT prompt for Unleash, and if it already has a +1/+1 counter it NOW can't block!
  -- External battlefield & static-spell grants DO grant Unleash to face-down entering Morph creature!
  let gMorph0 := addToHand (ulEveryColor (addPermanent ulMain ulVanillaBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 10) ulMorph ⟨0⟩
  let mCid := (handCardNamed gMorph0 ⟨0⟩ "Veiled Devil Ul Test").id
  let gMorphIn := Idle.settle
    (mustApply (mustApply (mustApply gMorph0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mPerm := (gMorphIn.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMorphCnt := ulCastTargetPerm gMorphIn ⟨0⟩ ulPutPlusOne mPerm.id
  let gMorphP1 := ulAdvanceToMainOf gMorphCnt ⟨1⟩
  let gMorphBlkDown := ulToDeclareBlockers gMorphP1 #[(namedPermanent gMorphP1 "Vanilla Bear Ul Test").id]
  -- Turn face up before Declare Blockers (during P1's main phase or Declare Attackers): no Unleash ETB, now can't block!
  let gMorphUp := Idle.settle
    (mustApply (mustApply (ulEveryColor gMorphCnt ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 40
  let gMorphUpP1 := ulAdvanceToMainOf gMorphUp ⟨1⟩
  let gMorphBlkUp := ulToDeclareBlockers gMorphUpP1 #[(namedPermanent gMorphUpP1 "Vanilla Bear Ul Test").id]
  -- External grants on face-down entering Morph:
  let gMorphStat0 := addToHand (ulEveryColor (addPermanent ulMain ulStaticLord ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) ulMorph ⟨0⟩
  let msCid := (handCardNamed gMorphStat0 ⟨0⟩ "Veiled Devil Ul Test").id
  let gMorphStatPrompt := ulResolveToReplacement
    (mustApply (mustApply (mustApply gMorphStat0 ⟨0⟩ (.cast msCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let gMorphStatYes := Idle.settle (ulChooseUnleashYes gMorphStatPrompt ⟨0⟩) 40
  let msPerm := (gMorphStatYes.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMorphSpell0 := addToHand (ulEveryColor (addPermanent ulMain ulStaticSpellGrant ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) ulMorph ⟨0⟩
  let mspCid := (handCardNamed gMorphSpell0 ⟨0⟩ "Veiled Devil Ul Test").id
  let gMorphSpellPrompt := ulResolveToReplacement
    (mustApply (mustApply (mustApply gMorphSpell0 ⟨0⟩ (.cast mspCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let gMorphSpellYes := Idle.settle (ulChooseUnleashYes gMorphSpellPrompt ⟨0⟩) 40
  let mspPerm := (gMorphSpellYes.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let morphOk :=
    mPerm.status.plusOnePlusOne == 0 && !gMorphIn.hasUnleash mPerm &&
    gMorphBlkDown.canBlock (gMorphBlkDown.object! mPerm.id) (namedPermanent gMorphBlkDown "Vanilla Bear Ul Test") &&
    !(gMorphUp.object! mPerm.id).status.faceDown &&
    (gMorphUp.object! mPerm.id).status.plusOnePlusOne == 1 &&
    gMorphUp.hasUnleash (gMorphUp.object! mPerm.id) &&
    !gMorphBlkUp.canBlock (gMorphBlkUp.object! mPerm.id) (namedPermanent gMorphBlkUp "Vanilla Bear Ul Test") &&
    ulHasUnleashPrompt gMorphStatPrompt && msPerm.status.plusOnePlusOne == 1 &&
    ulHasUnleashPrompt gMorphSpellPrompt && mspPerm.status.plusOnePlusOne == 1 && gMorphSpellYes.hasUnleash mspPerm
  -- (v) Phasing (CR 702.26b,d): phasing back in does NOT prompt for Unleash, preserves counter & restriction!
  let gPh0 := addPermanent (ulCastUnleash ulMain ⟨0⟩ ulRakdosCackler true) ulVanillaBear ⟨1⟩ ⟨1⟩
  let phId := (namedPermanent gPh0 "Rakdos Cackler Test").id
  let gPh1 := ulCastTargetPerm gPh0 ⟨0⟩ ulPhaseOut phId
  let gPh2 := ulAdvanceToMainOf gPh1 ⟨0⟩ -- phased back in during P0's untap step, no Unleash prompt!
  let gPhP1 := ulAdvanceToMainOf gPh2 ⟨1⟩
  let gPhBlk := ulToDeclareBlockers gPhP1 #[(namedPermanent gPhP1 "Vanilla Bear Ul Test").id]
  let phaseOk :=
    (gPh1.findObject? phId).any (·.status.phasedOut) &&
    (gPh2.object! phId).isOnBattlefield &&
    (gPh2.object! phId).status.plusOnePlusOne == 1 &&
    !gPhBlk.canBlock (gPhBlk.object! phId) (namedPermanent gPhBlk "Vanilla Bear Ul Test")
  -- (vi) 3-player FFA multiplayer (incl. CR 800.4a departure of an opponent's Unleash-granting Aura!):
  -- P1 enchants P0's Vanilla Bear (with a +1/+1 counter) with Carnival Mask (Unleash) -> can't block P2;
  -- P1 concedes (leaves game, Aura leaves per CR 800.4a) -> P0's Bear loses Unleash and CAN now block P2!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let p1_3 := opps3[0]!.id
  let p2_3 := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent g3p0 ulVanillaBear p0_3 p0_3) ulVanillaGoblin p2_3 p2_3
  let p0Bear3 := (namedPermanent g3p1 "Vanilla Bear Ul Test").id
  let g3p2 := ulCastTargetPerm g3p1 p0_3 ulPutPlusOne p0Bear3
  let g3pP1 := ulAdvanceToMainOf g3p2 p1_3
  let g3pAura := ulCastTargetPerm g3pP1 p1_3 ulAuraGrant p0Bear3
  let g3pP2 := ulAdvanceToMainOf g3pAura p2_3
  let p2Gob3 := (namedPermanent g3pP2 "Goblin Ul Test").id
  let g3pBlkBefore := ulToDeclareBlockers g3pP2 #[p2Gob3] (some p0_3)
  let g3pDep := mustApply g3pAura p1_3 .concede
  let g3pDepP2 := ulAdvanceToMainOf g3pDep p2_3
  let g3pBlkAfter := ulToDeclareBlockers g3pDepP2 #[p2Gob3] (some p0_3)
  let ffaOk :=
    g3pAura.hasUnleash (g3pAura.object! p0Bear3) &&
    !g3pBlkBefore.canBlock (g3pBlkBefore.object! p0Bear3) (g3pBlkBefore.object! p2Gob3) &&
    !g3pDep.hasUnleash (g3pDep.object! p0Bear3) &&
    g3pBlkAfter.canBlock (g3pBlkAfter.object! p0Bear3) (g3pBlkAfter.object! p2Gob3)
  -- (vii) Two-Headed Giant (CR 810.5 / 810.7 / 805.10d):
  -- Only entering permanent's controller chooses Unleash (teammate rejected); unleashed creature
  -- cannot block an attacker attacking the defending team, while teammate's declined Unleash CAN!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let pA := g2h0.activePlayer
  let pMate := (g2h0.livingPlayers.find? fun pl => pl.id != pA && g2h0.areTeammates pA pl.id).get!.id
  let opps2h := g2h0.livingOpponents pA
  let oppA := opps2h[0]!.id
  let g2hPrompt := ulCastToReplacement g2h0 pA ulRakdosCackler
  let mateRejected :=
    match g2hPrompt.pending with
    | .chooseReplacement q choices =>
      match choices[0]? with
      | some c => q == pA && ulIsErr (g2hPrompt.applyAction pMate (.chooseReplacement c))
      | none => false
    | _ => false
  let g2hA := Idle.settle (ulChooseUnleashYes g2hPrompt pA) 40
  let g2hB := ulCastUnleash g2hA pMate ulFlash false
  let g2hWithOpp := addPermanent g2hB ulVanillaBear oppA oppA
  let g2hOppTurn := ulAdvanceToMainOf g2hWithOpp oppA
  let oppBear2h := (namedPermanent g2hOppTurn "Vanilla Bear Ul Test").id
  let g2hBlk := ulToDeclareBlockers g2hOppTurn #[oppBear2h]
  let twoHgOk :=
    mateRejected &&
    !g2hBlk.canBlock (namedPermanent g2hBlk "Rakdos Cackler Test") (g2hBlk.object! oppBear2h) &&
    g2hBlk.canBlock (namedPermanent g2hBlk "Ambush Devil Test") (g2hBlk.object! oppBear2h)
  -- (viii) Deterministic Game.replayEvents across Unleash choices, counter removal, and blocking!
  let gRp0 := addPermanent ulMain ulVanillaBear ⟨1⟩ ⟨1⟩
  let gRp1 := ulCastUnleash gRp0 ⟨0⟩ ulRakdosCackler true
  let gRp2 := ulCastUnleash gRp1 ⟨0⟩ ulGoreHouse false
  let gRpP1 := ulAdvanceToMainOf gRp2 ⟨1⟩
  let oppRpId := (namedPermanent gRpP1 "Vanilla Bear Ul Test").id
  let gRpBlk := ulToDeclareBlockers gRpP1 #[oppRpId]
  let replayed := gRp0.replayEvents (gRpBlk.events.extract gRp0.events.size gRpBlk.events.size)
  let replayOk :=
    (namedPermanent replayed "Rakdos Cackler Test").status.plusOnePlusOne == 1 &&
    (namedPermanent replayed "Gore-House Chainwalker Test").status.plusOnePlusOne == 0 &&
    !replayed.canBlock (namedPermanent replayed "Rakdos Cackler Test") (replayed.object! oppRpId) &&
    replayed.canBlock (namedPermanent replayed "Gore-House Chainwalker Test") (replayed.object! oppRpId) &&
    replayed.events.size == gRpBlk.events.size
  textChangeOk && layer6Ok && maxSpeedOk && morphOk && phaseOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Unleash
end

/-! ## Consolidated from `Afflict.lean` -/

section
/-!
# Afflict (CR 702.130)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.130 (`702.130a–b`):
- Parser, AST, `CountedKeyword.afflict`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, static/tribal/temporary/mass grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without afflict`), `loseKeywords`, and `cantHaveKeywords`
  Oracle forms
- CR 702.130a core "becomes blocked" semantics: blocked attacker triggers in Declare
  Blockers step (CR 509.1h / 509.3c) via the stack with priority before life loss,
  causing defending player to lose `N` life before combat damage; multi-blocked attacker
  triggers only ONCE per combat (CR 509.3c); lethal Afflict kill ends the game via
  CR 704.5a SBA during Declare Blockers before combat damage; non-trigger guards for
  unblocked attacker, blocking creature with Afflict (contrast with Bushido), Sneak
  entering attacking after blockers are declared (CR 508.4 / 702.190), and non-attacking
  creature
- Loss-of-life vs. damage & targeting distinctions (CR 119.3 / 119.8 / 120.3):
  bypasses damage prevention (`Prevent all damage that would be dealt to you this turn`);
  does NOT trigger Lifelink or deal Infect poison counters; does NOT target defending
  player (bypasses player Hexproof); honors `"You can't lose life"` (CR 119.8) and
  `"Your life total can't change"`; doubles under life-loss replacement effects (CR 614);
  emits a life-loss event triggering `"Whenever an opponent loses life"` (while `Afflict 0`
  still triggers onto the stack, resolving with 0 life lost and emitting no life-loss event)
- Special combat paths: attacking a planeswalker (planeswalker's controller loses `N`
  life per CR 506.2 / 508.5 while the planeswalker remains in combat, whereas destroying
  the planeswalker while the attacker stays in combat leaves no defending player per
  CR 506.4c / 508.5 so Afflict causes no life loss; unblocked planeswalker attacks do not
  trigger), Myriad entering attacking before Declare Blockers (CR 508.4 / 509.3c),
  Trample + Afflict, First strike / Double strike timing, 0-power blocked attacker,
  multiple combat phases in one turn, and crewed Vehicles
- Mid-stack resolution & CR 506.4c / 508.5 defending-player handling: blocker destroyed
  before resolution, attacker loses all abilities after triggering (CR 113.7a), attacker
  destroyed / bounced / blinked (CR 400.7), plus 3-player FFA CR 508.5 preservation when
  the attacker is removed from combat, phased out (CR 702.26b), or stolen (including by
  the defending player) while attacking a player or live planeswalker (including when the
  planeswalker is destroyed only AFTER the attacker was removed from combat — defending
  player still loses `N` life, bystander opponent stays at 20), contrasted with destroying
  the planeswalker BEFORE removing the attacker (CR 506.4c already ended that attack -> no
  defending player -> no life loss) and CR 800.4a departed defending player (no life loss,
  no bleed onto bystander opponent)
- CR 702.130b cumulative multiple instances (printed duplicate `Afflict 1, afflict 1`,
  mixed `Afflict 1, afflict 2` prompting CR 603.3b trigger ordering, *Stifle* countering
  one trigger while the other resolves, two global Afflict lords stacking, printed +
  global lord + Equipment stacking, and double-cast temporary grant with CR 514.2 cleanup
  expiry)
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707.2), Layer 3 text-change immunity
  (CR 612.2), Layer 6 grants (global lord, tribal lord, Aura, Emblem, token,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup),
  Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
  CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, and keyword predicates
  (`with` / `without afflict` on battlefield & graveyard)
- Face-down Morph masking (CR 708.2a: hidden face down, turning face up before vs. after
  blockers are declared, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (permanent trigger doubler doubles Afflict; attack-trigger-only
  doubler does NOT double Afflict per CR 509.3c), 3-player FFA multiplayer, Two-Headed
  Giant joint blocking, shared team life total, and team life-loss prohibition
  (CR 810.7 / 805.10b,d,e / 810.9a,h), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Afflict
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def afMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def afEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def afRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def afLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def afPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def afStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def afAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Declare blockers and place all triggered abilities onto the stack without resolving them. -/
private def afDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  afStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def afNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def afIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def afIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.130a–b) -/

private def afEternal2 : CardDef :=
  fromOracle [
    "Khenra Eternal Afflict Test", "{1}{B}", "Creature — Zombie Jackal Warrior", "2/2",
    "Afflict 2 (Whenever this creature becomes blocked, defending player loses 2 life.)"
  ]

private def afRedEternal3 : CardDef :=
  fromOracle [
    "Neheb Eternal Afflict Test", "{3}{R}{R}", "Creature — Zombie Minotaur Warrior", "4/6",
    "Afflict 3 (Whenever this creature becomes blocked, defending player loses 3 life.)"
  ]

private def afHasteAfflict1 : CardDef :=
  fromOracle [
    "Hasty Eternal Afflict Test", "{2}{R}", "Creature — Zombie Warrior", "2/2",
    "Haste, afflict 1"
  ]

private def afZeroPower : CardDef :=
  fromOracle [
    "Hollow Eternal Afflict Test", "{1}{B}", "Creature — Zombie", "0/3",
    "Afflict 2"
  ]

private def afZeroAfflict : CardDef :=
  fromOracle [
    "Merciful Eternal Afflict Test", "{1}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 0"
  ]

private def afDoubleSame : CardDef :=
  fromOracle [
    "Twin-Curse Eternal Afflict Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 1, afflict 1"
  ]

private def afDoubleMixed : CardDef :=
  fromOracle [
    "Dread-Curse Eternal Afflict Test", "{3}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 1, afflict 2"
  ]

private def afFirstStriker : CardDef :=
  fromOracle [
    "Swift Eternal Afflict Test", "{2}{R}", "Creature — Zombie Warrior", "2/2",
    "First strike, afflict 2"
  ]

private def afDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Eternal Afflict Test", "{3}{R}", "Creature — Zombie Warrior", "1/2",
    "Double strike, afflict 2"
  ]

private def afTrampler : CardDef :=
  fromOracle [
    "Trampling Eternal Afflict Test", "{3}{G}", "Creature — Zombie Beast", "4/4",
    "Trample, afflict 2"
  ]

private def afLifelinker : CardDef :=
  fromOracle [
    "Sanguine Eternal Afflict Test", "{2}{B}", "Creature — Zombie Vampire", "2/2",
    "Lifelink, afflict 2"
  ]

private def afInfecter : CardDef :=
  fromOracle [
    "Blighted Eternal Afflict Test", "{2}{B}", "Creature — Phyrexian Zombie", "1/2",
    "Infect, afflict 2"
  ]

private def afMyriadAfflict : CardDef :=
  fromOracle [
    "Legion Eternal Afflict Test", "{3}{B}", "Creature — Zombie Warrior", "2/2",
    "Myriad, afflict 2"
  ]

private def afSneakAfflict : CardDef :=
  fromOracle [
    "Ambush Eternal Afflict Test", "{3}{B}", "Creature — Zombie Ninja", "2/2",
    "Afflict 2",
    "Sneak {1}{B}"
  ]

private def afMorphEternal : CardDef :=
  fromOracle [
    "Masked Eternal Afflict Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Afflict 2",
    "Morph {1}{B}"
  ]

private def afVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman Afflict Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def afVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Afflict Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def afVanilla22B : CardDef :=
  fromOracle [
    "Vanilla Bear B Afflict Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def afVanillaZombie : CardDef :=
  fromOracle [
    "Walking Corpse Afflict Test", "{1}{B}", "Creature — Zombie", "2/2"
  ]

private def afWall05 : CardDef :=
  fromOracle [
    "Stone Wall Afflict Test", "{1}{W}", "Creature — Wall", "0/5",
    "Defender"
  ]

private def afGlobalLord : CardDef :=
  fromOracle [
    "Afflict Warlord Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Creatures you control have afflict 1."
  ]

private def afTribalLord : CardDef :=
  fromOracle [
    "Eternal Chieftain Afflict Test", "{2}{B}", "Creature — Zombie", "2/2",
    "Other Zombies you control have afflict 2."
  ]

private def afGrantSpell : CardDef :=
  fromOracle [
    "Curse of Affliction Test", "{B}", "Instant",
    "Target creature gains afflict 2 until end of turn."
  ]

private def afMassGrantSpell : CardDef :=
  fromOracle [
    "Mass Affliction Test", "{1}{B}", "Instant",
    "Creatures you control gain afflict 1 until end of turn."
  ]

private def afEquipment : CardDef :=
  fromOracle [
    "Blade of Affliction Test", "{2}", "Artifact — Equipment",
    "Equipped creature has afflict 2.",
    "Equip {1}"
  ]

private def afAura : CardDef :=
  fromOracle [
    "Aura of Affliction Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has afflict 2."
  ]

private def afTokenMaker : CardDef :=
  fromOracle [
    "Raise Afflicted Test", "{1}{B}", "Sorcery",
    "Create a 2/2 black Zombie creature token with haste and afflict 2."
  ]

private def afMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Eternal Afflict Test", "{2}{B}", "Creature — Zombie Warrior", "2/2",
    "Max speed — Afflict 2"
  ]

private def afSolvedCase : CardDef :=
  fromOracle [
    "Case of the Afflicted Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have afflict 1."
  ]

private def afInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Eternal Afflict Test", "{2}{B}", "Artifact Creature — Construct Zombie", "2/2",
    "{1}: Harness Harnessed Eternal Afflict Test.",
    "∞ — Afflict 2"
  ]

private def afBackupCard : CardDef :=
  fromOracle [
    "Afflict Instructor Test", "{3}{B}", "Creature — Zombie Warrior", "2/2",
    "Backup 1",
    "Afflict 2"
  ]

private def afPredicateBuff : CardDef :=
  fromOracle [
    "Afflict Banner Test", "{2}{B}", "Enchantment",
    "Creatures with afflict get +1/+1."
  ]

private def afPredicateDepMenace : CardDef :=
  fromOracle [
    "Afflict Discipline Test", "{2}{B}", "Enchantment",
    "Creatures with afflict have menace."
  ]

private def afWithoutCantBlock : CardDef :=
  fromOracle [
    "Afflict Arena Test", "{2}{B}", "Enchantment",
    "Creatures without afflict can't block."
  ]

private def afLoseAfflict2 : CardDef :=
  fromOracle [
    "Soothe Afflict Test", "{W}", "Instant",
    "Target creature loses afflict 2 until end of turn."
  ]

private def afLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Afflict Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def afCantHaveAfflict1 : CardDef :=
  fromOracle [
    "Serene Decree Afflict Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have afflict 1."
  ]

private def afClone : CardDef :=
  fromOracle [
    "Afflict Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Afflict Clone Test enter as a copy of any creature on the battlefield."
  ]

private def afStifle : CardDef :=
  fromOracle [
    "Stifle Afflict Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def afMurder : CardDef :=
  fromOracle [
    "Destroy Afflict Target Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def afDestroyPw : CardDef :=
  fromOracle [
    "Downfall Afflict Test", "{1}{B}", "Instant",
    "Destroy target planeswalker."
  ]

private def afBounce : CardDef :=
  fromOracle [
    "Unsummon Afflict Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def afBlink : CardDef :=
  fromOracle [
    "Blink Afflict Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def afPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Afflict Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def afStealInstant : CardDef :=
  fromOracle [
    "Steal Afflict Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def afStealNonlandInstant : CardDef :=
  fromOracle [
    "Steal Nonland Afflict Test", "{2}{U}", "Instant",
    "Gain control of target nonland permanent an opponent controls."
  ]

private def afRemoveFromCombatSpell : CardDef :=
  fromOracle [
    "Withdraw Afflict Test", "{W}", "Instant",
    "Remove target attacking creature from combat."
  ]

private def afPreventDamageSpell : CardDef :=
  fromOracle [
    "Safe Passage Afflict Test", "{W}", "Instant",
    "Prevent all damage that would be dealt to you this turn."
  ]

private def afPlayerHexproof : CardDef :=
  fromOracle [
    "Hexproof Ward Afflict Test", "{W}", "Enchantment",
    "You have hexproof."
  ]

private def afYouCantLoseLife : CardDef :=
  fromOracle [
    "Cant Lose Life Afflict Test", "{2}", "Artifact",
    "You can't lose life."
  ]

private def afLifeCantChange : CardDef :=
  fromOracle [
    "Life Cant Change Afflict Test", "{2}", "Artifact",
    "Your life total can't change."
  ]

private def afDoubleLifeLossAura : CardDef :=
  fromOracle [
    "Wound Reflection Aura Afflict Test", "{2}{B}", "Enchantment — Aura",
    "Enchant player",
    "If enchanted player would lose life, they lose twice that much life instead."
  ]

private def afOppLoseLifeWatcher : CardDef :=
  fromOracle [
    "Exquisite Watcher Afflict Test", "{2}{B}", "Enchantment",
    "Whenever an opponent loses life, you gain 1 life."
  ]

private def afExtraCombat : CardDef :=
  fromOracle [
    "Second Assault Afflict Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def afVehicle : CardDef :=
  fromOracle [
    "Afflict Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Afflict 2",
    "Crew 1"
  ]

private def afTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Afflict", "{2}{W}", "Legendary Planeswalker — Tamiyo", "5",
    "+1: You gain 1 life."
  ]

private def afZombieDoubler : CardDef :=
  fromOracle [
    "Eternal Resonance Afflict Test", "{3}{B}", "Enchantment",
    "If a triggered ability of a Zombie you control triggers, that ability triggers an additional time."
  ]

private def afAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Afflict Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  let tag : KeywordTag := .param (.counted .afflict)
  let astOk :=
    CountedKeyword.all.contains .afflict &&
    CountedKeyword.afflict.oracleName == "afflict" &&
    CountedKeyword.ofOracle? "afflict" == some .afflict &&
    CountedKeyword.afflict.isCumulative &&
    CountedKeyword.afflict.displayOffset == 15 &&
    (KeywordAbility.counted .afflict 2).displayOrder == 133 &&
    (KeywordAbility.counted .afflict 2).displayOrder < (KeywordAbility.foretell CostSpec.empty).displayOrder &&
    (KeywordAbility.counted .afflict 2).isCumulative &&
    (KeywordAbility.counted .afflict 0).matchesTag tag &&
    (KeywordAbility.counted .afflict 2).matchesTag tag &&
    !(KeywordAbility.counted .bushido 2).matchesTag tag &&
    !(KeywordAbility.counted .frenzy 2).matchesTag tag &&
    !(KeywordAbility.counted .poisonous 2).matchesTag tag &&
    KeywordTag.ofOracle? "afflict" == some tag &&
    tag.oracleName == "afflict" &&
    afEternal2.keywords == #[.counted .afflict 2] &&
    afRedEternal3.keywords == #[.counted .afflict 3] &&
    afHasteAfflict1.keywords == #[Keyword.haste, .counted .afflict 1] &&
    afZeroAfflict.keywords == #[.counted .afflict 0] &&
    afDoubleSame.keywords == #[.counted .afflict 1, .counted .afflict 1] &&
    afDoubleMixed.keywords == #[.counted .afflict 1, .counted .afflict 2]
  let exp := KeywordAbility.expand (.counted .afflict 3)
  let expandOk :=
    exp.triggeredAbilities.size == 1 &&
    exp.staticAbilities.isEmpty &&
    exp.activatedAbilities.isEmpty &&
    exp.specialActions.isEmpty &&
    exp.triggeredAbilities[0]?.any (fun tr =>
      tr.word == .whenever &&
      tr.pattern == .becomesBlocked (.sameAs .this) &&
      tr.interveningIf?.isNone &&
      tr.effect.targets.isEmpty &&
      tr.effect.body == .life (.lose .defendingPlayer (.const 3)))
  let tcOk :=
    HasTextChange.applyTextChanges
      #[.replaceColorWord .black .blue, .replaceCreatureType .zombie .elf]
      (KeywordAbility.counted .afflict 2) == .counted .afflict 2
  -- Negative parse guards: bare/word/negative/variable/extra-token Afflict must fail
  let negOk :=
    Parser.parseKeywordAbility "afflict" == none &&
    Parser.parseKeywordAbility "Afflict" == none &&
    Parser.parseKeywordAbility "afflict two" == none &&
    Parser.parseKeywordAbility "afflict -1" == none &&
    Parser.parseKeywordAbility "afflict X" == none &&
    Parser.parseKeywordAbility "afflict 1 2" == none &&
    (match parseOracleCard "Bad Afflict 1\n{1}{B}\nCreature — Zombie\n2/2\nAfflict" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Afflict 2\n{1}{B}\nCreature — Zombie\n2/2\nAfflict two" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Afflict 3\n{1}{B}\nCreature — Zombie\n2/2\nAfflict -1" with
     | .ok c => c.modellingError?.isSome | .error _ => true) &&
    (match parseOracleCard "Bad Afflict 4\n{1}{B}\nCreature — Zombie\n2/2\nAfflict X" with
     | .ok c => c.modellingError?.isSome | .error _ => true)
  let roundtripsOk :=
    [afEternal2, afRedEternal3, afHasteAfflict1, afZeroPower, afZeroAfflict,
     afDoubleSame, afDoubleMixed, afFirstStriker, afDoubleStriker, afTrampler,
     afLifelinker, afInfecter, afMyriadAfflict, afSneakAfflict, afMorphEternal,
     afGlobalLord, afTribalLord, afGrantSpell, afMassGrantSpell, afEquipment,
     afAura, afTokenMaker, afMaxSpeedCard, afSolvedCase, afInfinityCard,
     afBackupCard, afPredicateBuff, afPredicateDepMenace, afWithoutCantBlock,
     afLoseAfflict2, afCantHaveAfflict1, afVehicle].all afRoundtripOk &&
    afEternal2.renderFullOracle.contains "Afflict 2" &&
    (afDoubleSame.renderFullOracle.splitOn "Afflict 1").length == 3 &&
    afGlobalLord.renderFullOracle.contains "Creatures you control have afflict 1." &&
    afGrantSpell.renderFullOracle.contains "Target creature gains afflict 2 until end of turn." &&
    afPredicateBuff.renderFullOracle.contains "Creatures with afflict get +1/+1." &&
    afWithoutCantBlock.renderFullOracle.contains "Creature without afflict can't block." &&
    afLoseAfflict2.renderFullOracle.contains "Target creature loses afflict 2 until end of turn." &&
    afCantHaveAfflict1.renderFullOracle.contains "Creatures your opponents control can't have afflict 1."
  astOk && expandOk && tcOk && negOk && roundtripsOk

/-! ### 2. CR 702.130a: Core "Becomes Blocked" Semantics, Loss of Life & Timing -/

-- 2a. Blocked by 1 creature (priority on stack before life loss, resolves before combat damage),
-- blocked by 2 creatures (triggers ONLY ONCE per CR 509.3c), and lethal Afflict kill via
-- CR 704.5a SBA during Declare Blockers before combat damage is ever assigned/dealt
#guard
  -- (i) Blocked by 1 creature: triggers onto stack (life still 20 while on stack), resolves to 18 before combat damage
  let g1 := addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let atk1 := (namedPermanent g1 "Khenra Eternal Afflict Test").id
  let blk1 := (namedPermanent g1 "Stone Wall Afflict Test").id
  let g1Stack := afDeclareBlockersToStack (afAttackIntoBlockers g1 #[atk1]) #[(blk1, atk1)]
  let g1Res := Idle.settle g1Stack 20
  let g1Post := skipTo g1Res .postcombatMain 80
  let singleBlockOk :=
    g1Stack.step == .declareBlockers &&
    g1Stack.stack.size == 1 &&
    afLife g1Stack ⟨1⟩ == 20 &&
    g1Res.step == .declareBlockers &&
    g1Res.stack.isEmpty &&
    afLife g1Res ⟨1⟩ == 18 &&
    afLife g1Post ⟨1⟩ == 18 &&
    onBattlefield g1Post "Khenra Eternal Afflict Test" &&
    onBattlefield g1Post "Stone Wall Afflict Test"
  -- (ii) Blocked by 2 creatures: CR 509.3c triggers ONLY ONCE (life 20 -> 18, NOT 16!)
  let g2 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩) afVanilla22B ⟨1⟩ ⟨1⟩
  let atk2 := (namedPermanent g2 "Khenra Eternal Afflict Test").id
  let blk2a := (namedPermanent g2 "Vanilla Bear Afflict Test").id
  let blk2b := (namedPermanent g2 "Vanilla Bear B Afflict Test").id
  let g2Stack := afDeclareBlockersToStack (afAttackIntoBlockers g2 #[atk2]) #[(blk2a, atk2), (blk2b, atk2)]
  let g2Res := Idle.settle g2Stack 20
  let multiBlockSingleTriggerOk :=
    g2Stack.stack.size == 1 &&
    afLife g2Res ⟨1⟩ == 18
  -- (iii) Lethal Afflict kill in Declare Blockers: defending player at 2 life blocks Afflict 2 ->
  -- drops to 0 life and loses via CR 704.5a SBA during Declare Blockers BEFORE combat damage!
  let gL0 := (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩).loseLife ⟨1⟩ 18
  let lAtk := (namedPermanent gL0 "Khenra Eternal Afflict Test").id
  let lBlk := (namedPermanent gL0 "Stone Wall Afflict Test").id
  let gLStack := afDeclareBlockersToStack (afAttackIntoBlockers gL0 #[lAtk]) #[(lBlk, lAtk)]
  let gLRes := Idle.settle gLStack 30
  let lethalInBlockersOk :=
    afLife gLStack ⟨1⟩ == 2 &&
    !gLStack.over &&
    gLRes.over &&
    gLRes.step == .declareBlockers &&
    gLRes.result == some (.won ⟨0⟩) &&
    afLife gLRes ⟨1⟩ == 0
  singleBlockOk && multiBlockSingleTriggerOk && lethalInBlockersOk

-- 2b. Non-trigger guards: unblocked attacker, blocking creature with Afflict (contrast with Bushido),
-- Sneak entering attacking after blockers are declared (CR 508.4 / 702.190), and non-attacking creature
#guard
  -- (i) Unblocked attacker with Afflict 2 -> no Afflict trigger, deals only 2 combat damage (20 -> 18)
  let gU0 := addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩
  let uAtk := (namedPermanent gU0 "Khenra Eternal Afflict Test").id
  let gUStack := afDeclareBlockersToStack (afAttackIntoBlockers gU0 #[uAtk]) #[]
  let gUPost := skipTo gUStack .postcombatMain 80
  let unblockedNoTrig :=
    gUStack.stack.isEmpty &&
    afLife gUStack ⟨1⟩ == 20 &&
    afLife gUPost ⟨1⟩ == 18
  -- (ii) Blocking creature with Afflict 2 does NOT trigger when blocking (contrast with Bushido!)
  let gDef0 := addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afEternal2 ⟨1⟩ ⟨1⟩
  let defAtk := (namedPermanent gDef0 "Vanilla Bear Afflict Test").id
  let defBlk := (namedPermanent gDef0 "Khenra Eternal Afflict Test").id
  let gDefStack := afDeclareBlockersToStack (afAttackIntoBlockers gDef0 #[defAtk]) #[(defBlk, defAtk)]
  let blockingNoTrig :=
    gDefStack.stack.isEmpty &&
    afLife gDefStack ⟨0⟩ == 20 &&
    afLife gDefStack ⟨1⟩ == 20
  -- (iii) Sneak + Afflict 2: enters attacking AFTER blockers are declared -> unblocked, does NOT trigger Afflict!
  let gSn0 := addToHand (afEveryColor (addPermanent afMain afVanilla11 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) afSneakAfflict ⟨0⟩
  let snInit := (namedPermanent gSn0 "Vanilla Footman Afflict Test").id
  let snCard := (handCardNamed gSn0 ⟨0⟩ "Ambush Eternal Afflict Test").id
  let gSnUnb := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gSn0 #[snInit]) #[]) ⟨0⟩ 4
  let gSnCast := Idle.settle (mustApply (mustApply gSnUnb ⟨0⟩ (.castWithSneak snCard snInit)) ⟨0⟩ .pay) 30
  let sneakNoTrig :=
    onBattlefield gSnCast "Ambush Eternal Afflict Test" &&
    gSnCast.stack.isEmpty &&
    afLife gSnCast ⟨1⟩ == 20
  -- (iv) Non-attacking Afflict creature sitting idle while another creature is blocked -> does NOT trigger!
  let gIdle0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let iBear := (namedPermanent gIdle0 "Vanilla Bear Afflict Test").id
  let iWall := (namedPermanent gIdle0 "Stone Wall Afflict Test").id
  let gIdleStack := afDeclareBlockersToStack (afAttackIntoBlockers gIdle0 #[iBear]) #[(iWall, iBear)]
  let idleNoTrig := gIdleStack.stack.isEmpty && afLife gIdleStack ⟨1⟩ == 20
  unblockedNoTrig && blockingNoTrig && sneakNoTrig && idleNoTrig

-- 2c. Loss-of-life vs. damage & targeting distinctions (CR 119.3 / 119.8 / 120.3):
-- bypasses damage prevention & player hexproof, does NOT trigger Lifelink or deal Infect poison,
-- honors `"You can't lose life"` (CR 119.8) & `"Your life total can't change"`, doubles under
-- life-loss replacement, triggers opponent-life-loss watchers, and `Afflict 0` triggers without
-- emitting a life-loss event
#guard
  -- (i) Damage prevention (`Prevent all damage that would be dealt to you this turn`) does NOT prevent Afflict!
  let gDp0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afPreventDamageSpell ⟨1⟩
  let dpAtk := (namedPermanent gDp0 "Khenra Eternal Afflict Test").id
  let dpBlk := (namedPermanent gDp0 "Stone Wall Afflict Test").id
  let dpFog := (handCardNamed gDp0 ⟨1⟩ "Safe Passage Afflict Test").id
  let gDpStack := afDeclareBlockersToStack (afAttackIntoBlockers gDp0 #[dpAtk]) #[(dpBlk, dpAtk)]
  let gDpP1 := afEveryColor (mustApply gDpStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gDpDone := Idle.settle (mustApply (mustApply gDpP1 ⟨1⟩ (.cast dpFog)) ⟨1⟩ .pay) 30
  let bypassesPreventionOk := afLife gDpDone ⟨1⟩ == 18
  -- (ii) Player with Hexproof still loses life (Afflict does not target!)
  let gHx0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afPlayerHexproof ⟨1⟩ ⟨1⟩
  let hxAtk := (namedPermanent gHx0 "Khenra Eternal Afflict Test").id
  let hxBlk := (namedPermanent gHx0 "Stone Wall Afflict Test").id
  let gHxRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gHx0 #[hxAtk]) #[(hxBlk, hxAtk)]) 20
  let bypassesHexproofOk := afLife gHxRes ⟨1⟩ == 18
  -- (iii) Lifelink + Afflict 2: Afflict life loss is NOT damage, so controller stays at 20 during Declare Blockers!
  let gLl0 := addPermanent (addPermanent afMain afLifelinker ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let llAtk := (namedPermanent gLl0 "Sanguine Eternal Afflict Test").id
  let llBlk := (namedPermanent gLl0 "Stone Wall Afflict Test").id
  let gLlRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gLl0 #[llAtk]) #[(llBlk, llAtk)]) 20
  let notLifelinkOk :=
    gLlRes.step == .declareBlockers &&
    afLife gLlRes ⟨0⟩ == 20 &&
    afLife gLlRes ⟨1⟩ == 18
  -- (iv) Infect + Afflict 2: Afflict causes 2 life loss (NOT 2 poison counters!)
  let gIn0 := addPermanent (addPermanent afMain afInfecter ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let inAtk := (namedPermanent gIn0 "Blighted Eternal Afflict Test").id
  let inBlk := (namedPermanent gIn0 "Stone Wall Afflict Test").id
  let gInRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gIn0 #[inAtk]) #[(inBlk, inAtk)]) 20
  let notInfectOk :=
    afLife gInRes ⟨1⟩ == 18 &&
    afPoison gInRes ⟨1⟩ == 0
  -- (v) `"You can't lose life"` (CR 119.8) and `"Your life total can't change"` prevent Afflict life loss!
  let gCl0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afYouCantLoseLife ⟨1⟩ ⟨1⟩
  let clAtk := (namedPermanent gCl0 "Khenra Eternal Afflict Test").id
  let clBlk := (namedPermanent gCl0 "Stone Wall Afflict Test").id
  let gClRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gCl0 #[clAtk]) #[(clBlk, clAtk)]) 20
  let gLc0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afLifeCantChange ⟨1⟩ ⟨1⟩
  let lcAtk := (namedPermanent gLc0 "Khenra Eternal Afflict Test").id
  let lcBlk := (namedPermanent gLc0 "Stone Wall Afflict Test").id
  let gLcRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gLc0 #[lcAtk]) #[(lcBlk, lcAtk)]) 20
  let lifeLockOk := afLife gClRes ⟨1⟩ == 20 && afLife gLcRes ⟨1⟩ == 20
  -- (vi) Life-loss doubling replacement (`If enchanted player would lose life, they lose twice that much life instead`)
  -- doubles Afflict 2 into 4 life lost (20 -> 16)!
  let gDb0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afDoubleLifeLossAura ⟨0⟩ ⟨0⟩
  let gDb1 := gDb0.attachAuraToPlayer (namedPermanent gDb0 "Wound Reflection Aura Afflict Test") ⟨1⟩
  let dbAtk := (namedPermanent gDb1 "Khenra Eternal Afflict Test").id
  let dbBlk := (namedPermanent gDb1 "Stone Wall Afflict Test").id
  let gDbRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gDb1 #[dbAtk]) #[(dbBlk, dbAtk)]) 20
  let lifeLossDoubleOk := afLife gDbRes ⟨1⟩ == 16
  -- (vii) Life-loss trigger watcher: Afflict 2 triggers `"Whenever an opponent loses life, you gain 1 life."` (P0: 20 -> 21),
  -- whereas `Afflict 0` still triggers onto the stack (size == 1) but emits NO life-loss event (P0 stays 20, P1 stays 20)!
  let gW0 := addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afOppLoseLifeWatcher ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let wAtk := (namedPermanent gW0 "Khenra Eternal Afflict Test").id
  let wBlk := (namedPermanent gW0 "Stone Wall Afflict Test").id
  let gWRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gW0 #[wAtk]) #[(wBlk, wAtk)]) 30
  let gZ0 := addPermanent (addPermanent (addPermanent afMain afZeroAfflict ⟨0⟩ ⟨0⟩) afOppLoseLifeWatcher ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let zAtk := (namedPermanent gZ0 "Merciful Eternal Afflict Test").id
  let zBlk := (namedPermanent gZ0 "Stone Wall Afflict Test").id
  let gZStack := afDeclareBlockersToStack (afAttackIntoBlockers gZ0 #[zAtk]) #[(zBlk, zAtk)]
  let gZRes := Idle.settle gZStack 30
  let watcherAndZeroOk :=
    afLife gWRes ⟨1⟩ == 18 &&
    afLife gWRes ⟨0⟩ == 21 &&
    gZStack.stack.size == 1 &&
    afLife gZRes ⟨1⟩ == 20 &&
    afLife gZRes ⟨0⟩ == 20
  bypassesPreventionOk && bypassesHexproofOk && notLifelinkOk && notInfectOk &&
    lifeLockOk && lifeLossDoubleOk && watcherAndZeroOk

-- 2d. Special combat paths: Planeswalker attacks (blocked -> PW controller loses N life while PW
-- stays in combat, whereas destroying PW while attacker stays in combat leaves no defending player
-- per CR 506.4c / 508.5 so Afflict does nothing; unblocked -> no trigger), Myriad entering attacking
-- before Declare Blockers (CR 509.3c), Trample + Afflict, First strike / Double strike, 0-power
-- blocked attacker, multiple combats, and crewed Vehicle
#guard
  -- (i) Attacking a planeswalker: blocked -> PW's controller (P1) loses 2 life while PW stays in combat;
  -- if PW is destroyed while the attacker remains in combat, CR 506.4c / 508.5 leave NO defending player
  -- so Afflict causes no life loss (P1 stays at 20); unblocked -> no Afflict trigger!
  let gPw0 := addToHand (addPermanent (addPermanent (FraRulingTests.enterPermanent afMain afTestPlaneswalker ⟨1⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afDestroyPw ⟨0⟩
  let pwAtk := (namedPermanent gPw0 "Khenra Eternal Afflict Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Afflict").id
  let pwBlk := (namedPermanent gPw0 "Stone Wall Afflict Test").id
  let pwKill := (handCardNamed gPw0 ⟨0⟩ "Downfall Afflict Test").id
  let gPwUnbStack := afDeclareBlockersToStack (afAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[]
  let gPwBlkStack := afDeclareBlockersToStack (afAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[(pwBlk, pwAtk)]
  let gPwRes := Idle.settle gPwBlkStack 20
  -- Destroy the planeswalker while Afflict is on stack and attacker stays in combat ->
  -- CR 506.4c: attacker is no longer attacking anything -> CR 508.5: no defending player -> P1 stays at 20!
  let gPwBlkMana := afEveryColor gPwBlkStack ⟨0⟩ 4
  let gPwKilled := Idle.settle (mustApply (mustApply (mustApply gPwBlkMana ⟨0⟩ (.cast pwKill)) ⟨0⟩ (.target (.permanent pwId))) ⟨0⟩ .pay) 30
  let planeswalkerOk :=
    gPwUnbStack.stack.isEmpty &&
    gPwBlkStack.stack.size == 1 &&
    afLife gPwRes ⟨1⟩ == 18 &&
    !onBattlefield gPwKilled "Test Walker Afflict" &&
    afLife gPwKilled ⟨1⟩ == 20
  -- (ii) Myriad + Afflict 2 in 3-player FFA: token enters attacking during Declare Attackers;
  -- opp3A does not block original, opp3B blocks Myriad token -> ONLY opp3B loses 2 life (CR 509.3c)!
  let gMy0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := gMy0.activePlayer
  let opps3 := gMy0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let gMy1 := addPermanent (addPermanent gMy0 afMyriadAfflict ap3 ap3) afWall05 opp3B opp3B
  let myId := (namedPermanent gMy1 "Legion Eternal Afflict Test").id
  let myWallB := (namedPermanent gMy1 "Stone Wall Afflict Test").id
  let gMyAtk := mustApply (skipToPending gMy1 .declareAttackers 40) ap3 (.declareAttackers #[myId] (defender := some opp3A))
  let rec afResolveMyriad (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == .declareBlockers && g.pending == .declareBlockers then g
      else
        match g.pending with
        | .resolutionChoice p (.chooseBool ..) => afResolveMyriad (mustApply g p .accept) n
        | _ => afResolveMyriad (applyIdle g) n
  let gMyBlk1 := afResolveMyriad gMyAtk 40
  let myTok? := gMyBlk1.battlefield.find? fun o => o.id != myId && o.printed.isToken && o.status.attacking
  let myriadOk :=
    match myTok? with
    | none => false
    | some tok =>
      -- opp3A declares no blockers; opp3B blocks the Myriad token
      let gMyBlk2 :=
        if gMyBlk1.currentBlockersPlayer == opp3A then
          mustApply gMyBlk1 opp3A (.declareBlockers #[])
        else
          mustApply gMyBlk1 opp3B (.declareBlockers #[(myWallB, tok.id)])
      let gMyStack :=
        if gMyBlk2.pending == .declareBlockers then
          if gMyBlk2.currentBlockersPlayer == opp3B then
            afStackWaitingTriggers (mustApply gMyBlk2 opp3B (.declareBlockers #[(myWallB, tok.id)]))
          else
            afStackWaitingTriggers (mustApply gMyBlk2 opp3A (.declareBlockers #[]))
        else afStackWaitingTriggers gMyBlk2
      let gMyRes := Idle.settle gMyStack 30
      gMyStack.stack.size == 1 &&
      afLife gMyRes opp3A == 20 &&
      afLife gMyRes opp3B == 18
  -- (iii) Trample + Afflict 2: 4/4 blocked by 1/1 -> 2 life lost in Declare Blockers + 3 trample damage = 15 life!
  let gTr0 := addPermanent (addPermanent afMain afTrampler ⟨0⟩ ⟨0⟩) afVanilla11 ⟨1⟩ ⟨1⟩
  let trAtk := (namedPermanent gTr0 "Trampling Eternal Afflict Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Footman Afflict Test").id
  let gTrStack := afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trAtk]) #[(trBlk, trAtk)]
  let gTrRes := Idle.settle gTrStack 20
  let gTrPost := skipTo gTrRes .postcombatMain 80
  let trampleOk :=
    afLife gTrRes ⟨1⟩ == 18 &&
    afLife gTrPost ⟨1⟩ == 15
  -- (iv) First strike & Double strike: Afflict resolves in Declare Blockers before First strike combat damage,
  -- and 0/3 with Afflict 2 still causes 2 life loss when blocked!
  let gFs0 := addPermanent (addPermanent afMain afFirstStriker ⟨0⟩ ⟨0⟩) afVanilla11 ⟨1⟩ ⟨1⟩
  let fsAtk := (namedPermanent gFs0 "Swift Eternal Afflict Test").id
  let fsBlk := (namedPermanent gFs0 "Vanilla Footman Afflict Test").id
  let gFsRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gFs0 #[fsAtk]) #[(fsBlk, fsAtk)]) 20
  let gFsPost := skipTo gFsRes .postcombatMain 80
  let gDs0 := addPermanent (addPermanent afMain afDoubleStriker ⟨0⟩ ⟨0⟩) afVanilla11 ⟨1⟩ ⟨1⟩
  let dsAtk := (namedPermanent gDs0 "Twin-Strike Eternal Afflict Test").id
  let dsBlk := (namedPermanent gDs0 "Vanilla Footman Afflict Test").id
  let gDsPost := skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gDs0 #[dsAtk]) #[(dsBlk, dsAtk)]) .postcombatMain 100
  let gZp0 := addPermanent (addPermanent afMain afZeroPower ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩
  let zpAtk := (namedPermanent gZp0 "Hollow Eternal Afflict Test").id
  let zpBlk := (namedPermanent gZp0 "Vanilla Bear Afflict Test").id
  let gZpRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gZp0 #[zpAtk]) #[(zpBlk, zpAtk)]) 20
  let combatTimingOk :=
    afLife gFsRes ⟨1⟩ == 18 &&
    !onBattlefield gFsPost "Vanilla Footman Afflict Test" &&
    afLife gFsPost ⟨1⟩ == 18 &&
    afLife gDsPost ⟨1⟩ == 18 &&
    afLife gZpRes ⟨1⟩ == 18
  -- (v) Multiple combats in one turn: blocked in combat 1 (-2 life) and blocked again in extra combat (-2 life -> 16)!
  let gEc0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afExtraCombat ⟨0⟩
  let ecAtk := (namedPermanent gEc0 "Khenra Eternal Afflict Test").id
  let ecBlk := (namedPermanent gEc0 "Stone Wall Afflict Test").id
  let ecSp := (handCardNamed gEc0 ⟨0⟩ "Second Assault Afflict Test").id
  let gEcPost1 := afEveryColor (skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gEc0 #[ecAtk]) #[(ecBlk, ecAtk)]) .postcombatMain 80) ⟨0⟩ 6
  let gEcCast := Idle.settle (mustApply (mustApply gEcPost1 ⟨0⟩ (.cast ecSp)) ⟨0⟩ .pay) 30
  let gEcPost2 := skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gEcCast #[ecAtk]) #[(ecBlk, ecAtk)]) .postcombatMain 80
  let extraCombatOk := afLife gEcPost1 ⟨1⟩ == 18 && afLife gEcPost2 ⟨1⟩ == 16
  -- (vi) Crewed Vehicle with Afflict 2 triggers when blocked -> defending player loses 2 life!
  let gVh0 := addPermanent (addPermanent (addPermanent afMain afVehicle ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let vhId := (namedPermanent gVh0 "Afflict Chariot Test").id
  let vhPilot := (namedPermanent gVh0 "Vanilla Bear Afflict Test").id
  let vhBlk := (namedPermanent gVh0 "Stone Wall Afflict Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[vhPilot])) 20
  let gVhRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gVhCrewed #[vhId]) #[(vhBlk, vhId)]) 20
  let vehicleOk := afLife gVhRes ⟨1⟩ == 18
  planeswalkerOk && myriadOk && trampleOk && combatTimingOk && extraCombatOk && vehicleOk

/-! ### 3. Mid-Stack Resolution & CR 508.5 Defending-Player Preservation -/

-- 3a. Blocker destroyed, attacker loses all abilities (CR 113.7a), attacker destroyed,
-- bounced, or blinked (CR 400.7) while Afflict is on the stack -> defending player still loses 2 life!
#guard
  -- (i) Blocker destroyed while Afflict is on stack -> defending player still loses 2 life!
  let gBr0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩) afMurder ⟨0⟩
  let brAtk := (namedPermanent gBr0 "Khenra Eternal Afflict Test").id
  let brBlk := (namedPermanent gBr0 "Vanilla Bear Afflict Test").id
  let brSp := (handCardNamed gBr0 ⟨0⟩ "Destroy Afflict Target Test").id
  let gBrStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gBr0 #[brAtk]) #[(brBlk, brAtk)]) ⟨0⟩ 4
  let gBrDone := Idle.settle (mustApply (mustApply (mustApply gBrStack ⟨0⟩ (.cast brSp)) ⟨0⟩ (.target (.permanent brBlk))) ⟨0⟩ .pay) 30
  let blockerRemovedOk := !onBattlefield gBrDone "Vanilla Bear Afflict Test" && afLife gBrDone ⟨1⟩ == 18
  -- (ii) Attacker loses all abilities while Afflict is on stack (CR 113.7a) -> still loses 2 life!
  let gLa0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afLoseAllInstant ⟨0⟩
  let laAtk := (namedPermanent gLa0 "Khenra Eternal Afflict Test").id
  let laBlk := (namedPermanent gLa0 "Stone Wall Afflict Test").id
  let laSp := (handCardNamed gLa0 ⟨0⟩ "Humble Afflict Test").id
  let gLaStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gLa0 #[laAtk]) #[(laBlk, laAtk)]) ⟨0⟩ 4
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply gLaStack ⟨0⟩ (.cast laSp)) ⟨0⟩ (.target (.permanent laAtk))) ⟨0⟩ .pay) 30
  let loseAllAfterTrigOk := afLife gLaDone ⟨1⟩ == 18
  -- (iii) Attacker destroyed before Afflict resolves -> LKI defending player still loses 2 life!
  let gDk0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afMurder ⟨1⟩
  let dkAtk := (namedPermanent gDk0 "Khenra Eternal Afflict Test").id
  let dkBlk := (namedPermanent gDk0 "Stone Wall Afflict Test").id
  let dkSp := (handCardNamed gDk0 ⟨1⟩ "Destroy Afflict Target Test").id
  let gDkStack := afDeclareBlockersToStack (afAttackIntoBlockers gDk0 #[dkAtk]) #[(dkBlk, dkAtk)]
  let gDkP1 := afEveryColor (mustApply gDkStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gDkDone := Idle.settle (mustApply (mustApply (mustApply gDkP1 ⟨1⟩ (.cast dkSp)) ⟨1⟩ (.target (.permanent dkAtk))) ⟨1⟩ .pay) 30
  let destroyedSourceOk := !onBattlefield gDkDone "Khenra Eternal Afflict Test" && afLife gDkDone ⟨1⟩ == 18
  -- (iv) Attacker bounced before Afflict resolves (CR 400.7) -> defending player still loses 2 life!
  let gBo0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afBounce ⟨0⟩
  let boAtk := (namedPermanent gBo0 "Khenra Eternal Afflict Test").id
  let boBlk := (namedPermanent gBo0 "Stone Wall Afflict Test").id
  let boSp := (handCardNamed gBo0 ⟨0⟩ "Unsummon Afflict Test").id
  let gBoStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gBo0 #[boAtk]) #[(boBlk, boAtk)]) ⟨0⟩ 4
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply gBoStack ⟨0⟩ (.cast boSp)) ⟨0⟩ (.target (.permanent boAtk))) ⟨0⟩ .pay) 30
  let bouncedSourceOk := !onBattlefield gBoDone "Khenra Eternal Afflict Test" && afLife gBoDone ⟨1⟩ == 18
  -- (v) Attacker blinked before Afflict resolves (CR 400.7) -> defending player still loses 2 life!
  let gBl0 := addToHand (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afBlink ⟨0⟩
  let blAtk := (namedPermanent gBl0 "Khenra Eternal Afflict Test").id
  let blBlk := (namedPermanent gBl0 "Stone Wall Afflict Test").id
  let blSp := (handCardNamed gBl0 ⟨0⟩ "Blink Afflict Test").id
  let gBlStack := afEveryColor (afDeclareBlockersToStack (afAttackIntoBlockers gBl0 #[blAtk]) #[(blBlk, blAtk)]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSp)) ⟨0⟩ (.target (.permanent blAtk))) ⟨0⟩ .pay) 30
  let blinkedSourceOk := (namedPermanent gBlDone "Khenra Eternal Afflict Test").id != blAtk && afLife gBlDone ⟨1⟩ == 18
  blockerRemovedOk && loseAllAfterTrigOk && destroyedSourceOk && bouncedSourceOk && blinkedSourceOk

-- 3b. CR 506.4c, CR 508.5 & CR 800.4a in 3-player FFA: P0 attacks opp3B with Afflict 2 AND opp3A with vanilla Bear.
-- opp3B blocks Afflict 2; opp3A leaves Bear unblocked. In response to Afflict 2:
-- (i) attacker removed from combat, (ii) attacker phased out (CR 702.26b), (iii) attacker stolen (by opp3A or opp3B)
-- -> opp3B STILL loses 2 life, opp3A stays at 20!
-- (iv) attacking opp3B's planeswalker:
--   (a) PW destroyed FIRST (CR 506.4c already ended that attack), THEN attacker removed from combat
--       -> CR 508.5 yields NO defending player -> opp3B stays at 20, opp3A stays at 20!
--   (b) attacker removed from combat while PW is STILL live -> CR 508.5 names PW's controller -> opp3B loses 2, opp3A stays at 20!
--   (c) attacker removed from combat FIRST while PW is live, THEN PW destroyed before Afflict resolves
--       -> CR 508.5 names PW's controller via LKI -> opp3B loses 2, opp3A stays at 20!
-- (v) opp3B concedes while Afflict 2 is on stack (CR 800.4a) -> no life loss, opp3A stays at 20!
#guard
  let g3Base := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3Base.activePlayer
  let opps3 := g3Base.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let setup3p (extraSpell : CardDef) (holder : PlayerId) : Game × ObjectId × ObjectId :=
    let g0 := addToHand
      (addPermanent (addPermanent (addPermanent g3Base afEternal2 ap3 ap3) afVanilla22 ap3 ap3) afWall05 opp3B opp3B)
      extraSpell holder
    let atkB := (namedPermanent g0 "Khenra Eternal Afflict Test").id
    let atkA := (namedPermanent g0 "Vanilla Bear Afflict Test").id
    let blkB := (namedPermanent g0 "Stone Wall Afflict Test").id
    let spId := (handCardNamed g0 holder extraSpell.name).id
    let gDecl := mustApply (skipToPending g0 .declareAttackers 40) ap3
      (.declareAttackers #[atkA, atkB] (each := #[some opp3A, some opp3B]))
    let gBlk1 := skipToPending gDecl .declareBlockers 40
    let gBlk2 := mustApply gBlk1 opp3A (.declareBlockers #[])
    let gStack := afEveryColor (afStackWaitingTriggers (mustApply gBlk2 opp3B (.declareBlockers #[(blkB, atkB)]))) holder 4
    (gStack, atkB, spId)
  -- (i) Removed from combat in response -> opp3B loses 2 (20 -> 18), opp3A stays 20!
  let (gRfcStack, rfcAtk, rfcSp) := setup3p afRemoveFromCombatSpell ap3
  let gRfcDone := Idle.settle (mustApply (mustApply (mustApply gRfcStack ap3 (.cast rfcSp)) ap3 (.target (.permanent rfcAtk))) ap3 .pay) 30
  let rfcOk :=
    !(gRfcDone.object! rfcAtk).status.attacking &&
    afLife gRfcDone opp3B == 18 &&
    afLife gRfcDone opp3A == 20
  -- (ii) Phased out in response (CR 702.26b) -> opp3B loses 2 (20 -> 18), opp3A stays 20!
  let (gPhStack, phAtk, phSp) := setup3p afPhaseOutSpell ap3
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply gPhStack ap3 (.cast phSp)) ap3 (.target (.permanent phAtk))) ap3 .pay) 30
  let phaseOutOk :=
    (gPhDone.object! phAtk).status.phasedOut &&
    afLife gPhDone opp3B == 18 &&
    afLife gPhDone opp3A == 20
  -- (iii-a) Stolen by opp3A in response (control change removes from combat!) -> opp3B loses 2, opp3A stays 20!
  let (gStStack, stAtk, stSp) := setup3p afStealInstant opp3A
  let gStP1 := mustApply gStStack ap3 .pass
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 opp3A (.cast stSp)) opp3A (.target (.permanent stAtk))) opp3A .pay) 30
  -- (iii-b) Stolen by opp3B (the defending player themselves!) in response -> opp3B STILL loses 2, opp3A stays 20!
  let (gStBStack, stBAtk, stBSp) := setup3p afStealInstant opp3B
  let gStBP2 := mustApply (mustApply gStBStack ap3 .pass) opp3A .pass
  let gStBDone := Idle.settle (mustApply (mustApply (mustApply gStBP2 opp3B (.cast stBSp)) opp3B (.target (.permanent stBAtk))) opp3B .pay) 30
  let stealOk :=
    gStDone.controlledBy (gStDone.object! stAtk) opp3A &&
    !(gStDone.object! stAtk).status.attacking &&
    afLife gStDone opp3B == 18 &&
    afLife gStDone opp3A == 20 &&
    gStBDone.controlledBy (gStBDone.object! stBAtk) opp3B &&
    !(gStBDone.object! stBAtk).status.attacking &&
    afLife gStBDone opp3B == 18 &&
    afLife gStBDone opp3A == 20
  -- (iv) Attacking opp3B's planeswalker in 3-player FFA:
  let gPw3Base := addToHand (addToHand
    (addPermanent (addPermanent (addPermanent (FraRulingTests.enterPermanent g3Base afTestPlaneswalker opp3B) afEternal2 ap3 ap3) afVanilla22 ap3 ap3) afWall05 opp3B opp3B)
    afDestroyPw ap3) afRemoveFromCombatSpell ap3
  let pw3Id := (namedPermanent gPw3Base "Test Walker Afflict").id
  let pw3AtkB := (namedPermanent gPw3Base "Khenra Eternal Afflict Test").id
  let pw3AtkA := (namedPermanent gPw3Base "Vanilla Bear Afflict Test").id
  let pw3BlkB := (namedPermanent gPw3Base "Stone Wall Afflict Test").id
  let pw3Kill := (handCardNamed gPw3Base ap3 "Downfall Afflict Test").id
  let pw3Rfc := (handCardNamed gPw3Base ap3 "Withdraw Afflict Test").id
  let gPw3Decl := mustApply (skipToPending gPw3Base .declareAttackers 40) ap3
    (.declareAttackers #[pw3AtkA, pw3AtkB] (each := #[some opp3A, none]) (planeswalkers := #[none, some pw3Id]))
  let gPw3Blk1 := skipToPending gPw3Decl .declareBlockers 40
  let gPw3Blk2 := mustApply gPw3Blk1 opp3A (.declareBlockers #[])
  let gPw3Stack := afEveryColor (afStackWaitingTriggers (mustApply gPw3Blk2 opp3B (.declareBlockers #[(pw3BlkB, pw3AtkB)]))) ap3 6
  -- (iv-a) Destroy PW FIRST (resolves!), THEN remove attacker from combat -> CR 506.4c already ended the attack
  -- before attacker removal, so CR 508.5 yields NO defending player (opp3B stays 20, opp3A stays 20)!
  let gPwFirstCast := mustApply (mustApply (mustApply gPw3Stack ap3 (.cast pw3Kill)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gPwFirstKilled := mustApply (mustApply (mustApply gPwFirstCast ap3 .pass) opp3A .pass) opp3B .pass
  let gPwFirstRfc := mustApply (mustApply (mustApply gPwFirstKilled ap3 (.cast pw3Rfc)) ap3 (.target (.permanent pw3AtkB))) ap3 .pay
  let gPwFirstDone := Idle.settle gPwFirstRfc 40
  let pwDestroyedThenRfcOk :=
    !onBattlefield gPwFirstDone "Test Walker Afflict" &&
    !(gPwFirstDone.object! pw3AtkB).status.attacking &&
    afLife gPwFirstDone opp3B == 20 &&
    afLife gPwFirstDone opp3A == 20
  -- (iv-b) Remove attacker from combat while PW stays live -> CR 508.5 sentence 2 names PW's controller -> opp3B loses 2!
  let gRfcLiveDone := Idle.settle (mustApply (mustApply (mustApply gPw3Stack ap3 (.cast pw3Rfc)) ap3 (.target (.permanent pw3AtkB))) ap3 .pay) 40
  let rfcWhilePwLiveOk :=
    onBattlefield gRfcLiveDone "Test Walker Afflict" &&
    !(gRfcLiveDone.object! pw3AtkB).status.attacking &&
    afLife gRfcLiveDone opp3B == 18 &&
    afLife gRfcLiveDone opp3A == 20
  -- (iv-c) Remove attacker from combat FIRST (resolves while PW is live!), THEN destroy PW before Afflict resolves
  -- -> CR 508.5 sentence 2 names PW's controller (via LKI) -> opp3B loses 2, opp3A stays 20!
  let gRfcFirstCast := mustApply (mustApply (mustApply gPw3Stack ap3 (.cast pw3Rfc)) ap3 (.target (.permanent pw3AtkB))) ap3 .pay
  let gRfcFirstRemoved := mustApply (mustApply (mustApply gRfcFirstCast ap3 .pass) opp3A .pass) opp3B .pass
  let gRfcFirstKill := mustApply (mustApply (mustApply gRfcFirstRemoved ap3 (.cast pw3Kill)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gRfcFirstDone := Idle.settle gRfcFirstKill 40
  let rfcThenPwDestroyedOk :=
    !onBattlefield gRfcFirstDone "Test Walker Afflict" &&
    !(gRfcFirstDone.object! pw3AtkB).status.attacking &&
    afLife gRfcFirstDone opp3B == 18 &&
    afLife gRfcFirstDone opp3A == 20
  -- (iv-d) Remove attacker from combat FIRST while PW is live, THEN active player steals PW (CR 508.5 sentence 2 +
  -- CR 608.2h): active player is now PW's controller (even though not an opponent!) and loses 2 life, both while PW
  -- stays on the battlefield and if PW is destroyed after that control change!
  let gStealPw0 := addToHand (afEveryColor gRfcFirstRemoved ap3 8) afStealNonlandInstant ap3
  let pw3Steal := (handCardNamed gStealPw0 ap3 "Steal Nonland Afflict Test").id
  let gStealPwCast := mustApply (mustApply (mustApply gStealPw0 ap3 (.cast pw3Steal)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gStealPwLiveDone := Idle.settle gStealPwCast 40
  let gStealPwStolen := mustApply (mustApply (mustApply gStealPwCast ap3 .pass) opp3A .pass) opp3B .pass
  let gStealPwKillCast := mustApply (mustApply (mustApply gStealPwStolen ap3 (.cast pw3Kill)) ap3 (.target (.permanent pw3Id))) ap3 .pay
  let gStealPwKilledDone := Idle.settle gStealPwKillCast 40
  let rfcThenStealPwOk :=
    gStealPwLiveDone.controlledBy (gStealPwLiveDone.object! pw3Id) ap3 &&
    afLife gStealPwLiveDone ap3 == 18 &&
    afLife gStealPwLiveDone opp3B == 20 &&
    afLife gStealPwLiveDone opp3A == 20 &&
    !onBattlefield gStealPwKilledDone "Test Walker Afflict" &&
    afLife gStealPwKilledDone ap3 == 18 &&
    afLife gStealPwKilledDone opp3B == 20 &&
    afLife gStealPwKilledDone opp3A == 20
  -- (iv-e) CR 506.4c applies only to departures AFTER this attacker began attacking the planeswalker:
  -- if the planeswalker phased out and phased back in (or was removed from combat as an animated creature)
  -- in Beginning of Combat BEFORE attackers are declared, attacking it still resolves to its controller
  -- (both while the attacker stays in combat and if the attacker is subsequently removed from combat)!
  let gPreDep0 := addToHand
    (addPermanent (addPermanent (FraRulingTests.enterPermanent afMain afTestPlaneswalker ⟨1⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩)
    afRemoveFromCombatSpell ⟨0⟩
  let prePwId := (namedPermanent gPreDep0 "Test Walker Afflict").id
  let preAtkId := (namedPermanent gPreDep0 "Khenra Eternal Afflict Test").id
  let preBlkId := (namedPermanent gPreDep0 "Stone Wall Afflict Test").id
  let preRfcId := (handCardNamed gPreDep0 ⟨0⟩ "Withdraw Afflict Test").id
  let gPreBoc := skipTo gPreDep0 .beginningOfCombat 40
  let prePwSnap := gPreBoc.snapshot (gPreBoc.object! prePwId)
  let gPreEvents :=
    (gPreBoc.record (GameEvent.removedFromCombat gPreBoc.turnNumber prePwSnap (cause := .oneShotEffect none none none)))
      |>.record (GameEvent.phasedOut gPreBoc.turnNumber prePwSnap (cause := .turnBased .phaseInOut))
      |>.record (GameEvent.phasedIn gPreBoc.turnNumber prePwSnap (cause := .turnBased .phaseInOut))
  let gPreStack := afEveryColor
    (afDeclareBlockersToStack (afAttackIntoBlockers gPreEvents #[preAtkId] (pwId? := some prePwId)) #[(preBlkId, preAtkId)])
    ⟨0⟩ 4
  let gPreLiveRes := Idle.settle gPreStack 20
  let gPreRfcRes := Idle.settle
    (mustApply (mustApply (mustApply gPreStack ⟨0⟩ (.cast preRfcId)) ⟨0⟩ (.target (.permanent preAtkId))) ⟨0⟩ .pay) 30
  let preAttackDepartureIgnoredOk :=
    afLife gPreLiveRes ⟨1⟩ == 18 &&
    !(gPreRfcRes.object! preAtkId).status.attacking &&
    afLife gPreRfcRes ⟨1⟩ == 18
  -- (v) CR 800.4a: opp3B concedes while Afflict 2 is on stack -> resolves safely, opp3A stays at 20!
  let (gDepStack, _, _) := setup3p afBounce ap3
  let gDepConc := mustApply gDepStack opp3B .concede
  let gDepDone := Idle.settle gDepConc 30
  let departedDefOk :=
    !gDepDone.stillInGame opp3B &&
    gDepDone.stillInGame opp3A &&
    afLife gDepDone opp3A == 20
  rfcOk && phaseOutOk && stealOk && pwDestroyedThenRfcOk && rfcWhilePwLiveOk &&
    rfcThenPwDestroyedOk && rfcThenStealPwOk && preAttackDepartureIgnoredOk && departedDefOk

/-! ### 4. CR 702.130b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Afflict 1, afflict 1` -> 2 independent triggers -> defending player loses 2 life (20 -> 18)
  let gDs0 := addPermanent (addPermanent afMain afDoubleSame ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let dsAtk := (namedPermanent gDs0 "Twin-Curse Eternal Afflict Test").id
  let dsBlk := (namedPermanent gDs0 "Stone Wall Afflict Test").id
  let gDsStack := afDeclareBlockersToStack (afAttackIntoBlockers gDs0 #[dsAtk]) #[(dsBlk, dsAtk)]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk := gDsStack.stack.size == 2 && afLife gDsRes ⟨1⟩ == 18
  -- (ii) Printed mixed `Afflict 1, afflict 2` -> prompts CR 603.3b trigger ordering -> loses 3 life (20 -> 17)
  let gDm0 := addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let dmAtk := (namedPermanent gDm0 "Dread-Curse Eternal Afflict Test").id
  let dmBlk := (namedPermanent gDm0 "Stone Wall Afflict Test").id
  let gDmRaw := mustApply (afAttackIntoBlockers gDm0 #[dmAtk]) ⟨1⟩ (.declareBlockers #[(dmBlk, dmAtk)])
  let dmPromptedOrder := gDmRaw.pending == .chooseTriggerToStack ⟨0⟩ && gDmRaw.waitingTriggers.size == 2
  let gDmStack := afStackWaitingTriggers gDmRaw
  let gDmRes := Idle.settle gDmStack 20
  let dupMixedOk := dmPromptedOrder && gDmStack.stack.size == 2 && afLife gDmRes ⟨1⟩ == 17
  -- (iii) *Stifle* counters ONE trigger of `Afflict 1, afflict 2` -> defending player loses 1 or 2 life (NOT 3!)
  let gSt0 := addToHand (addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afStifle ⟨1⟩
  let stAtk := (namedPermanent gSt0 "Dread-Curse Eternal Afflict Test").id
  let stBlk := (namedPermanent gSt0 "Stone Wall Afflict Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Afflict Test").id
  let gStStack := afDeclareBlockersToStack (afAttackIntoBlockers gSt0 #[stAtk]) #[(stBlk, stAtk)]
  let topTrigId := gStStack.stack.back!.objectId
  let gStP1 := afEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    (afLife gStDone ⟨1⟩ == 19 || afLife gStDone ⟨1⟩ == 18)
  -- (iv) Two global Afflict 1 lords + vanilla 2/2 -> 2 triggers -> defending player loses 2 life (20 -> 18)
  let gGl0 := addPermanent (addPermanent (addPermanent (addPermanent afMain afGlobalLord ⟨0⟩ ⟨0⟩) afGlobalLord ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let glBear := (namedPermanent gGl0 "Vanilla Bear Afflict Test").id
  let glBlk := (namedPermanent gGl0 "Stone Wall Afflict Test").id
  let gGlStack := afDeclareBlockersToStack (afAttackIntoBlockers gGl0 #[glBear]) #[(glBlk, glBear)]
  let gGlRes := Idle.settle gGlStack 20
  let doubleLordOk := gGlStack.stack.size == 2 && afLife gGlRes ⟨1⟩ == 18
  -- (v) Printed Afflict 2 + Global Lord (Afflict 1) + Equipment (Afflict 2) -> 3 triggers -> loses 5 life (20 -> 15)!
  let gTri0 := afEveryColor (addPermanent (addPermanent (addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afGlobalLord ⟨0⟩ ⟨0⟩) afEquipment ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let triAtk := (namedPermanent gTri0 "Khenra Eternal Afflict Test").id
  let triEq := (namedPermanent gTri0 "Blade of Affliction Test").id
  let triBlk := (namedPermanent gTri0 "Stone Wall Afflict Test").id
  let gTriEq := Idle.settle (mustApply (mustApply (mustApply gTri0 ⟨0⟩ (.activate triEq 0)) ⟨0⟩ (.target (.permanent triAtk))) ⟨0⟩ .pay) 20
  let gTriStack := afDeclareBlockersToStack (afAttackIntoBlockers gTriEq #[triAtk]) #[(triBlk, triAtk)]
  let gTriRes := Idle.settle gTriStack 30
  let tripleStackOk := gTriStack.stack.size == 3 && afLife gTriRes ⟨1⟩ == 15
  -- (vi) Double-cast temporary grant (`Curse of Affliction`: Afflict 2) on vanilla 2/2 -> 2 triggers -> loses 4 life (20 -> 16), then expires at cleanup!
  let gDc0 := addToHand (addToHand (afEveryColor (addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) afGrantSpell ⟨0⟩) afGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear Afflict Test").id
  let dcBlk := (namedPermanent gDc0 "Stone Wall Afflict Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Curse of Affliction Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Curse of Affliction Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := afDeclareBlockersToStack (afAttackIntoBlockers gDc2 #[dcBear]) #[(dcBlk, dcBear)]
  let gDcRes := Idle.settle gDcStack 20
  let gDcNext := afNextMainOf gDcRes ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    afLife gDcRes ⟨1⟩ == 16 &&
    onBattlefield gDcNext "Vanilla Bear Afflict Test" &&
    gDcNext.effectiveKeywords (gDcNext.object! dcBear) == #[]
  dupSameOk && dupMixedOk && stifleOneOk && doubleLordOk && tripleStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6), Face-Down (CR 708.2a), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Hasty Eternal (Haste, Afflict 1) copies Afflict 1 and triggers when blocked!
  let gCp0 := addPermanent (addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afClone ⟨0⟩) afHasteAfflict1 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let hrId := (namedPermanent gCp0 "Hasty Eternal Afflict Test").id
  let cpBlk := (namedPermanent gCp0 "Stone Wall Afflict Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Afflict Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some hrId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != hrId && gCpEnt.name o == "Hasty Eternal Afflict Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := afDeclareBlockersToStack (afAttackIntoBlockers gCpEnt #[cl.id]) #[(cpBlk, cl.id)]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 && afLife gClRes ⟨1⟩ == 19
  -- Clone copying a vanilla creature with a temporary Layer 6 Afflict 2 grant does NOT copy Afflict!
  let gT0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afClone ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear Afflict Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .afflict 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Afflict Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear Afflict Test"
  let tempNotCopiedOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .afflict 2) &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .afflict 2)
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Afflict intact and triggering!
  let gTc0 := addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let tcAtk := (namedPermanent gTc0 "Khenra Eternal Afflict Test").id
  let tcBlk := (namedPermanent gTc0 "Stone Wall Afflict Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcAtk]) (.text (.replaceColorWord .black .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcAtk]) (.text (.replaceCreatureType .zombie .elf)) .untilEndOfTurn)
  let gTcStack := afDeclareBlockersToStack (afAttackIntoBlockers gTc1 #[tcAtk]) #[(tcBlk, tcAtk)]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk := gTcStack.stack.size == 1 && afLife gTcRes ⟨1⟩ == 18
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: Tribal lord (`Other Zombies you control`), Aura, Emblem, Token with Afflict,
-- `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and `Backup`
#guard
  -- Tribal lord (`Other Zombies you control have afflict 2`) grants to other Zombie, NOT itself and NOT Bear
  let gTr0 := addPermanent (addPermanent (addPermanent (addPermanent afMain afTribalLord ⟨0⟩ ⟨0⟩) afVanillaZombie ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let trLord := (namedPermanent gTr0 "Eternal Chieftain Afflict Test").id
  let trZomb := (namedPermanent gTr0 "Walking Corpse Afflict Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Afflict Test").id
  let trBlk := (namedPermanent gTr0 "Stone Wall Afflict Test").id
  let gTrZombRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trZomb]) #[(trBlk, trZomb)]) 20
  let gTrLordStack := afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trLord]) #[(trBlk, trLord)]
  let gTrBearStack := afDeclareBlockersToStack (afAttackIntoBlockers gTr0 #[trBear]) #[(trBlk, trBear)]
  let tribalOk :=
    afLife gTrZombRes ⟨1⟩ == 18 &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Aura grant
  let gAu0 := addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Afflict Test"
  let auBlk := (namedPermanent gAu0 "Stone Wall Afflict Test").id
  let gAu1 := addAttachedAura gAu0 afAura auBear ⟨0⟩ ⟨0⟩
  let gAuRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gAu1 #[auBear.id]) #[(auBlk, auBear.id)]) 20
  let auraOk := afLife gAuRes ⟨1⟩ == 18
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Afflict Emblem"
    types := #[]
    staticAbilities := afGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Afflict Test").id
  let embBlk := (namedPermanent gEmb0 "Stone Wall Afflict Test").id
  let gEmbRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gEmb0 #[embBear]) #[(embBlk, embBear)]) 20
  let emblemOk := afLife gEmbRes ⟨1⟩ == 19
  -- Token created with haste and Afflict 2 attacks immediately and causes 2 life loss when blocked!
  let gTk0 := addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 4) afTokenMaker ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Raise Afflicted Test").id
  let tkBlk := (namedPermanent gTk0 "Stone Wall Afflict Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .zombie
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkStack := afDeclareBlockersToStack (afAttackIntoBlockers gTk1 #[tk.id]) #[(tkBlk, tk.id)]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 && afLife gTkRes ⟨1⟩ == 18
  -- Max speed — Afflict 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addPermanent (addToHand (addPermanent afMain afMaxSpeedCard ⟨0⟩ ⟨0⟩) afMaxSpeedCard ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let msId := (namedPermanent gMs0 "Speed Eternal Afflict Test").id
  let msBlk := (namedPermanent gMs0 "Stone Wall Afflict Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Eternal Afflict Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := afDeclareBlockersToStack (afAttackIntoBlockers gMs3 #[msId]) #[(msBlk, msId)]
  let gMs4Res := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gMs4 #[msId]) #[(msBlk, msId)]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    afLife gMs4Res ⟨1⟩ == 18 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have afflict 1
  let gSol0 := addPermanent (addPermanent (addPermanent afMain afSolvedCase ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let solCase := (namedPermanent gSol0 "Case of the Afflicted Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Afflict Test").id
  let solBlk := (namedPermanent gSol0 "Stone Wall Afflict Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (afDeclareBlockersToStack (afAttackIntoBlockers gSol0 #[solBear]) #[(solBlk, solBear)]).stack.isEmpty &&
    afLife (Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gSol1 #[solBear]) #[(solBlk, solBear)]) 20) ⟨1⟩ == 19
  -- ∞ — Afflict 2
  let gInf0 := addPermanent (addPermanent afMain afInfinityCard ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let infId := (namedPermanent gInf0 "Harnessed Eternal Afflict Test").id
  let infBlk := (namedPermanent gInf0 "Stone Wall Afflict Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (afDeclareBlockersToStack (afAttackIntoBlockers gInf0 #[infId]) #[(infBlk, infId)]).stack.isEmpty &&
    afLife (Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gInf1 #[infId]) #[(infBlk, infId)]) 20) ⟨1⟩ == 18
  -- Backup 1 + Afflict 2 transfers Afflict 2 onto another creature until EOT!
  let gBk0 := addPermanent (addPermanent (addToHand (afEveryColor afMain ⟨0⟩ 6) afBackupCard ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Afflict Test").id
  let bkBlk := (namedPermanent gBk0 "Stone Wall Afflict Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Afflict Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers gBkResolved #[bkBear]) #[(bkBlk, bkBear)]) 20
  let backupOk :=
    gBkRes.power (gBkRes.object! bkBear) == 3 &&
    afLife gBkRes ⟨1⟩ == 18
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), and Keyword Predicates (battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Afflict 2 while preserving Afflict 1 on `Afflict 1, afflict 2`!
  let gRem0 := addToHand (afEveryColor (addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) afLoseAfflict2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Dread-Curse Eternal Afflict Test").id
  let remBlk := (namedPermanent gRem0 "Stone Wall Afflict Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Soothe Afflict Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := afDeclareBlockersToStack (afAttackIntoBlockers gRem1 #[remId]) #[(remBlk, remId)]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk := gRemStack.stack.size == 1 && afLife gRemRes ⟨1⟩ == 19
  -- `loseAllAbilities` BEFORE declare blockers prevents Afflict from triggering
  let gLa0 := addPermanent (addPermanent afMain afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let laId := (namedPermanent gLa0 "Khenra Eternal Afflict Test").id
  let laBlk := (namedPermanent gLa0 "Stone Wall Afflict Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (afDeclareBlockersToStack (afAttackIntoBlockers gLa1 #[laId]) #[(laBlk, laId)]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Afflict 1 -> triggers; grant Afflict 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent (addPermanent afMain afVanilla22 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear Afflict Test").id
  let tsABlk := (namedPermanent gTsA0 "Stone Wall Afflict Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .afflict 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (afDeclareBlockersToStack (afAttackIntoBlockers gTsA2 #[tsAId]) #[(tsABlk, tsAId)]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .afflict 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (afDeclareBlockersToStack (afAttackIntoBlockers gTsB2 #[tsAId]) #[(tsABlk, tsAId)]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Afflict 1 (printed & later-granted), keeps Afflict 2!
  let gCh0 := addPermanent (addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) afCantHaveAfflict1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Dread-Curse Eternal Afflict Test").id
  let chBlk := (namedPermanent gCh0 "Stone Wall Afflict Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .afflict 1] } .none) .untilEndOfTurn)
  let gChStack := afDeclareBlockersToStack (afAttackIntoBlockers gCh1 #[chId]) #[(chBlk, chId)]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk := gChStack.stack.size == 1 && afLife gChRes ⟨1⟩ == 18
  -- CR 613.8 Layer 6 dependency: `"Creatures with afflict have menace."` + `"Creatures you control have afflict 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent afMain afPredicateDepMenace ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear Afflict Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent afMain afGlobalLord ⟨0⟩ ⟨0⟩) afVanilla22 ⟨0⟩ ⟨0⟩) afPredicateDepMenace ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear Afflict Test").id
  let depOk :=
    gDep1.hasMenace (gDep1.object! depBear1) &&
    gDep2.hasMenace (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with afflict get +1/+1"` (includes Afflict 0!),
  -- `"Creatures without afflict can't block"`, and graveyard creature-with-afflict query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent afMain afPredicateBuff ⟨0⟩ ⟨0⟩) afWithoutCantBlock ⟨0⟩ ⟨0⟩) afZeroAfflict ⟨0⟩ ⟨0⟩) afVanilla22 ⟨1⟩ ⟨1⟩) afEternal2 ⟨1⟩ ⟨1⟩)
    afHasteAfflict1 ⟨0⟩ (.graveyard ⟨0⟩)
  let prZ := (namedPermanent gPr0 "Merciful Eternal Afflict Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Afflict Test").id
  let prEtn := (namedPermanent gPr0 "Khenra Eternal Afflict Test").id
  let gPrBlk := afAttackIntoBlockers gPr0 #[prZ]
  let gyAfflictMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.param (.counted .afflict))]))
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prEtn) == 3 && gPr0.toughness (gPr0.object! prEtn) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prEtn) (gPrBlk.object! prZ) &&
    afIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    afIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prEtn, prZ)]) &&
    gyAfflictMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- blockers, does NOT retroactively trigger if turned face up after blockers, and Layer 6 grant works face down
#guard
  let gFd0 := afEveryColor (addPermanent (addPermanent afMain afMorphEternal ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Eternal Afflict Test").id
  let mBlk := (namedPermanent gFd0 "Stone Wall Afflict Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when blocked -> no Afflict trigger, defending player stays at 20
  let gFdStack := afDeclareBlockersToStack (afAttackIntoBlockers gFd #[mId]) #[(mBlk, mId)]
  let faceDownNoTrig := gFdStack.stack.isEmpty && afLife gFdStack ⟨1⟩ == 20
  -- (ii) Turning face up AFTER blockers are declared (in declare-blockers priority) does NOT retroactively trigger Afflict!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (afEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterBlockNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    afLife gTurnedAfter ⟨1⟩ == 20
  -- (iii) Turning face up BEFORE blockers are declared -> Afflict 2 triggers -> defending player loses 2 life (20 -> 18)!
  let gTurnedBefore := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := afDeclareBlockersToStack (afAttackIntoBlockers gTurnedBefore #[mId]) #[(mBlk, mId)]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeBlockTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    afLife gBeforeRes ⟨1⟩ == 18
  -- (iv) Face-down Morph granted Afflict 2 in Layer 6 -> triggers while still face down -> defending player loses 2 life!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .afflict 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := afDeclareBlockersToStack (afAttackIntoBlockers gFdGrant #[mId]) #[(mBlk, mId)]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    afLife gFdGrantRes ⟨1⟩ == 18
  faceDownNoTrig && afterBlockNoRetroOk && beforeBlockTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling (Zombie doubler doubles Afflict; attack-trigger-only doubler does NOT per CR 509.3c),
-- 3-player FFA multiplayer, Two-Headed Giant joint blocking, shared team life, & team cantLoseLife
-- (CR 810.7 / 805.10b,d,e / 810.9a,h), and `Game.replayEvents` determinism
#guard
  -- (i) Zombie permanent trigger doubler DOUBLES Afflict 2 -> 2 triggers -> defending player loses 4 life (20 -> 16)
  let gZd0 := addPermanent (addPermanent (addPermanent afMain afZombieDoubler ⟨0⟩ ⟨0⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let zdAtk := (namedPermanent gZd0 "Khenra Eternal Afflict Test").id
  let zdBlk := (namedPermanent gZd0 "Stone Wall Afflict Test").id
  let gZdStack := afDeclareBlockersToStack (afAttackIntoBlockers gZd0 #[zdAtk]) #[(zdBlk, zdAtk)]
  let gZdRes := Idle.settle gZdStack 20
  let zombieDoublerOk := gZdStack.stack.size == 2 && afLife gZdRes ⟨1⟩ == 16
  -- (ii) Attack-trigger-only doubler does NOT double Afflict 2 (CR 509.3c) -> 1 trigger -> loses 2 life (20 -> 18)
  let gAd0 := addPermanent (addPermanent (addPermanent afMain afAttackDoubler ⟨0⟩ ⟨0⟩) afEternal2 ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let adAtk := (namedPermanent gAd0 "Khenra Eternal Afflict Test").id
  let adBlk := (namedPermanent gAd0 "Stone Wall Afflict Test").id
  let gAdStack := afDeclareBlockersToStack (afAttackIntoBlockers gAd0 #[adAtk]) #[(adBlk, adAtk)]
  let gAdRes := Idle.settle gAdStack 20
  let attackDoublerNoDoubleOk := gAdStack.stack.size == 1 && afLife gAdRes ⟨1⟩ == 18
  -- (iii) 3-player FFA: attack opp3A (Afflict 2, blocked) and opp3B (Afflict 3, blocked) ->
  -- opp3A loses 2 (20 -> 18) and opp3B loses 3 (20 -> 17); if opp3B doesn't block, opp3B stays at 20!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent (addPermanent g3p0 afEternal2 ap3 ap3) afRedEternal3 ap3 ap3) afWall05 opp3A opp3A) afVanilla22 opp3B opp3B
  let a3 := (namedPermanent g3p1 "Khenra Eternal Afflict Test").id
  let b3 := (namedPermanent g3p1 "Neheb Eternal Afflict Test").id
  let blk3A := (namedPermanent g3p1 "Stone Wall Afflict Test").id
  let blk3B := (namedPermanent g3p1 "Vanilla Bear Afflict Test").id
  let g3pDecl := mustApply (skipToPending g3p1 .declareAttackers 40) ap3
    (.declareAttackers #[a3, b3] (each := #[some opp3A, some opp3B]))
  let g3pBlk1 := skipToPending g3pDecl .declareBlockers 40
  let g3pBothBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers #[(blk3A, a3)])
  let g3pBothStack := afStackWaitingTriggers (mustApply g3pBothBlk2 opp3B (.declareBlockers #[(blk3B, b3)]))
  let g3pBothRes := Idle.settle g3pBothStack 30
  let g3pOneBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers #[(blk3A, a3)])
  let g3pOneStack := afStackWaitingTriggers (mustApply g3pOneBlk2 opp3B (.declareBlockers #[]))
  let g3pOneRes := Idle.settle g3pOneStack 30
  let threePlayerOk :=
    g3pBothStack.stack.size == 2 &&
    afLife g3pBothRes opp3A == 18 &&
    afLife g3pBothRes opp3B == 17 &&
    g3pOneStack.stack.size == 1 &&
    afLife g3pOneRes opp3A == 18 &&
    afLife g3pOneRes opp3B == 20
  -- (iv) Two-Headed Giant (CR 810.7 / 805.10b,d,e / 810.9a,h):
  -- (a) Teammate `oppB` jointly blocks Afflict 3 attacker attacking `oppA` -> triggers once ->
  --     `oppA` loses 3 life -> shared team life drops 30 -> 27 ONCE (both `oppA` and `oppB` at 27, NOT 24)!
  -- (b) Unblocked against defending team -> no Afflict trigger!
  -- (c) Teammate `oppB` controls `"You can't lose life."` -> CR 810.9h prevents Afflict life loss across team (stays 30)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent g2h0 afRedEternal3 p0 p0) afWall05 oppB oppB
  let r2h := (namedPermanent g2h1 "Neheb Eternal Afflict Test").id
  let blkB2h := (namedPermanent g2h1 "Stone Wall Afflict Test").id
  let g2hBlk := afAttackIntoBlockers g2h1 #[r2h] (defender := oppA)
  let g2hBlockedStack := afDeclareBlockersToStack g2hBlk #[(blkB2h, r2h)]
  let g2hBlockedRes := Idle.settle g2hBlockedStack 20
  let g2hUnbStack := afDeclareBlockersToStack g2hBlk #[]
  let g2hLock := addPermanent g2h1 afYouCantLoseLife oppB oppB
  let g2hLockRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers g2hLock #[r2h] (defender := oppA)) #[(blkB2h, r2h)]) 20
  let g2hLethal := g2h1.loseLife oppA 27
  let g2hLethalRes := Idle.settle (afDeclareBlockersToStack (afAttackIntoBlockers g2hLethal #[r2h] (defender := oppA)) #[(blkB2h, r2h)]) 30
  let twoHgOk :=
    g2hBlockedStack.stack.size == 1 &&
    afLife g2hBlockedRes oppA == 27 &&
    afLife g2hBlockedRes oppB == 27 &&
    g2hUnbStack.stack.isEmpty &&
    afLife g2hLockRes oppA == 30 &&
    afLife g2hLockRes oppB == 30 &&
    g2hLethalRes.over &&
    g2hLethalRes.step == .declareBlockers &&
    afLife g2hLethalRes oppA == 0 &&
    afLife g2hLethalRes oppB == 0
  -- (v) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent (addPermanent afMain afDoubleMixed ⟨0⟩ ⟨0⟩) afWall05 ⟨1⟩ ⟨1⟩
  let rpAtk := (namedPermanent gRp0 "Dread-Curse Eternal Afflict Test").id
  let rpBlk := (namedPermanent gRp0 "Stone Wall Afflict Test").id
  let gRpEnd := skipTo (afDeclareBlockersToStack (afAttackIntoBlockers gRp0 #[rpAtk]) #[(rpBlk, rpAtk)]) .postcombatMain 100
  let replayed := Game.replayEvents gRpEnd.events
  let replayOk :=
    replayed == gRpEnd &&
    afLife replayed ⟨1⟩ == 17
  zombieDoublerOk && attackDoublerNoDoubleOk && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Afflict
end

/-! ## Consolidated from `Freerunning.lean` -/

section
/-!
# Freerunning (CR 702.173)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.173 (`702.173a`) and its cross-CR interactions:
- Parser, AST (`KeywordAbility.freerunning`, `ParamKeywordTag.freerunning`, `Keyword.freerunning`,
  `KeywordAbility.freerunningCosts` / `hasFreerunning`, `CardDef.freerunningCosts` / `hasFreerunning`,
  `CastContextPred.freerunningPaid`, `KeywordAbility.expand`, `KeywordAbility.matchesTag`),
  CR 903.4 Commander color identity (`Deck.keywordColors` / `faceFullColorIdentity`),
  CR 612.2 `HasTextChange` (rewriting color/subtype words inside non-mana costs while keeping
  the keyword's own Assassin/commander rule immune), negative parse guards, and canonical
  `renderFullOracle` structural `BEq CardDef` round-trips across verbatim *Assassin's Creed*
  fixtures (*Brotherhood Ambushers*, *Merciless Harlequin*, *Achilles Davenport*,
  *Distract the Guards*, *Eagle Vision*, *Chain Assassination*, *Restart Sequence*,
  *Escape Detection*, *Monastery Raid*) plus a synthetic *Ezio Auditore da Firenze* static-grant
  fixture and synthetic cost variants
- CR 702.173a combat-damage condition matrix:
  - Unmet before combat damage; met by printed Assassin, Changeling (CR 702.73a / Layer 4 CDA),
    Layer-4-granted Assassin (before vs. after combat damage), non-Assassin commander (CR 903.3),
    stolen opponent's commander under your control, face-down Morph commander (CR 903.3) vs.
    excluded face-down Morph Assassin (CR 708.2a), Clone of Assassin vs. excluded token copy
    of non-Assassin commander (CR 903.3 / 707.2)
  - Excludes non-Assassin non-commander creatures, noncombat ping damage, combat damage dealt
    only to blocking creatures / planeswalkers / battles, fully prevented combat damage (CR 120.8),
    opponent's Assassin/commander damage, and next-turn resets
  - Retains condition across partial prevention (CR 615.7), Infect (0 life lost),
    `lifeTotalCantChange`, later life gain, and post-damage death of the damage-dealing creature
    ("at the time it dealt that damage")
  - First-strike combat damage step immediately unlocks Instant Freerunning (*Chain Assassination*)
    before regular combat damage; timing invariance keeps Sorceries (*Eagle Vision*) restricted to
    main phase + empty stack
- Iconic card replays:
  - *Monastery Raid* (`Freerunning {X}{R}` + `"If this spell's freerunning cost was paid, ..."`):
    normal cast (exiles 2), Freerunning `X = 4` (late `.chooseX`, exiles 4, CR 202.3 stack MV
    remains 3, `GameEvent.castForFreerunning`), Freerunning `X = 0` (`hasGameStatePriorityAction`
    with only `{R}`), CR 707.10 stack copy preserving both `X` and `freerunningPaid`, and CR 107.3b
    resetting printed `{X}` to `0` when casting for a non-`{X}` Freerunning cost
  - *Escape Detection* (`Freerunning—Return a blue creature you control to its owner's hand.`):
    0-mana priority affordability & cost bounce at CR 601.2h, unpayable when no blue creature
    controlled, and legal self-target + CR 608.2b fizzle when bouncing the targeted creature
  - Static Freerunning grant (*Ezio Auditore da Firenze* pattern:
    `"Assassin spells you cast have freerunning {B}{B}."`) + *Achilles Davenport*
    (`Freerunning {U}{B}`): static grant to Assassin spells (not non-Assassins), multiple distinct
    Freerunning costs (`OptionChoiceKind.freerunningCost`), duplicate dedup, and CR 903.8
    Command-Zone casting with `{2}` commander tax on top of Freerunning `{U}{B}`
- Complete non-mana, mixed, `{X}`, & fail-closed CR 118.3 cost coverage:
  pay life, mixed mana+life, pay `X` life, sacrifice, discard, discard entire hand (incl. empty
  hand CR 701.9c), tap creature, exile graveyard, blight, behold, have opponent gain life, poison
  counters, waterbend, CR 601.2h phase-2 mill (plus short-library guard CR 701.17b), `{0}`,
  Phyrexian `{B/P}`, and fail-closed `{T}` / `{Q}`
- Non-hand zones (clean exile impulse, clean graveyard static, clean library-top vs. CR 118.9a
  blocking under `without paying its mana cost`, Flashback, and Bolas's Citadel), CR 601.2f cost
  increases/reductions (Thalia, Goblin Electromancer), CR 118.9d additional costs (Kicker),
  Adventure subface isolation & subface static grant, and CR 118.6a no-mana-cost Suspend card
  casting via Freerunning
- Layers 1a/3/6 (`cantHaveKeywords`, `Max speed —` CR 702.178b non-battlefield zone scope,
  CR 612.2 text changes on *Escape Detection* vs. static Assassin-spell grant,
  `"with"`/`"without freerunning"` predicates), CR 734.1 illegal-cast reversal, 3-player FFA
  (CR 800.4a/i lethal-combat-damage departure & mid-`.freerunningCost` departure), Two-Headed
  Giant per-head control isolation (CR 810.5 / 102.3), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Freerunning
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def frMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def frEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def frRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def frIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def frPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def frDealUnblockedCombat (g : Game) (attacker : PlayerId) (defender : PlayerId)
    (attackerIds : Array ObjectId) : Game :=
  let gAtk := skipToPending g .declareAttackers 40
  let gDecl := mustApply gAtk attacker (.declareAttackers attackerIds (some defender))
  let gBlk := skipToPending gDecl .declareBlockers 40
  let gNoBlk := mustApply gBlk defender (.declareBlockers #[])
  skipTo gNoBlk .postcombatMain 60

private def frInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def frInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def frInExile (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any (·.name == name)

private def frWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def frCastInHand (g : Game) (p : PlayerId) (card : CardDef) (manaN : Nat := 10) :
    Game × ObjectId :=
  let g0 := frPassTo g p
  let g1 := addToHand (if manaN > 0 then frEveryColor g0 p manaN else g0) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  (g2, (g2.proposedSpell.map (·.spellId)).getD cid)

-- Verbatim official Gatherer *Assassin's Creed* (ACR) Freerunning fixtures

private def frBrotherhoodAmbushers : CardDef :=
  fromOracle [
    "Brotherhood Ambushers",
    "{4}{B}",
    "Creature — Human Assassin",
    "6/3",
    "Freerunning {3}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)"
  ]

private def frMercilessHarlequin : CardDef :=
  fromOracle [
    "Merciless Harlequin",
    "{2}{B}",
    "Creature — Human Assassin",
    "2/1",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "When this creature enters, you draw a card and you lose 1 life."
  ]

private def frAchillesDavenport : CardDef :=
  fromOracle [
    "Achilles Davenport",
    "{2}{U}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Freerunning {U}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Menace",
    "Other Assassins you control get +1/+1."
  ]

private def frDistractTheGuards : CardDef :=
  fromOracle [
    "Distract the Guards",
    "{1}{W}{W}",
    "Sorcery",
    "Freerunning {1}{W} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Create three 1/1 white Human Rogue creature tokens."
  ]

private def frEagleVision : CardDef :=
  fromOracle [
    "Eagle Vision",
    "{4}{U}",
    "Sorcery",
    "Freerunning {1}{U} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Draw three cards."
  ]

private def frChainAssassination : CardDef :=
  fromOracle [
    "Chain Assassination",
    "{2}{B}{B}",
    "Instant",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Destroy target creature. If another creature died this turn, draw a card."
  ]

private def frRestartSequence : CardDef :=
  fromOracle [
    "Restart Sequence",
    "{3}{B}",
    "Sorcery",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def frEscapeDetection : CardDef :=
  fromOracle [
    "Escape Detection",
    "{1}{U}{U}",
    "Instant",
    "Freerunning—Return a blue creature you control to its owner's hand. (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Return target creature to its owner's hand. Draw a card."
  ]

private def frMonasteryRaid : CardDef :=
  fromOracle [
    "Monastery Raid",
    "{2}{R}",
    "Sorcery",
    "Freerunning {X}{R} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Exile the top two cards of your library. If this spell's freerunning cost was paid, exile the top X cards of your library instead. You may play the exiled cards until the end of your next turn."
  ]

-- Synthetic *Ezio Auditore da Firenze* Freerunning-grant pattern fixture
private def frEzioAuditore : CardDef :=
  fromOracle [
    "Ezio Freerunning Pattern",
    "{1}{B}",
    "Legendary Creature — Human Assassin",
    "3/2",
    "Menace",
    "Assassin spells you cast have freerunning {B}{B}. (You may cast a spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)"
  ]

-- Helper fixtures for combat, subtypes, commanders, and edge cases

private def frBasicAssassin : CardDef :=
  fromOracle [
    "Hidden Blade Scout",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/2"
  ]

private def frBlueAssassin : CardDef :=
  fromOracle [
    "Venetian Assassin",
    "{1}{U}",
    "Creature — Human Assassin",
    "2/2"
  ]

private def frFirstStrikeAssassin : CardDef :=
  fromOracle [
    "Swift Blade Assassin",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/2",
    "First strike"
  ]

private def frInfectAssassin : CardDef :=
  fromOracle [
    "Venom Blade Assassin",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Infect"
  ]

private def frChangeling : CardDef :=
  fromOracle [
    "Shifting Recruit",
    "{1}{U}",
    "Creature — Shapeshifter",
    "2/2",
    "Changeling"
  ]

private def frBear : CardDef :=
  fromOracle [
    "Plain Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def frMorphAssassin : CardDef :=
  fromOracle [
    "Hooded Morph Assassin",
    "{2}{B}",
    "Creature — Human Assassin",
    "2/2",
    "Morph {1}{B}"
  ]

private def frPingAssassin : CardDef :=
  fromOracle [
    "Dart Thrower Assassin",
    "{1}{R}",
    "Creature — Human Assassin",
    "1/1",
    "{T}: This creature deals 1 damage to target player."
  ]

private def frNonAssassinCmdr : CardDef :=
  fromOracle [
    "Valiant Captain",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "3/3"
  ]

private def frOffColorFreerunning : CardDef :=
  fromOracle [
    "Off-Color Blade",
    "{3}{U}",
    "Instant",
    "Freerunning {B}{R}",
    "Draw a card."
  ]

/-! ### Section 1: Parser, AST, `HasTextChange`, Commander Color Identity, & Canonical Round-Trips -/

#guard
  let allAcr := #[
    frBrotherhoodAmbushers, frMercilessHarlequin, frAchillesDavenport,
    frDistractTheGuards, frEagleVision, frChainAssassination,
    frRestartSequence, frEscapeDetection, frMonasteryRaid, frEzioAuditore
  ]
  let parseAndRt := allAcr.all frRoundtripOk
  let tagOk :=
    ParamKeywordTag.freerunning.oracleName == "freerunning" &&
    ParamKeywordTag.ofOracle? "freerunning" == some .freerunning &&
    ParamKeywordTag.ofOracle? "Freerunning" == some .freerunning &&
    KeywordTag.ofOracle? "freerunning" == some (.param .freerunning) &&
    frEagleVision.hasFreerunning &&
    frEagleVision.freerunningCosts.size == 1 &&
    !frBear.hasFreerunning &&
    frBear.freerunningCosts.isEmpty &&
    (Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .blue] })).matchesTag (.param .freerunning) &&
    (KeywordAbility.expand (Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .blue] }))).alternativeCosts.size == 1
  -- CR 903.4: Freerunning mana symbols contribute to Commander color identity (`Deck.keywordColors`).
  let colorId := faceFullColorIdentity frOffColorFreerunning
  let colorIdOk :=
    colorId.blue && colorId.black && colorId.red && !colorId.white && !colorId.green &&
    -- Static `"Assassin spells you cast have freerunning {B}{B}."` keeps `{B}` identity.
    let ezioId := faceFullColorIdentity frEzioAuditore
    ezioId.black && !ezioId.white && !ezioId.blue && !ezioId.red && !ezioId.green
  -- CR 612.2: Layer-3 `HasTextChange` rewrites color/subtype words inside Freerunning non-mana
  -- costs while leaving the keyword itself intact.
  let tcBlueRed : Array TextChange := #[.replaceColorWord .blue .red]
  let escapeKw := frEscapeDetection.keywords[0]!
  let escapeRewritten := HasTextChange.applyTextChanges tcBlueRed escapeKw
  let textChangeOk :=
    escapeRewritten != escapeKw &&
    escapeRewritten.matchesTag (.param .freerunning) &&
    (ToOracle.toOracle {} escapeRewritten).contains "red" &&
    !(ToOracle.toOracle {} escapeRewritten).contains "blue"
  -- Negative parse guard: bare `"Freerunning"` without a cost does not parse as a keyword ability.
  let bareRejected := (Parser.parseKeywordAbility "Freerunning").isNone
  -- Synthetic costs round-trip cleanly (`{0}`, hybrid, Phyrexian, non-mana, mixed, `{X}`).
  let synthCosts := #[
    ("Synth Fr Zero", "Freerunning {0}"),
    ("Synth Fr Hybrid", "Freerunning {U/B}"),
    ("Synth Fr Phyrexian", "Freerunning {B/P}"),
    ("Synth Fr Life", "Freerunning—Pay 2 life."),
    ("Synth Fr Mixed", "Freerunning—{B}, Pay 2 life."),
    ("Synth Fr Sac", "Freerunning—Sacrifice a creature."),
    ("Synth Fr Disc", "Freerunning—Discard a card."),
    ("Synth Fr Mill", "Freerunning—Mill two cards."),
    ("Synth Fr Waterbend", "Freerunning—Waterbend {2}.")
  ]
  let synthOk := synthCosts.all fun (nm, line) =>
    let c := fromOracle [nm, "{3}{B}", "Sorcery", line, "Draw a card."]
    frRoundtripOk c && c.hasFreerunning
  parseAndRt && tagOk && colorIdOk && textChangeOk && bareRejected && synthOk

/-! ### Section 2: Core CR 702.173a Combat-Damage Condition Matrix -/

#guard
  -- (a) Before combat damage: `freerunningConditionMet == false`, no `.freerunning` prompt.
  let g0 := frMain
  let unmetBefore := !g0.freerunningConditionMet ⟨0⟩
  let (gCastBefore, _) := frCastInHand g0 ⟨0⟩ frEagleVision 5
  let noPromptBefore := gCastBefore.pending == .activateManaAbilities ⟨0⟩
  -- (b) Printed Assassin deals combat damage to opponent -> `freerunningConditionMet == true`.
  let g1 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let assId := (namedPermanent g1 "Hidden Blade Scout").id
  let gAfterAss := frDealUnblockedCombat g1 ⟨0⟩ ⟨1⟩ #[assId]
  let metAfterAss := gAfterAss.freerunningConditionMet ⟨0⟩ && !gAfterAss.freerunningConditionMet ⟨1⟩
  -- Accept Freerunning on *Eagle Vision* (`{4}{U}` -> `{1}{U}`): pays 2 mana, draws 3 cards.
  let gEv0 := addToHand (withMana gAfterAss ⟨0⟩ .blue 2) frEagleVision ⟨0⟩
  let evId := (handCardNamed gEv0 ⟨0⟩ "Eagle Vision").id
  let prioEv := gEv0.hasGameStatePriorityAction ⟨0⟩
  let gEv1 := mustApply gEv0 ⟨0⟩ (.cast evId)
  let offeredEv := gEv1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gEv2 := mustApply gEv1 ⟨0⟩ (.announceAlternativeCast true)
  let gEv3 := mustApply gEv2 ⟨0⟩ .pay
  let evStackId := gEv3.stack.back!.objectId
  let evCastFlag := GameEvent.castForFreerunning gEv3.events evStackId
  let gEvDone := Idle.settle (passBoth gEv3) 40
  let evOk :=
    prioEv && offeredEv && evCastFlag &&
    (gEvDone.player ⟨0⟩).manaPool.blue == 0 &&
    (gEvDone.player ⟨0⟩).hand.size == 3
  -- Decline Freerunning -> pays printed `{4}{U}`, `castForFreerunning == false`.
  let gDec0 := addToHand (withMana gAfterAss ⟨0⟩ .blue 5) frEagleVision ⟨0⟩
  let decId := (handCardNamed gDec0 ⟨0⟩ "Eagle Vision").id
  let gDec1 := mustApply gDec0 ⟨0⟩ (.cast decId)
  let gDec2 := mustApply gDec1 ⟨0⟩ (.announceAlternativeCast false)
  let gDec3 := mustApply gDec2 ⟨0⟩ .pay
  let decStackId := gDec3.stack.back!.objectId
  let decOk :=
    !GameEvent.castForFreerunning gDec3.events decStackId &&
    (gDec3.player ⟨0⟩).manaPool.blue == 0
  -- (c) Non-Assassin, non-commander creature deals combat damage -> `false`.
  let gBear0 := addPermanent g0 frBear ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gBear0 "Plain Bear").id
  let gAfterBear := frDealUnblockedCombat gBear0 ⟨0⟩ ⟨1⟩ #[bearId]
  let bearNotMet := !gAfterBear.freerunningConditionMet ⟨0⟩
  -- (d) Changeling creature deals combat damage -> `true` (Layer 4 CDA expands `.assassin`).
  let gCh0 := addPermanent g0 frChangeling ⟨0⟩ ⟨0⟩
  let chId := (namedPermanent gCh0 "Shifting Recruit").id
  let gAfterCh := frDealUnblockedCombat gCh0 ⟨0⟩ ⟨1⟩ #[chId]
  let changelingMet := gAfterCh.freerunningConditionMet ⟨0⟩
  -- (e) Layer-4-granted Assassin BEFORE combat damage -> `true`; AFTER combat damage -> `false`.
  let grantAss : CardDef := fromOracle [
    "Assassin Mask", "{1}", "Artifact",
    "Creatures you control are Assassins in addition to their other types."
  ]
  let gL4Pre := addPermanent (addPermanent g0 frBear ⟨0⟩ ⟨0⟩) grantAss ⟨0⟩ ⟨0⟩
  let gL4PreDone := frDealUnblockedCombat gL4Pre ⟨0⟩ ⟨1⟩ #[(namedPermanent gL4Pre "Plain Bear").id]
  let l4PreMet := gL4PreDone.freerunningConditionMet ⟨0⟩
  let gL4Post := addPermanent gAfterBear grantAss ⟨0⟩ ⟨0⟩
  let l4PostNotMet := !gL4Post.freerunningConditionMet ⟨0⟩
  -- (f) Non-Assassin commander (`isCommander := true`) deals combat damage -> `true`.
  let (gCmd0, cmdObj) := g0.allocObject frNonAssassinCmdr ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false } (isCommander := true)
  let gAfterCmd := frDealUnblockedCombat gCmd0 ⟨0⟩ ⟨1⟩ #[cmdObj.id]
  let cmdMet := gAfterCmd.freerunningConditionMet ⟨0⟩
  -- (g) Stolen OPPONENT's commander controlled by P0 deals combat damage -> `true` for P0, `false` for P1!
  let (gStolen0, stolenCmdObj) := g0.allocObject frNonAssassinCmdr ⟨1⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false } (isCommander := true)
  let gAfterStolen := frDealUnblockedCombat gStolen0 ⟨0⟩ ⟨1⟩ #[stolenCmdObj.id]
  let stolenCmdMet := gAfterStolen.freerunningConditionMet ⟨0⟩ && !gAfterStolen.freerunningConditionMet ⟨1⟩
  -- (h) Face-down Morph commander (`isCommander := true`) -> `true` (CR 903.3);
  --     face-down Morph Assassin (`isCommander := false`) -> `false` (CR 708.2a)!
  let (gFdCmd0, fdCmdObj) := g0.allocObject frNonAssassinCmdr ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, faceDown := true } (isCommander := true)
  let gAfterFdCmd := frDealUnblockedCombat gFdCmd0 ⟨0⟩ ⟨1⟩ #[fdCmdObj.id]
  let fdCmdMet := gAfterFdCmd.freerunningConditionMet ⟨0⟩
  let (gFdAss0, fdAssObj) := g0.allocObject frMorphAssassin ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, faceDown := true } (isCommander := false)
  let gAfterFdAss := frDealUnblockedCombat gFdAss0 ⟨0⟩ ⟨1⟩ #[fdAssObj.id]
  let fdAssNotMet := !gAfterFdAss.freerunningConditionMet ⟨0⟩
  -- (i) Token copy / Clone of non-Assassin commander (`isCommander := false`) -> `false` (CR 903.3 / 707.2);
  --     Clone of Assassin -> `true`!
  let (gTokCmd0, tokCmdObj) := g0.allocObject { frNonAssassinCmdr with isToken := true } ⟨0⟩ .battlefield
    (some ⟨0⟩) { summoningSick := false } (isCommander := false)
  let gAfterTokCmd := frDealUnblockedCombat gTokCmd0 ⟨0⟩ ⟨1⟩ #[tokCmdObj.id]
  let tokCmdNotMet := !gAfterTokCmd.freerunningConditionMet ⟨0⟩
  let cloneCard : CardDef := fromOracle [
    "Clone Copy Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]
  let gCl0 := addPermanent g0 frBasicAssassin ⟨1⟩ ⟨1⟩
  let gCl1 := addToHand (frEveryColor gCl0 ⟨0⟩ 6) cloneCard ⟨0⟩
  let gClCast := mustApply (mustApply gCl1 ⟨0⟩ (.cast (handCardNamed gCl1 ⟨0⟩ "Clone Copy Test").id)) ⟨0⟩ .pay
  let gClRes := passBoth gClCast
  let gClChosen := match gClRes.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy) with
      | some c => Idle.settle (mustApply gClRes p (.chooseReplacement c)) 60
      | none => Idle.settle gClRes 60
    | _ => Idle.settle gClRes 60
  let clonePermId := ((gClChosen.permanentsOf ⟨0⟩).find? (fun o => gClChosen.hasSubtype o .assassin)).get!.id
  let gClReady := gClChosen.createEffect (.keywordsUntilEot clonePermId #[Keyword.haste])
  let gAfterClone := frDealUnblockedCombat gClReady ⟨0⟩ ⟨1⟩ #[clonePermId]
  let cloneAssMet := gAfterClone.freerunningConditionMet ⟨0⟩
  unmetBefore && noPromptBefore && metAfterAss && evOk && decOk &&
    bearNotMet && changelingMet && l4PreMet && l4PostNotMet &&
    cmdMet && stolenCmdMet && fdCmdMet && fdAssNotMet && tokCmdNotMet && cloneAssMet

/-! ### Section 3: Non-Qualifying Damage, Prevention, Infect, Post-Damage Persistence, First Strike, & Timing -/

#guard
  let g0 := frMain
  -- (a) Noncombat damage by an Assassin to a player does NOT unlock Freerunning.
  let gPing0 := addPermanent g0 frPingAssassin ⟨0⟩ ⟨0⟩
  let pingId := (namedPermanent gPing0 "Dart Thrower Assassin").id
  let gPing1 := mustApply gPing0 ⟨0⟩ (.activate pingId 0)
  let gPing2 := mustApply gPing1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gPingDone := Idle.settle (passBoth gPing2) 40
  (gPingDone.player ⟨1⟩).life == 19 && !gPingDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (b) Combat damage dealt ONLY to a blocking creature does NOT unlock Freerunning.
  let gBlk0 := addPermanent (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let blkAss := (namedPermanent gBlk0 "Hidden Blade Scout").id
  let blkBear := (namedPermanent gBlk0 "Plain Bear").id
  let gBlk1 := mustApply (skipToPending gBlk0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[blkAss] (some ⟨1⟩))
  let gBlk2 := mustApply (skipToPending gBlk1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(blkBear, blkAss)])
  let gBlkDone := skipTo gBlk2 .postcombatMain 60
  !gBlkDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (c) Combat damage dealt ONLY to a Planeswalker or Battle does NOT unlock Freerunning.
  let pwCard : CardDef := fromOracle [
    "Test Walker", "{3}{U}", "Legendary Planeswalker — Jace", "Loyalty: 4",
    "+1: Draw a card."
  ]
  let (gPw0, pwObj) := (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩).allocObject pwCard ⟨1⟩ .battlefield
    (some ⟨1⟩) { counters := CounterBag.add #[] .loyalty 4 }
  let pwAss := (namedPermanent gPw0 "Hidden Blade Scout").id
  let pwId := pwObj.id
  let gPw1 := mustApply (skipToPending gPw0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pwAss] (some ⟨1⟩) #[] #[some pwId])
  let gPw2 := mustApply (skipToPending gPw1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gPwDone := skipTo gPw2 .postcombatMain 60
  let pwNotMet :=
    (gPwDone.object! pwId).status.loyaltyCounters == 2 && !gPwDone.freerunningConditionMet ⟨0⟩
  let battleCard : CardDef := fromOracle [
    "Invasion of Test", "{2}{R}", "Battle — Siege", "Defense: 4"
  ]
  let (gBat0, batObj) := (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩).allocObject battleCard ⟨0⟩ .battlefield
    (some ⟨0⟩) { counters := CounterBag.add #[] .defense 4, protector := some ⟨1⟩ }
  let batAss := (namedPermanent gBat0 "Hidden Blade Scout").id
  let gBat1 := mustApply (skipToPending gBat0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[batAss] (some ⟨1⟩) #[] #[some batObj.id])
  let gBat2 := mustApply (skipToPending gBat1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gBatDone := skipTo gBat2 .postcombatMain 60
  let battleNotMet :=
    (gBatDone.object! batObj.id).status.defenseCounters == 2 && !gBatDone.freerunningConditionMet ⟨0⟩
  pwNotMet && battleNotMet

#guard
  let g0 := frMain
  -- (d1) Fully prevented combat damage (Fog -> 0 dealt, CR 120.8) -> `false`!
  let fogCard : CardDef := fromOracle [
    "Fog Test", "{G}", "Instant", "Prevent all combat damage that would be dealt this turn."
  ]
  let gFog0 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let gFogH := addToHand (withMana gFog0 ⟨0⟩ .green 2) fogCard ⟨0⟩
  let gFog1 := Idle.settle (passBoth (mustApply (mustApply gFogH ⟨0⟩
    (.cast (handCardNamed gFogH ⟨0⟩ "Fog Test").id)) ⟨0⟩ .pay)) 40
  let gFogDone := frDealUnblockedCombat gFog1 ⟨0⟩ ⟨1⟩ #[(namedPermanent gFog1 "Hidden Blade Scout").id]
  (gFogDone.player ⟨1⟩).life == 20 && !gFogDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (d2) Partially prevented combat damage (CR 615.7) -> 1 damage still dealt -> `true`!
  let gPart0 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let gPart1 := gPart0.createEffect
    (.prevention {
      id := { kind := .preventDamageGrantedBy, object := none }
      affectedPlayer := ⟨1⟩
      kind := .preventNextDamageToPlayer ⟨1⟩ 1 } .untilEndOfTurn)
  let gPartDone := frDealUnblockedCombat gPart1 ⟨0⟩ ⟨1⟩ #[(namedPermanent gPart1 "Hidden Blade Scout").id]
  (gPartDone.player ⟨1⟩).life == 19 && gPartDone.freerunningConditionMet ⟨0⟩

#guard
  let g0 := frMain
  -- (e) Infect Assassin & (f) `lifeTotalCantChange` -> 0 life lost, combat damage WAS dealt -> `true`!
  let gInf0 := addPermanent g0 frInfectAssassin ⟨0⟩ ⟨0⟩
  let gInfDone := frDealUnblockedCombat gInf0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gInf0 "Venom Blade Assassin").id]
  let infectMet :=
    (gInfDone.player ⟨1⟩).life == 20 && (gInfDone.player ⟨1⟩).poison == 2 &&
    gInfDone.freerunningConditionMet ⟨0⟩
  let platEmp : CardDef := fromOracle [
    "Platinum Emp Test", "{8}", "Artifact Creature — Golem", "8/8",
    "Your life total can't change."
  ]
  let gEmp0 := addPermanent (addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩) platEmp ⟨1⟩ ⟨1⟩
  let gEmpDone := frDealUnblockedCombat gEmp0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gEmp0 "Hidden Blade Scout").id]
  let empMet := (gEmpDone.player ⟨1⟩).life == 20 && gEmpDone.freerunningConditionMet ⟨0⟩
  infectMet && empMet

#guard
  let g0 := frMain
  -- (g) Post-damage persistence & (h) next-turn reset
  let gPost0 := addPermanent g0 frBasicAssassin ⟨0⟩ ⟨0⟩
  let postAssId := (namedPermanent gPost0 "Hidden Blade Scout").id
  let gPost1 := frDealUnblockedCombat gPost0 ⟨0⟩ ⟨1⟩ #[postAssId]
  let gPost2 := (gPost1.move postAssId (.graveyard ⟨0⟩) none).1.gainLife ⟨1⟩ 5
  let postDeathPersist := !onBattlefield gPost2 "Hidden Blade Scout" && gPost2.freerunningConditionMet ⟨0⟩
  let gNextTurn := skipTo gPost1 .precombatMain 80
  let nextTurnReset := gNextTurn.turnNumber > gPost1.turnNumber && !gNextTurn.freerunningConditionMet ⟨0⟩
  postDeathPersist && nextTurnReset

#guard
  let g0 := frMain
  -- (i) First-strike Assassin deals combat damage in First-Strike Combat Damage Step ->
  --     Instant *Chain Assassination* can be cast for Freerunning IMMEDIATELY before regular damage,
  --     while Sorcery *Eagle Vision* CANNOT be cast during combat (timing invariance)!
  let gFs0 := addPermanent (addPermanent g0 frFirstStrikeAssassin ⟨0⟩ ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let gFs1 := addToHand (addToHand gFs0 frChainAssassination ⟨0⟩) frEagleVision ⟨0⟩
  let fsAssId := (namedPermanent gFs1 "Swift Blade Assassin").id
  let gFsAtk := mustApply (skipToPending gFs1 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[fsAssId] (some ⟨1⟩))
  let gFsBlk := mustApply (skipToPending gFsAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gFsDmg0 := skipTo gFsBlk .combatDamage 40
  -- Add mana during the first-strike combat damage step (mana pools empty between steps per CR 500.4).
  let gFsDmg := withMana (withMana gFsDmg0 ⟨0⟩ .black 2) ⟨0⟩ .blue 2
  let fsCondMet := gFsDmg.step == .combatDamage && gFsDmg.freerunningConditionMet ⟨0⟩
  let chainId := (handCardNamed gFsDmg ⟨0⟩ "Chain Assassination").id
  let eagleId := (handCardNamed gFsDmg ⟨0⟩ "Eagle Vision").id
  let sorcBlockedInCombat := frIsErr (gFsDmg.apply ⟨0⟩ (.cast eagleId))
  let gFsCast1 := mustApply gFsDmg ⟨0⟩ (.cast chainId)
  let fsOffered := gFsCast1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gFsCast2 := mustApply gFsCast1 ⟨0⟩ (.announceAlternativeCast true)
  let gFsCast3 := mustApply gFsCast2 ⟨0⟩ (.target (.permanent (namedPermanent gFsCast2 "Plain Bear").id))
  let gFsCast4 := mustApply gFsCast3 ⟨0⟩ .pay
  let gFsDone := Idle.settle (passBoth gFsCast4) 40
  fsCondMet && sorcBlockedInCombat && fsOffered && !onBattlefield gFsDone "Plain Bear"

/-! ### Section 4: Iconic ACR Cards (*Monastery Raid*, *Escape Detection*, *Ezio* + *Achilles*, Command Zone) -/

#guard
  let g0 := addPermanent frMain frBlueAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Venetian Assassin").id]
  -- (a) *Monastery Raid* (`{2}{R}`, `Freerunning {X}{R}`):
  --     1. Normal cast -> exiles top 2 cards, `castForFreerunning == false`.
  let gMrN0 := addToHand (withMana gHit ⟨0⟩ .red 3) frMonasteryRaid ⟨0⟩
  let mrNId := (handCardNamed gMrN0 ⟨0⟩ "Monastery Raid").id
  let gMrN1 := mustApply (mustApply (mustApply gMrN0 ⟨0⟩ (.cast mrNId)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay
  let mrNStack := gMrN1.stack.back!.objectId
  let gMrNDone := Idle.settle (passBoth gMrN1) 40
  let mrNormalOk :=
    !GameEvent.castForFreerunning gMrN1.events mrNStack &&
    (gMrNDone.zoneObjects .exile).size == 2
  --     2. Freerunning with `X = 4` -> late `.chooseX`, pays `{4}{R}`, stack MV stays 3 (CR 202.3!),
  --        exiles top 4 cards, `castForFreerunning == true`!
  let gMrF0 := addToHand (withMana gHit ⟨0⟩ .red 5) frMonasteryRaid ⟨0⟩
  let mrFId := (handCardNamed gMrF0 ⟨0⟩ "Monastery Raid").id
  let gMrF1 := mustApply gMrF0 ⟨0⟩ (.cast mrFId)
  let gMrF2 := mustApply gMrF1 ⟨0⟩ (.announceAlternativeCast true)
  let mrLateXPrompt := gMrF2.pending == .chooseX ⟨0⟩
  let gMrF3 := mustApply gMrF2 ⟨0⟩ (.chooseX 4)
  let gMrF4 := mustApply gMrF3 ⟨0⟩ .pay
  let mrFStackObj := (gMrF4.findObject? gMrF4.stack.back!.objectId).get!
  let mrFStackMv := gMrF4.objectManaValue mrFStackObj
  let mrFFlag := GameEvent.castForFreerunning gMrF4.events mrFStackObj.id
  let gMrFDone := Idle.settle (passBoth gMrF4) 40
  let mrFreerunningOk :=
    mrLateXPrompt && mrFStackMv == 3 && mrFFlag &&
    (gMrFDone.player ⟨0⟩).manaPool.red == 0 &&
    (gMrFDone.zoneObjects .exile).size == 4
  --     3. Freerunning with `X = 0` -> `hasGameStatePriorityAction` is `true` with only `{R}`, exiles 0 cards!
  let gMrZ0 := addToHand (withMana gHit ⟨0⟩ .red 1) frMonasteryRaid ⟨0⟩
  let mrZPrio := gMrZ0.hasGameStatePriorityAction ⟨0⟩
  let gMrZ1 := mustApply (mustApply (mustApply (mustApply gMrZ0 ⟨0⟩
    (.cast (handCardNamed gMrZ0 ⟨0⟩ "Monastery Raid").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay
  let gMrZDone := Idle.settle (passBoth gMrZ1) 40
  let mrZeroOk := mrZPrio && (gMrZDone.zoneObjects .exile).size == 0
  --     4. CR 707.10 stack copy of Freerunning *Monastery Raid* (`X = 3`) preserves `X = 3` and `freerunningPaid`!
  let copySpell : CardDef := fromOracle [
    "Fork Copy Test", "{R}{R}", "Instant", "Copy target sorcery spell."
  ]
  let gCp0 := addToHand (addToHand (withMana gHit ⟨0⟩ .red 8) frMonasteryRaid ⟨0⟩) copySpell ⟨0⟩
  let gCp1 := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩
    (.cast (handCardNamed gCp0 ⟨0⟩ "Monastery Raid").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay
  let origRaidId := gCp1.stack.back!.objectId
  let gCp2 := mustApply (mustApply (mustApply gCp1 ⟨0⟩
    (.cast (handCardNamed gCp1 ⟨0⟩ "Fork Copy Test").id)) ⟨0⟩ (.target (.card origRaidId))) ⟨0⟩ .pay
  let gCpDone := Idle.settle (passBoth (passBoth (passBoth gCp2))) 60
  let mrCopyOk := (gCpDone.zoneObjects .exile).size == 6
  --     5. CR 107.3b: Spell with printed `{X}{R}{R}` and non-`{X}` `Freerunning {1}{R}` forces `X = 0`!
  let printedXSpell : CardDef := fromOracle [
    "X Bolt Test", "{X}{R}{R}", "Sorcery",
    "Freerunning {1}{R}",
    "This spell deals X damage to target opponent."
  ]
  let gXr0 := addToHand (withMana gHit ⟨0⟩ .red 5) printedXSpell ⟨0⟩
  let gXr1 := mustApply gXr0 ⟨0⟩ (.cast (handCardNamed gXr0 ⟨0⟩ "X Bolt Test").id)
  let gXr2 := mustApply gXr1 ⟨0⟩ (.chooseX 4)
  let gXr3 := mustApply gXr2 ⟨0⟩ (.announceAlternativeCast true)
  let gXr4 := mustApply gXr3 ⟨0⟩ (.target (.player ⟨1⟩))
  let gXr5 := mustApply gXr4 ⟨0⟩ .pay
  let gXrDone := Idle.settle (passBoth gXr5) 40
  let cr1073bOk :=
    (gXrDone.player ⟨0⟩).manaPool.red == 3 &&
    (gXrDone.player ⟨1⟩).life == (gHit.player ⟨1⟩).life
  -- (b) *Escape Detection* (`Freerunning—Return a blue creature you control to its owner's hand.`):
  --     1. Zero mana + blue creature controlled -> `hasPriorityAction == true`, bounces opponent Bear & own Assassin!
  let gEsc0 := addPermanent (addToHand gHit frEscapeDetection ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let escPrio := gEsc0.hasGameStatePriorityAction ⟨0⟩
  let escId := (handCardNamed gEsc0 ⟨0⟩ "Escape Detection").id
  let gEsc1 := mustApply gEsc0 ⟨0⟩ (.cast escId)
  let escOffered := gEsc1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gEsc2 := mustApply gEsc1 ⟨0⟩ (.announceAlternativeCast true)
  let gEsc3 := mustApply gEsc2 ⟨0⟩ (.target (.permanent (namedPermanent gEsc2 "Plain Bear").id))
  -- Single blue creature controlled -> cost pick returns it to hand (or prompts when multiple).
  let gEscPaid := match gEsc3.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gEsc3 ⟨0⟩ (.choosePermanents #[(namedPermanent gEsc3 "Venetian Assassin").id])
    | _ => gEsc3
  let gEscDone := Idle.settle (passBoth gEscPaid) 40
  let escOk :=
    escPrio && escOffered &&
    !onBattlefield gEscDone "Venetian Assassin" && frInHand gEscDone ⟨0⟩ "Venetian Assassin" &&
    !onBattlefield gEscDone "Plain Bear" && frInHand gEscDone ⟨1⟩ "Plain Bear" &&
    (gEscDone.player ⟨0⟩).hand.size == 2
  --     2. No blue creature controlled -> Freerunning NOT offered!
  let gNoBlue0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gNoBlueHit := frDealUnblockedCombat gNoBlue0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gNoBlue0 "Hidden Blade Scout").id]
  let gNoBlue1 := addPermanent (addToHand (withMana gNoBlueHit ⟨0⟩ .blue 3) frEscapeDetection ⟨0⟩) frBear ⟨1⟩ ⟨1⟩
  let gNoBlueCast := mustApply gNoBlue1 ⟨0⟩ (.cast (handCardNamed gNoBlue1 ⟨0⟩ "Escape Detection").id)
  let escNoBlueOk := gNoBlueCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  --     3. Self-targeting your own blue Assassin and bouncing it to pay Freerunning -> legal cast, then CR 608.2b fizzle!
  let gSelfEsc0 := addToHand gHit frEscapeDetection ⟨0⟩
  let gSelfEsc1 := mustApply (mustApply gSelfEsc0 ⟨0⟩ (.cast (handCardNamed gSelfEsc0 ⟨0⟩ "Escape Detection").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gSelfEsc2 := mustApply gSelfEsc1 ⟨0⟩ (.target (.permanent (namedPermanent gSelfEsc1 "Venetian Assassin").id))
  let gSelfEscPaid := match gSelfEsc2.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gSelfEsc2 ⟨0⟩ (.choosePermanents #[(namedPermanent gSelfEsc2 "Venetian Assassin").id])
    | _ => gSelfEsc2
  let gSelfEscDone := Idle.settle (passBoth gSelfEscPaid) 40
  let escSelfFizzleOk :=
    frInHand gSelfEscDone ⟨0⟩ "Venetian Assassin" && (gSelfEscDone.player ⟨0⟩).hand.size == 1
  -- (c) *Ezio Auditore da Firenze* (`Assassin spells you cast have freerunning {B}{B}.`) + *Achilles Davenport*:
  --     1. Grants `Freerunning {B}{B}` to vanilla Assassin (not to Bear!), visible to `hasGameStatePriorityAction` with `{B}{B}`.
  let gEz0 := addPermanent frMain frEzioAuditore ⟨0⟩ ⟨0⟩
  let gEzHit := frDealUnblockedCombat gEz0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gEz0 "Ezio Freerunning Pattern").id]
  let vanillaAss : CardDef := fromOracle ["Expensive Assassin", "{5}{B}", "Creature — Human Assassin", "4/4"]
  let gEz1 := addToHand (withMana gEzHit ⟨0⟩ .black 2) vanillaAss ⟨0⟩
  let ezPrio := gEz1.hasGameStatePriorityAction ⟨0⟩
  let gEz2 := mustApply (mustApply (mustApply gEz1 ⟨0⟩
    (.cast (handCardNamed gEz1 ⟨0⟩ "Expensive Assassin").id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gEzDone := Idle.settle (passBoth gEz2) 40
  let gEzBear := addToHand (withMana gEzHit ⟨0⟩ .green 2) frBear ⟨0⟩
  let gEzBearCast := mustApply gEzBear ⟨0⟩ (.cast (handCardNamed gEzBear ⟨0⟩ "Plain Bear").id)
  let ezGrantOk :=
    ezPrio && onBattlefield gEzDone "Expensive Assassin" && (gEzDone.player ⟨0⟩).manaPool.black == 0 &&
    gEzBearCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  --     2. *Achilles Davenport* (`Freerunning {U}{B}`) + Ezio (`Freerunning {B}{B}`) prompts `.freerunningCost`
  --        with 2 distinct options and lets caster choose `{B}{B}` (mode 1)!
  let gDual0 := addToHand (withMana gEzHit ⟨0⟩ .black 2) frAchillesDavenport ⟨0⟩
  let dualPrio := gDual0.hasGameStatePriorityAction ⟨0⟩
  let gDual1 := mustApply gDual0 ⟨0⟩ (.cast (handCardNamed gDual0 ⟨0⟩ "Achilles Davenport").id)
  let gDual2 := mustApply gDual1 ⟨0⟩ (.announceAlternativeCast true)
  let dualOptsPrompt := match gDual2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.freerunningCost opts)) => opts.size == 2
    | _ => false
  let gDual3 := mustApply gDual2 ⟨0⟩ (.chooseMode 1)
  let gDual4 := mustApply gDual3 ⟨0⟩ .pay
  let gDualDone := Idle.settle (passBoth gDual4) 40
  let dualOk := dualPrio && dualOptsPrompt && onBattlefield gDualDone "Achilles Davenport" &&
    (gDualDone.player ⟨0⟩).manaPool.black == 0
  --     3. Identical duplicate Freerunning costs deduplicate (no `.freerunningCost` prompt).
  let dupCard : CardDef := { frBasicAssassin with
    name := "Dup Freerunner"
    manaCost := { symbols := #[.generic 4, .colored .black] }
    keywords := #[
      Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .black, .colored .black] }),
      Keyword.freerunning (CostSpec.ofMana { symbols := #[.colored .black, .colored .black] })
    ] }
  let gDup0 := addToHand (withMana gEzHit ⟨0⟩ .black 2) dupCard ⟨0⟩
  let gDup1 := mustApply (mustApply gDup0 ⟨0⟩ (.cast (handCardNamed gDup0 ⟨0⟩ "Dup Freerunner").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let dupDedupOk := gDup1.pending == .activateManaAbilities ⟨0⟩
  --     4. CR 903.8 Command-Zone casting of *Achilles Davenport* as commander:
  --        1st cast via Freerunning pays `{U}{B}`; 2nd cast via Freerunning pays `{2}{U}{B}`!
  let (gCmdC0, achObj1) := gHit.allocObject frAchillesDavenport ⟨0⟩ .command (some ⟨0⟩)
    (isCommander := true)
  let gCmdC1 := withMana (withMana gCmdC0 ⟨0⟩ .blue 1) ⟨0⟩ .black 1
  let gCmdC2 := mustApply (mustApply (mustApply gCmdC1 ⟨0⟩ (.cast achObj1.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdC3 := Idle.settle (passBoth gCmdC2) 40
  let cmdFirstOk := onBattlefield gCmdC3 "Achilles Davenport" &&
    (gCmdC3.player ⟨0⟩).manaPool.blue == 0 && (gCmdC3.player ⟨0⟩).manaPool.black == 0
  let achBfId := (namedPermanent gCmdC3 "Achilles Davenport").id
  let (gCmdC4, achId2) := gCmdC3.move achBfId .command none
  let gCmdC5 := withMana (withMana gCmdC4 ⟨0⟩ .blue 3) ⟨0⟩ .black 1
  let gCmdC6 := mustApply (mustApply (mustApply gCmdC5 ⟨0⟩ (.cast achId2)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdC7 := Idle.settle (passBoth gCmdC6) 40
  let cmdTaxOk :=
    cmdFirstOk && onBattlefield gCmdC7 "Achilles Davenport" &&
    (gCmdC7.player ⟨0⟩).manaPool.blue == 0 && (gCmdC7.player ⟨0⟩).manaPool.black == 0
  mrNormalOk && mrFreerunningOk && mrZeroOk && mrCopyOk && cr1073bOk &&
    escOk && escNoBlueOk && escSelfFizzleOk &&
    ezGrantOk && dualOk && dupDedupOk && cmdTaxOk

/-! ### Section 5: Complete Non-Mana, Mixed, `{X}`, & Fail-Closed Cost Coverage -/

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (a) Pay life (`Freerunning—Pay 2 life.`) & mixed (`Freerunning—{B}, Pay 2 life.`)
  let lifeCard := makeCard "Fr Life" "Freerunning—Pay 2 life."
  let gL0 := addToHand gHit lifeCard ⟨0⟩
  let gL1 := mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast (handCardNamed gL0 ⟨0⟩ "Fr Life").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gLDone := Idle.settle (passBoth gL1) 40
  let lifeOk := (gLDone.player ⟨0⟩).life == 18 && (gLDone.player ⟨0⟩).hand.size == 1
  let mixedCard := makeCard "Fr Mixed" "Freerunning—{B}, Pay 2 life."
  let gMx0 := addToHand (withMana gHit ⟨0⟩ .black 1) mixedCard ⟨0⟩
  let gMx1 := mustApply (mustApply (mustApply gMx0 ⟨0⟩ (.cast (handCardNamed gMx0 ⟨0⟩ "Fr Mixed").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMxDone := Idle.settle (passBoth gMx1) 40
  let mixedOk := (gMxDone.player ⟨0⟩).life == 18 && (gMxDone.player ⟨0⟩).manaPool.black == 0 &&
    (gMxDone.player ⟨0⟩).hand.size == 1
  -- (b) Non-mana `{X}` cost (`Freerunning—Pay X life.`)
  let payXCard := fromOracle [
    "Fr Pay X Life", "{4}{B}", "Sorcery",
    "Freerunning—Pay X life.",
    "You gain X life."
  ]
  let gPx0 := addToHand gHit payXCard ⟨0⟩
  let gPx1 := mustApply (mustApply gPx0 ⟨0⟩ (.cast (handCardNamed gPx0 ⟨0⟩ "Fr Pay X Life").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let pxLateX := gPx1.pending == .chooseX ⟨0⟩
  let gPx2 := mustApply gPx1 ⟨0⟩ (.chooseX 3)
  let gPx3 := mustApply gPx2 ⟨0⟩ .pay
  let gPxDone := Idle.settle (passBoth gPx3) 40
  let payXOk := pxLateX && (gPx3.player ⟨0⟩).life == 17 && (gPxDone.player ⟨0⟩).life == 20
  -- (c) Sacrifice a creature
  let sacCard := makeCard "Fr Sac" "Freerunning—Sacrifice a creature."
  let gSac0 := addToHand gHit sacCard ⟨0⟩
  let gSac1 := mustApply (mustApply gSac0 ⟨0⟩ (.cast (handCardNamed gSac0 ⟨0⟩ "Fr Sac").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gSacPaid := match gSac1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gSac1 ⟨0⟩ (.choosePermanents #[(namedPermanent gSac1 "Hidden Blade Scout").id])
    | _ => gSac1
  let gSacDone := Idle.settle (passBoth gSacPaid) 40
  let sacOk := !onBattlefield gSacDone "Hidden Blade Scout" && (gSacDone.player ⟨0⟩).hand.size == 1
  -- (d) Discard a card & Discard your hand (including empty hand CR 701.9c)
  let discCard := makeCard "Fr Disc" "Freerunning—Discard a card."
  let gD0 := addToHand (addToHand gHit discCard ⟨0⟩) frBear ⟨0⟩
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast (handCardNamed gD0 ⟨0⟩ "Fr Disc").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gDPaid := match gD1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gD1 ⟨0⟩ (.choosePermanents #[(handCardNamed gD1 ⟨0⟩ "Plain Bear").id])
    | _ => gD1
  let gDDone := Idle.settle (passBoth gDPaid) 40
  let discOk := frInGraveyard gDDone ⟨0⟩ "Plain Bear" && (gDDone.player ⟨0⟩).hand.size == 1
  let discHandCard := makeCard "Fr Disc Hand" "Freerunning—Discard your hand."
  let gDh0 := addToHand gHit discHandCard ⟨0⟩
  let gDh1 := mustApply (mustApply gDh0 ⟨0⟩ (.cast (handCardNamed gDh0 ⟨0⟩ "Fr Disc Hand").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gDhDone := Idle.settle (passBoth gDh1) 40
  let discHandOk := (gDhDone.player ⟨0⟩).hand.size == 1
  -- (e) Tap an untapped creature, Exile a card from graveyard, Remove a +1/+1 counter, Blight 1, Behold an Assassin
  let tapCard := makeCard "Fr Tap" "Freerunning—Tap an untapped creature you control."
  let gTap0 := addToHand (addPermanent gHit frBear ⟨0⟩ ⟨0⟩) tapCard ⟨0⟩
  let gTap1 := mustApply (mustApply gTap0 ⟨0⟩ (.cast (handCardNamed gTap0 ⟨0⟩ "Fr Tap").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gTapPaid := match gTap1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gTap1 ⟨0⟩ (.choosePermanents #[(namedPermanent gTap1 "Plain Bear").id])
    | _ => gTap1
  let gTapDone := Idle.settle (passBoth gTapPaid) 40
  let tapOk := (namedPermanent gTapDone "Plain Bear").status.tapped && (gTapDone.player ⟨0⟩).hand.size == 1
  let exGyCard := makeCard "Fr ExGy" "Freerunning—Exile a card from your graveyard."
  let gEx0 := addToHand (addToGraveyard gHit frBear ⟨0⟩) exGyCard ⟨0⟩
  let gEx1 := mustApply (mustApply gEx0 ⟨0⟩ (.cast (handCardNamed gEx0 ⟨0⟩ "Fr ExGy").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gExPaid := match gEx1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gEx1 ⟨0⟩ (.choosePermanents #[(namedGraveyardCard gEx1 ⟨0⟩ "Plain Bear").id])
    | _ => gEx1
  let gExDone := Idle.settle (passBoth gExPaid) 40
  let exGyOk := frInExile gExDone "Plain Bear" && (gExDone.player ⟨0⟩).hand.size == 1
  let blightCard := makeCard "Fr Blight" "Freerunning—Blight 1."
  let gBl0 := addToHand gHit blightCard ⟨0⟩
  let gBl1 := mustApply (mustApply gBl0 ⟨0⟩ (.cast (handCardNamed gBl0 ⟨0⟩ "Fr Blight").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gBlPaid := match gBl1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      mustApply gBl1 ⟨0⟩ (.choosePermanents #[(namedPermanent gBl1 "Hidden Blade Scout").id])
    | _ => gBl1
  let gBlDone := Idle.settle (passBoth gBlPaid) 40
  let blightOk := (namedPermanent gBlDone "Hidden Blade Scout").status.minusOneMinusOne == 1 &&
    (gBlDone.player ⟨0⟩).hand.size == 1
  let beholdCard := makeCard "Fr Behold" "Freerunning—Behold an Assassin."
  let gBh0 := addToHand gHit beholdCard ⟨0⟩
  let gBh1 := mustApply (mustApply gBh0 ⟨0⟩ (.cast (handCardNamed gBh0 ⟨0⟩ "Fr Behold").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gBhDone := Idle.settle (passBoth gBh1) 40
  let beholdOk := (gBhDone.player ⟨0⟩).hand.size == 1
  lifeOk && mixedOk && payXOk && sacOk && discOk && discHandOk &&
    tapOk && exGyOk && blightOk && beholdOk

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (f1) Have an opponent gain 3 life & poison counter cost
  let oppGainCard := makeCard "Fr OppGain" "Freerunning—Have an opponent gain 3 life."
  let gOg0 := addToHand gHit oppGainCard ⟨0⟩
  let gOg1 := mustApply (mustApply gOg0 ⟨0⟩ (.cast (handCardNamed gOg0 ⟨0⟩ "Fr OppGain").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gOgDone := Idle.settle (passBoth gOg1) 40
  let oppGainOk := (gOgDone.player ⟨1⟩).life == (gHit.player ⟨1⟩).life + 3 && (gOgDone.player ⟨0⟩).hand.size == 1
  let poisCard : CardDef := { frEagleVision with
    name := "Fr Poison"
    keywords := #[Keyword.freerunning (CostSpec.ofItem (.putCounters (.const 2) .poison .payer))] }
  let gPo0 := addToHand gHit poisCard ⟨0⟩
  let gPo1 := mustApply (mustApply gPo0 ⟨0⟩ (.cast (handCardNamed gPo0 ⟨0⟩ "Fr Poison").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPoDone := Idle.settle (passBoth gPo1) 40
  let poisOk := (gPoDone.player ⟨0⟩).poison == 2 && (gPoDone.player ⟨0⟩).hand.size == 3
  oppGainOk && poisOk

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (f2) Waterbend {2}: tap 2 untapped creatures via `.convoke` during `.activateManaAbilities`, then `.pay`!
  let wbCard := makeCard "Fr Waterbend" "Freerunning—Waterbend {2}."
  let gWb0 := addToHand (addPermanent (addPermanent gHit frBear ⟨0⟩ ⟨0⟩) frBlueAssassin ⟨0⟩ ⟨0⟩) wbCard ⟨0⟩
  let gWb1 := mustApply (mustApply gWb0 ⟨0⟩ (.cast (handCardNamed gWb0 ⟨0⟩ "Fr Waterbend").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gWbTap := mustApply gWb1 ⟨0⟩ (.choosePermanents #[
    (namedPermanent gWb1 "Plain Bear").id, (namedPermanent gWb1 "Venetian Assassin").id])
  let gWbPaid := mustApply gWbTap ⟨0⟩ .pay
  let gWbDone := Idle.settle (passBoth gWbPaid) 40
  (namedPermanent gWbDone "Plain Bear").status.tapped && (gWbDone.player ⟨0⟩).hand.size == 1

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  let makeCard (name : String) (costLine : String) : CardDef :=
    fromOracle [name, "{4}{B}", "Sorcery", costLine, "Draw a card."]
  -- (f3) Mill 2 (CR 601.2h phase 2 + short-lib guard) & (g) `{0}`, Phyrexian `{B/P}`, fail-closed `{T}`/`{Q}`
  let millCard := makeCard "Fr Mill" "Freerunning—Mill two cards."
  let gMil0 := addToHand gHit millCard ⟨0⟩
  let preLib := (gMil0.player ⟨0⟩).library.size
  let gMil1 := mustApply (mustApply gMil0 ⟨0⟩ (.cast (handCardNamed gMil0 ⟨0⟩ "Fr Mill").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gMilDone := Idle.settle (passBoth gMil1) 40
  let millOk := (gMilDone.player ⟨0⟩).library.size == preLib - 3 && (gMilDone.player ⟨0⟩).graveyard.size >= 3
  -- Short library guard (CR 701.17b): with 1 card in library, `Mill two cards` is unpayable!
  let gShort0 := (gHit.player ⟨0⟩).library.foldl (fun acc id =>
    if (acc.player ⟨0⟩).library.size > 1 then (acc.move id .exile none).1 else acc) gHit
  let gShort1 := addToHand (withMana gShort0 ⟨0⟩ .black 5) millCard ⟨0⟩
  let gShortCast := mustApply gShort1 ⟨0⟩ (.cast (handCardNamed gShort1 ⟨0⟩ "Fr Mill").id)
  let shortLibOk := gShortCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  let zeroCard := makeCard "Fr Zero" "Freerunning {0}"
  let gZ0 := addToHand gHit zeroCard ⟨0⟩
  let gZ1 := mustApply (mustApply gZ0 ⟨0⟩ (.cast (handCardNamed gZ0 ⟨0⟩ "Fr Zero").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gZDone := Idle.settle (passBoth gZ1) 40
  let zeroOk := (gZDone.player ⟨0⟩).hand.size == 1
  let phyCard := makeCard "Fr Phyrexian" "Freerunning {B/P}"
  let gPh0 := addToHand gHit phyCard ⟨0⟩
  let gPh1 := mustApply (mustApply gPh0 ⟨0⟩ (.cast (handCardNamed gPh0 ⟨0⟩ "Fr Phyrexian").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPh2 := match gPh1.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply gPh1 ⟨0⟩ .accept
    | _ => gPh1
  let gPh3 := if gPh2.pending == .activateManaAbilities ⟨0⟩ then mustApply gPh2 ⟨0⟩ .pay else gPh2
  let gPhDone := Idle.settle (passBoth gPh3) 40
  let phyOk := (gPhDone.player ⟨0⟩).life == 18 && (gPhDone.player ⟨0⟩).hand.size == 1
  let badTapCard : CardDef := { frEagleVision with
    name := "Bad Tap Fr", keywords := #[Keyword.freerunning (CostSpec.ofItem .tapSelf)] }
  let badUntapCard : CardDef := { frEagleVision with
    name := "Bad Untap Fr", keywords := #[Keyword.freerunning (CostSpec.ofItem .untapSelf)] }
  let gBt := mustApply (addToHand (withMana gHit ⟨0⟩ .blue 5) badTapCard ⟨0⟩) ⟨0⟩
    (.cast (handCardNamed (addToHand (withMana gHit ⟨0⟩ .blue 5) badTapCard ⟨0⟩) ⟨0⟩ "Bad Tap Fr").id)
  let gBu := mustApply (addToHand (withMana gHit ⟨0⟩ .blue 5) badUntapCard ⟨0⟩) ⟨0⟩
    (.cast (handCardNamed (addToHand (withMana gHit ⟨0⟩ .blue 5) badUntapCard ⟨0⟩) ⟨0⟩ "Bad Untap Fr").id)
  let failClosedOk :=
    gBt.pending != .chooseAlternativeCast ⟨0⟩ .freerunning &&
    gBu.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  millOk && shortLibOk && zeroOk && phyOk && failClosedOk

/-! ### Section 6: Non-Hand Zones, CR 118.9a Exclusivity, CR 601.2f/118.9d Costs, & Subfaces -/

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  -- (a) Clean exile impulse permission -> Freerunning ALLOWED!
  let (gEx0, exEvObj) := gHit.allocObject frEagleVision ⟨0⟩ .exile (some ⟨0⟩)
  let gEx1 := gEx0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile exEvObj.id { player := ⟨0⟩ }) .untilEndOfTurn)
  let gEx2 := withMana gEx1 ⟨0⟩ .blue 2
  let exCleanPrio := gEx2.hasGameStatePriorityAction ⟨0⟩
  let gEx3 := mustApply gEx2 ⟨0⟩ (.cast exEvObj.id)
  let exCleanOffered := gEx3.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gExDone := Idle.settle (passBoth (mustApply (mustApply gEx3 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let exCleanOk := exCleanPrio && exCleanOffered && (gExDone.player ⟨0⟩).hand.size == 3
  -- (b) Exile permission `"without paying its mana cost"` -> Freerunning BLOCKED (CR 118.9a)!
  let (gFree0, freeEvObj) := gHit.allocObject frEagleVision ⟨0⟩ .exile (some ⟨0⟩)
  let gFree1 := gFree0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile freeEvObj.id { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFreeCast := mustApply gFree1 ⟨0⟩ (.cast freeEvObj.id)
  let freeBlocksFr := gFreeCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  -- (c) Clean graveyard static permission -> Freerunning ALLOWED; Flashback -> Freerunning BLOCKED (CR 118.9a)!
  let yawgWill : CardDef := fromOracle [
    "Clean GY Perm", "{2}{B}", "Enchantment",
    "You may play cards from your graveyard."
  ]
  let gGy0 := addToGraveyard (addPermanent (withMana gHit ⟨0⟩ .blue 2) yawgWill ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let gyEvId := (namedGraveyardCard gGy0 ⟨0⟩ "Eagle Vision").id
  let gyCleanPrio := gGy0.hasGameStatePriorityAction ⟨0⟩
  let gGy1 := mustApply gGy0 ⟨0⟩ (.cast gyEvId)
  let gyCleanOffered := gGy1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gGyDone := Idle.settle (passBoth (mustApply (mustApply gGy1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let gyCleanOk := gyCleanPrio && gyCleanOffered && (gGyDone.player ⟨0⟩).hand.size == 3
  let fbEagle : CardDef := { frEagleVision with
    name := "FB Eagle",
    keywords := frEagleVision.keywords.push (.flashback (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] })) }
  let gFb0 := addToGraveyard (withMana gHit ⟨0⟩ .blue 3) fbEagle ⟨0⟩
  let gFbCast := mustApply gFb0 ⟨0⟩ (.cast (namedGraveyardCard gFb0 ⟨0⟩ "FB Eagle").id)
  let fbBlocksFr := gFbCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  -- (d) Clean library-top permission -> Freerunning ALLOWED; Bolas's Citadel (pay life alt) -> BLOCKED (CR 118.9a)!
  let futureSight : CardDef := fromOracle [
    "Future Sight Test", "{2}{U}{U}{U}", "Enchantment",
    "You may play lands and cast spells from the top of your library."
  ]
  let gLib0 := addToLibraryTop (addPermanent (withMana gHit ⟨0⟩ .blue 2) futureSight ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let topEvId := (gLib0.player ⟨0⟩).library.back!
  let gLib1 := mustApply gLib0 ⟨0⟩ (.cast topEvId)
  let libCleanOk := gLib1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let citadel : CardDef := fromOracle [
    "Citadel Test", "{3}{B}{B}{B}", "Artifact",
    "You may look at the top card of your library any time.",
    "You may play lands and cast spells from the top of your library. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost."
  ]
  let gCit0 := addToLibraryTop (addPermanent (withMana gHit ⟨0⟩ .blue 2) citadel ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let gCit1 := mustApply gCit0 ⟨0⟩ (.cast (gCit0.player ⟨0⟩).library.back!)
  let citadelBlocksFr := gCit1.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  -- (e) CR 601.2f cost increase (Thalia +{1}), cost reduction (Electromancer -{1}), and CR 118.9d Kicker + Entwine!
  let thalia : CardDef := fromOracle [
    "Thalia Tax Test", "{1}{W}", "Legendary Creature — Human Soldier", "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  let gTax0 := addToHand (addPermanent (withMana gHit ⟨0⟩ .blue 3) thalia ⟨1⟩ ⟨1⟩) frEagleVision ⟨0⟩
  let gTax1 := mustApply (mustApply (mustApply gTax0 ⟨0⟩
    (.cast (handCardNamed gTax0 ⟨0⟩ "Eagle Vision").id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTaxDone := Idle.settle (passBoth gTax1) 40
  let taxOk := (gTaxDone.player ⟨0⟩).manaPool.blue == 0 && (gTaxDone.player ⟨0⟩).hand.size == 3
  let elect : CardDef := fromOracle [
    "Electromancer Test", "{U}{R}", "Creature — Goblin Wizard", "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]
  let gRed0 := addToHand (addPermanent (withMana gHit ⟨0⟩ .blue 1) elect ⟨0⟩ ⟨0⟩) frEagleVision ⟨0⟩
  let gRed1 := mustApply (mustApply (mustApply gRed0 ⟨0⟩
    (.cast (handCardNamed gRed0 ⟨0⟩ "Eagle Vision").id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gRedDone := Idle.settle (passBoth gRed1) 40
  let redOk := (gRedDone.player ⟨0⟩).manaPool.blue == 0 && (gRedDone.player ⟨0⟩).hand.size == 3
  let kickFr : CardDef := fromOracle [
    "Kicked Freerunner", "{4}{U}", "Sorcery",
    "Kicker {1}",
    "Freerunning {1}{U}",
    "Draw a card. If this spell was kicked, draw two cards."
  ]
  let gK0 := addToHand (withMana gHit ⟨0⟩ .blue 3) kickFr ⟨0⟩
  let gK1 := mustApply (mustApply (mustApply (mustApply gK0 ⟨0⟩
    (.cast (handCardNamed gK0 ⟨0⟩ "Kicked Freerunner").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay
  let gKDone := Idle.settle (passBoth gK1) 40
  let kickOk := (gKDone.player ⟨0⟩).manaPool.blue == 0 && (gKDone.player ⟨0⟩).hand.size == 3
  -- (f) Adventure subface isolation: main creature's Freerunning does NOT leak onto its Adventure half;
  --     granted Freerunning on Instant spells DOES apply to the Adventure Instant!
  let advCard : CardDef := fromOracle [
    "Freerunning Adventurer", "{4}{B}", "Creature — Human Assassin", "3/3",
    "Freerunning {1}{B}",
    "//ADV//",
    "Quick Peek", "{2}{U}", "Instant — Adventure",
    "Draw a card."
  ]
  let gAdv0 := addToHand (withMana gHit ⟨0⟩ .blue 3) advCard ⟨0⟩
  let gAdvCast := mustApply gAdv0 ⟨0⟩ (.castAdventure (handCardNamed gAdv0 ⟨0⟩ "Freerunning Adventurer").id)
  let advNoLeak := gAdvCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  let instGrant : CardDef := fromOracle [
    "Instant Freerunner Grant", "{2}{U}", "Enchantment",
    "Instant spells you cast have freerunning {U}."
  ]
  let gAdvG0 := addToHand (addPermanent (withMana gHit ⟨0⟩ .blue 1) instGrant ⟨0⟩ ⟨0⟩) advCard ⟨0⟩
  let advGrantPrio := gAdvG0.hasGameStatePriorityAction ⟨0⟩
  let gAdvG1 := mustApply gAdvG0 ⟨0⟩ (.castAdventure (handCardNamed gAdvG0 ⟨0⟩ "Freerunning Adventurer").id)
  let advGrantOffered := gAdvG1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gAdvGDone := Idle.settle (passBoth (mustApply (mustApply gAdvG1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let advGrantOk := advNoLeak && advGrantPrio && advGrantOffered &&
    (gAdvGDone.player ⟨0⟩).manaPool.blue == 0 && (gAdvGDone.player ⟨0⟩).hand.size == 1
  -- (g) CR 118.6a: No-mana-cost Suspend card with Freerunning (or granted Freerunning) cannot be
  --     cast before qualifying combat damage, CAN be cast via Freerunning after combat damage,
  --     and cannot decline Freerunning (CR 118.6)!
  let noCostFr : CardDef := fromOracle [
    "Suspended Blade", "", "Sorcery",
    "Suspend 3—{U}",
    "Freerunning {U}",
    "Draw two cards."
  ]
  let gNcBefore := addToHand (withMana g0 ⟨0⟩ .blue 3) noCostFr ⟨0⟩
  let ncBlockedBefore := frIsErr (gNcBefore.apply ⟨0⟩ (.cast (handCardNamed gNcBefore ⟨0⟩ "Suspended Blade").id))
  let gNc0 := addToHand (withMana gHit ⟨0⟩ .blue 1) noCostFr ⟨0⟩
  let gNc1 := mustApply gNc0 ⟨0⟩ (.cast (handCardNamed gNc0 ⟨0⟩ "Suspended Blade").id)
  let ncDeclineBlocked := frIsErr (gNc1.apply ⟨0⟩ (.announceAlternativeCast false))
  let gNcDone := Idle.settle (passBoth (mustApply (mustApply gNc1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let noManaCostOk := ncBlockedBefore && ncDeclineBlocked &&
    (gNcDone.player ⟨0⟩).manaPool.blue == 0 && (gNcDone.player ⟨0⟩).hand.size == 2
  exCleanOk && freeBlocksFr && gyCleanOk && fbBlocksFr && libCleanOk && citadelBlocksFr &&
    taxOk && redOk && kickOk && advGrantOk && noManaCostOk

/-! ### Section 7: Layers 1a/3/6, `Max speed —`, Reversal, 3-Player FFA, 2HG, & `replayEvents` -/

#guard
  let g0 := addPermanent frMain frBasicAssassin ⟨0⟩ ⟨0⟩
  let gHit := frDealUnblockedCombat g0 ⟨0⟩ ⟨1⟩ #[(namedPermanent g0 "Hidden Blade Scout").id]
  -- (a) Layer 6 `cantHaveKeywords` removes Freerunning on battlefield; `"with freerunning"` / `"without freerunning"` predicates!
  let gPred := addPermanent (addPermanent gHit frBrotherhoodAmbushers ⟨0⟩ ⟨0⟩) frBear ⟨0⟩ ⟨0⟩
  let gCant := gPred.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.freerunning {}]) .untilEndOfTurn)
  let cantHaveOk :=
    gPred.hasFreerunning (namedPermanent gPred "Brotherhood Ambushers") &&
    !gCant.hasFreerunning (namedPermanent gCant "Brotherhood Ambushers")
  let withFr := EvalExpr.evalObjectPred gPred { controller := ⟨0⟩ } (.live (namedPermanent gPred "Brotherhood Ambushers"))
    (.hasKeyword (.param .freerunning))
  let withoutFr := !EvalExpr.evalObjectPred gPred { controller := ⟨0⟩ } (.live (namedPermanent gPred "Plain Bear"))
    (.hasKeyword (.param .freerunning))
  -- (b) `Max speed —` (CR 702.178b) grants Freerunning in hand/stack ONLY when speed is 4!
  let maxSpeedFr : CardDef := fromOracle [
    "Max Speed Racer", "{4}{U}", "Sorcery",
    "Max speed — Freerunning {U}",
    "Draw two cards."
  ]
  let gMsLow := addToHand (withMana gHit ⟨0⟩ .blue 5) maxSpeedFr ⟨0⟩
  let gMsLowCast := mustApply gMsLow ⟨0⟩ (.cast (handCardNamed gMsLow ⟨0⟩ "Max Speed Racer").id)
  let msLowBlocked := gMsLowCast.pending != .chooseAlternativeCast ⟨0⟩ .freerunning
  let gMs4 := frWithSpeed gHit ⟨0⟩ 4
  let gMsHigh := addToHand (withMana gMs4 ⟨0⟩ .blue 1) maxSpeedFr ⟨0⟩
  let gMsHigh1 := mustApply gMsHigh ⟨0⟩ (.cast (handCardNamed gMsHigh ⟨0⟩ "Max Speed Racer").id)
  let msHighOffered := gMsHigh1.pending == .chooseAlternativeCast ⟨0⟩ .freerunning
  let gMsDone := Idle.settle (passBoth (mustApply (mustApply gMsHigh1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let maxSpeedOk := msLowBlocked && msHighOffered && (gMsDone.player ⟨0⟩).hand.size == 2
  -- (c) Layer 3 text change on *Ezio* (`Assassin → Goblin`): Ezio now grants Freerunning to Goblin spells
  --     (not Assassins!), while Freerunning itself STILL checks Assassin/commander combat damage (CR 612.2)!
  let gTc0 := addPermanent gHit frEzioAuditore ⟨0⟩ ⟨0⟩
  let ezId := (namedPermanent gTc0 "Ezio Freerunning Pattern").id
  let gTc1 := gTc0.createEffect
    (.layered (.objects #[ezId]) (.text (.replaceCreatureType .assassin .goblin)) .untilEndOfTurn)
  let goblinCard : CardDef := fromOracle ["Test Goblin", "{4}{R}", "Creature — Goblin", "3/3"]
  let gTc2 := addToHand (withMana gTc1 ⟨0⟩ .black 2) goblinCard ⟨0⟩
  let gTc3 := mustApply gTc2 ⟨0⟩ (.cast (handCardNamed gTc2 ⟨0⟩ "Test Goblin").id)
  let gTc4 := mustApply (mustApply gTc3 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTcDone := Idle.settle (passBoth gTc4) 40
  let layer3EzioOk := gTc3.pending == .chooseAlternativeCast ⟨0⟩ .freerunning && onBattlefield gTcDone "Test Goblin"
  -- (d) CR 734.1 illegal-cast reversal when choosing Freerunning `{1}{U}` with only `{U}` available.
  let gRev0 := addToHand (withMana gHit ⟨0⟩ .blue 1) frEagleVision ⟨0⟩
  let gRev1 := mustApply gRev0 ⟨0⟩ (.cast (handCardNamed gRev0 ⟨0⟩ "Eagle Vision").id)
  let gRev2 := mustApply gRev1 ⟨0⟩ (.announceAlternativeCast true)
  let gRev3 := mustApply gRev2 ⟨0⟩ .pay
  let reversalOk :=
    gRev3.pending == .none && gRev3.stack.isEmpty &&
    frInHand gRev3 ⟨0⟩ "Eagle Vision" && (gRev3.player ⟨0⟩).manaPool.blue == 1
  -- (e) 3-player FFA (CR 800.4a / 800.4i):
  --     1. P0's Assassin deals lethal combat damage to P1 -> P1 loses and leaves the game ->
  --        P0 STILL has `freerunningConditionMet == true` and casts *Eagle Vision* for `{1}{U}`!
  let g3pBase := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3pBase.activePlayer
  let others := g3pBase.apnapOrder.filter (· != p0)
  let p1 := others[0]!
  let p2 := others[1]!
  let g3p0 := addPermanent g3pBase frBasicAssassin p0 p0
  let g3p1 := g3p0.loseLife p1 ((g3p0.player p1).life.toNat - 2)
  let g3pHit := frDealUnblockedCombat g3p1 p0 p1 #[(namedPermanent g3p1 "Hidden Blade Scout").id]
  let p1Dead := (g3pHit.findPlayer? p1).any (·.leftTheGame)
  let p0MetAfterKill := g3pHit.freerunningConditionMet p0 && !g3pHit.freerunningConditionMet p2
  let g3p2 := addToHand (withMana g3pHit p0 .blue 2) frEagleVision p0
  let g3p3 := mustApply (mustApply (mustApply g3p2 p0
    (.cast (handCardNamed g3p2 p0 "Eagle Vision").id)) p0 (.announceAlternativeCast true)) p0 .pay
  let g3pDone := Idle.settle (mustApply (mustApply g3p3 p0 .pass) p2 .pass) 40
  let ffaKillOk := p1Dead && p0MetAfterKill && (g3pDone.player p0).manaPool.blue == 0
  --     2. Mid-`.freerunningCost` departure clears pending cleanly (CR 800.4a).
  let g3pEz := addToHand (addPermanent (withMana g3pHit p0 .black 2) frEzioAuditore p0 p0) frAchillesDavenport p0
  let g3pOpt := mustApply (mustApply g3pEz p0
    (.cast (handCardNamed g3pEz p0 "Achilles Davenport").id)) p0 (.announceAlternativeCast true)
  let g3pConc := mustApply g3pOpt p0 .concede
  let ffaLeaveOk :=
    (match g3pOpt.pending with | .resolutionChoice q (.chooseOption (.freerunningCost _)) => q == p0 | _ => false) &&
    g3pConc.pending == .none
  -- (f) Two-Headed Giant (CR 810.5 / 102.3): Head 0's Assassin deals combat damage ->
  --     Head 0 has `freerunningConditionMet == true`, teammate Head 1 has `freerunningConditionMet == false`!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let oppH := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && !g2h0.areTeammates h0 pl.id).get!.id
  let g2h1 := addPermanent g2h0 frBasicAssassin h0 h0
  let g2hHit := frDealUnblockedCombat g2h1 h0 oppH #[(namedPermanent g2h1 "Hidden Blade Scout").id]
  let twoHgOk := g2hHit.freerunningConditionMet h0 && !g2hHit.freerunningConditionMet mate &&
    !g2hHit.freerunningConditionMet oppH
  -- (g) `Game.replayEvents` determinism across combat damage + Freerunning cast + resolution!
  let gRep0 := addToHand (withMana gHit ⟨0⟩ .red 5) frMonasteryRaid ⟨0⟩
  let gRep1 := mustApply (mustApply (mustApply (mustApply gRep0 ⟨0⟩
    (.cast (handCardNamed gRep0 ⟨0⟩ "Monastery Raid").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay
  let gRepDone := Idle.settle (passBoth gRep1) 40
  let replayed := g0.replayEvents (gRepDone.events.extract g0.events.size gRepDone.events.size)
  let replayOk :=
    replayed.freerunningConditionMet ⟨0⟩ &&
    (replayed.zoneObjects .exile).size == (gRepDone.zoneObjects .exile).size &&
    (replayed.player ⟨0⟩).manaPool.red == (gRepDone.player ⟨0⟩).manaPool.red &&
    replayed.events.size == gRepDone.events.size
  cantHaveOk && withFr && withoutFr && maxSpeedOk && layer3EzioOk && reversalOk &&
    ffaKillOk && ffaLeaveOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Freerunning
end
