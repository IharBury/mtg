import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
