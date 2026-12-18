import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Amplify (CR 702.38)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.38** (**CR 702.38a–b**) and related rules interactions:

1. **Parser, AST, `CountedKeyword.amplify`, `HasTextChange`, Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - All 9 official Gatherer Amplify cards verified verbatim (including reminder-text
     stripping and canonical `renderFullOracle` structural `BEq CardDef` round-trips):
     *Aven Warhawk*, *Canopy Crawler*, *Daru Stinger*, *Embalmed Brawler*,
     *Feral Throwback*, *Ghastly Remains*, *Glowering Rogon*, *Kilnmouth Dragon*,
     and *Zombie Brute*
   - `CountedKeyword.amplify`, `ParamKeywordTag.counted .amplify`, `Keyword.amplify`,
     `KeywordAbility.{isAmplify,hasAmplify,amplifyValues,isCumulative,expand,matchesTag,
     isStackTransferableEtbKeyword}`, Layer-3 `HasTextChange` identity (CR 612.2 / 613.1c),
     CR 122.1b non-keyword-counter guard, negative parse guards (`"Amplify"`, `"Amplify three"`,
     `"Amplify X"`, `"Amplify -1"`), and synthetic `Amplify 0`, duplicate/mixed multi-instance,
     noncreature, DFC, Morph, static/Equipment/Aura/Emblem/`Max speed —`/`Solved —`/`∞ —`/
     Backup/stack-grant/keyword-predicate (`with` / `without amplify`)/`loseKeywords`/
     `cantHaveKeywords` round-trips
2. **Core CR 702.38a Semantics & Official Gatherer Card Replays**:
   - *Kilnmouth Dragon* (`Amplify 3`): 0 Dragons in hand (no prompt, 0 counters, 0 `revealed`
     events), 2 Dragons in hand declining (0 counters, 0 `revealed` events), revealing 1 (+3
     counters, 1 `revealed` event with `#[d1]`, card remains in hand), revealing both (+6
     counters, 1 batched `revealed` event with `#[d1, d2]`, auto-finishes after last eligible
     card), and `{T}` activated ability dealing damage equal to current `+1/+1` counters
   - *Aven Warhawk* (`Creature — Bird Soldier`, `Amplify 1`): matches Bird cards, Soldier cards,
     and dual-type Bird Soldier cards (each card revealed counts once, not once per shared type),
     while excluding non-matching Beast / Instant / Land cards
   - *Ghastly Remains* (`0/0`, `Amplify 1`): revealing 0 Zombies causes immediate CR 704.5f
     0-toughness SBA death; revealing 1 Zombie keeps it alive as 1/1; upkeep graveyard-return
     ability returns it to hand and re-casting replays Amplify
   - *Canopy Crawler* (official Gatherer ruling 2004-10-04): `+1/+1` counter count is checked
     when its `{T}` ability resolves (mid-stack counter addition increases the pump)
   - *Daru Stinger*, *Embalmed Brawler*, *Feral Throwback*, *Glowering Rogon*, *Zombie Brute*
   - Ergonomic `Action.choosePermanents #[cid]` / `Action.decline` alongside explicit
     `Action.chooseReplacement`, plus rejection of illegal reveal choices
   - Replacement timing: no stack trigger / cannot be *Stifle*d, *Counterspell* prevents Amplify,
     CR 122.6 counter-placement trigger reaction & post-Amplify ETB P/T visibility, and
     `Amplify 0` emitting `GameEvent.revealed` with 0 counters (no `"one or more"` replacement)
3. **CR 702.38a Creature-Type Sharing & Hand-Card Edge Cases**:
   - Changeling creature card in hand (CR 702.73a) and Kindred non-creature card in hand
     (CR 205.3m / 308.2 — CR 702.38a checks `"cards from your hand"`, not only creature cards)
   - Non-creature non-Kindred cards in hand never match (even when entering permanent has Changeling)
   - Typeless creature (`0` creature types) and noncreature artifact with Amplify match nothing in
     hand (not even Changeling cards, CR 205.3d)
   - DFC in hand uses front face only (CR 712.6a); Adventurer card in hand uses main face (CR 716.4)
   - Layer-4 hand/battlefield grants (*Maskwood Nexus* / *Leyline of Transformation*, verifying
     CR 614.12 self-static applies to the entering permanent while a co-entering *Maskwood Nexus*
     does not apply before entry), CR 400.7a / 614.12 Layer-3 *Artificial Evolution*
     (`Dragon → Goblin`) and Layer-4 type changes on the entering stack spell, and
     `"As this creature enters, choose a creature type"` preceding Amplify
4. **CR 702.38a Third Sentence — Self-Exclusion & Simultaneous Entry Exclusion**:
   - Direct hand-to-battlefield single entry (`putOntoBattlefield`): entering card cannot reveal
     itself even while still in hand pre-commit, while another matching card in hand is eligible
   - Simultaneous hand-to-battlefield batch entry (`enterBattlefieldBatch` and `"Put all creature
     cards in your hand onto the battlefield"` via `execMoveLoopStep`): neither co-entering
     card can reveal itself or the other co-entering card, while a third matching card staying in
     hand remains eligible
5. **Non-Cast Entries, CR 702.38b Cumulative Multi-Instance Amplify, & CR 400.7a–b Stack Grants**:
   - Graveyard reanimation, blink (CR 400.7 fresh choice), Flash on opponent's turn, token copy
     (`Tokens.createOneToken`), and conjured permanent (`Tokens.conjureCards`)
   - CR 702.38b duplicate (`Amplify 1` + `Amplify 1`) and mixed (`Amplify 2` + `Amplify 3`):
     each instance works separately — the same hand card may be revealed for both instances
     (emitting two separate `GameEvent.revealed` batches and summing counters), or subsets may
     differ / one instance may be declined independently
   - CR 400.7a–b / 611.3d stack-spell grants (triggered indefinite, static source-scoped with
     source removal & no self-grant, one-shot next-spell, and CR 613.7a–b timestamps vs. *Dress Down*)
6. **CR 614.12 / CR 616.1 Interactions, Layers 1a/3/6, Morph, DFC, Phasing, Multiplayer,
   `Agent.choose`, & `Game.replayEvents`**:
   - CR 616.1b control change (`entersUnderControl` checks the entering controller's hand)
   - CR 616.1c *Clone* (copying *Kilnmouth Dragon* gains Amplify 3 + Dragon; *Clone* with
     stack-granted Amplify copying *Grizzly Bears* keeps stack-granted Amplify with Bear type)
   - CR 616.1d transforming DFCs (CR 712.11a / 712.6d / 712.15)
   - CR 616.1e commutation with enters-tapped, Bloodthirst, and Unleash
   - CR 616.1g *Doubling Season*, *Hardened Scales* (single application across dual Amplify,
     zero on 0 reveals / `Amplify 0`, non-commuting interactive choice emitting one reveal batch
     on final commit), *Solemnity* (CR 101.2 — still allows revealing while placing 0 counters),
     and CR 704.5q `-1 / -1` counter annihilation
   - CR 614.12 *Dress Down* / `loseKeywords` / `cantHaveKeywords` lookahead, Layer-6 predicates
     (`with` / `without amplify`), `Max speed —` (CR 702.178a–b), Morph face-down masking
     (CR 708.2a), and phasing out/in (CR 702.26b,d)
   - 3-player FFA (incl. CR 800.4a departure mid-Amplify prompt), Two-Headed Giant per-head hand
     isolation (CR 810.5), `Agent.choose`, and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Amplify

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ampMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ampEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def ampRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def ampIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def ampPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def ampResolveToReplacement (g : Game) : Game :=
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

private def ampCastStart (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := ampPassTo g p
  let g1 := addToHand (ampEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  mustApply (mustApply g1 p (.cast cid)) p .pay

private def ampCastToReplacement (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  ampResolveToReplacement (ampCastStart g p card)

private def ampCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  Idle.settle (ampCastStart g p card) 50

private def ampPickReveal (g : Game) (p : PlayerId) (cardId : ObjectId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c =>
        match c.kind with | .amplifyReveal _ cid => cid == cardId | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def ampPickDone (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .amplifyDone _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def ampRevealChoices (g : Game) : Array ObjectId :=
  match g.pending with
  | .chooseReplacement _ choices =>
    choices.filterMap fun c =>
      match c.kind with | .amplifyReveal _ cid => some cid | _ => none
  | _ => #[]

private def ampRevealEventsSince (g : Game) (startIdx : Nat) : Array (PlayerId × Array ObjectId) :=
  (g.events.extract startIdx g.events.size).filterMap fun ev =>
    match ev with
    | .rules _ (.player (.revealed p ids)) _ _ => some (p, ids)
    | _ => none

private def ampFirstRevealIdxSince (g : Game) (startIdx : Nat) : Option Nat :=
  let slice := g.events.extract startIdx g.events.size
  slice.findIdx? fun ev =>
    match ev with
    | .rules _ (.player (.revealed _ _)) _ _ => true
    | _ => false

private def ampFirstEnterIdxSince (g : Game) (startIdx : Nat) (cardName : String) : Option Nat :=
  let slice := g.events.extract startIdx g.events.size
  slice.findIdx? fun ev =>
    match ev with
    | .rules _ (.zone (.moved (after := afterObj) (toZone := .battlefield) ..)) _ _ =>
      afterObj.name == cardName
    | .rules _ (.zone (.created obj _)) _ _ =>
      obj.name == cardName
    | _ => false

private def ampRevealBeforeEntry (g : Game) (startIdx : Nat) (cardName : String) : Bool :=
  match ampFirstRevealIdxSince g startIdx, ampFirstEnterIdxSince g startIdx cardName with
  | some rIdx, some eIdx => rIdx < eIdx
  | _, _ => false

private def ampNextStepOf (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) (leftTurn : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if leftTurn && g.activePlayer == p && g.step == targetStep then g
      else
        let left' := leftTurn || g.activePlayer != p || g.step != targetStep
        match g.pending with
        | .none => go (mustApply g g.priority .pass) left' n
        | _ => go (applyIdle g) left' n
  go g false 120

private def ampWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

/-! ### Official Gatherer Amplify Card Fixtures (All 9 Official Cards) -/

private def ampAvenWarhawk : CardDef := parseOracleCard!
  "Aven Warhawk\n{4}{W}\nCreature — Bird Soldier\n2/2\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Bird and/or Soldier card you reveal in your hand.)\nFlying"

private def ampCanopyCrawler : CardDef := parseOracleCard!
  "Canopy Crawler\n{3}{G}\nCreature — Beast\n2/2\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Beast card you reveal in your hand.)\n{T}: Target creature gets +1/+1 until end of turn for each +1/+1 counter on this creature."

private def ampDaruStinger : CardDef := parseOracleCard!
  "Daru Stinger\n{3}{W}\nCreature — Soldier\n1/1\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Soldier card you reveal in your hand.)\n{T}: This creature deals damage equal to the number of +1/+1 counters on it to target attacking or blocking creature."

private def ampEmbalmedBrawler : CardDef := parseOracleCard!
  "Embalmed Brawler\n{2}{B}\nCreature — Zombie\n2/2\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Zombie card you reveal in your hand.)\nWhenever this creature attacks or blocks, you lose 1 life for each +1/+1 counter on it."

private def ampFeralThrowback : CardDef := parseOracleCard!
  "Feral Throwback\n{4}{G}{G}\nCreature — Beast\n3/3\nAmplify 2 (As this creature enters, put two +1/+1 counters on it for each Beast card you reveal in your hand.)\nProvoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)"

private def ampGhastlyRemains : CardDef := parseOracleCard!
  "Ghastly Remains\n{B}{B}{B}\nCreature — Zombie\n0/0\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Zombie card you reveal in your hand.)\nAt the beginning of your upkeep, if this card is in your graveyard, you may pay {B}{B}{B}. If you do, return it to your hand."

private def ampGloweringRogon : CardDef := parseOracleCard!
  "Glowering Rogon\n{5}{G}\nCreature — Beast\n4/4\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Beast card you reveal in your hand.)"

private def ampKilnmouthDragon : CardDef := parseOracleCard!
  "Kilnmouth Dragon\n{5}{R}{R}\nCreature — Dragon\n5/5\nAmplify 3 (As this creature enters, put three +1/+1 counters on it for each Dragon card you reveal in your hand.)\nFlying\n{T}: This creature deals damage equal to the number of +1/+1 counters on it to any target."

private def ampZombieBrute : CardDef := parseOracleCard!
  "Zombie Brute\n{6}{B}\nCreature — Zombie\n5/4\nAmplify 1 (As this creature enters, put a +1/+1 counter on it for each Zombie card you reveal in your hand.)\nTrample"

private def officialAmplifyCards : Array CardDef := #[
  ampAvenWarhawk, ampCanopyCrawler, ampDaruStinger, ampEmbalmedBrawler,
  ampFeralThrowback, ampGhastlyRemains, ampGloweringRogon, ampKilnmouthDragon,
  ampZombieBrute
]

/-! ### Synthetic Supporting Fixtures -/

private def ampDragonA : CardDef := parseOracleCard!
  "Dragon Hatchling A\n{1}{R}\nCreature — Dragon\n2/2"

private def ampDragonB : CardDef := parseOracleCard!
  "Dragon Hatchling B\n{2}{R}\nCreature — Dragon\n3/3"

private def ampDragonC : CardDef := parseOracleCard!
  "Dragon Hatchling C\n{3}{R}\nCreature — Dragon\n4/4"

private def ampBirdCard : CardDef := parseOracleCard!
  "Storm Crow Test\n{1}{U}\nCreature — Bird\n1/2\nFlying"

private def ampSoldierCard : CardDef := parseOracleCard!
  "Foot Soldier Test\n{W}\nCreature — Human Soldier\n1/1"

private def ampBirdSoldierCard : CardDef := parseOracleCard!
  "Aven Squire Test\n{1}{W}\nCreature — Bird Soldier\n1/1\nFlying"

private def ampBeastCard : CardDef := parseOracleCard!
  "Baloth Test\n{3}{G}\nCreature — Beast\n4/4"

private def ampZombieCard : CardDef := parseOracleCard!
  "Walking Corpse Test\n{1}{B}\nCreature — Zombie\n2/2"

private def ampGoblinCard : CardDef := parseOracleCard!
  "Goblin Piker Test\n{1}{R}\nCreature — Goblin Warrior\n2/1"

private def ampBearCard : CardDef := parseOracleCard!
  "Grizzly Bears Test\n{1}{G}\nCreature — Bear\n2/2"

private def ampChangelingCard : CardDef := parseOracleCard!
  "Changeling Automaton Test\n{1}\nArtifact Creature — Shapeshifter\n1/1\nChangeling"

private def ampKindredChangeling : CardDef := parseOracleCard!
  "Crib Swap Test\n{2}{W}\nKindred Instant — Shapeshifter\nChangeling\nExile target creature."

private def ampKindredDragon : CardDef := parseOracleCard!
  "Dragon Roar Test\n{R}\nKindred Sorcery — Dragon\nDraw a card."

private def ampTypelessAmplify : CardDef := parseOracleCard!
  "Nameless Amplifier\n{2}\nCreature\n2/2\nAmplify 2"

private def ampArtifactAmplify : CardDef := parseOracleCard!
  "Amplifying Relic\n{2}\nArtifact\nAmplify 2"

private def ampAmplifyZero : CardDef := parseOracleCard!
  "Zero Dragon\n{2}{R}\nCreature — Dragon\n2/2\nAmplify 0"

private def ampDupAmplify : CardDef := parseOracleCard!
  "Twin Amplify Dragon\n{3}{R}\nCreature — Dragon\n2/2\nAmplify 1\nAmplify 1"

private def ampMixedAmplify : CardDef := parseOracleCard!
  "Mixed Amplify Dragon\n{3}{R}\nCreature — Dragon\n2/2\nAmplify 2\nAmplify 3"

private def ampFlashDragon : CardDef := parseOracleCard!
  "Flash Amplify Dragon\n{3}{R}\nCreature — Dragon\n2/2\nFlash\nAmplify 2"

private def ampStaticGrant : CardDef := parseOracleCard!
  "Amplify Banner\n{2}{R}\nEnchantment\nCreatures you control have amplify 1."

private def ampStaticSpellGrant : CardDef := parseOracleCard!
  "Amplify Archon\n{3}{R}\nEnchantment\nCreature spells you cast have amplify 2."

private def ampStaticSpellSelfGrant : CardDef := parseOracleCard!
  "Self Spell Grant Dragon\n{3}{R}\nCreature — Dragon\n2/2\nCreature spells you cast have amplify 2."

private def ampTriggeredSpellGrant : CardDef := parseOracleCard!
  "Amplify Mentor\n{2}{R}\nEnchantment\nWhenever you cast a creature spell, it gains amplify 2."

private def ampNextSpellGrant : CardDef := parseOracleCard!
  "Next Amplify Pulse\n{R}\nSorcery\nThe next creature spell you cast this turn has amplify 2."

private def ampEquipGrant : CardDef := parseOracleCard!
  "Amplify Sword\n{2}\nArtifact — Equipment\nEquipped creature has amplify 1.\nEquip {1}"

private def ampAuraGrant : CardDef := parseOracleCard!
  "Amplify Aura\n{1}{R}\nEnchantment — Aura\nEnchant creature\nEnchanted creature has amplify 1."

private def ampEmblemGrant : CardDef := parseOracleCard!
  "Amplify Emblem Maker\n{2}{R}\nSorcery\nYou get an emblem with \"Creatures you control have amplify 1.\""

private def ampMaxSpeedCard : CardDef := parseOracleCard!
  "Speedy Dragon\n{2}{R}\nCreature — Dragon\n2/2\nStart your engines!\nMax speed — Amplify 2"

private def ampSolvedCard : CardDef := parseOracleCard!
  "Case of the Amplified\n{1}{R}\nEnchantment — Case\nTo solve — You control a creature.\nSolved — Creatures you control have amplify 1."

private def ampInfinityCard : CardDef := parseOracleCard!
  "Infinite Amplifier\n{2}{R}\nCreature — Dragon\n2/2\n∞ — Amplify 1"

private def ampBackupCard : CardDef := parseOracleCard!
  "Backup Amplifier\n{2}{R}\nCreature — Dragon\n2/2\nBackup 1\nAmplify 1"

private def ampWithPred : CardDef := parseOracleCard!
  "Amplify Watcher\n{2}{W}\nEnchantment\nCreatures you control with amplify get +1/+1."

private def ampWithoutPred : CardDef := parseOracleCard!
  "Non-Amplify Watcher\n{2}{W}\nEnchantment\nCreatures you control without amplify get +1/+1."

private def ampLoseAmplify : CardDef := parseOracleCard!
  "Suppress Amplify\n{1}{U}\nEnchantment\nCreatures lose amplify 3."

private def ampCantHaveAmplify : CardDef := parseOracleCard!
  "Forbid Amplify\n{1}{U}\nEnchantment\nCreatures can't have amplify 3."

private def ampDressDown : CardDef := parseOracleCard!
  "Dress Down Test\n{1}{U}\nEnchantment\nCreatures lose all abilities."

private def ampHardenedScales : CardDef := parseOracleCard!
  "Hardened Scales Test\n{G}\nEnchantment\nIf one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."

private def ampDoublingSeason : CardDef := parseOracleCard!
  "Doubling Season Test\n{4}{G}\nEnchantment\nIf an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."

private def ampSolemnity : CardDef := parseOracleCard!
  "Solemnity Test\n{2}{W}\nEnchantment\nCreatures can't have counters put on them."

private def ampRootMaze : CardDef := parseOracleCard!
  "Root Maze Test\n{G}\nEnchantment\nArtifacts and lands enter tapped."

private def ampCreaturesEnterTapped : CardDef := parseOracleCard!
  "Imposing Test\n{1}{W}\nEnchantment\nCreatures enter tapped."

private def ampMaskwoodNexus : CardDef := parseOracleCard!
  "Maskwood Nexus Test\n{4}\nArtifact\nCreatures you control are every creature type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."

private def ampSelfMaskwoodAmplify : CardDef := parseOracleCard!
  "Self Nexus Amplifier\n{4}\nCreature — Goblin\n2/2\nAmplify 1\nCreatures you control are every creature type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."

private def ampLeylineTrans : CardDef := parseOracleCard!
  "Leyline of Transformation Test\n{2}{U}{U}\nEnchantment\nAs this enchantment enters, choose a creature type.\nCreatures you control are the chosen type in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."

private def ampChooseTypeAmplify : CardDef := parseOracleCard!
  "Mimic Amplifier\n{2}\nArtifact Creature — Shapeshifter\n2/1\nAs this creature enters, choose a creature type.\nThis creature is the chosen type in addition to its other types.\nAmplify 2"

private def ampClone : CardDef := parseOracleCard!
  "Clone Test\n{3}{U}\nCreature — Shapeshifter\n0/0\nYou may have this creature enter as a copy of any creature on the battlefield."

private def ampCounterWatcher : CardDef := parseOracleCard!
  "Counter Watcher\n{1}{G}\nEnchantment\nWhenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."

private def ampFerociousWatcher : CardDef := parseOracleCard!
  "Ferocious Watcher\n{2}{G}\nEnchantment\nWhenever a creature you control with power 4 or greater enters, draw a card."

private def ampStifle : CardDef := parseOracleCard!
  "Stifle Test\n{U}\nInstant\nCounter target activated or triggered ability."

private def ampCounterspell : CardDef := parseOracleCard!
  "Counterspell Test\n{U}{U}\nInstant\nCounter target spell."

private def ampReanimate : CardDef := parseOracleCard!
  "Reanimate Test\n{1}{B}\nSorcery\nReturn target creature card from your graveyard to the battlefield."

private def ampBlink : CardDef := parseOracleCard!
  "Blink Test\n{W}\nInstant\nExile target creature you control, then return that card to the battlefield under its owner's control."

private def ampPutAllFromHand : CardDef := parseOracleCard!
  "Hand Flood Test\n{3}{G}\nSorcery\nPut all creature cards in your hand onto the battlefield."

private def ampBloodthirstAmplify : CardDef := parseOracleCard!
  "Bloodthirsty Amplifier\n{2}{R}\nCreature — Dragon\n2/2\nBloodthirst 2\nAmplify 1"

private def ampUnleashAmplify : CardDef := parseOracleCard!
  "Unleashed Amplifier\n{2}{R}\nCreature — Dragon\n2/2\nUnleash\nAmplify 1"

private def ampMorphDragon : CardDef := parseOracleCard!
  "Morph Amplify Dragon\n{4}{R}\nCreature — Dragon\n3/3\nAmplify 2\nMorph {3}{R}"

private def ampBolt : CardDef := parseOracleCard!
  "Bolt Test\n{R}\nInstant\nThis spell deals 3 damage to any target."

private def ampMinusCounters : CardDef := parseOracleCard!
  "Blight Test\n{B}\nInstant\nPut two -1/-1 counters on target creature."

private def ampDfcHandBackDragon : CardDef :=
  let front := parseOracleCard! "Human Front\n{1}{W}\nCreature — Human\n2/2"
  let back := parseOracleCard! "Dragon Back\nCreature — Dragon\n4/4"
  { front with otherFace := some back }

private def ampDfcHandFrontDragon : CardDef :=
  let front := parseOracleCard! "Dragon Front\n{2}{R}\nCreature — Dragon\n3/3"
  let back := parseOracleCard! "Artifact Back\nArtifact"
  { front with otherFace := some back }

private def ampDfcBackAmplify : CardDef :=
  let front := parseOracleCard! "Quiet Egg\n{1}{R}\nCreature — Egg\n0/2"
  let back := parseOracleCard! "Awakened Dragon\nCreature — Dragon\n3/3\nAmplify 2"
  { front with otherFace := some back }

private def ampDfcFrontAmplify : CardDef :=
  let front := parseOracleCard! "Fierce Dragon\n{2}{R}\nCreature — Dragon\n2/2\nAmplify 2"
  let back := parseOracleCard! "Sleeping Statue\nArtifact"
  { front with otherFace := some back }

private def ampAdventureDragon : CardDef := parseOracleCard!
  "Adventure Dragon\n{3}{R}\nCreature — Dragon\n3/3\n//ADV//\nFire Breath\n{R}\nInstant — Adventure\nDraw a card."

/-! ### 1. Parser, AST, `HasTextChange`, Negative Parse Guards, & Canonical Round-Trips -/

private def testParserAstAndRoundtrips : Bool :=
  let astOk :=
    CountedKeyword.amplify.oracleName == "amplify" &&
    CountedKeyword.ofOracle? "amplify" == some .amplify &&
    CountedKeyword.all.contains .amplify &&
    CountedKeyword.amplify.isCumulative &&
    Keyword.amplify 3 == .counted .amplify 3 &&
    (Keyword.amplify 3).isCumulative &&
    KeywordAbility.isAmplify (Keyword.amplify 0) &&
    KeywordAbility.isAmplify (Keyword.amplify 3) &&
    !KeywordAbility.isAmplify Keyword.flying &&
    KeywordAbility.isStackTransferableEtbKeyword (Keyword.amplify 2) &&
    (Keyword.amplify 2).matchesTag (.param (.counted .amplify)) &&
    KeywordTag.ofOracle? "amplify" == some (.param (.counted .amplify)) &&
    KeywordTag.ofOracle? "Amplify" == some (.param (.counted .amplify)) &&
    KeywordAbility.expand (Keyword.amplify 2) == ExpandedKeyword.empty &&
    KeywordAbility.merge #[Keyword.amplify 1] #[Keyword.amplify 2] ==
      #[Keyword.amplify 1, Keyword.amplify 2] &&
    KeywordAbility.merge #[Keyword.amplify 1] #[Keyword.amplify 1] ==
      #[Keyword.amplify 1, Keyword.amplify 1] &&
    KeywordAbility.hasAmplify #[Keyword.flying, Keyword.amplify 0] &&
    KeywordAbility.amplifyValues #[Keyword.flying, Keyword.amplify 0, Keyword.amplify 3] == #[0, 3] &&
    CounterKind.all.all (fun k => k.grantedKeyword? != some (Keyword.amplify 1)) &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .dragon .goblin, .replaceColorWord .red .blue]
      (Keyword.amplify 3) == Keyword.amplify 3
  let negParseOk :=
    Parser.parseKeywordAbility "Amplify" == none &&
    Parser.parseKeywordAbility "Amplify three" == none &&
    Parser.parseKeywordAbility "Amplify X" == none &&
    Parser.parseKeywordAbility "Amplify -1" == none &&
    Parser.parseKeywordAbility "Amplify 0" == some (Keyword.amplify 0) &&
    Parser.parseKeywordAbility "Amplify 3" == some (Keyword.amplify 3)
  let officialKwsOk :=
    ampAvenWarhawk.keywords == #[Keyword.amplify 1, Keyword.flying] &&
    ampCanopyCrawler.keywords == #[Keyword.amplify 1] &&
    ampDaruStinger.keywords == #[Keyword.amplify 1] &&
    ampEmbalmedBrawler.keywords == #[Keyword.amplify 1] &&
    ampFeralThrowback.keywords == #[Keyword.amplify 2, Keyword.provoke] &&
    ampGhastlyRemains.keywords == #[Keyword.amplify 1] &&
    ampGloweringRogon.keywords == #[Keyword.amplify 1] &&
    ampKilnmouthDragon.keywords == #[Keyword.amplify 3, Keyword.flying] &&
    ampZombieBrute.keywords == #[Keyword.amplify 1, Keyword.trample]
  let officialRoundtrips := officialAmplifyCards.all ampRoundtripOk
  let synthCards : Array CardDef := #[
    ampTypelessAmplify, ampArtifactAmplify, ampAmplifyZero, ampDupAmplify,
    ampMixedAmplify, ampFlashDragon, ampStaticGrant, ampStaticSpellGrant,
    ampTriggeredSpellGrant, ampNextSpellGrant, ampEquipGrant, ampAuraGrant,
    ampEmblemGrant, ampMaxSpeedCard, ampSolvedCard, ampInfinityCard,
    ampBackupCard, ampWithPred, ampWithoutPred, ampLoseAmplify,
    ampCantHaveAmplify, ampBloodthirstAmplify, ampUnleashAmplify, ampMorphDragon
  ]
  let synthRoundtrips := synthCards.all ampRoundtripOk
  astOk && negParseOk && officialKwsOk && officialRoundtrips && synthRoundtrips

#guard testParserAstAndRoundtrips

/-! ### 2. Core CR 702.38a Semantics & Official Gatherer Card Replays -/

private def testCoreKilnmouthAndBasicChoices : Bool :=
  -- 2a. Zero Dragons in hand: no prompt, enters 5/5 with 0 counters and 0 reveal events.
  let g0 := addToHand ampMain ampBeastCard ⟨0⟩
  let ev0 := g0.events.size
  let gNoPrompt := ampCastToReplacement g0 ⟨0⟩ ampKilnmouthDragon
  let noPromptOk :=
    gNoPrompt.pending == .none &&
    (namedPermanent gNoPrompt "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0 &&
    gNoPrompt.power (namedPermanent gNoPrompt "Kilnmouth Dragon") == 5 &&
    (ampRevealEventsSince gNoPrompt ev0).isEmpty
  -- 2b. Two Dragons in hand, decline via `Action.decline`: 0 counters, 0 reveal events, both stay in hand.
  let gH2 := addToHand (addToHand ampMain ampDragonA ⟨0⟩) ampDragonB ⟨0⟩
  let dA := (handCardNamed gH2 ⟨0⟩ "Dragon Hatchling A").id
  let dB := (handCardNamed gH2 ⟨0⟩ "Dragon Hatchling B").id
  let evDec := gH2.events.size
  let gP := ampCastToReplacement gH2 ⟨0⟩ ampKilnmouthDragon
  let promptHasBoth :=
    ampRevealChoices gP == #[dA, dB]
  let gDec := Idle.settle (mustApply gP ⟨0⟩ .decline) 40
  let declineOk :=
    promptHasBoth &&
    (namedPermanent gDec "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0 &&
    (ampRevealEventsSince gDec evDec).isEmpty &&
    (gDec.handObjects ⟨0⟩).size == 2
  -- 2c. Reveal 1 Dragon via ergonomic `Action.choosePermanents #[dA]`, then finish via `ampPickDone`:
  -- +3 counters (8/8), 1 reveal event with #[dA], both Dragons remain in hand.
  let gPick1 := mustApply gP ⟨0⟩ (.choosePermanents #[dA])
  let remainOnlyB := ampRevealChoices gPick1 == #[dB]
  let gDone1 := Idle.settle (ampPickDone gPick1 ⟨0⟩) 40
  let rev1 := ampRevealEventsSince gDone1 evDec
  let revealOneOk :=
    remainOnlyB &&
    (namedPermanent gDone1 "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3 &&
    gDone1.power (namedPermanent gDone1 "Kilnmouth Dragon") == 8 &&
    gDone1.toughness (namedPermanent gDone1 "Kilnmouth Dragon") == 8 &&
    rev1 == #[(⟨0⟩, #[dA])] &&
    ampRevealBeforeEntry gDone1 evDec "Kilnmouth Dragon" &&
    (gDone1.handObjects ⟨0⟩).size == 2
  -- 2d. Reveal both Dragons via `ampPickReveal`: auto-finishes after the second card,
  -- +6 counters (11/11), single batched `GameEvent.revealed` with #[dA, dB] BEFORE `GameEvent.moved`.
  let gPick2 := Idle.settle (ampPickReveal (ampPickReveal gP ⟨0⟩ dA) ⟨0⟩ dB) 40
  let rev2 := ampRevealEventsSince gPick2 evDec
  let km2 := namedPermanent gPick2 "Kilnmouth Dragon"
  let revealBothOk :=
    km2.status.counterCount .plusOnePlusOne == 6 &&
    gPick2.power km2 == 11 &&
    gPick2.toughness km2 == 11 &&
    rev2 == #[(⟨0⟩, #[dA, dB])] &&
    ampRevealBeforeEntry gPick2 evDec "Kilnmouth Dragon" &&
    (gPick2.handObjects ⟨0⟩).size == 2
  -- 2e. Kilnmouth Dragon `{T}` activated ability deals damage equal to current `+1/+1` counters (6).
  let gNoSick := { gPick2 with
    objects := gPick2.objects.map fun o =>
      if o.id == km2.id then { o with status := { o.status with summoningSick := false } } else o }
  let gPing := Idle.settle
    (mustApply (mustApply gNoSick ⟨0⟩ (.activate km2.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let pingOk := (gPing.player ⟨1⟩).life == 14
  -- 2f. Rejects invalid card reveal choice (non-matching card, card not in choices, OR a
  -- previously-offered choice whose shared creature type disappeared when Maskwood Nexus left).
  let gWithNonMatch := addToHand gH2 ampBeastCard ⟨0⟩
  let beastId := (handCardNamed gWithNonMatch ⟨0⟩ "Baloth Test").id
  let gPBad := ampCastToReplacement gWithNonMatch ⟨0⟩ ampKilnmouthDragon
  let gStale0 := addPermanent (addToHand ampMain ampBeastCard ⟨0⟩) ampMaskwoodNexus ⟨0⟩ ⟨0⟩
  let staleBeastId := (handCardNamed gStale0 ⟨0⟩ "Baloth Test").id
  let staleMnId := (namedPermanent gStale0 "Maskwood Nexus Test").id
  let gStaleP := ampCastToReplacement gStale0 ⟨0⟩ ampKilnmouthDragon
  let staleRid? :=
    match gStaleP.pending with
    | .chooseReplacement _ cs => cs.find? (fun c => match c.kind with | .amplifyReveal _ cid => cid == staleBeastId | _ => false)
    | _ => none
  -- Remove Maskwood Nexus out from under the pending prompt: Beast no longer shares Dragon!
  let (gStaleNoMn, _) := gStaleP.move staleMnId .exile none (suppressInteractive := true)
  let staleRejected :=
    match staleRid? with
    | some rid => ampIsErr (gStaleNoMn.apply ⟨0⟩ (.chooseReplacement rid))
    | none => false
  let badRejected :=
    ampIsErr (gPBad.apply ⟨0⟩ (.choosePermanents #[beastId])) &&
    ampIsErr (gPBad.apply ⟨0⟩ (.chooseReplacement { kind := .amplifyReveal 0 beastId })) &&
    staleRejected
  noPromptOk && declineOk && revealOneOk && revealBothOk && pingOk && badRejected

#guard testCoreKilnmouthAndBasicChoices

private def testOfficialCardsAndRulings : Bool :=
  -- Aven Warhawk (Bird Soldier, Amplify 1): Bird, Soldier, and Bird Soldier each match once;
  -- Beast and Instant excluded.
  let gW0 := addToHand (addToHand (addToHand (addToHand (addToHand ampMain
    ampBirdCard ⟨0⟩) ampSoldierCard ⟨0⟩) ampBirdSoldierCard ⟨0⟩) ampBeastCard ⟨0⟩) ampBolt ⟨0⟩
  let birdId := (handCardNamed gW0 ⟨0⟩ "Storm Crow Test").id
  let soldId := (handCardNamed gW0 ⟨0⟩ "Foot Soldier Test").id
  let dualId := (handCardNamed gW0 ⟨0⟩ "Aven Squire Test").id
  let gWP := ampCastToReplacement gW0 ⟨0⟩ ampAvenWarhawk
  let warhawkChoicesOk := ampRevealChoices gWP == #[birdId, soldId, dualId]
  let gWDone := Idle.settle (ampPickReveal (ampPickReveal (ampPickReveal gWP ⟨0⟩ birdId) ⟨0⟩ soldId) ⟨0⟩ dualId) 40
  let warhawkOk :=
    warhawkChoicesOk &&
    (namedPermanent gWDone "Aven Warhawk").status.counterCount .plusOnePlusOne == 3 &&
    gWDone.power (namedPermanent gWDone "Aven Warhawk") == 5
  -- Ghastly Remains (0/0, Amplify 1): 0 reveals -> CR 704.5f SBA death; 1 reveal -> survives 1/1;
  -- upkeep graveyard return returns it to hand.
  let gGh0 := ampCastToBf ampMain ⟨0⟩ ampGhastlyRemains
  let ghDiesOk := !onBattlefield gGh0 "Ghastly Remains" &&
    (gGh0.player ⟨0⟩).graveyard.any (fun id => (gGh0.findObject? id).any (·.name == "Ghastly Remains"))
  let gGhLive0 := addToHand ampMain ampZombieCard ⟨0⟩
  let zId := (handCardNamed gGhLive0 ⟨0⟩ "Walking Corpse Test").id
  let gGhLive := Idle.settle (ampPickReveal (ampCastToReplacement gGhLive0 ⟨0⟩ ampGhastlyRemains) ⟨0⟩ zId) 40
  let ghSurvivesOk :=
    onBattlefield gGhLive "Ghastly Remains" &&
    (namedPermanent gGhLive "Ghastly Remains").status.counterCount .plusOnePlusOne == 1 &&
    gGhLive.toughness (namedPermanent gGhLive "Ghastly Remains") == 1
  -- Upkeep graveyard-return ability returns Ghastly Remains to hand; re-casting replays Amplify!
  let gGhUp0 := ampNextStepOf gGh0 ⟨0⟩ .upkeep
  let gGhUp1 := ampEveryColor gGhUp0 ⟨0⟩ 6
  let gGhUpPay :=
    let rec go (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if (g.handObjects ⟨0⟩).any (·.name == "Ghastly Remains") || g.over then g
        else
          match g.pending with
          | .resolutionChoice p _ => go (mustApply g p .accept) n
          | .activateManaAbilities p => go (mustApply g p .pay) n
          | .none => if g.stack.isEmpty then g else go (mustApply g g.priority .pass) n
          | _ => go (applyIdle g) n
    go gGhUp1 40
  let gGhMain := addToHand (ampNextStepOf gGhUpPay ⟨0⟩ .precombatMain) ampZombieCard ⟨0⟩
  let ghRetId := (handCardNamed gGhMain ⟨0⟩ "Ghastly Remains").id
  let ghZId := (handCardNamed gGhMain ⟨0⟩ "Walking Corpse Test").id
  let gGhRecast := ampResolveToReplacement
    (mustApply (mustApply (ampEveryColor gGhMain ⟨0⟩ 6) ⟨0⟩ (.cast ghRetId)) ⟨0⟩ .pay)
  let gGhRecastDone := Idle.settle (ampPickReveal gGhRecast ⟨0⟩ ghZId) 40
  let ghUpkeepRecastOk :=
    (gGhUpPay.handObjects ⟨0⟩).any (·.name == "Ghastly Remains") &&
    onBattlefield gGhRecastDone "Ghastly Remains" &&
    (namedPermanent gGhRecastDone "Ghastly Remains").status.counterCount .plusOnePlusOne == 1
  -- Canopy Crawler (Gatherer ruling 2004-10-04): checks +1/+1 counter count on resolution!
  let gCc0 := addToHand (addPermanent ampMain ampBearCard ⟨0⟩ ⟨0⟩) ampBeastCard ⟨0⟩
  let bstId := (handCardNamed gCc0 ⟨0⟩ "Baloth Test").id
  let gCc1 := Idle.settle (ampPickReveal (ampCastToReplacement gCc0 ⟨0⟩ ampCanopyCrawler) ⟨0⟩ bstId) 40
  let cc := namedPermanent gCc1 "Canopy Crawler"
  let bear := namedPermanent gCc1 "Grizzly Bears Test"
  let gCcReady := { gCc1 with
    objects := gCc1.objects.map fun o =>
      if o.id == cc.id then { o with status := { o.status with summoningSick := false } } else o }
  -- Activate Canopy Crawler targeting Grizzly Bears while it has 1 counter, then put 2 more
  -- +1/+1 counters on Canopy Crawler before the ability resolves -> Grizzly Bears gets +3/+3 (5/5).
  let gCcStack := mustApply (mustApply gCcReady ⟨0⟩ (.activate cc.id 0))
    ⟨0⟩ (.target (.permanent bear.id))
  let gCcBoost := gCcStack.recordPutCounters cc.id .plusOnePlusOne 2
  let gCcRes := Idle.settle gCcBoost 40
  let canopyRulingOk :=
    gCcRes.power (namedPermanent gCcRes "Grizzly Bears Test") == 5 &&
    gCcRes.toughness (namedPermanent gCcRes "Grizzly Bears Test") == 5
  -- Feral Throwback (Amplify 2), Glowering Rogon (Amplify 1), Zombie Brute (Amplify 1),
  -- Daru Stinger (Amplify 1), Embalmed Brawler (Amplify 1).
  let gFt := Idle.settle (ampPickReveal (ampCastToReplacement (addToHand ampMain ampBeastCard ⟨0⟩)
    ⟨0⟩ ampFeralThrowback) ⟨0⟩ (handCardNamed (addToHand ampMain ampBeastCard ⟨0⟩) ⟨0⟩ "Baloth Test").id) 40
  let gGr := Idle.settle (ampPickReveal (ampCastToReplacement (addToHand ampMain ampBeastCard ⟨0⟩)
    ⟨0⟩ ampGloweringRogon) ⟨0⟩ (handCardNamed (addToHand ampMain ampBeastCard ⟨0⟩) ⟨0⟩ "Baloth Test").id) 40
  let gZb := Idle.settle (ampPickReveal (ampCastToReplacement (addToHand ampMain ampZombieCard ⟨0⟩)
    ⟨0⟩ ampZombieBrute) ⟨0⟩ (handCardNamed (addToHand ampMain ampZombieCard ⟨0⟩) ⟨0⟩ "Walking Corpse Test").id) 40
  let gDs := Idle.settle (ampPickReveal (ampCastToReplacement (addToHand ampMain ampSoldierCard ⟨0⟩)
    ⟨0⟩ ampDaruStinger) ⟨0⟩ (handCardNamed (addToHand ampMain ampSoldierCard ⟨0⟩) ⟨0⟩ "Foot Soldier Test").id) 40
  let gEb := Idle.settle (ampPickReveal (ampCastToReplacement (addToHand ampMain ampZombieCard ⟨0⟩)
    ⟨0⟩ ampEmbalmedBrawler) ⟨0⟩ (handCardNamed (addToHand ampMain ampZombieCard ⟨0⟩) ⟨0⟩ "Walking Corpse Test").id) 40
  let othersOk :=
    (namedPermanent gFt "Feral Throwback").status.counterCount .plusOnePlusOne == 2 &&
    (namedPermanent gGr "Glowering Rogon").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent gZb "Zombie Brute").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent gDs "Daru Stinger").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent gEb "Embalmed Brawler").status.counterCount .plusOnePlusOne == 1
  warhawkOk && ghDiesOk && ghSurvivesOk && ghUpkeepRecastOk && canopyRulingOk && othersOk

#guard testOfficialCardsAndRulings

private def testTimingTriggersAndAmplifyZero : Bool :=
  -- Counterspell counters Kilnmouth Dragon on stack -> no Amplify choice and no reveal event.
  let g0 := addToHand (addToHand (ampEveryColor ampMain ⟨1⟩ 6) ampDragonA ⟨0⟩) ampCounterspell ⟨1⟩
  let ev0 := g0.events.size
  let gStack := ampCastStart g0 ⟨0⟩ ampKilnmouthDragon
  let spellId := (gStack.stack[0]!).objectId
  let gP1 := mustApply gStack ⟨0⟩ .pass
  let csId := (handCardNamed gP1 ⟨1⟩ "Counterspell Test").id
  let gCountered := Idle.settle
    (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  let counteredOk :=
    !onBattlefield gCountered "Kilnmouth Dragon" &&
    (ampRevealEventsSince gCountered ev0).isEmpty
  -- Stifle cannot counter Amplify (Amplify is a static replacement, not a triggered ability):
  -- while the spell resolves, there is no trigger on the stack; Stifle has no legal target.
  let gStifle0 := addToHand (addToHand (ampEveryColor ampMain ⟨1⟩ 4) ampDragonA ⟨0⟩) ampStifle ⟨1⟩
  let dId := (handCardNamed gStifle0 ⟨0⟩ "Dragon Hatchling A").id
  let gStifleRes := Idle.settle (ampPickReveal (ampCastToReplacement gStifle0 ⟨0⟩ ampKilnmouthDragon) ⟨0⟩ dId) 40
  let stifleNotTriggeredOk :=
    gStifleRes.stack.isEmpty &&
    (namedPermanent gStifleRes "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3
  -- CR 122.6 counter-placement trigger & post-Amplify ETB P/T visibility (Ferocious power >= 4):
  -- Glowering Rogon is 4/4, use Canopy Crawler (2/2 + 2 counters via 2 Beasts = 4/4) so Ferocious
  -- only triggers because Amplify boosted it to 4/4 AS it entered!
  let gWatch0 := addPermanent (addPermanent (addToHand (addToHand ampMain ampBeastCard ⟨0⟩) ampBeastCard ⟨0⟩)
    ampCounterWatcher ⟨0⟩ ⟨0⟩) ampFerociousWatcher ⟨0⟩ ⟨0⟩
  let gWatch0 := addToLibraryTop gWatch0 ampBearCard ⟨0⟩
  let handBefore := (gWatch0.handObjects ⟨0⟩).size
  let lifeBefore := (gWatch0.player ⟨0⟩).life
  let gWatchP := ampCastToReplacement gWatch0 ⟨0⟩ ampCanopyCrawler
  let cIds := ampRevealChoices gWatchP
  let gWatchDone := Idle.settle (ampPickReveal (ampPickReveal gWatchP ⟨0⟩ cIds[0]!) ⟨0⟩ cIds[1]!) 40
  let triggersSawAmplifyOk :=
    (namedPermanent gWatchDone "Canopy Crawler").status.counterCount .plusOnePlusOne == 2 &&
    (gWatchDone.player ⟨0⟩).life == lifeBefore + 1 &&
    (gWatchDone.handObjects ⟨0⟩).size == handBefore + 1
  -- Amplify 0 with Hardened Scales: revealing a Dragon emits `GameEvent.revealed`,
  -- puts 0 counters, and does NOT trigger Hardened Scales ("one or more", CR 122.6).
  let gZ0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampHardenedScales ⟨0⟩ ⟨0⟩
  let zdId := (handCardNamed gZ0 ⟨0⟩ "Dragon Hatchling A").id
  let evZ := gZ0.events.size
  let gZDone := Idle.settle (ampPickReveal (ampCastToReplacement gZ0 ⟨0⟩ ampAmplifyZero) ⟨0⟩ zdId) 40
  let ampZeroOk :=
    (namedPermanent gZDone "Zero Dragon").status.counterCount .plusOnePlusOne == 0 &&
    ampRevealEventsSince gZDone evZ == #[(⟨0⟩, #[zdId])]
  counteredOk && stifleNotTriggeredOk && triggersSawAmplifyOk && ampZeroOk

#guard testTimingTriggersAndAmplifyZero

/-! ### 3. CR 702.38a Creature-Type Sharing & Hand-Card Edge Cases -/

private def testCreatureTypeSharingEdgeCases : Bool :=
  -- 3a. Changeling creature, Kindred Changeling instant, and Kindred Dragon sorcery all match
  -- Kilnmouth Dragon; plain Instant and plain Land do not.
  let g0 := addToHand (addToHand (addToHand (addToHand (addToHand ampMain
    ampChangelingCard ⟨0⟩) ampKindredChangeling ⟨0⟩) ampKindredDragon ⟨0⟩) ampBolt ⟨0⟩) forest ⟨0⟩
  let chId := (handCardNamed g0 ⟨0⟩ "Changeling Automaton Test").id
  let kcId := (handCardNamed g0 ⟨0⟩ "Crib Swap Test").id
  let kdId := (handCardNamed g0 ⟨0⟩ "Dragon Roar Test").id
  let gP := ampCastToReplacement g0 ⟨0⟩ ampKilnmouthDragon
  let kindredChangelingOk := ampRevealChoices gP == #[chId, kcId, kdId]
  -- 3b. Typeless creature & noncreature artifact with Amplify match NOTHING (not even Changeling!).
  let gEmpty0 := addToHand (addToHand ampMain ampChangelingCard ⟨0⟩) ampKindredChangeling ⟨0⟩
  let gTypeless := ampCastToReplacement gEmpty0 ⟨0⟩ ampTypelessAmplify
  let gArt := ampCastToReplacement gEmpty0 ⟨0⟩ ampArtifactAmplify
  let zeroTypeExclusionOk :=
    gTypeless.pending == .none &&
    (namedPermanent gTypeless "Nameless Amplifier").status.counterCount .plusOnePlusOne == 0 &&
    gArt.pending == .none &&
    (namedPermanent gArt "Amplifying Relic").status.counterCount .plusOnePlusOne == 0
  -- 3c. DFC in hand uses front face only (CR 712.6a); Adventurer uses main face (CR 716.4).
  let gDfc0 := addToHand (addToHand (addToHand ampMain
    ampDfcHandBackDragon ⟨0⟩) ampDfcHandFrontDragon ⟨0⟩) ampAdventureDragon ⟨0⟩
  let dfcFrontId := (handCardNamed gDfc0 ⟨0⟩ "Dragon Front").id
  let advId := (handCardNamed gDfc0 ⟨0⟩ "Adventure Dragon").id
  let gDfcP := ampCastToReplacement gDfc0 ⟨0⟩ ampKilnmouthDragon
  let dfcAndAdvOk := ampRevealChoices gDfcP == #[dfcFrontId, advId]
  -- 3d. Maskwood Nexus on battlefield makes Beast card in hand match Kilnmouth Dragon,
  -- while non-creature Bolt still does NOT match.
  let gMn0 := addPermanent (addToHand (addToHand ampMain ampBeastCard ⟨0⟩) ampBolt ⟨0⟩)
    ampMaskwoodNexus ⟨0⟩ ⟨0⟩
  let bstId := (handCardNamed gMn0 ⟨0⟩ "Baloth Test").id
  let gMnP := ampCastToReplacement gMn0 ⟨0⟩ ampKilnmouthDragon
  let maskwoodOk := ampRevealChoices gMnP == #[bstId]
  -- 3e. CR 614.12: An entering permanent's OWN static ability applies to ITSELF as it enters
  -- (Self Nexus Amplifier becomes every creature type including Bear, so it shares Bear with
  -- Grizzly Bears Test in hand), whereas a co-entering Maskwood Nexus does NOT yet exist on the
  -- battlefield, so Kilnmouth Dragon + Maskwood Nexus entering together via `enterBattlefieldBatch`
  -- CANNOT reveal Grizzly Bears Test from hand!
  let gSelfMn0 := addToHand ampMain ampBearCard ⟨0⟩
  let selfMnBearId := (handCardNamed gSelfMn0 ⟨0⟩ "Grizzly Bears Test").id
  let gSelfMnP := ampCastToReplacement gSelfMn0 ⟨0⟩ ampSelfMaskwoodAmplify
  let gSelfMnDone := Idle.settle (ampPickReveal gSelfMnP ⟨0⟩ selfMnBearId) 40
  let gCoMn0 := addToHand (addToHand (addToHand ampMain ampKilnmouthDragon ⟨0⟩) ampMaskwoodNexus ⟨0⟩) ampBearCard ⟨0⟩
  let coKmId := (handCardNamed gCoMn0 ⟨0⟩ "Kilnmouth Dragon").id
  let coMnId := (handCardNamed gCoMn0 ⟨0⟩ "Maskwood Nexus Test").id
  let gCoMnDone := Idle.settle (gCoMn0.enterBattlefieldBatch ⟨0⟩ #[coMnId, coKmId]) 40
  let selfMaskwoodNoLeakOk :=
    ampRevealChoices gSelfMnP == #[selfMnBearId] &&
    (namedPermanent gSelfMnDone "Self Nexus Amplifier").status.counterCount .plusOnePlusOne == 1 &&
    gCoMnDone.pending == .none &&
    onBattlefield gCoMnDone "Maskwood Nexus Test" &&
    onBattlefield gCoMnDone "Kilnmouth Dragon" &&
    (namedPermanent gCoMnDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  -- 3f. Leyline of Transformation (choosing Dragon) makes Beast in hand share Dragon.
  let gLey0 := addToHand ampMain ampBeastCard ⟨0⟩
  let leyBstId := (handCardNamed gLey0 ⟨0⟩ "Baloth Test").id
  let gLey1 := addPermanent gLey0 ampLeylineTrans ⟨0⟩ ⟨0⟩
  let leyObj := namedPermanent gLey1 "Leyline of Transformation Test"
  let gLey2 := { gLey1 with
    objects := gLey1.objects.map fun o =>
      if o.id == leyObj.id then { o with status := { o.status with chosenCreatureType := some .dragon } } else o }
  let gLeyP := ampCastToReplacement gLey2 ⟨0⟩ ampKilnmouthDragon
  let leylineOk := ampRevealChoices gLeyP == #[leyBstId]
  -- 3g. "As this creature enters, choose a creature type" (Mimic Amplifier) runs BEFORE Amplify
  -- so choosing Dragon allows revealing Dragon cards from hand!
  let gMim0 := addToHand ampMain ampDragonA ⟨0⟩
  let mimDId := (handCardNamed gMim0 ⟨0⟩ "Dragon Hatchling A").id
  let gMimP1 := ampCastToReplacement gMim0 ⟨0⟩ ampChooseTypeAmplify
  let gMimP2 := mustApply gMimP1 ⟨0⟩ (.chooseName "Dragon")
  let mimicChoicesOk := ampRevealChoices gMimP2 == #[mimDId]
  let gMimDone := Idle.settle (ampPickReveal gMimP2 ⟨0⟩ mimDId) 40
  let mimicOk :=
    mimicChoicesOk &&
    (namedPermanent gMimDone "Mimic Amplifier").status.counterCount .plusOnePlusOne == 2
  -- 3h. CR 400.7a / 614.12 / Legions FAQ: Layer-3 text change (`Dragon → Goblin`, Artificial Evolution)
  -- and Layer-4 type change on the *entering spell on the stack* change which cards Amplify can reveal
  -- AND persist onto the permanent on the battlefield!
  let gTc0 := addToHand (addToHand ampMain ampDragonA ⟨0⟩) ampGoblinCard ⟨0⟩
  let gobId := (handCardNamed gTc0 ⟨0⟩ "Goblin Piker Test").id
  let gTcStack := ampCastStart gTc0 ⟨0⟩ ampKilnmouthDragon
  let kmSpellId := (gTcStack.stack[0]!).objectId
  let gTcMod := gTcStack.createEffect
    (.layered (.objects #[kmSpellId]) (.text (.replaceCreatureType .dragon .goblin)) .indefinite)
  let gTcP := ampResolveToReplacement gTcMod
  let gTcDone := Idle.settle (ampPickReveal gTcP ⟨0⟩ gobId) 40
  let kmTcBf := namedPermanent gTcDone "Kilnmouth Dragon"
  -- Layer-4 type change adding Beast to the stack spell makes Beast cards in hand match too.
  let gL4Sp0 := addToHand ampMain ampBeastCard ⟨0⟩
  let l4BstId := (handCardNamed gL4Sp0 ⟨0⟩ "Baloth Test").id
  let gL4SpStack := ampCastStart gL4Sp0 ⟨0⟩ ampKilnmouthDragon
  let l4SpellId := (gL4SpStack.stack[0]!).objectId
  let gL4SpMod := gL4SpStack.createEffect
    (.layered (.objects #[l4SpellId]) (.types .add #[] #[.beast] #[]) .untilEndOfTurn)
  let gL4SpP := ampResolveToReplacement gL4SpMod
  let gL4SpDone := Idle.settle (ampPickReveal gL4SpP ⟨0⟩ l4BstId) 40
  -- CR 400.7a / 613.7b timestamp preservation across stack-to-battlefield transfer:
  -- Case 1: T1 (earlier) sets the spell's creature type to Goblin; T2 (later) sets all creatures
  -- you control to Beast -> T2 wins BOTH in Amplify lookahead AND on the battlefield!
  let gTsBase := addToHand (addToHand ampMain ampGoblinCard ⟨0⟩) ampBeastCard ⟨0⟩
  let tsGobId := (handCardNamed gTsBase ⟨0⟩ "Goblin Piker Test").id
  let tsBstId := (handCardNamed gTsBase ⟨0⟩ "Baloth Test").id
  let gTsStack1 := ampCastStart gTsBase ⟨0⟩ ampKilnmouthDragon
  let tsSpell1 := (gTsStack1.stack[0]!).objectId
  let eff1Id : EffectId := ⟨gTsStack1.nextEffectId⟩
  let gTs1a := gTsStack1.createEffect
    (.layered (.objects #[tsSpell1]) (.types .set #[.creature] #[.goblin] #[]) .untilEndOfTurn)
  let origTs1 := gTs1a.effectTimestamp eff1Id 0
  let gTs1b := gTs1a.createEffect
    (.layered (.creaturesControlledBy ⟨0⟩) (.types .set #[.creature] #[.beast] #[]) .untilEndOfTurn)
  let gTs1P := ampResolveToReplacement gTs1b
  let gTs1Done := Idle.settle (ampPickReveal gTs1P ⟨0⟩ tsBstId) 40
  let kmTs1 := namedPermanent gTs1Done "Kilnmouth Dragon"
  let tsOrder1Ok :=
    ampRevealChoices gTs1P == #[tsBstId] &&
    kmTs1.status.counterCount .plusOnePlusOne == 3 &&
    gTs1Done.hasSubtype kmTs1 .beast &&
    !gTs1Done.hasSubtype kmTs1 .goblin &&
    gTs1Done.activeEffects.any (·.1 == eff1Id) &&
    gTs1Done.effectTimestamp eff1Id 0 == origTs1 &&
    Game.replayEvents gTs1Done.events == gTs1Done
  -- Case 2 (reverse order): T1 (earlier) sets creatures you control to Beast; T2 (later) sets
  -- the spell's creature type to Goblin -> T2 wins BOTH in Amplify lookahead AND on the battlefield!
  let gTsStack2 := ampCastStart gTsBase ⟨0⟩ ampKilnmouthDragon
  let tsSpell2 := (gTsStack2.stack[0]!).objectId
  let gTs2a := gTsStack2.createEffect
    (.layered (.creaturesControlledBy ⟨0⟩) (.types .set #[.creature] #[.beast] #[]) .untilEndOfTurn)
  let gTs2b := gTs2a.createEffect
    (.layered (.objects #[tsSpell2]) (.types .set #[.creature] #[.goblin] #[]) .untilEndOfTurn)
  let gTs2P := ampResolveToReplacement gTs2b
  let gTs2Done := Idle.settle (ampPickReveal gTs2P ⟨0⟩ tsGobId) 40
  let kmTs2 := namedPermanent gTs2Done "Kilnmouth Dragon"
  let tsOrder2Ok :=
    ampRevealChoices gTs2P == #[tsGobId] &&
    kmTs2.status.counterCount .plusOnePlusOne == 3 &&
    gTs2Done.hasSubtype kmTs2 .goblin &&
    !gTs2Done.hasSubtype kmTs2 .beast &&
    Game.replayEvents gTs2Done.events == gTs2Done
  let textChangeSharesOk :=
    ampRevealChoices gTcP == #[gobId] &&
    kmTcBf.status.counterCount .plusOnePlusOne == 3 &&
    gTcDone.hasSubtype kmTcBf .goblin &&
    !gTcDone.hasSubtype kmTcBf .dragon &&
    ampRevealChoices gL4SpP == #[l4BstId] &&
    (namedPermanent gL4SpDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3 &&
    gL4SpDone.hasSubtype (namedPermanent gL4SpDone "Kilnmouth Dragon") .beast &&
    tsOrder1Ok && tsOrder2Ok
  kindredChangelingOk && zeroTypeExclusionOk && dfcAndAdvOk && maskwoodOk &&
    selfMaskwoodNoLeakOk && leylineOk && mimicOk && textChangeSharesOk

#guard testCreatureTypeSharingEdgeCases

/-! ### 4. CR 702.38a Third Sentence — Self-Exclusion & Simultaneous Entry Exclusion -/

private def testSelfAndSimultaneousEntryExclusion : Bool :=
  -- 4a. Single card put directly onto the battlefield from hand: cannot reveal ITSELF!
  let g1 := addToHand ampMain ampKilnmouthDragon ⟨0⟩
  let kmId1 := (handCardNamed g1 ⟨0⟩ "Kilnmouth Dragon").id
  let (g1After, _) := g1.putOntoBattlefield kmId1 ⟨0⟩
  let selfExcludedAloneOk :=
    g1After.pending == .none &&
    onBattlefield g1After "Kilnmouth Dragon" &&
    (namedPermanent g1After "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  -- 4b. Single card put from hand when ANOTHER Dragon is in hand: ONLY the other Dragon is offered.
  let g2 := addToHand (addToHand ampMain ampKilnmouthDragon ⟨0⟩) ampDragonA ⟨0⟩
  let kmId2 := (handCardNamed g2 ⟨0⟩ "Kilnmouth Dragon").id
  let dA2 := (handCardNamed g2 ⟨0⟩ "Dragon Hatchling A").id
  let (g2P, _) := g2.putOntoBattlefield kmId2 ⟨0⟩
  let selfExcludedWithOtherOk :=
    ampRevealChoices g2P == #[dA2] &&
    let g2Done := Idle.settle (ampPickReveal g2P ⟨0⟩ dA2) 40
    (namedPermanent g2Done "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3
  -- 4c. Two Dragons entering simultaneously via `enterBattlefieldBatch` with NO other Dragons in hand:
  -- neither can reveal itself OR the other co-entering Dragon -> no prompt, 0 counters on both.
  let gSim0 := addToHand (addToHand ampMain ampKilnmouthDragon ⟨0⟩) ampDragonA ⟨0⟩
  let kmS := (handCardNamed gSim0 ⟨0⟩ "Kilnmouth Dragon").id
  let dAS := (handCardNamed gSim0 ⟨0⟩ "Dragon Hatchling A").id
  let gSimDone := Idle.settle (gSim0.enterBattlefieldBatch ⟨0⟩ #[kmS, dAS]) 40
  let batchExcludesCoEnteringOk :=
    gSimDone.pending == .none &&
    onBattlefield gSimDone "Kilnmouth Dragon" &&
    onBattlefield gSimDone "Dragon Hatchling A" &&
    (namedPermanent gSimDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  -- 4d. Two Dragons entering simultaneously via `enterBattlefieldBatch` WITH a third Dragon staying in hand:
  -- ONLY the third Dragon (not entering) is offered to Kilnmouth Dragon!
  let gSim1 := addToHand gSim0 ampDragonB ⟨0⟩
  let dBS := (handCardNamed gSim1 ⟨0⟩ "Dragon Hatchling B").id
  let gSim1P := gSim1.enterBattlefieldBatch ⟨0⟩ #[kmS, dAS]
  let batchAllowsRemainingOk :=
    ampRevealChoices gSim1P == #[dBS] &&
    let gSim1Done := Idle.settle (ampPickReveal gSim1P ⟨0⟩ dBS) 40
    onBattlefield gSim1Done "Dragon Hatchling A" &&
    (namedPermanent gSim1Done "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3
  -- 4e. Spell putting ALL creature cards from hand onto the battlefield (`execMoveLoopStep`):
  -- Kilnmouth Dragon + Dragon Hatchling A enter together -> neither can reveal the other (0 counters).
  let gFlood0 := addToHand (addToHand ampMain ampKilnmouthDragon ⟨0⟩) ampDragonA ⟨0⟩
  let gFloodDone := ampCastToBf gFlood0 ⟨0⟩ ampPutAllFromHand
  let moveLoopExcludesCoEnteringOk :=
    onBattlefield gFloodDone "Kilnmouth Dragon" &&
    onBattlefield gFloodDone "Dragon Hatchling A" &&
    (namedPermanent gFloodDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  selfExcludedAloneOk && selfExcludedWithOtherOk && batchExcludesCoEnteringOk &&
    batchAllowsRemainingOk && moveLoopExcludesCoEnteringOk

#guard testSelfAndSimultaneousEntryExclusion

/-! ### 5. Non-Cast Entries, CR 702.38b Cumulative Multi-Instance, & CR 400.7a–b Stack Grants -/

private def testNonCastMultiInstanceAndStackGrants : Bool :=
  -- 5a. Graveyard reanimation triggers Amplify.
  let gRea0 := addToHand (addToGraveyard ampMain ampKilnmouthDragon ⟨0⟩) ampDragonA ⟨0⟩
  let gyKmId := (namedGraveyardCard gRea0 ⟨0⟩ "Kilnmouth Dragon").id
  let reaDId := (handCardNamed gRea0 ⟨0⟩ "Dragon Hatchling A").id
  let gRea1 := addToHand (ampEveryColor gRea0 ⟨0⟩ 6) ampReanimate ⟨0⟩
  let reaSpell := (handCardNamed gRea1 ⟨0⟩ "Reanimate Test").id
  let gReaP := ampResolveToReplacement
    (mustApply (mustApply (mustApply gRea1 ⟨0⟩ (.cast reaSpell)) ⟨0⟩ (.target (.card gyKmId))) ⟨0⟩ .pay)
  let gReaDone := Idle.settle (ampPickReveal gReaP ⟨0⟩ reaDId) 40
  let reanimateOk :=
    (namedPermanent gReaDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3
  -- 5b. Blink (CR 400.7) gives a fresh Amplify choice!
  let gBlk0 := addToHand (addPermanent ampMain ampKilnmouthDragon ⟨0⟩ ⟨0⟩) ampDragonA ⟨0⟩
  let blkKmId := (namedPermanent gBlk0 "Kilnmouth Dragon").id
  let blkDId := (handCardNamed gBlk0 ⟨0⟩ "Dragon Hatchling A").id
  let gBlk1 := addToHand (ampEveryColor gBlk0 ⟨0⟩ 6) ampBlink ⟨0⟩
  let blkSpell := (handCardNamed gBlk1 ⟨0⟩ "Blink Test").id
  let gBlkP := ampResolveToReplacement
    (mustApply (mustApply (mustApply gBlk1 ⟨0⟩ (.cast blkSpell)) ⟨0⟩ (.target (.permanent blkKmId))) ⟨0⟩ .pay)
  let gBlkDone := Idle.settle (ampPickReveal gBlkP ⟨0⟩ blkDId) 40
  let blinkOk :=
    (namedPermanent gBlkDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3
  -- 5c. Flash on opponent's turn.
  let gOppTurn := skipTo started .precombatMain 40
  let gOppTurn := emptyHand (emptyHand (skipTo (mustApply gOppTurn ⟨0⟩ .pass) .precombatMain 80) ⟨0⟩) ⟨1⟩
  let gFl0 := addToHand gOppTurn ampDragonA ⟨0⟩
  let flDId := (handCardNamed gFl0 ⟨0⟩ "Dragon Hatchling A").id
  let gFlDone := Idle.settle (ampPickReveal (ampCastToReplacement gFl0 ⟨0⟩ ampFlashDragon) ⟨0⟩ flDId) 40
  let flashOk :=
    (namedPermanent gFlDone "Flash Amplify Dragon").status.counterCount .plusOnePlusOne == 2
  -- 5d. Token copy (`Tokens.createOneToken`) & Conjured permanent (`Tokens.conjureCards`).
  let gTok0 := addToHand ampMain ampDragonA ⟨0⟩
  let tokDId := (handCardNamed gTok0 ⟨0⟩ "Dragon Hatchling A").id
  let evTok := gTok0.events.size
  let (gTokP, _) := gTok0.createOneToken ⟨0⟩ ampKilnmouthDragon
  let gTokDone := Idle.settle (ampPickReveal gTokP ⟨0⟩ tokDId) 40
  let tokenOk :=
    (namedPermanent gTokDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3 &&
    ampRevealEventsSince gTokDone evTok == #[(⟨0⟩, #[tokDId])] &&
    ampRevealBeforeEntry gTokDone evTok "Kilnmouth Dragon"
  let evConj := gTok0.events.size
  let (gConjP, _) := gTok0.conjureCards ⟨0⟩ #[ampKilnmouthDragon] .battlefield
  let gConjDone := Idle.settle (ampPickReveal gConjP ⟨0⟩ tokDId) 40
  let conjureOk :=
    (namedPermanent gConjDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3 &&
    ampRevealEventsSince gConjDone evConj == #[(⟨0⟩, #[tokDId])] &&
    ampRevealBeforeEntry gConjDone evConj "Kilnmouth Dragon"
  -- 5e. CR 702.38b cumulative multiple instances (`Amplify 2` + `Amplify 3`):
  -- Each works separately; the SAME Dragon cards may be revealed for both instances,
  -- emitting TWO separate `GameEvent.revealed` batches (instance 0 ALREADY revealed before
  -- instance 1 even prompts, and both before `GameEvent.moved`) and adding 2*2 + 1*3 = 7 counters!
  let gMulti0 := addToHand (addToHand ampMain ampDragonA ⟨0⟩) ampDragonB ⟨0⟩
  let mA := (handCardNamed gMulti0 ⟨0⟩ "Dragon Hatchling A").id
  let mB := (handCardNamed gMulti0 ⟨0⟩ "Dragon Hatchling B").id
  let evMulti := gMulti0.events.size
  let gM1 := ampCastToReplacement gMulti0 ⟨0⟩ ampMixedAmplify
  -- Instance 0 (Amplify 2): reveal both mA and mB (auto-finishes instance 0 & emits batch 0 immediately!).
  let gM2 := ampPickReveal (ampPickReveal gM1 ⟨0⟩ mA) ⟨0⟩ mB
  let inst0RevealedBeforeInst1 :=
    ampRevealEventsSince gM2 evMulti == #[(⟨0⟩, #[mA, mB])] &&
    !onBattlefield gM2 "Mixed Amplify Dragon"
  let inst1OffersBothAgain := ampRevealChoices gM2 == #[mA, mB]
  -- Instance 1 (Amplify 3): reveal only mA, then decline to finish instance 1.
  let gM3 := Idle.settle (ampPickDone (ampPickReveal gM2 ⟨0⟩ mA) ⟨0⟩) 40
  let multiMixedOk :=
    inst0RevealedBeforeInst1 &&
    inst1OffersBothAgain &&
    (namedPermanent gM3 "Mixed Amplify Dragon").status.counterCount .plusOnePlusOne == 7 &&
    ampRevealEventsSince gM3 evMulti == #[(⟨0⟩, #[mA, mB]), (⟨0⟩, #[mA])] &&
    ampRevealBeforeEntry gM3 evMulti "Mixed Amplify Dragon"
  -- Duplicate `Amplify 1` + `Amplify 1`: reveal 1 for instance 0, decline instance 1 -> 1 counter.
  let gDup0 := addToHand ampMain ampDragonA ⟨0⟩
  let dupD := (handCardNamed gDup0 ⟨0⟩ "Dragon Hatchling A").id
  let gDup1 := ampCastToReplacement gDup0 ⟨0⟩ ampDupAmplify
  let gDup2 := ampPickReveal gDup1 ⟨0⟩ dupD
  let gDupDone := Idle.settle (ampPickDone gDup2 ⟨0⟩) 40
  let multiDupOk :=
    (namedPermanent gDupDone "Twin Amplify Dragon").status.counterCount .plusOnePlusOne == 1
  -- 5f. CR 400.7a–b stack-spell grants:
  -- Static spell grant ("Creature spells you cast have amplify 2"):
  let gSg0 := addPermanent (addToHand ampMain ampDragonB ⟨0⟩) ampStaticSpellGrant ⟨0⟩ ⟨0⟩
  let sgD := (handCardNamed gSg0 ⟨0⟩ "Dragon Hatchling B").id
  let gSgDone := Idle.settle (ampPickReveal (ampCastToReplacement gSg0 ⟨0⟩ ampDragonA) ⟨0⟩ sgD) 40
  let staticSpellGrantOk :=
    (namedPermanent gSgDone "Dragon Hatchling A").status.counterCount .plusOnePlusOne == 2 &&
    gSgDone.hasAmplify (namedPermanent gSgDone "Dragon Hatchling A")
  -- Static spell self-grant does NOT grant to itself while entering (CR 611.3b / 400.7b):
  let gSelfSg := ampCastToReplacement (addToHand ampMain ampDragonB ⟨0⟩) ⟨0⟩ ampStaticSpellSelfGrant
  let staticNoSelfGrantOk :=
    gSelfSg.pending == .none &&
    (namedPermanent gSelfSg "Self Spell Grant Dragon").status.counterCount .plusOnePlusOne == 0
  -- Static spell grant stops applying if the grantor leaves the battlefield before resolution (CR 400.7b / 611.3b):
  let gSgRemStack := ampCastStart gSg0 ⟨0⟩ ampDragonA
  let sgGrantorId := (namedPermanent gSgRemStack "Amplify Archon").id
  let (gSgRemoved, _) := gSgRemStack.move sgGrantorId .exile none
  let gSgRemRes := ampResolveToReplacement gSgRemoved
  let staticRemovalOk :=
    gSgRemRes.pending == .none &&
    (namedPermanent gSgRemRes "Dragon Hatchling A").status.counterCount .plusOnePlusOne == 0
  -- Triggered stack grant ("Whenever you cast a creature spell, it gains amplify 2"):
  let gTg0 := addPermanent (addToHand ampMain ampDragonB ⟨0⟩) ampTriggeredSpellGrant ⟨0⟩ ⟨0⟩
  let tgD := (handCardNamed gTg0 ⟨0⟩ "Dragon Hatchling B").id
  let gTgDone := Idle.settle (ampPickReveal (ampCastToReplacement gTg0 ⟨0⟩ ampDragonA) ⟨0⟩ tgD) 40
  let triggeredSpellGrantOk :=
    (namedPermanent gTgDone "Dragon Hatchling A").status.counterCount .plusOnePlusOne == 2
  -- CR 613.7a–b timestamp: Dress Down is already on the battlefield (earlier timestamp), then
  -- Triggered Amplify Grant triggers on cast creating a NEWER-timestamp Layer-6 grant -> Amplify STILL applies!
  let gTgDd0 := addPermanent (addPermanent (addToHand ampMain ampDragonB ⟨0⟩) ampDressDown ⟨0⟩ ⟨0⟩)
    ampTriggeredSpellGrant ⟨0⟩ ⟨0⟩
  let tgDdD := (handCardNamed gTgDd0 ⟨0⟩ "Dragon Hatchling B").id
  let gTgDdDone := Idle.settle (ampPickReveal (ampCastToReplacement gTgDd0 ⟨0⟩ ampDragonA) ⟨0⟩ tgDdD) 40
  let timestampBeatsDressDownOk :=
    (namedPermanent gTgDdDone "Dragon Hatchling A").status.counterCount .plusOnePlusOne == 2
  -- One-shot next-spell grant:
  let gNs0 := addToHand ampMain ampDragonB ⟨0⟩
  let nsD := (handCardNamed gNs0 ⟨0⟩ "Dragon Hatchling B").id
  let gNs1 := ampCastToBf gNs0 ⟨0⟩ ampNextSpellGrant
  let gNsDone := Idle.settle (ampPickReveal (ampCastToReplacement gNs1 ⟨0⟩ ampDragonA) ⟨0⟩ nsD) 40
  let nextSpellGrantOk :=
    (namedPermanent gNsDone "Dragon Hatchling A").status.counterCount .plusOnePlusOne == 2
  reanimateOk && blinkOk && flashOk && tokenOk && conjureOk &&
    multiMixedOk && multiDupOk && staticSpellGrantOk && staticNoSelfGrantOk &&
    staticRemovalOk && triggeredSpellGrantOk && timestampBeatsDressDownOk && nextSpellGrantOk

#guard testNonCastMultiInstanceAndStackGrants

/-! ### 6. CR 614.12 / CR 616.1, Layers, Morph, DFC, Phasing, Multiplayer, Agent, & Replay -/

private def testReplacementsLayersMultiplayerAndReplay : Bool :=
  -- 6a. CR 616.1b control change: enters under P1's control -> checks P1's hand, not P0's!
  let gCtrl0 := addToHand (addToHand ampMain ampDragonA ⟨0⟩) ampDragonB ⟨1⟩
  let p1Dragon := (handCardNamed gCtrl0 ⟨1⟩ "Dragon Hatchling B").id
  let gCtrl1 := gCtrl0.createEffect
    (.replacement {
      id := { kind := .entersUnderControl, player := some ⟨1⟩ }
      affectedPlayer := ⟨0⟩
      kind := .entersUnderControl none ⟨1⟩
    } .untilEndOfTurn)
  let gCtrlP := ampCastToReplacement gCtrl1 ⟨0⟩ ampKilnmouthDragon
  let ctrlPromptP1 :=
    match gCtrlP.pending with
    | .chooseReplacement chooser _ => chooser == ⟨1⟩ && ampRevealChoices gCtrlP == #[p1Dragon]
    | _ => false
  let gCtrlDone := Idle.settle (ampPickReveal gCtrlP ⟨1⟩ p1Dragon) 40
  let ctrlChangeOk :=
    ctrlPromptP1 &&
    gCtrlDone.controllerOf (namedPermanent gCtrlDone "Kilnmouth Dragon") == some ⟨1⟩ &&
    (namedPermanent gCtrlDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3
  -- 6b. CR 616.1c Clone copying Kilnmouth Dragon gains Amplify 3 & Dragon subtype and reveals Dragons;
  -- Clone with stack-granted Amplify 2 copying Grizzly Bears keeps stack-granted Amplify with Bear type!
  let gCl0 := addToHand (addPermanent ampMain ampKilnmouthDragon ⟨0⟩ ⟨0⟩) ampDragonA ⟨0⟩
  let clKmId := (namedPermanent gCl0 "Kilnmouth Dragon").id
  let clDId := (handCardNamed gCl0 ⟨0⟩ "Dragon Hatchling A").id
  let gClP1 := ampCastToReplacement gCl0 ⟨0⟩ ampClone
  let gClP2 := mustApply gClP1 ⟨0⟩ (.choosePermanents #[clKmId])
  let gClDone := Idle.settle (ampPickReveal gClP2 ⟨0⟩ clDId) 40
  let gClSt0 := addToHand (addPermanent (addPermanent ampMain ampStaticSpellGrant ⟨0⟩ ⟨0⟩)
    ampBearCard ⟨0⟩ ⟨0⟩) ampBearCard ⟨0⟩
  let clBearBfId := (namedPermanent gClSt0 "Grizzly Bears Test").id
  let clBearHandId := (handCardNamed gClSt0 ⟨0⟩ "Grizzly Bears Test").id
  let gClStP1 := ampCastToReplacement gClSt0 ⟨0⟩ ampClone
  let gClStP2 := mustApply gClStP1 ⟨0⟩ (.choosePermanents #[clBearBfId])
  let gClStDone := Idle.settle (ampPickReveal gClStP2 ⟨0⟩ clBearHandId) 40
  let cloneCopyOk :=
    (gClDone.battlefield.filter (fun o => gClDone.name o == "Kilnmouth Dragon")).any
      (fun o => o.id != clKmId && o.status.counterCount .plusOnePlusOne == 3) &&
    ampRevealChoices gClStP2 == #[clBearHandId] &&
    (gClStDone.battlefield.filter (fun o => gClStDone.name o == "Grizzly Bears Test")).any
      (fun o => o.id != clBearBfId && o.status.counterCount .plusOnePlusOne == 2)
  -- 6c. CR 616.1d Transforming DFCs (CR 712.11a / 712.6d / 712.15):
  -- Back face has Amplify 2 -> entering transformed triggers Amplify; entering front face does not.
  let gDfcBack0 := addToHand (addToHand ampMain ampDragonA ⟨0⟩) ampDfcBackAmplify ⟨0⟩
  let dfcBackCardId := (handCardNamed gDfcBack0 ⟨0⟩ "Quiet Egg").id
  let dfcDId := (handCardNamed gDfcBack0 ⟨0⟩ "Dragon Hatchling A").id
  let (gDfcBackP, _) := gDfcBack0.putOntoBattlefield dfcBackCardId ⟨0⟩ (nightBack := true)
  let gDfcBackDone := Idle.settle (ampPickReveal gDfcBackP ⟨0⟩ dfcDId) 40
  let (gDfcFrontOnly, _) := gDfcBack0.putOntoBattlefield dfcBackCardId ⟨0⟩ (nightBack := false)
  let dfcBackOk :=
    (namedPermanent gDfcBackDone "Awakened Dragon").status.counterCount .plusOnePlusOne == 2 &&
    gDfcFrontOnly.pending == .none &&
    (namedPermanent gDfcFrontOnly "Quiet Egg").status.counterCount .plusOnePlusOne == 0
  -- Front face has Amplify 2, back face is Artifact -> entering transformed skips Amplify.
  let gDfcFr0 := addToHand (addToHand ampMain ampDragonA ⟨0⟩) ampDfcFrontAmplify ⟨0⟩
  let dfcFrId := (handCardNamed gDfcFr0 ⟨0⟩ "Fierce Dragon").id
  let (gDfcFrTrans, _) := gDfcFr0.putOntoBattlefield dfcFrId ⟨0⟩ (nightBack := true)
  let dfcFrontSkipOk :=
    gDfcFrTrans.pending == .none &&
    (namedPermanent gDfcFrTrans "Sleeping Statue").status.counterCount .plusOnePlusOne == 0
  -- 6d. CR 616.1e commutation with enters-tapped, Bloodthirst, and Unleash (no spurious order prompt).
  let gComm0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampCreaturesEnterTapped ⟨0⟩ ⟨0⟩
  let commD := (handCardNamed gComm0 ⟨0⟩ "Dragon Hatchling A").id
  let gCommP := ampCastToReplacement gComm0 ⟨0⟩ ampKilnmouthDragon
  let commCleanPrompt := ampRevealChoices gCommP == #[commD]
  let gCommDone := Idle.settle (ampPickReveal gCommP ⟨0⟩ commD) 40
  -- Bloodthirst 2 + Amplify 1 after damaging opponent: Bloodthirst auto-applies without order prompt!
  let gBt0 := addToHand (addToHand (ampEveryColor ampMain ⟨0⟩ 10) ampDragonA ⟨0⟩) ampBolt ⟨0⟩
  let btD := (handCardNamed gBt0 ⟨0⟩ "Dragon Hatchling A").id
  let boltId := (handCardNamed gBt0 ⟨0⟩ "Bolt Test").id
  let gBtDmg := Idle.settle
    (mustApply (mustApply (mustApply gBt0 ⟨0⟩ (.cast boltId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gBtP := ampCastToReplacement gBtDmg ⟨0⟩ ampBloodthirstAmplify
  let gBtDone := Idle.settle (ampPickReveal gBtP ⟨0⟩ btD) 40
  -- Unleash + Amplify 1: commutes cleanly (Unleash prompt -> Amplify prompt, no order prompt).
  let gUn0 := addToHand ampMain ampDragonA ⟨0⟩
  let unD := (handCardNamed gUn0 ⟨0⟩ "Dragon Hatchling A").id
  let gUnP1 := ampCastToReplacement gUn0 ⟨0⟩ ampUnleashAmplify
  let gUnP2 := mustApply gUnP1 ⟨0⟩ .accept
  let gUnDone := Idle.settle (ampPickReveal gUnP2 ⟨0⟩ unD) 40
  let commTappedOk :=
    commCleanPrompt &&
    (namedPermanent gCommDone "Kilnmouth Dragon").status.tapped &&
    (namedPermanent gCommDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 3 &&
    ampRevealChoices gBtP == #[btD] &&
    (namedPermanent gBtDone "Bloodthirsty Amplifier").status.counterCount .plusOnePlusOne == 3 &&
    ampRevealChoices gUnP2 == #[unD] &&
    (namedPermanent gUnDone "Unleashed Amplifier").status.counterCount .plusOnePlusOne == 2
  -- 6e. CR 616.1g Doubling Season + Hardened Scales (non-commuting order choice, single reveal batch!)
  -- and single Hardened Scales application across dual Amplify instances (1 + 1 = 2 -> +1 = 3).
  let gHsDs0 := addPermanent (addPermanent (addToHand ampMain ampDragonA ⟨0⟩)
    ampHardenedScales ⟨0⟩ ⟨0⟩) ampDoublingSeason ⟨0⟩ ⟨0⟩
  let hsDsD := (handCardNamed gHsDs0 ⟨0⟩ "Dragon Hatchling A").id
  let evHsDs := gHsDs0.events.size
  let gHsDsP1 := ampCastToReplacement gHsDs0 ⟨0⟩ ampKilnmouthDragon
  -- Reveal Dragon -> CR 701.20a reveal happens IMMEDIATELY before the CR 616.1g choice between
  -- Hardened Scales (+1 -> 4, x2 -> 8) and Doubling Season (x2 -> 6, +1 -> 7), and stays
  -- recorded even if entry is later abandoned!
  let gHsDsP2 := ampPickReveal gHsDsP1 ⟨0⟩ hsDsD
  let revealedBefore616gChoice :=
    !onBattlefield gHsDsP2 "Kilnmouth Dragon" &&
    ampRevealEventsSince gHsDsP2 evHsDs == #[(⟨0⟩, #[hsDsD])] &&
    ampRevealEventsSince (gHsDsP2.concede ⟨0⟩) evHsDs == #[(⟨0⟩, #[hsDsD])]
  let has616gChoice :=
    match gHsDsP2.pending with
    | .chooseReplacement _ cs => cs.size == 2
    | _ => false
  let hsChoice? :=
    match gHsDsP2.pending with
    | .chooseReplacement _ cs =>
      cs.find? (fun c => c.object.any (fun sid => (gHsDsP2.findObject? sid).any (·.name == "Hardened Scales Test")))
    | _ => none
  let gHsDsDone :=
    match hsChoice? with
    | some rid => Idle.settle (mustApply gHsDsP2 ⟨0⟩ (.chooseReplacement rid)) 40
    | none => gHsDsP2
  let hsDsOk :=
    revealedBefore616gChoice &&
    has616gChoice &&
    (namedPermanent gHsDsDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 8 &&
    ampRevealEventsSince gHsDsDone evHsDs == #[(⟨0⟩, #[hsDsD])] &&
    ampRevealBeforeEntry gHsDsDone evHsDs "Kilnmouth Dragon"
  -- Single Hardened Scales across dual Amplify (`Amplify 1` + `Amplify 1`, 1 revealed each -> 2 raw -> 3 final).
  let gHsDual0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampHardenedScales ⟨0⟩ ⟨0⟩
  let hsDualD := (handCardNamed gHsDual0 ⟨0⟩ "Dragon Hatchling A").id
  let gHsDual1 := ampPickReveal (ampCastToReplacement gHsDual0 ⟨0⟩ ampDupAmplify) ⟨0⟩ hsDualD
  let gHsDualDone := Idle.settle (ampPickReveal gHsDual1 ⟨0⟩ hsDualD) 40
  let hsDualSingleOk :=
    (namedPermanent gHsDualDone "Twin Amplify Dragon").status.counterCount .plusOnePlusOne == 3
  -- Hardened Scales does NOT add counters when 0 cards are revealed (CR 122.6).
  let gHsZero := Idle.settle (ampPickDone (ampCastToReplacement gHsDual0 ⟨0⟩ ampKilnmouthDragon) ⟨0⟩) 40
  let hsZeroOk :=
    (namedPermanent gHsZero "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  -- 6f. CR 101.2 Solemnity: still allows revealing a Dragon from hand, but places 0 +1/+1 counters!
  let gSol0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampSolemnity ⟨0⟩ ⟨0⟩
  let solD := (handCardNamed gSol0 ⟨0⟩ "Dragon Hatchling A").id
  let evSol := gSol0.events.size
  let gSolDone := Idle.settle (ampPickReveal (ampCastToReplacement gSol0 ⟨0⟩ ampKilnmouthDragon) ⟨0⟩ solD) 40
  let solemnityOk :=
    (namedPermanent gSolDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0 &&
    ampRevealEventsSince gSolDone evSol == #[(⟨0⟩, #[solD])]
  -- 6g. CR 614.12 Dress Down / loseKeywords / cantHaveKeywords suppress Amplify before entry!
  let gDd0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampDressDown ⟨0⟩ ⟨0⟩
  let gDdDone := ampCastToReplacement gDd0 ⟨0⟩ ampKilnmouthDragon
  let gLk0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampLoseAmplify ⟨0⟩ ⟨0⟩
  let gLkDone := ampCastToReplacement gLk0 ⟨0⟩ ampKilnmouthDragon
  let gCh0 := addPermanent (addToHand ampMain ampDragonA ⟨0⟩) ampCantHaveAmplify ⟨0⟩ ⟨0⟩
  let gChDone := ampCastToReplacement gCh0 ⟨0⟩ ampKilnmouthDragon
  let removalLookaheadOk :=
    gDdDone.pending == .none &&
    (namedPermanent gDdDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0 &&
    gLkDone.pending == .none &&
    (namedPermanent gLkDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0 &&
    gChDone.pending == .none &&
    (namedPermanent gChDone "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  -- 6h. Layer 6 static grants, predicates ("with"/"without amplify"), Max speed (CR 702.178a–b),
  -- Morph face-down masking (CR 708.2a), and Phasing (CR 702.26b,d).
  let gL6 := addPermanent (addPermanent (addPermanent ampMain ampKilnmouthDragon ⟨0⟩ ⟨0⟩)
    ampBearCard ⟨0⟩ ⟨0⟩) ampWithPred ⟨0⟩ ⟨0⟩
  let gL6 := addPermanent gL6 ampWithoutPred ⟨0⟩ ⟨0⟩
  let predOk :=
    gL6.hasAmplify (namedPermanent gL6 "Kilnmouth Dragon") &&
    !gL6.hasAmplify (namedPermanent gL6 "Grizzly Bears Test") &&
    gL6.power (namedPermanent gL6 "Kilnmouth Dragon") == 6 &&
    gL6.power (namedPermanent gL6 "Grizzly Bears Test") == 3
  -- Max speed — Amplify 2: inactive at speed 3 (no prompt), active at speed 4 (+2 counters)!
  let gMsLow := ampCastToReplacement (ampWithSpeed (addToHand ampMain ampDragonA ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ ampMaxSpeedCard
  let gMsHigh0 := ampWithSpeed (addToHand ampMain ampDragonA ⟨0⟩) ⟨0⟩ 4
  let msD := (handCardNamed gMsHigh0 ⟨0⟩ "Dragon Hatchling A").id
  let gMsHigh := Idle.settle (ampPickReveal (ampCastToReplacement gMsHigh0 ⟨0⟩ ampMaxSpeedCard) ⟨0⟩ msD) 40
  let maxSpeedOk :=
    gMsLow.pending == .none &&
    (namedPermanent gMsLow "Speedy Dragon").status.counterCount .plusOnePlusOne == 0 &&
    (namedPermanent gMsHigh "Speedy Dragon").status.counterCount .plusOnePlusOne == 2
  -- Morph face-down entry masks Amplify & creature types (CR 708.2a): no prompt, 0 counters.
  let gMo0 := addToHand (addToHand (ampEveryColor ampMain ⟨0⟩ 10) ampMorphDragon ⟨0⟩) ampDragonA ⟨0⟩
  let moId := (handCardNamed gMo0 ⟨0⟩ "Morph Amplify Dragon").id
  let gMoCast := mustApply (mustApply (mustApply gMo0 ⟨0⟩ (.cast moId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMoDone := Idle.settle gMoCast 40
  let morphObj? := gMoDone.battlefield.find? (·.status.faceDown)
  let morphOk :=
    morphObj?.any (fun o => !gMoDone.hasAmplify o && o.status.counterCount .plusOnePlusOne == 0)
  -- Phasing out & back in (CR 702.26b,d): preserves Amplify counters and does NOT re-trigger Amplify!
  let kmPhObj := namedPermanent gCommDone "Kilnmouth Dragon"
  let gPhOut := gCommDone.phaseOutPermanents #[kmPhObj]
  let gPhIn := ampNextStepOf gPhOut ⟨0⟩ .precombatMain
  let phasingOk :=
    (gPhOut.object! kmPhObj.id).status.phasedOut &&
    !(gPhIn.object! kmPhObj.id).status.phasedOut &&
    (gPhIn.object! kmPhObj.id).status.counterCount .plusOnePlusOne == 3
  -- 6i. CR 704.5q `-1/-1` counter annihilation after Amplify counters.
  let kmAnnId := (namedPermanent gCommDone "Kilnmouth Dragon").id
  let gAnn0 := addToHand (ampEveryColor gCommDone ⟨0⟩ 4) ampMinusCounters ⟨0⟩
  let blightId := (handCardNamed gAnn0 ⟨0⟩ "Blight Test").id
  let gAnn := Idle.settle
    (mustApply (mustApply (mustApply gAnn0 ⟨0⟩ (.cast blightId)) ⟨0⟩ (.target (.permanent kmAnnId))) ⟨0⟩ .pay) 40
  let annihilateOk :=
    (namedPermanent gAnn "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent gAnn "Kilnmouth Dragon").status.counterCount .minusOneMinusOne == 0
  -- 6j. 3-player FFA CR 800.4a departure mid-Amplify prompt & Two-Headed Giant CR 810.5 hand isolation.
  let g3 := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
  let p30 := g3.activePlayer
  let g3 := addToHand g3 ampDragonA p30
  let g3P := ampCastToReplacement g3 p30 ampKilnmouthDragon
  let g3Concede := g3P.concede p30
  let ffaDepartureOk := !(g3Concede.stillInGame p30)
  let g2hg := skipTo miniTwoHeadedGiant .precombatMain 60
  let pA := g2hg.activePlayer
  let pMate := (g2hg.livingPlayers.find? fun pl => pl.id != pA && g2hg.areTeammates pA pl.id).get!.id
  let g2hg := emptyHand (emptyHand (emptyHand (emptyHand g2hg ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩
  -- Teammate holds a Dragon, caster holds no Dragons -> CR 810.5 isolates hands!
  let g2hg := addToHand g2hg ampDragonA pMate
  let g2hgRes := ampCastToReplacement g2hg pA ampKilnmouthDragon
  let thgIsolationOk :=
    g2hgRes.pending == .none &&
    (namedPermanent g2hgRes "Kilnmouth Dragon").status.counterCount .plusOnePlusOne == 0
  -- 6k. `Agent.choose` terminates cleanly on Amplify prompt, and `Game.replayEvents` is deterministic.
  let gAg0 := addToHand ampMain ampDragonA ⟨0⟩
  let gAgP := ampCastToReplacement gAg0 ⟨0⟩ ampKilnmouthDragon
  let agentOk :=
    match Agent.choose gAgP ⟨0⟩ with
    | some act =>
      match gAgP.apply ⟨0⟩ act with
      | .ok gAgNext =>
        let gAgDone := Idle.settle gAgNext 40
        onBattlefield gAgDone "Kilnmouth Dragon" &&
          Game.replayEvents gAgDone.events == gAgDone
      | .error _ => false
    | none => false
  let replayOk := Game.replayEvents gHsDsDone.events == gHsDsDone
  ctrlChangeOk && cloneCopyOk && dfcBackOk && dfcFrontSkipOk && commTappedOk &&
    hsDsOk && hsDualSingleOk && hsZeroOk && solemnityOk && removalLookaheadOk &&
    predOk && maxSpeedOk && morphOk && phasingOk && annihilateOk && ffaDepartureOk &&
    thgIsolationOk && agentOk && replayOk

#guard testReplacementsLayersMultiplayerAndReplay

end Mtg.Engine.Tests.Amplify
