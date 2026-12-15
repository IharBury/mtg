import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander

/-! ## Consolidated from `Bloodthirst.lean` -/

section
/-!
# Bloodthirst (CR 702.54)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.54 (`702.54a`, `702.54b`, `702.54c`):
- Parser, AST, `CountedKeyword.bloodthirst`, `MechanicKeyword.bloodthirstX`, `KeywordTag`,
  `KeywordAbility.isCumulative`, `KeywordAbility.isBloodthirst`, `KeywordAbility.hasBloodthirst`,
  `KeywordAbility.bloodthirstValues`, `KeywordAbility.bloodthirstXCount`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity
  (CR 612.1 / 612.2 / 207.2a / 702.1), CR 122.1b non-keyword-counter guard, negative parse
  guards (word numbers, bare `Bloodthirst`, negative counts, `Bloodthirst Y`), and
  `renderFullOracle` structural `BEq CardDef` round-trips across standalone, reminder-text,
  inline, duplicate/mixed, noncreature, transforming DFC, Morph, static/global/tribal/
  Equipment/Aura/token/mechanic-label (`Max speed —`, `Solved —`, `∞ —`)/Backup/temporary,
  triggered stack-spell (*Bloodlord of Vaasgoth*), static spell (`"Creature spells you cast
  have bloodthirst 2."`), keyword-predicate (`with` / `without bloodthirst` matching BOTH
  `Bloodthirst N` and `Bloodthirst X`, plus `with bloodthirst X`), `loseKeywords`, and
  `cantHaveKeywords` Oracle forms
- CR 702.54a core `Bloodthirst N` semantics:
  - Enters with `0` `+1/+1` counters when no opponent was dealt damage this turn
  - Enters with `N` `+1/+1` counters (fixed `N`, independent of damage amount) after combat or
    noncombat damage to an opponent this turn, and resets on subsequent turns
  - Non-qualifying guards: self-damage, non-damage life loss (`lose N life`, paying life,
    Afflict CR 702.130), fully prevented damage (CR 120.8 / protection / prevention), damage to
    an opponent's creature or planeswalker (CR 120.3), and damage dealt after entry
  - Qualifying edge-case damage: opponent self-damage, Infect damage to a player (CR 702.90a),
    damage while `lifeTotalCantChange` or `cantLoseLife` (CR 119.8), partially prevented damage,
    and damage dealt earlier during the same spell's resolution
  - `Bloodthirst 0` places no counters and does NOT trigger `"one or more"` counter replacements
  - `0/0` Bloodthirst creature survives as `N/N` when enabled and dies to CR 704.5f SBA when not
  - CR 122.6 `+1/+1` counter-placement trigger reaction and post-Bloodthirst ETB P/T visibility
  - Non-cast entry paths: graveyard reanimation, blink (CR 400.7), token creation, Flash on an
    opponent's turn, and noncreature permanents (Artifact / Enchantment per CR 702.54a)
- CR 702.54b `Bloodthirst X` semantics:
  - Enters with `X` `+1/+1` counters equal to total damage opponents have been dealt this turn
  - Zero opponent damage (`X = 0`, no `"one or more"` replacement), single damage packet,
    cumulative multi-packet combat + noncombat damage, replacement-modified damage (doubled /
    partially prevented), Infect + `lifeTotalCantChange` + opponent self-damage summation,
    exclusion of self-damage / non-damage life loss / permanent damage / prevented damage /
    previous-turn damage, and `0/0` survival boundary
- CR 702.54c cumulative multiple instances & CR 400.7a–b stack spell grants:
  - Printed duplicates (`Bloodthirst 2, Bloodthirst 2`), mixed (`Bloodthirst 1, Bloodthirst 3`,
    `Bloodthirst 2, Bloodthirst 0`), duplicate `Bloodthirst X`, mixed `Bloodthirst 2` +
    `Bloodthirst X`, and printed + battlefield static lord stacking
  - CR 400.7a *Bloodlord of Vaasgoth* (`"Whenever you cast a Vampire creature spell, it gains
    bloodthirst 3."`): single & dual triggers stacking with printed Bloodthirst, non-Vampire
    exclusion, persistence of granted `bloodthirst 3` on the battlefield after resolution, and
    exact CR 613.7a timestamp ordering against *Dress Down* / *Humility* (trigger resolved after
    *Dress Down* wins; *Dress Down* flashed in after trigger strips it)
  - CR 400.7b static spell grant (`"Creature spells you cast have bloodthirst 2."`, respecting
    pre-resolution removal of the static source) and one-shot next-spell grant
- CR 614.12 / 616.1 ETB & counter-replacement interactions:
  - CR 616.1b control-change ETB (`entersUnderControl`): evaluates opponents of the entering
    controller rather than the owner
  - CR 616.1c *Clone* copying a Bloodthirst permanent (inherits Bloodthirst) and a Bloodthirst
    permanent copying a vanilla permanent (loses Bloodthirst)
  - CR 616.1d transforming DFCs (CR 712.11a / 712.15): front-face vs. back-face entry and
    non-re-triggering on battlefield transformation
  - CR 616.1g counter replacements (*Doubling Season*, *Doc Samson* applying ONCE across
    cumulative Bloodthirst instances per CR 122.6 / 616.1g, non-commuting *Doc Samson* +
    *Doubling Season* interactive ordering, `cantHaveCountersPutOn` / *Solemnity*, coexistence
    with `Graft`, `Modular`, and printed enters-with `+1/+1` counters without `ReplacementId`
    collision, and CR 704.5q `-1 / -1` counter annihilation)
- Layers 1a/3/6, Morph (CR 708), Phasing (CR 702.26), non-battlefield zones (CR 113.6 / 702.178b),
  multiplayer (3-player FFA incl. CR 800.4i departed opponents & Two-Headed Giant CR 102.3 /
  810.9), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Bloodthirst
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def btMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def btEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def btRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def btIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def btPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def btCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := btPassTo g p
  let g1 := addToHand (btEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 50

private def btCastTargetPlayer (g : Game) (p : PlayerId) (card : CardDef)
    (target : PlayerId) : Game :=
  let g0 := btPassTo g p
  let g1 := addToHand (btEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.player target))) p .pay) 50

private def btCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := btPassTo g p
  let g1 := addToHand (btEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 50

private def btAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "btAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def btAdvanceToSecondMain (g : Game) : Game :=
  skipTo g .postcombatMain 80

private def btResolveToReplacement (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g 30

private def btBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

private def btGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def btEnterPermanent (g : Game) (card : CardDef) (ctrl : PlayerId) : Game :=
  let (g1, obj) := g.allocObject card ctrl (.outside ctrl) none
  let (g2, _) := g1.putOntoBattlefield obj.id ctrl (summoningSick := false)
  g2

private def btLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def btDealCombatTo (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let g2 := mustApply g1 g1.activePlayer (.declareAttackers attackerIds (some defender))
  let g3 := skipToPending g2 .declareBlockers 20
  let g4 := mustApply g3 g3.priority (.declareBlockers #[])
  btAdvanceToSecondMain g4

-- Core Bloodthirst test fixtures
private def btPitSkulk : CardDef :=
  fromOracle [
    "Skarrgan Pit-Skulk Test", "{G}", "Creature — Human Warrior", "1/1",
    "Bloodthirst 1 (If an opponent was dealt damage this turn, this creature enters with a +1/+1 counter on it.)"
  ]

private def btBloodthirst2 : CardDef :=
  fromOracle [
    "Gorehorn Minotaurs Test", "{2}{R}{R}", "Creature — Minotaur Warrior", "3/3",
    "Bloodthirst 2"
  ]

private def btBloodthirst3 : CardDef :=
  fromOracle [
    "Furyborn Vanguard Test", "{3}{R}", "Creature — Dragon", "2/2",
    "Flying",
    "Bloodthirst 3"
  ]

private def btBloodthirst0 : CardDef :=
  fromOracle [
    "Calm Thirst Hound Test", "{1}{R}", "Creature — Dog", "2/2",
    "Bloodthirst 0"
  ]

private def btZeroZeroBt2 : CardDef :=
  fromOracle [
    "Bloodborn Ooze Test", "{1}{G}", "Creature — Ooze", "0/0",
    "Bloodthirst 2"
  ]

private def btZeroZeroBtX : CardDef :=
  fromOracle [
    "Bloodborn Hydra Test", "{2}{G}", "Creature — Hydra", "0/0",
    "Bloodthirst X"
  ]

private def btWoodKin : CardDef :=
  fromOracle [
    "Petrified Wood-Kin Test", "{6}{G}", "Creature — Elemental Warrior", "3/3",
    "Bloodthirst X (This creature enters with X +1/+1 counters on it, where X is the total damage your opponents have been dealt this turn.)"
  ]

private def btInlineBtX : CardDef :=
  fromOracle [
    "Feral Bloodhunter Test", "{3}{R}{G}", "Creature — Beast", "2/2",
    "Trample, bloodthirst X"
  ]

private def btFlashBt2 : CardDef :=
  fromOracle [
    "Ambush Bloodstalker Test", "{1}{G}", "Creature — Wolf", "2/2",
    "Flash",
    "Bloodthirst 2"
  ]

private def btNoncreatureArtifact : CardDef :=
  fromOracle [
    "Crimson Chalice Test", "{2}", "Artifact",
    "Bloodthirst 2"
  ]

private def btNoncreatureEnchantmentX : CardDef :=
  fromOracle [
    "Sanguine Shrine Test", "{2}{R}", "Enchantment",
    "Bloodthirst X"
  ]

private def btDupBt2 : CardDef :=
  fromOracle [
    "Twin-Thirst Ravager Test", "{3}{R}", "Creature — Giant", "2/2",
    "Bloodthirst 2",
    "Bloodthirst 2"
  ]

private def btMixedBt13 : CardDef :=
  fromOracle [
    "Split-Thirst Ravager Test", "{3}{R}", "Creature — Beast", "2/2",
    "Bloodthirst 1, bloodthirst 3"
  ]

private def btBt2And0 : CardDef :=
  fromOracle [
    "Hollow-Thirst Beast Test", "{2}{R}", "Creature — Beast", "2/2",
    "Bloodthirst 2",
    "Bloodthirst 0"
  ]

private def btDupBtX : CardDef :=
  fromOracle [
    "Double-X Bloodkin Test", "{4}{G}", "Creature — Elemental", "1/1",
    "Bloodthirst X, bloodthirst X"
  ]

private def btMixedBt2AndX : CardDef :=
  fromOracle [
    "Hybrid Bloodkin Test", "{4}{R}{G}", "Creature — Dragon", "2/2",
    "Bloodthirst 2",
    "Bloodthirst X"
  ]

private def btBloodlordOfVaasgoth : CardDef :=
  fromOracle [
    "Bloodlord of Vaasgoth Test", "{3}{B}{B}", "Creature — Vampire Warrior", "3/3",
    "Flying",
    "Bloodthirst 3",
    "Whenever you cast a Vampire creature spell, it gains bloodthirst 3."
  ]

private def btVanillaVampire : CardDef :=
  fromOracle ["Child of Night Bt Test", "{1}{B}", "Creature — Vampire", "2/1"]

private def btPrintedBt1Vampire : CardDef :=
  fromOracle [
    "Frenzied Vampire Bt Test", "{2}{B}", "Creature — Vampire", "2/2",
    "Bloodthirst 1"
  ]

private def btVanillaBear : CardDef :=
  fromOracle ["Vanilla Bear Bt Test", "{1}{G}", "Creature — Bear", "2/2"]

private def btStaticLordBt3 : CardDef :=
  fromOracle [
    "Bloodrage Banner Test", "{2}{R}", "Enchantment",
    "Creatures you control have bloodthirst 3."
  ]

private def btStaticSpellGrantBt2 : CardDef :=
  fromOracle [
    "Bloodforge Nexus Test", "{2}{R}", "Enchantment",
    "Creature spells you cast have bloodthirst 2."
  ]

private def btNextSpellGrantBt3 : CardDef :=
  fromOracle [
    "Blood Chant Test", "{R}", "Sorcery",
    "The next creature spell you cast this turn has bloodthirst 3."
  ]

private def btEquipmentBt2 : CardDef :=
  fromOracle [
    "Bloodthirst Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has bloodthirst 2.",
    "Equip {1}"
  ]

private def btAuraBtX : CardDef :=
  fromOracle [
    "Bloodthirst Mantle Test", "{1}{R}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has bloodthirst X."
  ]

private def btTokenMakerBt2 : CardDef :=
  fromOracle [
    "Blood Summoning Test", "{2}{R}", "Sorcery",
    "Create a 2/2 red Goblin creature token with bloodthirst 2."
  ]

private def btTokenMakerBtX : CardDef :=
  fromOracle [
    "Sanguine Summoning Test", "{3}{G}", "Sorcery",
    "Create a 1/1 green Elemental creature token with bloodthirst X."
  ]

private def btMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Bloodkin Test", "{2}{R}", "Creature — Pilot", "2/2",
    "Max speed — Bloodthirst 2"
  ]

private def btSolvedCase : CardDef :=
  fromOracle [
    "Case of the Blood Hunt Test", "{1}{R}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Bloodthirst 2"
  ]

private def btInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Bloodkin Test", "{2}{R}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Bloodkin Test.",
    "∞ — Bloodthirst 2"
  ]

private def btBackupCard : CardDef :=
  fromOracle [
    "Bloodthirst Mentor Test", "{3}{G}", "Creature — Human Warrior", "2/2",
    "Backup 1",
    "Bloodthirst 2"
  ]

private def btTempGrantBt2 : CardDef :=
  fromOracle [
    "Blood Surge Test", "{1}{R}", "Instant",
    "Creatures you control gain bloodthirst 2 until end of turn."
  ]

private def btEmblemBt2 : CardDef :=
  fromOracle [
    "Blood Emblem Test", "{2}{R}", "Sorcery",
    "You get an emblem with \"Creatures you control have bloodthirst 2.\""
  ]

private def btSelfSpellGrantCreature : CardDef :=
  fromOracle [
    "Bloodforge Shaman Test", "{2}{R}", "Creature — Shaman", "2/2",
    "Creature spells you cast have bloodthirst 2."
  ]

private def btPredBuff : CardDef :=
  fromOracle [
    "Thirst Banner Test", "{2}{R}", "Enchantment",
    "Creatures with bloodthirst get +1/+1."
  ]

private def btPredXBuff : CardDef :=
  fromOracle [
    "Primal Thirst Banner Test", "{2}{G}", "Enchantment",
    "Creatures with bloodthirst X get +2/+2."
  ]

private def btPredDepLifelink : CardDef :=
  fromOracle [
    "Thirst Shrine Test", "{2}{W}", "Enchantment",
    "Creatures with bloodthirst have lifelink."
  ]

private def btWithoutCantBlock : CardDef :=
  fromOracle [
    "Thirst Barrier Test", "{2}{R}", "Enchantment",
    "Creatures without bloodthirst can't block."
  ]

private def btLoseBt2 : CardDef :=
  fromOracle [
    "Calm Blood2 Test", "{U}", "Instant",
    "Target creature loses bloodthirst 2 until end of turn."
  ]

private def btLoseBtX : CardDef :=
  fromOracle [
    "Calm BloodX Test", "{U}", "Instant",
    "Target creature loses bloodthirst X until end of turn."
  ]

private def btCantHaveBt2 : CardDef :=
  fromOracle [
    "Blood Seal2 Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have bloodthirst 2."
  ]

private def btCantHaveBtX : CardDef :=
  fromOracle [
    "Blood SealX Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have bloodthirst X."
  ]

private def btStaticLoseBt2 : CardDef :=
  fromOracle [
    "Pacify Thirst2 Test", "{2}{W}", "Enchantment",
    "Creatures lose bloodthirst 2."
  ]

private def btDressDown : CardDef :=
  fromOracle [
    "Dress Down Bt Test", "{1}{U}", "Enchantment",
    "Flash",
    "Creatures lose all abilities."
  ]

private def btMorphBt2 : CardDef :=
  fromOracle [
    "Veiled Bloodhound Test", "{2}{R}", "Creature — Dog", "2/2",
    "Bloodthirst 2",
    "Morph {1}{R}"
  ]

private def btDfcFrontBt2 : CardDef :=
  fromOracle [
    "Shifting Bloodwolf Test", "{2}{R}", "Creature — Wolf", "2/2",
    "Bloodthirst 2",
    "//",
    "Moonlit Bloodbeast Test", "Creature — Werewolf", "4/4",
    "Color indicator: Red"
  ]

private def btDfcBackBt2 : CardDef :=
  fromOracle [
    "Calm Bloodscout Test", "{1}{R}", "Creature — Human", "2/2",
    "//",
    "Raging Bloodavatar Test", "Creature — Avatar", "4/4",
    "Color indicator: Red",
    "Bloodthirst 2"
  ]

-- Support / interaction fixtures
private def btShock1 : CardDef :=
  fromOracle [
    "Ping Spark Bt Test", "{R}", "Instant",
    "Ping Spark Bt Test deals 1 damage to any target."
  ]

private def btBolt3 : CardDef :=
  fromOracle [
    "Bolt Strike Bt Test", "{R}", "Instant",
    "Bolt Strike Bt Test deals 3 damage to any target."
  ]

private def btEachOpp2 : CardDef :=
  fromOracle [
    "Flame Wave Bt Test", "{1}{R}", "Sorcery",
    "Flame Wave Bt Test deals 2 damage to each opponent."
  ]

private def btLoseLife3 : CardDef :=
  fromOracle [
    "Drain Thought Bt Test", "{1}{B}", "Sorcery",
    "Target player loses 3 life."
  ]

private def btAfflictAttacker : CardDef :=
  fromOracle [
    "Afflict Scout Bt Test", "{1}{B}", "Creature — Zombie", "1/2",
    "Afflict 2"
  ]

private def btInfectAttacker : CardDef :=
  fromOracle [
    "Blight Striker Bt Test", "{1}{G}", "Creature — Phyrexian Elf", "2/2",
    "Infect"
  ]

private def btCombatAttacker2 : CardDef :=
  fromOracle ["Haste Striker Bt Test", "{1}{R}", "Creature — Goblin", "2/2", "Haste"]

private def btPlaneswalker : CardDef :=
  fromOracle [
    "Target Walker Bt Test", "{2}{R}", "Legendary Planeswalker — Chandra", "4",
    "[+1]: You gain 1 life."
  ]

private def btLifeCantChange : CardDef :=
  fromOracle [
    "Emperion Lock Bt Test", "{4}", "Artifact Creature — Golem", "4/4",
    "Your life total can't change."
  ]

private def btCantLoseLife : CardDef :=
  fromOracle [
    "Trove Shield Bt Test", "{2}{W}", "Enchantment",
    "You can't lose life."
  ]

private def btPreventAllPlayer : CardDef :=
  fromOracle [
    "Safe Haven Bt Test", "{W}", "Instant",
    "Prevent all damage that would be dealt to you this turn."
  ]

private def btPreventNext2 : CardDef := {
  name := "Healing Ward Bt Test"
  manaCost := ManaCost.ofColor .white
  types := #[.instant]
  spellAbility := some {
    effect := {
      body := .installEffect (.applyReplacement .untilEndOfTurn
        (.preventDamageToPlayer .you (some (.const 2)))) } }
}

private def btDamageDoubler : CardDef :=
  fromOracle [
    "Furnace Bt Test", "{3}{R}", "Enchantment",
    "If a source you control would deal damage to a permanent or player, it deals double that damage instead."
  ]

private def btSameSpellDamageAndPut : CardDef :=
  fromOracle [
    "Blood Ambush Bt Test", "{2}{R}", "Sorcery",
    "Blood Ambush Bt Test deals 2 damage to target opponent. Then you may put a creature card from your hand onto the battlefield."
  ]

private def btDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Bt Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def btDocSamson : CardDef :=
  fromOracle [
    "Doc Samson Bt Test", "{2}{G}", "Creature — Human Scientist", "3/3",
    "If you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead."
  ]

private def btSolemnity : CardDef :=
  fromOracle [
    "Solemnity Bt Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def btBloodthirstAndGraft : CardDef :=
  fromOracle [
    "Grafted Bloodkin Test", "{3}{G}", "Creature — Mutant", "0/0",
    "Bloodthirst 2",
    "Graft 2"
  ]

private def btBloodthirstAndModular : CardDef :=
  fromOracle [
    "Modular Bloodbot Test", "{3}", "Artifact Creature — Construct", "0/0",
    "Bloodthirst 2",
    "Modular 1"
  ]

private def btBloodthirstAndPrinted : CardDef :=
  fromOracle [
    "Bonus Bloodkin Test", "{2}{G}", "Creature — Beast", "1/1",
    "Bloodthirst 2",
    "Bonus Bloodkin Test enters with a +1/+1 counter on it."
  ]

private def btMinusOneGlobal : CardDef :=
  fromOracle [
    "Blight Aura Bt Test", "{2}{B}", "Enchantment",
    "Creatures enter with an additional -1/-1 counter on them."
  ]

private def btCounterWatcher : CardDef :=
  fromOracle [
    "Counter Bell Bt Test", "{1}{G}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 3 life."
  ]

private def btFerociousEtbWatcher : CardDef :=
  fromOracle [
    "Ferocious Bell Bt Test", "{2}{G}", "Enchantment",
    "Whenever a creature you control with power 4 or greater enters, you gain 4 life."
  ]

private def btReanimate : CardDef :=
  fromOracle [
    "Unearth Return Bt Test", "{1}{B}", "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def btBlink : CardDef :=
  fromOracle [
    "Blink Flash Bt Test", "{W}", "Instant",
    "Exile target creature, then return it to the battlefield under its owner's control."
  ]

private def btClone : CardDef :=
  fromOracle [
    "Clone Bt Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Clone Bt Test enter as a copy of any creature on the battlefield."
  ]

private def btBloodthirstClone : CardDef :=
  fromOracle [
    "Thirsty Clone Bt Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "Bloodthirst 2",
    "You may have Thirsty Clone Bt Test enter as a copy of any creature on the battlefield."
  ]

private def btTokenCopySpell : CardDef :=
  fromOracle [
    "Copy Spark Bt Test", "{2}{U}", "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

private def btPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Bt Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def btDestroyPerm : CardDef :=
  fromOracle [
    "Disenchant Bt Test", "{1}{W}", "Instant",
    "Destroy target enchantment."
  ]

/-! ### 1. Parser, AST, `CountedKeyword.bloodthirst`, `MechanicKeyword.bloodthirstX` & Round-Trips -/

#guard
  let kwAstOk :=
    CountedKeyword.bloodthirst.oracleName == "bloodthirst" &&
    CountedKeyword.ofOracle? "bloodthirst" == some .bloodthirst &&
    CountedKeyword.bloodthirst.isCumulative &&
    MechanicKeyword.bloodthirstX.oracleName == "bloodthirst X" &&
    MechanicKeyword.ofName? "bloodthirst X" == some .bloodthirstX &&
    MechanicKeyword.ofName? "bloodthirst x" == some .bloodthirstX &&
    MechanicKeyword.bloodthirstX.isCumulative &&
    (Keyword.bloodthirst 2).isCumulative &&
    Keyword.bloodthirstX.isCumulative &&
    KeywordAbility.isBloodthirst (Keyword.bloodthirst 0) &&
    KeywordAbility.isBloodthirst (Keyword.bloodthirst 3) &&
    KeywordAbility.isBloodthirst Keyword.bloodthirstX &&
    !KeywordAbility.isBloodthirst Keyword.flying &&
    (Keyword.bloodthirst 2).matchesTag (.param (.counted .bloodthirst)) &&
    Keyword.bloodthirstX.matchesTag (.param (.counted .bloodthirst)) &&
    Keyword.bloodthirstX.matchesTag (.simple (.mechanic .bloodthirstX)) &&
    !(Keyword.bloodthirst 2).matchesTag (.simple (.mechanic .bloodthirstX)) &&
    KeywordTag.ofOracle? "bloodthirst" == some (.param (.counted .bloodthirst)) &&
    KeywordTag.ofOracle? "bloodthirst X" == some (.simple (.mechanic .bloodthirstX)) &&
    KeywordTag.ofOracle? "bloodthirst x" == some (.simple (.mechanic .bloodthirstX)) &&
    KeywordAbility.expand (Keyword.bloodthirst 2) == ExpandedKeyword.empty &&
    KeywordAbility.expand Keyword.bloodthirstX == ExpandedKeyword.empty &&
    KeywordAbility.merge #[Keyword.bloodthirst 2] #[Keyword.bloodthirst 2] ==
      #[Keyword.bloodthirst 2, Keyword.bloodthirst 2] &&
    KeywordAbility.merge #[Keyword.bloodthirstX] #[Keyword.bloodthirstX] ==
      #[Keyword.bloodthirstX, Keyword.bloodthirstX] &&
    KeywordAbility.bloodthirstValues #[Keyword.flying, Keyword.bloodthirst 1, Keyword.bloodthirstX, Keyword.bloodthirst 3] == #[1, 3] &&
    KeywordAbility.bloodthirstXCount #[Keyword.bloodthirstX, Keyword.bloodthirst 2, Keyword.bloodthirstX] == 2 &&
    CounterKind.all.all (fun k =>
      k.grantedKeyword? != some (Keyword.bloodthirst 1) && k.grantedKeyword? != some Keyword.bloodthirstX) &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf, .replaceColorWord .red .blue] (Keyword.bloodthirst 2) ==
      Keyword.bloodthirst 2 &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf, .replaceColorWord .red .blue] Keyword.bloodthirstX ==
      Keyword.bloodthirstX
  let parsedOk :=
    btPitSkulk.keywords == #[Keyword.bloodthirst 1] &&
    btBloodthirst2.keywords == #[Keyword.bloodthirst 2] &&
    btBloodthirst3.keywords == #[Keyword.flying, Keyword.bloodthirst 3] &&
    btBloodthirst0.keywords == #[Keyword.bloodthirst 0] &&
    btWoodKin.keywords == #[Keyword.bloodthirstX] &&
    btInlineBtX.keywords == #[Keyword.trample, Keyword.bloodthirstX] &&
    btDupBt2.keywords == #[Keyword.bloodthirst 2, Keyword.bloodthirst 2] &&
    btMixedBt13.keywords == #[Keyword.bloodthirst 1, Keyword.bloodthirst 3] &&
    btDupBtX.keywords == #[Keyword.bloodthirstX, Keyword.bloodthirstX] &&
    btMixedBt2AndX.keywords == #[Keyword.bloodthirst 2, Keyword.bloodthirstX] &&
    btNoncreatureArtifact.keywords == #[Keyword.bloodthirst 2] &&
    btNoncreatureEnchantmentX.keywords == #[Keyword.bloodthirstX] &&
    btBloodlordOfVaasgoth.keywords == #[Keyword.flying, Keyword.bloodthirst 3] &&
    btBloodlordOfVaasgoth.triggeredAbilities.size == 1 &&
    btStaticSpellGrantBt2.staticAbilities.size == 1 &&
    btNextSpellGrantBt3.spellAbility.isSome
  let negativeParseOk :=
    btIsErr (parseOracleCard "Bad Bt Word\n{1}{R}\nCreature — Goblin\nBloodthirst two\n1/1") &&
    btIsErr (parseOracleCard "Bad Bt Bare\n{1}{R}\nCreature — Goblin\nBloodthirst\n1/1") &&
    btIsErr (parseOracleCard "Bad Bt Neg\n{1}{R}\nCreature — Goblin\nBloodthirst -1\n1/1") &&
    btIsErr (parseOracleCard "Bad Bt Y\n{1}{R}\nCreature — Goblin\nBloodthirst Y\n1/1")
  let roundtripsOk :=
    [ btPitSkulk, btBloodthirst2, btBloodthirst3, btBloodthirst0, btZeroZeroBt2, btZeroZeroBtX,
      btWoodKin, btInlineBtX, btFlashBt2, btNoncreatureArtifact, btNoncreatureEnchantmentX,
      btDupBt2, btMixedBt13, btBt2And0, btDupBtX, btMixedBt2AndX, btBloodlordOfVaasgoth,
      btStaticLordBt3, btStaticSpellGrantBt2, btNextSpellGrantBt3, btEquipmentBt2, btAuraBtX,
      btTokenMakerBt2, btTokenMakerBtX, btMaxSpeedCard, btSolvedCase, btInfinityCard,
      btBackupCard, btTempGrantBt2, btEmblemBt2, btSelfSpellGrantCreature,
      btPredBuff, btPredXBuff, btPredDepLifelink,
      btWithoutCantBlock, btLoseBt2, btLoseBtX, btCantHaveBt2, btCantHaveBtX,
      btStaticLoseBt2, btMorphBt2, btDfcFrontBt2, btDfcBackBt2,
      btBloodthirstAndGraft, btBloodthirstAndModular, btBloodthirstAndPrinted
    ].all btRoundtripOk
  kwAstOk && parsedOk && negativeParseOk && roundtripsOk

/-! ### 2. CR 702.54a Core `Bloodthirst N` Semantics -/

-- 2a. Basic gating, combat & noncombat damage, next-turn reset, and non-qualifying events
#guard
  -- (i) No damage dealt to opponent -> 0 counters
  let gNoDmg := btCastToBf btMain ⟨0⟩ btBloodthirst2
  let noDmgOk :=
    btBfHas gNoDmg "Gorehorn Minotaurs Test" &&
    (namedPermanent gNoDmg "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0 &&
    gNoDmg.power (namedPermanent gNoDmg "Gorehorn Minotaurs Test") == 3
  -- (ii) Noncombat 1 damage to opponent -> Bloodthirst 3 gets fixed 3 counters (not 1!)
  let gPing := btCastTargetPlayer btMain ⟨0⟩ btShock1 ⟨1⟩
  let gAfterPing := btCastToBf gPing ⟨0⟩ btBloodthirst3
  -- And 3 damage to opponent -> Bloodthirst 2 gets fixed 2 counters (not 3!)
  let gBolt := btCastTargetPlayer btMain ⟨0⟩ btBolt3 ⟨1⟩
  let gAfterBolt := btCastToBf gBolt ⟨0⟩ btBloodthirst2
  let noncombatOk :=
    (namedPermanent gAfterPing "Furyborn Vanguard Test").status.plusOnePlusOne == 3 &&
    gAfterPing.power (namedPermanent gAfterPing "Furyborn Vanguard Test") == 5 &&
    (namedPermanent gAfterBolt "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2 &&
    gAfterBolt.power (namedPermanent gAfterBolt "Gorehorn Minotaurs Test") == 5
  -- (iii) Combat damage to opponent -> Bloodthirst 2 gets 2 counters in postcombat main
  let gComb0 := addPermanent btMain btCombatAttacker2 ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent gComb0 "Haste Striker Bt Test").id
  let gComb1 := btDealCombatTo gComb0 #[atkId] ⟨1⟩
  let gComb2 := btCastToBf gComb1 ⟨0⟩ btBloodthirst2
  let combatOk :=
    btLife gComb1 ⟨1⟩ == 18 &&
    (namedPermanent gComb2 "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2
  -- (iv) Next-turn reset: opponent took damage on Turn 1, advance to Player 0's next main -> 0 counters!
  let gNextTurn := btAdvanceToMainOf gBolt ⟨0⟩
  let gNextCast := btCastToBf gNextTurn ⟨0⟩ btBloodthirst2
  let nextTurnResetOk :=
    gNextTurn.turnNumber > gBolt.turnNumber &&
    (namedPermanent gNextCast "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0
  -- (v) Self-damage does NOT enable Bloodthirst!
  let gSelfDmg := btCastTargetPlayer btMain ⟨0⟩ btBolt3 ⟨0⟩
  let gAfterSelf := btCastToBf gSelfDmg ⟨0⟩ btBloodthirst2
  let selfDmgOk :=
    btLife gSelfDmg ⟨0⟩ == 17 &&
    (namedPermanent gAfterSelf "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0
  -- (vi) Non-damage life loss (Drain Thought / Afflict CR 702.130) does NOT enable Bloodthirst!
  let gLoseLife := btCastTargetPlayer btMain ⟨0⟩ btLoseLife3 ⟨1⟩
  let gAfterLoseLife := btCastToBf gLoseLife ⟨0⟩ btBloodthirst2
  let gAff0 := addPermanent (addPermanent btMain btAfflictAttacker ⟨0⟩ ⟨0⟩) btVanillaBear ⟨1⟩ ⟨1⟩
  let affAtkId := (namedPermanent gAff0 "Afflict Scout Bt Test").id
  let affBlkId := (namedPermanent gAff0 "Vanilla Bear Bt Test").id
  let gAff1 := skipToPending gAff0 .declareAttackers 40
  let gAff2 := mustApply gAff1 ⟨0⟩ (.declareAttackers #[affAtkId] (some ⟨1⟩))
  let gAff3 := skipToPending gAff2 .declareBlockers 20
  let gAff4 := btAdvanceToSecondMain (mustApply gAff3 ⟨1⟩ (.declareBlockers #[(affBlkId, affAtkId)]))
  let gAfterAff := btCastToBf gAff4 ⟨0⟩ btBloodthirst2
  let nonDamageLifeLossOk :=
    btLife gLoseLife ⟨1⟩ == 17 &&
    (namedPermanent gAfterLoseLife "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0 &&
    btLife gAff4 ⟨1⟩ == 18 &&
    (namedPermanent gAfterAff "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0
  -- (vii) Fully prevented damage (CR 120.8) does NOT enable Bloodthirst!
  let gPrev0 := btCastToBf btMain ⟨1⟩ btPreventAllPlayer
  let gPrev1 := btCastTargetPlayer gPrev0 ⟨0⟩ btBolt3 ⟨1⟩
  let gAfterPrev := btCastToBf gPrev1 ⟨0⟩ btBloodthirst2
  let preventedOk :=
    btLife gPrev1 ⟨1⟩ == 20 &&
    (namedPermanent gAfterPrev "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0
  -- (viii) Damage to opponent's creature or planeswalker (CR 120.3) does NOT enable Bloodthirst!
  let gPerm0 := btEnterPermanent (addPermanent btMain btVanillaBear ⟨1⟩ ⟨1⟩) btPlaneswalker ⟨1⟩
  let oppBearId := (namedPermanent gPerm0 "Vanilla Bear Bt Test").id
  let oppPwId := (namedPermanent gPerm0 "Target Walker Bt Test").id
  let gHitBear := btCastTargetPerm gPerm0 ⟨0⟩ btShock1 oppBearId
  let gHitPw := btCastTargetPerm gHitBear ⟨0⟩ btShock1 oppPwId
  let gAfterPermDmg := btCastToBf gHitPw ⟨0⟩ btBloodthirst2
  let permDmgOk :=
    (gHitPw.object! oppPwId).status.counterCount .loyalty == 3 &&
    (namedPermanent gAfterPermDmg "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0
  -- (ix) Damage dealt AFTER Bloodthirst permanent entered does NOT retroactively add counters!
  let gAfterEntry := btCastTargetPlayer gNoDmg ⟨0⟩ btBolt3 ⟨1⟩
  let afterEntryOk :=
    (namedPermanent gAfterEntry "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0
  noDmgOk && noncombatOk && combatOk && nextTurnResetOk && selfDmgOk &&
    nonDamageLifeLossOk && preventedOk && permDmgOk && afterEntryOk

-- 2b. Qualifying edge-case damage sources, Bloodthirst 0, 0/0 SBA, CR 122.6 triggers & non-cast paths
#guard
  -- (i) Opponent dealing damage to themselves enables YOUR Bloodthirst!
  let gOppSelf := btCastTargetPlayer btMain ⟨1⟩ btShock1 ⟨1⟩
  let gAfterOppSelf := btCastToBf gOppSelf ⟨0⟩ btBloodthirst2
  let oppSelfOk :=
    btLife gOppSelf ⟨1⟩ == 19 &&
    (namedPermanent gAfterOppSelf "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2
  -- (ii) Infect damage to opponent (poison, no life change) STILL enables Bloodthirst!
  let gInf0 := addPermanent btMain btInfectAttacker ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Blight Striker Bt Test").id
  let gInf1 := btDealCombatTo gInf0 #[infId] ⟨1⟩
  let gAfterInf := btCastToBf gInf1 ⟨0⟩ btBloodthirst2
  let infectOk :=
    btLife gInf1 ⟨1⟩ == 20 &&
    (gInf1.findPlayer? ⟨1⟩).any (·.poison == 2) &&
    (namedPermanent gAfterInf "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2
  -- (iii) Damage while opponent's life total can't change or can't lose life STILL enables Bloodthirst!
  let gLcc0 := addPermanent btMain btLifeCantChange ⟨1⟩ ⟨1⟩
  let gLcc1 := btCastTargetPlayer gLcc0 ⟨0⟩ btBolt3 ⟨1⟩
  let gAfterLcc := btCastToBf gLcc1 ⟨0⟩ btBloodthirst2
  let gCll0 := addPermanent btMain btCantLoseLife ⟨1⟩ ⟨1⟩
  let gCll1 := btCastTargetPlayer gCll0 ⟨0⟩ btBolt3 ⟨1⟩
  let gAfterCll := btCastToBf gCll1 ⟨0⟩ btBloodthirst2
  let lifeLockOk :=
    btLife gLcc1 ⟨1⟩ == 20 &&
    (namedPermanent gAfterLcc "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2 &&
    btLife gCll1 ⟨1⟩ == 20 &&
    (namedPermanent gAfterCll "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2
  -- (iv) Partially prevented damage (3 damage, next 2 prevented -> 1 dealt) STILL enables Bloodthirst!
  let gPart0 := btCastToBf btMain ⟨1⟩ btPreventNext2
  let gPart1 := btCastTargetPlayer gPart0 ⟨0⟩ btBolt3 ⟨1⟩
  let gAfterPart := btCastToBf gPart1 ⟨0⟩ btBloodthirst2
  let partialPrevOk :=
    btLife gPart1 ⟨1⟩ == 19 &&
    (namedPermanent gAfterPart "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2
  -- (v) Damage dealt earlier in the SAME spell resolution before putting creature onto battlefield!
  let gSame0 := addToHand (btEveryColor btMain ⟨0⟩ 10) btBloodthirst2 ⟨0⟩
  let gSame1 := addToHand gSame0 btSameSpellDamageAndPut ⟨0⟩
  let spellId := (handCardNamed gSame1 ⟨0⟩ "Blood Ambush Bt Test").id
  let btHandId := (handCardNamed gSame1 ⟨0⟩ "Gorehorn Minotaurs Test").id
  let gSameCast := mustApply (mustApply (mustApply gSame1 ⟨0⟩ (.cast spellId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gSamePrompt :=
    let rec go (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.pending != .none || g.stack.isEmpty then g
        else go (mustApply g g.priority .pass) n
    go gSameCast 12
  let gSameAccept := mustApply gSamePrompt ⟨0⟩ .accept
  let gSameDone :=
    match gSameAccept.pending with
    | .resolutionChoice .. => Idle.settle (mustApply gSameAccept ⟨0⟩ (.choosePermanents #[btHandId])) 30
    | _ => Idle.settle gSameAccept 30
  let sameSpellOk :=
    btLife gSameDone ⟨1⟩ == 18 &&
    btBfHas gSameDone "Gorehorn Minotaurs Test" &&
    (namedPermanent gSameDone "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2
  -- (vi) Bloodthirst 0 places 0 counters even with Doc Samson on board (no "one or more" event!)
  let gDmg := btCastTargetPlayer btMain ⟨0⟩ btShock1 ⟨1⟩
  let gBt0 := btCastToBf (addPermanent gDmg btDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ btBloodthirst0
  let btZeroOk := (namedPermanent gBt0 "Calm Thirst Hound Test").status.plusOnePlusOne == 0
  -- (vii) 0/0 creature with Bloodthirst 2 dies to CR 704.5f SBA without damage, survives as 2/2 with damage!
  let g00Dead := btCastToBf btMain ⟨0⟩ btZeroZeroBt2
  let g00Alive := btCastToBf gDmg ⟨0⟩ btZeroZeroBt2
  let zeroZeroOk :=
    !btBfHas g00Dead "Bloodborn Ooze Test" &&
    btGyHas g00Dead ⟨0⟩ "Bloodborn Ooze Test" &&
    btBfHas g00Alive "Bloodborn Ooze Test" &&
    (namedPermanent g00Alive "Bloodborn Ooze Test").status.plusOnePlusOne == 2 &&
    g00Alive.power (namedPermanent g00Alive "Bloodborn Ooze Test") == 2 &&
    g00Alive.toughness (namedPermanent g00Alive "Bloodborn Ooze Test") == 2
  -- (viii) CR 122.6 +1/+1 counter trigger & Ferocious ETB power >= 4 visibility!
  let gWatchBase := addPermanent (addPermanent gDmg btCounterWatcher ⟨0⟩ ⟨0⟩) btFerociousEtbWatcher ⟨0⟩ ⟨0⟩
  let gWatchNo := addPermanent (addPermanent btMain btCounterWatcher ⟨0⟩ ⟨0⟩) btFerociousEtbWatcher ⟨0⟩ ⟨0⟩
  let gWatchYesRes := btCastToBf gWatchBase ⟨0⟩ btBloodthirst2
  let gWatchNoRes := btCastToBf gWatchNo ⟨0⟩ btBloodthirst2
  let watchersOk :=
    btLife gWatchYesRes ⟨0⟩ == 27 && -- 20 + 3 (counter watcher) + 4 (5/5 >= 4 power!)
    btLife gWatchNoRes ⟨0⟩ == 20     -- 3/3 enters with 0 counters -> neither watcher triggers
  -- (ix) Non-cast paths: reanimation, blink (CR 400.7), token creation, Flash on opponent's turn, noncreature Artifact
  let gRean0 := addToGraveyard gDmg btBloodthirst2 ⟨0⟩
  let gyObj := namedGraveyardCard gRean0 ⟨0⟩ "Gorehorn Minotaurs Test"
  let gRean0a := addToHand (btEveryColor gRean0 ⟨0⟩ 10) btReanimate ⟨0⟩
  let reanCid := (handCardNamed gRean0a ⟨0⟩ "Unearth Return Bt Test").id
  let gRean1 := Idle.settle
    (mustApply (mustApply (mustApply gRean0a ⟨0⟩ (.cast reanCid)) ⟨0⟩ (.target (.card gyObj.id))) ⟨0⟩ .pay) 50
  let gBlink0 := btCastToBf btMain ⟨0⟩ btBloodthirst2 -- enters with 0 counters
  let origId := (namedPermanent gBlink0 "Gorehorn Minotaurs Test").id
  let gBlink1 := btCastTargetPlayer gBlink0 ⟨0⟩ btShock1 ⟨1⟩
  let gBlink2 := btCastTargetPerm gBlink1 ⟨0⟩ btBlink origId -- re-enters same turn with 2 counters!
  let gTokYes := btCastToBf gDmg ⟨0⟩ btTokenMakerBt2
  let gTokNo := btCastToBf btMain ⟨0⟩ btTokenMakerBt2
  let gOppTurn0 := btAdvanceToMainOf btMain ⟨1⟩
  let gOppTurnDmg := btCastTargetPlayer gOppTurn0 ⟨0⟩ btShock1 ⟨1⟩
  let gFlashYes := btCastToBf gOppTurnDmg ⟨0⟩ btFlashBt2
  let gArtYes := btCastToBf gDmg ⟨0⟩ btNoncreatureArtifact
  let gArtNo := btCastToBf btMain ⟨0⟩ btNoncreatureArtifact
  let nonCastOk :=
    (namedPermanent gRean1 "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gBlink2 "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gTokYes "Goblin").status.plusOnePlusOne == 2 &&
    (namedPermanent gTokNo "Goblin").status.plusOnePlusOne == 0 &&
    (namedPermanent gFlashYes "Ambush Bloodstalker Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gArtYes "Crimson Chalice Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gArtNo "Crimson Chalice Test").status.plusOnePlusOne == 0
  oppSelfOk && infectOk && lifeLockOk && partialPrevOk && sameSpellOk &&
    btZeroOk && zeroZeroOk && watchersOk && nonCastOk

/-! ### 3. CR 702.54b `Bloodthirst X` Semantics -/

#guard
  -- (i) 0 opponent damage -> X = 0 (no counters, even with Doc Samson!) and 0/0 dies to SBA
  let gX0 := btCastToBf (addPermanent btMain btDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ btWoodKin
  let g00XDead := btCastToBf btMain ⟨0⟩ btZeroZeroBtX
  let xZeroOk :=
    (namedPermanent gX0 "Petrified Wood-Kin Test").status.plusOnePlusOne == 0 &&
    !btBfHas g00XDead "Bloodborn Hydra Test"
  -- (ii) Single 3-damage packet -> X = 3; 0/0 Hydra survives as 3/3!
  let gBolt := btCastTargetPlayer btMain ⟨0⟩ btBolt3 ⟨1⟩
  let gX3 := btCastToBf gBolt ⟨0⟩ btWoodKin
  let g00XAlive := btCastToBf gBolt ⟨0⟩ btZeroZeroBtX
  let xSingleOk :=
    (namedPermanent gX3 "Petrified Wood-Kin Test").status.plusOnePlusOne == 3 &&
    gX3.power (namedPermanent gX3 "Petrified Wood-Kin Test") == 6 &&
    (namedPermanent g00XAlive "Bloodborn Hydra Test").status.plusOnePlusOne == 3
  -- (iii) Multi-packet combat (2) + noncombat (3) + opponent self-ping (1) + Infect (2) + life-lock (0 extra)
  -- = 2 + 3 + 1 + 2 = 8 total damage dealt to opponents!
  -- Plus non-qualifying events (self-bolt 3, loseLife 3, planeswalker hit 1, prevented bolt 0) -> STILL 8!
  let gSum0 := btEnterPermanent (addPermanent (addPermanent btMain btCombatAttacker2 ⟨0⟩ ⟨0⟩)
    btInfectAttacker ⟨0⟩ ⟨0⟩) btPlaneswalker ⟨1⟩
  let atkCId := (namedPermanent gSum0 "Haste Striker Bt Test").id
  let atkIId := (namedPermanent gSum0 "Blight Striker Bt Test").id
  let pwId := (namedPermanent gSum0 "Target Walker Bt Test").id
  let gSum1 := btDealCombatTo gSum0 #[atkCId, atkIId] ⟨1⟩ -- +2 regular + 2 infect = 4
  let gSum2 := btCastTargetPlayer gSum1 ⟨0⟩ btBolt3 ⟨1⟩     -- +3 = 7
  let gSum3 := btCastTargetPlayer gSum2 ⟨1⟩ btShock1 ⟨1⟩    -- +1 opp self-damage = 8
  let gSum4 := btCastTargetPlayer gSum3 ⟨0⟩ btBolt3 ⟨0⟩     -- self-damage (excluded)
  let gSum5 := btCastTargetPlayer gSum4 ⟨0⟩ btLoseLife3 ⟨1⟩ -- non-damage life loss (excluded)
  let gSum6 := btCastTargetPerm gSum5 ⟨0⟩ btShock1 pwId     -- planeswalker damage (excluded)
  let gSum7 := btCastToBf gSum6 ⟨0⟩ btWoodKin
  let gSumEnch := btCastToBf gSum6 ⟨0⟩ btNoncreatureEnchantmentX
  let gSumTok := btCastToBf gSum6 ⟨0⟩ btTokenMakerBtX
  let xMultiOk :=
    gSum6.opponentDamageDealtThisTurn ⟨0⟩ == 8 &&
    (namedPermanent gSum7 "Petrified Wood-Kin Test").status.plusOnePlusOne == 8 &&
    (namedPermanent gSumEnch "Sanguine Shrine Test").status.plusOnePlusOne == 8 &&
    (namedPermanent gSumTok "Elemental").status.plusOnePlusOne == 8
  -- (iv) Damage replacement / partial prevention: doubled 3 -> 6, partially prevented 3 - 2 -> 1
  let gDblDmg := btCastTargetPlayer (addPermanent btMain btDamageDoubler ⟨0⟩ ⟨0⟩) ⟨0⟩ btBolt3 ⟨1⟩
  let gXDbl := btCastToBf gDblDmg ⟨0⟩ btWoodKin
  let gPartDmg := btCastTargetPlayer (btCastToBf btMain ⟨1⟩ btPreventNext2) ⟨0⟩ btBolt3 ⟨1⟩
  let gXPart := btCastToBf gPartDmg ⟨0⟩ btWoodKin
  let xModifiedDmgOk :=
    (namedPermanent gXDbl "Petrified Wood-Kin Test").status.plusOnePlusOne == 6 &&
    (namedPermanent gXPart "Petrified Wood-Kin Test").status.plusOnePlusOne == 1
  -- (v) Next turn resets Bloodthirst X to 0!
  let gXNext := btCastToBf (btAdvanceToMainOf gBolt ⟨0⟩) ⟨0⟩ btWoodKin
  let xNextResetOk := (namedPermanent gXNext "Petrified Wood-Kin Test").status.plusOnePlusOne == 0
  xZeroOk && xSingleOk && xMultiOk && xModifiedDmgOk && xNextResetOk

/-! ### 4. CR 702.54c Cumulative Multiple Instances & CR 400.7a–b Stack Spell Grants -/

#guard
  let gDmg3 := btCastTargetPlayer btMain ⟨0⟩ btBolt3 ⟨1⟩
  -- (i) Printed duplicates, mixed N, N + 0, duplicate X, mixed N + X, and printed + static lord!
  let gDup2 := btCastToBf gDmg3 ⟨0⟩ btDupBt2        -- 2 + 2 = 4
  let gMix13 := btCastToBf gDmg3 ⟨0⟩ btMixedBt13    -- 1 + 3 = 4
  let gMix20 := btCastToBf gDmg3 ⟨0⟩ btBt2And0      -- 2 + 0 = 2
  let gDupX := btCastToBf gDmg3 ⟨0⟩ btDupBtX        -- 3 + 3 = 6
  let gMix2X := btCastToBf gDmg3 ⟨0⟩ btMixedBt2AndX -- 2 + 3 = 5
  let gLordPlus := btCastToBf (addPermanent gDmg3 btStaticLordBt3 ⟨0⟩ ⟨0⟩) ⟨0⟩ btBloodthirst2 -- 2 + 3 = 5
  -- Without damage, ALL cumulative combinations still enter with 0 counters!
  let gDup2Zero := btCastToBf btMain ⟨0⟩ btDupBt2
  let gMix2XZero := btCastToBf btMain ⟨0⟩ btMixedBt2AndX
  let cumulativeOk :=
    (namedPermanent gDup2 "Twin-Thirst Ravager Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gMix13 "Split-Thirst Ravager Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gMix20 "Hollow-Thirst Beast Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gDupX "Double-X Bloodkin Test").status.plusOnePlusOne == 6 &&
    (namedPermanent gMix2X "Hybrid Bloodkin Test").status.plusOnePlusOne == 5 &&
    (namedPermanent gLordPlus "Gorehorn Minotaurs Test").status.plusOnePlusOne == 5 &&
    (namedPermanent gDup2Zero "Twin-Thirst Ravager Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gMix2XZero "Hybrid Bloodkin Test").status.plusOnePlusOne == 0
  -- (ii) CR 400.7a *Bloodlord of Vaasgoth*:
  -- Single Bloodlord on vanilla Vampire -> enters with 3 +1/+1 counters AND retains `bloodthirst 3`!
  let gBl1 := btCastToBf (addPermanent gDmg3 btBloodlordOfVaasgoth ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaVampire
  let vamp1 := namedPermanent gBl1 "Child of Night Bt Test"
  -- Dual Bloodlords on a Vampire with printed Bloodthirst 1 -> 1 + 3 + 3 = 7 counters!
  let gBl2Base := addPermanent (addPermanent gDmg3 btBloodlordOfVaasgoth ⟨0⟩ ⟨0⟩) btBloodlordOfVaasgoth ⟨0⟩ ⟨0⟩
  let gBl2 := btCastToBf gBl2Base ⟨0⟩ btPrintedBt1Vampire
  -- Non-Vampire creature spell (Vanilla Bear) does NOT trigger Bloodlord of Vaasgoth -> 0 counters!
  let gBlNonVamp := btCastToBf (addPermanent gDmg3 btBloodlordOfVaasgoth ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaBear
  -- Bloodlord when NO opponent took damage -> 0 counters, still retains `bloodthirst 3`!
  let gBlNoDmg := btCastToBf (addPermanent btMain btBloodlordOfVaasgoth ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaVampire
  let bloodlordOk :=
    vamp1.status.plusOnePlusOne == 3 &&
    gBl1.hasBloodthirst vamp1 &&
    (namedPermanent gBl2 "Frenzied Vampire Bt Test").status.plusOnePlusOne == 7 &&
    (namedPermanent gBlNonVamp "Vanilla Bear Bt Test").status.plusOnePlusOne == 0 &&
    !gBlNonVamp.hasBloodthirst (namedPermanent gBlNonVamp "Vanilla Bear Bt Test") &&
    (namedPermanent gBlNoDmg "Child of Night Bt Test").status.plusOnePlusOne == 0 &&
    gBlNoDmg.hasBloodthirst (namedPermanent gBlNoDmg "Child of Night Bt Test")
  -- (iii) CR 613.7a timestamps with CR 400.7a stack grant vs. *Dress Down*!
  -- Case A: *Dress Down* already on board, THEN Vampire cast + Bloodlord (noncreature trigger proxy
  -- via Enchantment) resolves AFTER Dress Down -> later timestamp wins -> enters with 3 counters!
  let btBloodlordEnch : CardDef :=
    fromOracle [
      "Vampire Shrine Bt Test", "{2}{B}", "Enchantment",
      "Whenever you cast a Vampire creature spell, it gains bloodthirst 3."
    ]
  let gTsA0 := addPermanent (addPermanent gDmg3 btDressDown ⟨1⟩ ⟨1⟩) btBloodlordEnch ⟨0⟩ ⟨0⟩
  let gTsA1 := btCastToBf gTsA0 ⟨0⟩ btVanillaVampire
  -- Case B: Bloodlord trigger resolves FIRST while Vampire is on stack, THEN opponent flashes
  -- *Dress Down* in BEFORE Vampire resolves -> Dress Down has later timestamp -> 0 counters!
  let gTsB0 := addToHand (addToHand (btEveryColor (btEveryColor (addPermanent gDmg3 btBloodlordEnch ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) ⟨1⟩ 10)
    btVanillaVampire ⟨0⟩) btDressDown ⟨1⟩
  let vIdB := (handCardNamed gTsB0 ⟨0⟩ "Child of Night Bt Test").id
  let ddIdB := (handCardNamed gTsB0 ⟨1⟩ "Dress Down Bt Test").id
  let gTsBCast := mustApply (mustApply gTsB0 ⟨0⟩ (.cast vIdB)) ⟨0⟩ .pay -- Vampire + Shrine trigger on stack
  let gTsBTrigDone := passBoth gTsBCast -- Shrine trigger resolves (grants bloodthirst 3 at T_trig), Vampire still on stack!
  let gTsBDdCast := mustApply gTsBTrigDone ⟨0⟩ .pass -- P0 passes priority so P1 can flash Dress Down!
  let gTsBDdOnStack := mustApply (mustApply gTsBDdCast ⟨1⟩ (.cast ddIdB)) ⟨1⟩ .pay
  let gTsBRes := Idle.settle gTsBDdOnStack 40
  let vampB := namedPermanent gTsBRes "Child of Night Bt Test"
  let ddPermB := namedPermanent gTsBRes "Dress Down Bt Test"
  -- Destroying Dress Down afterwards reveals the CR 400.7a transferred `bloodthirst 3`!
  let gTsBAfterDd := btCastTargetPerm gTsBRes ⟨0⟩ btDestroyPerm ddPermB.id
  let stackTimestampOk :=
    (namedPermanent gTsA1 "Child of Night Bt Test").status.plusOnePlusOne == 3 &&
    gTsA1.hasBloodthirst (namedPermanent gTsA1 "Child of Night Bt Test") &&
    vampB.status.plusOnePlusOne == 0 &&
    !gTsBRes.hasBloodthirst vampB && -- CR 613.7b: T_trig < T_dress still holds on battlefield!
    gTsBAfterDd.hasBloodthirst (namedPermanent gTsBAfterDd "Child of Night Bt Test")
  -- (iv) CR 400.7b / 611.3a–b static spell grant (`"Creature spells you cast have bloodthirst 2."`),
  -- CR 400.7a / 611.2a one-shot next-spell grant (`"The next creature spell you cast this turn has
  -- bloodthirst 3."`), and CR 400.7a full `AbilitySet` preservation without double-transfer:
  let gStatSpell := btCastToBf (addPermanent gDmg3 btStaticSpellGrantBt2 ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaBear
  let statNexusId := (namedPermanent gStatSpell "Bloodforge Nexus Test").id
  -- Destroying Nexus AFTER Bear entered: CR 611.3b ends the static grant (keyword is gone!),
  -- while the 2 `+1/+1` counters already placed remain!
  let gStatAfterNexusGone := btCastTargetPerm gStatSpell ⟨1⟩ btDestroyPerm statNexusId
  -- Creature static spell granter losing all abilities or phasing out pauses the CR 400.7b grant
  -- (CR 611.3b / 702.26f), and restoring it resumes the keyword!
  let btLoseAllTarget : CardDef :=
    fromOracle [
      "Blank Target Bt Test", "{U}", "Instant",
      "Target creature loses all abilities until end of turn."
    ]
  let gStatCr0 := btCastToBf (addPermanent gDmg3 btSelfSpellGrantCreature ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaBear
  let statShamanId := (namedPermanent gStatCr0 "Bloodforge Shaman Test").id
  let gStatCrBlanked := btCastTargetPerm gStatCr0 ⟨1⟩ btLoseAllTarget statShamanId
  let gStatCrNext := btAdvanceToMainOf gStatCrBlanked ⟨1⟩
  let gStatCrPhased := btCastTargetPerm gStatCr0 ⟨1⟩ btPhaseOut statShamanId
  let gStatCrPhasedIn := btAdvanceToMainOf gStatCrPhased ⟨0⟩
  -- CR 613.7a timestamps for static spell grant vs. *Dress Down*:
  -- Dress Down THEN Nexus -> Nexus has later timestamp -> 2 counters & retains bloodthirst 2!
  -- Nexus THEN Dress Down -> Dress Down has later timestamp -> 0 counters & loses bloodthirst 2!
  let gStatTsWin := btCastToBf (addPermanent (addPermanent gDmg3 btDressDown ⟨1⟩ ⟨1⟩)
    btStaticSpellGrantBt2 ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaBear
  let gStatTsLose := btCastToBf (addPermanent (addPermanent gDmg3 btStaticSpellGrantBt2 ⟨0⟩ ⟨0⟩)
    btDressDown ⟨1⟩ ⟨1⟩) ⟨0⟩ btVanillaBear
  -- A creature with `"Creature spells you cast have bloodthirst 2."` does NOT grant bloodthirst to itself!
  let gSelfSpellNo := btCastToBf gDmg3 ⟨0⟩ btSelfSpellGrantCreature
  -- Destroying static spell-grant enchantment while creature spell is on stack removes its grant!
  let gStatRem0 := addToHand (addToHand (btEveryColor (btEveryColor (addPermanent gDmg3 btStaticSpellGrantBt2 ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) ⟨1⟩ 10)
    btVanillaBear ⟨0⟩) btDestroyPerm ⟨1⟩
  let enchIdR := (namedPermanent gStatRem0 "Bloodforge Nexus Test").id
  let bearIdR := (handCardNamed gStatRem0 ⟨0⟩ "Vanilla Bear Bt Test").id
  let disIdR := (handCardNamed gStatRem0 ⟨1⟩ "Disenchant Bt Test").id
  let gStatRem1 := mustApply (mustApply (mustApply gStatRem0 ⟨0⟩ (.cast bearIdR)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let gStatRem2 := Idle.settle
    (mustApply (mustApply (mustApply gStatRem1 ⟨1⟩ (.cast disIdR)) ⟨1⟩ (.target (.permanent enchIdR))) ⟨1⟩ .pay) 40
  -- One-shot next-spell grant (CR 611.2a `.untilEndOfTurn`): first creature gets 3 counters &
  -- has bloodthirst 3 until end of turn, then loses bloodthirst at cleanup (counters stay!);
  -- second creature spell does NOT get the grant; obeys CR 613.7b timestamps vs. *Dress Down*!
  let gNext1 := btCastToBf gDmg3 ⟨0⟩ btNextSpellGrantBt3
  let gNext2 := btCastToBf gNext1 ⟨0⟩ btVanillaBear
  let gNextNextTurn := btAdvanceToMainOf gNext2 ⟨1⟩
  let gNext3 := btCastToBf gNext2 ⟨0⟩ btPitSkulk -- second spell only gets its own Bloodthirst 1 (not 4)!
  let gNextTsWin := btCastToBf (btCastToBf (addPermanent gDmg3 btDressDown ⟨1⟩ ⟨1⟩) ⟨0⟩ btNextSpellGrantBt3) ⟨0⟩ btVanillaBear
  let gNextTsLose := btCastToBf (btCastToBf gNext1 ⟨1⟩ btDressDown) ⟨0⟩ btVanillaBear
  -- CR 400.7a full `AbilitySet` preservation: co-granted `flying and bloodthirst 3` keeps BOTH!
  let btFlyAndBtShrine : CardDef :=
    fromOracle [
      "Winged Blood Shrine Test", "{3}{B}", "Enchantment",
      "Whenever you cast a Vampire creature spell, it gains flying and bloodthirst 3."
    ]
  let gMultiGrant := btCastToBf (addPermanent gDmg3 btFlyAndBtShrine ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaVampire
  let vampMulti := namedPermanent gMultiGrant "Child of Night Bt Test"
  -- Combined `.whileInZone sid .stack` effect carrying BOTH a triggered ability AND `bloodthirst 3`
  -- must be transferred ONCE (no duplicate keyword or duplicate trigger)!
  let gComb0 := addToHand (btEveryColor gDmg3 ⟨0⟩ 10) btVanillaBear ⟨0⟩
  let combBearCardId := (handCardNamed gComb0 ⟨0⟩ "Vanilla Bear Bt Test").id
  let gCombCast := mustApply (mustApply gComb0 ⟨0⟩ (.cast combBearCardId)) ⟨0⟩ .pay
  let combStackId := gCombCast.stack[0]!.objectId
  let combTrig : TriggeredAbility := {
    word := .when
    pattern := .thisDies
    effect := { body := .life (.gain .you (.const 2)) }
  }
  let gCombGrant := gCombCast.createEffect
    (.layered (.objects #[combStackId])
      (.abilities { keywords := #[Keyword.bloodthirst 3], triggeredAbilities := #[combTrig] } .none)
      (.whileInZone combStackId .stack))
  let gCombRes := Idle.settle gCombGrant 40
  let combPerm := namedPermanent gCombRes "Vanilla Bear Bt Test"
  let spellGrantOk :=
    (namedPermanent gStatSpell "Vanilla Bear Bt Test").status.plusOnePlusOne == 2 &&
    gStatSpell.hasBloodthirst (namedPermanent gStatSpell "Vanilla Bear Bt Test") &&
    (namedPermanent gStatAfterNexusGone "Vanilla Bear Bt Test").status.plusOnePlusOne == 2 &&
    !gStatAfterNexusGone.hasBloodthirst (namedPermanent gStatAfterNexusGone "Vanilla Bear Bt Test") &&
    gStatCr0.hasBloodthirst (namedPermanent gStatCr0 "Vanilla Bear Bt Test") &&
    !gStatCrBlanked.hasBloodthirst (namedPermanent gStatCrBlanked "Vanilla Bear Bt Test") &&
    gStatCrNext.hasBloodthirst (namedPermanent gStatCrNext "Vanilla Bear Bt Test") &&
    !gStatCrPhased.hasBloodthirst (namedPermanent gStatCrPhased "Vanilla Bear Bt Test") &&
    gStatCrPhasedIn.hasBloodthirst (namedPermanent gStatCrPhasedIn "Vanilla Bear Bt Test") &&
    (namedPermanent gStatTsWin "Vanilla Bear Bt Test").status.plusOnePlusOne == 2 &&
    gStatTsWin.hasBloodthirst (namedPermanent gStatTsWin "Vanilla Bear Bt Test") &&
    (namedPermanent gStatTsLose "Vanilla Bear Bt Test").status.plusOnePlusOne == 0 &&
    !gStatTsLose.hasBloodthirst (namedPermanent gStatTsLose "Vanilla Bear Bt Test") &&
    (namedPermanent gSelfSpellNo "Bloodforge Shaman Test").status.plusOnePlusOne == 0 &&
    !gSelfSpellNo.hasBloodthirst (namedPermanent gSelfSpellNo "Bloodforge Shaman Test") &&
    (namedPermanent gStatRem2 "Vanilla Bear Bt Test").status.plusOnePlusOne == 0 &&
    !gStatRem2.hasBloodthirst (namedPermanent gStatRem2 "Vanilla Bear Bt Test") &&
    (namedPermanent gNext2 "Vanilla Bear Bt Test").status.plusOnePlusOne == 3 &&
    gNext2.hasBloodthirst (namedPermanent gNext2 "Vanilla Bear Bt Test") &&
    (namedPermanent gNextNextTurn "Vanilla Bear Bt Test").status.plusOnePlusOne == 3 &&
    !gNextNextTurn.hasBloodthirst (namedPermanent gNextNextTurn "Vanilla Bear Bt Test") &&
    (namedPermanent gNext3 "Skarrgan Pit-Skulk Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gNextTsWin "Vanilla Bear Bt Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gNextTsLose "Vanilla Bear Bt Test").status.plusOnePlusOne == 0 &&
    !gNextTsLose.hasBloodthirst (namedPermanent gNextTsLose "Vanilla Bear Bt Test") &&
    vampMulti.status.plusOnePlusOne == 3 &&
    gMultiGrant.hasFlying vampMulti &&
    gMultiGrant.hasBloodthirst vampMulti &&
    combPerm.status.plusOnePlusOne == 3 &&
    KeywordAbility.bloodthirstValues (gCombRes.currentKeywords combPerm) == #[3] &&
    (gCombRes.triggeredAbilities combPerm).size == 1
  cumulativeOk && bloodlordOk && stackTimestampOk && spellGrantOk

/-! ### 5. CR 614.12 / 616.1 ETB & Counter-Replacement Interactions -/

#guard
  let gDmg2 := btCastTargetPlayer (btCastTargetPlayer btMain ⟨0⟩ btShock1 ⟨1⟩) ⟨0⟩ btShock1 ⟨1⟩
  -- (i) CR 616.1b control-change ETB: checks opponents of the entering CONTROLLER, not owner!
  -- Player 1 took 2 damage; Player 0 did NOT.
  -- Putting Player 0's Bloodthirst 2 card onto the battlefield under Player 1's control -> 0 counters!
  let gCtrl0 := addToGraveyard gDmg2 btBloodthirst2 ⟨0⟩
  let objP0 := namedGraveyardCard gCtrl0 ⟨0⟩ "Gorehorn Minotaurs Test"
  let (gCtrl1, cid1) := gCtrl0.putOntoBattlefield objP0.id ⟨1⟩
  -- Now also deal 1 damage to Player 0, and put another Bloodthirst 2 card owned by P0 under P1's control -> 2 counters!
  let gDmgBoth := btCastTargetPlayer gDmg2 ⟨1⟩ btShock1 ⟨0⟩
  let gCtrl2 := addToGraveyard gDmgBoth btBloodthirst2 ⟨0⟩
  let objP0b := namedGraveyardCard gCtrl2 ⟨0⟩ "Gorehorn Minotaurs Test"
  let (gCtrl3, cid2) := gCtrl2.putOntoBattlefield objP0b.id ⟨1⟩
  let ctrlEtbOk :=
    (gCtrl1.object! cid1).status.plusOnePlusOne == 0 &&
    (gCtrl3.object! cid2).status.plusOnePlusOne == 2
  -- (ii) CR 616.1c Clone:
  -- Clone copying Bloodthirst 2 creature -> Clone enters with 2 +1/+1 counters (5/5)!
  -- Bloodthirst 2 Clone copying Vanilla Bear -> loses Bloodthirst before 616.1e -> 0 counters (2/2)!
  let gClone0 := addPermanent gDmg2 btBloodthirst2 ⟨0⟩ ⟨0⟩
  let btHostId := (namedPermanent gClone0 "Gorehorn Minotaurs Test").id
  let gCloneAdd := addToHand (btEveryColor gClone0 ⟨0⟩ 10) btClone ⟨0⟩
  let cloneCardId := (handCardNamed gCloneAdd ⟨0⟩ "Clone Bt Test").id
  let gClonePrompt := btResolveToReplacement (mustApply (mustApply gCloneAdd ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay)
  let gCloneDone : Game :=
    match gClonePrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy) with
      | some c => Idle.settle (mustApply gClonePrompt p (.chooseReplacement c)) 30
      | none => gClonePrompt
    | _ => gClonePrompt
  let cloneCopies := (gCloneDone.permanentsOf ⟨0⟩).filter (fun (o : GameObject) => o.id != btHostId && gCloneDone.name o == "Gorehorn Minotaurs Test")
  let gRevClone0 := addPermanent gDmg2 btVanillaBear ⟨0⟩ ⟨0⟩
  let bearHostId := (namedPermanent gRevClone0 "Vanilla Bear Bt Test").id
  let gRevCloneAdd := addToHand (btEveryColor gRevClone0 ⟨0⟩ 10) btBloodthirstClone ⟨0⟩
  let revCloneId := (handCardNamed gRevCloneAdd ⟨0⟩ "Thirsty Clone Bt Test").id
  let gRevPrompt := btResolveToReplacement (mustApply (mustApply gRevCloneAdd ⟨0⟩ (.cast revCloneId)) ⟨0⟩ .pay)
  let gRevDone : Game :=
    match gRevPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy) with
      | some c => Idle.settle (mustApply gRevPrompt p (.chooseReplacement c)) 30
      | none => gRevPrompt
    | _ => gRevPrompt
  let revCopies := (gRevDone.permanentsOf ⟨0⟩).filter (fun (o : GameObject) => o.id != bearHostId && gRevDone.name o == "Vanilla Bear Bt Test")
  let cloneOk :=
    cloneCopies.size == 1 &&
    cloneCopies[0]!.status.plusOnePlusOne == 2 &&
    revCopies.size == 1 &&
    revCopies[0]!.status.plusOnePlusOne == 0
  -- (iii) CR 616.1d / 712.11a / 712.15 Transforming DFCs:
  -- Front-face Bloodthirst enters with 2; transforming to back keeps 2; back-face-only Bloodthirst
  -- enters front face with 0, transforming to back does NOT add counters, while entering back-face-up gets 2!
  let gDfcF := btCastToBf gDmg2 ⟨0⟩ btDfcFrontBt2
  let dfcFId := (namedPermanent gDfcF "Shifting Bloodwolf Test").id
  let gDfcFTrans := gDfcF.transformPermanent ⟨0⟩ (some dfcFId)
  let gDfcB := btCastToBf gDmg2 ⟨0⟩ btDfcBackBt2
  let dfcBId := (namedPermanent gDfcB "Calm Bloodscout Test").id
  let gDfcBTrans := gDfcB.transformPermanent ⟨0⟩ (some dfcBId)
  let gDfcBBack0 := addToGraveyard gDmg2 btDfcBackBt2 ⟨0⟩
  let dfcBCard := namedGraveyardCard gDfcBBack0 ⟨0⟩ "Calm Bloodscout Test"
  let (gDfcBBack1, dfcBBackId) := gDfcBBack0.move dfcBCard.id .battlefield (some ⟨0⟩) (nightBack := true)
  let dfcOk :=
    (gDfcF.object! dfcFId).status.plusOnePlusOne == 2 &&
    (gDfcFTrans.object! dfcFId).status.plusOnePlusOne == 2 &&
    (gDfcB.object! dfcBId).status.plusOnePlusOne == 0 &&
    (gDfcBTrans.object! dfcBId).status.plusOnePlusOne == 0 &&
    (gDfcBBack1.object! dfcBBackId).status.transformed &&
    (gDfcBBack1.object! dfcBBackId).status.plusOnePlusOne == 2
  -- (iv) CR 616.1g Counter replacements:
  -- *Doubling Season*: Bloodthirst 2 -> 4, Bloodthirst X (dmg 2) -> 4
  let gDsN := btCastToBf (addPermanent gDmg2 btDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ btBloodthirst2
  let gDsX := btCastToBf (addPermanent gDmg2 btDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ btWoodKin
  -- *Doc Samson* applies ONCE across cumulative Bloodthirst instances (CR 122.6 / 616.1g):
  -- Bloodthirst 1 + Bloodthirst 3 = 4 raw + 1 = 5 (NOT 6!)
  let gSamsonMix := btCastToBf (addPermanent gDmg2 btDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ btMixedBt13
  -- Non-commuting *Doc Samson* + *Doubling Season* interactive CR 616.1 choice on Bloodthirst 2:
  -- Doc Samson first -> (2 + 1) * 2 = 6; Doubling Season first -> (2 * 2) + 1 = 5!
  let gNcBase := addToHand (btEveryColor (addPermanent (addPermanent gDmg2 btDocSamson ⟨0⟩ ⟨0⟩)
    btDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) btBloodthirst2 ⟨0⟩
  let ncId := (handCardNamed gNcBase ⟨0⟩ "Gorehorn Minotaurs Test").id
  let gNcPrompt := btResolveToReplacement (mustApply (mustApply gNcBase ⟨0⟩ (.cast ncId)) ⟨0⟩ .pay)
  let (ncFirstPlus, ncFirstDouble) :=
    match gNcPrompt.pending with
    | .chooseReplacement p choices =>
      let pickPlus := choices.find? (fun c => c.kind == .extraCounterOnPermanents)
      let pickDbl := choices.find? (fun c => c.kind == .multiplyCountersPut)
      let gP := match pickPlus with
        | some c => Idle.settle (mustApply gNcPrompt p (.chooseReplacement c)) 30
        | none => gNcPrompt
      let gD := match pickDbl with
        | some c => Idle.settle (mustApply gNcPrompt p (.chooseReplacement c)) 30
        | none => gNcPrompt
      ((namedPermanent gP "Gorehorn Minotaurs Test").status.plusOnePlusOne,
       (namedPermanent gD "Gorehorn Minotaurs Test").status.plusOnePlusOne)
    | _ => (0, 0)
  -- *Solemnity* (`cantHaveCountersPutOn`, CR 101.2) prevents all Bloodthirst counters!
  let gSolN := btCastToBf (addPermanent gDmg2 btSolemnity ⟨0⟩ ⟨0⟩) ⟨0⟩ btBloodthirst2
  let gSolX := btCastToBf (addPermanent gDmg2 btSolemnity ⟨0⟩ ⟨0⟩) ⟨0⟩ btWoodKin
  -- Coexistence with Graft, Modular, printed enters-with +1/+1, and CR 704.5q -1/-1 annihilation!
  let gGraft := btCastToBf gDmg2 ⟨0⟩ btBloodthirstAndGraft   -- 2 + 2 = 4
  let gMod := btCastToBf gDmg2 ⟨0⟩ btBloodthirstAndModular   -- 2 + 1 = 3
  let gPrt := btCastToBf gDmg2 ⟨0⟩ btBloodthirstAndPrinted   -- 2 + 1 = 3
  let gAnnih := btCastToBf (addPermanent gDmg2 btMinusOneGlobal ⟨0⟩ ⟨0⟩) ⟨0⟩ btBloodthirst2 -- 2 +1/+1 & 1 -1/-1 -> 1 +1/+1
  let replOk :=
    (namedPermanent gDsN "Gorehorn Minotaurs Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gDsX "Petrified Wood-Kin Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gSamsonMix "Split-Thirst Ravager Test").status.plusOnePlusOne == 5 &&
    ncFirstPlus == 6 && ncFirstDouble == 5 &&
    (namedPermanent gSolN "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gSolX "Petrified Wood-Kin Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gGraft "Grafted Bloodkin Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gMod "Modular Bloodbot Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gPrt "Bonus Bloodkin Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gAnnih "Gorehorn Minotaurs Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAnnih "Gorehorn Minotaurs Test").status.minusOneMinusOne == 0
  ctrlEtbOk && cloneOk && dfcOk && replOk

/-! ### 6. Layers 1a/3/6, Morph, Phasing, 3-Player FFA (CR 800.4i), 2HG (CR 810.9) & Replay -/

#guard
  let gDmg2 := btCastTargetPlayer (btCastTargetPlayer btMain ⟨0⟩ btShock1 ⟨1⟩) ⟨0⟩ btShock1 ⟨1⟩
  -- (i) Layer 1a token copy enters with Bloodthirst counters!
  let gCp0 := addPermanent gDmg2 btBloodthirst2 ⟨0⟩ ⟨0⟩
  let origBtId := (namedPermanent gCp0 "Gorehorn Minotaurs Test").id
  let gCp1 := btCastTargetPerm gCp0 ⟨0⟩ btTokenCopySpell origBtId
  let tokCopies := (gCp1.permanentsOf ⟨0⟩).filter (fun o => o.id != origBtId && gCp1.name o == "Gorehorn Minotaurs Test")
  let copyTokOk := tokCopies.size == 1 && tokCopies[0]!.status.plusOnePlusOne == 2
  -- (ii) Layer 6 grants (Emblem, `Max speed —` incl. CR 702.178b non-battlefield guard,
  -- `Solved —`, `∞ —`, Backup CR 702.165), removals (*Dress Down*, selective `loseKeywords`),
  -- CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, & keyword predicates!
  let gMsNo := btCastToBf gDmg2 ⟨0⟩ btMaxSpeedCard
  let gMs4Base : Game := { gDmg2 with players := gDmg2.players.map fun (pl : Player) =>
    if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl }
  let gMs4Hand := addToHand gMs4Base btMaxSpeedCard ⟨0⟩
  let msHandObj := handCardNamed gMs4Hand ⟨0⟩ "Speed Bloodkin Test"
  let gMs4 := btCastToBf gMs4Base ⟨0⟩ btMaxSpeedCard
  let maxSpeedOk :=
    (namedPermanent gMsNo "Speed Bloodkin Test").status.plusOnePlusOne == 0 &&
    !gMs4Hand.hasBloodthirst msHandObj && -- CR 702.178b: NOT granted in hand!
    (namedPermanent gMs4 "Speed Bloodkin Test").status.plusOnePlusOne == 2 &&
    gMs4.hasBloodthirst (namedPermanent gMs4 "Speed Bloodkin Test")
  -- *Dress Down* suppresses printed Bloodthirst on ETB (CR 614.12); selective `Creatures lose bloodthirst 2`
  -- removes Bloodthirst 2 while keeping Bloodthirst X on `btMixedBt2AndX`!
  let gDdEtb := btCastToBf (addPermanent gDmg2 btDressDown ⟨1⟩ ⟨1⟩) ⟨0⟩ btBloodthirst2
  let gSelLoseEtb := btCastToBf (addPermanent gDmg2 btStaticLoseBt2 ⟨1⟩ ⟨1⟩) ⟨0⟩ btMixedBt2AndX
  -- CR 613.7a timestamps: lose bloodthirst 2 THEN grant bloodthirst 2 -> 2 counters; reverse -> 0!
  let btGrant2Lord : CardDef :=
    fromOracle [
      "Bloodrage Banner2 Test", "{2}{R}", "Enchantment",
      "Creatures you control have bloodthirst 2."
    ]
  let gTsL6A := btCastToBf (addPermanent (addPermanent gDmg2 btStaticLoseBt2 ⟨1⟩ ⟨1⟩) btGrant2Lord ⟨0⟩ ⟨0⟩) ⟨0⟩ btVanillaBear
  let gTsL6B := btCastToBf (addPermanent (addPermanent gDmg2 btGrant2Lord ⟨0⟩ ⟨0⟩) btStaticLoseBt2 ⟨1⟩ ⟨1⟩) ⟨0⟩ btVanillaBear
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Bloodthirst 2 while keeping Bloodthirst X (and vice versa)!
  let gCh2 := btCastToBf (addPermanent gDmg2 btCantHaveBt2 ⟨1⟩ ⟨1⟩) ⟨0⟩ btMixedBt2AndX
  let gChX := btCastToBf (addPermanent gDmg2 btCantHaveBtX ⟨1⟩ ⟨1⟩) ⟨0⟩ btMixedBt2AndX
  -- CR 613.8 dependency: `"Creatures with bloodthirst have lifelink."` sees `"Creatures you control have bloodthirst 3."`
  -- regardless of entry order!
  let gDepA := addPermanent (addPermanent (addPermanent btMain btPredDepLifelink ⟨0⟩ ⟨0⟩)
    btStaticLordBt3 ⟨0⟩ ⟨0⟩) btVanillaBear ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent btMain btStaticLordBt3 ⟨0⟩ ⟨0⟩)
    btPredDepLifelink ⟨0⟩ ⟨0⟩) btVanillaBear ⟨0⟩ ⟨0⟩
  -- Keyword predicates (`with bloodthirst` matches Bloodthirst 0, Bloodthirst 2, AND Bloodthirst X;
  -- `with bloodthirst X` matches Bloodthirst X only; `without bloodthirst` matches Vanilla Bear only)!
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (addPermanent btMain btPredBuff ⟨0⟩ ⟨0⟩) btPredXBuff ⟨0⟩ ⟨0⟩) btWithoutCantBlock ⟨0⟩ ⟨0⟩)
    btBloodthirst2 ⟨1⟩ ⟨1⟩) btBloodthirst0 ⟨1⟩ ⟨1⟩) btWoodKin ⟨1⟩ ⟨1⟩) btVanillaBear ⟨1⟩ ⟨1⟩
  let pBt2 := namedPermanent gPred "Gorehorn Minotaurs Test"
  let pBt0 := namedPermanent gPred "Calm Thirst Hound Test"
  let pBtX := namedPermanent gPred "Petrified Wood-Kin Test"
  let pVan := namedPermanent gPred "Vanilla Bear Bt Test"
  let layer6Ok :=
    (namedPermanent gDdEtb "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gSelLoseEtb "Hybrid Bloodkin Test").status.plusOnePlusOne == 2 && -- only Bloodthirst X (2)
    (namedPermanent gTsL6A "Vanilla Bear Bt Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gTsL6B "Vanilla Bear Bt Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gCh2 "Hybrid Bloodkin Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gChX "Hybrid Bloodkin Test").status.plusOnePlusOne == 2 &&
    gDepA.hasLifelink (namedPermanent gDepA "Vanilla Bear Bt Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Vanilla Bear Bt Test") &&
    gPred.power pBt2 == 4 && gPred.power pBt0 == 3 &&
    gPred.power pBtX == 6 && gPred.power pVan == 2 && -- Wood-Kin 3 + 1 (bloodthirst) + 2 (bloodthirst X) = 6!
    gPred.mayDeclareAsBlocker pBt2 && gPred.mayDeclareAsBlocker pBt0 &&
    gPred.mayDeclareAsBlocker pBtX && !gPred.mayDeclareAsBlocker pVan
  -- Additional Layer 6 runtime paths: Emblem (CR 114.4), Equipment, Aura, `Solved —`, `∞ —`,
  -- Backup (CR 702.165), EOT temp grant + cleanup expiry, and selective targeted `loseKeywords`!
  let gEmb := btCastToBf (btCastToBf gDmg2 ⟨0⟩ btEmblemBt2) ⟨0⟩ btVanillaBear
  let gEq0 := addPermanent (addPermanent (btEveryColor btMain ⟨0⟩ 10) btVanillaBear ⟨0⟩ ⟨0⟩) btEquipmentBt2 ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Bt Test").id
  let eqId := (namedPermanent gEq0 "Bloodthirst Blade Test").id
  let gEq1 := Idle.settle
    (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 40
  let gAura0 := addPermanent btMain btVanillaBear ⟨0⟩ ⟨0⟩
  let auraBearId := (namedPermanent gAura0 "Vanilla Bear Bt Test").id
  let gAura1 := btCastTargetPerm gAura0 ⟨0⟩ btAuraBtX auraBearId
  let gCase0 := addPermanent (addPermanent (addPermanent btMain btSolvedCase ⟨0⟩ ⟨0⟩) btVanillaBear ⟨0⟩ ⟨0⟩) btVanillaBear ⟨0⟩ ⟨0⟩
  let caseId := (namedPermanent gCase0 "Case of the Blood Hunt Test").id
  let gCaseSolved := btAdvanceToMainOf gCase0 ⟨1⟩
  let gInf0 := addPermanent (btEveryColor btMain ⟨0⟩ 10) btInfinityCard ⟨0⟩ ⟨0⟩
  let infCardId := (namedPermanent gInf0 "Harnessed Bloodkin Test").id
  let gInf1 := Idle.settle (mustApply (mustApply gInf0 ⟨0⟩ (.activate infCardId 0)) ⟨0⟩ .pay) 40
  let gBk0 := addPermanent btMain btVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Bt Test").id
  let gBkCast := addToHand (btEveryColor gBk0 ⟨0⟩ 10) btBackupCard ⟨0⟩
  let bkCardId := (handCardNamed gBkCast ⟨0⟩ "Bloodthirst Mentor Test").id
  let gBkEnter := passBoth (mustApply (mustApply gBkCast ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay)
  let gBkRes : Game :=
    match gBkEnter.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEnter p (.target (.permanent bkBearId))) 40
    | _ => Idle.settle gBkEnter 40
  let gTmp0 := btCastToBf (addPermanent btMain btVanillaBear ⟨0⟩ ⟨0⟩) ⟨0⟩ btTempGrantBt2
  let gTmpNext := btAdvanceToMainOf gTmp0 ⟨0⟩
  let gLoseBase := addPermanent btMain btMixedBt2AndX ⟨0⟩ ⟨0⟩
  let loseId := (namedPermanent gLoseBase "Hybrid Bloodkin Test").id
  let gLose2 := btCastTargetPerm gLoseBase ⟨0⟩ btLoseBt2 loseId
  let gLoseX := btCastTargetPerm gLoseBase ⟨0⟩ btLoseBtX loseId
  let extraL6Ok :=
    (namedPermanent gEmb "Vanilla Bear Bt Test").status.plusOnePlusOne == 2 &&
    gEmb.hasBloodthirst (namedPermanent gEmb "Vanilla Bear Bt Test") &&
    gEq1.hasBloodthirst (gEq1.object! eqBearId) &&
    gAura1.hasBloodthirstX (gAura1.object! auraBearId) &&
    !gCase0.hasBloodthirst (gCase0.object! caseId) &&
    gCaseSolved.hasBloodthirst (gCaseSolved.object! caseId) &&
    !gInf0.hasBloodthirst (gInf0.object! infCardId) &&
    gInf1.hasBloodthirst (gInf1.object! infCardId) &&
    (gBkRes.object! bkBearId).status.plusOnePlusOne == 1 &&
    gBkRes.hasBloodthirst (gBkRes.object! bkBearId) &&
    gTmp0.hasBloodthirst (namedPermanent gTmp0 "Vanilla Bear Bt Test") &&
    !gTmpNext.hasBloodthirst (namedPermanent gTmpNext "Vanilla Bear Bt Test") &&
    gLose2.hasBloodthirstX (gLose2.object! loseId) &&
    (KeywordAbility.bloodthirstValues (gLose2.currentKeywords (gLose2.object! loseId))).isEmpty &&
    !gLoseX.hasBloodthirstX (gLoseX.object! loseId) &&
    KeywordAbility.bloodthirstValues (gLoseX.currentKeywords (gLoseX.object! loseId)) == #[2]
  -- (iii) Face-down Morph masking (CR 708.2a / 708.8 / 116.2b):
  -- Printed Bloodthirst masked when cast face-down; turning face up does NOT add counters;
  -- external battlefield grant `"Creatures you control have bloodthirst 3."` AND CR 400.7b
  -- static spell grant `"Creature spells you cast have bloodthirst 2."` DO apply to face-down Morph!
  let gMorph0 := addToHand (btEveryColor gDmg2 ⟨0⟩ 10) btMorphBt2 ⟨0⟩
  let mCid := (handCardNamed gMorph0 ⟨0⟩ "Veiled Bloodhound Test").id
  let gMorph1 := Idle.settle
    (mustApply (mustApply (mustApply gMorph0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mPerm := (gMorph1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMorphUp := Idle.settle
    (mustApply (mustApply (btEveryColor gMorph1 ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 40
  let gMorphGrant0 := addToHand (btEveryColor (addPermanent gDmg2 btStaticLordBt3 ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) btMorphBt2 ⟨0⟩
  let mgCid := (handCardNamed gMorphGrant0 ⟨0⟩ "Veiled Bloodhound Test").id
  let gMorphGrant1 := Idle.settle
    (mustApply (mustApply (mustApply gMorphGrant0 ⟨0⟩ (.cast mgCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mgPerm := (gMorphGrant1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMorphSpell0 := addToHand (btEveryColor (addPermanent gDmg2 btStaticSpellGrantBt2 ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) btMorphBt2 ⟨0⟩
  let msCid := (handCardNamed gMorphSpell0 ⟨0⟩ "Veiled Bloodhound Test").id
  let gMorphSpell1 := Idle.settle
    (mustApply (mustApply (mustApply gMorphSpell0 ⟨0⟩ (.cast msCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let msPerm := (gMorphSpell1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let morphOk :=
    mPerm.status.plusOnePlusOne == 0 &&
    !(gMorphUp.object! mPerm.id).status.faceDown &&
    (gMorphUp.object! mPerm.id).status.plusOnePlusOne == 0 &&
    mgPerm.status.plusOnePlusOne == 3 &&
    msPerm.status.plusOnePlusOne == 2 &&
    gMorphSpell1.hasBloodthirst msPerm
  -- (iv) Phasing out and back in (CR 702.26b,d) does NOT re-trigger Bloodthirst!
  let gPh0 := btCastToBf btMain ⟨0⟩ btBloodthirst2
  let phId := (namedPermanent gPh0 "Gorehorn Minotaurs Test").id
  let gPh1 := btCastTargetPerm gPh0 ⟨0⟩ btPhaseOut phId
  let gPh2 := btAdvanceToMainOf gPh1 ⟨0⟩
  let gPh3 := btCastTargetPlayer gPh2 ⟨0⟩ btShock1 ⟨1⟩
  let phaseOk :=
    (gPh1.findObject? phId).any (·.status.phasedOut) &&
    (gPh2.object! phId).isOnBattlefield &&
    (gPh2.object! phId).status.plusOnePlusOne == 0 &&
    (gPh3.object! phId).status.plusOnePlusOne == 0
  -- (v) 3-player FFA multiplayer (incl. CR 800.4i departed opponent!):
  -- Opp A takes 3, Opp B takes 2 -> Bloodthirst X = 5!
  -- Opp A then concedes (leaves the game!) -> Opp A's 3 damage STILL counts per CR 800.4i!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := btCastTargetPlayer g3p0 p0_3 btBolt3 opp3A
  let g3p2 := btCastTargetPlayer g3p1 p0_3 btShock1 opp3B
  let g3p3 := btCastTargetPlayer g3p2 p0_3 btShock1 opp3B
  let g3pX := btCastToBf g3p3 p0_3 btWoodKin -- 3 + 1 + 1 = 5
  -- Now test CR 800.4i: ONLY opp3A takes 3 damage, then opp3A concedes -> P0 casts Bloodthirst 2 & Bloodthirst X!
  let g3pDep0 := mustApply g3p1 opp3A .concede
  let g3pDepN := btCastToBf g3pDep0 p0_3 btBloodthirst2
  let g3pDepX := btCastToBf g3pDep0 p0_3 btWoodKin
  let ffaOk :=
    (namedPermanent g3pX "Petrified Wood-Kin Test").status.plusOnePlusOne == 5 &&
    (g3pDep0.findPlayer? opp3A).any (·.leftTheGame) &&
    g3pDep0.opponentDamageDealtThisTurn p0_3 == 3 &&
    (namedPermanent g3pDepN "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2 &&
    (namedPermanent g3pDepX "Petrified Wood-Kin Test").status.plusOnePlusOne == 3
  -- (vi) Two-Headed Giant (CR 102.3 / 810.9):
  -- Damage to TEAMMATE does NOT enable Bloodthirst; damage to BOTH opposing heads sums for Bloodthirst X!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let g2hMateDmg := btCastTargetPlayer g2h0 p0 btBolt3 mate
  let g2hAfterMateN := btCastToBf g2hMateDmg p0 btBloodthirst2
  let g2hAfterMateX := btCastToBf g2hMateDmg p0 btWoodKin
  -- Now deal 2 to each opponent (2 to opp2A + 2 to opp2B = 4) + 1 more to opp2A = 5 total!
  let g2hOppDmg1 := btCastToBf g2hMateDmg p0 btEachOpp2
  let g2hOppDmg2 := btCastTargetPlayer g2hOppDmg1 p0 btShock1 opp2A
  let g2hAfterOppN := btCastToBf g2hOppDmg2 p0 btBloodthirst2
  let g2hAfterOppX := btCastToBf g2hOppDmg2 p0 btWoodKin
  let twoHgOk :=
    g2hMateDmg.opponentDamageDealtThisTurn p0 == 0 &&
    (namedPermanent g2hAfterMateN "Gorehorn Minotaurs Test").status.plusOnePlusOne == 0 &&
    (namedPermanent g2hAfterMateX "Petrified Wood-Kin Test").status.plusOnePlusOne == 0 &&
    g2hOppDmg2.opponentDamageDealtThisTurn p0 == 5 &&
    (namedPermanent g2hAfterOppN "Gorehorn Minotaurs Test").status.plusOnePlusOne == 2 &&
    (namedPermanent g2hAfterOppX "Petrified Wood-Kin Test").status.plusOnePlusOne == 5
  -- (vii) Deterministic `Game.replayEvents` replay across damage -> Bloodthirst N + Bloodthirst X + Bloodlord!
  let gRp0 := addPermanent btMain btBloodlordOfVaasgoth ⟨0⟩ ⟨0⟩
  let gRp1 := btCastTargetPlayer gRp0 ⟨0⟩ btBolt3 ⟨1⟩
  let gRp2 := btCastToBf gRp1 ⟨0⟩ btMixedBt2AndX
  let gRp3 := btCastToBf gRp2 ⟨0⟩ btVanillaVampire
  let replayed := gRp0.replayEvents (gRp3.events.extract gRp0.events.size gRp3.events.size)
  let replayOk :=
    (namedPermanent replayed "Hybrid Bloodkin Test").status.plusOnePlusOne == 5 &&
    (namedPermanent replayed "Child of Night Bt Test").status.plusOnePlusOne == 3 &&
    replayed.hasBloodthirst (namedPermanent replayed "Child of Night Bt Test") &&
    replayed.events.size == gRp3.events.size
  copyTokOk && maxSpeedOk && layer6Ok && extraL6Ok && morphOk && phaseOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Bloodthirst
end

/-! ## Consolidated from `Ravenous.lean` -/

section
/-!
# Ravenous (CR 702.156)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.156 (`702.156a`) and CR 107.3m:
- Parser, AST, `MechanicKeyword.ravenous`, `Keyword.ravenous`, `KeywordTag`,
  `KeywordAbility.isCumulative`, `KeywordAbility.isRavenous`, `KeywordAbility.hasRavenous`,
  `KeywordAbility.ravenousCount`, `KeywordAbility.isStackTransferableEtbKeyword`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity
  (CR 612.1 / 612.2 / 207.2a / 702.1), CR 122.1b non-keyword-counter guard, negative parse
  guards (`Ravenous 2`, `Ravenous X`), verbatim Warhammer 40,000 (*40K*) card fixtures
  (*Aberrant*, *Hormagaunt Horde*, *Termagant Swarm*, *Tyrant Guard*, *Zoanthrope*), and
  `renderFullOracle` structural `BEq CardDef` round-trips across standalone, reminder-text,
  inline, duplicate, double-`{X}`, additional/alternative `{X}` cost, noncreature Artifact,
  transforming DFC, Morph, static/global/Equipment/Aura/Emblem/token/mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`)/Backup/temporary, triggered stack-spell, static spell
  (`"Creature spells you cast have ravenous."`), next-spell, keyword-predicate
  (`with` / `without ravenous`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- Core CR 702.156a & CR 107.3m semantics across the `X` threshold boundary (`0, 1, 4, 5, 6`):
  - `X = 0`: enters with `0` `+1/+1` counters (no `"one or more"` counter replacements such as
    *Hardened Scales* / *Doubling Season* apply), `0/0` dies immediately to CR 704.5f SBA while
    `1/1` survives, and Ravenous draw trigger does NOT trigger
  - `X = 1` / `X = 4`: enters with `1` / `4` `+1/+1` counters (surviving `0/0` SBA) with NO draw
    trigger (`X < 5`)
  - `X = 5` / `X = 6`: enters directly with `5` / `6` `+1/+1` counters (visible immediately to
    post-ETB P/T triggers like Ferocious and to *Zoanthrope*'s `Warp Blast` ETB trigger), and
    puts the Ravenous draw trigger on the stack with a priority window before drawing `1` card
  - Explicit CR 702.156a wording equivalence (`"This creature enters with X +1/+1 counters on it."`
    + `"When this creature enters, if X is 5 or more, draw a card."`, incl. post-departure LKI)
  - Double-`{X}` (`{X}{X}{G}`), `{X}` in additional (`Kicker {X}`) and alternative (`Warp {X}`)
    costs per CR 107.3m, noncreature Artifact permanents (CR 700.7 / 122.1), spell cost
    reductions preserving chosen `X` (CR 107.3a / 601.2f), cast `"without paying its mana cost"`
    forcing `X = 0` (CR 107.3b), non-cast entry paths (reanimate, blink CR 400.7 after prior
    `X = 5` cast, hand/library put, battlefield token copy) forcing `X = 0`, countered onto the
    battlefield (*Desertion* / `verb = .counter`, CR 107.3m) forcing `X = 0`, and `StackOp.setChosenX`
    updating `X` on the stack before resolution
- CR 707.10f stack spell copies (*Magus Lucea Kane* pattern) & CR 616.1c *Clone* / *Altered Ego*:
  - Copying a Ravenous spell cast with `X = 5` on the stack produces a token entering with `5`
    `+1/+1` counters and a Ravenous draw trigger, followed by the original doing the same
  - *Clone* (no `{X}`) copying a battlefield Ravenous creature gets `X = 0`; an `{X}` copy spell
    cast with `X = 5` copying a battlefield Ravenous creature inherits `X = 5` (`5` counters +
    draw trigger per CR 616.1c / 107.3m); a Ravenous spell (`X = 5`) entering as a copy of a
    vanilla creature gets `0` counters and no draw trigger
- CR 603.4 intervening-if counter independence, CR 616.1 counter replacements, & draw pipeline:
  - `X = 4` + *Doubling Season* (`8` counters) or *Doc Samson* (`5` counters): `X = 4 < 5`, so
    Ravenous still does NOT trigger (official *40K* Gatherer ruling)
  - `X = 5` + *Solemnity* (`cantHaveCountersPutOn`): `0/0` enters with `0` counters and dies
    immediately to CR 704.5f SBA, yet Ravenous STILL triggers and resolves to draw a card!
  - `X = 5` + *Doubling Season* (`10`), *Doc Samson* (`6`), non-commuting *Doc Samson* + *Doubling
    Season* interactive CR 616.1 ordering (`11` vs. `12`), coexistence with printed `entersWithXPlusOne`
    (`5 + 5 = 10`) / `Graft` / `Modular` / `Bloodthirst` / `Unleash` without `ReplacementId`
    collision, and CR 704.5q `-1 / -1` annihilation
  - Draw pipeline: `cantDrawCards`, draw-doubling replacement, and empty-library CR 704.5b loss
- Mid-stack edge cases & CR 603.2d ETB trigger doubling/suppression:
  - Mid-stack removal (`Murder`, bounce, exile, blink CR 400.7), phasing out (CR 702.26b),
    ability loss (*Dress Down*, CR 113.7a), control change (CR 603.3a / 109.5), and instant-speed
    `Monstrosity 2` (CR 701.37c vs. CR 107.3m) — Ravenous STILL sees spell `X = 5` and draws
  - *Stifle* countering the draw trigger while keeping the `5` counters; stack copy of the trigger
    drawing an additional card; *Panharmonicon* doubling only the draw trigger (`2` draws, `5`
    counters); *Torpor Orb* suppressing only the draw trigger (`0` draws, `5` counters)
- CR 113.2c cumulative multiple instances & CR 400.7a–b stack-spell grants:
  - Printed duplicate `Ravenous, ravenous`: `X = 3` → `6` counters & `0` draws; `X = 5` → `10`
    counters & `2` independent draw triggers (*Stifle* counters only 1; *Doc Samson* applies once
    to the combined `10` counters → `11`)
  - CR 400.7a triggered stack-spell grant, one-shot next-spell grant, & CR 400.7b static spell
    grant (`"Creature spells you cast have ravenous."`), including exact CR 613.7a–b timestamps vs.
    *Dress Down*, pre-resolution source removal, and battlefield persistence
- CR 616.1b control-change ETB (*Gather Specimens*), Morph masking (CR 708.2a / 708.8), DFCs
  (CR 712.11a / 712.15), Layers 1a/3/6 (CR 612.2, `Max speed —` CR 702.178b, `Solved —`, `∞ —`,
  Equipment/Aura/Emblem/Backup/temporary grants, removals, timestamps, `cantHaveKeywords`,
  CR 613.8 dependencies, predicates), 3-player FFA (CR 800.4a), Two-Headed Giant per-head draw
  isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Ravenous
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def ravWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def ravMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ravEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def ravRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def ravPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

/-- Cast an `{X}` card from hand choosing `x`, pay, and stop while the spell is on the stack. -/
private def ravCastXToStack (g : Game) (p : PlayerId) (card : CardDef) (x : Nat) : Game :=
  let g0 := ravPassTo g p
  let g1 := addToHand (ravEveryColor g0 p (x * 2 + 10)) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.chooseX x)
  mustApply g3 p .pay

/-- Cast an `{X}` card from hand choosing `x`, pay, and settle all stack resolutions. -/
private def ravCastXToBf (g : Game) (p : PlayerId) (card : CardDef) (x : Nat) : Game :=
  Idle.settle (ravCastXToStack g p card x) 60

/-- Cast a non-`{X}` card from hand and settle. -/
private def ravCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := ravPassTo g p
  let g1 := addToHand (ravEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 60

/-- Cast a spell targeting a permanent and settle. -/
private def ravCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef) (target : ObjectId) : Game :=
  let g0 := ravPassTo g p
  let g1 := addToHand (ravEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 60

/-- Cast a spell targeting a stack object (spell or ability) and settle. -/
private def ravCastTargetStack (g : Game) (p : PlayerId) (card : CardDef) (target : ObjectId) : Game :=
  let g0 := ravPassTo g p
  let g1 := addToHand (ravEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.card target))) p .pay) 60

private def ravGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

/-- Advance turn-by-turn until `target`'s precombat main phase. -/
private def ravAdvanceToMainOf (g : Game) (target : PlayerId) : Game :=
  let startTurn := g.turnNumber
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.turnNumber > startTurn && g.activePlayer == target && g.step == .precombatMain &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let g' := if g.pending == .none then mustApply g g.priority .pass else Idle.settle g 20
        go g' n
  go g 160

/-- Pass priority once for every living player (resolves the top of stack in 2P and multiplayer). -/
private def ravPassAll (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 => go (mustApply g g.priority .pass) n
  go g g.livingPlayers.size

-- Verbatim Warhammer 40,000 (*40K*) Gatherer card fixtures
private def ravAberrant : CardDef :=
  fromOracle [
    "Aberrant", "{X}{1}{G}", "Creature — Tyranid Mutant", "0/0",
    "Ravenous (This creature enters with X +1/+1 counters on it. If X is 5 or more, draw a card when it enters.)",
    "Trample",
    "Heavy Power Hammer — Whenever this creature deals combat damage to a player, destroy target artifact or enchantment that player controls."
  ]

private def ravHormagauntHorde : CardDef :=
  fromOracle [
    "Hormagaunt Horde", "{X}{G}", "Creature — Tyranid", "1/1",
    "Ravenous (This creature enters with X +1/+1 counters on it. If X is 5 or more, draw a card when it enters.)",
    "Endless Swarm — Whenever a land you control enters, you may pay {2}{G}. If you do, return this card from your graveyard to your hand."
  ]

private def ravTermagantSwarm : CardDef :=
  fromOracle [
    "Termagant Swarm", "{X}{G}", "Creature — Tyranid", "0/0",
    "Ravenous (This creature enters with X +1/+1 counters on it. If X is 5 or more, draw a card when it enters.)",
    "Death Frenzy — When this creature dies, create a number of 1/1 green Tyranid creature tokens equal to this creature's power."
  ]

private def ravTyrantGuard : CardDef :=
  fromOracle [
    "Tyrant Guard", "{X}{2}{G}", "Creature — Tyranid", "3/3",
    "Ravenous (This creature enters with X +1/+1 counters on it. If X is 5 or more, draw a card when it enters.)",
    "Shieldwall — Sacrifice this creature: Creatures you control with counters on them gain hexproof and indestructible until end of turn."
  ]

private def ravZoanthrope : CardDef :=
  fromOracle [
    "Zoanthrope", "{X}{U}{R}", "Creature — Tyranid", "0/0",
    "Ravenous (This creature enters with X +1/+1 counters on it. If X is 5 or more, draw a card when it enters.)",
    "Flying, ward {2}",
    "Warp Blast — When this creature enters, it deals X damage to any target."
  ]

-- Synthetic fixtures for targeted CR 702.156a / 107.3m edge cases
private def ravInlineTrample : CardDef :=
  fromOracle [
    "Spined Tyranid Rav Test", "{X}{G}", "Creature — Tyranid", "0/0",
    "Trample, ravenous"
  ]

private def ravExplicitWording : CardDef :=
  fromOracle [
    "Explicit Ravenous Hydra Test", "{X}{G}", "Creature — Hydra", "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature enters, if X is 5 or more, draw a card."
  ]

private def ravDoubleX : CardDef :=
  fromOracle [
    "Twin-Spire Brood Rav Test", "{X}{X}{G}", "Creature — Tyranid", "0/0",
    "Ravenous"
  ]

private def ravKickerX : CardDef :=
  fromOracle [
    "Kicked Brood Rav Test", "{1}{G}", "Creature — Tyranid", "1/1",
    "Kicker {X}",
    "Ravenous"
  ]

private def ravWarpX : CardDef :=
  fromOracle [
    "Warped Brood Rav Test", "{1}{G}", "Creature — Tyranid", "1/1",
    "Warp {X}{G}",
    "Ravenous"
  ]

private def ravEscapeXWithAddCost : CardDef :=
  fromOracle [
    "Escaping Brood Rav Test", "{1}{G}", "Creature — Tyranid", "1/1",
    "As an additional cost to cast this spell, discard a card or pay {2}.",
    "Escape—{X}{G}, Exile two other cards from your graveyard.",
    "Ravenous"
  ]

private def ravKickerXWithAddCost : CardDef :=
  fromOracle [
    "Kicked Taxed Brood Rav Test", "{1}{G}", "Creature — Tyranid", "1/1",
    "As an additional cost to cast this spell, discard a card or pay {2}.",
    "Kicker {X}",
    "Ravenous"
  ]

private def ravNoncreatureArtifact : CardDef :=
  fromOracle [
    "Bio-Spore Pod Rav Test", "{X}{2}", "Artifact",
    "Ravenous"
  ]

private def ravDupPrinted : CardDef :=
  fromOracle [
    "Twin-Ravenous Maw Test", "{X}{G}", "Creature — Tyranid", "0/0",
    "Ravenous",
    "Ravenous"
  ]

private def ravWithPrintedX : CardDef :=
  fromOracle [
    "Doubled-X Brood Rav Test", "{X}{G}", "Creature — Hydra", "0/0",
    "Ravenous",
    "This creature enters with X +1/+1 counters on it."
  ]

private def ravWithGraft : CardDef :=
  fromOracle [
    "Grafted Brood Rav Test", "{X}{G}", "Creature — Mutant", "0/0",
    "Ravenous",
    "Graft 2"
  ]

private def ravWithMonstrosity : CardDef :=
  fromOracle [
    "Monstrous Brood Rav Test", "{X}{G}", "Creature — Hydra", "0/0",
    "Ravenous",
    "{X}{G}: Monstrosity X."
  ]

private def ravVanillaX : CardDef :=
  fromOracle [
    "Blank X Ooze Rav Test", "{X}{G}", "Creature — Ooze", "0/0"
  ]

private def ravVanillaBear : CardDef :=
  fromOracle ["Vanilla Bear Rav Test", "{1}{G}", "Creature — Bear", "2/2"]

private def ravCopyXSpell : CardDef :=
  fromOracle [
    "Shifting Ego Rav Test", "{X}{2}{G}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def ravNormalClone : CardDef :=
  fromOracle [
    "Plain Clone Rav Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def ravRavenousClone : CardDef :=
  fromOracle [
    "Ravenous Clone Rav Test", "{X}{2}{U}", "Creature — Shapeshifter", "0/0",
    "Ravenous",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def ravCopySpellOnStack : CardDef :=
  fromOracle [
    "Brood Fork Rav Test", "{1}{U}", "Instant",
    "Copy target creature spell you control."
  ]

private def ravCopyAbilityOnStack : CardDef :=
  fromOracle [
    "Resonator Pulse Rav Test", "{2}", "Instant",
    "Copy target triggered ability you control."
  ]

private def ravSetX5 : CardDef :=
  { name := "Empower X5 Rav Test"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some { effect := {
      targets := TargetSpec.ofDomain (.object .stack .anyObject)
      body := .stack (.setChosenX (.target 0) (.const 5)) } } }

private def ravSetX3 : CardDef :=
  { name := "Dampen X3 Rav Test"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some { effect := {
      targets := TargetSpec.ofDomain (.object .stack .anyObject)
      body := .stack (.setChosenX (.target 0) (.const 3)) } } }

private def ravDesertion : CardDef :=
  { name := "Desertion Rav Test"
    manaCost := ManaCost.ofColor .blue
    types := #[.instant]
    spellAbility := some { effect := {
      targets := TargetSpec.ofDomain (.object .stack (.hasType .creature))
      body := .stack (.counterStack (.target 0) (ifMatchingToBattlefield? := some (.hasType .creature))) } } }

private def ravTriggerSpellGrant : CardDef :=
  fromOracle [
    "Hive Tyrant Herald Rav Test", "{2}{G}", "Creature — Tyranid", "2/2",
    "Whenever you cast a creature spell, it gains ravenous."
  ]

private def ravStaticSpellGrant : CardDef :=
  fromOracle [
    "Synapse Nexus Rav Test", "{2}{G}", "Enchantment",
    "Creature spells you cast have ravenous."
  ]

private def ravNextSpellGrant : CardDef :=
  fromOracle [
    "Ravenous Call Rav Test", "{G}", "Sorcery",
    "The next creature spell you cast this turn has ravenous."
  ]

private def ravStaticLord : CardDef :=
  fromOracle [
    "Brood Banner Rav Test", "{2}{G}", "Enchantment",
    "Creatures you control have ravenous."
  ]

private def ravEmblemGrant : CardDef :=
  fromOracle [
    "Hive Emblem Maker Rav Test", "{2}{G}", "Sorcery",
    "You get an emblem with \"Creatures you control have ravenous.\""
  ]

private def ravEquipmentGrant : CardDef :=
  fromOracle [
    "Chitin Blade Rav Test", "{1}", "Artifact — Equipment",
    "Equipped creature has ravenous.",
    "Equip {1}"
  ]

private def ravAuraGrant : CardDef :=
  fromOracle [
    "Tyranid Carapace Rav Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has ravenous."
  ]

private def ravTempGrant : CardDef :=
  fromOracle [
    "Swarm Surge Rav Test", "{G}", "Instant",
    "Creatures you control gain ravenous until end of turn."
  ]

private def ravMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Brood Rav Test", "{X}{G}", "Creature — Tyranid", "1/1",
    "Start your engines!",
    "Max speed — Ravenous"
  ]

private def ravSolvedCase : CardDef :=
  fromOracle [
    "Case of the Hive Rav Test", "{1}{G}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have ravenous."
  ]

private def ravInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Brood Rav Test", "{2}{G}", "Creature — Tyranid", "2/2",
    "{1}: Harness this creature.",
    "∞ — Ravenous"
  ]

private def ravBackupCard : CardDef :=
  fromOracle [
    "Brood Mentor Rav Test", "{2}{G}", "Creature — Tyranid", "2/2",
    "Backup 1",
    "Ravenous"
  ]

private def ravMorphCard : CardDef :=
  fromOracle [
    "Veiled Tyranid Rav Test", "{X}{G}", "Creature — Tyranid", "1/1",
    "Ravenous",
    "Morph {1}{G}"
  ]

private def ravDfcFront : CardDef :=
  fromOracle [
    "Front Ravenous DFC Test", "{X}{G}", "Creature — Tyranid", "1/1",
    "Ravenous",
    "//",
    "Back Quiet DFC Test", "Creature — Tyranid", "2/2",
    "Color indicator: Green"
  ]

private def ravDfcBack : CardDef :=
  fromOracle [
    "Front Quiet DFC Test", "{X}{G}", "Creature — Tyranid", "1/1",
    "//",
    "Back Ravenous DFC Test", "Creature — Tyranid", "2/2",
    "Color indicator: Green",
    "Ravenous"
  ]

private def ravDressDown : CardDef :=
  fromOracle [
    "Dress Down Rav Test", "{1}{U}", "Enchantment",
    "Flash",
    "Creatures lose all abilities."
  ]

private def ravLoseRavenous : CardDef :=
  fromOracle [
    "Quell Hunger Rav Test", "{U}", "Instant",
    "Target creature loses ravenous until end of turn."
  ]

private def ravCantHaveRavenous : CardDef :=
  fromOracle [
    "Hunger Ward Rav Test", "{1}{W}", "Enchantment",
    "Creatures you control can't have ravenous."
  ]

private def ravDepLifelink : CardDef :=
  fromOracle [
    "Brood Blessing Rav Test", "{1}{W}", "Enchantment",
    "Creatures with ravenous have lifelink."
  ]

private def ravPredBuff : CardDef :=
  fromOracle [
    "Hive Inspirer Rav Test", "{2}{G}", "Enchantment",
    "Creatures with ravenous get +1/+1.",
    "Creatures without ravenous can't block."
  ]

private def ravCostReducer : CardDef :=
  fromOracle [
    "Biomass Conduit Rav Test", "{2}{G}", "Enchantment",
    "Creature spells you cast cost {2} less to cast."
  ]

private def ravSolemnity : CardDef :=
  fromOracle [
    "Solemnity Rav Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def ravDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Rav Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def ravDocSamson : CardDef :=
  fromOracle [
    "Doc Samson Rav Test", "{2}{G}", "Creature — Human", "2/2",
    "If one or more counters would be put on a permanent you control, that many plus one of each of those kinds of counters are put on that permanent instead."
  ]

private def ravPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Rav Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def ravTorporOrb : CardDef :=
  fromOracle [
    "Torpor Orb Rav Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

private def ravFerociousWatcher : CardDef :=
  fromOracle [
    "Elemental Bond Rav Test", "{2}{G}", "Enchantment",
    "Whenever a creature you control with power 3 or greater enters, draw a card."
  ]

private def ravCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Rav Test", "{1}{G}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 2 life."
  ]

private def ravCantDraw : CardDef :=
  fromOracle [
    "Draw Lock Rav Test", "{2}{U}", "Enchantment",
    "Players can't draw cards."
  ]

private def ravDrawDoubler : CardDef :=
  fromOracle [
    "Insight Rav Test", "{3}{U}", "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]

private def ravMurder : CardDef :=
  fromOracle ["Murder Rav Test", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def ravUnsummon : CardDef :=
  fromOracle ["Unsummon Rav Test", "{U}", "Instant", "Return target creature to its owner's hand."]

private def ravExileSpell : CardDef :=
  fromOracle ["Exile Rav Test", "{W}", "Instant", "Exile target creature."]

private def ravBlinkSpell : CardDef :=
  fromOracle [
    "Blink Rav Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def ravPhaseOut : CardDef :=
  fromOracle ["Phase Out Rav Test", "{U}", "Instant", "Target creature phases out."]

private def ravControlMagic : CardDef :=
  fromOracle [
    "Instant Steal Rav Test", "{2}{U}", "Instant",
    "Gain control of target creature."
  ]

private def ravStifle : CardDef :=
  fromOracle ["Stifle Rav Test", "{U}", "Instant", "Counter target triggered ability."]

private def ravReanimate : CardDef :=
  fromOracle [
    "Reanimate Rav Test", "{B}", "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def ravPutFromHand : CardDef :=
  fromOracle [
    "Show In Rav Test", "{2}{G}", "Sorcery",
    "You may put a creature card from your hand onto the battlefield."
  ]

private def ravTokenCopySpell : CardDef :=
  fromOracle [
    "Quasiduplicate Rav Test", "{1}{U}{U}", "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

private def ravPutMinusTwo : CardDef :=
  fromOracle [
    "Wither Touch Rav Test", "{B}", "Instant",
    "Put two -1/-1 counters on target creature."
  ]

private def ravOmniscience : CardDef :=
  { name := "Free Cast Rav Test"
    manaCost := ManaCost.ofGeneric 7
    types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .you .anyObject) .alternativeFree] }

private def ravTransformSpell : CardDef :=
  fromOracle ["Moonmist Rav Test", "{1}{G}", "Instant", "Transform target creature."]

private def ravTokenMaker : CardDef :=
  fromOracle [
    "Spore Token Rav Test", "{1}{G}", "Sorcery",
    "Create a 1/1 green Tyranid creature token with ravenous."
  ]

/-! ### 1. Parser, AST, `ToOracle` Round-Trips & Verbatim *40K* Fixtures -/

#guard
  let allFixtures : Array CardDef := #[
    ravAberrant, ravHormagauntHorde, ravTermagantSwarm, ravTyrantGuard, ravZoanthrope,
    ravInlineTrample, ravExplicitWording, ravDoubleX, ravKickerX, ravWarpX,
    ravEscapeXWithAddCost, ravKickerXWithAddCost,
    ravNoncreatureArtifact, ravDupPrinted, ravWithPrintedX, ravWithGraft,
    ravWithMonstrosity, ravTriggerSpellGrant, ravStaticSpellGrant, ravNextSpellGrant,
    ravStaticLord, ravEmblemGrant, ravEquipmentGrant, ravAuraGrant, ravTempGrant,
    ravMaxSpeedCard, ravSolvedCase, ravInfinityCard, ravBackupCard, ravMorphCard,
    ravDfcFront, ravDfcBack, ravLoseRavenous, ravCantHaveRavenous, ravDepLifelink,
    ravPredBuff, ravTokenMaker
  ]
  let badParses :=
    (Parser.parseKeywordAbility "Ravenous 2").isNone &&
    (Parser.parseKeywordAbility "Ravenous X").isNone &&
    Parser.parseKeywordAbility "Ravenous" == some Keyword.ravenous
  let helpersOk :=
    Keyword.ravenous.isCumulative &&
    KeywordAbility.isRavenous Keyword.ravenous &&
    !KeywordAbility.isRavenous Keyword.trample &&
    KeywordAbility.hasRavenous ravAberrant.keywords &&
    KeywordAbility.ravenousCount ravDupPrinted.keywords == 2 &&
    KeywordAbility.isStackTransferableEtbKeyword Keyword.ravenous &&
    HasTextChange.applyTextChanges #[.replaceColorWord .green .blue] Keyword.ravenous == Keyword.ravenous &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .hydra .elf] Keyword.ravenous == Keyword.ravenous &&
    CounterKind.all.all (fun k => k.grantedKeyword? != some Keyword.ravenous)
  let verbatim40kOk :=
    ravAberrant.name == "Aberrant" && ravAberrant.keywords == #[Keyword.ravenous, Keyword.trample] &&
    ravHormagauntHorde.name == "Hormagaunt Horde" && ravHormagauntHorde.keywords == #[Keyword.ravenous] &&
    ravHormagauntHorde.power == some (.fixed 1) && ravHormagauntHorde.toughness == some (.fixed 1) &&
    ravTermagantSwarm.name == "Termagant Swarm" && ravTermagantSwarm.keywords == #[Keyword.ravenous] &&
    ravTyrantGuard.name == "Tyrant Guard" && ravTyrantGuard.keywords == #[Keyword.ravenous] &&
    ravTyrantGuard.power == some (.fixed 3) && ravTyrantGuard.toughness == some (.fixed 3) &&
    ravZoanthrope.name == "Zoanthrope" &&
    ravZoanthrope.keywords == #[Keyword.ravenous, Keyword.flying, KeywordAbility.ward (CostSpec.ofGeneric 2)] &&
    ravInlineTrample.keywords == #[Keyword.trample, Keyword.ravenous]
  allFixtures.all ravRoundtripOk && badParses && helpersOk && verbatim40kOk

/-! ### 2. Core CR 702.156a & CR 107.3m Threshold Boundary (`X = 0, 1, 4, 5, 6`) & Explicit Wording -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- X = 0 on 0/0 Aberrant: enters with 0 counters (no "one or more" counter replacements), dies to SBA, 0 draws
  let gWithScales := addPermanent (addPermanent gBase ravDocSamson ⟨0⟩ ⟨0⟩) ravCounterWatcher ⟨0⟩ ⟨0⟩
  let gAb0 := ravCastXToBf gWithScales ⟨0⟩ ravAberrant 0
  let ab0Ok :=
    !onBattlefield gAb0 "Aberrant" &&
    ravGyHas gAb0 ⟨0⟩ "Aberrant" &&
    (gAb0.player ⟨0⟩).hand.size == hand0 &&
    (gAb0.player ⟨0⟩).life == 20
  -- X = 0 on 1/1 Hormagaunt Horde: survives as 1/1 with 0 counters, 0 draws, no counter replacements
  let gHh0 := ravCastXToBf gWithScales ⟨0⟩ ravHormagauntHorde 0
  let hh0Ok :=
    onBattlefield gHh0 "Hormagaunt Horde" &&
    (namedPermanent gHh0 "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
    (gHh0.player ⟨0⟩).hand.size == hand0 &&
    (gHh0.player ⟨0⟩).life == 20
  -- X = 1 and X = 4 on 0/0 Aberrant: survives with 1 / 4 counters, NO draw trigger (4 < 5)
  let gAb1 := ravCastXToBf gBase ⟨0⟩ ravAberrant 1
  let gAb4 := ravCastXToBf gBase ⟨0⟩ ravAberrant 4
  let ab14Ok :=
    (namedPermanent gAb1 "Aberrant").status.plusOnePlusOne == 1 &&
    gAb1.power (namedPermanent gAb1 "Aberrant") == 1 &&
    (gAb1.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gAb4 "Aberrant").status.plusOnePlusOne == 4 &&
    gAb4.power (namedPermanent gAb4 "Aberrant") == 4 &&
    (gAb4.player ⟨0⟩).hand.size == hand0
  -- X = 5 (exact threshold): enters with 5 counters AND puts Ravenous draw trigger on stack before drawing 1 card!
  let gAb5Stack := ravCastXToStack gBase ⟨0⟩ ravAberrant 5
  let gAb5Trigger := passBoth gAb5Stack
  let gAb5Done := Idle.settle gAb5Trigger 40
  let ab5Ok :=
    onBattlefield gAb5Trigger "Aberrant" &&
    (namedPermanent gAb5Trigger "Aberrant").status.plusOnePlusOne == 5 &&
    gAb5Trigger.stack.size == 1 &&
    (gAb5Trigger.player ⟨0⟩).hand.size == hand0 &&
    (gAb5Done.player ⟨0⟩).hand.size == hand0 + 1
  -- X = 6 on Tyrant Guard (3/3 -> 9/9 with 6 counters, draws 1 card)
  let gTg6 := ravCastXToBf gBase ⟨0⟩ ravTyrantGuard 6
  let tg6Ok :=
    (namedPermanent gTg6 "Tyrant Guard").status.plusOnePlusOne == 6 &&
    gTg6.power (namedPermanent gTg6 "Tyrant Guard") == 9 &&
    gTg6.toughness (namedPermanent gTg6 "Tyrant Guard") == 9 &&
    (gTg6.player ⟨0⟩).hand.size == hand0 + 1
  -- Post-Ravenous P/T visibility: Ferocious watcher ("power 3 or greater") sees X = 5 immediately on entry!
  let gFer0 := addPermanent gBase ravFerociousWatcher ⟨0⟩ ⟨0⟩
  let gFer5 := ravCastXToBf gFer0 ⟨0⟩ ravAberrant 5
  let gFer2 := ravCastXToBf gFer0 ⟨0⟩ ravAberrant 2
  let ferociousOk :=
    (gFer5.player ⟨0⟩).hand.size == hand0 + 2 && -- 1 from Ravenous + 1 from Elemental Bond
    (gFer2.player ⟨0⟩).hand.size == hand0        -- power 2 < 3 and X = 2 < 5
  -- Zoanthrope (0/0, Ravenous + Warp Blast ETB dealing X damage to any target): X = 5 deals 5 & draws 1!
  let gZStack := ravCastXToStack gBase ⟨0⟩ ravZoanthrope 5
  let gZEnter := passBoth gZStack
  let gZAfterTgt : Game :=
    match gZEnter.pending with
    | .chooseTargets p => Idle.settle (mustApply gZEnter p (.target (.player ⟨1⟩))) 60
    | _ => Idle.settle gZEnter 60
  let zoanthropeOk :=
    (namedPermanent gZAfterTgt "Zoanthrope").status.plusOnePlusOne == 5 &&
    (gZAfterTgt.player ⟨1⟩).life == 15 &&
    (gZAfterTgt.player ⟨0⟩).hand.size == hand0 + 1
  -- Explicit CR 702.156a wording equivalence (X = 0, 4, 5, plus post-removal LKI on X = 5!)
  let gExp0 := ravCastXToBf gBase ⟨0⟩ ravExplicitWording 0
  let gExp4 := ravCastXToBf gBase ⟨0⟩ ravExplicitWording 4
  let gExp5 := ravCastXToBf gBase ⟨0⟩ ravExplicitWording 5
  let gExp5Trig := passBoth (ravCastXToStack gBase ⟨0⟩ ravExplicitWording 5)
  let expId := (namedPermanent gExp5Trig "Explicit Ravenous Hydra Test").id
  let gExp5Killed := ravCastTargetPerm gExp5Trig ⟨0⟩ ravMurder expId
  let explicitOk :=
    !onBattlefield gExp0 "Explicit Ravenous Hydra Test" &&
    (gExp0.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gExp4 "Explicit Ravenous Hydra Test").status.plusOnePlusOne == 4 &&
    (gExp4.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gExp5 "Explicit Ravenous Hydra Test").status.plusOnePlusOne == 5 &&
    (gExp5.player ⟨0⟩).hand.size == hand0 + 1 &&
    !onBattlefield gExp5Killed "Explicit Ravenous Hydra Test" &&
    (gExp5Killed.player ⟨0⟩).hand.size == hand0 + 1
  ab0Ok && hh0Ok && ab14Ok && ab5Ok && tg6Ok && ferociousOk && zoanthropeOk && explicitOk

/-! ### 3. CR 107.3m Cost Forms, Cost Reduction, Free Casts, Non-Cast Entry, *Desertion*, & `setChosenX` -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Double-{X} ({X}{X}{G}): X = 5 pays {10}{G}, enters with 5 counters (NOT 10) & draws 1; X = 3 -> 3 & 0
  let gDx5 := ravCastXToBf gBase ⟨0⟩ ravDoubleX 5
  let gDx3 := ravCastXToBf gBase ⟨0⟩ ravDoubleX 3
  let doubleXOk :=
    (namedPermanent gDx5 "Twin-Spire Brood Rav Test").status.plusOnePlusOne == 5 &&
    (gDx5.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gDx3 "Twin-Spire Brood Rav Test").status.plusOnePlusOne == 3 &&
    (gDx3.player ⟨0⟩).hand.size == hand0
  -- Additional cost `Kicker {X}` (CR 107.3m): kicked with X = 5 -> 5 counters + 1 draw; unkicked -> 0 + 0
  let gK5a := addToHand (ravEveryColor gBase ⟨0⟩ 15) ravKickerX ⟨0⟩
  let k5Id := (handCardNamed gK5a ⟨0⟩ "Kicked Brood Rav Test").id
  let gK5b := mustApply (mustApply (mustApply gK5a ⟨0⟩ (.cast k5Id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.chooseX 5)
  let gK5 := Idle.settle (mustApply gK5b ⟨0⟩ .pay) 60
  let gK0a := addToHand (ravEveryColor gBase ⟨0⟩ 10) ravKickerX ⟨0⟩
  let k0Id := (handCardNamed gK0a ⟨0⟩ "Kicked Brood Rav Test").id
  let gK0 := Idle.settle (mustApply (mustApply (mustApply gK0a ⟨0⟩ (.cast k0Id)) ⟨0⟩ (.announceKicker false)) ⟨0⟩ .pay) 60
  let kickerXOk :=
    (namedPermanent gK5 "Kicked Brood Rav Test").status.plusOnePlusOne == 5 &&
    (gK5.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gK0 "Kicked Brood Rav Test").status.plusOnePlusOne == 0 &&
    (gK0.player ⟨0⟩).hand.size == hand0
  -- Alternative cost `Warp {X}{G}` (CR 107.3m): warped with X = 5 -> 5 counters + 1 draw
  let gW5a := addToHand (ravEveryColor gBase ⟨0⟩ 15) ravWarpX ⟨0⟩
  let w5Id := (handCardNamed gW5a ⟨0⟩ "Warped Brood Rav Test").id
  let gW5b := mustApply (mustApply (mustApply gW5a ⟨0⟩ (.cast w5Id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.chooseX 5)
  let gW5 := Idle.settle (mustApply gW5b ⟨0⟩ .pay) 60
  let warpXOk :=
    (namedPermanent gW5 "Warped Brood Rav Test").status.plusOnePlusOne == 5 &&
    (gW5.player ⟨0⟩).hand.size == hand0 + 1
  -- Noncreature Artifact permanent ({X}{2}, Ravenous, CR 700.7 / 122.1): X = 5 -> 5 counters + 1 draw
  let gArt5 := ravCastXToBf gBase ⟨0⟩ ravNoncreatureArtifact 5
  let artOk :=
    onBattlefield gArt5 "Bio-Spore Pod Rav Test" &&
    !gArt5.isCreature (namedPermanent gArt5 "Bio-Spore Pod Rav Test") &&
    (namedPermanent gArt5 "Bio-Spore Pod Rav Test").status.plusOnePlusOne == 5 &&
    (gArt5.player ⟨0⟩).hand.size == hand0 + 1
  -- Cost reduction ({2} less) preserves chosen X = 5 (CR 107.3a / 601.2f)
  let gRed0 := addPermanent gBase ravCostReducer ⟨0⟩ ⟨0⟩
  let gRed1 := addToHand (withMana gRed0 ⟨0⟩ .green 5) ravAberrant ⟨0⟩ -- {5}{1}{G} - {2} = {4}{G} = 5 total mana!
  let redCid := (handCardNamed gRed1 ⟨0⟩ "Aberrant").id
  let gRedDone := Idle.settle (mustApply (mustApply (mustApply gRed1 ⟨0⟩ (.cast redCid)) ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 60
  let costRedOk :=
    (namedPermanent gRedDone "Aberrant").status.plusOnePlusOne == 5 &&
    (gRedDone.player ⟨0⟩).hand.size == hand0 + 1
  -- Pre-seeded graveyard Escape {X}{G} + mandatory choice additional cost (CR 601.2b / 118.9a / 601.2f):
  -- Early rank ≤ 1 `chooseX` MUST continue at `.afterX` so `.chooseAdditionalCost` still runs!
  let gEsc0 := addToGraveyard (addToGraveyard (addToGraveyard (withMana gBase ⟨0⟩ .green 8)
    ravVanillaBear ⟨0⟩) ravVanillaBear ⟨0⟩) ravEscapeXWithAddCost ⟨0⟩
  let escId := (namedGraveyardCard gEsc0 ⟨0⟩ "Escaping Brood Rav Test").id
  let gEsc1 := mustApply gEsc0 ⟨0⟩ (.cast escId)
  let gEsc2 := mustApply gEsc1 ⟨0⟩ (.chooseX 5)
  let escPromptsAddCost := gEsc2.pending == .chooseAdditionalCost ⟨0⟩
  let gEsc3 := mustApply gEsc2 ⟨0⟩ (.chooseAdditionalCost true)
  let gEsc4 := mustApply gEsc3 ⟨0⟩ .pay
  let gEscDone := Idle.settle gEsc4 60
  let escapeAddCostOk :=
    escPromptsAddCost &&
    onBattlefield gEscDone "Escaping Brood Rav Test" &&
    (namedPermanent gEscDone "Escaping Brood Rav Test").status.plusOnePlusOne == 5 &&
    (gEscDone.player ⟨0⟩).hand.size == hand0 + 1 &&
    (gEscDone.player ⟨0⟩).manaPool.total == 0
  -- Late rank 4 `Kicker {X}` after mandatory choice additional cost (CR 601.2b / 107.3a):
  -- Late `chooseX` MUST jump to `.afterAdditionalCost` without replaying `.chooseAdditionalCost`!
  let gKt0 := addToHand (withMana gBase ⟨0⟩ .green 9) ravKickerXWithAddCost ⟨0⟩
  let ktId := (handCardNamed gKt0 ⟨0⟩ "Kicked Taxed Brood Rav Test").id
  let gKt1 := mustApply gKt0 ⟨0⟩ (.cast ktId)
  let gKt2 := mustApply gKt1 ⟨0⟩ (.chooseAdditionalCost true)
  let gKt3 := mustApply gKt2 ⟨0⟩ (.announceKicker true)
  let gKt4 := mustApply gKt3 ⟨0⟩ (.chooseX 5)
  let ktNoReplay := gKt4.pending == .activateManaAbilities ⟨0⟩
  let gKtDone := Idle.settle (mustApply gKt4 ⟨0⟩ .pay) 60
  let kickerAddCostOk :=
    gKt1.pending == .chooseAdditionalCost ⟨0⟩ &&
    ktNoReplay &&
    onBattlefield gKtDone "Kicked Taxed Brood Rav Test" &&
    (namedPermanent gKtDone "Kicked Taxed Brood Rav Test").status.plusOnePlusOne == 5 &&
    (gKtDone.player ⟨0⟩).hand.size == hand0 + 1 &&
    (gKtDone.player ⟨0⟩).manaPool.total == 0
  doubleXOk && kickerXOk && warpXOk && artOk && costRedOk && escapeAddCostOk && kickerAddCostOk

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Cast "without paying its mana cost" (Omniscience, CR 107.3b): even after picking X = 5, accepting Omniscience forces X = 0 -> 0 counters, 0 draws
  let gOmni0 := addToHand (addPermanent gBase ravOmniscience ⟨0⟩ ⟨0⟩) ravHormagauntHorde ⟨0⟩
  let omniCid := (handCardNamed gOmni0 ⟨0⟩ "Hormagaunt Horde").id
  let gOmni1 := mustApply gOmni0 ⟨0⟩ (.cast omniCid)
  let gOmni2 :=
    match gOmni1.pending with
    | .chooseX p => mustApply gOmni1 p (.chooseX 5)
    | _ => gOmni1
  let gOmniDone : Game :=
    match gOmni2.pending with
    | .chooseAlternativeCast p _ =>
      let g3 := mustApply gOmni2 p (.announceAlternativeCast true)
      Idle.settle (match g3.pending with | .activateManaAbilities q => mustApply g3 q .pay | _ => g3) 60
    | _ => Idle.settle gOmni2 60
  onBattlefield gOmniDone "Hormagaunt Horde" &&
  (namedPermanent gOmniDone "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
  (gOmniDone.player ⟨0⟩).hand.size == hand0

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Non-cast entries (CR 107.3m): reanimate, blink after X = 5 cast (CR 400.7), put from hand, battlefield token copy -> X = 0!
  let gRean0 := addToGraveyard gBase ravHormagauntHorde ⟨0⟩
  let reanGid := (namedGraveyardCard gRean0 ⟨0⟩ "Hormagaunt Horde").id
  let gRean1 := addToHand (ravEveryColor gRean0 ⟨0⟩ 5) ravReanimate ⟨0⟩
  let reanCid := (handCardNamed gRean1 ⟨0⟩ "Reanimate Rav Test").id
  let gReanDone := Idle.settle
    (mustApply (mustApply (mustApply gRean1 ⟨0⟩ (.cast reanCid)) ⟨0⟩ (.target (.card reanGid))) ⟨0⟩ .pay) 60
  -- Blink a Hormagaunt Horde that was previously cast with X = 5 (CR 400.7 resets X to 0!)
  let gCast5 := ravCastXToBf gBase ⟨0⟩ ravHormagauntHorde 5
  let handAfterCast5 := (gCast5.player ⟨0⟩).hand.size
  let hhId := (namedPermanent gCast5 "Hormagaunt Horde").id
  let gBlinked := ravCastTargetPerm gCast5 ⟨0⟩ ravBlinkSpell hhId
  -- Put from hand onto battlefield
  let gHand0 := addToHand gBase ravHormagauntHorde ⟨0⟩
  let gHand1 := addToHand (ravEveryColor gHand0 ⟨0⟩ 5) ravPutFromHand ⟨0⟩
  let pfhCid := (handCardNamed gHand1 ⟨0⟩ "Show In Rav Test").id
  let gHand2 := passBoth (mustApply (mustApply gHand1 ⟨0⟩ (.cast pfhCid)) ⟨0⟩ .pay)
  let gHandDone : Game :=
    match gHand2.pending with
    | .resolutionChoice p (.chooseObjects ..) =>
      let hid := (handCardNamed gHand2 ⟨0⟩ "Hormagaunt Horde").id
      Idle.settle (mustApply gHand2 p (.choosePermanents #[hid])) 60
    | _ => gHand2
  -- Battlefield token copy (Quasiduplicate) of an X = 5 Hormagaunt Horde -> X = 0!
  let gTokCopy := ravCastTargetPerm gCast5 ⟨0⟩ ravTokenCopySpell hhId
  let tokCopies := (gTokCopy.permanentsOf ⟨0⟩).filter fun o => o.name == "Hormagaunt Horde" && o.printed.isToken
  (namedPermanent gReanDone "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
  (gReanDone.player ⟨0⟩).hand.size == hand0 &&
  (namedPermanent gBlinked "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
  (gBlinked.player ⟨0⟩).hand.size == handAfterCast5 &&
  onBattlefield gHandDone "Hormagaunt Horde" &&
  (namedPermanent gHandDone "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
  (gHandDone.player ⟨0⟩).hand.size == hand0 &&
  tokCopies.size == 1 &&
  tokCopies[0]!.status.plusOnePlusOne == 0 &&
  (gTokCopy.player ⟨0⟩).hand.size == handAfterCast5

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Countered onto the battlefield (*Desertion* / `verb = .counter`, CR 107.3m): X = 0, 0 counters, 0 draws!
  let gDesStack := ravCastXToStack gBase ⟨0⟩ ravHormagauntHorde 5
  let desSpellId := gDesStack.stack.back!.objectId
  let gDesP1 := mustApply gDesStack ⟨0⟩ .pass
  let gDesDone := ravCastTargetStack gDesP1 ⟨1⟩ ravDesertion desSpellId
  let desertionOk :=
    onBattlefield gDesDone "Hormagaunt Horde" &&
    gDesDone.controllerOf (namedPermanent gDesDone "Hormagaunt Horde") == some ⟨1⟩ &&
    (namedPermanent gDesDone "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
    (gDesDone.player ⟨0⟩).hand.size == hand0 &&
    (gDesDone.player ⟨1⟩).hand.size == (gBase.player ⟨1⟩).hand.size
  -- Stack-modified X (`StackOp.setChosenX`): 3 -> 5 enables draw + 5 counters; 5 -> 3 suppresses draw + 3 counters
  let gUpStack := ravCastXToStack gBase ⟨0⟩ ravHormagauntHorde 3
  let upSid := gUpStack.stack.back!.objectId
  let gUpDone := ravCastTargetStack gUpStack ⟨0⟩ ravSetX5 upSid
  let gDnStack := ravCastXToStack gBase ⟨0⟩ ravHormagauntHorde 5
  let dnSid := gDnStack.stack.back!.objectId
  let gDnDone := ravCastTargetStack gDnStack ⟨0⟩ ravSetX3 dnSid
  let setXOk :=
    (namedPermanent gUpDone "Hormagaunt Horde").status.plusOnePlusOne == 5 &&
    (gUpDone.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gDnDone "Hormagaunt Horde").status.plusOnePlusOne == 3 &&
    (gDnDone.player ⟨0⟩).hand.size == hand0
  desertionOk && setXOk

/-! ### 4. CR 707.10f Stack Spell Copies (*Magus Lucea Kane* Pattern) & CR 616.1c Clones -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Copy Ravenous spell cast with X = 5 on the stack -> BOTH token copy and original enter with 5 counters & draw 1 (2 total)!
  let gC5Stack := ravCastXToStack gBase ⟨0⟩ ravAberrant 5
  let c5Sid := gC5Stack.stack.back!.objectId
  let gC5Done := ravCastTargetStack gC5Stack ⟨0⟩ ravCopySpellOnStack c5Sid
  let c5Aberrants := (gC5Done.permanentsOf ⟨0⟩).filter (·.name == "Aberrant")
  let stackCopy5Ok :=
    c5Aberrants.size == 2 &&
    c5Aberrants.any (·.printed.isToken) &&
    c5Aberrants.any (!·.printed.isToken) &&
    c5Aberrants.all (·.status.plusOnePlusOne == 5) &&
    (gC5Done.player ⟨0⟩).hand.size == hand0 + 2
  -- Copy Ravenous spell cast with X = 4 on the stack -> BOTH enter with 4 counters & draw 0!
  let gC4Stack := ravCastXToStack gBase ⟨0⟩ ravAberrant 4
  let c4Sid := gC4Stack.stack.back!.objectId
  let gC4Done := ravCastTargetStack gC4Stack ⟨0⟩ ravCopySpellOnStack c4Sid
  let c4Aberrants := (gC4Done.permanentsOf ⟨0⟩).filter (·.name == "Aberrant")
  let stackCopy4Ok :=
    c4Aberrants.size == 2 &&
    c4Aberrants.all (·.status.plusOnePlusOne == 4) &&
    (gC4Done.player ⟨0⟩).hand.size == hand0
  -- Plain Clone (no {X}) copying battlefield Hormagaunt Horde (originally X = 5) -> X = 0 (0 counters, 0 draws)!
  let gHost := ravCastXToBf gBase ⟨0⟩ ravHormagauntHorde 5
  let handHost := (gHost.player ⟨0⟩).hand.size
  let gCl0 := addToHand (ravEveryColor gHost ⟨0⟩ 10) ravNormalClone ⟨0⟩
  let clCid := (handCardNamed gCl0 ⟨0⟩ "Plain Clone Rav Test").id
  let gCl1 := passBoth (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCid)) ⟨0⟩ .pay)
  let gClDone : Game :=
    match gCl1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == .entersAsCopy) with
      | some c => Idle.settle (mustApply gCl1 p (.chooseReplacement c)) 60
      | none => Idle.settle gCl1 60
    | _ => Idle.settle gCl1 60
  let clHordes := (gClDone.permanentsOf ⟨0⟩).filter (·.name == "Hormagaunt Horde")
  let plainCloneOk :=
    clHordes.size == 2 &&
    clHordes.any (·.status.plusOnePlusOne == 5) &&
    clHordes.any (·.status.plusOnePlusOne == 0) &&
    (gClDone.player ⟨0⟩).hand.size == handHost
  -- {X} Clone spell (`Shifting Ego Rav Test`) cast with X = 5 copying battlefield Hormagaunt Horde -> X = 5 (5 counters + draw)!
  let gEg1 := passBoth (ravCastXToStack gHost ⟨0⟩ ravCopyXSpell 5)
  let gEgDone : Game :=
    match gEg1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == .entersAsCopy) with
      | some c => Idle.settle (mustApply gEg1 p (.chooseReplacement c)) 60
      | none => Idle.settle gEg1 60
    | _ => Idle.settle gEg1 60
  let egHordes := (gEgDone.permanentsOf ⟨0⟩).filter (·.name == "Hormagaunt Horde")
  let xCloneOk :=
    egHordes.size == 2 &&
    egHordes.all (·.status.plusOnePlusOne == 5) &&
    (gEgDone.player ⟨0⟩).hand.size == handHost + 1
  -- Ravenous Clone spell cast with X = 5 copying a vanilla 2/2 Bear -> loses Ravenous before entry (0 counters, 0 draws)!
  let gBearHost := addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩
  let gRc1 := passBoth (ravCastXToStack gBearHost ⟨0⟩ ravRavenousClone 5)
  let gRcDone : Game :=
    match gRc1.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == .entersAsCopy) with
      | some c => Idle.settle (mustApply gRc1 p (.chooseReplacement c)) 60
      | none => Idle.settle gRc1 60
    | _ => Idle.settle gRc1 60
  let rcBears := (gRcDone.permanentsOf ⟨0⟩).filter (·.name == "Vanilla Bear Rav Test")
  let ravCloneBearOk :=
    rcBears.size == 2 &&
    rcBears.all (·.status.plusOnePlusOne == 0) &&
    (gRcDone.player ⟨0⟩).hand.size == hand0
  stackCopy5Ok && stackCopy4Ok && plainCloneOk && xCloneOk && ravCloneBearOk

/-! ### 5. Counter Replacements, *Solemnity*, CR 603.4 Counter Independence, & Draw Pipeline -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Official *40K* ruling: X = 4 + Doubling Season (8 counters) or Doc Samson (5 counters) STILL does NOT trigger draw!
  let gDs4 := ravCastXToBf (addPermanent gBase ravDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 4
  let gDoc4 := ravCastXToBf (addPermanent gBase ravDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 4
  let x4BoostedNoDrawOk :=
    (namedPermanent gDs4 "Aberrant").status.plusOnePlusOne == 8 &&
    (gDs4.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gDoc4 "Aberrant").status.plusOnePlusOne == 5 &&
    (gDoc4.player ⟨0⟩).hand.size == hand0
  -- Official *40K* ruling: X = 5 + Solemnity -> 0/0 Aberrant enters with 0 counters & dies to CR 704.5f SBA,
  -- yet Ravenous STILL triggers and resolves to draw 1 card (CR 107.3m + 113.7a)!
  let gSol5 := ravCastXToBf (addPermanent gBase ravSolemnity ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 5
  let gSolHh5 := ravCastXToBf (addPermanent gBase ravSolemnity ⟨0⟩ ⟨0⟩) ⟨0⟩ ravHormagauntHorde 5
  let solemnityOk :=
    !onBattlefield gSol5 "Aberrant" &&
    ravGyHas gSol5 ⟨0⟩ "Aberrant" &&
    (gSol5.player ⟨0⟩).hand.size == hand0 + 1 &&
    onBattlefield gSolHh5 "Hormagaunt Horde" &&
    (namedPermanent gSolHh5 "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
    (gSolHh5.player ⟨0⟩).hand.size == hand0 + 1
  -- X = 5 + Doubling Season (10) & Doc Samson (6) & non-commuting CR 616.1 interactive ordering (11 vs 12)
  let gDs5 := ravCastXToBf (addPermanent gBase ravDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 5
  let gDoc5 := ravCastXToBf (addPermanent gBase ravDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 5
  let gBothBase := addPermanent (addPermanent gBase ravDoublingSeason ⟨0⟩ ⟨0⟩) ravDocSamson ⟨0⟩ ⟨0⟩
  let gBothPause := passBoth (ravCastXToStack gBothBase ⟨0⟩ ravAberrant 5)
  let nonCommOk :=
    match gBothPause.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun r => r.kind == .multiplyCountersPut),
            choices.find? (fun r => r.kind == .extraCounterOnPermanents) with
      | some dsRid, some docRid =>
        let gDsFirst := Idle.settle (mustApply gBothPause p (.chooseReplacement dsRid)) 60   -- 5 * 2 + 1 = 11
        let gDocFirst := Idle.settle (mustApply gBothPause p (.chooseReplacement docRid)) 60 -- (5 + 1) * 2 = 12
        (namedPermanent gDsFirst "Aberrant").status.plusOnePlusOne == 11 &&
        (gDsFirst.player ⟨0⟩).hand.size == hand0 + 1 &&
        (namedPermanent gDocFirst "Aberrant").status.plusOnePlusOne == 12 &&
        (gDocFirst.player ⟨0⟩).hand.size == hand0 + 1
      | _, _ => false
    | _ => false
  let scalingOk :=
    (namedPermanent gDs5 "Aberrant").status.plusOnePlusOne == 10 &&
    (gDs5.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gDoc5 "Aberrant").status.plusOnePlusOne == 6 &&
    (gDoc5.player ⟨0⟩).hand.size == hand0 + 1 &&
    nonCommOk
  -- Coexistence with printed `entersWithXPlusOne` (5 + 5 = 10, 1 draw) & Graft 2 (5 + 2 = 7, 1 draw)
  let gPrX := ravCastXToBf gBase ⟨0⟩ ravWithPrintedX 5
  let gGr := ravCastXToBf gBase ⟨0⟩ ravWithGraft 5
  let coexistOk :=
    (namedPermanent gPrX "Doubled-X Brood Rav Test").status.plusOnePlusOne == 10 &&
    (gPrX.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gGr "Grafted Brood Rav Test").status.plusOnePlusOne == 7 &&
    (gGr.player ⟨0⟩).hand.size == hand0 + 1
  -- CR 704.5q -1/-1 annihilation during Ravenous trigger window still draws 1 card
  let gAnnTrig := passBoth (ravCastXToStack gBase ⟨0⟩ ravAberrant 5)
  let annId := (namedPermanent gAnnTrig "Aberrant").id
  let gAnnDone := ravCastTargetPerm gAnnTrig ⟨0⟩ ravPutMinusTwo annId
  let annOk :=
    (gAnnDone.object! annId).status.plusOnePlusOne == 3 &&
    (gAnnDone.object! annId).status.minusOneMinusOne == 0 &&
    (gAnnDone.player ⟨0⟩).hand.size == hand0 + 1
  -- Draw pipeline: cantDrawCards, draw doubler, and empty-library CR 704.5b loss
  let gNoDraw := ravCastXToBf (addPermanent gBase ravCantDraw ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 5
  let gDblDraw := ravCastXToBf (addPermanent gBase ravDrawDoubler ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 5
  let gEmptyLib := emptyLibrary gBase ⟨0⟩
  let gDecked := ravCastXToBf gEmptyLib ⟨0⟩ ravAberrant 5
  let drawPipeOk :=
    (gNoDraw.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gNoDraw "Aberrant").status.plusOnePlusOne == 5 &&
    (gDblDraw.player ⟨0⟩).hand.size == hand0 + 2 &&
    gDecked.over && (gDecked.player ⟨0⟩).lost
  x4BoostedNoDrawOk && solemnityOk && scalingOk && coexistOk && annOk && drawPipeOk

/-! ### 6. Mid-Stack Edge Cases, Monstrosity Independence, & CR 603.2d Doubling / Suppression -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  let gTrig := passBoth (ravCastXToStack gBase ⟨0⟩ ravAberrant 5)
  let abId := (namedPermanent gTrig "Aberrant").id
  let trigStackId := gTrig.stack.back!.objectId
  -- Mid-stack Murder / Unsummon / Exile / Blink / Phase out / Dress Down: ALL still draw 1 card!
  let gMurder := ravCastTargetPerm gTrig ⟨0⟩ ravMurder abId
  let gBounce := ravCastTargetPerm gTrig ⟨0⟩ ravUnsummon abId
  let gExile := ravCastTargetPerm gTrig ⟨0⟩ ravExileSpell abId
  let gBlink := ravCastTargetPerm gTrig ⟨0⟩ ravBlinkSpell abId
  let gPhase := ravCastTargetPerm gTrig ⟨0⟩ ravPhaseOut abId
  let gDress := ravCastToBf gTrig ⟨0⟩ ravDressDown
  let midStackLkiOk :=
    !onBattlefield gMurder "Aberrant" && (gMurder.player ⟨0⟩).hand.size == hand0 + 1 &&
    !onBattlefield gBounce "Aberrant" && (gBounce.player ⟨0⟩).hand.size == hand0 + 2 && -- bounced Aberrant + drawn card
    !onBattlefield gExile "Aberrant" && (gExile.player ⟨0⟩).hand.size == hand0 + 1 &&
    !onBattlefield gBlink "Aberrant" && (gBlink.player ⟨0⟩).hand.size == hand0 + 1 && -- blinked 0/0 dies to SBA, still drew 1
    (gPhase.findObject? abId).any (·.status.phasedOut) && (gPhase.player ⟨0⟩).hand.size == hand0 + 1 &&
    !gDress.hasRavenous (gDress.object! abId) && (gDress.player ⟨0⟩).hand.size == hand0 + 1
  -- Mid-stack control change (CR 603.3a / 109.5): original entering controller draws, NOT the thief!
  let gP1Prio := mustApply gTrig ⟨0⟩ .pass
  let gSteal := ravCastTargetPerm gP1Prio ⟨1⟩ ravControlMagic abId
  let stealOk :=
    gSteal.controllerOf (gSteal.object! abId) == some ⟨1⟩ &&
    (gSteal.player ⟨0⟩).hand.size == hand0 + 1 &&
    (gSteal.player ⟨1⟩).hand.size == (gBase.player ⟨1⟩).hand.size
  -- Instant-speed Monstrosity 2 in response to Ravenous (X = 5): Ravenous STILL reads spell X = 5 (CR 107.3m vs 701.37c)!
  let gMonTrig := passBoth (ravCastXToStack gBase ⟨0⟩ ravWithMonstrosity 5)
  let monId := (namedPermanent gMonTrig "Monstrous Brood Rav Test").id
  let gMonAct := mustApply (mustApply (mustApply (ravEveryColor gMonTrig ⟨0⟩ 6) ⟨0⟩ (.activate monId 0)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gMonDone := Idle.settle gMonAct 60
  let monstrosityOk :=
    (gMonDone.object! monId).status.monstrous &&
    (gMonDone.object! monId).status.monstrosityX == some 2 &&
    (gMonDone.object! monId).status.plusOnePlusOne == 7 && -- 5 from Ravenous + 2 from Monstrosity 2
    (gMonDone.player ⟨0⟩).hand.size == hand0 + 1
  -- Stifle counters the draw trigger while keeping the 5 +1/+1 counters; copying the trigger draws 2 cards!
  let gStifled := ravCastTargetStack gTrig ⟨0⟩ ravStifle trigStackId
  let gCopiedTrig := ravCastTargetStack gTrig ⟨0⟩ ravCopyAbilityOnStack trigStackId
  let stackInteractOk :=
    (gStifled.object! abId).status.plusOnePlusOne == 5 &&
    (gStifled.player ⟨0⟩).hand.size == hand0 &&
    (gCopiedTrig.player ⟨0⟩).hand.size == hand0 + 2
  -- CR 603.2d: Panharmonicon doubles ONLY the draw trigger (2 draws, 5 counters); X = 4 still draws 0!
  let gPan0 := addPermanent gBase ravPanharmonicon ⟨0⟩ ⟨0⟩
  let gPan5 := ravCastXToBf gPan0 ⟨0⟩ ravAberrant 5
  let gPan4 := ravCastXToBf gPan0 ⟨0⟩ ravAberrant 4
  -- Torpor Orb suppresses ONLY the draw trigger (0 draws, STILL 5 counters)!
  let gTorp5 := ravCastXToBf (addPermanent gBase ravTorporOrb ⟨0⟩ ⟨0⟩) ⟨0⟩ ravAberrant 5
  let etbModOk :=
    (namedPermanent gPan5 "Aberrant").status.plusOnePlusOne == 5 &&
    (gPan5.player ⟨0⟩).hand.size == hand0 + 2 &&
    (namedPermanent gPan4 "Aberrant").status.plusOnePlusOne == 4 &&
    (gPan4.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gTorp5 "Aberrant").status.plusOnePlusOne == 5 &&
    (gTorp5.player ⟨0⟩).hand.size == hand0
  midStackLkiOk && stealOk && monstrosityOk && stackInteractOk && etbModOk

/-! ### 7. CR 113.2c Cumulative Multiple Instances & CR 400.7a–b Stack-Spell Grants -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- Printed duplicate `Ravenous, ravenous`: X = 3 -> 6 counters & 0 draws; X = 5 -> 10 counters & 2 draws!
  let gDup3 := ravCastXToBf gBase ⟨0⟩ ravDupPrinted 3
  let gDup5Trig := passBoth (ravCastXToStack gBase ⟨0⟩ ravDupPrinted 5)
  let gDup5Done := Idle.settle gDup5Trig 60
  -- Stifle counters only 1 of the 2 independent draw triggers -> 1 card drawn!
  let gDup5Stifle := ravCastTargetStack gDup5Trig ⟨0⟩ ravStifle gDup5Trig.stack.back!.objectId
  -- Doc Samson applies ONCE across cumulative Ravenous instances (10 + 1 = 11 counters, 2 draws)!
  let gDup5Doc := ravCastXToBf (addPermanent gBase ravDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ ravDupPrinted 5
  let dupOk :=
    (namedPermanent gDup3 "Twin-Ravenous Maw Test").status.plusOnePlusOne == 6 &&
    (gDup3.player ⟨0⟩).hand.size == hand0 &&
    gDup5Trig.stack.size == 2 &&
    (namedPermanent gDup5Done "Twin-Ravenous Maw Test").status.plusOnePlusOne == 10 &&
    (gDup5Done.player ⟨0⟩).hand.size == hand0 + 2 &&
    (gDup5Stifle.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gDup5Doc "Twin-Ravenous Maw Test").status.plusOnePlusOne == 11 &&
    (gDup5Doc.player ⟨0⟩).hand.size == hand0 + 2
  -- CR 400.7a triggered stack-spell grant ("Whenever you cast a creature spell, it gains ravenous.")
  let gH1 := addPermanent gBase ravTriggerSpellGrant ⟨0⟩ ⟨0⟩
  let gH2 := addPermanent gH1 ravTriggerSpellGrant ⟨0⟩ ⟨0⟩
  let gVanSingle5 := ravCastXToBf gH1 ⟨0⟩ ravVanillaX 5
  let gVanSingle4 := ravCastXToBf gH1 ⟨0⟩ ravVanillaX 4
  let gVanDual5 := ravCastXToBf gH2 ⟨0⟩ ravVanillaX 5
  let gPrintPlusGrant := ravCastXToBf gH1 ⟨0⟩ ravAberrant 5
  let stackTrigOk :=
    (namedPermanent gVanSingle5 "Blank X Ooze Rav Test").status.plusOnePlusOne == 5 &&
    gVanSingle5.hasRavenous (namedPermanent gVanSingle5 "Blank X Ooze Rav Test") &&
    (gVanSingle5.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gVanSingle4 "Blank X Ooze Rav Test").status.plusOnePlusOne == 4 &&
    (gVanSingle4.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gVanDual5 "Blank X Ooze Rav Test").status.plusOnePlusOne == 10 &&
    gVanDual5.ravenousCount (namedPermanent gVanDual5 "Blank X Ooze Rav Test") == 2 &&
    (gVanDual5.player ⟨0⟩).hand.size == hand0 + 2 &&
    (namedPermanent gPrintPlusGrant "Aberrant").status.plusOnePlusOne == 10 &&
    (gPrintPlusGrant.player ⟨0⟩).hand.size == hand0 + 2
  -- CR 613.7a–b timestamp ordering of CR 400.7a stack grant vs. Dress Down!
  -- (a) Dress Down already on battlefield (earlier ts) -> next-spell grant resolves AFTER Dress Down -> stack grant WINS (5 counters + 1 draw)!
  let gTsA1 := ravCastToBf (addPermanent gBase ravDressDown ⟨0⟩ ⟨0⟩) ⟨0⟩ ravNextSpellGrant
  let gTsADone := ravCastXToBf gTsA1 ⟨0⟩ ravVanillaX 5
  -- (b) Next-spell grant cast FIRST (earlier ts), then cast Vanilla X (X=5), then flash Dress Down (later ts) -> Dress Down strips it!
  let gTsB0 := ravCastToBf gBase ⟨0⟩ ravNextSpellGrant
  let gTsBStack := ravCastXToStack gTsB0 ⟨0⟩ ravVanillaX 5
  let gTsBDone := ravCastToBf gTsBStack ⟨0⟩ ravDressDown
  let tsStackOk :=
    onBattlefield gTsADone "Blank X Ooze Rav Test" &&
    (namedPermanent gTsADone "Blank X Ooze Rav Test").status.plusOnePlusOne == 5 &&
    (gTsADone.player ⟨0⟩).hand.size == hand0 + 1 &&
    !onBattlefield gTsBDone "Blank X Ooze Rav Test" &&
    (gTsBDone.player ⟨0⟩).hand.size == hand0
  -- CR 400.7b static spell grant ("Creature spells you cast have ravenous."):
  -- active at resolution -> 5 counters + 1 draw; removed before resolution -> 0 counters + 0 draws!
  let gStSp0 := addPermanent gBase ravStaticSpellGrant ⟨0⟩ ⟨0⟩
  let gStSpDone := ravCastXToBf gStSp0 ⟨0⟩ ravVanillaX 5
  let gStSpStack := ravCastXToStack gStSp0 ⟨0⟩ ravVanillaX 5
  let stSpId := (namedPermanent gStSpStack "Synapse Nexus Rav Test").id
  let gStSpRem := Idle.settle (gStSpStack.moveToOwnerGraveyard (gStSpStack.object! stSpId) "removed") 60
  -- Battlefield static lord ("Creatures you control have ravenous.") applies on ETB (CR 614.12) and does NOT apply retroactively!
  let gLord0 := addPermanent gBase ravStaticLord ⟨0⟩ ⟨0⟩
  let gLordEnter := ravCastXToBf gLord0 ⟨0⟩ ravVanillaX 5
  let gRetro := ravCastToBf (addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩) ⟨0⟩ ravStaticLord
  let staticSpellOk :=
    (namedPermanent gStSpDone "Blank X Ooze Rav Test").status.plusOnePlusOne == 5 &&
    gStSpDone.hasRavenous (namedPermanent gStSpDone "Blank X Ooze Rav Test") &&
    (gStSpDone.player ⟨0⟩).hand.size == hand0 + 1 &&
    !onBattlefield gStSpRem "Blank X Ooze Rav Test" &&
    (gStSpRem.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gLordEnter "Blank X Ooze Rav Test").status.plusOnePlusOne == 5 &&
    (gLordEnter.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gRetro "Vanilla Bear Rav Test").status.plusOnePlusOne == 0 &&
    (gRetro.player ⟨0⟩).hand.size == hand0
  dupOk && stackTrigOk && tsStackOk && staticSpellOk

/-! ### 8. CR 616.1b Control-Change ETB, Morph, DFCs, Layers 1a/3/6, FFA, 2HG, & Replay Determinism -/

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  let hand1 := (gBase.player ⟨1⟩).hand.size
  -- (i) CR 616.1b control-change ETB (`entersUnderControl`, e.g. *Gather Specimens*): opponent gets creature with 5 counters AND draws 1 card!
  let gGs0 := gBase.createEffect (.replacement
    { id := { kind := .entersUnderControl }
      controller := some ⟨1⟩
      affectedPlayer := ⟨0⟩
      kind := .entersUnderControl none ⟨1⟩ }
    .untilEndOfTurn)
  let gGsDone := ravCastXToBf gGs0 ⟨0⟩ ravAberrant 5
  let gatherOk :=
    onBattlefield gGsDone "Aberrant" &&
    gGsDone.controllerOf (namedPermanent gGsDone "Aberrant") == some ⟨1⟩ &&
    (namedPermanent gGsDone "Aberrant").status.plusOnePlusOne == 5 &&
    (gGsDone.player ⟨0⟩).hand.size == hand0 &&
    (gGsDone.player ⟨1⟩).hand.size == hand1 + 1
  -- (ii) CR 708.2a / 708.8 Morph face-down masking: cast face down -> 0 counters, 0 draws; turn face up -> still 0, 0!
  let gM0 := addToHand (ravEveryColor gBase ⟨0⟩ 10) ravMorphCard ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Veiled Tyranid Rav Test").id
  let gM1 := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 60
  let mPerm := (gM1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMUp := Idle.settle (mustApply (mustApply (ravEveryColor gM1 ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 60
  let morphOk :=
    mPerm.status.plusOnePlusOne == 0 &&
    !gM1.hasRavenous mPerm &&
    (gM1.player ⟨0⟩).hand.size == hand0 &&
    !(gMUp.object! mPerm.id).status.faceDown &&
    gMUp.hasRavenous (gMUp.object! mPerm.id) &&
    (gMUp.object! mPerm.id).status.plusOnePlusOne == 0 &&
    (gMUp.player ⟨0⟩).hand.size == hand0
  -- (iii) CR 712.11a / 712.15 Transforming DFCs: entering transformed ignores front-face Ravenous;
  -- transforming on battlefield does NOT re-trigger Ravenous!
  let gDfc0 := addPermanent gBase ravDfcBack ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Front Quiet DFC Test").id
  let gDfcTr := ravCastTargetPerm gDfc0 ⟨0⟩ ravTransformSpell dfcId
  let gDfcFront5 := ravCastXToBf gBase ⟨0⟩ ravDfcFront 5
  let dfcOk :=
    (gDfcTr.object! dfcId).status.transformed &&
    gDfcTr.hasRavenous (gDfcTr.object! dfcId) &&
    (gDfcTr.object! dfcId).status.plusOnePlusOne == 0 &&
    (gDfcTr.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gDfcFront5 "Front Ravenous DFC Test").status.plusOnePlusOne == 5 &&
    (gDfcFront5.player ⟨0⟩).hand.size == hand0 + 1
  gatherOk && morphOk && dfcOk

#guard
  let gBase := ravMain
  let hand0 := (gBase.player ⟨0⟩).hand.size
  -- (iv) Layers 1a/3/6: Max speed (incl. CR 702.178b non-battlefield guard), Dress Down on ETB,
  -- loseKeywords, cantHaveKeywords, CR 613.8 dependency, predicates, Emblem/Equipment/Aura/Solved/∞/Backup/temp/token
  let gMsHand := addToHand gBase ravMaxSpeedCard ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Brood Rav Test"
  let gMsSpd4 := ravCastXToBf (ravWithSpeed gBase ⟨0⟩ 4) ⟨0⟩ ravMaxSpeedCard 5
  let gMsSpd1 := ravCastXToBf (ravWithSpeed gBase ⟨0⟩ 1) ⟨0⟩ ravMaxSpeedCard 5
  let gDdEtb := ravCastXToBf (addPermanent gBase ravDressDown ⟨0⟩ ⟨0⟩) ⟨0⟩ ravHormagauntHorde 5
  let gCantHave := ravCastXToBf (addPermanent gBase ravCantHaveRavenous ⟨0⟩ ⟨0⟩) ⟨0⟩ ravHormagauntHorde 5
  let gDepA := addPermanent (addPermanent (addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩) ravDepLifelink ⟨0⟩ ⟨0⟩) ravStaticLord ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩) ravStaticLord ⟨0⟩ ⟨0⟩) ravDepLifelink ⟨0⟩ ⟨0⟩
  let gPred := addPermanent (addPermanent (addPermanent gBase ravPredBuff ⟨0⟩ ⟨0⟩) ravHormagauntHorde ⟨0⟩ ⟨0⟩) ravVanillaBear ⟨0⟩ ⟨0⟩
  let pRav := namedPermanent gPred "Hormagaunt Horde"
  let pVan := namedPermanent gPred "Vanilla Bear Rav Test"
  let gLoseBase := addPermanent gBase ravHormagauntHorde ⟨0⟩ ⟨0⟩
  let loseId := (namedPermanent gLoseBase "Hormagaunt Horde").id
  let gLost := ravCastTargetPerm gLoseBase ⟨0⟩ ravLoseRavenous loseId
  let gEmb := ravCastXToBf (ravCastToBf gBase ⟨0⟩ ravEmblemGrant) ⟨0⟩ ravVanillaX 5
  let gEq0 := addPermanent (addPermanent (ravEveryColor gBase ⟨0⟩ 10) ravVanillaBear ⟨0⟩ ⟨0⟩) ravEquipmentGrant ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Rav Test").id
  let eqId := (namedPermanent gEq0 "Chitin Blade Rav Test").id
  let gEq1 := Idle.settle
    (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 40
  let gAura0 := addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩
  let auraBearId := (namedPermanent gAura0 "Vanilla Bear Rav Test").id
  let gAura1 := ravCastTargetPerm gAura0 ⟨0⟩ ravAuraGrant auraBearId
  let gCase0 := addPermanent (addPermanent (addPermanent gBase ravSolvedCase ⟨0⟩ ⟨0⟩) ravVanillaBear ⟨0⟩ ⟨0⟩) ravVanillaBear ⟨0⟩ ⟨0⟩
  let gCaseSolved := ravAdvanceToMainOf gCase0 ⟨1⟩
  let gInf0 := addPermanent (ravEveryColor gBase ⟨0⟩ 10) ravInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Brood Rav Test").id
  let gInf1 := Idle.settle (mustApply (mustApply gInf0 ⟨0⟩ (.activate infId 0)) ⟨0⟩ .pay) 40
  let gBk0 := addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Rav Test").id
  let gBkCast := addToHand (ravEveryColor gBk0 ⟨0⟩ 10) ravBackupCard ⟨0⟩
  let bkCid := (handCardNamed gBkCast ⟨0⟩ "Brood Mentor Rav Test").id
  let gBkEnter := passBoth (mustApply (mustApply gBkCast ⟨0⟩ (.cast bkCid)) ⟨0⟩ .pay)
  let gBkRes : Game :=
    match gBkEnter.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEnter p (.target (.permanent bkBearId))) 40
    | _ => Idle.settle gBkEnter 40
  let gTmp0 := ravCastToBf (addPermanent gBase ravVanillaBear ⟨0⟩ ⟨0⟩) ⟨0⟩ ravTempGrant
  let gTmpNext := ravAdvanceToMainOf gTmp0 ⟨0⟩
  let gTok := ravCastToBf gBase ⟨0⟩ ravTokenMaker
  let tokObj := (gTok.permanentsOf ⟨0⟩).find? (·.printed.isToken) |>.get!
  let layer6Ok :=
    !(ravWithSpeed gMsHand ⟨0⟩ 4).hasRavenous msHandObj && -- CR 702.178b hand guard!
    (namedPermanent gMsSpd4 "Speed Brood Rav Test").status.plusOnePlusOne == 5 &&
    (gMsSpd4.player ⟨0⟩).hand.size == hand0 + 1 &&
    (namedPermanent gMsSpd1 "Speed Brood Rav Test").status.plusOnePlusOne == 0 &&
    (gMsSpd1.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gDdEtb "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
    (gDdEtb.player ⟨0⟩).hand.size == hand0 &&
    (namedPermanent gCantHave "Hormagaunt Horde").status.plusOnePlusOne == 0 &&
    (gCantHave.player ⟨0⟩).hand.size == hand0 &&
    gDepA.hasLifelink (namedPermanent gDepA "Vanilla Bear Rav Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Vanilla Bear Rav Test") &&
    gPred.power pRav == 2 && gPred.power pVan == 2 &&
    gPred.mayDeclareAsBlocker pRav && !gPred.mayDeclareAsBlocker pVan &&
    !gLost.hasRavenous (gLost.object! loseId) &&
    (namedPermanent gEmb "Blank X Ooze Rav Test").status.plusOnePlusOne == 5 &&
    (gEmb.player ⟨0⟩).hand.size == hand0 + 1 &&
    gEq1.hasRavenous (gEq1.object! eqBearId) &&
    gAura1.hasRavenous (gAura1.object! auraBearId) &&
    !gCase0.hasRavenous (namedPermanent gCase0 "Vanilla Bear Rav Test") &&
    gCaseSolved.hasRavenous (namedPermanent gCaseSolved "Vanilla Bear Rav Test") &&
    !gInf0.hasRavenous (gInf0.object! infId) &&
    gInf1.hasRavenous (gInf1.object! infId) &&
    gBkRes.hasRavenous (gBkRes.object! bkBearId) &&
    gTmp0.hasRavenous (namedPermanent gTmp0 "Vanilla Bear Rav Test") &&
    !gTmpNext.hasRavenous (namedPermanent gTmpNext "Vanilla Bear Rav Test") &&
    gTok.hasRavenous tokObj && tokObj.status.plusOnePlusOne == 0
  layer6Ok

#guard
  let gBase := ravMain
  -- (v) 3-player FFA: caster departing (CR 800.4a) cleanly removes their Ravenous trigger from the stack!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let g3pTrig := ravPassAll (ravCastXToStack g3p0 p0_3 ravAberrant 5)
  let g3pDep := Idle.settle (mustApply g3pTrig p0_3 .concede) 40
  let ffaOk :=
    g3pTrig.stack.size == 1 &&
    (g3pDep.findPlayer? p0_3).any (·.leftTheGame) &&
    g3pDep.stack.isEmpty
  -- (vi) Two-Headed Giant (CR 810.5): head 0's Ravenous draw draws strictly from head 0's library into head 0's hand!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let p0Hand := (g2h0.player p0).hand.size
  let p0Lib := (g2h0.player p0).library.size
  let mateHand := (g2h0.player mate).hand.size
  let mateLib := (g2h0.player mate).library.size
  let g2hDone := ravCastXToBf g2h0 p0 ravAberrant 5
  let twoHgOk :=
    (namedPermanent g2hDone "Aberrant").status.plusOnePlusOne == 5 &&
    (g2hDone.player p0).hand.size == p0Hand + 1 &&
    (g2hDone.player p0).library.size == p0Lib - 1 &&
    (g2hDone.player mate).hand.size == mateHand &&
    (g2hDone.player mate).library.size == mateLib
  -- (vii) Deterministic `Game.replayEvents` replay across cast X = 5 + stack copy -> counters + draws!
  let gRp0 := gBase
  let gRp1 := ravCastXToBf gRp0 ⟨0⟩ ravAberrant 5
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  let replayOk :=
    (namedPermanent replayed "Aberrant").status.plusOnePlusOne == 5 &&
    replayed.hasRavenous (namedPermanent replayed "Aberrant") &&
    (replayed.player ⟨0⟩).hand.size == (gRp1.player ⟨0⟩).hand.size &&
    replayed.events.size == gRp1.events.size
  ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Ravenous
end

/-! ## Consolidated from `Soulshift.lean` -/

section
/-!
# Soulshift (CR 702.46)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.46 (`702.46a–b`):
- Parser, AST, `CountedKeyword.soulshift`, `KeywordAbility.expand`, `isCumulative`,
  `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1), non-keyword-counter guard
  (CR 122.1b), negative bare/invalid parse guards, and `renderFullOracle` structural
  `BEq CardDef` round-trips across standalone, inline, duplicate, mixed, `Soulshift 0`,
  static/temporary grant, Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`), Backup, keyword-predicate, `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.46a core death-trigger semantics across destroy, lethal damage (CR 704.5g),
  0-toughness SBA (CR 704.5f), deathtouch damage (CR 704.5h), sacrifice, and Legend rule
  (CR 704.5j); mandatory targeting on stack entry (CR 115.1d / 603.3d removal when no legal
  target exists) with priority before resolution; optional `"you may"` resolution choice
  (accepting returns target Spirit card to hand and triggers `"leaves your graveyard"`
  watchers; declining leaves it in the graveyard without firing leave-graveyard triggers)
- Mana value boundary (`≤ N` vs. `> N`), `Soulshift 0` (targets MV 0 Spirit cards, removed
  per CR 603.3d when only MV ≥ 1 Spirit cards exist), `"Spirit card"` legality across
  Kindred Spirits (CR 308), Changeling cards (CR 702.73a / 604.3), non-Spirit exclusions,
  graveyard Hexproof/Shroud/Protection bypass (CR 702.11b / 702.18a / 702.16b), token
  exclusion (CR 108.2b / 111.6 / 704.5d), `{X}` mana cost (`X = 0` off stack per CR 202.3e),
  split-card combined mana value (CR 202.3d / 709.4b), transforming DFC front-face-only
  graveyard & back-face look-back rules (CR 712.6a / 712.6d / 603.10a), and Adventurer
  normal-face-only graveyard mana value (CR 716.4)
- Self-targeting when the dying Spirit card itself has MV `≤ N`, simultaneous deaths (board
  wipe putting another Spirit into the graveyard in time to be targeted; simultaneous death
  of a Soulshift-granting lord; APNAP stack ordering per CR 603.3b)
- Non-trigger guards (exile, bounce, tuck, finality counter / *Rest in Peace*, discard, mill,
  countered spell, phasing out per CR 702.26d), noncreature permanents (`"this permanent"`),
  token permanents with Soulshift (CR 603.6c / 704.5d), stolen permanents controlled by an
  opponent (CR 400.3 / 603.3a / 603.10a / 109.5), and mid-stack edge cases (target exiled in
  response, CR 400.7 target bounced and discarded back as a new object -> CR 608.2b fizzle
  without `"you may"` prompt, *Stifle*, and non-hand cast-lock non-interference)
- CR 702.46b cumulative multiple instances (printed duplicate `Soulshift 4` + `Soulshift 4`
  targeting two distinct Spirits vs. the same Spirit where the second fizzles per CR 608.2b,
  mixed `Soulshift 1` + `Soulshift 3` where only `Soulshift 3` has a legal target, *Stifle*
  countering one instance, printed + static lord + temporary grant with CR 611.2c locking
  and CR 514.2 cleanup expiry)
- Layers 1a/3/6 (clones/copies per CR 707.2, Layer 3 `Spirit → Goblin` text-change immunity
  per CR 612.1 / 612.2 / 207.2a / 702.1, Equipment/Aura/Emblem/token/`Max speed —` incl.
  CR 702.178b non-battlefield guard/`Solved —`/`∞ —`/Backup grants, `loseAllAbilities`,
  selective `loseKeywords`, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8
  dependencies, `"with"`/`"without soulshift"` predicates, and face-down Morph masking per
  CR 708.2a / 708.8 / 708.9)
- CR 603.2d death-trigger doubling (*Teysa Karlov* doubles creature Soulshift, does not
  double noncreature artifact Soulshift; ETB doubler does not double Soulshift), 3-player
  FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  graveyard isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Soulshift
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def ssMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def ssEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  { g with players := g.players.map fun pl =>
      if pl.id == p then
        { pl with manaPool :=
            pl.manaPool
              |>.add (.colored .white) n
              |>.add (.colored .blue) n
              |>.add (.colored .black) n
              |>.add (.colored .red) n
              |>.add (.colored .green) n }
      else pl }

private def ssNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "ssNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def ssRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Put `oid` into its owner's graveyard from the battlefield inside a closed batch,
running SBAs and starting trigger placement without resolving the stack. -/
private def ssKillToGraveyard (g : Game) (oid : ObjectId) : Game :=
  let g1 := g.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.destroyPermanent (g.object! oid) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
  g1.receivePriority g1.activePlayer

/-- Sacrifice `oid` inside a closed batch and start trigger placement without resolving. -/
private def ssSacPermanent (g : Game) (oid : ObjectId) (actor : PlayerId := ⟨0⟩) : Game :=
  let g1 := g.applyAbilityEffect actor { body := Instruction.sacrifice .this } #[] (some oid)
  g1.receivePriority g1.activePlayer

/-- Choose `targetId` if `g` is waiting on `.chooseTargets`, otherwise return `g`. -/
private def ssChooseTargetCard (g : Game) (targetId : ObjectId) : Game :=
  match g.pending with
  | .chooseTargets p => mustApply g p (.target (.card targetId))
  | _ => g

/-- Pass priority until the stack empties or a `.resolutionChoice` prompt appears. -/
private def ssResolveTopToPrompt (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .none => go (mustApply g g.priority .pass) n
        | _ => g
  go g 12

/-- Resolve the top Soulshift trigger and either accept (`doAccept = true`) or decline
(`doAccept = false`) its `"you may"` prompt, then settle the stack. -/
private def ssResolveOptional (g : Game) (doAccept : Bool) : Game :=
  let g1 := ssResolveTopToPrompt g
  let g2 :=
    match g1.pending with
    | .resolutionChoice p _ =>
      mustApply g1 p (if doAccept then .accept else .decline)
    | _ => g1
  Idle.settle g2 24

/-- Kill `oid`, target `gyCardId` on the resulting Soulshift trigger, and accept/decline. -/
private def ssKillAndResolve (g : Game) (oid : ObjectId) (gyCardId : ObjectId)
    (doAccept : Bool := true) : Game :=
  let g1 := ssKillToGraveyard g oid
  let g2 := ssChooseTargetCard g1 gyCardId
  ssResolveOptional g2 doAccept

/-- Whether `p`'s hand contains a card named `name`. -/
private def ssHandHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

/-- Whether `p`'s graveyard contains a card named `name`. -/
private def ssGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

/-- Count cards in `p`'s hand named `name`. -/
private def ssHandCount (g : Game) (p : PlayerId) (name : String) : Nat :=
  ((g.handObjects p).filter (·.name == name)).size

/-- Legal graveyard card targets accepted by `Game.apply` when `g` is waiting on `.chooseTargets`. -/
private def ssLegalTargetIds (g : Game) : Array ObjectId :=
  match g.pending with
  | .chooseTargets p =>
    g.objects.filterMap fun o =>
      match o.zone with
      | .graveyard _ =>
        match g.apply p (.target (.card o.id)) with
        | .ok _ => some o.id
        | .error _ => none
      | _ => none
  | _ => #[]

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.46a–b) -/

private def ssThiefOfHope : CardDef :=
  fromOracle [
    "Thief of Hope Test", "{2}{B}", "Creature — Spirit", "2/2",
    "Soulshift 2 (When this creature dies, you may return target Spirit card with mana value 2 or less from your graveyard to your hand.)"
  ]

private def ssPromisedKannushi : CardDef :=
  fromOracle [
    "Promised Kannushi Test", "{G}", "Creature — Human Druid", "1/1",
    "Soulshift 7 (When this creature dies, you may return target Spirit card with mana value 7 or less from your graveyard to your hand.)"
  ]

private def ssSelfTargetSpirit : CardDef :=
  fromOracle [
    "Self-Shifting Spirit Test", "{1}{W}", "Creature — Spirit", "2/2",
    "Soulshift 3"
  ]

private def ssBigSpiritSoulshift3 : CardDef :=
  fromOracle [
    "Elder Pine Test", "{3}{G}", "Creature — Spirit", "3/3",
    "Soulshift 3"
  ]

private def ssForkedBranchGarami : CardDef :=
  fromOracle [
    "Forked-Branch Garami Test", "{3}{G}{G}", "Creature — Spirit", "4/4",
    "Soulshift 4",
    "Soulshift 4"
  ]

private def ssMixedSoulshift : CardDef :=
  fromOracle [
    "Twin-Tier Kami Test", "{3}{W}", "Creature — Spirit", "2/3",
    "Soulshift 1",
    "Soulshift 3"
  ]

private def ssZero : CardDef :=
  fromOracle [
    "Empty Lantern Kami Test", "{W}", "Creature — Spirit", "1/1",
    "Soulshift 0"
  ]

private def ssInline : CardDef :=
  fromOracle [
    "Inline Kami Test", "{2}{W}", "Creature — Spirit", "2/2",
    "Flying, soulshift 2"
  ]

private def ssNoncreatureArtifact : CardDef :=
  fromOracle [
    "Shrine Lantern Test", "{2}", "Artifact",
    "Soulshift 3"
  ]

private def ssLegendSpirit : CardDef :=
  fromOracle [
    "Kuro's Lantern Test", "{2}{B}", "Legendary Creature — Spirit", "2/2",
    "Soulshift 2"
  ]

private def ssTempGrant : CardDef :=
  fromOracle [
    "Spirit Guide Chant Test", "{1}{W}", "Instant",
    "Creatures you control gain soulshift 2 until end of turn."
  ]

private def ssStaticLord : CardDef :=
  fromOracle [
    "Spirit Shrine Test", "{2}{W}", "Enchantment",
    "Creatures you control have soulshift 2."
  ]

private def ssEquipment : CardDef :=
  fromOracle [
    "Kami Talisman Test", "{2}", "Artifact — Equipment",
    "Equipped creature has soulshift 3.",
    "Equip {1}"
  ]

private def ssAura : CardDef :=
  fromOracle [
    "Soul Mantle Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has soulshift 2."
  ]

private def ssTokenMaker : CardDef :=
  fromOracle [
    "Kami Summoning Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Spirit creature token with soulshift 2."
  ]

private def ssPlainSpiritTokenMaker : CardDef :=
  fromOracle [
    "Plain Spirit Token Maker Test", "{1}{W}", "Sorcery",
    "Create a 1/1 white Spirit creature token."
  ]

private def ssMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Kami Test", "{2}{W}", "Creature — Pilot", "2/2",
    "Max speed — Soulshift 2"
  ]

private def ssSolvedCase : CardDef :=
  fromOracle [
    "Case of the Shifting Kami Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Soulshift 2"
  ]

private def ssInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Kami Test", "{2}{W}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Kami Test.",
    "∞ — Soulshift 2"
  ]

private def ssBackupCard : CardDef :=
  fromOracle [
    "Kami Mentor Test", "{3}{W}", "Creature — Human Monk", "2/2",
    "Backup 1",
    "Soulshift 2"
  ]

private def ssPredicateBuff : CardDef :=
  fromOracle [
    "Soulshift Banner Test", "{2}{W}", "Enchantment",
    "Creatures with soulshift get +1/+1."
  ]

private def ssPredicateDepLifelink : CardDef :=
  fromOracle [
    "Soulshift Chapel Test", "{2}{W}", "Enchantment",
    "Creatures with soulshift have lifelink."
  ]

private def ssWithoutCantBlock : CardDef :=
  fromOracle [
    "Spirit Barrier Test", "{2}{B}", "Enchantment",
    "Creatures without soulshift can't block."
  ]

private def ssLoseSoulshift2 : CardDef :=
  fromOracle [
    "Sever Soulshift Test", "{B}", "Instant",
    "Target creature loses soulshift 2 until end of turn."
  ]

private def ssCantHaveSoulshift1 : CardDef :=
  fromOracle [
    "Spirit Seal Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have soulshift 1."
  ]

-- Graveyard target candidates
private def ssSpiritMv0 : CardDef :=
  fromOracle ["Zero-Cost Wisp Test", "{0}", "Creature — Spirit", "0/1"]

private def ssSpiritMv1 : CardDef :=
  fromOracle ["Lantern Kami Test", "{W}", "Creature — Spirit", "1/1", "Flying"]

private def ssSpiritMv2 : CardDef :=
  fromOracle ["Petalmane Baku Test", "{1}{G}", "Creature — Spirit", "1/2"]

private def ssSpiritMv3 : CardDef :=
  fromOracle ["Baku Elder Test", "{2}{G}", "Creature — Spirit", "2/2"]

private def ssSpiritMv4 : CardDef :=
  fromOracle ["Great Kami Test", "{3}{W}", "Creature — Spirit", "3/3"]

private def ssNonSpiritHumanMv1 : CardDef :=
  fromOracle ["Mortal Squire Test", "{W}", "Creature — Human", "1/1"]

private def ssNonSpiritArtifactMv1 : CardDef :=
  fromOracle ["Bronze Bell Test", "{1}", "Artifact"]

private def ssNonSpiritGoblinMv1 : CardDef :=
  fromOracle ["Tiny Goblin Test", "{R}", "Creature — Goblin", "1/1"]

private def ssKindredSpiritInstantMv2 : CardDef :=
  fromOracle [
    "Spirit Invocation Test", "{1}{W}", "Kindred Instant — Spirit",
    "You gain 2 life."
  ]

private def ssChangelingCreatureMv2 : CardDef :=
  fromOracle [
    "Shifting Form Test", "{1}{U}", "Creature — Shapeshifter", "2/2",
    "Changeling"
  ]

private def ssChangelingKindredMv2 : CardDef :=
  fromOracle [
    "Nameless Shifting Test", "{1}{W}", "Kindred Sorcery — Shapeshifter",
    "Changeling",
    "You gain 1 life."
  ]

private def ssProtectedSpiritMv2 : CardDef :=
  fromOracle [
    "Warded Kami Test", "{1}{W}", "Creature — Spirit", "1/1",
    "Hexproof",
    "Shroud",
    "Protection from everything"
  ]

private def ssXCostSpirit : CardDef :=
  fromOracle [
    "Starlight Kami Test", "{X}{W}", "Creature — Spirit", "1/1"
  ]

private def ssSplitSpiritMv5 : CardDef :=
  fromOracle [
    "Waxing Spirit",
    "{1}{W}",
    "Kindred Instant — Spirit",
    "You gain 1 life.",
    "Fuse (You may cast one or both halves of this card from your hand.)",
    "//SPLIT//",
    "Waning Spirit",
    "{2}{B}",
    "Kindred Instant — Spirit",
    "You gain 1 life.",
    "Fuse (You may cast one or both halves of this card from your hand.)"
  ]

private def ssDfcFrontSpiritBackDemon : CardDef :=
  fromOracle [
    "Wandering Kami Test", "{1}{W}", "Creature — Spirit", "2/2",
    "//",
    "Bound Oni Test", "Creature — Demon", "5/5",
    "Color indicator: Black"
  ]

private def ssDfcFrontHumanBackSpirit : CardDef :=
  fromOracle [
    "Possessed Monk Test", "{1}{W}", "Creature — Human", "2/2",
    "//",
    "Unleashed Kami Test", "Creature — Spirit", "3/3",
    "Color indicator: White",
    "Soulshift 2"
  ]

private def ssAdventureSpirit : CardDef :=
  fromOracle [
    "Questing Kami Test", "{2}{W}", "Creature — Spirit", "2/2",
    "//ADV//",
    "Small Blessing Test", "{W}", "Instant — Adventure",
    "You gain 2 life."
  ]

private def ssMorphSpirit : CardDef :=
  fromOracle [
    "Veiled Kami Test", "{1}{U}", "Creature — Spirit", "2/2",
    "Soulshift 2",
    "Morph {1}{U}"
  ]

-- Support / interaction fixtures
private def ssLeaveGyWatcher : CardDef :=
  fromOracle [
    "Graveyard Bell Test", "{2}{W}", "Enchantment",
    "Whenever a card leaves your graveyard, draw a card."
  ]

private def ssTeysa : CardDef :=
  fromOracle [
    "Teysa Test", "{2}{W}{B}", "Legendary Creature — Human Advisor", "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def ssPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def ssRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def ssDrannithLock : CardDef :=
  fromOracle [
    "Graveyard Cast Lock Test", "{1}{W}", "Creature — Human Wizard", "1/3",
    "Your opponents can't cast spells from anywhere other than their hands."
  ]

private def ssExileGyCard : CardDef :=
  fromOracle [
    "Soul Purge Test", "{B}", "Instant",
    "Exile target card from a graveyard."
  ]

private def ssStifle : CardDef :=
  fromOracle [
    "Stifle Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def ssCounterspell : CardDef :=
  fromOracle [
    "Counterspell Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def ssMurder : CardDef :=
  fromOracle [
    "Murder Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def ssBolt : CardDef :=
  fromOracle [
    "Bolt Test", "{R}", "Instant",
    "Bolt Test deals 3 damage to target creature."
  ]

private def ssShrink : CardDef :=
  fromOracle [
    "Shrink Test", "{B}", "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]

private def ssDeathtouchPing : CardDef :=
  fromOracle [
    "Venomous Archer Test", "{1}{B}", "Creature — Human Archer", "1/1",
    "Deathtouch",
    "{T}: Venomous Archer Test deals 1 damage to target creature."
  ]

private def ssVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Test", "{1}{G}", "Creature — Bear", "2/2"]

private def ssClone : CardDef :=
  fromOracle [
    "Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Clone Test enter as a copy of any creature on the battlefield."
  ]

#guard
  -- All card forms parse with no modelling errors and round-trip structurally via `renderFullOracle`.
  ssRoundtripOk ssThiefOfHope &&
  ssRoundtripOk ssPromisedKannushi &&
  ssRoundtripOk ssSelfTargetSpirit &&
  ssRoundtripOk ssBigSpiritSoulshift3 &&
  ssRoundtripOk ssForkedBranchGarami &&
  ssRoundtripOk ssMixedSoulshift &&
  ssRoundtripOk ssZero &&
  ssRoundtripOk ssInline &&
  ssRoundtripOk ssNoncreatureArtifact &&
  ssRoundtripOk ssLegendSpirit &&
  ssRoundtripOk ssTempGrant &&
  ssRoundtripOk ssStaticLord &&
  ssRoundtripOk ssEquipment &&
  ssRoundtripOk ssAura &&
  ssRoundtripOk ssTokenMaker &&
  ssRoundtripOk ssMaxSpeedCard &&
  ssRoundtripOk ssSolvedCase &&
  ssRoundtripOk ssInfinityCard &&
  ssRoundtripOk ssBackupCard &&
  ssRoundtripOk ssPredicateBuff &&
  ssRoundtripOk ssPredicateDepLifelink &&
  ssRoundtripOk ssWithoutCantBlock &&
  ssRoundtripOk ssLoseSoulshift2 &&
  ssRoundtripOk ssCantHaveSoulshift1 &&
  -- Structural AST, cumulative flag, displayOrder, tag matching, expansion, and TextChange identity
  ssThiefOfHope.keywords == #[.counted .soulshift 2] &&
  ssForkedBranchGarami.keywords == #[.counted .soulshift 4, .counted .soulshift 4] &&
  ssMixedSoulshift.keywords == #[.counted .soulshift 1, .counted .soulshift 3] &&
  ssZero.keywords == #[.counted .soulshift 0] &&
  ssInline.keywords == #[Keyword.flying, .counted .soulshift 2] &&
  CountedKeyword.soulshift.oracleName == "soulshift" &&
  CountedKeyword.ofOracle? "soulshift" == some .soulshift &&
  CountedKeyword.soulshift.isCumulative == true &&
  (KeywordAbility.counted .soulshift 2).isCumulative == true &&
  (KeywordAbility.counted .soulshift 2).displayOrder == 135 &&
  (KeywordAbility.counted .soulshift 2).displayOrder < (KeywordAbility.foretell (CostSpec.ofGeneric 1)).displayOrder &&
  KeywordAbility.merge #[.counted .soulshift 2] #[.counted .soulshift 2] ==
    #[.counted .soulshift 2, .counted .soulshift 2] &&
  (KeywordAbility.counted .soulshift 0).matchesTag (.param (.counted .soulshift)) &&
  (KeywordAbility.counted .soulshift 7).matchesTag (.param (.counted .soulshift)) &&
  -- CR 122.1b: Soulshift is NOT a keyword counter
  CounterKind.all.all (fun ck =>
    match ck.grantedKeyword? with
    | some (.counted .soulshift _) => false
    | _ => true) &&
  -- Negative parse guards: bare `Soulshift`, negative, `X`, and English word forms are rejected
  (match parseOracleCard "Bad Bare Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad Neg Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift -1" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad X Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift X" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad Word Test\n{1}{W}\nCreature — Spirit\n1/1\nSoulshift one" with
   | .error _ => true | .ok _ => false) &&
  -- Pure CR 702.46a expansion check
  (let exp := KeywordAbility.expand (.counted .soulshift 2)
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   match exp.triggeredAbilities[0]? with
   | some ab =>
     ab.word == .when &&
     ab.pattern == TriggerPattern.thisDies &&
     ab.pattern.usesLookBack &&
     !ab.pattern.isAttackTrigger &&
     ab.effect.targets == TargetSpec.ofDomain (.object .yourGraveyard (.all #[
       .hasSubtype (.literal .spirit),
       .stat .manaValue .le (.const 2)])) &&
     ab.effect.body == .optional .you none
       (.moveZone (.target 0) (.hand .owner) .returnToHand {})
       .noop
   | none => false) &&
  -- Layer 3 HasTextChange identity on `.counted .soulshift N` (CR 612.1 / 612.2 / 207.2a / 702.1)
  HasTextChange.applyTextChanges
    #[.replaceCreatureType .spirit .goblin, .replaceColorWord .white .blue]
    (KeywordAbility.counted .soulshift 2) == .counted .soulshift 2 &&
  -- Canonical rendered Oracle lines for Soulshift forms
  ssThiefOfHope.renderFullOracle.contains "Soulshift 2" &&
  (ssForkedBranchGarami.renderFullOracle.splitOn "Soulshift 4").length == 3 &&
  ssTempGrant.renderFullOracle.contains "Creatures you control gain soulshift 2 until end of turn." &&
  ssPredicateBuff.renderFullOracle.contains "Creatures with soulshift get +1/+1." &&
  ssLoseSoulshift2.renderFullOracle.contains "Target creature loses soulshift 2 until end of turn." &&
  ssCantHaveSoulshift1.renderFullOracle.contains "Creatures your opponents control can't have soulshift 1."

/-! ### 2. CR 702.46a: Core Death Paths, Targeting, Optional Choice & `Soulshift 0` -/

-- 2a. Destroy, lethal damage (CR 704.5g), 0-toughness SBA (CR 704.5f), deathtouch (CR 704.5h),
-- sacrifice, and Legend rule (CR 704.5j), plus priority before resolution and accept vs. decline!
#guard
  -- (i) Destroy + priority window + accept vs. decline + `"leaves your graveyard"` watcher
  let g0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssLeaveGyWatcher ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let spId := (namedGraveyardCard g0 ⟨0⟩ "Petalmane Baku Test").id
  let thiefId := (namedPermanent g0 "Thief of Hope Test").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  let gTrig := ssKillToGraveyard g0 thiefId
  let gOnStack := ssChooseTargetCard gTrig spId
  -- Priority window: trigger is on stack, Spirit is STILL in graveyard, hand hasn't changed yet
  let priorityWindowOk :=
    gOnStack.stack.size == 1 &&
    gOnStack.pending == .none &&
    ssGyHas gOnStack ⟨0⟩ "Petalmane Baku Test" &&
    !ssHandHas gOnStack ⟨0⟩ "Petalmane Baku Test"
  -- Accepting `"you may"` returns Spirit to hand AND fires `"leaves your graveyard"` draw trigger!
  let gAccept := ssResolveOptional gOnStack true
  let acceptOk :=
    ssHandHas gAccept ⟨0⟩ "Petalmane Baku Test" &&
    !ssGyHas gAccept ⟨0⟩ "Petalmane Baku Test" &&
    (gAccept.handObjects ⟨0⟩).size == hand0 + 2 -- returned Spirit + 1 drawn card
  -- Declining `"you may"` keeps Spirit in graveyard and does NOT fire `"leaves your graveyard"`!
  let gDecline := ssResolveOptional gOnStack false
  let declineOk :=
    !ssHandHas gDecline ⟨0⟩ "Petalmane Baku Test" &&
    ssGyHas gDecline ⟨0⟩ "Petalmane Baku Test" &&
    (gDecline.handObjects ⟨0⟩).size == hand0
  -- (ii) Lethal damage (CR 704.5g) via Bolt
  let gDmg0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ssBolt ⟨0⟩
  let dmgSpId := (namedGraveyardCard gDmg0 ⟨0⟩ "Petalmane Baku Test").id
  let dmgThiefId := (namedPermanent gDmg0 "Thief of Hope Test").id
  let boltId := (handCardNamed gDmg0 ⟨0⟩ "Bolt Test").id
  let gDmg1 := ssResolveTopToPrompt (mustApply (proposeTargeted gDmg0 ⟨0⟩ boltId (.permanent dmgThiefId)) ⟨0⟩ .pay)
  let gDmgDone := ssResolveOptional (ssChooseTargetCard gDmg1 dmgSpId) true
  let lethalDmgOk := ssHandHas gDmgDone ⟨0⟩ "Petalmane Baku Test"
  -- (iii) 0-toughness SBA (CR 704.5f) via -2/-2
  let gZr0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ssShrink ⟨0⟩
  let zrSpId := (namedGraveyardCard gZr0 ⟨0⟩ "Petalmane Baku Test").id
  let zrThiefId := (namedPermanent gZr0 "Thief of Hope Test").id
  let shrinkId := (handCardNamed gZr0 ⟨0⟩ "Shrink Test").id
  let gZr1 := ssResolveTopToPrompt (mustApply (proposeTargeted gZr0 ⟨0⟩ shrinkId (.permanent zrThiefId)) ⟨0⟩ .pay)
  let gZrDone := ssResolveOptional (ssChooseTargetCard gZr1 zrSpId) true
  let zeroToughnessOk := ssHandHas gZrDone ⟨0⟩ "Petalmane Baku Test"
  -- (iv) Deathtouch 1 damage SBA (CR 704.5h)
  let gDt0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ssDeathtouchPing ⟨1⟩ ⟨1⟩
  let dtSpId := (namedGraveyardCard gDt0 ⟨0⟩ "Petalmane Baku Test").id
  let dtThiefId := (namedPermanent gDt0 "Thief of Hope Test").id
  let dtArcherId := (namedPermanent gDt0 "Venomous Archer Test").id
  let gDt1 := mustApply gDt0 ⟨0⟩ .pass
  let gDt2 := mustApply (mustApply gDt1 ⟨1⟩ (.activate dtArcherId 0)) ⟨1⟩ (.target (.permanent dtThiefId))
  let gDt3 := ssResolveTopToPrompt gDt2
  let gDtDone := ssResolveOptional (ssChooseTargetCard gDt3 dtSpId) true
  let deathtouchOk := ssHandHas gDtDone ⟨0⟩ "Petalmane Baku Test"
  -- (v) Sacrifice
  let gSac0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let sacSpId := (namedGraveyardCard gSac0 ⟨0⟩ "Petalmane Baku Test").id
  let sacThiefId := (namedPermanent gSac0 "Thief of Hope Test").id
  let gSacDone := ssResolveOptional (ssChooseTargetCard (ssSacPermanent gSac0 sacThiefId) sacSpId) true
  let sacOk := ssHandHas gSacDone ⟨0⟩ "Petalmane Baku Test"
  -- (vi) Legend rule SBA (CR 704.5j): second copy enters, first goes to graveyard -> triggers Soulshift!
  let gLeg0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssLegendSpirit ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ssLegendSpirit ⟨0⟩
  let legSpId := (namedGraveyardCard gLeg0 ⟨0⟩ "Lantern Kami Test").id
  let legCardId := (handCardNamed gLeg0 ⟨0⟩ "Kuro's Lantern Test").id
  let gLeg1 := ssResolveTopToPrompt (mustApply (mustApply gLeg0 ⟨0⟩ (.cast legCardId)) ⟨0⟩ .pay)
  let gLeg2 :=
    match gLeg1.pending with
    | .chooseLegend p _ cands =>
      match cands[0]? with
      | some keepId => mustApply gLeg1 p (.keepLegend keepId)
      | none => gLeg1
    | _ => gLeg1
  let gLegDone := ssResolveOptional (ssChooseTargetCard gLeg2 legSpId) true
  let legendRuleOk := ssHandHas gLegDone ⟨0⟩ "Lantern Kami Test"
  priorityWindowOk && acceptOk && declineOk && lethalDmgOk && zeroToughnessOk &&
    deathtouchOk && sacOk && legendRuleOk

-- 2b. Mana value boundary (`≤ N` vs. `> N`), empty graveyard (CR 603.3d), and `Soulshift 0`!
#guard
  -- Empty graveyard -> Soulshift 2 has no legal target -> removed from stack (CR 603.3d)
  let gEmpty0 := addPermanent ssMain ssThiefOfHope ⟨0⟩ ⟨0⟩
  let gEmpty1 := ssKillToGraveyard gEmpty0 (namedPermanent gEmpty0 "Thief of Hope Test").id
  let emptyGyOk := gEmpty1.stack.isEmpty && gEmpty1.pending == .none
  -- Graveyard has MV 0, MV 1, MV 2, MV 3 Spirits + MV 1 Human + MV 1 Artifact:
  -- Soulshift 2 can target ONLY MV 0, 1, 2 Spirits (NOT MV 3 Spirit, NOT Human, NOT Artifact)!
  let gMv0 := addPermanent
    (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
      (addToGraveyard ssMain ssSpiritMv0 ⟨0⟩) ssSpiritMv1 ⟨0⟩) ssSpiritMv2 ⟨0⟩)
      ssSpiritMv3 ⟨0⟩) ssNonSpiritHumanMv1 ⟨0⟩) ssNonSpiritArtifactMv1 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩
  let id0 := (namedGraveyardCard gMv0 ⟨0⟩ "Zero-Cost Wisp Test").id
  let id1 := (namedGraveyardCard gMv0 ⟨0⟩ "Lantern Kami Test").id
  let id2 := (namedGraveyardCard gMv0 ⟨0⟩ "Petalmane Baku Test").id
  let id3 := (namedGraveyardCard gMv0 ⟨0⟩ "Baku Elder Test").id
  let idHum := (namedGraveyardCard gMv0 ⟨0⟩ "Mortal Squire Test").id
  let idArt := (namedGraveyardCard gMv0 ⟨0⟩ "Bronze Bell Test").id
  let gMv1 := ssKillToGraveyard gMv0 (namedPermanent gMv0 "Thief of Hope Test").id
  let cands := ssLegalTargetIds gMv1
  let mvBoundaryOk :=
    cands.contains id0 && cands.contains id1 && cands.contains id2 &&
    !cands.contains id3 && !cands.contains idHum && !cands.contains idArt &&
    cands.size == 3
  -- `Soulshift 0`: targets MV 0 Spirit, CANNOT target MV 1 Spirit; removed per CR 603.3d if only MV 1 exists!
  let gZ0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv0 ⟨0⟩) ssSpiritMv1 ⟨0⟩)
    ssZero ⟨0⟩ ⟨0⟩
  let zId0 := (namedGraveyardCard gZ0 ⟨0⟩ "Zero-Cost Wisp Test").id
  let zId1 := (namedGraveyardCard gZ0 ⟨0⟩ "Lantern Kami Test").id
  let gZ1 := ssKillToGraveyard gZ0 (namedPermanent gZ0 "Empty Lantern Kami Test").id
  -- Only one legal target (Zero-Cost Wisp Test, MV 0); verify MV 1 is NOT legal and MV 0 returns!
  let gZDone := ssResolveOptional (ssChooseTargetCard gZ1 zId0) true
  let zeroTargetsMv0Ok :=
    (gZ1.pending == .none || ssLegalTargetIds gZ1 == #[zId0]) &&
    !(ssLegalTargetIds gZ1).contains zId1 &&
    ssHandHas gZDone ⟨0⟩ "Zero-Cost Wisp Test" &&
    ssGyHas gZDone ⟨0⟩ "Lantern Kami Test"
  let gZMiss0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssZero ⟨0⟩ ⟨0⟩
  let gZMiss1 := ssKillToGraveyard gZMiss0 (namedPermanent gZMiss0 "Empty Lantern Kami Test").id
  let zeroNoMv0Ok := gZMiss1.stack.isEmpty && gZMiss1.pending == .none
  emptyGyOk && mvBoundaryOk && zeroTargetsMv0Ok && zeroNoMv0Ok

-- 2c. What counts as a `"Spirit card"` in your graveyard:
-- Kindred Spirit (CR 308), Changeling creature & Changeling Kindred (CR 702.73a / 604.3),
-- Hexproof/Shroud/Protection Spirit (CR 702.11b / 702.18a / 702.16b), Spirit token exclusion
-- (CR 108.2b / 111.6 / 704.5d), `{X}` off-stack MV = 0 (CR 202.3e), Split combined MV
-- (CR 202.3d / 709.4b), DFC front-face-only & back-face look-back (CR 712.6a / 712.6d / 603.10a),
-- and Adventurer normal-face-only MV (CR 716.4)!
#guard
  -- (i) Kindred Instant — Spirit, Changeling creature, Changeling Kindred, and Protected Spirit are ALL legal!
  let gK0 := addPermanent
    (addToGraveyard (addToGraveyard (addToGraveyard
      (addToGraveyard ssMain ssKindredSpiritInstantMv2 ⟨0⟩)
      ssChangelingCreatureMv2 ⟨0⟩) ssChangelingKindredMv2 ⟨0⟩) ssProtectedSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩
  let kindId := (namedGraveyardCard gK0 ⟨0⟩ "Spirit Invocation Test").id
  let chCrId := (namedGraveyardCard gK0 ⟨0⟩ "Shifting Form Test").id
  let chKnId := (namedGraveyardCard gK0 ⟨0⟩ "Nameless Shifting Test").id
  let protId := (namedGraveyardCard gK0 ⟨0⟩ "Warded Kami Test").id
  let gK1 := ssKillToGraveyard gK0 (namedPermanent gK0 "Thief of Hope Test").id
  let kCands := ssLegalTargetIds gK1
  let kindredChangelingProtOk :=
    kCands.size == 4 &&
    kCands.contains kindId && kCands.contains chCrId &&
    kCands.contains chKnId && kCands.contains protId &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 kindId) true) ⟨0⟩ "Spirit Invocation Test" &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 chCrId) true) ⟨0⟩ "Shifting Form Test" &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 chKnId) true) ⟨0⟩ "Nameless Shifting Test" &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gK1 protId) true) ⟨0⟩ "Warded Kami Test"
  -- (ii) Spirit token dying simultaneously with Soulshift creature: SBA removes token (CR 704.5d)
  -- and tokens aren't cards (CR 108.2b / 111.6) -> no legal target!
  let gTok0 := addToHand (ssEveryColor (addPermanent ssMain ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 4)
    ssPlainSpiritTokenMaker ⟨0⟩
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast (handCardNamed gTok0 ⟨0⟩ "Plain Spirit Token Maker Test").id)) ⟨0⟩ .pay) 20
  let tokId := (gTok1.battlefield.find? fun o => o.printed.isToken && gTok1.hasSubtype o .spirit).get!.id
  let thiefTokId := (namedPermanent gTok1 "Thief of Hope Test").id
  let gTok2 := (gTok1.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! tokId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! thiefTokId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let tokenExcludedOk := gTok2.stack.isEmpty && gTok2.pending == .none
  -- (iii) `{X}{W}` Spirit cast with X = 5: on stack MV = 6, in graveyard X = 0 -> MV = 1 (CR 202.3e)!
  let gX0 := addToHand (ssEveryColor ssMain ⟨0⟩ 10) ssXCostSpirit ⟨0⟩
  let xCardId := (handCardNamed gX0 ⟨0⟩ "Starlight Kami Test").id
  let gX1 := Idle.settle (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xCardId)) ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 20
  let xPermId := (namedPermanent gX1 "Starlight Kami Test").id
  let gX2 := Idle.settle (ssKillToGraveyard gX1 xPermId) 20
  let xGyId := (namedGraveyardCard gX2 ⟨0⟩ "Starlight Kami Test").id
  -- Kill a Soulshift 1 creature (MV 1 ≤ 1!): can target Starlight Kami Test!
  let ss1Card : CardDef := fromOracle ["Pure SS1 Test", "{2}{W}", "Creature — Spirit", "2/2", "Soulshift 1"]
  let gX4 := addPermanent gX2 ss1Card ⟨0⟩ ⟨0⟩
  let gXDone := ssKillAndResolve gX4 (namedPermanent gX4 "Pure SS1 Test").id xGyId true
  let xCostMvOk := ssHandHas gXDone ⟨0⟩ "Starlight Kami Test"
  -- (iv) Split Spirit card ({1}{W} // {2}{B}, combined MV = 5 per CR 202.3d / 709.4b):
  -- Soulshift 4 CANNOT target it; Soulshift 5 CAN target it!
  let ss4Card : CardDef := fromOracle ["Pure SS4 Test", "{5}{W}", "Creature — Human", "4/4", "Soulshift 4"]
  let ss5Card : CardDef := fromOracle ["Pure SS5 Test", "{6}{W}", "Creature — Human", "5/5", "Soulshift 5"]
  let gSp4 := addPermanent (addToGraveyard ssMain ssSplitSpiritMv5 ⟨0⟩) ss4Card ⟨0⟩ ⟨0⟩
  let gSp4Dead := ssKillToGraveyard gSp4 (namedPermanent gSp4 "Pure SS4 Test").id
  let gSp5 := addPermanent (addToGraveyard ssMain ssSplitSpiritMv5 ⟨0⟩) ss5Card ⟨0⟩ ⟨0⟩
  let sp5Id := (namedGraveyardCard gSp5 ⟨0⟩ "Waxing Spirit").id
  let gSp5Done := ssKillAndResolve gSp5 (namedPermanent gSp5 "Pure SS5 Test").id sp5Id true
  let splitMvOk := gSp4Dead.stack.isEmpty && gSp4Dead.pending == .none && ssHandHas gSp5Done ⟨0⟩ "Waxing Spirit"
  -- (v) DFCs (CR 712.6a / 712.6d / 603.10a):
  --   (a) Front = Spirit (MV 2), Back = Demon -> dies transformed -> front face in graveyard -> legal for Soulshift 2!
  let gDfcA0 := addPermanent (addPermanent ssMain ssDfcFrontSpiritBackDemon ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let dfcAId := (namedPermanent gDfcA0 "Wandering Kami Test").id
  let gDfcA1 := gDfcA0.transformPermanent ⟨0⟩ (some dfcAId)
  let gDfcA2 := Idle.settle (ssKillToGraveyard gDfcA1 dfcAId) 20
  let dfcAGyId := (namedGraveyardCard gDfcA2 ⟨0⟩ "Wandering Kami Test").id
  let gDfcADone := ssKillAndResolve gDfcA2 (namedPermanent gDfcA2 "Thief of Hope Test").id dfcAGyId true
  let dfcFrontSpiritOk := ssHandHas gDfcADone ⟨0⟩ "Wandering Kami Test"
  --   (b) Front = Human (MV 2, no Soulshift), Back = Spirit (Soulshift 2):
  --       - Dying transformed back-face-up TRIGGERS Soulshift 2 (look-back sees back face per CR 712.6d / 603.10a),
  --         AND cannot target itself in graveyard because front face is Human, not Spirit (CR 712.6a)!
  --       - Dying front-face-up does NOT trigger Soulshift 2!
  let gDfcB0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssDfcFrontHumanBackSpirit ⟨0⟩ ⟨0⟩
  let dfcBId := (namedPermanent gDfcB0 "Possessed Monk Test").id
  let dfcBSpId := (namedGraveyardCard gDfcB0 ⟨0⟩ "Lantern Kami Test").id
  let gDfcBFrontDead := ssKillToGraveyard gDfcB0 dfcBId
  let gDfcBTrans := gDfcB0.transformPermanent ⟨0⟩ (some dfcBId)
  let gDfcBBackTrig := ssKillToGraveyard gDfcBTrans dfcBId
  let gDfcBBackDone := ssResolveOptional (ssChooseTargetCard gDfcBBackTrig dfcBSpId) true
  -- Verify transformed back-face Spirit in graveyard alone has NO legal target (front face is Human!)
  let gDfcBAlone0 := addPermanent ssMain ssDfcFrontHumanBackSpirit ⟨0⟩ ⟨0⟩
  let dfcBAloneId := (namedPermanent gDfcBAlone0 "Possessed Monk Test").id
  let gDfcBAlone1 := ssKillToGraveyard (gDfcBAlone0.transformPermanent ⟨0⟩ (some dfcBAloneId)) dfcBAloneId
  let dfcBackSoulshiftOk :=
    gDfcBFrontDead.stack.isEmpty &&
    ssHandHas gDfcBBackDone ⟨0⟩ "Lantern Kami Test" &&
    gDfcBAlone1.stack.isEmpty && gDfcBAlone1.pending == .none
  -- (vi) Adventurer card (CR 716.4): main face = Spirit MV 3, Adventure = MV 1 -> in graveyard MV is 3!
  -- Soulshift 2 CANNOT target it; Soulshift 3 CAN target it!
  let gAdv2 := addPermanent (addToGraveyard ssMain ssAdventureSpirit ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let gAdv2Dead := ssKillToGraveyard gAdv2 (namedPermanent gAdv2 "Thief of Hope Test").id
  let gAdv3 := addPermanent (addToGraveyard ssMain ssAdventureSpirit ⟨0⟩) ssBigSpiritSoulshift3 ⟨0⟩ ⟨0⟩
  let advGyId := (namedGraveyardCard gAdv3 ⟨0⟩ "Questing Kami Test").id
  let gAdv3Done := ssKillAndResolve gAdv3 (namedPermanent gAdv3 "Elder Pine Test").id advGyId true
  let adventureOk := gAdv2Dead.stack.isEmpty && gAdv2Dead.pending == .none && ssHandHas gAdv3Done ⟨0⟩ "Questing Kami Test"
  kindredChangelingProtOk && tokenExcludedOk && xCostMvOk && splitMvOk &&
    dfcFrontSpiritOk && dfcBackSoulshiftOk && adventureOk

-- 2d. Self-targeting (dying Spirit with MV ≤ N targets itself!) & simultaneous deaths (board wipe + APNAP)!
#guard
  -- (i) Self-targeting: Self-Shifting Spirit Test (Spirit, MV 2, Soulshift 3) dies with empty graveyard ->
  -- ALREADY in graveyard when Soulshift 3 goes on stack -> targets ITSELF and returns itself to hand!
  let gSelf0 := addPermanent ssMain ssSelfTargetSpirit ⟨0⟩ ⟨0⟩
  let selfId := (namedPermanent gSelf0 "Self-Shifting Spirit Test").id
  let gSelf1 := ssKillToGraveyard gSelf0 selfId
  let selfGyId := (namedGraveyardCard gSelf1 ⟨0⟩ "Self-Shifting Spirit Test").id
  let gSelfDone := ssResolveOptional (ssChooseTargetCard gSelf1 selfGyId) true
  let selfTargetOk :=
    ssHandHas gSelfDone ⟨0⟩ "Self-Shifting Spirit Test" &&
    !ssGyHas gSelfDone ⟨0⟩ "Self-Shifting Spirit Test"
  -- (ii) Elder Pine Test (Spirit, MV 4, Soulshift 3) dies with empty graveyard -> MV 4 > 3 -> CANNOT target itself!
  let gNoSelf0 := addPermanent ssMain ssBigSpiritSoulshift3 ⟨0⟩ ⟨0⟩
  let gNoSelf1 := ssKillToGraveyard gNoSelf0 (namedPermanent gNoSelf0 "Elder Pine Test").id
  let noSelfHighMvOk := gNoSelf1.stack.isEmpty && gNoSelf1.pending == .none
  -- (iii) Simultaneous death: Spirit MV 2 and Elder Pine (MV 4, Soulshift 3) die together ->
  -- Spirit MV 2 is ALREADY in graveyard when Soulshift 3 chooses targets -> CAN target it!
  let gSim0 := addPermanent (addPermanent ssMain ssSpiritMv2 ⟨0⟩ ⟨0⟩) ssBigSpiritSoulshift3 ⟨0⟩ ⟨0⟩
  let simSpId := (namedPermanent gSim0 "Petalmane Baku Test").id
  let simElderId := (namedPermanent gSim0 "Elder Pine Test").id
  let gSim1 := (gSim0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! simSpId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! simElderId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let simSpGyId := (namedGraveyardCard gSim1 ⟨0⟩ "Petalmane Baku Test").id
  let gSimDone := ssResolveOptional (ssChooseTargetCard gSim1 simSpGyId) true
  let simultaneousOtherSpiritOk := ssHandHas gSimDone ⟨0⟩ "Petalmane Baku Test"
  -- (iv) Simultaneous death of Soulshift-granting lord and buffed creature -> CR 603.10a look-back still triggers!
  let gLord0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssStaticLord ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let lordId := (namedPermanent gLord0 "Spirit Shrine Test").id
  let bearId := (namedPermanent gLord0 "Vanilla Bear Test").id
  let lordSpGyId := (namedGraveyardCard gLord0 ⟨0⟩ "Petalmane Baku Test").id
  let gLord1 := (gLord0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! lordId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! bearId) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let gLordDone := ssResolveOptional (ssChooseTargetCard gLord1 lordSpGyId) true
  let simultaneousLordOk := ssHandHas gLordDone ⟨0⟩ "Petalmane Baku Test"
  -- (v) Simultaneous death across both players (CR 603.3b APNAP order):
  -- P0 (active) and P1 (nonactive) each control a Soulshift 2 creature with a Spirit in their own graveyard.
  -- P0 puts trigger on bottom of stack first, P1 puts trigger on top (resolves first)!
  let gAp0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨1⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩) ssBigSpiritSoulshift3 ⟨1⟩ ⟨1⟩
  let p0Perm := (namedPermanent gAp0 "Thief of Hope Test").id
  let p1Perm := (namedPermanent gAp0 "Elder Pine Test").id
  let p0GySp := (namedGraveyardCard gAp0 ⟨0⟩ "Lantern Kami Test").id
  let p1GySp := (namedGraveyardCard gAp0 ⟨1⟩ "Petalmane Baku Test").id
  let gAp1 := (gAp0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    let g := g.destroyPermanent (g.object! p0Perm) (cause := some (.oneShotEffect none none (some ⟨0⟩)))
    g.destroyPermanent (g.object! p1Perm) (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let gAp2 := ssChooseTargetCard (ssChooseTargetCard gAp1 p0GySp) p1GySp
  let apnapOrderOk :=
    gAp2.stack.size == 2 &&
    gAp2.stack[0]!.controller == ⟨0⟩ &&
    gAp2.stack[1]!.controller == ⟨1⟩
  -- Resolve top (P1) first: P1 gets Petalmane Baku while P0's trigger is still on stack
  let gApMid := ssResolveTopToPrompt gAp2
  let gApAfterP1 :=
    match gApMid.pending with
    | .resolutionChoice p _ => mustApply gApMid p .accept
    | _ => gApMid
  let p1FirstOk :=
    ssHandHas gApAfterP1 ⟨1⟩ "Petalmane Baku Test" &&
    !ssHandHas gApAfterP1 ⟨0⟩ "Lantern Kami Test" &&
    gApAfterP1.stack.size == 1
  let gApDone := ssResolveOptional gApAfterP1 true
  let bothResolvedOk :=
    ssHandHas gApDone ⟨1⟩ "Petalmane Baku Test" &&
    ssHandHas gApDone ⟨0⟩ "Lantern Kami Test"
  selfTargetOk && noSelfHighMvOk && simultaneousOtherSpiritOk && simultaneousLordOk &&
    apnapOrderOk && p1FirstOk && bothResolvedOk

/-! ### 3. Non-Trigger Guards, Noncreature/Token/Stolen Permanents & Mid-Stack Edge Cases -/

-- 3a. Non-graveyard leaves (exile, bounce, tuck, finality counter, Rest in Peace),
-- non-battlefield graveyard moves (discard, mill, countered spell), and phasing out (CR 702.26d)!
#guard
  let gBase := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let baseId := (namedPermanent gBase "Thief of Hope Test").id
  -- Exile from battlefield -> no trigger
  let gEx := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move baseId .exile none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let exileOk := gEx.stack.isEmpty && gEx.pending == .none
  -- Bounce to hand -> no trigger
  let gBnc := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move baseId (.hand ⟨0⟩) none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let bounceOk := gBnc.stack.isEmpty && gBnc.pending == .none
  -- Tuck to library -> no trigger
  let gTuck := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move baseId (.library ⟨0⟩) none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let tuckOk := gTuck.stack.isEmpty && gTuck.pending == .none
  -- Finality counter -> exiled instead of graveyard -> no trigger
  let gFin0 := gBase.addCounters (gBase.object! baseId) .finality 1
  let gFin1 := ssKillToGraveyard gFin0 baseId
  let finalityOk := gFin1.stack.isEmpty && gFin1.pending == .none
  -- Rest in Peace -> exiled instead of graveyard -> no trigger
  let gRip0 := addPermanent gBase ssRestInPeace ⟨0⟩ ⟨0⟩
  let gRip1 := ssKillToGraveyard gRip0 baseId
  let ripOk := gRip1.stack.isEmpty && gRip1.pending == .none
  -- Phasing out (CR 702.26d) -> no trigger
  let gPh := (gBase.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.phaseOut (g.object! baseId)).receivePriority ⟨0⟩
  let phaseOutOk := gPh.stack.isEmpty && gPh.pending == .none
  -- Discard from hand -> no trigger
  let gDisc0 := addToHand (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩
  let discId := (handCardNamed gDisc0 ⟨0⟩ "Thief of Hope Test").id
  let gDisc1 := (gDisc0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    (g.move discId (.graveyard ⟨0⟩) none (cause := some (.oneShotEffect none none (some ⟨0⟩)))).1).receivePriority ⟨0⟩
  let discardOk := gDisc1.stack.isEmpty && gDisc1.pending == .none
  -- Mill from library -> no trigger
  let gMill0 := addToLibraryTop (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩
  let gMill1 := (gMill0.withBatchCore (cause := some (.oneShotEffect none none (some ⟨0⟩))) fun g =>
    g.mill ⟨0⟩ 1 (cause := some (.oneShotEffect none none (some ⟨0⟩)))).receivePriority ⟨0⟩
  let millOk := gMill1.stack.isEmpty && gMill1.pending == .none
  -- Countered on stack -> no trigger
  let gCtr0 := addToHand (addToHand (ssEveryColor (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 4) ⟨1⟩ 4)
    ssThiefOfHope ⟨0⟩) ssCounterspell ⟨1⟩
  let cThief := (handCardNamed gCtr0 ⟨0⟩ "Thief of Hope Test").id
  let cSpell := (handCardNamed gCtr0 ⟨1⟩ "Counterspell Test").id
  let gCtr1 := mustApply (mustApply (mustApply gCtr0 ⟨0⟩ (.cast cThief)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let cThiefStackId := gCtr1.stack[0]!.objectId
  let gCtr2 := mustApply (proposeTargeted gCtr1 ⟨1⟩ cSpell (.card cThiefStackId)) ⟨1⟩ .pay
  let gCtr3 := ssResolveTopToPrompt gCtr2
  let counteredOk := gCtr3.stack.isEmpty && gCtr3.pending == .none
  exileOk && bounceOk && tuckOk && finalityOk && ripOk && phaseOutOk &&
    discardOk && millOk && counteredOk

-- 3b. Noncreature permanent (`"this permanent"`), Token permanent with Soulshift (CR 603.6c / 704.5d),
-- and Stolen permanent controlled by opponent (CR 400.3 / 603.3a / 603.10a / 109.5)!
#guard
  -- (i) Noncreature Artifact with Soulshift 3 dies -> triggers and returns Spirit MV 3!
  let gArt0 := addPermanent (addToGraveyard ssMain ssSpiritMv3 ⟨0⟩) ssNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let artSpId := (namedGraveyardCard gArt0 ⟨0⟩ "Baku Elder Test").id
  let gArtDone := ssKillAndResolve gArt0 (namedPermanent gArt0 "Shrine Lantern Test").id artSpId true
  let noncreatureOk := ssHandHas gArtDone ⟨0⟩ "Baku Elder Test"
  -- (ii) Token permanent with Soulshift 2 dies -> triggers (CR 603.6c / 603.10a), token ceases
  -- to exist in SBA (CR 704.5d), trigger returns Spirit card from graveyard (cannot target token)!
  let gTok0 := addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ⟨0⟩ 4) ssTokenMaker ⟨0⟩
  let tokSpId := (namedGraveyardCard gTok0 ⟨0⟩ "Petalmane Baku Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast (handCardNamed gTok0 ⟨0⟩ "Kami Summoning Test").id)) ⟨0⟩ .pay) 20
  let ssTokId := (gTok1.battlefield.find? fun o => o.printed.isToken && gTok1.hasSubtype o .spirit).get!.id
  let gTokTrig := ssKillToGraveyard gTok1 ssTokId
  let gTokDone := ssResolveOptional (ssChooseTargetCard gTokTrig tokSpId) true
  let tokenSoulshiftOk :=
    !(ssLegalTargetIds gTokTrig).contains ssTokId &&
    ssHandHas gTokDone ⟨0⟩ "Petalmane Baku Test"
  -- (iii) Stolen permanent (owner P0, controller P1): Self-Shifting Spirit Test (MV 2, Soulshift 3)
  -- dies under P1's control -> goes to P0's graveyard (CR 400.3), P1 controls trigger (CR 603.3a / 603.10a),
  -- targets Spirit in P1's graveyard (NOT P0's graveyard and NOT itself in P0's graveyard!)!
  let gStolen0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssSpiritMv2 ⟨1⟩)
    ssSelfTargetSpirit ⟨0⟩ ⟨1⟩
  let p0SpId := (namedGraveyardCard gStolen0 ⟨0⟩ "Lantern Kami Test").id
  let p1SpId := (namedGraveyardCard gStolen0 ⟨1⟩ "Petalmane Baku Test").id
  let gStolenTrig := ssKillToGraveyard gStolen0 (namedPermanent gStolen0 "Self-Shifting Spirit Test").id
  let gStolenDone := ssResolveOptional (ssChooseTargetCard gStolenTrig p1SpId) true
  let stolenTargetsCtrlGyOk :=
    !(ssLegalTargetIds gStolenTrig).contains p0SpId &&
    ssGyHas gStolenDone ⟨0⟩ "Self-Shifting Spirit Test" &&
    ssGyHas gStolenDone ⟨0⟩ "Lantern Kami Test" &&
    ssHandHas gStolenDone ⟨1⟩ "Petalmane Baku Test" &&
    !ssHandHas gStolenDone ⟨0⟩ "Lantern Kami Test"
  -- Stolen permanent dies when P1 has NO Spirits in P1's graveyard (even though P0 has Spirits!) -> CR 603.3d removed!
  let gStolenEmpty0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssSelfTargetSpirit ⟨0⟩ ⟨1⟩
  let gStolenEmpty1 := ssKillToGraveyard gStolenEmpty0 (namedPermanent gStolenEmpty0 "Self-Shifting Spirit Test").id
  let stolenEmptyCtrlGyOk := gStolenEmpty1.stack.isEmpty && gStolenEmpty1.pending == .none
  noncreatureOk && tokenSoulshiftOk && stolenTargetsCtrlGyOk && stolenEmptyCtrlGyOk

-- 3c. Mid-stack edge cases: target exiled in response (CR 608.2b fizzle without `"you may"` prompt),
-- CR 400.7 target leaves graveyard and returns to graveyard as a new object (still fizzles!),
-- *Stifle* countering Soulshift, and *Grafdigger's Cage* NOT stopping Soulshift!
#guard
  -- (i) Target exiled in response -> trigger fizzles (CR 608.2b) with NO `"you may"` prompt!
  let gEx0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ssExileGyCard ⟨1⟩
  let exSpId := (namedGraveyardCard gEx0 ⟨0⟩ "Petalmane Baku Test").id
  let purgeId := (handCardNamed gEx0 ⟨1⟩ "Soul Purge Test").id
  let gEx1 := ssChooseTargetCard (ssKillToGraveyard gEx0 (namedPermanent gEx0 "Thief of Hope Test").id) exSpId
  let gEx2 := mustApply gEx1 ⟨0⟩ .pass
  let gEx3 := mustApply (proposeTargeted gEx2 ⟨1⟩ purgeId (.card exSpId)) ⟨1⟩ .pay
  let gExAfterPurge := ssResolveTopToPrompt gEx3 -- Soul Purge resolves, exiling Petalmane Baku
  let gExDone := ssResolveTopToPrompt gExAfterPurge -- Soulshift fizzles with no prompt!
  let exileResponseFizzleOk :=
    gExDone.stack.isEmpty && gExDone.pending == .none &&
    !ssHandHas gExDone ⟨0⟩ "Petalmane Baku Test" &&
    !ssGyHas gExDone ⟨0⟩ "Petalmane Baku Test"
  -- (ii) CR 400.7: target moves from graveyard to hand and back to graveyard in response ->
  -- new object ID -> original Soulshift trigger STILL fizzles (CR 608.2b)!
  let g400_0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let sp400Id := (namedGraveyardCard g400_0 ⟨0⟩ "Petalmane Baku Test").id
  let g400_1 := ssChooseTargetCard (ssKillToGraveyard g400_0 (namedPermanent g400_0 "Thief of Hope Test").id) sp400Id
  let (g400_2, handNewId) := g400_1.move sp400Id (.hand ⟨0⟩) none
  let (g400_3, gyNewId) := g400_2.move handNewId (.graveyard ⟨0⟩) none
  let g400_Done := ssResolveTopToPrompt g400_3
  let cr4007FizzleOk :=
    gyNewId != sp400Id &&
    g400_Done.stack.isEmpty && g400_Done.pending == .none &&
    ssGyHas g400_Done ⟨0⟩ "Petalmane Baku Test" &&
    !ssHandHas g400_Done ⟨0⟩ "Petalmane Baku Test"
  -- (iii) Stifle counters Soulshift trigger -> Spirit stays in graveyard!
  let gSt0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ssStifle ⟨1⟩
  let stSpId := (namedGraveyardCard gSt0 ⟨0⟩ "Petalmane Baku Test").id
  let stifleId := (handCardNamed gSt0 ⟨1⟩ "Stifle Test").id
  let gSt1 := ssChooseTargetCard (ssKillToGraveyard gSt0 (namedPermanent gSt0 "Thief of Hope Test").id) stSpId
  let trigObjId := gSt1.stack[0]!.objectId
  let gSt2 := mustApply gSt1 ⟨0⟩ .pass
  let gSt3 := mustApply (proposeTargeted gSt2 ⟨1⟩ stifleId (.card trigObjId)) ⟨1⟩ .pay
  let gStDone := Idle.settle gSt3 20
  let stifleOk := ssGyHas gStDone ⟨0⟩ "Petalmane Baku Test" && !ssHandHas gStDone ⟨0⟩ "Petalmane Baku Test"
  -- (iv) Non-hand cast lock (Drannith Magistrate) does NOT stop Soulshift (returning to hand is not casting)!
  let gLock0 := addPermanent (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssDrannithLock ⟨1⟩ ⟨1⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let lockSpId := (namedGraveyardCard gLock0 ⟨0⟩ "Petalmane Baku Test").id
  let gLockDone := ssKillAndResolve gLock0 (namedPermanent gLock0 "Thief of Hope Test").id lockSpId true
  let lockAllowsOk := ssHandHas gLockDone ⟨0⟩ "Petalmane Baku Test"
  exileResponseFizzleOk && cr4007FizzleOk && stifleOk && lockAllowsOk

/-! ### 4. CR 702.46b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Soulshift 4, soulshift 4` (Forked-Branch Garami):
  -- triggers TWICE; targeting two distinct Spirits returns BOTH to hand!
  let gDup0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssSpiritMv4 ⟨0⟩)
    ssForkedBranchGarami ⟨0⟩ ⟨0⟩
  let dId2 := (namedGraveyardCard gDup0 ⟨0⟩ "Petalmane Baku Test").id
  let dId4 := (namedGraveyardCard gDup0 ⟨0⟩ "Great Kami Test").id
  let gDup1 := ssKillToGraveyard gDup0 (namedPermanent gDup0 "Forked-Branch Garami Test").id
  -- Order waiting triggers (if prompted) and choose two distinct targets
  let gDup2 :=
    match gDup1.pending with
    | .chooseTriggerToStack _ => applyIdle gDup1
    | _ => gDup1
  let gDup3 := ssChooseTargetCard gDup2 dId2
  let gDup4 :=
    match gDup3.pending with
    | .chooseTriggerToStack _ => applyIdle gDup3
    | _ => gDup3
  let gDup5 := ssChooseTargetCard gDup4 dId4
  let dupTwoOnStack := gDup5.stack.size == 2
  let gDupAfter1 :=
    match (ssResolveTopToPrompt gDup5).pending with
    | .resolutionChoice p _ => mustApply (ssResolveTopToPrompt gDup5) p .accept
    | _ => ssResolveTopToPrompt gDup5
  let gDupDone := ssResolveOptional gDupAfter1 true
  let dupBothReturnedOk :=
    dupTwoOnStack &&
    ssHandHas gDupDone ⟨0⟩ "Petalmane Baku Test" &&
    ssHandHas gDupDone ⟨0⟩ "Great Kami Test"
  -- (ii) Both instances target the SAME Spirit card: first resolves and returns it,
  -- second fizzles (CR 608.2b) without prompting!
  let gSame0 := addPermanent (addToGraveyard ssMain ssSpiritMv4 ⟨0⟩) ssForkedBranchGarami ⟨0⟩ ⟨0⟩
  let sameSpId := (namedGraveyardCard gSame0 ⟨0⟩ "Great Kami Test").id
  let gSame1 := ssKillToGraveyard gSame0 (namedPermanent gSame0 "Forked-Branch Garami Test").id
  let gSame2 :=
    match gSame1.pending with
    | .chooseTriggerToStack _ => applyIdle gSame1
    | _ => gSame1
  let gSame3 := ssChooseTargetCard gSame2 sameSpId
  let gSame4 :=
    match gSame3.pending with
    | .chooseTriggerToStack _ => applyIdle gSame3
    | _ => gSame3
  let gSame5 := ssChooseTargetCard gSame4 sameSpId
  let gSameMid := ssResolveTopToPrompt gSame5
  let gSameAfter1 :=
    match gSameMid.pending with
    | .resolutionChoice p _ => mustApply gSameMid p .accept
    | _ => gSameMid
  let gSameDone := ssResolveTopToPrompt gSameAfter1 -- second trigger fizzles cleanly!
  let sameTargetSecondFizzlesOk :=
    gSame5.stack.size == 2 &&
    gSameDone.stack.isEmpty && gSameDone.pending == .none &&
    ssHandCount gSameDone ⟨0⟩ "Great Kami Test" == 1
  -- (iii) Stifle counters one of the two Soulshift 4 triggers while the other still resolves!
  let gStif0 := addToHand (ssEveryColor gDup5 ⟨1⟩ 4) ssStifle ⟨1⟩
  let stifleCardId := (handCardNamed gStif0 ⟨1⟩ "Stifle Test").id
  let topTrigId := gStif0.stack[1]!.objectId
  let gStif1 := mustApply gStif0 ⟨0⟩ .pass
  let gStif2 := mustApply (proposeTargeted gStif1 ⟨1⟩ stifleCardId (.card topTrigId)) ⟨1⟩ .pay
  let gStifAfterCounter := ssResolveTopToPrompt gStif2 -- Stifle counters top trigger
  let gStifDone := ssResolveOptional gStifAfterCounter true -- bottom trigger still resolves!
  let stifleOneOk :=
    ssHandHas gStifDone ⟨0⟩ "Petalmane Baku Test" &&
    ssGyHas gStifDone ⟨0⟩ "Great Kami Test"
  -- (iv) Mixed `Soulshift 1, soulshift 3` with ONLY an MV-3 Spirit in graveyard:
  -- Soulshift 1 has no legal target (CR 603.3d removed); Soulshift 3 stacks and returns it!
  let gMix0 := addPermanent (addToGraveyard ssMain ssSpiritMv3 ⟨0⟩) ssMixedSoulshift ⟨0⟩ ⟨0⟩
  let mixSpId := (namedGraveyardCard gMix0 ⟨0⟩ "Baku Elder Test").id
  let gMix1 := ssKillToGraveyard gMix0 (namedPermanent gMix0 "Twin-Tier Kami Test").id
  let gMix2 :=
    match gMix1.pending with
    | .chooseTriggerToStack _ => applyIdle gMix1
    | _ => gMix1
  let gMix3 := ssChooseTargetCard gMix2 mixSpId
  let gMixDone := ssResolveOptional gMix3 true
  let mixedPartialLegalOk :=
    gMix3.stack.size == 1 &&
    ssHandHas gMixDone ⟨0⟩ "Baku Elder Test"
  -- (v) Temporary `"Creatures you control gain soulshift 2 until end of turn."` (CR 611.2c locking
  -- + cumulative with printed Soulshift 2 + cleanup expiry CR 514.2)!
  let gTmp0 := addToHand (ssEveryColor (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ssTempGrant ⟨0⟩
  let tmpSp1 := (namedGraveyardCard gTmp0 ⟨0⟩ "Lantern Kami Test").id
  let tmpSp2 := (namedGraveyardCard gTmp0 ⟨0⟩ "Petalmane Baku Test").id
  let tmpSpellId := (handCardNamed gTmp0 ⟨0⟩ "Spirit Guide Chant Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSpellId)) ⟨0⟩ .pay) 20
  -- Creature entering AFTER Spirit Guide Chant resolved does NOT get Soulshift 2 (CR 611.2c)
  let gTmpLate := addPermanent gTmp1 ssVanilla22 ⟨0⟩ ⟨0⟩
  let gLateDead := ssKillToGraveyard gTmpLate (namedPermanent gTmpLate "Vanilla Bear Test").id
  let lockedNoLateGrantOk := gLateDead.stack.isEmpty && gLateDead.pending == .none
  -- Thief of Hope (printed Soulshift 2 + granted Soulshift 2) triggers TWICE!
  let gTmpTrig := ssKillToGraveyard gTmp1 (namedPermanent gTmp1 "Thief of Hope Test").id
  let gTmpT1 :=
    match gTmpTrig.pending with
    | .chooseTriggerToStack _ => applyIdle gTmpTrig
    | _ => gTmpTrig
  let gTmpT2 := ssChooseTargetCard gTmpT1 tmpSp1
  let gTmpT3 :=
    match gTmpT2.pending with
    | .chooseTriggerToStack _ => applyIdle gTmpT2
    | _ => gTmpT2
  let gTmpT4 := ssChooseTargetCard gTmpT3 tmpSp2
  let gTmpMid := ssResolveTopToPrompt gTmpT4
  let gTmpA1 :=
    match gTmpMid.pending with
    | .resolutionChoice p _ => mustApply gTmpMid p .accept
    | _ => gTmpMid
  let gTmpDone := ssResolveOptional gTmpA1 true
  let tempCumulativeOk :=
    gTmpT4.stack.size == 2 &&
    ssHandHas gTmpDone ⟨0⟩ "Lantern Kami Test" &&
    ssHandHas gTmpDone ⟨0⟩ "Petalmane Baku Test"
  -- On next turn after cleanup (CR 514.2), temporary Soulshift grant has expired (only printed 1 trigger)!
  let gExp0 := addToHand (ssEveryColor (addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) ssTempGrant ⟨0⟩
  let gExp1 := Idle.settle (mustApply (mustApply gExp0 ⟨0⟩ (.cast (handCardNamed gExp0 ⟨0⟩ "Spirit Guide Chant Test").id)) ⟨0⟩ .pay) 20
  let gExpNext := ssNextMainOf gExp1 ⟨1⟩
  let gExpDead := ssKillToGraveyard gExpNext (namedPermanent gExpNext "Vanilla Bear Test").id
  let cleanupExpiryOk := gExpDead.stack.isEmpty && gExpDead.pending == .none
  dupBothReturnedOk && sameTargetSecondFizzlesOk && stifleOneOk && mixedPartialLegalOk &&
    lockedNoLateGrantOk && tempCumulativeOk && cleanupExpiryOk

/-! ### 5. CR 613 Layers 1a, 3, and 6 & Face-Down Morph Masking (CR 708.2a / 708.8 / 708.9) -/

-- 5a. Layer 1a Copies (CR 707.2) & Layer 3 Text-Change Immunity (CR 612.1 / 612.2 / 207.2a / 702.1)
#guard
  -- (i) Clone entering as a copy of Thief of Hope (Soulshift 2) gains Soulshift 2 and triggers on death;
  -- a Layer 6 granted Soulshift 2 on Vanilla Bear is NOT copiable (CR 707.2), so Clone copying it does NOT trigger;
  -- and Vanilla Bear becoming a Layer 1a copy of Self-Shifting Spirit (MV 2, Soulshift 3) triggers Soulshift 3 on death
  -- while reverting to Bear (not Spirit) in the graveyard so it cannot target itself!
  let gCp0 := addPermanent (addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 6)
    ssClone ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let origId := (namedPermanent gCp0 "Thief of Hope Test").id
  let cpSpId := (namedGraveyardCard gCp0 ⟨0⟩ "Lantern Kami Test").id
  let cloneCardId := (handCardNamed gCp0 ⟨0⟩ "Clone Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEntered : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEntered.battlefield.find? fun o => o.id != origId && gCpEntered.name o == "Thief of Hope Test"
  let copyGainsOk :=
    match clonePerm? with
    | some cl =>
      ssHandHas (ssKillAndResolve gCpEntered cl.id cpSpId true) ⟨0⟩ "Lantern Kami Test"
    | none => false
  -- Clone copying Vanilla Bear with a non-copiable Layer 6 Soulshift 2 grant does NOT get Soulshift (CR 707.2)
  let gNc0 := addPermanent (addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 6)
    ssClone ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let ncBearId := (namedPermanent gNc0 "Vanilla Bear Test").id
  let gNc1 := gNc0.createEffect
    (.layered (.objects #[ncBearId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let ncClCard := (handCardNamed gNc1 ⟨0⟩ "Clone Test").id
  let gNcPrompt := mustApply (mustApply (mustApply (mustApply gNc1 ⟨0⟩ (.cast ncClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gNcEnt : Game :=
    match gNcPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some ncBearId) with
      | some cid => Idle.settle (mustApply gNcPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gNcPrompt 20
    | _ => Idle.settle gNcPrompt 20
  let ncClone? := gNcEnt.battlefield.find? fun o => o.id != ncBearId && gNcEnt.name o == "Vanilla Bear Test"
  let nonCopiableL6Ok :=
    match ncClone? with
    | some cl => (ssKillToGraveyard gNcEnt cl.id).stack.isEmpty
    | none => false
  -- Layer 1a copy effect on Vanilla Bear copying Self-Shifting Spirit (MV 2, Soulshift 3):
  -- triggers Soulshift 3 on death, reverts to Bear (not Spirit) in graveyard -> cannot target itself, CAN target Lantern Kami!
  let gL1a0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let l1aBearId := (namedPermanent gL1a0 "Vanilla Bear Test").id
  let l1aSpId := (namedGraveyardCard gL1a0 ⟨0⟩ "Lantern Kami Test").id
  let gL1a1 := gL1a0.createEffect (.layered (.objects #[l1aBearId]) (.copy ssSelfTargetSpirit) .untilEndOfTurn)
  let gL1aTrig := ssKillToGraveyard gL1a1 l1aBearId
  let l1aBearGyId := (namedGraveyardCard gL1aTrig ⟨0⟩ "Vanilla Bear Test").id
  let l1aCopyRevertsInGyOk :=
    !(ssLegalTargetIds gL1aTrig).contains l1aBearGyId &&
    ssHandHas (ssResolveOptional (ssChooseTargetCard gL1aTrig l1aSpId) true) ⟨0⟩ "Lantern Kami Test"
  -- (ii) Thief of Hope copied over as Vanilla Bear loses Soulshift 2 and does NOT trigger!
  let gOver0 := addPermanent (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let overId := (namedPermanent gOver0 "Thief of Hope Test").id
  let gOver1 := gOver0.createEffect (.layered (.objects #[overId]) (.copy ssVanilla22) .untilEndOfTurn)
  let gOverDead := ssKillToGraveyard gOver1 overId
  let copyOverLosesOk := gOverDead.stack.isEmpty && gOverDead.pending == .none
  -- (iii) Layer 3 Text-Change immunity (CR 612.1 / 612.2 / 207.2a / 702.1):
  -- Replacing `Spirit → Goblin` on Thief of Hope changes its battlefield subtype to Goblin,
  -- but does NOT alter `Soulshift 2` — on death it STILL targets Spirit (NOT Goblin)!
  let gTc0 := addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ssNonSpiritGoblinMv1 ⟨0⟩)
    ssThiefOfHope ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Thief of Hope Test").id
  let tcSpId := (namedGraveyardCard gTc0 ⟨0⟩ "Lantern Kami Test").id
  let tcGobId := (namedGraveyardCard gTc0 ⟨0⟩ "Tiny Goblin Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .spirit .goblin)) .untilEndOfTurn)
  let tcTypeChangedOnBf :=
    gTc1.hasSubtype (gTc1.object! tcId) .goblin &&
    !gTc1.hasSubtype (gTc1.object! tcId) .spirit
  let gTcTrig := ssKillToGraveyard gTc1 tcId
  let gTcDone := ssResolveOptional (ssChooseTargetCard gTcTrig tcSpId) true
  let textChangeImmuneOk :=
    tcTypeChangedOnBf &&
    !(ssLegalTargetIds gTcTrig).contains tcGobId &&
    ssHandHas gTcDone ⟨0⟩ "Lantern Kami Test" &&
    ssGyHas gTcDone ⟨0⟩ "Tiny Goblin Test"
  copyGainsOk && nonCopiableL6Ok && l1aCopyRevertsInGyOk && copyOverLosesOk && textChangeImmuneOk

-- 5b. Layer 6 Grants: Equipment, Aura, Emblem, `Max speed —` (incl. CR 702.178b non-battlefield guard),
-- `Solved —`, `∞ —`, and `Backup 1`!
#guard
  -- Equipment
  let gEq0 := addPermanent (addPermanent (ssEveryColor (addToGraveyard ssMain ssSpiritMv3 ⟨0⟩) ⟨0⟩ 4)
    ssVanilla22 ⟨0⟩ ⟨0⟩) ssEquipment ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Test").id
  let eqId := (namedPermanent gEq0 "Kami Talisman Test").id
  let eqSpId := (namedGraveyardCard gEq0 ⟨0⟩ "Baku Elder Test").id
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply gEq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqBearId))) ⟨0⟩ .pay) 20
  let equipGrantOk := ssHandHas (ssKillAndResolve gEq1 eqBearId eqSpId true) ⟨0⟩ "Baku Elder Test"
  -- Aura
  let gAu0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Test"
  let auSpId := (namedGraveyardCard gAu0 ⟨0⟩ "Petalmane Baku Test").id
  let gAu1 := addAttachedAura gAu0 ssAura auBear ⟨0⟩ ⟨0⟩
  let auraGrantOk := ssHandHas (ssKillAndResolve gAu1 auBear.id auSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- Emblem
  let emblemDef : CardDef := {
    name := "Soulshift Emblem"
    types := #[]
    staticAbilities := ssStaticLord.staticAbilities
  }
  let gEmb0 := (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ emblemDef
  let embBearId := (namedPermanent gEmb0 "Vanilla Bear Test").id
  let embSpId := (namedGraveyardCard gEmb0 ⟨0⟩ "Petalmane Baku Test").id
  let emblemGrantOk := ssHandHas (ssKillAndResolve gEmb0 embBearId embSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- Max speed — (including CR 702.178b non-battlefield guard: hand/graveyard card does NOT gain Soulshift!)
  let gMs0 := addToHand (addToGraveyard (addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩)
    ssMaxSpeedCard ⟨0⟩ ⟨0⟩) ssMaxSpeedCard ⟨0⟩) ssMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Kami Test").id
  let msSpId := (namedGraveyardCard gMs0 ⟨0⟩ "Petalmane Baku Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let msHandObj := handCardNamed gMs4 ⟨0⟩ "Speed Kami Test"
  let msGyObj := namedGraveyardCard gMs4 ⟨0⟩ "Speed Kami Test"
  let maxSpeedOk :=
    (ssKillToGraveyard gMs3 msId).stack.isEmpty &&
    ssHandHas (ssKillAndResolve gMs4 msId msSpId true) ⟨0⟩ "Petalmane Baku Test" &&
    !(gMs4.effectiveKeywords msHandObj).contains (.counted .soulshift 2) &&
    !(gMs4.effectiveKeywords msGyObj).contains (.counted .soulshift 2)
  -- Solved —
  let gSol0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssSolvedCase ⟨0⟩ ⟨0⟩
  let solId := (namedPermanent gSol0 "Case of the Shifting Kami Test").id
  let solSpId := (namedGraveyardCard gSol0 ⟨0⟩ "Petalmane Baku Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solId)
  let solvedOk :=
    (ssKillToGraveyard gSol0 solId).stack.isEmpty &&
    ssHandHas (ssKillAndResolve gSol1 solId solSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- ∞ — (Infinity / Harnessed)
  let gInf0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Kami Test").id
  let infSpId := (namedGraveyardCard gInf0 ⟨0⟩ "Petalmane Baku Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (ssKillToGraveyard gInf0 infId).stack.isEmpty &&
    ssHandHas (ssKillAndResolve gInf1 infId infSpId true) ⟨0⟩ "Petalmane Baku Test"
  -- Backup 1
  let gBk0 := addPermanent (addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ⟨0⟩ 6)
    ssBackupCard ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Test").id
  let bkSpId := (namedGraveyardCard gBk0 ⟨0⟩ "Petalmane Baku Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Kami Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let backupOk := ssHandHas (ssKillAndResolve gBkResolved bkBearId bkSpId true) ⟨0⟩ "Petalmane Baku Test"
  equipGrantOk && auraGrantOk && emblemGrantOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), `"with"`/`"without soulshift"` predicates, and Morph (CR 708.2a / 708.8 / 708.9)!
#guard
  let gRem0 := addPermanent (ssEveryColor (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ⟨0⟩ 6) ssMixedSoulshift ⟨0⟩ ⟨0⟩
  let remId := (namedPermanent gRem0 "Twin-Tier Kami Test").id
  let rId2 := (namedGraveyardCard gRem0 ⟨0⟩ "Petalmane Baku Test").id
  -- `loseAllAbilities` before death suppresses both Soulshift instances!
  let gLoseAll := gRem0.createEffect (.layered (.objects #[remId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllOk := (ssKillToGraveyard gLoseAll remId).stack.isEmpty
  -- Selective `loseKeywords` removes Soulshift 2 while preserving Soulshift 1 on a `Soulshift 1 + Soulshift 2` creature!
  let ss12 : CardDef := fromOracle ["Dual12 Test", "{3}{W}", "Creature — Spirit", "2/2", "Soulshift 1", "Soulshift 2"]
  let gSel0 := addToHand (addPermanent (ssEveryColor (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ⟨0⟩ 6) ss12 ⟨0⟩ ⟨0⟩)
    ssLoseSoulshift2 ⟨0⟩
  let selId := (namedPermanent gSel0 "Dual12 Test").id
  let selSpell := (handCardNamed gSel0 ⟨0⟩ "Sever Soulshift Test").id
  let gSel1 := Idle.settle (mustApply (proposeTargeted gSel0 ⟨0⟩ selSpell (.permanent selId)) ⟨0⟩ .pay) 20
  -- With only MV 2 Spirit in graveyard: Soulshift 2 was removed and Soulshift 1 can't target MV 2 -> no trigger!
  let gSel2Miss := ssKillToGraveyard gSel1 selId
  -- With MV 1 Spirit in graveyard: remaining Soulshift 1 DOES trigger and returns MV 1 Spirit!
  let gSelWith1 := addToGraveyard gSel1 ssSpiritMv1 ⟨0⟩
  let selSp1 := (namedGraveyardCard gSelWith1 ⟨0⟩ "Lantern Kami Test").id
  let selectiveLoseOk :=
    gSel2Miss.stack.isEmpty &&
    ssHandHas (ssKillAndResolve gSelWith1 selId selSp1 true) ⟨0⟩ "Lantern Kami Test"
  -- Timestamp ordering (CR 613.7a): lose-all THEN grant -> triggers; grant THEN lose-all -> does not!
  let gTsA := gLoseAll.createEffect
    (.layered (.objects #[remId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := ssHandHas (ssKillAndResolve gTsA remId rId2 true) ⟨0⟩ "Petalmane Baku Test"
  let gTsB0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let tsBId := (namedPermanent gTsB0 "Vanilla Bear Test").id
  let gTsB1 := gTsB0.createEffect
    (.layered (.objects #[tsBId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let gTsB2 := gTsB1.createEffect (.layered (.objects #[tsBId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (ssKillToGraveyard gTsB2 tsBId).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Soulshift 1 (printed & later-granted), keeps Soulshift 3!
  let gCh0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv3 ⟨0⟩) ssMixedSoulshift ⟨0⟩ ⟨0⟩) ssCantHaveSoulshift1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Twin-Tier Kami Test").id
  let chSp3 := (namedGraveyardCard gCh0 ⟨0⟩ "Baku Elder Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .soulshift 1] } .none) .untilEndOfTurn)
  let gChTrig := ssKillToGraveyard gCh1 chId
  let gChStacked := ssChooseTargetCard gChTrig chSp3
  let cantHaveOk :=
    gChStacked.stack.size == 1 &&
    ssHandHas (ssResolveOptional gChStacked true) ⟨0⟩ "Baku Elder Test"
  -- CR 613.8 Layer 6 dependency: `"Creatures with soulshift have lifelink."` + `"Creatures you control have soulshift 2."`
  let gDepA := addPermanent (addPermanent (addPermanent ssMain ssPredicateDepLifelink ⟨0⟩ ⟨0⟩)
    ssStaticLord ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent ssMain ssStaticLord ⟨0⟩ ⟨0⟩)
    ssPredicateDepLifelink ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasLifelink (namedPermanent gDepA "Vanilla Bear Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Vanilla Bear Test")
  -- `"with soulshift"` / `"without soulshift"` predicates on battlefield & in graveyard!
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent ssMain ssPredicateBuff ⟨0⟩ ⟨0⟩)
    ssZero ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩) ssVanilla22 ⟨0⟩ ⟨0⟩
  let gNoBlk := addPermanent (addPermanent (addPermanent ssMain ssWithoutCantBlock ⟨0⟩ ⟨0⟩)
    ssZero ⟨1⟩ ⟨1⟩) ssVanilla22 ⟨1⟩ ⟨1⟩
  let gGyKw := addToGraveyard ssMain ssThiefOfHope ⟨0⟩
  let gyKwObj := namedGraveyardCard gGyKw ⟨0⟩ "Thief of Hope Test"
  let predOk :=
    gPred.power (namedPermanent gPred "Empty Lantern Kami Test") == 2 &&
    gPred.power (namedPermanent gPred "Thief of Hope Test") == 3 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Test") == 2 &&
    gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Empty Lantern Kami Test") &&
    !gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Vanilla Bear Test") &&
    (gGyKw.effectiveKeywords gyKwObj).any (fun k => k.matchesTag (.param (.counted .soulshift)))
  -- Face-down Morph masking (CR 708.2a / 708.8 / 708.9):
  -- (a) Cast face down for {3} -> dying face down does NOT trigger printed Soulshift 2;
  -- (b) Once in graveyard it is face up (CR 708.9) -> another creature's Soulshift 2 CAN target it!
  -- (c) Turned face up before dying -> DOES trigger printed Soulshift 2!
  -- (d) Granted Soulshift 2 in Layer 6 while face down -> DOES trigger when dying face down!
  let gM0 := addToHand (ssEveryColor (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩) ⟨0⟩ 10) ssMorphSpirit ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Veiled Kami Test").id
  let mSpId := (namedGraveyardCard gM0 ⟨0⟩ "Lantern Kami Test").id
  let gMFaceDown := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPermId := (gMFaceDown.battlefield.find? (·.status.faceDown)).get!.id
  let gMDeadFaceDown := ssKillToGraveyard gMFaceDown mPermId
  let morphHiddenOk := gMDeadFaceDown.stack.isEmpty && gMDeadFaceDown.pending == .none
  -- Now Veiled Kami Test (Spirit, MV 2) is face up in graveyard -> Thief of Hope's Soulshift 2 CAN target it!
  let mGyId := (namedGraveyardCard gMDeadFaceDown ⟨0⟩ "Veiled Kami Test").id
  let gMTarget := addPermanent gMDeadFaceDown ssThiefOfHope ⟨0⟩ ⟨0⟩
  let morphGyFaceUpTargetOk :=
    ssHandHas (ssKillAndResolve gMTarget (namedPermanent gMTarget "Thief of Hope Test").id mGyId true) ⟨0⟩ "Veiled Kami Test"
  -- Turned face up before dying -> triggers Soulshift 2!
  let gMTurnedUp := Idle.settle (mustApply (mustApply gMFaceDown ⟨0⟩ (.activate mPermId 0)) ⟨0⟩ .pay) 20
  let morphTurnedUpOk := ssHandHas (ssKillAndResolve gMTurnedUp mPermId mSpId true) ⟨0⟩ "Lantern Kami Test"
  -- Granted Soulshift 2 while face down -> triggers when dying face down!
  let gMGranted := gMFaceDown.createEffect
    (.layered (.objects #[mPermId]) (.abilities { keywords := #[.counted .soulshift 2] } .none) .untilEndOfTurn)
  let morphGrantedOk := ssHandHas (ssKillAndResolve gMGranted mPermId mSpId true) ⟨0⟩ "Lantern Kami Test"
  loseAllOk && selectiveLoseOk && tsLoseThenGrantOk && tsGrantThenLoseOk && cantHaveOk &&
    depOk && predOk && morphHiddenOk && morphGyFaceUpTargetOk && morphTurnedUpOk && morphGrantedOk

/-! ### 6. CR 603.2d Trigger Doubling, 3-Player FFA, Two-Headed Giant & Replay Determinism -/

#guard
  -- (i) Teysa Karlov doubles creature Soulshift 2 (2 triggers -> returns 2 Spirits!),
  -- but does NOT double noncreature Artifact Soulshift 3 (1 trigger)!
  let gTey0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssTeysa ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let tSp1 := (namedGraveyardCard gTey0 ⟨0⟩ "Lantern Kami Test").id
  let tSp2 := (namedGraveyardCard gTey0 ⟨0⟩ "Petalmane Baku Test").id
  let gTeyTrig := ssKillToGraveyard gTey0 (namedPermanent gTey0 "Thief of Hope Test").id
  let gTey1 :=
    match gTeyTrig.pending with
    | .chooseTriggerToStack _ => applyIdle gTeyTrig
    | _ => gTeyTrig
  let gTey2 := ssChooseTargetCard gTey1 tSp1
  let gTey3 :=
    match gTey2.pending with
    | .chooseTriggerToStack _ => applyIdle gTey2
    | _ => gTey2
  let gTey4 := ssChooseTargetCard gTey3 tSp2
  let gTeyMid := ssResolveTopToPrompt gTey4
  let gTeyAfter1 :=
    match gTeyMid.pending with
    | .resolutionChoice p _ => mustApply gTeyMid p .accept
    | _ => gTeyMid
  let gTeyDone := ssResolveOptional gTeyAfter1 true
  let teysaCreatureOk :=
    gTey4.stack.size == 2 &&
    ssHandHas gTeyDone ⟨0⟩ "Lantern Kami Test" &&
    ssHandHas gTeyDone ⟨0⟩ "Petalmane Baku Test"
  let gTeyArt0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssTeysa ⟨0⟩ ⟨0⟩) ssNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let tArtSp := (namedGraveyardCard gTeyArt0 ⟨0⟩ "Lantern Kami Test").id
  let gTeyArtTrig := ssKillToGraveyard gTeyArt0 (namedPermanent gTeyArt0 "Shrine Lantern Test").id
  let gTeyArtStacked := ssChooseTargetCard gTeyArtTrig tArtSp
  let teysaNoncreatureOk :=
    gTeyArtStacked.stack.size == 1 &&
    ssHandHas (ssResolveOptional gTeyArtStacked true) ⟨0⟩ "Lantern Kami Test"
  -- (ii) Panharmonicon (ETB-only doubler) does NOT double Soulshift!
  let gPan0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard ssMain ssSpiritMv1 ⟨0⟩)
    ssSpiritMv2 ⟨0⟩) ssPanharmonicon ⟨0⟩ ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let panSp := (namedGraveyardCard gPan0 ⟨0⟩ "Lantern Kami Test").id
  let gPanStacked := ssChooseTargetCard (ssKillToGraveyard gPan0 (namedPermanent gPan0 "Thief of Hope Test").id) panSp
  let panharmoniconNoDoubleOk := gPanStacked.stack.size == 1
  -- (iii) 3-player FFA: nonactive player P1 returns Spirit from their own graveyard;
  -- if P1 concedes while Soulshift trigger is on stack (CR 800.4a), trigger ceases to exist!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp3A := (g3p0.livingOpponents ap3)[0]!.id
  let g3p1 := addPermanent (addToGraveyard (emptyHand g3p0 opp3A) ssSpiritMv2 opp3A) ssThiefOfHope opp3A opp3A
  let ffaSpId := (namedGraveyardCard g3p1 opp3A "Petalmane Baku Test").id
  let ffaThiefId := (namedPermanent g3p1 "Thief of Hope Test").id
  let g3pTrig := ssChooseTargetCard (ssKillToGraveyard g3p1 ffaThiefId) ffaSpId
  let g3pDone := ssResolveOptional g3pTrig true
  let g3pConcede := mustApply g3pTrig opp3A .concede
  let ffaOk :=
    g3pTrig.stack.size == 1 &&
    g3pTrig.stack[0]!.controller == opp3A &&
    ssHandHas g3pDone opp3A "Petalmane Baku Test" &&
    g3pConcede.stack.isEmpty
  -- (iv) Two-Headed Giant (CR 810.5): per-head graveyard isolation!
  -- P0's teammate has a Spirit in teammate's graveyard while P0 has none -> Soulshift has NO legal target (CR 603.3d)!
  -- When P0 has a Spirit in P0's own graveyard, P0 returns ONLY from P0's own graveyard to P0's hand!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let g2hMateOnly := addPermanent (addToGraveyard (emptyHand (emptyHand g2h0 p0) mate) ssSpiritMv1 mate)
    ssThiefOfHope p0 p0
  let g2hMateOnlyDead := ssKillToGraveyard g2hMateOnly (namedPermanent g2hMateOnly "Thief of Hope Test").id
  let g2hOwn := addPermanent (addToGraveyard (addToGraveyard (emptyHand (emptyHand g2h0 p0) mate)
    ssSpiritMv1 mate) ssSpiritMv2 p0) ssThiefOfHope p0 p0
  let p0SpId := (namedGraveyardCard g2hOwn p0 "Petalmane Baku Test").id
  let mateSpId := (namedGraveyardCard g2hOwn mate "Lantern Kami Test").id
  let g2hOwnTrig := ssKillToGraveyard g2hOwn (namedPermanent g2hOwn "Thief of Hope Test").id
  let g2hOwnDone := ssResolveOptional (ssChooseTargetCard g2hOwnTrig p0SpId) true
  let twoHgOk :=
    g2hMateOnlyDead.stack.isEmpty && g2hMateOnlyDead.pending == .none &&
    !(ssLegalTargetIds g2hOwnTrig).contains mateSpId &&
    ssHandHas g2hOwnDone p0 "Petalmane Baku Test" &&
    ssGyHas g2hOwnDone mate "Lantern Kami Test" &&
    !ssHandHas g2hOwnDone mate "Lantern Kami Test"
  -- (v) Deterministic `Game.replayEvents` replay preserves Soulshift return to hand!
  let gRp0 := addPermanent (addToGraveyard ssMain ssSpiritMv2 ⟨0⟩) ssThiefOfHope ⟨0⟩ ⟨0⟩
  let rpSpId := (namedGraveyardCard gRp0 ⟨0⟩ "Petalmane Baku Test").id
  let gRp1 := ssKillAndResolve gRp0 (namedPermanent gRp0 "Thief of Hope Test").id rpSpId true
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  let replayOk :=
    ssHandHas replayed ⟨0⟩ "Petalmane Baku Test" &&
    !ssGyHas replayed ⟨0⟩ "Petalmane Baku Test" &&
    ssGyHas replayed ⟨0⟩ "Thief of Hope Test"
  teysaCreatureOk && teysaNoncreatureOk && panharmoniconNoDoubleOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Soulshift
end

/-! ## Consolidated from `Evolve.lean` -/

section
/-!
# Evolve (CR 702.100)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
every subrule of CR 702.100 (`702.100a–d`):
- Basic power/toughness comparisons (`>`, and/or, equal/lesser, negative P/T,
  single counter when both P and T are greater) and entry paths (cast spell,
  token creation, put onto battlefield, simultaneous entry, ETB counters,
  static anthem buffs, non-triggering opponent/noncreature/phasing-in/self ETB)
- Intervening-if recheck on resolution (CR 603.4), last known information when
  the entering creature leaves the battlefield, dies to 0-toughness SBA, or
  phases out (CR 608.2h / 702.26b), control changes, and Layer 6 ability
  granting and removal (CR 113.7a)
- `"Evolves"` triggers (`TriggerPattern.evolves`, `PermanentEvent.evolved`,
  CR 702.100b), including counter multipliers (still evolves once), counter
  prevention (does not evolve), interactive non-commuting CR 616.1 replacement
  choices (pause-safe), `-1 / -1` counter interaction before CR 704.5q SBA
  annihilation, non-evolve counters not triggering, and control change
- Noncreature permanents with Evolve or entering creatures becoming noncreatures
  (CR 702.100c / 208.3a)
- Multiple cumulative instances of Evolve triggering separately (CR 702.100d)
- Catalog integration (`Darwin, Adaptive Mutant`), ETB trigger doubling, and
  ETB trigger suppression
-/

namespace Mtg.Engine.Tests.Evolve
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def evolveMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def evolveNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "evolveNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def evolveRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Put `card` onto the battlefield under `ctrl` in a closed batch so ETB triggers fire. -/
private def enterCreatureFor (g : Game) (card : CardDef) (ctrl : PlayerId := ⟨0⟩) : Game :=
  let (g, obj) := g.allocObject card ctrl (.outside ctrl) none
  let (g, newId) := g.putOntoBattlefield obj.id ctrl (summoningSick := false)
  let g :=
    match g.findObject? newId with
    | some o => g.afterPermanentEnters o
    | none => g
  g.receivePriority g.activePlayer

/-- Count `PermanentEvent.evolved` events recorded in `g.events`. -/
private def evolvedEventCount (g : Game) : Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.permanent (.evolved _ _)) => acc + 1
    | _ => acc) 0

/-! ### 1. Parser & Canonical `ToOracle` Round-Trip (CR 702.100a–b) -/

private def evolveBase11 : CardDef :=
  fromOracle [
    "Experiment Test", "{G}", "Creature — Human Ooze", "1/1",
    "Evolve"
  ]

private def evolveBase22 : CardDef :=
  fromOracle [
    "Adaptive Test", "{1}{G}", "Creature — Mutant", "2/2",
    "Evolve"
  ]

private def evolveSelfWatcher : CardDef :=
  fromOracle [
    "Krasis Watcher", "{2}{G}", "Creature — Beast Mutant", "2/2",
    "Evolve",
    "Whenever Krasis Watcher evolves, draw a card."
  ]

private def evolveTeamWatcher : CardDef :=
  fromOracle [
    "Bio-Researcher", "{2}{G}", "Enchantment",
    "Whenever a creature you control evolves, you gain 2 life."
  ]

private def evolveBatchWatcher : CardDef :=
  fromOracle [
    "Simic Lab", "{2}{G}", "Enchantment",
    "Whenever one or more creatures you control evolve, draw a card."
  ]

private def evolveGranter : CardDef :=
  fromOracle [
    "Master Biomancer Lab", "{2}{G}", "Enchantment",
    "Creatures you control have evolve."
  ]

private def evolveDoublePrinted : CardDef :=
  fromOracle [
    "Double Evolve Test", "{1}{G}", "Creature — Ooze", "1/1",
    "Evolve",
    "Evolve"
  ]

private def evolveNoncreatureEnch : CardDef :=
  fromOracle [
    "Noncreature Evolve Test", "{1}{G}", "Enchantment",
    "Evolve"
  ]

private def evolveHardenedScales : CardDef :=
  fromOracle [
    "Scales Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def evolveDoublingSeason : CardDef :=
  fromOracle [
    "Doubler Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def evolvePanharmonicon : CardDef :=
  fromOracle [
    "Harmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def evolveTorporOrb : CardDef :=
  fromOracle [
    "Hush Orb Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

private def creature31 : CardDef :=
  fromOracle ["Power Striker", "{1}{R}", "Creature — Warrior", "3/1"]

private def creature13 : CardDef :=
  fromOracle ["Tough Wall", "{1}{W}", "Creature — Soldier", "1/3"]

private def creature33 : CardDef :=
  fromOracle ["Hill Giant Test", "{2}{G}", "Creature — Beast", "3/3"]

private def creature22 : CardDef :=
  fromOracle ["Bear Test", "{1}{G}", "Creature — Bear", "2/2"]

private def creature21 : CardDef :=
  fromOracle ["Piker Test", "{1}{R}", "Creature — Goblin", "2/1"]

private def creature12 : CardDef :=
  fromOracle ["Squire Test", "{1}{W}", "Creature — Soldier", "1/2"]

private def creature01 : CardDef :=
  fromOracle ["Mite Test", "{W}", "Creature — Insect", "0/1"]

private def creature32 : CardDef :=
  fromOracle ["Brute Test", "{2}{R}", "Creature — Ogre", "3/2"]

private def creature30 : CardDef :=
  fromOracle ["Fragile Spark", "{R}", "Creature — Elemental", "3/0"]

private def creature00WithTwo : CardDef :=
  fromOracle [
    "Clockwork Sprout", "{2}", "Artifact Creature — Construct", "0/0",
    "This creature enters with two +1/+1 counters on it."
  ]

private def vehicle55 : CardDef :=
  fromOracle [
    "Skiff Test", "{3}", "Artifact — Vehicle", "5/5",
    "Crew 2"
  ]

#guard
  evolveRoundtripOk darwinAdaptiveMutant &&
  evolveRoundtripOk evolveBase11 &&
  evolveRoundtripOk evolveSelfWatcher &&
  evolveRoundtripOk evolveTeamWatcher &&
  evolveRoundtripOk evolveBatchWatcher &&
  evolveRoundtripOk evolveGranter &&
  evolveRoundtripOk evolveDoublePrinted &&
  evolveSelfWatcher.renderFullOracle.contains "Whenever this creature evolves, draw a card." &&
  evolveTeamWatcher.renderFullOracle.contains "Whenever a creature you control evolves, you gain 2 life." &&
  evolveBatchWatcher.renderFullOracle.contains "Whenever one or more creatures you control evolve, draw a card."

/-! ### 2. CR 702.100a: Basic Power/Toughness Comparisons & Entry Paths -/

#guard
  let g0 := addPermanent evolveMain evolveBase22 ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Adaptive Test").id
  -- Greater power only (3/1 > 2/2) -> triggers and evolves to 3/3
  let gP := Idle.settle (enterCreatureFor g0 creature31 ⟨0⟩) 20
  let powerOnlyOk := (gP.object! eid).status.plusOnePlusOne == 1 &&
    gP.power (gP.object! eid) == 3 && gP.toughness (gP.object! eid) == 3 &&
    evolvedEventCount gP == 1
  -- Greater toughness only (1/3 > 2/2) -> triggers and evolves to 3/3
  let gT := Idle.settle (enterCreatureFor g0 creature13 ⟨0⟩) 20
  let toughOnlyOk := (gT.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gT == 1
  -- Both greater (3/3 > 2/2) -> triggers ONCE, puts only 1 +1/+1 counter
  let gBoth := Idle.settle (enterCreatureFor g0 creature33 ⟨0⟩) 20
  let bothOnceOk := (gBoth.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gBoth == 1
  -- Equal / lesser stats (2/2, 2/1, 1/2) -> does NOT trigger at all
  let gEq := enterCreatureFor g0 creature22 ⟨0⟩
  let gLp := enterCreatureFor g0 creature21 ⟨0⟩
  let gLt := enterCreatureFor g0 creature12 ⟨0⟩
  let noTriggerSmall := gEq.stack.isEmpty && gLp.stack.isEmpty && gLt.stack.isEmpty &&
    evolvedEventCount gEq == 0
  -- Negative power comparison: 2/2 shrunk by -3/-0 -> -1/2; 0/1 enters -> 0 > -1 -> evolves!
  let gNeg0 := g0.createEffect (.pump eid (-3) 0)
  let gNeg := Idle.settle (enterCreatureFor gNeg0 creature01 ⟨0⟩) 20
  let negPtOk := (gNeg.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gNeg == 1
  -- Opponent creature entering -> does NOT trigger
  let gOpp := enterCreatureFor g0 creature33 ⟨1⟩
  let oppIgnored := gOpp.stack.isEmpty && (gOpp.object! eid).status.plusOnePlusOne == 0
  -- Noncreature permanent with printed 5/5 (Vehicle) entering -> does NOT trigger
  let gVeh := enterCreatureFor g0 vehicle55 ⟨0⟩
  let noncreatureIgnored := gVeh.stack.isEmpty && (gVeh.object! eid).status.plusOnePlusOne == 0
  -- Self-ETB -> does NOT trigger itself
  let gSelf := enterCreatureFor evolveMain evolveBase22 ⟨0⟩
  let selfIgnored := gSelf.stack.isEmpty && evolvedEventCount gSelf == 0
  -- Phasing in is NOT entering the battlefield (CR 702.26d) -> does NOT trigger
  let gPh0 := addPermanent g0 creature33 ⟨0⟩ ⟨0⟩
  let bigId := (namedPermanent gPh0 "Hill Giant Test").id
  let gPh1 := gPh0.phaseOut (gPh0.object! bigId)
  let gPh2 := evolveNextMainOf gPh1 ⟨0⟩
  let phaseInIgnored := !(gPh2.object! bigId).status.phasedOut &&
    (gPh2.object! eid).status.plusOnePlusOne == 0 && evolvedEventCount gPh2 == 0
  powerOnlyOk && toughOnlyOk && bothOnceOk && noTriggerSmall && negPtOk &&
    oppIgnored && noncreatureIgnored && selfIgnored && phaseInIgnored

/-! ### 3. CR 702.100a: Cast Spell, Tokens, ETB Counters, Anthem & Simultaneous Entry -/

#guard
  let g0 := addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Experiment Test").id
  -- (a) Cast creature spell resolves -> triggers Evolve
  let gCast0 := addToHand (withGreenMana g0 ⟨0⟩ 4) creature22 ⟨0⟩
  let bearHandId := (handCardNamed gCast0 ⟨0⟩ "Bear Test").id
  let gCast := Idle.settle (mustApply (mustApply gCast0 ⟨0⟩ (.cast bearHandId)) ⟨0⟩ .pay) 24
  let castOk := (gCast.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gCast == 1
  -- (b) Token creation -> triggers Evolve
  let tokSpell := fromOracle ["Call Beast", "{G}", "Sorcery", "Create a 3/3 green Beast creature token."]
  let gTok0 := addToHand (withGreenMana g0 ⟨0⟩ 2) tokSpell ⟨0⟩
  let gTok := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast (handCardNamed gTok0 ⟨0⟩ "Call Beast").id)) ⟨0⟩ .pay) 24
  let tokenOk := (gTok.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gTok == 1
  -- (c) 0/0 entering with two +1/+1 counters (2/2 on entry) -> triggers 1/1 Evolve
  let gEtbC := Idle.settle (enterCreatureFor g0 creature00WithTwo ⟨0⟩) 20
  let etbCountersOk := (gEtbC.object! eid).status.plusOnePlusOne == 1
  -- (d) Anthem (+1/+1 to creatures you control): 1/1 entering (2/2) vs 1/1 Evolve (2/2) -> does NOT trigger
  let anthem := fromOracle ["Anthem Test", "{1}{W}", "Enchantment", "Creatures you control get +1/+1."]
  let gAnt0 := addPermanent g0 anthem ⟨0⟩ ⟨0⟩
  let oneOne := fromOracle ["Elf Test", "{G}", "Creature — Elf", "1/1"]
  let gAnt := enterCreatureFor gAnt0 oneOne ⟨0⟩
  let anthemEqualNoTrig := gAnt.stack.isEmpty && (gAnt.object! eid).status.plusOnePlusOne == 0
  -- (e) Two 2/2 tokens entering simultaneously while 1/1 has Evolve:
  -- both trigger, first resolves to 2/2, second fails intervening-if (2 is not > 2) -> only 1 counter!
  let twoBearsSpell := fromOracle ["Twin Bears", "{2}{G}", "Sorcery", "Create two 2/2 green Bear creature tokens."]
  let gSim0 := addToHand (withGreenMana g0 ⟨0⟩ 4) twoBearsSpell ⟨0⟩
  let gSimCast := mustApply (mustApply gSim0 ⟨0⟩ (.cast (handCardNamed gSim0 ⟨0⟩ "Twin Bears").id)) ⟨0⟩ .pay
  -- Resolve the sorcery so both evolve triggers are queued (may open trigger-ordering prompt)
  let gSimMid := mustApply (mustApply gSimCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let twoTriggersQueued := gSimMid.stack.size == 2 || gSimMid.waitingTriggers.size == 2
  let gSimEnd := Idle.settle gSimMid 24
  let secondFizzledOk := twoTriggersQueued && (gSimEnd.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gSimEnd == 1
  -- (f) Evolve creature and 3/3 entering simultaneously in one batch -> Evolve sees the 3/3 enter!
  let (gBoth0, oE) := evolveMain.allocObject evolveBase11 ⟨0⟩ (.outside ⟨0⟩) none
  let (gBoth0, oB) := gBoth0.allocObject creature33 ⟨0⟩ (.outside ⟨0⟩) none
  let gBoth1 := gBoth0.withBatch none fun g =>
    let (g, _) := g.putOntoBattlefield oE.id ⟨0⟩ (summoningSick := false)
    let (g, _) := g.putOntoBattlefield oB.id ⟨0⟩ (summoningSick := false)
    g
  let gBoth1 := gBoth1.receivePriority ⟨0⟩
  let simSelfSawBig := gBoth1.stack.size == 1
  let gBothEnd := Idle.settle gBoth1 20
  let simSelfEvolved := simSelfSawBig &&
    (namedPermanent gBothEnd "Experiment Test").status.plusOnePlusOne == 1
  castOk && tokenOk && etbCountersOk && anthemEqualNoTrig && secondFizzledOk && simSelfEvolved

/-! ### 4. CR 702.100a / 603.4 / 608.2h: Intervening-If, LKI, Control Change & Layer 6 -/

#guard
  let g0 := addPermanent (addPermanent evolveMain evolveSelfWatcher ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Krasis Watcher").id
  -- Trigger Evolve with a 3/1 entering (stack has 1 evolve trigger, not yet resolved)
  let gTrig := enterCreatureFor g0 creature31 ⟨0⟩
  let cid := (namedPermanent gTrig "Power Striker").id
  let triggered := gTrig.stack.size == 1
  -- (a) Pump evolve creature +2/+2 in response (2/2 -> 4/4 vs 3/1): intervening-if fails!
  let gPumped := Idle.settle (gTrig.createEffect (.pump eid 2 2)) 20
  let pumpFizzled := (gPumped.object! eid).status.plusOnePlusOne == 0 && evolvedEventCount gPumped == 0
  -- (b) Shrink entering creature -2/-0 in response (3/1 -> 1/1 vs 2/2): intervening-if fails!
  let gShrunk := Idle.settle (gTrig.createEffect (.pump cid (-2) 0)) 20
  let shrinkFizzled := (gShrunk.object! eid).status.plusOnePlusOne == 0 && evolvedEventCount gShrunk == 0
  -- (c) Shift entering creature 3/1 -> 1/3 (-2/+2) in response: toughness 3 > 2 still holds!
  let gShift := Idle.settle (gTrig.createEffect (.pump cid (-2) 2)) 20
  let shiftStillEvolves := (gShift.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gShift == 1
  -- (d) Entering creature leaves battlefield (destroyed) in response: LKI (3/1) still > 2/2!
  let gKilled := Idle.settle (gTrig.destroyPermanent (gTrig.object! cid)) 20
  let lkiDestroyEvolves := (gKilled.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gKilled == 1
  -- (e) Entering creature with 0 toughness (3/0) dies immediately to SBA 704.5f: LKI power 3 > 2!
  let gZeroT := Idle.settle (enterCreatureFor g0 creature30 ⟨0⟩) 20
  let sbaZeroToughLkiOk := !onBattlefield gZeroT "Fragile Spark" &&
    (gZeroT.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gZeroT == 1
  -- (f) Entering creature phases out in response: pre-phase-out LKI (3/1) still > 2/2!
  let gPhased := Idle.settle (gTrig.phaseOut (gTrig.object! cid)) 20
  let phaseOutLkiOk := (gPhased.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gPhased == 1
  -- (g) Entering creature changes control to opponent in response: still evolves!
  let gOppSteal := Idle.settle (gTrig.createEffect (.layered (.objects #[cid]) (.control ⟨1⟩) .untilEndOfTurn)) 20
  let oppControlStillEvolves := (gOppSteal.object! eid).status.plusOnePlusOne == 1 && evolvedEventCount gOppSteal == 1
  -- (h) Evolve creature leaves battlefield before resolution: no counter, does NOT evolve!
  let lifeBefore := (gTrig.player ⟨0⟩).life
  let gSrcLeft := Idle.settle (gTrig.destroyPermanent (gTrig.object! eid)) 20
  let srcLeftNoEvolve := evolvedEventCount gSrcLeft == 0 && (gSrcLeft.player ⟨0⟩).life == lifeBefore
  -- (i) Evolve creature loses all abilities AFTER triggering (CR 113.7a): trigger still resolves and evolves!
  let gLostAfter := Idle.settle (gTrig.createEffect (.layered (.objects #[eid]) (.abilities {} .all) .untilEndOfTurn)) 20
  let loseAfterStillEvolves := (gLostAfter.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount gLostAfter == 1 && (gLostAfter.player ⟨0⟩).life == lifeBefore + 2
  -- (j) Evolve creature loses all abilities BEFORE creature enters: does NOT trigger!
  let gLostBefore := enterCreatureFor
    (g0.createEffect (.layered (.objects #[eid]) (.abilities {} .all) .untilEndOfTurn)) creature31 ⟨0⟩
  let loseBeforeNoTrig := gLostBefore.stack.isEmpty && (gLostBefore.object! eid).status.plusOnePlusOne == 0
  -- (k) Dynamically granted Evolve in Layer 6 triggers and evolves!
  let gGrant0 := addPermanent (addPermanent evolveMain grizzlyBears ⟨0⟩ ⟨0⟩) evolveGranter ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gGrant0 "Grizzly Bears").id
  let gGrant := Idle.settle (enterCreatureFor gGrant0 creature33 ⟨0⟩) 20
  let dynamicGrantOk := (gGrant.object! bearId).status.plusOnePlusOne == 1 && evolvedEventCount gGrant == 1
  triggered && pumpFizzled && shrinkFizzled && shiftStillEvolves && lkiDestroyEvolves &&
    sbaZeroToughLkiOk && phaseOutLkiOk && oppControlStillEvolves && srcLeftNoEvolve &&
    loseAfterStillEvolves && loseBeforeNoTrig && dynamicGrantOk

/-! ### 5. CR 702.100b: `"Evolves"` Triggers, Replacements, Pause-Safety & `-1 / -1` Counters -/

#guard
  let g0 := addPermanent (addPermanent evolveMain evolveSelfWatcher ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Krasis Watcher").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  let life0 := (g0.player ⟨0⟩).life
  -- (a) Normal evolve: triggers both self-evolve (draw 1) and team-evolve (+2 life)
  let gEv := Idle.settle (enterCreatureFor g0 creature33 ⟨0⟩) 24
  let normalTriggersOk := (gEv.object! eid).status.plusOnePlusOne == 1 &&
    (gEv.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gEv.player ⟨0⟩).life == life0 + 2 &&
    evolvedEventCount gEv == 1
  -- (b) Non-evolve +1/+1 counter does NOT trigger `"evolves"`
  let gNonEv := Idle.settle (g0.addPlusOnePlusOneTo (g0.object! eid) 1 (byPlayer := some ⟨0⟩)) 20
  let nonEvolveSilent := (gNonEv.object! eid).status.plusOnePlusOne == 1 &&
    (gNonEv.handObjects ⟨0⟩).size == hand0 &&
    (gNonEv.player ⟨0⟩).life == life0 &&
    evolvedEventCount gNonEv == 0
  -- (c) Doubling Season: puts 2 +1/+1 counters, STILL evolves ONCE (CR 702.100b: "one or more")
  let gDbl0 := addPermanent g0 evolveDoublingSeason ⟨0⟩ ⟨0⟩
  let gDbl := Idle.settle (enterCreatureFor gDbl0 creature33 ⟨0⟩) 24
  let doublerEvolvesOnce := (gDbl.object! eid).status.plusOnePlusOne == 2 &&
    (gDbl.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gDbl.player ⟨0⟩).life == life0 + 2 &&
    evolvedEventCount gDbl == 1
  -- (d) Counter prevention replacement (0 counters placed): does NOT evolve!
  let gPrev0 := g0.createEffect
    (.replacement {
      id := { kind := .multiplyCountersPut, object := some eid, counterKind := some .plusOnePlusOne }
      affectedPlayer := ⟨0⟩
      kind := .modifyCountersPut (some eid) (some .plusOnePlusOne) 0 0
    } .untilEndOfTurn)
  let gPrev := Idle.settle (enterCreatureFor gPrev0 creature33 ⟨0⟩) 24
  let preventedNoEvolve := (gPrev.object! eid).status.plusOnePlusOne == 0 &&
    (gPrev.handObjects ⟨0⟩).size == hand0 &&
    (gPrev.player ⟨0⟩).life == life0 &&
    evolvedEventCount gPrev == 0
  -- (e) Interactive non-commuting CR 616.1 replacement choice (Hardened Scales + Doubling Season):
  -- pauses on `Pending.chooseReplacement`, then after choosing an order puts 4 or 3 counters and evolves ONCE!
  let gPause0 := addPermanent (addPermanent g0 evolveHardenedScales ⟨0⟩ ⟨0⟩) evolveDoublingSeason ⟨0⟩ ⟨0⟩
  let gPauseTrig := enterCreatureFor gPause0 creature33 ⟨0⟩
  let gPaused := mustApply (mustApply gPauseTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let (pausedOk, order4Ok, order3Ok) :=
    match gPaused.pending with
    | .chooseReplacement p choices =>
      let scalesChoice? := choices.find? (·.kind == .extraPlusOneCounter)
      let doublerChoice? := choices.find? (·.kind == .multiplyCountersPut)
      match scalesChoice?, doublerChoice? with
      | some scId, some dbId =>
        let g4 := Idle.settle (mustApply gPaused p (.chooseReplacement scId)) 24
        let g3 := Idle.settle (mustApply gPaused p (.chooseReplacement dbId)) 24
        (true,
         (g4.object! eid).status.plusOnePlusOne == 4 &&
           (g4.handObjects ⟨0⟩).size == hand0 + 1 &&
           (g4.player ⟨0⟩).life == life0 + 2 &&
           evolvedEventCount g4 == 1,
         (g3.object! eid).status.plusOnePlusOne == 3 &&
           (g3.handObjects ⟨0⟩).size == hand0 + 1 &&
           (g3.player ⟨0⟩).life == life0 + 2 &&
           evolvedEventCount g3 == 1)
      | _, _ => (false, false, false)
    | _ => (false, false, false)
  -- (f) Evolve creature with a -1/-1 counter on it: evolve puts +1/+1 counter -> evolves,
  -- then CR 704.5q SBA annihilates the +1/+1 and -1/-1 pair!
  let gMin0 := g0.recordPutCounters eid .minusOneMinusOne 1 (byPlayer := some ⟨0⟩)
  let gMin := Idle.settle (enterCreatureFor gMin0 creature33 ⟨0⟩) 24
  let minusCounterEvolves := (gMin.object! eid).status.plusOnePlusOne == 0 &&
    (gMin.object! eid).status.minusOneMinusOne == 0 &&
    (gMin.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gMin.player ⟨0⟩).life == life0 + 2 &&
    evolvedEventCount gMin == 1
  -- (g) Control change of evolve creature before resolution: evolves under new controller (P1),
  -- so P1's `"Whenever a creature you control evolves"` triggers and P0's does NOT!
  let gCtrl0 := addPermanent g0 evolveTeamWatcher ⟨1⟩ ⟨1⟩
  let p0Life0 := (gCtrl0.player ⟨0⟩).life
  let p1Life0 := (gCtrl0.player ⟨1⟩).life
  let gCtrlTrig := enterCreatureFor gCtrl0 creature33 ⟨0⟩
  let gCtrlStolen := gCtrlTrig.createEffect (.layered (.objects #[eid]) (.control ⟨1⟩) .untilEndOfTurn)
  let gCtrlEnd := Idle.settle gCtrlStolen 24
  let ctrlSwitchOk := (gCtrlEnd.object! eid).status.plusOnePlusOne == 1 &&
    (gCtrlEnd.player ⟨0⟩).life == p0Life0 &&
    (gCtrlEnd.player ⟨1⟩).life == p1Life0 + 2 &&
    evolvedEventCount gCtrlEnd == 1
  normalTriggersOk && nonEvolveSilent && doublerEvolvesOnce && preventedNoEvolve &&
    pausedOk && order4Ok && order3Ok && minusCounterEvolves && ctrlSwitchOk

/-! ### 6. CR 702.100c: Noncreature Permanents -/

#guard
  -- (a) Noncreature permanent with printed Evolve: does NOT trigger when a 3/3 creature enters
  let gNc0 := addPermanent evolveMain evolveNoncreatureEnch ⟨0⟩ ⟨0⟩
  let ncId := (namedPermanent gNc0 "Noncreature Evolve Test").id
  let gNc1 := enterCreatureFor gNc0 creature33 ⟨0⟩
  let noncreatureNoTrigger := gNc1.stack.isEmpty && (gNc1.object! ncId).status.plusOnePlusOne == 0
  -- (b) Creature with Evolve becomes a noncreature enchantment in response: intervening-if fails!
  let g0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Experiment Test").id
  let life0 := (g0.player ⟨0⟩).life
  let gTrig := enterCreatureFor g0 creature33 ⟨0⟩
  let cid := (namedPermanent gTrig "Hill Giant Test").id
  let gSrcNoncreature := Idle.settle
    (gTrig.createEffect (.layered (.objects #[eid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)) 20
  let srcNoncreatureFizzles := (gSrcNoncreature.object! eid).status.plusOnePlusOne == 0 &&
    evolvedEventCount gSrcNoncreature == 0 && (gSrcNoncreature.player ⟨0⟩).life == life0
  -- (c) Entering creature becomes a noncreature enchantment in response (even when Evolve
  -- creature has negative power -1/1!): noncreature permanent has no P/T -> intervening-if fails!
  let gNegTrig := gTrig.createEffect (.pump eid (-2) 0)
  let gEntNoncreature := Idle.settle
    (gNegTrig.createEffect (.layered (.objects #[cid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)) 20
  let enteringNoncreatureFizzles := (gEntNoncreature.object! eid).status.plusOnePlusOne == 0 &&
    evolvedEventCount gEntNoncreature == 0 && (gEntNoncreature.player ⟨0⟩).life == life0
  noncreatureNoTrigger && srcNoncreatureFizzles && enteringNoncreatureFizzles

/-! ### 7. CR 702.100d: Multiple Instances of Evolve Trigger Separately -/

#guard
  let g0 := addPermanent (addPermanent evolveMain evolveDoublePrinted ⟨0⟩ ⟨0⟩) evolveTeamWatcher ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent g0 "Double Evolve Test").id
  let life0 := (g0.player ⟨0⟩).life
  -- (a) 2/2 enters while 1/1 has Evolve + Evolve: 2 triggers stack; first makes it 2/2, second fizzles!
  let g2Trig := enterCreatureFor g0 creature22 ⟨0⟩
  let twoStackedA := g2Trig.stack.size == 2
  let g2End := Idle.settle g2Trig 24
  let doubleVs22Ok := twoStackedA && (g2End.object! eid).status.plusOnePlusOne == 1 &&
    evolvedEventCount g2End == 1 && (g2End.player ⟨0⟩).life == life0 + 2
  -- (b) 3/3 enters while 1/1 has Evolve + Evolve: both resolve -> 2 counters, evolves twice!
  let g3Trig := enterCreatureFor g0 creature33 ⟨0⟩
  let twoStackedB := g3Trig.stack.size == 2
  let g3End := Idle.settle g3Trig 24
  let doubleVs33Ok := twoStackedB && (g3End.object! eid).status.plusOnePlusOne == 2 &&
    evolvedEventCount g3End == 2 && (g3End.player ⟨0⟩).life == life0 + 4
  -- (c) 3/2 enters while 1/1 has Evolve + Evolve: first makes it 2/2, second still sees power 3 > 2 -> 2 counters!
  let g32End := Idle.settle (enterCreatureFor g0 creature32 ⟨0⟩) 24
  let doubleVs32Ok := (g32End.object! eid).status.plusOnePlusOne == 2 &&
    evolvedEventCount g32End == 2
  -- (d) Printed Evolve + Layer 6 granted Evolve also stack cumulatively (CR 702.100d)!
  let gMix0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveGranter ⟨0⟩ ⟨0⟩
  let mid := (namedPermanent gMix0 "Experiment Test").id
  let gMixTrig := enterCreatureFor gMix0 creature33 ⟨0⟩
  let mixStacked := gMixTrig.stack.size == 2
  let gMixEnd := Idle.settle gMixTrig 24
  let mixCumulativeOk := mixStacked && (gMixEnd.object! mid).status.plusOnePlusOne == 2 &&
    evolvedEventCount gMixEnd == 2
  doubleVs22Ok && doubleVs33Ok && doubleVs32Ok && mixCumulativeOk

/-! ### 8. Catalog (`Darwin, Adaptive Mutant`), Panharmonicon & Torpor Orb -/

#guard
  -- (a) Catalog card `Darwin, Adaptive Mutant` (2/1 Evolve; remove two +1/+1 counters -> indestructible)
  let g0 := addPermanent evolveMain darwinAdaptiveMutant ⟨0⟩ ⟨0⟩
  let did := (namedPermanent g0 "Darwin, Adaptive Mutant").id
  let g1 := Idle.settle (enterCreatureFor g0 creature33 ⟨0⟩) 20
  let darwinStep1 := (g1.object! did).status.plusOnePlusOne == 1 &&
    g1.power (g1.object! did) == 3 && g1.toughness (g1.object! did) == 2
  -- 2/2 entering while Darwin is 3/2 -> neither 2 > 3 nor 2 > 2 -> does not trigger
  let g2 := enterCreatureFor g1 creature22 ⟨0⟩
  let darwinStep2 := g2.stack.isEmpty && (g2.object! did).status.plusOnePlusOne == 1
  -- 1/3 entering while Darwin is 3/2 -> toughness 3 > 2 -> evolves to 4/3 (2 counters)
  let g3 := Idle.settle (enterCreatureFor g2 creature13 ⟨0⟩) 20
  let darwinStep3 := (g3.object! did).status.plusOnePlusOne == 2 &&
    g3.power (g3.object! did) == 4 && g3.toughness (g3.object! did) == 3
  -- Activate Darwin's remove-two-counters ability -> gains indestructible
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.activate did 0)) 20
  let darwinActivated := (g4.object! did).status.plusOnePlusOne == 0 &&
    g4.hasIndestructible (g4.object! did)
  -- (b) Panharmonicon doubles Evolve triggers (1/1 + 3/3 -> 2 triggers -> 2 counters)
  let gPan0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolvePanharmonicon ⟨0⟩ ⟨0⟩
  let pid := (namedPermanent gPan0 "Experiment Test").id
  let gPanTrig := enterCreatureFor gPan0 creature33 ⟨0⟩
  let panDoubled := gPanTrig.stack.size == 2
  let gPanEnd := Idle.settle gPanTrig 24
  let panResolved := panDoubled && (gPanEnd.object! pid).status.plusOnePlusOne == 2 &&
    evolvedEventCount gPanEnd == 2
  -- (c) Torpor Orb prevents Evolve from triggering
  let gOrb0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveTorporOrb ⟨0⟩ ⟨0⟩
  let oid := (namedPermanent gOrb0 "Experiment Test").id
  let gOrb := enterCreatureFor gOrb0 creature33 ⟨0⟩
  let orbSuppressed := gOrb.stack.isEmpty && (gOrb.object! oid).status.plusOnePlusOne == 0
  darwinStep1 && darwinStep2 && darwinStep3 && darwinActivated && panResolved && orbSuppressed

/-! ### 9. Extra Edge Cases: *Renegade Krasis*, Aura `"evolves"`, Trigger Subject & Face-Down -/

private def renegadeKrasisTest : CardDef :=
  fromOracle [
    "Renegade Krasis Test", "{1}{G}{G}", "Creature — Beast Mutant", "3/2",
    "Evolve",
    "Whenever Renegade Krasis Test evolves, put a +1/+1 counter on each other creature you control with a +1/+1 counter on it."
  ]

private def evolveAuraWatcher : CardDef :=
  fromOracle [
    "Evolution Aura Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature evolves, draw a card."
  ]

private def evolveTriggerSubjectBooster : CardDef :=
  fromOracle [
    "Bio-Catalyst Test", "{2}{G}", "Enchantment",
    "Whenever a creature you control evolves, put a +1/+1 counter on it."
  ]

#guard
  evolveRoundtripOk renegadeKrasisTest &&
  evolveRoundtripOk evolveAuraWatcher &&
  evolveRoundtripOk evolveTriggerSubjectBooster &&
  -- (a) Renegade Krasis: evolves when 4/4 enters -> boosts other creature with a +1/+1 counter,
  -- leaves creature without a +1/+1 counter untouched!
  let giant44 := fromOracle ["Giant 4/4", "{3}{G}", "Creature — Giant", "4/4"]
  let gK0 := addPermanent (addPermanent (addPermanent evolveMain renegadeKrasisTest ⟨0⟩ ⟨0⟩)
    creature22 ⟨0⟩ ⟨0⟩) creature12 ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gK0 "Bear Test").id
  let squireId := (namedPermanent gK0 "Squire Test").id
  let krasisId := (namedPermanent gK0 "Renegade Krasis Test").id
  let gK0 := gK0.addPlusOnePlusOneTo (gK0.object! bearId) 1 (byPlayer := some ⟨0⟩)
  let gK1 := Idle.settle (enterCreatureFor gK0 giant44 ⟨0⟩) 24
  let krasisOk := (gK1.object! krasisId).status.plusOnePlusOne == 1 &&
    (gK1.object! bearId).status.plusOnePlusOne == 2 &&
    (gK1.object! squireId).status.plusOnePlusOne == 0
  -- (b) Aura `"Whenever enchanted creature evolves, draw a card."` + `.triggerSubject` booster
  let gA0 := addPermanent (addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩) evolveTriggerSubjectBooster ⟨0⟩ ⟨0⟩
  let eid := (namedPermanent gA0 "Experiment Test").id
  let gA0 := addAttachedAura gA0 evolveAuraWatcher (gA0.object! eid) ⟨0⟩ ⟨0⟩
  let hand0 := (gA0.handObjects ⟨0⟩).size
  let gA1 := Idle.settle (enterCreatureFor gA0 creature33 ⟨0⟩) 24
  let auraAndSubjOk := (gA1.handObjects ⟨0⟩).size == hand0 + 1 &&
    (gA1.object! eid).status.plusOnePlusOne == 2 &&
    evolvedEventCount gA1 == 1
  -- (c) Entering creature turns into a noncreature AND THEN dies before Evolve resolves:
  -- LKI has no `.creature` type (CR 702.100c / 608.2h) -> intervening-if fails!
  let gNc0 := addPermanent evolveMain evolveBase11 ⟨0⟩ ⟨0⟩
  let neId := (namedPermanent gNc0 "Experiment Test").id
  let gNcTrig := enterCreatureFor gNc0 creature33 ⟨0⟩
  let ncCid := (namedPermanent gNcTrig "Hill Giant Test").id
  let gNcTurn := gNcTrig.createEffect (.layered (.objects #[ncCid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
  let gNcDie := Idle.settle (gNcTurn.destroyPermanent (gNcTurn.object! ncCid)) 20
  let noncreatureLkiFizzles := !onBattlefield gNcDie "Hill Giant Test" &&
    (gNcDie.object! neId).status.plusOnePlusOne == 0 && evolvedEventCount gNcDie == 0
  -- (d) Face-down 2/2 with printed Evolve does NOT trigger (Layer 1 masking removes printed abilities)
  let (gFd0, fdObj) := evolveMain.allocObject evolveBase11 ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, summoningSick := false })
  let gFd1 := enterCreatureFor gFd0 creature33 ⟨0⟩
  let faceDownNoEvolve := gFd1.stack.isEmpty && (gFd1.object! fdObj.id).status.plusOnePlusOne == 0
  krasisOk && auraAndSubjOk && noncreatureLkiFizzles && faceDownNoEvolve

end Mtg.Engine.Tests.Evolve
end
