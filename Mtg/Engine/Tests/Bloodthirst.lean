import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
