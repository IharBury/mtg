import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `Fading.lean` -/

section
/-!
# Fading (CR 702.32)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering CR 702.32 (`702.32a`):
- Parser, AST, `CounterKind.fade`, `CountedKeyword.fading`, `KeywordAbility.expand` (`Fading 0`
  vs. `Fading N`), `isCumulative`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  non-keyword-counter guard (CR 122.1b), `CounterKind.matchPhrase` for fade counters, negative
  bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef` round-trips across
  standalone, inline, duplicate, mixed, `Fading 0`, noncreature, static/temporary grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate, `loseKeywords`, `cantHaveKeywords`, and fade-counter-cost Oracle forms
- CR 702.32a core ETB and upkeep lifecycle (*Blastoderm*, *Skyshroud Behemoth*, *Tangle Wire*
  artifact, enchantment, land, token, reanimate/put-onto-battlefield, flicker/blink): enters with
  `N` fade counters, does NOT trigger on opponent's upkeep, triggers at beginning of controller's
  upkeep with priority window before resolution, removes 1 fade counter per upkeep, does NOT
  sacrifice when removing the last fade counter (explicit CR 702.32a vs. Vanishing CR 702.63a
  distinction), still triggers at 0 fade counters (no intervening-if per CR 603.4), and sacrifices
  when unable to remove a fade counter
- `Fading 0` (puts no fade counters under CR 702.32a with `N = 0`, so `"one or more"` counter
  replacements like *Doubling Season* and *Doc Samson* do not apply — whereas for `N > 0` entering
  fade counters count as put on the permanent per CR 122.6; sacrifices at first upkeep unless given
  a fade counter beforehand), removing all
  fade counters before upkeep (no immediate sacrifice), Proliferate (CR 701.34) & *Nesting Grounds*
  fade-counter addition (including adding a fade counter in response to a 0-fade upkeep trigger),
  removing the last fade counter in response to the upkeep trigger, non-fade counter independence
  (`+1/+1`, `charge`, `time`), Fading + Vanishing coexistence, sacrifice bypassing Indestructible /
  Shield counters / Regeneration while honoring `cantSacrificeObject` (*Quark, Humble Proprietor*)
  and firing sacrifice/dies triggers, and extra upkeep steps (*Paradox Haze*)
- CR 614.12 / CR 616.1 ETB counter replacements and official CR 707.5 *Clone* + *Skyshroud Behemoth*
  example (entering tapped with 2 fade counters), *Humility* stripping Fading before ETB (0 fade
  counters), static Fading grant on battlefield granting ETB fade counters to entering creatures,
  *Doubling Season* doubling ETB fade counters, *Doc Samson* `+1` extra fade counter, non-commuting
  *Doubling Season* + *Doc Samson* interactive CR 616.1 ordering (`5` vs. `6`), `cantHaveCountersPutOn`
  (*Solemnity* / fade-specific prevention), and `entersWithFadingCounters` coexistence with printed
  `"enters with a fade counter"` without `ReplacementId` collision
- CR 113.2c cumulative multiple instances (printed duplicate `Fading 2` + `Fading 2`, mixed
  `Fading 1` + `Fading 2`, `Fading 2` + `Fading 0`, combined ETB scaling with *Doubling Season*,
  and *Stifle* countering one trigger), plus mid-stack edge cases (CR 113.7a ability loss,
  CR 701.21a mid-stack control change — removes a fade counter when ≥ 1 present, does NOT sacrifice
  opponent's permanent when 0 present — CR 400.7 bounce/blink, CR 702.26b phasing out, and
  non-battlefield hand/graveyard/exile/stack non-trigger guards)
- Layers 1a/3/6 (token copies, Layer 3 text-change immunity, Equipment/Aura/Emblem/token/
  `Max speed —` incl. CR 702.178b non-battlefield guard/`Solved —`/`∞ —`/Backup/temporary grants
  with CR 514.2 cleanup expiry, `loseAllAbilities`, selective `loseKeywords`, CR 613.7a timestamps,
  CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, `"with"`/`"without fading"` predicates),
  face-down Morph masking (CR 708.2a / 708.8), and transforming DFCs (CR 712.11a / 712.15)
- CR 603.2d trigger doubling (permanent trigger doubler doubles Fading's upkeep trigger; ETB-only
  and attack-only doublers do not), 3-player FFA multiplayer (incl. CR 800.4a controller departure),
  Two-Headed Giant shared upkeep & per-head control isolation (CR 805.4 / 810.5), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Fading
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fdMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fdEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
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

private def fdRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to the start of the next upkeep step of `p` (after stepping out of any
current upkeep of `p`), stopping immediately once `g.step == .upkeep && g.activePlayer == p`
so triggers on the stack (or pending trigger-order choices) can be inspected before resolving. -/
private def fdAdvanceToUpkeepOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "fdAdvanceToUpkeepOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep && g.activePlayer == p then g
      else
        let left' := left || g.step != .upkeep || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance from `g` to the next upkeep step on any team that includes `p` (for 2HG shared turns). -/
private def fdAdvanceToTeamUpkeepOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "fdAdvanceToTeamUpkeepOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep && g.isOnActiveTeam p then g
      else
        let left' := left || g.step != .upkeep || !g.isOnActiveTeam p
        go (applyIdle g) left' n
  go g false 320

/-- Advance from `g` to the next precombat main phase of `p` with empty stack and no pending choice. -/
private def fdAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "fdAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance from `g` to the next upkeep step (any player), stepping out of any current upkeep first. -/
private def fdAdvanceToNextUpkeep (g : Game) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "fdAdvanceToNextUpkeep fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep then g
      else
        let left' := left || g.step != .upkeep
        go (applyIdle g) left' n
  go g false 240

/-- Pass priority until the stack empties or an interactive `Pending` prompt appears. -/
private def fdResolveTopToPrompt (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .none => go (mustApply g g.priority .pass) n
        | _ => g
  go g 16

/-- Cast card `card` from `p`'s hand (adding mana first) and settle it onto the battlefield. -/
private def fdCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g1 := addToHand (fdEveryColor g p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 40

/-- Whether `p`'s graveyard contains a card named `name`. -/
private def fdGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

/-- Whether `p`'s hand contains a card named `name`. -/
private def fdHandHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

/-- Whether the battlefield contains a phased-in permanent named `name`. -/
private def fdBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

/-! ### 1. Parser, Structural AST, `CounterKind.fade`, & Canonical `ToOracle` Round-Trip (CR 702.32a) -/

private def fdBlastoderm : CardDef :=
  fromOracle [
    "Blastoderm Test", "{2}{G}{G}", "Creature — Beast", "5/5",
    "Shroud (This creature can't be the target of spells or abilities.)",
    "Fading 3 (This creature enters with three fade counters on it. At the beginning of your upkeep, remove a fade counter from it. If you can't, sacrifice it.)"
  ]

private def fdSkyshroudBehemoth : CardDef :=
  fromOracle [
    "Skyshroud Behemoth Test", "{5}{G}{G}", "Creature — Beast", "10/10",
    "Fading 2 (This creature enters with two fade counters on it. At the beginning of your upkeep, remove a fade counter from it. If you can't, sacrifice it.)",
    "Skyshroud Behemoth Test enters tapped."
  ]

private def fdTangleWire : CardDef :=
  fromOracle [
    "Tangle Wire Test", "{3}", "Artifact",
    "Fading 4"
  ]

private def fdParallaxEnch : CardDef :=
  fromOracle [
    "Parallax Shrine Test", "{2}{W}{W}", "Enchantment",
    "Fading 5",
    "Remove a fade counter from Parallax Shrine Test: You gain 1 life."
  ]

private def fdFadingLand : CardDef :=
  fromOracle [
    "Fading Spire Test", "Land",
    "Fading 1",
    "{T}: Add {C}."
  ]

private def fdFadingZero : CardDef :=
  fromOracle [
    "Ephemeral Wisp Test", "{G}", "Creature — Beast", "2/2",
    "Fading 0"
  ]

private def fdFadingOne : CardDef :=
  fromOracle [
    "Fleeting Beast Test", "{1}{G}", "Creature — Beast", "3/3",
    "Fading 1"
  ]

private def fdInline : CardDef :=
  fromOracle [
    "Inline Drake Test", "{2}{U}", "Creature — Drake", "2/2",
    "Flying, fading 2"
  ]

private def fdDupFading : CardDef :=
  fromOracle [
    "Twin-Fade Beast Test", "{3}{G}", "Creature — Beast", "4/4",
    "Fading 2",
    "Fading 2"
  ]

private def fdMixedFading : CardDef :=
  fromOracle [
    "Split-Fade Beast Test", "{3}{G}", "Creature — Beast", "4/4",
    "Fading 1",
    "Fading 2"
  ]

private def fdFading2And0 : CardDef :=
  fromOracle [
    "Hollow-Fade Beast Test", "{2}{G}", "Creature — Beast", "3/3",
    "Fading 2",
    "Fading 0"
  ]

private def fdFadingAndVanishing : CardDef :=
  fromOracle [
    "Chrono-Fade Beast Test", "{3}{G}", "Creature — Beast", "4/4",
    "Fading 2",
    "Vanishing 2"
  ]

private def fdFadingAndPrintedFade : CardDef :=
  fromOracle [
    "Extra-Fade Beast Test", "{3}{G}", "Creature — Beast", "4/4",
    "Fading 2",
    "Extra-Fade Beast Test enters with a fade counter on it."
  ]

private def fdIndestructibleFading : CardDef :=
  fromOracle [
    "Iron-Fade Golem Test", "{3}", "Artifact Creature — Golem", "3/3",
    "Indestructible",
    "Fading 1"
  ]

private def fdLegendFading : CardDef :=
  fromOracle [
    "Elder Fade Legend Test", "{2}{G}", "Legendary Creature — Beast", "4/4",
    "Fading 3"
  ]

private def fdTempGrant : CardDef :=
  fromOracle [
    "Fade Chant Test", "{1}{G}", "Instant",
    "Creatures you control gain fading 2 until end of turn."
  ]

private def fdStaticLord : CardDef :=
  fromOracle [
    "Fading Grove Test", "{2}{G}", "Enchantment",
    "Creatures you control have fading 2."
  ]

private def fdEquipment : CardDef :=
  fromOracle [
    "Fading Harness Test", "{2}", "Artifact — Equipment",
    "Equipped creature has fading 2.",
    "Equip {1}"
  ]

private def fdAura : CardDef :=
  fromOracle [
    "Fading Mantle Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has fading 2."
  ]

private def fdTokenMaker : CardDef :=
  fromOracle [
    "Fade Summoning Test", "{2}{G}", "Sorcery",
    "Create a 2/2 green Beast creature token with fading 2."
  ]

private def fdMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Fader Test", "{2}{G}", "Creature — Pilot", "2/2",
    "Max speed — Fading 2"
  ]

private def fdSolvedCase : CardDef :=
  fromOracle [
    "Case of the Fading Glade Test", "{1}{G}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Fading 2"
  ]

private def fdInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Fader Test", "{2}{G}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Fader Test.",
    "∞ — Fading 2"
  ]

private def fdBackupCard : CardDef :=
  fromOracle [
    "Fading Mentor Test", "{3}{G}", "Creature — Human Druid", "2/2",
    "Backup 1",
    "Fading 2"
  ]

private def fdPredicateBuff : CardDef :=
  fromOracle [
    "Fading Banner Test", "{2}{G}", "Enchantment",
    "Creatures with fading get +1/+1."
  ]

private def fdPredicateDepVigilance : CardDef :=
  fromOracle [
    "Fading Watchtower Test", "{2}{W}", "Enchantment",
    "Creatures with fading have vigilance."
  ]

private def fdWithoutCantBlock : CardDef :=
  fromOracle [
    "Fading Barrier Test", "{2}{G}", "Enchantment",
    "Creatures without fading can't block."
  ]

private def fdLoseFading2 : CardDef :=
  fromOracle [
    "Stabilize Fade Test", "{U}", "Instant",
    "Target creature loses fading 2 until end of turn."
  ]

private def fdCantHaveFading1 : CardDef :=
  fromOracle [
    "Fade Seal Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have fading 1."
  ]

-- Support / interaction fixtures
private def fdVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Fade Test", "{1}{G}", "Creature — Bear", "2/2"]

private def fdMorphFader : CardDef :=
  fromOracle [
    "Veiled Fader Test", "{2}{G}", "Creature — Beast", "4/4",
    "Fading 2",
    "Morph {1}{G}"
  ]

private def fdDfcFrontFading : CardDef :=
  fromOracle [
    "Shifting Glade Beast Test", "{2}{G}", "Creature — Beast", "3/3",
    "Fading 2",
    "//",
    "Timeless Glade Spirit Test", "Creature — Spirit", "4/4",
    "Color indicator: Green"
  ]

private def fdDfcBackFading : CardDef :=
  fromOracle [
    "Calm Glade Scout Test", "{1}{G}", "Creature — Elf", "2/2",
    "//",
    "Fading Glade Avatar Test", "Creature — Avatar", "5/5",
    "Color indicator: Green",
    "Fading 2"
  ]

private def fdHumility : CardDef :=
  fromOracle [
    "Humility Fade Test", "{3}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def fdLoseAllInstant : CardDef :=
  fromOracle [
    "Humbling Bolt Fade Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def fdNoCountersGlobal : CardDef :=
  fromOracle [
    "Solemnity Fade Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def fdNoFadeCountersGlobal : CardDef :=
  fromOracle [
    "Anti-Fade Ward Test", "{1}{W}", "Enchantment",
    "Creatures can't have fade counters put on them."
  ]

private def fdDocSamson : CardDef :=
  fromOracle [
    "Doc Samson Fade Test", "{2}{G}", "Creature — Human Scientist", "3/3",
    "If you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead."
  ]

private def fdStifle : CardDef :=
  fromOracle [
    "Stifle Fade Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def fdStealInstant : CardDef :=
  fromOracle [
    "Act of Control Fade Test", "{2}{U}", "Instant",
    "Gain control of target creature."
  ]

private def fdBounceInstant : CardDef :=
  fromOracle [
    "Unsummon Fade Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def fdBlinkInstant : CardDef :=
  fromOracle [
    "Ephemerate Fade Test", "{W}", "Instant",
    "Exile target creature, then return it to the battlefield under its owner's control."
  ]

private def fdPhaseOutInstant : CardDef :=
  fromOracle [
    "Slip Out Fade Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def fdProliferateInstant : CardDef :=
  fromOracle [
    "Proliferate Pulse Fade Test", "{1}{U}", "Instant",
    "Proliferate."
  ]

private def fdPutFadeInstant : CardDef :=
  fromOracle [
    "Renew Fade Test", "{G}", "Instant",
    "Put a fade counter on target creature."
  ]

private def fdRemoveFadeInstant : CardDef :=
  fromOracle [
    "Strip Fade Counter Test", "{B}", "Instant",
    "Remove a fade counter from target creature."
  ]

private def fdRegenInstant : CardDef :=
  fromOracle [
    "Regenerate Fade Test", "{G}", "Instant",
    "Regenerate target creature."
  ]

private def fdSacWatcher : CardDef :=
  fromOracle [
    "Sacrifice Bell Fade Test", "{1}{B}", "Enchantment",
    "Whenever you sacrifice a permanent, you gain 2 life."
  ]

private def fdDiesWatcher : CardDef :=
  fromOracle [
    "Death Bell Fade Test", "{1}{B}", "Enchantment",
    "Whenever a creature you control dies, you gain 3 life."
  ]

private def fdLegendTriggerDoubler : CardDef :=
  fromOracle [
    "Legend Echo Fade Test", "{3}{W}", "Enchantment",
    "If a triggered ability of a legendary creature you control triggers, that ability triggers an additional time."
  ]

private def fdEtbDoubler : CardDef :=
  fromOracle [
    "Panharmonicon Fade Test", "{4}", "Artifact",
    "If a permanent entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fdAttackDoubler : CardDef :=
  fromOracle [
    "Isshin Fade Test", "{3}", "Artifact",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fdReanimateSorcery : CardDef :=
  fromOracle [
    "Zombify Fade Test", "{3}{B}", "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def fdCopyTokenSorcery : CardDef :=
  fromOracle [
    "Quasiduplicate Fade Test", "{1}{U}{U}", "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

private def fdDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Fade Test", "{4}{G}", "Enchantment",
    "If an effect would create one or more tokens under your control, it creates twice that many of those tokens instead.",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def fdClone : CardDef :=
  fromOracle [
    "Clone Fade Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def fdParadoxHaze : CardDef :=
  fromOracle [
    "Paradox Haze Fade Test", "{2}{U}", "Enchantment — Aura",
    "Enchant player",
    "At the beginning of enchanted player's first upkeep each turn, that player gets an additional upkeep step after this step."
  ]

private def fdNestingGrounds : CardDef :=
  fromOracle [
    "Nesting Grounds Fade Test", "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Move a counter from target permanent you control onto a second target permanent. Activate only as a sorcery."
  ]

private def fdCantSacCreatures : CardDef :=
  fromOracle [
    "Sanctuary Seal Fade Test", "{2}{W}", "Enchantment",
    "You can't sacrifice creatures."
  ]

#guard
  -- All Fading cards model cleanly and structurally round-trip via `renderFullOracle`
  fdRoundtripOk fdBlastoderm &&
  fdRoundtripOk fdSkyshroudBehemoth &&
  fdRoundtripOk fdTangleWire &&
  fdRoundtripOk fdParallaxEnch &&
  fdRoundtripOk fdFadingLand &&
  fdRoundtripOk fdFadingZero &&
  fdRoundtripOk fdFadingOne &&
  fdRoundtripOk fdInline &&
  fdRoundtripOk fdDupFading &&
  fdRoundtripOk fdMixedFading &&
  fdRoundtripOk fdFading2And0 &&
  fdRoundtripOk fdFadingAndVanishing &&
  fdRoundtripOk fdFadingAndPrintedFade &&
  fdRoundtripOk fdIndestructibleFading &&
  fdRoundtripOk fdLegendFading &&
  fdRoundtripOk fdTempGrant &&
  fdRoundtripOk fdStaticLord &&
  fdRoundtripOk fdEquipment &&
  fdRoundtripOk fdAura &&
  fdRoundtripOk fdTokenMaker &&
  fdRoundtripOk fdMaxSpeedCard &&
  fdRoundtripOk fdSolvedCase &&
  fdRoundtripOk fdInfinityCard &&
  fdRoundtripOk fdBackupCard &&
  fdRoundtripOk fdPredicateBuff &&
  fdRoundtripOk fdPredicateDepVigilance &&
  fdRoundtripOk fdWithoutCantBlock &&
  fdRoundtripOk fdLoseFading2 &&
  fdRoundtripOk fdCantHaveFading1 &&
  fdRoundtripOk fdNoFadeCountersGlobal &&
  fdRoundtripOk fdPutFadeInstant &&
  fdRoundtripOk fdRemoveFadeInstant &&
  -- Structural AST, CounterKind.fade, CountedKeyword.fading, displayOrder, cumulative, tag matching
  fdBlastoderm.keywords == #[Keyword.shroud, .counted .fading 3] &&
  fdSkyshroudBehemoth.keywords == #[.counted .fading 2] &&
  fdDupFading.keywords == #[.counted .fading 2, .counted .fading 2] &&
  fdMixedFading.keywords == #[.counted .fading 1, .counted .fading 2] &&
  fdFadingZero.keywords == #[.counted .fading 0] &&
  fdInline.keywords == #[Keyword.flying, .counted .fading 2] &&
  CountedKeyword.fading.oracleName == "fading" &&
  CountedKeyword.ofOracle? "fading" == some .fading &&
  CountedKeyword.fading.isCumulative == true &&
  (KeywordAbility.counted .fading 3).isCumulative == true &&
  CountedKeyword.fading.displayOffset == 18 &&
  (KeywordAbility.counted .fading 3).displayOrder == 136 &&
  (KeywordAbility.counted .fading 3).displayOrder < (KeywordAbility.foretell (CostSpec.ofGeneric 1)).displayOrder &&
  KeywordAbility.merge #[.counted .fading 2] #[.counted .fading 2] ==
    #[.counted .fading 2, .counted .fading 2] &&
  (KeywordAbility.counted .fading 0).matchesTag (.param (.counted .fading)) &&
  (KeywordAbility.counted .fading 5).matchesTag (.param (.counted .fading)) &&
  !(KeywordAbility.counted .vanishing 2).matchesTag (.param (.counted .fading)) &&
  -- CR 122.1b: Fade counter is NOT a keyword counter, and parses cleanly via CounterKind.matchPhrase
  CounterKind.fade.oracleName == "fade" &&
  CounterKind.fade.grantedKeyword? == none &&
  CounterKind.all.contains .fade &&
  CounterKind.matchPhrase ["a", "fade", "counter"] == some (1, .fade, 3) &&
  CounterKind.matchPhrase ["3", "fade", "counters"] == some (3, .fade, 3) &&
  CounterKind.all.all (fun ck =>
    match ck.grantedKeyword? with
    | some (.counted .fading _) => false
    | _ => true) &&
  -- Negative parse guards: bare `Fading`, negative, `X`, and English word forms are rejected
  (match parseOracleCard "Bad Bare Fade Test\n{1}{G}\nCreature — Beast\n2/2\nFading" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad Neg Fade Test\n{1}{G}\nCreature — Beast\n2/2\nFading -1" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad X Fade Test\n{1}{G}\nCreature — Beast\n2/2\nFading X" with
   | .error _ => true | .ok _ => false) &&
  (match parseOracleCard "Bad Word Fade Test\n{1}{G}\nCreature — Beast\n2/2\nFading three" with
   | .error _ => true | .ok _ => false) &&
  -- Pure CR 702.32a expansion checks for `Fading 3` and `Fading 0`
  (let exp3 := KeywordAbility.expand (.counted .fading 3)
   let exp0 := KeywordAbility.expand (.counted .fading 0)
   exp3.staticAbilities == #[StaticAbility.entersWithCounters .fade (.const 3)] &&
   exp0.staticAbilities.isEmpty &&
   exp3.triggeredAbilities.size == 1 &&
   exp0.triggeredAbilities == exp3.triggeredAbilities &&
   exp3.activatedAbilities.isEmpty &&
   exp3.specialActions.isEmpty &&
   match exp3.triggeredAbilities[0]? with
   | some ab =>
     ab.word == .at &&
     ab.pattern == .stepBegins .upkeep (.player .you) &&
     ab.interveningIf?.isNone &&
     !ab.pattern.usesLookBack &&
     !ab.pattern.isAttackTrigger &&
     ab.activeZones == #[.battlefield]
   | none => false) &&
  -- Layer 3 HasTextChange identity on `.counted .fading N` (CR 612.1 / 612.2 / 207.2a / 702.1)
  HasTextChange.applyTextChanges
    #[.replaceCreatureType .beast .goblin, .replaceColorWord .green .blue]
    (KeywordAbility.counted .fading 3) == .counted .fading 3 &&
  -- Canonical rendered Oracle lines for Fading forms
  fdBlastoderm.renderFullOracle.contains "Fading 3" &&
  (fdDupFading.renderFullOracle.splitOn "Fading 2").length == 3 &&
  fdTempGrant.renderFullOracle.contains "Creatures you control gain fading 2 until end of turn." &&
  fdPredicateBuff.renderFullOracle.contains "Creatures with fading get +1/+1." &&
  fdLoseFading2.renderFullOracle.contains "Target creature loses fading 2 until end of turn." &&
  fdCantHaveFading1.renderFullOracle.contains "Creatures your opponents control can't have fading 1."

/-! ### 2. CR 702.32a Core ETB & Upkeep Lifecycle, Noncreatures, Tokens, `Fading 0`, Counters & Extra Upkeeps -/

-- 2a. Full *Blastoderm* (`Fading 3`) lifecycle:
-- - Cast enters with 3 fade counters; opponent's upkeep does NOT trigger Fading
-- - Upkeep 1: trigger on stack with priority window before removal -> resolves to 2 fade counters
-- - Upkeep 2 -> 1 fade counter
-- - Upkeep 3 -> removes last fade counter (0 left) and DOES NOT sacrifice (vs. Vanishing CR 702.63a!)
-- - Survives through main phase & opponent's turn at 0 fade counters
-- - Upkeep 4 at 0 fade counters: STILL triggers (no intervening-if), goes on stack, resolves -> sacrifices!
#guard
  let g0 := fdCastToBf fdMain ⟨0⟩ fdBlastoderm
  let blastId := (namedPermanent g0 "Blastoderm Test").id
  let etbOk := (g0.object! blastId).status.fade == 3
  -- Opponent's upkeep does NOT trigger P0's Blastoderm
  let gOppUp := fdAdvanceToUpkeepOf g0 ⟨1⟩
  let oppUpOk := gOppUp.stack.isEmpty && (gOppUp.object! blastId).status.fade == 3
  -- P0's Upkeep 1: priority window before removing fade counter
  let gUp1Stack := fdAdvanceToUpkeepOf gOppUp ⟨0⟩
  let up1StackOk :=
    gUp1Stack.stack.size == 1 &&
    gUp1Stack.pending == .none &&
    (gUp1Stack.object! blastId).status.fade == 3
  let gUp1Done := Idle.settle gUp1Stack 24
  let up1DoneOk :=
    fdBfHas gUp1Done "Blastoderm Test" &&
    (gUp1Done.object! blastId).status.fade == 2
  -- P0's Upkeep 2: 2 -> 1
  let gUp2Done := Idle.settle (fdAdvanceToUpkeepOf gUp1Done ⟨0⟩) 24
  let up2DoneOk :=
    fdBfHas gUp2Done "Blastoderm Test" &&
    (gUp2Done.object! blastId).status.fade == 1
  -- P0's Upkeep 3: 1 -> 0 and STAYS on the battlefield!
  let gUp3Done := Idle.settle (fdAdvanceToUpkeepOf gUp2Done ⟨0⟩) 24
  let up3SurvivesAtZeroOk :=
    fdBfHas gUp3Done "Blastoderm Test" &&
    (gUp3Done.object! blastId).status.fade == 0 &&
    !fdGyHas gUp3Done ⟨0⟩ "Blastoderm Test"
  -- Survives through P0's main phase and P1's upkeep at 0 fade counters
  let gOppUpAtZero := fdAdvanceToUpkeepOf gUp3Done ⟨1⟩
  let survivesThroughTurnOk :=
    fdBfHas gOppUpAtZero "Blastoderm Test" &&
    (gOppUpAtZero.object! blastId).status.fade == 0
  -- P0's Upkeep 4 at 0 fade counters: trigger goes on stack (no intervening-if), then sacrifices!
  let gUp4Stack := fdAdvanceToUpkeepOf gOppUpAtZero ⟨0⟩
  let up4StackOk :=
    gUp4Stack.stack.size == 1 &&
    fdBfHas gUp4Stack "Blastoderm Test"
  let gUp4Done := Idle.settle gUp4Stack 24
  let up4SacrificedOk :=
    !fdBfHas gUp4Done "Blastoderm Test" &&
    fdGyHas gUp4Done ⟨0⟩ "Blastoderm Test"
  etbOk && oppUpOk && up1StackOk && up1DoneOk && up2DoneOk &&
    up3SurvivesAtZeroOk && survivesThroughTurnOk && up4StackOk && up4SacrificedOk

-- 2b. Reanimate (`putOntoBattlefield`), flicker/blink reset (CR 400.7), token creation,
-- noncreature permanents (Artifact, Enchantment, Land), and `Fading 0`
#guard
  -- (i) Reanimating Blastoderm from graveyard puts 3 fade counters on it
  let gRe0 := addToHand (fdEveryColor (addToGraveyard fdMain fdBlastoderm ⟨0⟩) ⟨0⟩ 10) fdReanimateSorcery ⟨0⟩
  let gyBlastId := (namedGraveyardCard gRe0 ⟨0⟩ "Blastoderm Test").id
  let reanCardId := (handCardNamed gRe0 ⟨0⟩ "Zombify Fade Test").id
  let gRe1 := Idle.settle
    (mustApply (mustApply (mustApply gRe0 ⟨0⟩ (.cast reanCardId)) ⟨0⟩ (.target (.card gyBlastId))) ⟨0⟩ .pay) 40
  let reanimateOk :=
    fdBfHas gRe1 "Blastoderm Test" &&
    (namedPermanent gRe1 "Blastoderm Test").status.fade == 3
  -- (ii) Blinking a 0-fade permanent resets it as a new object (CR 400.7) with fresh fade counters!
  let gBl0 := fdCastToBf fdMain ⟨0⟩ fdFadingOne
  let gBlAt0 := Idle.settle (fdAdvanceToUpkeepOf gBl0 ⟨0⟩) 24
  let blId := (namedPermanent gBlAt0 "Fleeting Beast Test").id
  let gBl1 := addToHand (fdEveryColor gBlAt0 ⟨0⟩ 10) fdBlinkInstant ⟨0⟩
  let blinkCardId := (handCardNamed gBl1 ⟨0⟩ "Ephemerate Fade Test").id
  let gBl2 := Idle.settle
    (mustApply (mustApply (mustApply gBl1 ⟨0⟩ (.cast blinkCardId)) ⟨0⟩ (.target (.permanent blId))) ⟨0⟩ .pay) 40
  let blinkResetOk :=
    (gBlAt0.object! blId).status.fade == 0 &&
    fdBfHas gBl2 "Fleeting Beast Test" &&
    (namedPermanent gBl2 "Fleeting Beast Test").id != blId &&
    (namedPermanent gBl2 "Fleeting Beast Test").status.fade == 1
  -- (iii) Token created with `Fading 2` enters with 2 fade counters, ticks down, and sacrifices at 0!
  let gTok0 := fdCastToBf fdMain ⟨0⟩ fdTokenMaker
  let tokObj := (gTok0.battlefield.find? fun o => o.printed.isToken && o.name == "Beast").get!
  let gTokUp1 := Idle.settle (fdAdvanceToUpkeepOf gTok0 ⟨0⟩) 24
  let gTokUp2 := Idle.settle (fdAdvanceToUpkeepOf gTokUp1 ⟨0⟩) 24
  let gTokUp3 := Idle.settle (fdAdvanceToUpkeepOf gTokUp2 ⟨0⟩) 24
  let tokenOk :=
    tokObj.status.fade == 2 &&
    (gTokUp1.object! tokObj.id).status.fade == 1 &&
    (gTokUp2.object! tokObj.id).status.fade == 0 &&
    (gTokUp3.findObject? tokObj.id).all (fun o => !o.isOnBattlefield)
  -- (iv) Noncreature permanents: Artifact (`Tangle Wire`, Fading 4), Enchantment (`Parallax Shrine`,
  -- Fading 5 + remove-a-fade-counter activation), and Land (`Fading Spire`, Fading 1)
  let gArt := fdCastToBf fdMain ⟨0⟩ fdTangleWire
  let gEnch0 := fdCastToBf fdMain ⟨0⟩ fdParallaxEnch
  let enchId := (namedPermanent gEnch0 "Parallax Shrine Test").id
  -- Activating "Remove a fade counter from Parallax Shrine Test: You gain 1 life." 5 times removes
  -- all 5 fade counters WITHOUT immediately sacrificing it; next upkeep then sacrifices it!
  let gEnchDrain := Id.run do
    let mut g := gEnch0
    for _ in [0:5] do
      let gAct := mustApply g ⟨0⟩ (.activate enchId 0)
      g := Idle.settle (if gAct.pending != .none then mustApply gAct ⟨0⟩ .pay else gAct) 24
    return g
  let gEnchUp := Idle.settle (fdAdvanceToUpkeepOf gEnchDrain ⟨0⟩) 24
  let gLand0 := addToHand fdMain fdFadingLand ⟨0⟩
  let landCardId := (handCardNamed gLand0 ⟨0⟩ "Fading Spire Test").id
  let gLand1 := Idle.settle (mustApply gLand0 ⟨0⟩ (.playLand landCardId)) 24
  let gLandUp1 := Idle.settle (fdAdvanceToUpkeepOf gLand1 ⟨0⟩) 24
  let gLandUp2 := Idle.settle (fdAdvanceToUpkeepOf gLandUp1 ⟨0⟩) 24
  let noncreatureOk :=
    (namedPermanent gArt "Tangle Wire Test").status.fade == 4 &&
    (namedPermanent gEnch0 "Parallax Shrine Test").status.fade == 5 &&
    fdBfHas gEnchDrain "Parallax Shrine Test" &&
    (gEnchDrain.object! enchId).status.fade == 0 &&
    !fdBfHas gEnchUp "Parallax Shrine Test" &&
    fdGyHas gEnchUp ⟨0⟩ "Parallax Shrine Test" &&
    (namedPermanent gLand1 "Fading Spire Test").status.fade == 1 &&
    fdBfHas gLandUp1 "Fading Spire Test" &&
    (namedPermanent gLandUp1 "Fading Spire Test").status.fade == 0 &&
    !fdBfHas gLandUp2 "Fading Spire Test" &&
    fdGyHas gLandUp2 ⟨0⟩ "Fading Spire Test"
  -- (v) `Fading 0`: puts no fade counters (CR 702.32a with `N = 0`), so *Doc Samson* &
  -- *Doubling Season*'s `"one or more"` conditions do not apply; sacrifices on first upkeep unless
  -- given a fade counter beforehand!
  let gZ0 := fdCastToBf (addPermanent (addPermanent fdMain fdDocSamson ⟨0⟩ ⟨0⟩) fdDoublingSeason ⟨0⟩ ⟨0⟩)
    ⟨0⟩ fdFadingZero
  let zId := (namedPermanent gZ0 "Ephemeral Wisp Test").id
  let gZUpSac := Idle.settle (fdAdvanceToUpkeepOf gZ0 ⟨0⟩) 24
  let gZSaveBase := fdCastToBf fdMain ⟨0⟩ fdFadingZero
  let zSaveId := (namedPermanent gZSaveBase "Ephemeral Wisp Test").id
  let gZSave0 := gZSaveBase.recordPutCounters zSaveId .fade 1
  let gZSaveUp := Idle.settle (fdAdvanceToUpkeepOf gZSave0 ⟨0⟩) 24
  let fadingZeroOk :=
    (gZ0.object! zId).status.fade == 0 &&
    !fdBfHas gZUpSac "Ephemeral Wisp Test" &&
    fdGyHas gZUpSac ⟨0⟩ "Ephemeral Wisp Test" &&
    fdBfHas gZSaveUp "Ephemeral Wisp Test" &&
    (gZSaveUp.object! zSaveId).status.fade == 0
  reanimateOk && blinkResetOk && tokenOk && noncreatureOk && fadingZeroOk

-- 2c. Counter manipulation (Proliferate, Nesting Grounds, mid-stack add/remove fade counter,
-- non-fade counter independence, Fading + Vanishing coexistence), sacrifice vs. destroy
-- (Indestructible, Shield, Regeneration, `cantSacrificeObject`, sacrifice/dies triggers), and *Paradox Haze*
#guard
  -- (i) Proliferate adds a fade counter, extending lifetime
  let gPr0 := addToHand (fdEveryColor (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩ 10) fdProliferateInstant ⟨0⟩
  let prId := (namedPermanent gPr0 "Fleeting Beast Test").id
  let prSpellId := (handCardNamed gPr0 ⟨0⟩ "Proliferate Pulse Fade Test").id
  let gPrCast := mustApply (mustApply gPr0 ⟨0⟩ (.cast prSpellId)) ⟨0⟩ .pay
  let gPrPrompt := fdResolveTopToPrompt gPrCast
  let gPrDone :=
    match gPrPrompt.pending with
    | .chooseProliferate p _ => Idle.settle (mustApply gPrPrompt p (.targets #[.permanent prId])) 24
    | _ => gPrPrompt
  let proliferateOk := (gPrDone.object! prId).status.fade == 2
  -- (ii) Adding a fade counter in response to a 0-fade upkeep trigger saves it!
  let gAddR0 := Idle.settle (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩) 24
  let addRId := (namedPermanent gAddR0 "Fleeting Beast Test").id
  let gAddRUp := addToHand (fdEveryColor (fdAdvanceToUpkeepOf gAddR0 ⟨0⟩) ⟨0⟩ 10) fdPutFadeInstant ⟨0⟩
  let putSpellId := (handCardNamed gAddRUp ⟨0⟩ "Renew Fade Test").id
  let gAddRDone := Idle.settle
    (mustApply (mustApply (mustApply gAddRUp ⟨0⟩ (.cast putSpellId)) ⟨0⟩ (.target (.permanent addRId))) ⟨0⟩ .pay) 40
  let addInResponseSavesOk :=
    fdBfHas gAddRDone "Fleeting Beast Test" &&
    (gAddRDone.object! addRId).status.fade == 0
  -- (iii) Removing the last fade counter in response to upkeep trigger causes sacrifice on resolution!
  let gRemR0 := fdCastToBf fdMain ⟨0⟩ fdFadingOne
  let remRId := (namedPermanent gRemR0 "Fleeting Beast Test").id
  let gRemRUp := addToHand (fdEveryColor (fdAdvanceToUpkeepOf gRemR0 ⟨0⟩) ⟨0⟩ 10) fdRemoveFadeInstant ⟨0⟩
  let remSpellId := (handCardNamed gRemRUp ⟨0⟩ "Strip Fade Counter Test").id
  let gRemRDone := Idle.settle
    (mustApply (mustApply (mustApply gRemRUp ⟨0⟩ (.cast remSpellId)) ⟨0⟩ (.target (.permanent remRId))) ⟨0⟩ .pay) 40
  let removeInResponseKillsOk :=
    !fdBfHas gRemRDone "Fleeting Beast Test" &&
    fdGyHas gRemRDone ⟨0⟩ "Fleeting Beast Test"
  -- (iv) Non-fade counters (+1/+1, charge, time) do NOT satisfy Fading and stay untouched!
  let gOther0 := fdCastToBf fdMain ⟨0⟩ fdFadingOne
  let otherId := (namedPermanent gOther0 "Fleeting Beast Test").id
  let gOther1 := ((gOther0.recordPutCounters otherId .plusOnePlusOne 2).recordPutCounters otherId .charge 1).recordPutCounters otherId .time 3
  let gOtherUp1 := Idle.settle (fdAdvanceToUpkeepOf gOther1 ⟨0⟩) 24
  let gOtherUp2 := Idle.settle (fdAdvanceToUpkeepOf gOtherUp1 ⟨0⟩) 24
  let otherCountersOk :=
    (gOtherUp1.object! otherId).status.fade == 0 &&
    (gOtherUp1.object! otherId).status.plusOnePlusOne == 2 &&
    (gOtherUp1.object! otherId).status.charge == 1 &&
    (gOtherUp1.object! otherId).status.time == 3 &&
    !fdBfHas gOtherUp2 "Fleeting Beast Test"
  -- (v) Fading 2 + Vanishing 2 coexistence: enters with 2 fade AND 2 time counters; upkeep removes 1 of each!
  let gFV0 := fdCastToBf fdMain ⟨0⟩ fdFadingAndVanishing
  let fvId := (namedPermanent gFV0 "Chrono-Fade Beast Test").id
  let gFVUp1 := Idle.settle (fdAdvanceToUpkeepOf gFV0 ⟨0⟩) 40
  -- On Upkeep 2: Vanishing removes last time counter and triggers sacrifice (CR 702.63a) while Fading removes last fade!
  let gFVUp2 := Idle.settle (fdAdvanceToUpkeepOf gFVUp1 ⟨0⟩) 40
  let fadingVanishingOk :=
    (gFV0.object! fvId).status.fade == 2 &&
    (gFV0.object! fvId).status.time == 2 &&
    fdBfHas gFVUp1 "Chrono-Fade Beast Test" &&
    (gFVUp1.object! fvId).status.fade == 1 &&
    (gFVUp1.object! fvId).status.time == 1 &&
    !fdBfHas gFVUp2 "Chrono-Fade Beast Test"
  -- (vi) Sacrifice bypasses Indestructible, Shield counters, and Regeneration, fires sac & dies watchers,
  -- and respects `cantSacrificeObject` (Quark, Humble Proprietor)!
  let gInd0 := addPermanent (addPermanent (fdCastToBf fdMain ⟨0⟩ fdIndestructibleFading) fdSacWatcher ⟨0⟩ ⟨0⟩)
    fdDiesWatcher ⟨0⟩ ⟨0⟩
  let indId := (namedPermanent gInd0 "Iron-Fade Golem Test").id
  let gInd1 := gInd0.recordPutCounters indId .shield 2
  let gIndUp1 := Idle.settle (fdAdvanceToUpkeepOf gInd1 ⟨0⟩) 24
  let gIndUp2Stack := addToHand (fdEveryColor (fdAdvanceToUpkeepOf gIndUp1 ⟨0⟩) ⟨0⟩ 10) fdRegenInstant ⟨0⟩
  let regSpellId := (handCardNamed gIndUp2Stack ⟨0⟩ "Regenerate Fade Test").id
  let lifeBefore := (gIndUp2Stack.player ⟨0⟩).life
  let gIndUp2Done := Idle.settle
    (mustApply (mustApply (mustApply gIndUp2Stack ⟨0⟩ (.cast regSpellId)) ⟨0⟩ (.target (.permanent indId))) ⟨0⟩ .pay) 40
  let sacBypassesDestroyProtOk :=
    !fdBfHas gIndUp2Done "Iron-Fade Golem Test" &&
    fdGyHas gIndUp2Done ⟨0⟩ "Iron-Fade Golem Test" &&
    (gIndUp2Done.player ⟨0⟩).life == lifeBefore + 5
  -- `cantSacrificeObject` prevents sacrificing the permanent -> survives at 0 fade counters!
  let gQuark0 := addPermanent (fdCastToBf fdMain ⟨0⟩ fdFadingZero) fdCantSacCreatures ⟨0⟩ ⟨0⟩
  let gQuarkUp := Idle.settle (fdAdvanceToUpkeepOf gQuark0 ⟨0⟩) 24
  let cantSacOk :=
    fdBfHas gQuarkUp "Ephemeral Wisp Test" &&
    (namedPermanent gQuarkUp "Ephemeral Wisp Test").status.fade == 0
  -- (vii) Extra upkeep (*Paradox Haze*): triggers in BOTH upkeeps of the same turn -> 3 -> 1 in one turn!
  let gPh0 := fdCastToBf fdMain ⟨0⟩ fdBlastoderm
  let phBlastId := (namedPermanent gPh0 "Blastoderm Test").id
  let gPh1 := addToHand (fdEveryColor gPh0 ⟨0⟩ 10) fdParadoxHaze ⟨0⟩
  let phCardId := (handCardNamed gPh1 ⟨0⟩ "Paradox Haze Fade Test").id
  let gPh2 := Idle.settle
    (mustApply (mustApply (mustApply gPh1 ⟨0⟩ (.cast phCardId)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let gPhAfterMain := fdAdvanceToMainOf gPh2 ⟨0⟩
  let paradoxHazeOk := (gPhAfterMain.object! phBlastId).status.fade == 1
  -- (viii) *Nesting Grounds* moves a fade counter onto a 0-fade permanent, saving it!
  let gNg0 := addPermanent (fdCastToBf (fdCastToBf fdMain ⟨0⟩ fdSkyshroudBehemoth) ⟨0⟩ fdFadingZero)
    fdNestingGrounds ⟨0⟩ ⟨0⟩
  let ngSrcId := (namedPermanent gNg0 "Skyshroud Behemoth Test").id
  let ngDstId := (namedPermanent gNg0 "Ephemeral Wisp Test").id
  let ngLandId := (namedPermanent gNg0 "Nesting Grounds Fade Test").id
  let gNgAct := fdEveryColor gNg0 ⟨0⟩ 5
  -- Nesting Grounds ability 0 is `{T}: Add {C}.`, ability 1 is `{1}, {T}: Move a counter from target permanent you control onto a second target permanent.`
  let gNg1 := mustApply gNgAct ⟨0⟩ (.activate ngLandId 1)
  let gNg2 := mustApply gNg1 ⟨0⟩ (.target (.permanent ngSrcId))
  let gNg3 := mustApply gNg2 ⟨0⟩ (.target (.permanent ngDstId))
  let gNg4 := Idle.settle (mustApply gNg3 ⟨0⟩ .pay) 24
  let gNgUp := Idle.settle (fdAdvanceToUpkeepOf gNg4 ⟨0⟩) 24
  let nestingGroundsOk :=
    (gNg4.object! ngSrcId).status.fade == 1 &&
    (gNg4.object! ngDstId).status.fade == 1 &&
    fdBfHas gNgUp "Ephemeral Wisp Test" &&
    (gNgUp.object! ngDstId).status.fade == 0
  proliferateOk && addInResponseSavesOk && removeInResponseKillsOk && otherCountersOk &&
    fadingVanishingOk && sacBypassesDestroyProtOk && cantSacOk && paradoxHazeOk && nestingGroundsOk

/-! ### 3. Official CR 707.5 *Clone* + *Skyshroud Behemoth* Example, CR 614.12 & CR 616.1 Replacements -/

#guard
  -- (i) Official CR 707.5 Example: Clone entering as a copy of Skyshroud Behemoth (`Fading 2` + enters tapped)
  -- enters tapped with 2 fade counters!
  let gCl0 := fdCastToBf fdMain ⟨0⟩ fdSkyshroudBehemoth
  let sbId := (namedPermanent gCl0 "Skyshroud Behemoth Test").id
  let gCl1 := addToHand (fdEveryColor gCl0 ⟨0⟩ 10) fdClone ⟨0⟩
  let cloneCardId := (handCardNamed gCl1 ⟨0⟩ "Clone Fade Test").id
  let gClCast := mustApply (mustApply gCl1 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gClPrompt := fdResolveTopToPrompt gClCast
  let gClDone : Game :=
    match gClPrompt.pending with
    | .chooseReplacement p opts =>
      let copyRid := (opts.find? fun (r : ReplacementId) =>
        r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some sbId).getD opts[0]!
      Idle.settle (mustApply gClPrompt p (.chooseReplacement copyRid)) 24
    | _ => gClPrompt
  let cloneObjs := gClDone.battlefield.filter (fun (o : GameObject) => o.name == "Skyshroud Behemoth Test" && o.id != sbId)
  let cloneExampleOk :=
    (gCl0.object! sbId).status.tapped &&
    (gCl0.object! sbId).status.fade == 2 &&
    cloneObjs.size == 1 &&
    cloneObjs[0]!.status.tapped &&
    cloneObjs[0]!.status.fade == 2
  -- (ii) CR 614.12 *Humility*: creature with `Fading 3` loses abilities before entering -> 0 fade counters!
  let gHum := fdCastToBf (addPermanent fdMain fdHumility ⟨0⟩ ⟨0⟩) ⟨0⟩ fdBlastoderm
  let humilityEtbOk := (namedPermanent gHum "Blastoderm Test").status.fade == 0
  -- (iii) CR 614.12 static grant: `"Creatures you control have fading 2."` makes entering vanilla Bear
  -- enter with 2 fade counters!
  let gGrantEtb := fdCastToBf (addPermanent fdMain fdStaticLord ⟨0⟩ ⟨0⟩) ⟨0⟩ fdVanilla22
  let grantEtbOk := (namedPermanent gGrantEtb "Vanilla Bear Fade Test").status.fade == 2
  -- (iv) CR 616.1 *Doubling Season*: `Fading 2` enters with 4 fade counters!
  let gDs := fdCastToBf (addPermanent fdMain fdDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ fdSkyshroudBehemoth
  let doublingOk := (namedPermanent gDs "Skyshroud Behemoth Test").status.fade == 4
  -- (v) CR 616.1 *Doc Samson* (`+1` extra counter of any kind): `Fading 2` enters with 3 fade counters!
  let gSamson := fdCastToBf (addPermanent fdMain fdDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ fdSkyshroudBehemoth
  let samsonOk := (namedPermanent gSamson "Skyshroud Behemoth Test").status.fade == 3
  -- (vi) Non-commuting CR 616.1 ordering: *Doubling Season* (×2) + *Doc Samson* (+1) on `Fading 2`:
  -- choosing ×2 first gives 2*2+1 = 5; choosing +1 first gives (2+1)*2 = 6!
  let gNc0 := addToHand (fdEveryColor (addPermanent (addPermanent fdMain fdDoublingSeason ⟨0⟩ ⟨0⟩)
    fdDocSamson ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) fdSkyshroudBehemoth ⟨0⟩
  let sbCardId := (handCardNamed gNc0 ⟨0⟩ "Skyshroud Behemoth Test").id
  let gNcPrompt := fdResolveTopToPrompt (mustApply (mustApply gNc0 ⟨0⟩ (.cast sbCardId)) ⟨0⟩ .pay)
  let nonCommutingOk :=
    match gNcPrompt.pending with
    | .chooseReplacement p opts =>
      if opts.size == 2 then
        let res0 := Idle.settle (mustApply gNcPrompt p (.chooseReplacement opts[0]!)) 24
        let res1 := Idle.settle (mustApply gNcPrompt p (.chooseReplacement opts[1]!)) 24
        let c0 := (namedPermanent res0 "Skyshroud Behemoth Test").status.fade
        let c1 := (namedPermanent res1 "Skyshroud Behemoth Test").status.fade
        (c0 == 5 && c1 == 6) || (c0 == 6 && c1 == 5)
      else false
    | _ => false
  -- (vii) CR 101.2 `cantHaveCountersPutOn`: both all-counters and fade-only prevention yield 0 fade
  -- counters on ETB, causing sacrifice at first upkeep!
  let gSol := fdCastToBf (addPermanent fdMain fdNoCountersGlobal ⟨0⟩ ⟨0⟩) ⟨0⟩ fdBlastoderm
  let gSolUp := Idle.settle (fdAdvanceToUpkeepOf gSol ⟨0⟩) 24
  let gNoFade := fdCastToBf (addPermanent fdMain fdNoFadeCountersGlobal ⟨0⟩ ⟨0⟩) ⟨0⟩ fdBlastoderm
  let cantPutOk :=
    (namedPermanent gSol "Blastoderm Test").status.fade == 0 &&
    !fdBfHas gSolUp "Blastoderm Test" &&
    (namedPermanent gNoFade "Blastoderm Test").status.fade == 0
  -- (viii) `Fading 2` + printed `"enters with a fade counter on it"` do NOT collide on `ReplacementId` -> 3!
  let gCoex := fdCastToBf fdMain ⟨0⟩ fdFadingAndPrintedFade
  let coexOk := (namedPermanent gCoex "Extra-Fade Beast Test").status.fade == 3
  -- (ix) Printed `Fading 3` + static lord `Fading 2` -> enters with 5 fade counters & 2 triggers per upkeep!
  let gPrintPlusLord := fdCastToBf (addPermanent fdMain fdStaticLord ⟨0⟩ ⟨0⟩) ⟨0⟩ fdBlastoderm
  let plId := (namedPermanent gPrintPlusLord "Blastoderm Test").id
  let gPrintPlusLordUp1 := Idle.settle (fdAdvanceToUpkeepOf gPrintPlusLord ⟨0⟩) 30
  let printPlusLordOk :=
    (gPrintPlusLord.object! plId).status.fade == 5 &&
    (gPrintPlusLordUp1.object! plId).status.fade == 3
  -- (x) CR 614.12 + CR 702.178a: `Max speed — Fading 2` enters with 2 fade counters when speed == 4,
  -- and 0 fade counters when speed != 4!
  let gMsNoSpeed := fdCastToBf fdMain ⟨0⟩ fdMaxSpeedCard
  let gMsBase4 : Game := { fdMain with players := fdMain.players.map fun (pl : Player) =>
    if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl }
  let gMsAt4 := fdCastToBf gMsBase4 ⟨0⟩ fdMaxSpeedCard
  let maxSpeedEtbOk :=
    (namedPermanent gMsNoSpeed "Speed Fader Test").status.fade == 0 &&
    (namedPermanent gMsAt4 "Speed Fader Test").status.fade == 2
  cloneExampleOk && humilityEtbOk && grantEtbOk && doublingOk && samsonOk &&
    nonCommutingOk && cantPutOk && coexOk && printPlusLordOk && maxSpeedEtbOk

/-! ### 4. CR 113.2c Cumulative Multiple Instances & Mid-Stack Edge Cases -/

#guard
  -- (i) Printed duplicate `Fading 2` + `Fading 2`: enters with 4 fade counters; 2 triggers per upkeep!
  let gDup0 := fdCastToBf fdMain ⟨0⟩ fdDupFading
  let dupId := (namedPermanent gDup0 "Twin-Fade Beast Test").id
  let gDupUp1 := fdAdvanceToUpkeepOf gDup0 ⟨0⟩
  let gDupUp1Done := Idle.settle gDupUp1 30
  let gDupUp2Done := Idle.settle (fdAdvanceToUpkeepOf gDupUp1Done ⟨0⟩) 30
  let gDupUp3Done := Idle.settle (fdAdvanceToUpkeepOf gDupUp2Done ⟨0⟩) 30
  let dupOk :=
    (gDup0.object! dupId).status.fade == 4 &&
    (gDupUp1Done.object! dupId).status.fade == 2 &&
    fdBfHas gDupUp2Done "Twin-Fade Beast Test" &&
    (gDupUp2Done.object! dupId).status.fade == 0 &&
    !fdBfHas gDupUp3Done "Twin-Fade Beast Test" &&
    fdGyHas gDupUp3Done ⟨0⟩ "Twin-Fade Beast Test"
  -- (ii) Mixed `Fading 1` + `Fading 2`: enters with 3 fade counters; Upkeep 1 -> 1; Upkeep 2 removes
  -- last fade counter on 1st trigger, then 2nd trigger can't remove one and sacrifices!
  let gMix0 := fdCastToBf fdMain ⟨0⟩ fdMixedFading
  let mixId := (namedPermanent gMix0 "Split-Fade Beast Test").id
  let gMixUp1 := Idle.settle (fdAdvanceToUpkeepOf gMix0 ⟨0⟩) 30
  let gMixUp2 := Idle.settle (fdAdvanceToUpkeepOf gMixUp1 ⟨0⟩) 30
  -- Combined with Doubling Season: (1 + 2) * 2 = 6 fade counters!
  let gMixDs := fdCastToBf (addPermanent fdMain fdDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ fdMixedFading
  let mixedOk :=
    (gMix0.object! mixId).status.fade == 3 &&
    fdBfHas gMixUp1 "Split-Fade Beast Test" &&
    (gMixUp1.object! mixId).status.fade == 1 &&
    !fdBfHas gMixUp2 "Split-Fade Beast Test" &&
    (namedPermanent gMixDs "Split-Fade Beast Test").status.fade == 6
  -- (iii) `Fading 2` + `Fading 0`: enters with 2 fade counters, 2 triggers -> Upkeep 1 drains to 0
  -- (survives!), Upkeep 2 sacrifices!
  let gF20 := fdCastToBf fdMain ⟨0⟩ fdFading2And0
  let f20Id := (namedPermanent gF20 "Hollow-Fade Beast Test").id
  let gF20Up1 := Idle.settle (fdAdvanceToUpkeepOf gF20 ⟨0⟩) 30
  let gF20Up2 := Idle.settle (fdAdvanceToUpkeepOf gF20Up1 ⟨0⟩) 30
  let fading2And0Ok :=
    (gF20.object! f20Id).status.fade == 2 &&
    fdBfHas gF20Up1 "Hollow-Fade Beast Test" &&
    (gF20Up1.object! f20Id).status.fade == 0 &&
    !fdBfHas gF20Up2 "Hollow-Fade Beast Test"
  -- (iv) *Stifle* countering a Fading upkeep trigger preserves fade counter (or saves at 0 fade);
  -- with 2 instances (*Twin-Fade*), countering 1 trigger still lets the 2nd resolve (4 -> 3)!
  let gSt0 := addToHand (fdEveryColor (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingZero) ⟨0⟩) ⟨0⟩ 10)
    fdStifle ⟨0⟩
  let stTrigId := gSt0.stack[0]!.objectId
  let stCardId := (handCardNamed gSt0 ⟨0⟩ "Stifle Fade Test").id
  let gStDone := Idle.settle
    (mustApply (mustApply (mustApply gSt0 ⟨0⟩ (.cast stCardId)) ⟨0⟩ (.target (.card stTrigId))) ⟨0⟩ .pay) 30
  let gStDup0 := fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdDupFading) ⟨0⟩
  let gStDupStacked :=
    match gStDup0.pending with
    | .chooseTriggerToStack _ =>
      let s1 := applyIdle gStDup0
      match s1.pending with
      | .chooseTriggerToStack _ => applyIdle s1
      | _ => s1
    | _ => gStDup0
  let gStDup1 := addToHand (fdEveryColor gStDupStacked ⟨0⟩ 10) fdStifle ⟨0⟩
  let dupTopTrigId := gStDup1.stack.back!.objectId
  let stDupCardId := (handCardNamed gStDup1 ⟨0⟩ "Stifle Fade Test").id
  let gStDupDone := Idle.settle
    (mustApply (mustApply (mustApply gStDup1 ⟨0⟩ (.cast stDupCardId)) ⟨0⟩ (.target (.card dupTopTrigId))) ⟨0⟩ .pay) 30
  let stifleOk :=
    fdBfHas gStDone "Ephemeral Wisp Test" &&
    gStDupStacked.stack.size == 2 &&
    (namedPermanent gStDupDone "Twin-Fade Beast Test").status.fade == 3
  -- (v) CR 113.7a: losing all abilities mid-stack while upkeep trigger is on stack STILL resolves it!
  let gLose0 := addToHand (fdEveryColor (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩) ⟨0⟩ 10)
    fdLoseAllInstant ⟨0⟩
  let losePermId := (namedPermanent gLose0 "Fleeting Beast Test").id
  let loseCardId := (handCardNamed gLose0 ⟨0⟩ "Humbling Bolt Fade Test").id
  let gLoseDone := Idle.settle
    (mustApply (mustApply (mustApply gLose0 ⟨0⟩ (.cast loseCardId)) ⟨0⟩ (.target (.permanent losePermId))) ⟨0⟩ .pay) 30
  let gLose0Sac := addToHand (fdEveryColor (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingZero) ⟨0⟩) ⟨0⟩ 10)
    fdLoseAllInstant ⟨0⟩
  let loseSacPermId := (namedPermanent gLose0Sac "Ephemeral Wisp Test").id
  let loseSacCardId := (handCardNamed gLose0Sac ⟨0⟩ "Humbling Bolt Fade Test").id
  let gLoseSacDone := Idle.settle
    (mustApply (mustApply (mustApply gLose0Sac ⟨0⟩ (.cast loseSacCardId)) ⟨0⟩ (.target (.permanent loseSacPermId))) ⟨0⟩ .pay) 30
  let abilityLossMidStackOk :=
    (gLoseDone.object! losePermId).status.fade == 0 &&
    !fdBfHas gLoseSacDone "Ephemeral Wisp Test"
  -- (vi) CR 701.21a mid-stack control change:
  -- (a) With 1 fade counter: P1 steals it while P0's upkeep trigger is on stack -> trigger STILL removes
  --     the fade counter (0 left), permanent stays under P1's control!
  -- (b) With 0 fade counters: P1 steals it while P0's upkeep trigger is on stack -> P0 can't remove a fade
  --     counter AND can't sacrifice a permanent P1 controls (CR 701.21a) -> permanent SURVIVES under P1!
  --     Then on P1's upkeep, P1's own Fading trigger sacrifices it to P0's (owner's) graveyard!
  let gCtrlA0 := fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩
  let ctrlAId := (namedPermanent gCtrlA0 "Fleeting Beast Test").id
  let gCtrlA1 := addToHand (fdEveryColor (mustApply gCtrlA0 ⟨0⟩ .pass) ⟨1⟩ 10) fdStealInstant ⟨1⟩
  let stealAId := (handCardNamed gCtrlA1 ⟨1⟩ "Act of Control Fade Test").id
  let gCtrlADone := Idle.settle
    (mustApply (mustApply (mustApply gCtrlA1 ⟨1⟩ (.cast stealAId)) ⟨1⟩ (.target (.permanent ctrlAId))) ⟨1⟩ .pay) 30
  let gCtrlB0 := fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingZero) ⟨0⟩
  let ctrlBId := (namedPermanent gCtrlB0 "Ephemeral Wisp Test").id
  let gCtrlB1 := addToHand (fdEveryColor (mustApply gCtrlB0 ⟨0⟩ .pass) ⟨1⟩ 10) fdStealInstant ⟨1⟩
  let stealBId := (handCardNamed gCtrlB1 ⟨1⟩ "Act of Control Fade Test").id
  let gCtrlBDone := Idle.settle
    (mustApply (mustApply (mustApply gCtrlB1 ⟨1⟩ (.cast stealBId)) ⟨1⟩ (.target (.permanent ctrlBId))) ⟨1⟩ .pay) 30
  let gCtrlBOppUp := Idle.settle (fdAdvanceToUpkeepOf gCtrlBDone ⟨1⟩) 30
  -- (c) Stolen BEFORE upkeep: P0 owns it, P1 controls it -> does NOT trigger on P0's upkeep, DOES trigger
  --     on P1's upkeep, and when sacrificed at 0 goes to P0's (owner's) graveyard (CR 400.3 / 701.21a)!
  let gStolen0 := fdCastToBf fdMain ⟨0⟩ fdFadingOne
  let stolenId := (namedPermanent gStolen0 "Fleeting Beast Test").id
  let gStolen1 := addToHand (fdEveryColor (mustApply gStolen0 ⟨0⟩ .pass) ⟨1⟩ 10) fdStealInstant ⟨1⟩
  let stealPreId := (handCardNamed gStolen1 ⟨1⟩ "Act of Control Fade Test").id
  let gStolen2 := Idle.settle
    (mustApply (mustApply (mustApply gStolen1 ⟨1⟩ (.cast stealPreId)) ⟨1⟩ (.target (.permanent stolenId))) ⟨1⟩ .pay) 30
  let gStolenP1Up := Idle.settle (fdAdvanceToUpkeepOf gStolen2 ⟨1⟩) 24
  let gStolenP0Up := fdAdvanceToUpkeepOf gStolenP1Up ⟨0⟩
  let gStolenP1Up2 := Idle.settle (fdAdvanceToUpkeepOf gStolenP0Up ⟨1⟩) 24
  let midStackControlChangeOk :=
    fdBfHas gCtrlADone "Fleeting Beast Test" &&
    gCtrlADone.controllerOf (gCtrlADone.object! ctrlAId) == some ⟨1⟩ &&
    (gCtrlADone.object! ctrlAId).status.fade == 0 &&
    fdBfHas gCtrlBDone "Ephemeral Wisp Test" &&
    gCtrlBDone.controllerOf (gCtrlBDone.object! ctrlBId) == some ⟨1⟩ &&
    !fdBfHas gCtrlBOppUp "Ephemeral Wisp Test" &&
    fdGyHas gCtrlBOppUp ⟨0⟩ "Ephemeral Wisp Test" &&
    (gStolenP1Up.object! stolenId).status.fade == 0 &&
    gStolenP0Up.stack.isEmpty &&
    !fdBfHas gStolenP1Up2 "Fleeting Beast Test" &&
    fdGyHas gStolenP1Up2 ⟨0⟩ "Fleeting Beast Test" &&
    !fdGyHas gStolenP1Up2 ⟨1⟩ "Fleeting Beast Test"
  -- (vii) CR 400.7 bounce & blink mid-stack, CR 702.26b phasing out mid-stack, and non-battlefield guards
  let gBnc0 := addToHand (fdEveryColor (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingZero) ⟨0⟩) ⟨0⟩ 10)
    fdBounceInstant ⟨0⟩
  let bncId := (namedPermanent gBnc0 "Ephemeral Wisp Test").id
  let bncCardId := (handCardNamed gBnc0 ⟨0⟩ "Unsummon Fade Test").id
  let gBncDone := Idle.settle
    (mustApply (mustApply (mustApply gBnc0 ⟨0⟩ (.cast bncCardId)) ⟨0⟩ (.target (.permanent bncId))) ⟨0⟩ .pay) 30
  let gBlk0 := addToHand (fdEveryColor (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩) ⟨0⟩ 10)
    fdBlinkInstant ⟨0⟩
  let blkId := (namedPermanent gBlk0 "Fleeting Beast Test").id
  let blkCardId := (handCardNamed gBlk0 ⟨0⟩ "Ephemerate Fade Test").id
  let gBlkDone := Idle.settle
    (mustApply (mustApply (mustApply gBlk0 ⟨0⟩ (.cast blkCardId)) ⟨0⟩ (.target (.permanent blkId))) ⟨0⟩ .pay) 30
  let gPhs0 := addToHand (fdEveryColor (fdAdvanceToUpkeepOf (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩) ⟨0⟩ 10)
    fdPhaseOutInstant ⟨0⟩
  let phsId := (namedPermanent gPhs0 "Fleeting Beast Test").id
  let phsCardId := (handCardNamed gPhs0 ⟨0⟩ "Slip Out Fade Test").id
  let gPhsDone := Idle.settle
    (mustApply (mustApply (mustApply gPhs0 ⟨0⟩ (.cast phsCardId)) ⟨0⟩ (.target (.permanent phsId))) ⟨0⟩ .pay) 30
  -- Next P0 untap phases it back in with its 1 fade counter intact, then that upkeep removes 1 -> 0!
  let gPhsNextUp := fdAdvanceToUpkeepOf gPhsDone ⟨0⟩
  let gPhsNextDone := Idle.settle gPhsNextUp 30
  -- Non-battlefield zones (hand, graveyard, exile) never trigger Fading at upkeep
  let gNonBf0 := addToGraveyard (addToHand fdMain fdFadingZero ⟨0⟩) fdFadingOne ⟨0⟩
  let gNonBf1 := insertObject gNonBf0 fdBlastoderm ⟨0⟩ .exile
  let gNonBfUp := fdAdvanceToUpkeepOf gNonBf1 ⟨0⟩
  let midStackZoneAndNonBfOk :=
    fdHandHas gBncDone ⟨0⟩ "Ephemeral Wisp Test" &&
    !fdGyHas gBncDone ⟨0⟩ "Ephemeral Wisp Test" &&
    fdBfHas gBlkDone "Fleeting Beast Test" &&
    (namedPermanent gBlkDone "Fleeting Beast Test").id != blkId &&
    (namedPermanent gBlkDone "Fleeting Beast Test").status.fade == 1 &&
    (gPhsDone.object! phsId).status.phasedOut &&
    (gPhsDone.object! phsId).status.fade == 1 &&
    !(gPhsNextUp.object! phsId).status.phasedOut &&
    (gPhsNextUp.object! phsId).status.fade == 1 &&
    fdBfHas gPhsNextDone "Fleeting Beast Test" &&
    (gPhsNextDone.object! phsId).status.fade == 0 &&
    gNonBfUp.stack.isEmpty
  dupOk && mixedOk && fading2And0Ok && stifleOk && abilityLossMidStackOk &&
    midStackControlChangeOk && midStackZoneAndNonBfOk

/-! ### 5. Layers 1a/3/6, Mechanic Labels, Face-Down Morph & Transforming DFCs -/

#guard
  -- (i) Layer 1a token copy of Blastoderm enters with 3 fade counters!
  let gCp0 := addToHand (fdEveryColor (fdCastToBf fdMain ⟨0⟩ fdFadingOne) ⟨0⟩ 10) fdCopyTokenSorcery ⟨0⟩
  let origId := (namedPermanent gCp0 "Fleeting Beast Test").id
  let cpCardId := (handCardNamed gCp0 ⟨0⟩ "Quasiduplicate Fade Test").id
  let gCpDone := Idle.settle
    (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast cpCardId)) ⟨0⟩ (.target (.permanent origId))) ⟨0⟩ .pay) 30
  let cpToks := gCpDone.battlefield.filter fun o => o.printed.isToken && o.name == "Fleeting Beast Test"
  let layer1CopyOk := cpToks.size == 1 && cpToks[0]!.status.fade == 1
  -- (ii) Layer 6 grants on existing permanents (Equipment, Aura, Emblem, `Max speed —`, `Solved —`,
  -- `∞ —`, Backup, temporary grant with CR 514.2 cleanup expiry): granting Fading to a permanent
  -- ALREADY on the battlefield does NOT add fade counters, so at next upkeep (if still granted) it sacrifices!
  let gEq0 := addPermanent (addPermanent fdMain fdVanilla22 ⟨0⟩ ⟨0⟩) fdEquipment ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Fade Test").id
  let eqId := (namedPermanent gEq0 "Fading Harness Test").id
  let gEq1 := Idle.settle
    (mustApply (mustApply (mustApply (fdEveryColor gEq0 ⟨0⟩ 5) ⟨0⟩ (.activate eqId 0)) ⟨0⟩
      (.target (.permanent eqBearId))) ⟨0⟩ .pay) 24
  let gEqUp := Idle.settle (fdAdvanceToUpkeepOf gEq1 ⟨0⟩) 24
  let equipGrantOk :=
    (gEq1.effectiveKeywords (gEq1.object! eqBearId)).contains (.counted .fading 2) &&
    (gEq1.object! eqBearId).status.fade == 0 &&
    !fdBfHas gEqUp "Vanilla Bear Fade Test"
  -- Aura grant
  let gAu0 := addToHand (fdEveryColor (addPermanent fdMain fdVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) fdAura ⟨0⟩
  let auBearId := (namedPermanent gAu0 "Vanilla Bear Fade Test").id
  let auCardId := (handCardNamed gAu0 ⟨0⟩ "Fading Mantle Test").id
  let gAu1 := Idle.settle
    (mustApply (mustApply (mustApply gAu0 ⟨0⟩ (.cast auCardId)) ⟨0⟩ (.target (.permanent auBearId))) ⟨0⟩ .pay) 24
  let gAuUp := Idle.settle (fdAdvanceToUpkeepOf gAu1 ⟨0⟩) 24
  let auraGrantOk :=
    (gAu1.effectiveKeywords (gAu1.object! auBearId)).contains (.counted .fading 2) &&
    !fdBfHas gAuUp "Vanilla Bear Fade Test"
  -- Emblem grant (`"Creatures you control have fading 2."` -> entering creature gets 2 fade counters!)
  let embCard : CardDef := {
    name := "Fading Emblem"
    types := #[]
    staticAbilities := fdStaticLord.staticAbilities
  }
  let gEmb0 := fdMain.createCommandObject ⟨0⟩ embCard
  let gEmb1 := fdCastToBf gEmb0 ⟨0⟩ fdVanilla22
  let emblemGrantOk := (namedPermanent gEmb1 "Vanilla Bear Fade Test").status.fade == 2
  -- `Max speed — Fading 2` (CR 702.178a–b: battlefield only when speed == 4, NOT in hand/graveyard!)
  let gMs0 := addToGraveyard (addToHand (addPermanent fdMain fdMaxSpeedCard ⟨0⟩ ⟨0⟩) fdMaxSpeedCard ⟨0⟩)
    fdMaxSpeedCard ⟨0⟩
  let msBfId := (namedPermanent gMs0 "Speed Fader Test").id
  let msHandObj := handCardNamed gMs0 ⟨0⟩ "Speed Fader Test"
  let msGyObj := namedGraveyardCard gMs0 ⟨0⟩ "Speed Fader Test"
  let gMs4 : Game := { gMs0 with players := gMs0.players.map fun (pl : Player) =>
    if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl }
  let maxSpeedOk :=
    !(gMs0.effectiveKeywords (gMs0.object! msBfId)).contains (.counted .fading 2) &&
    (gMs4.effectiveKeywords (gMs4.object! msBfId)).contains (.counted .fading 2) &&
    !(gMs4.effectiveKeywords msHandObj).contains (.counted .fading 2) &&
    !(gMs4.effectiveKeywords msGyObj).contains (.counted .fading 2)
  -- `Solved — Fading 2` (CR 702.169b)
  let gSlv0 := addPermanent fdMain fdSolvedCase ⟨0⟩ ⟨0⟩
  let slvId := (namedPermanent gSlv0 "Case of the Fading Glade Test").id
  let gSlv1 := gSlv0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some slvId)
  let solvedOk :=
    !(gSlv0.effectiveKeywords (gSlv0.object! slvId)).contains (.counted .fading 2) &&
    (gSlv1.effectiveKeywords (gSlv1.object! slvId)).contains (.counted .fading 2)
  -- `∞ — Fading 2` (CR 702.186a–b)
  let gInf0 := addPermanent fdMain fdInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Fader Test").id
  let gInf1 := Idle.settle (mustApply (mustApply (fdEveryColor gInf0 ⟨0⟩ 5) ⟨0⟩ (.activate infId 0)) ⟨0⟩ .pay) 24
  let infinityOk :=
    !(gInf0.effectiveKeywords (gInf0.object! infId)).contains (.counted .fading 2) &&
    (gInf1.effectiveKeywords (gInf1.object! infId)).contains (.counted .fading 2)
  -- Backup 1 + Fading 2 grants Fading 2 until end of turn to another target creature (and expires at cleanup!)
  let gBk0 := addToHand (fdEveryColor (addPermanent fdMain fdVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) fdBackupCard ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Fade Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Fading Mentor Test").id
  let gBkCast := fdResolveTopToPrompt (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay)
  let gBkDone :=
    match gBkCast.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkCast p (.target (.permanent bkBearId))) 24
    | _ => Idle.settle gBkCast 24
  let gBkNextTurn := fdAdvanceToUpkeepOf gBkDone ⟨0⟩
  let backupOk :=
    (namedPermanent gBkDone "Fading Mentor Test").status.fade == 2 &&
    (gBkDone.effectiveKeywords (gBkDone.object! bkBearId)).contains (.counted .fading 2) &&
    !(gBkNextTurn.effectiveKeywords (gBkNextTurn.object! bkBearId)).contains (.counted .fading 2)
  -- Temporary grant (`Fade Chant`) expires at cleanup (CR 514.2) before next upkeep
  let gTmp0 := addPermanent fdMain fdVanilla22 ⟨0⟩ ⟨0⟩
  let tmpBearId := (namedPermanent gTmp0 "Vanilla Bear Fade Test").id
  let gTmp1 := fdCastToBf gTmp0 ⟨0⟩ fdTempGrant
  let gTmpNextUp := fdAdvanceToUpkeepOf gTmp1 ⟨0⟩
  let tempGrantExpiryOk :=
    (gTmp1.effectiveKeywords (gTmp1.object! tmpBearId)).contains (.counted .fading 2) &&
    gTmpNextUp.stack.isEmpty &&
    !(gTmpNextUp.effectiveKeywords (gTmpNextUp.object! tmpBearId)).contains (.counted .fading 2)
  layer1CopyOk && equipGrantOk && auraGrantOk && emblemGrantOk && maxSpeedOk &&
    solvedOk && infinityOk && backupOk && tempGrantExpiryOk

-- 5b. Layer 6 removals, timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2), CR 613.8
-- dependencies, `"with"`/`"without fading"` predicates, Morph (CR 708.2a/8), and TDFCs (CR 712.11a/15)
#guard
  -- (i) `loseAllAbilities` & selective `loseKeywords` before upkeep suppress trigger!
  let gRem0 := fdCastToBf fdMain ⟨0⟩ fdMixedFading
  let remId := (namedPermanent gRem0 "Split-Fade Beast Test").id
  let gLoseAll := gRem0.createEffect (.layered (.objects #[remId]) (.abilities {} .all) .indefinite)
  let gLoseAllUp := fdAdvanceToUpkeepOf gLoseAll ⟨0⟩
  let gLoseSel := gRem0.createEffect
    (.layered (.objects #[remId]) (.abilities {} (.loseKeywords #[.counted .fading 2])) .indefinite)
  let gLoseSelUp := fdAdvanceToUpkeepOf gLoseSel ⟨0⟩
  let gLoseSelDone := Idle.settle gLoseSelUp 24
  let loseOk :=
    gLoseAllUp.stack.isEmpty &&
    (gLoseAllUp.object! remId).status.fade == 3 &&
    gLoseSelUp.stack.size == 1 &&
    (gLoseSelDone.object! remId).status.fade == 2
  -- (ii) CR 613.7a timestamps: lose-all THEN grant -> triggers; grant THEN lose-all -> does not!
  let gTsA := gLoseAll.createEffect
    (.layered (.objects #[remId]) (.abilities { keywords := #[.counted .fading 2] } .none) .indefinite)
  let gTsAUp := fdAdvanceToUpkeepOf gTsA ⟨0⟩
  let gTsB0 := addPermanent fdMain fdVanilla22 ⟨0⟩ ⟨0⟩
  let tsBId := (namedPermanent gTsB0 "Vanilla Bear Fade Test").id
  let gTsB1 := gTsB0.createEffect
    (.layered (.objects #[tsBId]) (.abilities { keywords := #[.counted .fading 2] } .none) .indefinite)
  let gTsB2 := gTsB1.createEffect (.layered (.objects #[tsBId]) (.abilities {} .all) .indefinite)
  let gTsBUp := fdAdvanceToUpkeepOf gTsB2 ⟨0⟩
  let timestampsOk := gTsAUp.stack.size == 1 && gTsBUp.stack.isEmpty
  -- (iii) CR 101.2 `cantHaveKeywords`: opponent's `Fade Seal` suppresses `Fading 1`, keeps `Fading 2`!
  let gCh0 := addPermanent (fdCastToBf fdMain ⟨0⟩ fdMixedFading) fdCantHaveFading1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Split-Fade Beast Test").id
  let gChUp := fdAdvanceToUpkeepOf gCh0 ⟨0⟩
  let gChDone := Idle.settle gChUp 24
  let cantHaveOk :=
    !(gCh0.effectiveKeywords (gCh0.object! chId)).contains (.counted .fading 1) &&
    (gCh0.effectiveKeywords (gCh0.object! chId)).contains (.counted .fading 2) &&
    gChUp.stack.size == 1 &&
    (gChDone.object! chId).status.fade == 2
  -- (iv) CR 613.8 Layer 6 dependency: `"Creatures with fading have vigilance."` + `"Creatures you control have fading 2."`
  let gDepA := addPermanent (addPermanent (addPermanent fdMain fdPredicateDepVigilance ⟨0⟩ ⟨0⟩)
    fdStaticLord ⟨0⟩ ⟨0⟩) fdVanilla22 ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent fdMain fdStaticLord ⟨0⟩ ⟨0⟩)
    fdPredicateDepVigilance ⟨0⟩ ⟨0⟩) fdVanilla22 ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasVigilance (namedPermanent gDepA "Vanilla Bear Fade Test") &&
    gDepB.hasVigilance (namedPermanent gDepB "Vanilla Bear Fade Test")
  -- (v) `"with fading"` / `"without fading"` predicates on battlefield & in graveyard
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent fdMain fdPredicateBuff ⟨0⟩ ⟨0⟩)
    fdFadingZero ⟨0⟩ ⟨0⟩) fdFadingOne ⟨0⟩ ⟨0⟩) fdVanilla22 ⟨0⟩ ⟨0⟩
  let gNoBlk := addPermanent (addPermanent (addPermanent fdMain fdWithoutCantBlock ⟨0⟩ ⟨0⟩)
    fdFadingZero ⟨1⟩ ⟨1⟩) fdVanilla22 ⟨1⟩ ⟨1⟩
  let gGyKw := addToGraveyard fdMain fdBlastoderm ⟨0⟩
  let gyKwObj := namedGraveyardCard gGyKw ⟨0⟩ "Blastoderm Test"
  let predOk :=
    gPred.power (namedPermanent gPred "Ephemeral Wisp Test") == 3 &&
    gPred.power (namedPermanent gPred "Fleeting Beast Test") == 4 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Fade Test") == 2 &&
    gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Ephemeral Wisp Test") &&
    !gNoBlk.mayDeclareAsBlocker (namedPermanent gNoBlk "Vanilla Bear Fade Test") &&
    (gGyKw.effectiveKeywords gyKwObj).any (fun k => k.matchesTag (.param (.counted .fading)))
  -- (vi) Face-down Morph masking (CR 708.2a / 708.8):
  -- Cast face down for `{3}` -> enters with 0 fade counters & does NOT trigger at upkeep while face down!
  -- Turning face up later does NOT add fade counters -> triggers at next upkeep and sacrifices!
  let gM0 := addToHand (fdEveryColor fdMain ⟨0⟩ 10) fdMorphFader ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Veiled Fader Test").id
  let gMFaceDown := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 24
  let mPermId := (gMFaceDown.battlefield.find? (·.status.faceDown)).get!.id
  let gMUpFaceDown := fdAdvanceToUpkeepOf gMFaceDown ⟨0⟩
  -- Turn face up during main phase -> still 0 fade counters; next upkeep sacrifices it!
  let gMMain := fdAdvanceToMainOf gMUpFaceDown ⟨0⟩
  let gMTurnedUp := Idle.settle
    (mustApply (mustApply (fdEveryColor gMMain ⟨0⟩ 5) ⟨0⟩ (.activate mPermId 0)) ⟨0⟩ .pay) 24
  let gMUpFaceUp := Idle.settle (fdAdvanceToUpkeepOf gMTurnedUp ⟨0⟩) 24
  -- Granted Fading 2 while face down -> triggers at upkeep and sacrifices!
  let gMGranted := gMFaceDown.createEffect
    (.layered (.objects #[mPermId]) (.abilities { keywords := #[.counted .fading 2] } .none) .indefinite)
  let gMGrantedUp := Idle.settle (fdAdvanceToUpkeepOf gMGranted ⟨0⟩) 24
  let morphOk :=
    (gMFaceDown.object! mPermId).status.fade == 0 &&
    gMUpFaceDown.stack.isEmpty &&
    !(gMTurnedUp.object! mPermId).status.faceDown &&
    (gMTurnedUp.object! mPermId).status.fade == 0 &&
    !fdBfHas gMUpFaceUp "Veiled Fader Test" &&
    fdGyHas gMUpFaceUp ⟨0⟩ "Veiled Fader Test" &&
    (gMGrantedUp.findObject? mPermId).all (fun o => !o.isOnBattlefield)
  -- (vii) Transforming DFCs (CR 712.11a / 712.15):
  -- Front `Fading 2` / Back no Fading: enters with 2 fade -> transforms in place (CR 712.15: same
  -- object, keeps 2 fade, no upkeep trigger!) -> transforms back to front -> next upkeep removes 1 fade (1 left)!
  let gDfcF0 := fdCastToBf fdMain ⟨0⟩ fdDfcFrontFading
  let dfcFId := (namedPermanent gDfcF0 "Shifting Glade Beast Test").id
  let gDfcFBack := gDfcF0.transformPermanent ⟨0⟩ (some dfcFId)
  let gDfcFBackUp := fdAdvanceToUpkeepOf gDfcFBack ⟨0⟩
  let gDfcFFrontAgain := gDfcFBackUp.transformPermanent ⟨0⟩ (some dfcFId)
  let gDfcFFrontUp := Idle.settle (fdAdvanceToUpkeepOf gDfcFFrontAgain ⟨0⟩) 24
  -- Front no Fading / Back `Fading 2`: entering front & transforming in place (CR 712.15) does not
  -- reapply Fading's ETB replacement (0 fade -> next upkeep sacrifices); entering already transformed
  -- (CR 712.11a) enters with back face up and 2 fade counters!
  let gDfcB0 := fdCastToBf fdMain ⟨0⟩ fdDfcBackFading
  let dfcBId := (namedPermanent gDfcB0 "Calm Glade Scout Test").id
  let gDfcBTrans := gDfcB0.transformPermanent ⟨0⟩ (some dfcBId)
  let gDfcBUp := Idle.settle (fdAdvanceToUpkeepOf gDfcBTrans ⟨0⟩) 24
  let gDfcBEnterBack0 := addToGraveyard fdMain fdDfcBackFading ⟨0⟩
  let dfcBGyId := (namedGraveyardCard gDfcBEnterBack0 ⟨0⟩ "Calm Glade Scout Test").id
  let (gDfcBEnterBack1, _) := gDfcBEnterBack0.move dfcBGyId .battlefield (some ⟨0⟩)
    (nightBack := true)
  let dfcOk :=
    (gDfcF0.object! dfcFId).status.fade == 2 &&
    (gDfcFBack.object! dfcFId).status.fade == 2 &&
    gDfcFBackUp.stack.isEmpty &&
    (gDfcFFrontUp.object! dfcFId).status.fade == 1 &&
    (gDfcBTrans.object! dfcBId).status.fade == 0 &&
    !(gDfcBUp.findObject? dfcBId).any (·.isOnBattlefield) &&
    (gDfcBEnterBack1.battlefield.any fun o => o.status.transformed && o.status.fade == 2)
  loseOk && timestampsOk && cantHaveOk && depOk && predOk && morphOk && dfcOk

/-! ### 6. CR 603.2d Trigger Doubling, 3-Player FFA, Two-Headed Giant & Replay Determinism -/

#guard
  -- (i) CR 603.2d permanent trigger doubler doubles Fading's upkeep trigger (3 -> 1 in one upkeep!),
  -- while ETB-only (*Panharmonicon*) and attack-only (*Isshin*) doublers do NOT double Fading!
  let gDbl0 := addPermanent (fdCastToBf fdMain ⟨0⟩ fdLegendFading) fdLegendTriggerDoubler ⟨0⟩ ⟨0⟩
  let dblId := (namedPermanent gDbl0 "Elder Fade Legend Test").id
  let gDblUp := Idle.settle (fdAdvanceToUpkeepOf gDbl0 ⟨0⟩) 30
  let gEtbDbl0 := addPermanent (fdCastToBf fdMain ⟨0⟩ fdLegendFading) fdEtbDoubler ⟨0⟩ ⟨0⟩
  let etbDblId := (namedPermanent gEtbDbl0 "Elder Fade Legend Test").id
  let gEtbDblUp := Idle.settle (fdAdvanceToUpkeepOf gEtbDbl0 ⟨0⟩) 30
  let gAtkDbl0 := addPermanent (fdCastToBf fdMain ⟨0⟩ fdLegendFading) fdAttackDoubler ⟨0⟩ ⟨0⟩
  let atkDblId := (namedPermanent gAtkDbl0 "Elder Fade Legend Test").id
  let gAtkDblUp := Idle.settle (fdAdvanceToUpkeepOf gAtkDbl0 ⟨0⟩) 30
  let triggerDoublingOk :=
    (gDbl0.object! dblId).status.fade == 3 &&
    (gDblUp.object! dblId).status.fade == 1 &&
    (gEtbDblUp.object! etbDblId).status.fade == 2 &&
    (gAtkDblUp.object! atkDblId).status.fade == 2
  -- (ii) 3-player FFA multiplayer:
  -- - Permanent owned/controlled by P1 does NOT trigger on P0's or P2's upkeep; DOES trigger on P1's upkeep
  -- - If P1 concedes while P1's Fading trigger is on the stack (CR 800.4a), trigger ceases to exist!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := fdCastToBf (fdAdvanceToMainOf g3p0 opp3A) opp3A fdFadingOne
  let ffaId := (namedPermanent g3p1 "Fleeting Beast Test").id
  let g3pOppBUp := fdAdvanceToUpkeepOf g3p1 opp3B
  let g3pP0Up := fdAdvanceToUpkeepOf g3pOppBUp p0_3
  let g3pOwnUp := fdAdvanceToUpkeepOf g3pP0Up opp3A
  let g3pOwnDone := Idle.settle g3pOwnUp 24
  let g3pConcede := mustApply g3pOwnUp opp3A .concede
  let ffaOk :=
    (g3p1.object! ffaId).status.fade == 1 &&
    g3pOppBUp.stack.isEmpty &&
    g3pP0Up.stack.isEmpty &&
    g3pOwnUp.stack.size == 1 &&
    g3pOwnUp.stack[0]!.controller == opp3A &&
    (g3pOwnDone.object! ffaId).status.fade == 0 &&
    g3pConcede.stack.isEmpty
  -- (iii) Two-Headed Giant (CR 805.4 / 810.5):
  -- Both teammates' Fading permanents trigger ONCE during their team's shared upkeep (not during
  -- the opposing team's upkeep), and each permanent's trigger is controlled by its own controller!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let opp2h := (g2h0.livingOpponents p0)[0]!.id
  let g2h1 := fdCastToBf g2h0 p0 fdFadingOne
  let (g2h2a, sb2hObj) := g2h1.allocObject fdSkyshroudBehemoth mate (.outside mate) none
  let (g2h2b, sb2hId) := g2h2a.putOntoBattlefield sb2hObj.id mate (summoningSick := false)
  let g2h2 := g2h2b.afterPermanentEnters (g2h2b.object! sb2hId)
  let p0Id := (namedPermanent g2h2 "Fleeting Beast Test").id
  let mateId := (namedPermanent g2h2 "Skyshroud Behemoth Test").id
  -- Opposing team's upkeep: neither p0's nor mate's Fading triggers!
  let g2hOppUp := fdAdvanceToTeamUpkeepOf g2h2 opp2h
  let g2hOppDone := Idle.settle g2hOppUp 24
  -- Own team's shared upkeep: BOTH p0's and mate's Fading trigger once each (1 -> 0, 2 -> 1)!
  let g2hOwnUp := fdAdvanceToTeamUpkeepOf g2hOppDone p0
  let g2hOwnDone := Idle.settle g2hOwnUp 30
  let twoHgOk :=
    g2hOppUp.stack.isEmpty &&
    (g2hOppDone.object! p0Id).status.fade == 1 &&
    (g2hOppDone.object! mateId).status.fade == 2 &&
    (g2hOwnDone.object! p0Id).status.fade == 0 &&
    (g2hOwnDone.object! mateId).status.fade == 1
  -- (iv) Deterministic `Game.replayEvents` replay across ETB -> upkeep fade removal -> upkeep sacrifice!
  let gRp0 := fdMain
  let gRp1 := fdCastToBf gRp0 ⟨0⟩ fdFadingOne
  let gRp2 := Idle.settle (fdAdvanceToUpkeepOf gRp1 ⟨0⟩) 24
  let gRp3 := Idle.settle (fdAdvanceToUpkeepOf gRp2 ⟨0⟩) 24
  let replayed := gRp0.replayEvents (gRp3.events.extract gRp0.events.size gRp3.events.size)
  let replayOk :=
    !fdBfHas replayed "Fleeting Beast Test" &&
    fdGyHas replayed ⟨0⟩ "Fleeting Beast Test" &&
    replayed.events.size == gRp3.events.size
  triggerDoublingOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Fading
end

/-! ## Consolidated from `Frenzy.lean` -/

section
/-!
# Frenzy (CR 702.68)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.68 (`702.68a–b`):
- Parser, AST, `CountedKeyword.frenzy`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative bare/invalid parse guards, and `renderFullOracle` structural `BEq CardDef`
  round-trips across standalone, inline, duplicate, *Frenzy Sliver*, static/tribal/
  temporary/mass grant, Equipment/Aura, token, mechanic-label (`Max speed —`,
  `Solved —`, `∞ —`), Backup, keyword-predicate (`with` / `without frenzy`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.68a core "attacks and isn't blocked" semantics: unblocked attacker triggers in
  Declare Blockers step (CR 509.1h / 509.3g) via the stack with priority before the
  `+N/+0` power bonus applies (toughness unchanged), dealing boosted combat damage;
  non-trigger guards for blocked (single or multi-blocked), blocked-then-blocker-removed
  (CR 509.1h / 509.3g), blocking creature with Frenzy, blocked Trampler with Frenzy, and
  Sneak entering attacking after blockers are declared (CR 508.4 / 509.3g / 702.190);
  entering attacking before Declare Blockers via Myriad DOES trigger Frenzy (CR 509.3g);
  unblocked planeswalker attacks trigger Frenzy while blocked planeswalker attacks do not;
  `Frenzy 0` still triggers onto the stack without altering P/T; `0/2` unblocked attacker,
  First strike, Double strike, Lifelink, and Infect combat timing (CR 509 / 510)
- Duration, cleanup expiry (CR 514.2), multiple combat phases in a single turn, and
  mid-stack resolution edge cases (attacker loses all abilities after triggering per
  CR 113.7a, controller change, death/bounce/blink per CR 400.7, phasing out per
  CR 702.26b, and crewed Vehicles)
- CR 702.68b cumulative multiple instances (printed duplicate `Frenzy 1, frenzy 1`,
  mixed `Frenzy 1, frenzy 2` prompting CR 603.3b trigger ordering, *Stifle* countering
  one trigger while the other resolves, two *Frenzy Sliver*s stacking on Slivers,
  printed + global lord + Equipment stacking, and double-cast temporary grant with
  cleanup expiry)
- CR 613 Layers 1a, 3, 6, and 7b–7d: clones/copies (CR 707.2), Layer 3 text-change
  immunity (CR 612.2), Layer 6 grants (*Frenzy Sliver*, tribal lord, Aura, Emblem,
  token, `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`,
  Backup), Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a
  timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, keyword
  predicates (`with` / `without frenzy` on battlefield & graveyard), Layer 7b base P/T
  setting, and Layer 7d P/T switching
- Face-down Morph/Manifest masking (CR 708.2a: hidden face down, turning face up before
  vs. after blockers are declared, and Layer 6 grant while face down)
- CR 603.2d trigger doubling (Sliver permanent trigger doubler doubles Frenzy;
  attack-trigger-only doubler does NOT double Frenzy per CR 509.3g), 3-player FFA
  multiplayer (mixed blocked/unblocked attackers plus CR 506.4c / 509.1h / 800.4
  departed-defender unblocked triggering both before and during Declare Blockers),
  Two-Headed Giant joint blocking and shared team life total (CR 810.7 / 805.10d /
  810.9), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Frenzy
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

private def frLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def frPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def frStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def frAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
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
private def frDeclareBlockersToStack (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  frStackWaitingTriggers (mustApply g bp (.declareBlockers blocks))

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def frNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def frIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def frIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.68a–b) -/

private def frFrenzySliver : CardDef :=
  fromOracle [
    "Frenzy Sliver Test", "{1}{B}", "Creature — Sliver", "1/1",
    "All Sliver creatures have frenzy 1. (Whenever a Sliver attacks and isn't blocked, it gets +1/+0 until end of turn.)"
  ]

private def frRaider1 : CardDef :=
  fromOracle [
    "Frenzied Raider Test", "{1}{R}", "Creature — Goblin Berserker", "1/1",
    "Frenzy 2 (Whenever this creature attacks and isn't blocked, it gets +2/+0 until end of turn.)"
  ]

private def frHasteRaider : CardDef :=
  fromOracle [
    "Hasty Marauder Test", "{2}{R}", "Creature — Goblin Berserker", "2/2",
    "Haste, frenzy 1"
  ]

private def frGlassCannon : CardDef :=
  fromOracle [
    "Glass Berserker Test", "{1}{R}", "Creature — Human Berserker", "1/1",
    "Frenzy 3"
  ]

private def frZeroPower : CardDef :=
  fromOracle [
    "Silent Assassin Test", "{1}{B}", "Creature — Human Assassin", "0/2",
    "Frenzy 2"
  ]

private def frZeroFrenzy : CardDef :=
  fromOracle [
    "Calm Striker Test", "{R}", "Creature — Human Warrior", "2/2",
    "Frenzy 0"
  ]

private def frDoubleSame : CardDef :=
  fromOracle [
    "Twin-Fury Berserker Test", "{2}{R}", "Creature — Human Berserker", "2/2",
    "Frenzy 1, frenzy 1"
  ]

private def frDoubleMixed : CardDef :=
  fromOracle [
    "Raging Berserker Test", "{3}{R}", "Creature — Human Berserker", "2/2",
    "Frenzy 1, frenzy 2"
  ]

private def frFirstStriker : CardDef :=
  fromOracle [
    "Swift Berserker Test", "{2}{R}", "Creature — Human Berserker", "2/2",
    "First strike, frenzy 2"
  ]

private def frDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Strike Berserker Test", "{3}{R}{R}", "Creature — Human Berserker", "1/2",
    "Double strike, frenzy 2"
  ]

private def frTrampler : CardDef :=
  fromOracle [
    "Charging Berserker Test", "{3}{G}", "Creature — Beast", "4/4",
    "Trample, frenzy 3"
  ]

private def frLifelinker : CardDef :=
  fromOracle [
    "Sanguine Berserker Test", "{2}{B}", "Creature — Vampire Berserker", "1/2",
    "Lifelink, frenzy 3"
  ]

private def frInfecter : CardDef :=
  fromOracle [
    "Blighted Berserker Test", "{2}{B}", "Creature — Phyrexian Berserker", "1/2",
    "Infect, frenzy 2"
  ]

private def frMyriadFrenzy : CardDef :=
  fromOracle [
    "Legion Berserker Test", "{3}{R}", "Creature — Human Berserker", "1/2",
    "Myriad, frenzy 2"
  ]

private def frSneakFrenzy : CardDef :=
  fromOracle [
    "Ambush Berserker Test", "{3}{B}", "Creature — Ninja Berserker", "2/2",
    "Frenzy 2",
    "Sneak {1}{B}"
  ]

private def frSwitchCandidate : CardDef :=
  fromOracle [
    "Bulwark Berserker Test", "{2}{R}", "Creature — Human Berserker", "1/5",
    "Frenzy 2"
  ]

private def frMorphRaider : CardDef :=
  fromOracle [
    "Masked Marauder Test", "{2}{R}", "Creature — Human Berserker", "2/2",
    "Frenzy 2",
    "Morph {1}{R}"
  ]

private def frVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman Frenzy Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def frVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Frenzy Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def frVanilla22B : CardDef :=
  fromOracle [
    "Vanilla Bear B Frenzy Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def frVanillaSliver : CardDef :=
  fromOracle [
    "Metallic Sliver Frenzy Test", "{1}", "Artifact Creature — Sliver", "1/1"
  ]

private def frGlobalLord : CardDef :=
  fromOracle [
    "Frenzy Warlord Test", "{2}{R}", "Creature — Human Warrior", "2/2",
    "Creatures you control have frenzy 1."
  ]

private def frTribalLord : CardDef :=
  fromOracle [
    "Sliver Chieftain Test", "{2}{B}", "Creature — Sliver", "2/2",
    "Other Slivers you control have frenzy 2."
  ]

private def frGrantSpell : CardDef :=
  fromOracle [
    "Bloodlust Frenzy Test", "{R}", "Instant",
    "Target creature gains frenzy 2 until end of turn."
  ]

private def frMassGrantSpell : CardDef :=
  fromOracle [
    "Battle Cry Frenzy Test", "{1}{R}", "Instant",
    "Creatures you control gain frenzy 1 until end of turn."
  ]

private def frEquipment : CardDef :=
  fromOracle [
    "Axe of Frenzy Test", "{2}", "Artifact — Equipment",
    "Equipped creature has frenzy 2.",
    "Equip {1}"
  ]

private def frAura : CardDef :=
  fromOracle [
    "Aura of Frenzy Test", "{1}{R}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has frenzy 2."
  ]

private def frTokenMaker : CardDef :=
  fromOracle [
    "Summon Berserker Test", "{1}{R}", "Sorcery",
    "Create a 1/1 red Goblin creature token with haste and frenzy 2."
  ]

private def frMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Marauder Test", "{2}{R}", "Creature — Goblin Berserker", "2/2",
    "Max speed — Frenzy 2"
  ]

private def frSolvedCase : CardDef :=
  fromOracle [
    "Case of the Blood Frenzy Test", "{1}{R}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have frenzy 1."
  ]

private def frInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Berserker Test", "{2}{R}", "Artifact Creature — Construct Berserker", "2/2",
    "{1}: Harness Harnessed Berserker Test.",
    "∞ — Frenzy 2"
  ]

private def frBackupCard : CardDef :=
  fromOracle [
    "Frenzy Instructor Test", "{3}{R}", "Creature — Human Berserker", "2/2",
    "Backup 1",
    "Frenzy 2"
  ]

private def frPredicateBuff : CardDef :=
  fromOracle [
    "Frenzy Banner Test", "{2}{R}", "Enchantment",
    "Creatures with frenzy get +1/+1."
  ]

private def frPredicateDepFirstStrike : CardDef :=
  fromOracle [
    "Frenzy Discipline Test", "{2}{R}", "Enchantment",
    "Creatures with frenzy have first strike."
  ]

private def frWithoutCantBlock : CardDef :=
  fromOracle [
    "Frenzy Arena Test", "{2}{R}", "Enchantment",
    "Creatures without frenzy can't block."
  ]

private def frLoseFrenzy2 : CardDef :=
  fromOracle [
    "Calm Frenzy Test", "{W}", "Instant",
    "Target creature loses frenzy 2 until end of turn."
  ]

private def frLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Frenzy Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def frCantHaveFrenzy1 : CardDef :=
  fromOracle [
    "Tranquil Decree Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have frenzy 1."
  ]

private def frClone : CardDef :=
  fromOracle [
    "Frenzy Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Frenzy Clone Test enter as a copy of any creature on the battlefield."
  ]

private def frStifle : CardDef :=
  fromOracle [
    "Stifle Frenzy Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def frMurder : CardDef :=
  fromOracle [
    "Destroy Frenzy Target Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def frPing : CardDef :=
  fromOracle [
    "Ping Frenzy Test", "{R}", "Instant",
    "Ping Frenzy Test deals 1 damage to any target."
  ]

private def frBounce : CardDef :=
  fromOracle [
    "Unsummon Frenzy Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def frBlink : CardDef :=
  fromOracle [
    "Blink Frenzy Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def frPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Frenzy Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def frStealInstant : CardDef :=
  fromOracle [
    "Steal Frenzy Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def frSetBase11 : CardDef :=
  fromOracle [
    "Shrink Base Frenzy Test", "{1}{U}", "Instant",
    "Target creature has base power and toughness 1/1 until end of turn."
  ]

private def frSwitchPT : CardDef :=
  fromOracle [
    "Switch Stats Frenzy Test", "{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def frExtraCombat : CardDef :=
  fromOracle [
    "Second Assault Frenzy Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def frVehicle : CardDef :=
  fromOracle [
    "Frenzy Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Frenzy 2",
    "Crew 1"
  ]

private def frTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Frenzy", "{2}{W}", "Legendary Planeswalker — Tamiyo", "5",
    "+1: You gain 1 life."
  ]

private def frSliverDoubler : CardDef :=
  fromOracle [
    "Hive Resonance Test", "{3}{B}", "Enchantment",
    "If a triggered ability of a Sliver you control triggers, that ability triggers an additional time."
  ]

private def frAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Frenzy Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

-- 1a. Structural AST, keyword tags, expansion, TextChange identity, negative parse guards, and round-trips
#guard
  frRaider1.keywords == #[.counted .frenzy 2] &&
  frHasteRaider.keywords == #[Keyword.haste, .counted .frenzy 1] &&
  frGlassCannon.keywords == #[.counted .frenzy 3] &&
  frZeroPower.keywords == #[.counted .frenzy 2] &&
  frZeroFrenzy.keywords == #[.counted .frenzy 0] &&
  frDoubleSame.keywords == #[.counted .frenzy 1, .counted .frenzy 1] &&
  frDoubleMixed.keywords == #[.counted .frenzy 1, .counted .frenzy 2] &&
  frFirstStriker.keywords == #[Keyword.firstStrike, .counted .frenzy 2] &&
  frDoubleStriker.keywords == #[Keyword.doubleStrike, .counted .frenzy 2] &&
  frTrampler.keywords == #[Keyword.trample, .counted .frenzy 3] &&
  frLifelinker.keywords == #[Keyword.lifelink, .counted .frenzy 3] &&
  frInfecter.keywords == #[Keyword.infect, .counted .frenzy 2] &&
  frMyriadFrenzy.keywords == #[Keyword.myriad, .counted .frenzy 2] &&
  (KeywordAbility.counted .frenzy 1).isCumulative &&
  (KeywordAbility.counted .frenzy 0).matchesTag (.param (.counted .frenzy)) &&
  (KeywordAbility.counted .frenzy 3).matchesTag (.param (.counted .frenzy)) &&
  !(KeywordAbility.counted .frenzy 1).matchesTag (.param (.counted .bushido)) &&
  KeywordTag.ofOracle? "frenzy" == some (.param (.counted .frenzy)) &&
  (KeywordTag.param (.counted .frenzy)).oracleName == "frenzy" &&
  CountedKeyword.ofOracle? "frenzy" == some .frenzy &&
  CountedKeyword.frenzy.oracleName == "frenzy" &&
  (KeywordAbility.counted .frenzy 1).displayOrder == 132 &&
  -- Pure CR 702.68a expansion check
  (let exp := KeywordAbility.expand (.counted .frenzy 2)
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.triggeredAbilities[0]!.word == .whenever &&
   exp.triggeredAbilities[0]!.pattern == .attackersUnblocked (.sameAs .this) .any &&
   !exp.triggeredAbilities[0]!.pattern.usesLookBack &&
   !exp.triggeredAbilities[0]!.pattern.isAttackTrigger &&
   exp.triggeredAbilities[0]!.effect.body == Instruction.pumpFixed .this 2 0) &&
  -- Layer 3 HasTextChange identity on `.counted .frenzy N` (CR 612.2)
  HasTextChange.applyTextChanges
    #[.replaceColorWord .red .blue, .replaceCreatureType .sliver .goblin]
    (KeywordAbility.counted .frenzy 2) == .counted .frenzy 2 &&
  -- Negative parse guards: bare/word/negative/variable/extra-token Frenzy must fail
  Parser.parseKeywordAbility "frenzy" == none &&
  Parser.parseKeywordAbility "Frenzy" == none &&
  Parser.parseKeywordAbility "frenzy one" == none &&
  Parser.parseKeywordAbility "frenzy -1" == none &&
  Parser.parseKeywordAbility "frenzy X" == none &&
  Parser.parseKeywordAbility "frenzy 1 2" == none &&
  (match parseOracleCard "Bad Frenzy\n{R}\nCreature — Goblin\n1/1\nFrenzy" with
   | .ok c => c.modellingError?.isSome | .error _ => true) &&
  (match parseOracleCard "Bad Frenzy Word\n{R}\nCreature — Goblin\n1/1\nFrenzy one" with
   | .ok c => c.modellingError?.isSome | .error _ => true) &&
  -- Canonical ToOracle round-trip across all Frenzy test cards
  [frFrenzySliver, frRaider1, frHasteRaider, frGlassCannon, frZeroPower, frZeroFrenzy,
   frDoubleSame, frDoubleMixed, frFirstStriker, frDoubleStriker, frTrampler, frLifelinker,
   frInfecter, frMyriadFrenzy, frSneakFrenzy, frSwitchCandidate, frMorphRaider,
   frGlobalLord, frTribalLord, frGrantSpell, frMassGrantSpell, frEquipment, frAura,
   frTokenMaker, frMaxSpeedCard, frSolvedCase, frInfinityCard, frBackupCard,
   frPredicateBuff, frPredicateDepFirstStrike, frWithoutCantBlock, frLoseFrenzy2,
   frLoseAllInstant, frCantHaveFrenzy1, frClone, frStifle, frMurder, frPing, frBounce,
   frBlink, frPhaseOutSpell, frStealInstant, frSetBase11, frSwitchPT, frExtraCombat,
   frVehicle, frTestPlaneswalker, frSliverDoubler, frAttackDoubler].all frRoundtripOk &&
  frRaider1.renderFullOracle.contains "Frenzy 2" &&
  (frDoubleSame.renderFullOracle.splitOn "Frenzy 1").length == 3 &&
  frFrenzySliver.renderFullOracle.contains "Sliver creatures have frenzy 1." &&
  frGrantSpell.renderFullOracle.contains "Target creature gains frenzy 2 until end of turn." &&
  frPredicateBuff.renderFullOracle.contains "Creatures with frenzy get +1/+1." &&
  frWithoutCantBlock.renderFullOracle.contains "Creature without frenzy can't block." &&
  frLoseFrenzy2.renderFullOracle.contains "Target creature loses frenzy 2 until end of turn." &&
  frCantHaveFrenzy1.renderFullOracle.contains "Creatures your opponents control can't have frenzy 1."

/-! ### 2. CR 702.68a: Core Unblocked Semantics, Non-Trigger Guards, Timing & `Frenzy 0` -/

-- 2a. Unblocked attacker triggers via stack (priority before pump), boosts ONLY power (+N/+0,
-- toughness unchanged so 1 damage still kills a 1/1 with Frenzy 3), and deals boosted combat damage
#guard
  let g0 := addPermanent frMain frGlassCannon ⟨0⟩ ⟨0⟩
  let rId := (namedPermanent g0 "Glass Berserker Test").id
  let gStack := frDeclareBlockersToStack (frAttackIntoBlockers g0 #[rId]) #[]
  let onStackOk :=
    gStack.step == .declareBlockers &&
    gStack.stack.size == 1 &&
    gStack.power (gStack.object! rId) == 1 &&
    gStack.toughness (gStack.object! rId) == 1
  let gRes := Idle.settle gStack 20
  let resolvedPumpOk :=
    gRes.stack.isEmpty &&
    gRes.power (gRes.object! rId) == 4 &&
    gRes.toughness (gRes.object! rId) == 1
  let gPost := skipTo gRes .postcombatMain 60
  let combatDmgOk :=
    frLife gPost ⟨1⟩ == 16 &&
    gPost.power (gPost.object! rId) == 4 &&
    gPost.toughness (gPost.object! rId) == 1
  -- Toughness is NOT boosted: 1 damage (Ping) after Frenzy 3 resolves still kills 4/1!
  let gPing0 := addToHand (frEveryColor gRes ⟨1⟩ 2) frPing ⟨1⟩
  let pingCard := (handCardNamed gPing0 ⟨1⟩ "Ping Frenzy Test").id
  let gPingP1 := mustApply gPing0 ⟨0⟩ .pass
  let gPingDone := Idle.settle (mustApply (mustApply (mustApply gPingP1 ⟨1⟩ (.cast pingCard)) ⟨1⟩ (.target (.permanent rId))) ⟨1⟩ .pay) 30
  let toughnessUnchangedOk := !onBattlefield gPingDone "Glass Berserker Test"
  onStackOk && resolvedPumpOk && combatDmgOk && toughnessUnchangedOk

-- 2b. Non-trigger guards (CR 509.1h / 509.3g / 702.68a):
-- blocked by 1 creature, blocked by 2 creatures, blocked-then-blocker-destroyed,
-- blocking creature with Frenzy, and blocked Trampler with Frenzy all do NOT trigger Frenzy!
#guard
  -- (i) Blocked by 1 creature -> no Frenzy trigger
  let gB1 := addPermanent (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩
  let b1Atk := (namedPermanent gB1 "Frenzied Raider Test").id
  let b1Blk := (namedPermanent gB1 "Vanilla Bear Frenzy Test").id
  let gB1Stack := frDeclareBlockersToStack (frAttackIntoBlockers gB1 #[b1Atk]) #[(b1Blk, b1Atk)]
  let blockedOneNoTrig :=
    gB1Stack.stack.isEmpty &&
    gB1Stack.power (gB1Stack.object! b1Atk) == 1
  -- (ii) Blocked by 2 creatures -> no Frenzy trigger
  let gB2 := addPermanent (addPermanent (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩) frVanilla22B ⟨1⟩ ⟨1⟩
  let b2Atk := (namedPermanent gB2 "Frenzied Raider Test").id
  let b2Blk1 := (namedPermanent gB2 "Vanilla Bear Frenzy Test").id
  let b2Blk2 := (namedPermanent gB2 "Vanilla Bear B Frenzy Test").id
  let gB2Stack := frDeclareBlockersToStack (frAttackIntoBlockers gB2 #[b2Atk]) #[(b2Blk1, b2Atk), (b2Blk2, b2Atk)]
  let blockedTwoNoTrig := gB2Stack.stack.isEmpty && gB2Stack.power (gB2Stack.object! b2Atk) == 1
  -- (iii) Blocked and then its sole blocker is destroyed during Declare Blockers (CR 509.1h / 509.3g):
  -- creature remains blocked and Frenzy NEVER triggers!
  let gRm0 := addToHand (frEveryColor gB1Stack ⟨0⟩ 4) frMurder ⟨0⟩
  let rmSpell := (handCardNamed gRm0 ⟨0⟩ "Destroy Frenzy Target Test").id
  let gRmDone := Idle.settle (mustApply (mustApply (mustApply gRm0 ⟨0⟩ (.cast rmSpell)) ⟨0⟩ (.target (.permanent b1Blk))) ⟨0⟩ .pay) 30
  let gRmPost := skipTo gRmDone .postcombatMain 60
  let blockerDestroyedNoTrig :=
    !onBattlefield gRmDone "Vanilla Bear Frenzy Test" &&
    gRmDone.stack.isEmpty &&
    gRmDone.power (gRmDone.object! b1Atk) == 1 &&
    frLife gRmPost ⟨1⟩ == 20
  -- (iv) Blocking creature with Frenzy does NOT trigger when blocking (contrast with Bushido!)
  let gDef0 := addPermanent (addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩) frRaider1 ⟨1⟩ ⟨1⟩
  let defAtk := (namedPermanent gDef0 "Vanilla Bear Frenzy Test").id
  let defBlk := (namedPermanent gDef0 "Frenzied Raider Test").id
  let gDefStack := frDeclareBlockersToStack (frAttackIntoBlockers gDef0 #[defAtk]) #[(defBlk, defAtk)]
  let blockingNoTrig :=
    gDefStack.stack.isEmpty &&
    gDefStack.power (gDefStack.object! defBlk) == 1
  -- (v) Blocked creature with Trample and Frenzy 3 does NOT trigger Frenzy (deals 4-1=3 trample damage, not 7-1=6!)
  let gTr0 := addPermanent (addPermanent frMain frTrampler ⟨0⟩ ⟨0⟩) frVanilla11 ⟨1⟩ ⟨1⟩
  let trAtk := (namedPermanent gTr0 "Charging Berserker Test").id
  let trBlk := (namedPermanent gTr0 "Vanilla Footman Frenzy Test").id
  let gTrStack := frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trAtk]) #[(trBlk, trAtk)]
  let gTrPost := skipTo gTrStack .postcombatMain 80
  let blockedTrampleNoTrig :=
    gTrStack.stack.isEmpty &&
    gTrPost.power (gTrPost.object! trAtk) == 4 &&
    frLife gTrPost ⟨1⟩ == 17
  blockedOneNoTrig && blockedTwoNoTrig && blockerDestroyedNoTrig && blockingNoTrig && blockedTrampleNoTrig

-- 2c. Entering attacking before vs. after Declare Blockers (Myriad CR 509.3g vs. Sneak CR 508.4 / 702.190),
-- Planeswalker attacks (unblocked vs. blocked), and `Frenzy 0`
#guard
  -- (i) Myriad + Frenzy 2 in 3-player FFA: token enters attacking during Declare Attackers;
  -- when not blocked in Declare Blockers, BOTH original and Myriad token trigger Frenzy 2 (CR 509.3g)!
  let gMy0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := gMy0.activePlayer
  let opps3 := gMy0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let gMy1 := addPermanent gMy0 frMyriadFrenzy ap3 ap3
  let myId := (namedPermanent gMy1 "Legion Berserker Test").id
  let gMyAtk := skipToPending gMy1 .declareAttackers 40
  let gMyAfterAtk := mustApply gMyAtk ap3 (.declareAttackers #[myId] (defender := some opp3A))
  -- Resolve Myriad trigger in Declare Attackers (choosing Accept to create the attacking token copy for opp3B)
  let rec resolveMyriad (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == .declareBlockers && g.pending == .declareBlockers then g
      else
        match g.pending with
        | .resolutionChoice p (.chooseBool ..) => resolveMyriad (mustApply g p .accept) n
        | _ => resolveMyriad (applyIdle g) n
  let gMyBlk1 := resolveMyriad gMyAfterAtk 40
  let myTok? := gMyBlk1.battlefield.find? fun o => o.id != myId && o.printed.isToken && o.status.attacking
  let myriadTokenOk :=
    match myTok? with
    | none => false
    | some tok =>
      -- Both opp3A and opp3B declare no blockers
      let gMyBlk2 := mustApply gMyBlk1 gMyBlk1.currentBlockersPlayer (.declareBlockers #[])
      let gMyStack :=
        if gMyBlk2.pending == .declareBlockers then
          frStackWaitingTriggers (mustApply gMyBlk2 gMyBlk2.currentBlockersPlayer (.declareBlockers #[]))
        else frStackWaitingTriggers gMyBlk2
      let gMyRes := Idle.settle gMyStack 30
      gMyStack.stack.size == 2 &&
      gMyRes.power (gMyRes.object! myId) == 3 &&
      gMyRes.power (gMyRes.object! tok.id) == 3
  -- (ii) Sneak + Frenzy 2: enters attacking AFTER blockers are declared -> does NOT trigger Frenzy (CR 508.4 / 509.3g)!
  let gSn0 := addToHand (frEveryColor (addPermanent frMain frVanilla11 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) frSneakFrenzy ⟨0⟩
  let snInit := (namedPermanent gSn0 "Vanilla Footman Frenzy Test").id
  let snCard := (handCardNamed gSn0 ⟨0⟩ "Ambush Berserker Test").id
  let gSnUnb := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gSn0 #[snInit]) #[]) ⟨0⟩ 4
  let gSnCast := Idle.settle (mustApply (mustApply gSnUnb ⟨0⟩ (.castWithSneak snCard snInit)) ⟨0⟩ .pay) 30
  let snPerm? := gSnCast.battlefield.find? fun o => gSnCast.name o == "Ambush Berserker Test"
  let sneakNoTrigOk :=
    match snPerm? with
    | none => false
    | some snP =>
      snP.status.attacking &&
      gSnCast.stack.isEmpty &&
      gSnCast.power snP == 2 &&
      gSnCast.toughness snP == 2
  -- (iii) Attacking a planeswalker: unblocked triggers Frenzy 2 (deals 3 to PW loyalty 5 -> 2);
  -- blocked planeswalker attack does NOT trigger Frenzy!
  let gPw0 := addPermanent (addPermanent (FraRulingTests.enterPermanent frMain frTestPlaneswalker ⟨1⟩) frRaider1 ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩
  let pwAtk := (namedPermanent gPw0 "Frenzied Raider Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Frenzy").id
  let pwBlk := (namedPermanent gPw0 "Vanilla Bear Frenzy Test").id
  let gPwUnbStack := frDeclareBlockersToStack (frAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[]
  let gPwUnbPost := skipTo gPwUnbStack .postcombatMain 80
  let gPwBlkStack := frDeclareBlockersToStack (frAttackIntoBlockers gPw0 #[pwAtk] (pwId? := some pwId)) #[(pwBlk, pwAtk)]
  let planeswalkerOk :=
    gPwUnbStack.stack.size == 1 &&
    gPwUnbPost.power (gPwUnbPost.object! pwAtk) == 3 &&
    (gPwUnbPost.object! pwId).status.counterCount .loyalty == 2 &&
    gPwBlkStack.stack.isEmpty &&
    gPwBlkStack.power (gPwBlkStack.object! pwAtk) == 1
  -- (iv) `Frenzy 0` still triggers onto the stack when unblocked without altering P/T
  let gZ0 := addPermanent frMain frZeroFrenzy ⟨0⟩ ⟨0⟩
  let zId := (namedPermanent gZ0 "Calm Striker Test").id
  let gZStack := frDeclareBlockersToStack (frAttackIntoBlockers gZ0 #[zId]) #[]
  let gZRes := Idle.settle gZStack 20
  let frenzyZeroOk :=
    gZStack.stack.size == 1 &&
    gZRes.power (gZRes.object! zId) == 2 &&
    gZRes.toughness (gZRes.object! zId) == 2
  myriadTokenOk && sneakNoTrigOk && planeswalkerOk && frenzyZeroOk

-- 2d. Combat keyword timing (CR 509 / 510): 0/2 unblocked attacker, First strike, Double strike,
-- Lifelink, and Infect all receive Frenzy's +N/+0 in Declare Blockers BEFORE combat damage!
#guard
  -- (i) 0/2 with Frenzy 2 deals 2 combat damage when unblocked
  let gZp0 := addPermanent frMain frZeroPower ⟨0⟩ ⟨0⟩
  let zpId := (namedPermanent gZp0 "Silent Assassin Test").id
  let gZpPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gZp0 #[zpId]) #[]) .postcombatMain 80
  let zeroPowerOk :=
    gZpPost.power (gZpPost.object! zpId) == 2 &&
    frLife gZpPost ⟨1⟩ == 18
  -- (ii) First strike 2/2 with Frenzy 2 deals 4 combat damage
  let gFs0 := addPermanent frMain frFirstStriker ⟨0⟩ ⟨0⟩
  let fsId := (namedPermanent gFs0 "Swift Berserker Test").id
  let gFsPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsId]) #[]) .postcombatMain 80
  let firstStrikeOk :=
    gFsPost.power (gFsPost.object! fsId) == 4 &&
    frLife gFsPost ⟨1⟩ == 16
  -- (iii) Double strike 1/2 with Frenzy 2 becomes 3/2 in Declare Blockers -> deals 3 + 3 = 6 total damage!
  let gDs0 := addPermanent frMain frDoubleStriker ⟨0⟩ ⟨0⟩
  let dsId := (namedPermanent gDs0 "Twin-Strike Berserker Test").id
  let gDsPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gDs0 #[dsId]) #[]) .postcombatMain 100
  let doubleStrikeOk :=
    gDsPost.power (gDsPost.object! dsId) == 3 &&
    frLife gDsPost ⟨1⟩ == 14
  -- (iv) Lifelink 1/2 with Frenzy 3 deals 4 and gains 4 life (20 -> 24, opp 20 -> 16)
  let gLl0 := addPermanent frMain frLifelinker ⟨0⟩ ⟨0⟩
  let llId := (namedPermanent gLl0 "Sanguine Berserker Test").id
  let gLlPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gLl0 #[llId]) #[]) .postcombatMain 80
  let lifelinkOk :=
    frLife gLlPost ⟨0⟩ == 24 &&
    frLife gLlPost ⟨1⟩ == 16
  -- (v) Infect 1/2 with Frenzy 2 deals 3 poison counters (life stays 20)
  let gIn0 := addPermanent frMain frInfecter ⟨0⟩ ⟨0⟩
  let inId := (namedPermanent gIn0 "Blighted Berserker Test").id
  let gInPost := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gIn0 #[inId]) #[]) .postcombatMain 80
  let infectOk :=
    frLife gInPost ⟨1⟩ == 20 &&
    frPoison gInPost ⟨1⟩ == 3
  zeroPowerOk && firstStrikeOk && doubleStrikeOk && lifelinkOk && infectOk

/-! ### 3. Duration, Cleanup Expiry (CR 514.2), Multiple Combats & Mid-Stack Edge Cases -/

-- 3a. Bonus persists through postcombat main, expires at cleanup (CR 514.2),
-- and stacks across two combat phases in one turn before expiring at cleanup
#guard
  let g0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frExtraCombat ⟨0⟩
  let rId := (namedPermanent g0 "Frenzied Raider Test").id
  let ecCard := (handCardNamed g0 ⟨0⟩ "Second Assault Frenzy Test").id
  let gPost1 := frEveryColor (skipTo (frDeclareBlockersToStack (frAttackIntoBlockers g0 #[rId]) #[]) .postcombatMain 80) ⟨0⟩ 6
  let combat1Ok :=
    gPost1.power (gPost1.object! rId) == 3 &&
    gPost1.toughness (gPost1.object! rId) == 1 &&
    frLife gPost1 ⟨1⟩ == 17
  -- Cast extra-combat sorcery in postcombat main, attack unblocked again -> 3 + 2 = 5 power -> deals 5 more (17 -> 12)!
  let gEcCast := Idle.settle (mustApply (mustApply gPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 30
  let gPost2 := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gEcCast #[rId]) #[]) .postcombatMain 80
  let combat2StackedOk :=
    gPost2.power (gPost2.object! rId) == 5 &&
    gPost2.toughness (gPost2.object! rId) == 1 &&
    frLife gPost2 ⟨1⟩ == 12
  -- Advance to Player 1's precombat main (past Cleanup CR 514.2) -> both +2/+0 bonuses expired -> back to 1/1!
  let gNext := frNextMainOf gPost2 ⟨1⟩
  let expiredAtCleanupOk :=
    gNext.power (gNext.object! rId) == 1 &&
    gNext.toughness (gNext.object! rId) == 1
  combat1Ok && combat2StackedOk && expiredAtCleanupOk

-- 3b. Mid-stack resolution edge cases: ability loss (CR 113.7a), controller change,
-- death, bounce, blink (CR 400.7), phasing out (CR 702.26b), and crewed Vehicle
#guard
  -- (i) Attacker loses all abilities while Frenzy trigger is on stack (CR 113.7a) -> trigger still gives +2/+0!
  let gLa0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frLoseAllInstant ⟨0⟩
  let laId := (namedPermanent gLa0 "Frenzied Raider Test").id
  let laSpell := (handCardNamed gLa0 ⟨0⟩ "Humble Frenzy Test").id
  let gLaStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gLa0 #[laId]) #[]) ⟨0⟩ 4
  let gLaDone := Idle.settle (mustApply (mustApply (mustApply gLaStack ⟨0⟩ (.cast laSpell)) ⟨0⟩ (.target (.permanent laId))) ⟨0⟩ .pay) 30
  let loseAllAfterTrigOk :=
    gLaDone.power (gLaDone.object! laId) == 3 &&
    gLaDone.toughness (gLaDone.object! laId) == 1
  -- (ii) Controller change while Frenzy trigger is on stack -> trigger still gives +2/+0 to the creature!
  let gCc0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frStealInstant ⟨1⟩
  let ccId := (namedPermanent gCc0 "Frenzied Raider Test").id
  let ccSpell := (handCardNamed gCc0 ⟨1⟩ "Steal Frenzy Test").id
  let gCcStack := frDeclareBlockersToStack (frAttackIntoBlockers gCc0 #[ccId]) #[]
  let gCcP1 := frEveryColor (mustApply gCcStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gCcDone := Idle.settle (mustApply (mustApply (mustApply gCcP1 ⟨1⟩ (.cast ccSpell)) ⟨1⟩ (.target (.permanent ccId))) ⟨1⟩ .pay) 30
  let ctrlChangeOk :=
    gCcDone.controlledBy (gCcDone.object! ccId) ⟨1⟩ &&
    gCcDone.power (gCcDone.object! ccId) == 3 &&
    gCcDone.toughness (gCcDone.object! ccId) == 1
  -- (iii) Attacker destroyed before Frenzy resolves -> resolves safely with no error
  let gDk0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frMurder ⟨1⟩
  let dkId := (namedPermanent gDk0 "Frenzied Raider Test").id
  let dkSpell := (handCardNamed gDk0 ⟨1⟩ "Destroy Frenzy Target Test").id
  let gDkStack := frDeclareBlockersToStack (frAttackIntoBlockers gDk0 #[dkId]) #[]
  let gDkP1 := frEveryColor (mustApply gDkStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gDkDone := Idle.settle (mustApply (mustApply (mustApply gDkP1 ⟨1⟩ (.cast dkSpell)) ⟨1⟩ (.target (.permanent dkId))) ⟨1⟩ .pay) 30
  let deadSafeOk := !onBattlefield gDkDone "Frenzied Raider Test" && gDkDone.stack.isEmpty
  -- (iv) Attacker bounced before Frenzy resolves (CR 400.7) -> resolves safely, card sits in hand
  let gBo0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frBounce ⟨0⟩
  let boId := (namedPermanent gBo0 "Frenzied Raider Test").id
  let boSpell := (handCardNamed gBo0 ⟨0⟩ "Unsummon Frenzy Test").id
  let gBoStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gBo0 #[boId]) #[]) ⟨0⟩ 4
  let gBoDone := Idle.settle (mustApply (mustApply (mustApply gBoStack ⟨0⟩ (.cast boSpell)) ⟨0⟩ (.target (.permanent boId))) ⟨0⟩ .pay) 30
  let bounceOk :=
    !onBattlefield gBoDone "Frenzied Raider Test" &&
    (gBoDone.player ⟨0⟩).hand.any (fun id => gBoDone.name (gBoDone.object! id) == "Frenzied Raider Test")
  -- (v) Attacker blinked before Frenzy resolves (CR 400.7) -> new object does NOT get +2/+0!
  let gBl0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frBlink ⟨0⟩
  let blId := (namedPermanent gBl0 "Frenzied Raider Test").id
  let blSpell := (handCardNamed gBl0 ⟨0⟩ "Blink Frenzy Test").id
  let gBlStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gBl0 #[blId]) #[]) ⟨0⟩ 4
  let gBlDone := Idle.settle (mustApply (mustApply (mustApply gBlStack ⟨0⟩ (.cast blSpell)) ⟨0⟩ (.target (.permanent blId))) ⟨0⟩ .pay) 30
  let blNew := namedPermanent gBlDone "Frenzied Raider Test"
  let blinkOk :=
    blNew.id != blId &&
    gBlDone.power blNew == 1 &&
    gBlDone.toughness blNew == 1
  -- (vi) Attacker phased out before Frenzy resolves (CR 702.26b) -> does NOT receive +2/+0!
  let gPh0 := addToHand (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frPhaseOutSpell ⟨0⟩
  let phId := (namedPermanent gPh0 "Frenzied Raider Test").id
  let phSpell := (handCardNamed gPh0 ⟨0⟩ "Phase Out Frenzy Test").id
  let gPhStack := frEveryColor (frDeclareBlockersToStack (frAttackIntoBlockers gPh0 #[phId]) #[]) ⟨0⟩ 4
  let gPhDone := Idle.settle (mustApply (mustApply (mustApply gPhStack ⟨0⟩ (.cast phSpell)) ⟨0⟩ (.target (.permanent phId))) ⟨0⟩ .pay) 30
  let phasedOutOk :=
    (gPhDone.object! phId).status.phasedOut &&
    !gPhDone.activeEffects.any (fun (_, s) => match s with | .pump oid _ _ => oid == phId | _ => false)
  -- (vii) Crewed Vehicle with Frenzy 2 triggers when unblocked and deals 4 combat damage!
  let gVh0 := addPermanent (addPermanent frMain frVehicle ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let vhId := (namedPermanent gVh0 "Frenzy Chariot Test").id
  let pilotId := (namedPermanent gVh0 "Vanilla Bear Frenzy Test").id
  let gVhCrewed := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gVhStack := frDeclareBlockersToStack (frAttackIntoBlockers gVhCrewed #[vhId]) #[]
  let gVhPost := skipTo gVhStack .postcombatMain 80
  let vehicleOk :=
    gVhStack.stack.size == 1 &&
    gVhPost.power (gVhPost.object! vhId) == 4 &&
    gVhPost.toughness (gVhPost.object! vhId) == 2 &&
    frLife gVhPost ⟨1⟩ == 16
  loseAllAfterTrigOk && ctrlChangeOk && deadSafeOk && bounceOk && blinkOk && phasedOutOk && vehicleOk

/-! ### 4. CR 702.68b: Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Frenzy 1, frenzy 1` -> 2 independent triggers -> +2/+0 (4/2)
  let gDs0 := addPermanent frMain frDoubleSame ⟨0⟩ ⟨0⟩
  let dsId := (namedPermanent gDs0 "Twin-Fury Berserker Test").id
  let gDsStack := frDeclareBlockersToStack (frAttackIntoBlockers gDs0 #[dsId]) #[]
  let gDsRes := Idle.settle gDsStack 20
  let dupSameOk :=
    gDsStack.stack.size == 2 &&
    gDsRes.power (gDsRes.object! dsId) == 4 &&
    gDsRes.toughness (gDsRes.object! dsId) == 2
  -- (ii) Printed mixed `Frenzy 1, frenzy 2` -> prompts CR 603.3b trigger ordering -> +3/+0 (5/2)
  let gDm0 := addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩
  let dmId := (namedPermanent gDm0 "Raging Berserker Test").id
  let gDmRaw := mustApply (frAttackIntoBlockers gDm0 #[dmId]) ⟨1⟩ (.declareBlockers #[])
  let dmPromptedOrder := gDmRaw.pending == .chooseTriggerToStack ⟨0⟩ && gDmRaw.waitingTriggers.size == 2
  let gDmStack := frStackWaitingTriggers gDmRaw
  let gDmRes := Idle.settle gDmStack 20
  let dupMixedOk :=
    dmPromptedOrder &&
    gDmStack.stack.size == 2 &&
    gDmRes.power (gDmRes.object! dmId) == 5 &&
    gDmRes.toughness (gDmRes.object! dmId) == 2
  -- (iii) *Stifle* counters ONE of the two triggers on `Frenzy 1, frenzy 2`: only the other resolves (3/2 or 4/2, NOT 5/2!)
  let gSt0 := addToHand (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) frStifle ⟨1⟩
  let stId := (namedPermanent gSt0 "Raging Berserker Test").id
  let stCard := (handCardNamed gSt0 ⟨1⟩ "Stifle Frenzy Test").id
  let gStStack := frDeclareBlockersToStack (frAttackIntoBlockers gSt0 #[stId]) #[]
  let topTrigId := gStStack.stack.back!.objectId
  let gStP1 := frEveryColor (mustApply gStStack ⟨0⟩ .pass) ⟨1⟩ 4
  let gStDone := Idle.settle (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    gStStack.stack.size == 2 &&
    ((gStDone.power (gStDone.object! stId) == 3 && gStDone.toughness (gStDone.object! stId) == 2) ||
     (gStDone.power (gStDone.object! stId) == 4 && gStDone.toughness (gStDone.object! stId) == 2))
  -- (iv) Two *Frenzy Sliver*s (`All Sliver creatures have frenzy 1.` x2) + vanilla Sliver (1/1):
  -- unblocked vanilla Sliver has two separate Frenzy 1 instances -> 2 triggers -> 3/1!
  let gSl0 := addPermanent (addPermanent (addPermanent frMain frFrenzySliver ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩
  let slVan := (namedPermanent gSl0 "Metallic Sliver Frenzy Test").id
  let gSlStack := frDeclareBlockersToStack (frAttackIntoBlockers gSl0 #[slVan]) #[]
  let gSlRes := Idle.settle gSlStack 20
  let doubleFrenzySliverOk :=
    gSlStack.stack.size == 2 &&
    gSlRes.power (gSlRes.object! slVan) == 3 &&
    gSlRes.toughness (gSlRes.object! slVan) == 1
  -- (v) Printed Frenzy 2 + Global Lord (Frenzy 1) + Equipment (Frenzy 2) -> 3 triggers -> +5/+0 (1/1 -> 6/1)!
  let gTri0 := frEveryColor (addPermanent (addPermanent (addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩) frGlobalLord ⟨0⟩ ⟨0⟩) frEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let triR := (namedPermanent gTri0 "Frenzied Raider Test").id
  let triEq := (namedPermanent gTri0 "Axe of Frenzy Test").id
  let gTriEq := Idle.settle (mustApply (mustApply (mustApply gTri0 ⟨0⟩ (.activate triEq 0)) ⟨0⟩ (.target (.permanent triR))) ⟨0⟩ .pay) 20
  let gTriStack := frDeclareBlockersToStack (frAttackIntoBlockers gTriEq #[triR]) #[]
  let gTriRes := Idle.settle gTriStack 30
  let tripleStackOk :=
    gTriStack.stack.size == 3 &&
    gTriRes.power (gTriRes.object! triR) == 6 &&
    gTriRes.toughness (gTriRes.object! triR) == 1
  -- (vi) Double-cast temporary grant (`Bloodlust Frenzy`: Frenzy 2) on vanilla 2/2 -> 2 triggers -> +4/+0 (6/2), then expires at cleanup!
  let gDc0 := addToHand (addToHand (frEveryColor (addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) frGrantSpell ⟨0⟩) frGrantSpell ⟨0⟩
  let dcBear := (namedPermanent gDc0 "Vanilla Bear Frenzy Test").id
  let dcSp1 := (handCardNamed gDc0 ⟨0⟩ "Bloodlust Frenzy Test").id
  let gDc1 := Idle.settle (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcSp1)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let dcSp2 := (handCardNamed gDc1 ⟨0⟩ "Bloodlust Frenzy Test").id
  let gDc2 := Idle.settle (mustApply (mustApply (mustApply gDc1 ⟨0⟩ (.cast dcSp2)) ⟨0⟩ (.target (.permanent dcBear))) ⟨0⟩ .pay) 20
  let gDcStack := frDeclareBlockersToStack (frAttackIntoBlockers gDc2 #[dcBear]) #[]
  let gDcRes := Idle.settle gDcStack 20
  let gDcPost := skipTo gDcRes .postcombatMain 80
  let gDcNext := frNextMainOf gDcPost ⟨1⟩
  let doubleTempOk :=
    gDcStack.stack.size == 2 &&
    gDcRes.power (gDcRes.object! dcBear) == 6 &&
    gDcRes.toughness (gDcRes.object! dcBear) == 2 &&
    frLife gDcPost ⟨1⟩ == 14 &&
    onBattlefield gDcNext "Vanilla Bear Frenzy Test" &&
    gDcNext.power (gDcNext.object! dcBear) == 2 &&
    gDcNext.effectiveKeywords (gDcNext.object! dcBear) == #[]
  dupSameOk && dupMixedOk && stifleOneOk && doubleFrenzySliverOk && tripleStackOk && doubleTempOk

/-! ### 5. CR 613 Layers (1a, 3, 6, 7b–7d), Face-Down (CR 708), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Hasty Marauder (Haste, Frenzy 1) copies Frenzy 1 and triggers when unblocked!
  let gCp0 := addPermanent (addToHand (frEveryColor frMain ⟨0⟩ 6) frClone ⟨0⟩) frHasteRaider ⟨0⟩ ⟨0⟩
  let hrId := (namedPermanent gCp0 "Hasty Marauder Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Frenzy Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some hrId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != hrId && gCpEnt.name o == "Hasty Marauder Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClStack := frDeclareBlockersToStack (frAttackIntoBlockers gCpEnt #[cl.id]) #[]
      let gClRes := Idle.settle gClStack 20
      gClStack.stack.size == 1 &&
      gClRes.power (gClRes.object! cl.id) == 3 &&
      gClRes.toughness (gClRes.object! cl.id) == 2
  -- Clone copying a vanilla creature with a temporary Layer 6 Frenzy 2 grant does NOT copy Frenzy!
  let gT0 := addPermanent (addToHand (frEveryColor frMain ⟨0⟩ 6) frClone ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear Frenzy Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[.counted .frenzy 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Frenzy Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear Frenzy Test"
  let tempNotCopiedOk :=
    (gTEnt.effectiveKeywords (gTEnt.object! tSrc)).contains (.counted .frenzy 2) &&
    match tClone? with
    | some cl => !(gTEnt.effectiveKeywords cl).contains (.counted .frenzy 2)
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Frenzy intact and triggering!
  let gTc0 := addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Frenzied Raider Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .red .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let gTcStack := frDeclareBlockersToStack (frAttackIntoBlockers gTc1 #[tcId]) #[]
  let gTcRes := Idle.settle gTcStack 20
  let textChangeOk :=
    gTcStack.stack.size == 1 &&
    gTcRes.power (gTcRes.object! tcId) == 3 &&
    gTcRes.toughness (gTcRes.object! tcId) == 1
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: *Frenzy Sliver* (grants to all Slivers incl. itself & opponent's Slivers, NOT non-Slivers),
-- Tribal lord (`Other Slivers you control`), Aura, Emblem, Token with Frenzy,
-- `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, and `Backup`
#guard
  -- *Frenzy Sliver* grants Frenzy 1 to itself, your other Sliver, and opponent's Sliver, NOT to non-Slivers!
  let gFs0 := addPermanent (addPermanent (addPermanent frMain frFrenzySliver ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let fsSliver := (namedPermanent gFs0 "Frenzy Sliver Test").id
  let fsOtherSliver := (namedPermanent gFs0 "Metallic Sliver Frenzy Test").id
  let fsBear := (namedPermanent gFs0 "Vanilla Bear Frenzy Test").id
  let gFsSelfRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsSliver]) #[]) 20
  let gFsOtherRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsOtherSliver]) #[]) 20
  let gFsBearStack := frDeclareBlockersToStack (frAttackIntoBlockers gFs0 #[fsBear]) #[]
  let frenzySliverOk :=
    gFsSelfRes.power (gFsSelfRes.object! fsSliver) == 2 &&
    gFsSelfRes.toughness (gFsSelfRes.object! fsSliver) == 1 &&
    gFsOtherRes.power (gFsOtherRes.object! fsOtherSliver) == 2 &&
    gFsBearStack.stack.isEmpty
  -- Tribal lord (`Other Slivers you control have frenzy 2`) grants to other Sliver, NOT itself and NOT Bear
  let gTr0 := addPermanent (addPermanent (addPermanent frMain frTribalLord ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let trLord := (namedPermanent gTr0 "Sliver Chieftain Test").id
  let trSliv := (namedPermanent gTr0 "Metallic Sliver Frenzy Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Frenzy Test").id
  let gTrSlivRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trSliv]) #[]) 20
  let gTrLordStack := frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trLord]) #[]
  let gTrBearStack := frDeclareBlockersToStack (frAttackIntoBlockers gTr0 #[trBear]) #[]
  let tribalOk :=
    gTrSlivRes.power (gTrSlivRes.object! trSliv) == 3 &&
    gTrLordStack.stack.isEmpty &&
    gTrBearStack.stack.isEmpty
  -- Aura grant
  let gAu0 := addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := namedPermanent gAu0 "Vanilla Bear Frenzy Test"
  let gAu1 := addAttachedAura gAu0 frAura auBear ⟨0⟩ ⟨0⟩
  let gAuRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gAu1 #[auBear.id]) #[]) 20
  let auraOk := gAuRes.power (gAuRes.object! auBear.id) == 4 && gAuRes.toughness (gAuRes.object! auBear.id) == 2
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Frenzy Emblem"
    types := #[]
    staticAbilities := frGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Frenzy Test").id
  let gEmbRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gEmb0 #[embBear]) #[]) 20
  let emblemOk := gEmbRes.power (gEmbRes.object! embBear) == 3 && gEmbRes.toughness (gEmbRes.object! embBear) == 2
  -- Token created with haste and Frenzy 2 attacks immediately and gets +2/+0 (3/1)!
  let gTk0 := addToHand (frEveryColor frMain ⟨0⟩ 4) frTokenMaker ⟨0⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Berserker Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .goblin
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkStack := frDeclareBlockersToStack (frAttackIntoBlockers gTk1 #[tk.id]) #[]
      let gTkRes := Idle.settle gTkStack 20
      gTkStack.stack.size == 1 &&
      gTkRes.power (gTkRes.object! tk.id) == 3 &&
      gTkRes.toughness (gTkRes.object! tk.id) == 1
  -- Max speed — Frenzy 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addToHand (addPermanent frMain frMaxSpeedCard ⟨0⟩ ⟨0⟩) frMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Marauder Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Marauder Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs3Stack := frDeclareBlockersToStack (frAttackIntoBlockers gMs3 #[msId]) #[]
  let gMs4Res := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gMs4 #[msId]) #[]) 20
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Res.power (gMs4Res.object! msId) == 4 &&
    gMs4Res.toughness (gMs4Res.object! msId) == 2 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have frenzy 1
  let gSol0 := addPermanent (addPermanent frMain frSolvedCase ⟨0⟩ ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Blood Frenzy Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Frenzy Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (frDeclareBlockersToStack (frAttackIntoBlockers gSol0 #[solBear]) #[]).stack.isEmpty &&
    (let gSolRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gSol1 #[solBear]) #[]) 20
     gSolRes.power (gSolRes.object! solBear) == 3 && gSolRes.toughness (gSolRes.object! solBear) == 2)
  -- ∞ — Frenzy 2
  let gInf0 := addPermanent frMain frInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Berserker Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (frDeclareBlockersToStack (frAttackIntoBlockers gInf0 #[infId]) #[]).stack.isEmpty &&
    (let gInfRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gInf1 #[infId]) #[]) 20
     gInfRes.power (gInfRes.object! infId) == 4 && gInfRes.toughness (gInfRes.object! infId) == 2)
  -- Backup 1 + Frenzy 2 transfers Frenzy 2 onto another creature until EOT!
  let gBk0 := addPermanent (addToHand (frEveryColor frMain ⟨0⟩ 6) frBackupCard ⟨0⟩) frVanilla22 ⟨0⟩ ⟨0⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Frenzy Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Frenzy Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gBkResolved #[bkBear]) #[]) 20
  -- 2/2 + 1/+1 counter from Backup 1 = 3/3, + Frenzy 2 = 5/3!
  let backupOk :=
    gBkRes.power (gBkRes.object! bkBear) == 5 &&
    gBkRes.toughness (gBkRes.object! bkBear) == 3
  frenzySliverOk && tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), Keyword Predicates (battlefield & graveyard), and Layer 7b / 7d interactions
#guard
  -- Selective `loseKeywords` removes Frenzy 2 while preserving Frenzy 1 on `Frenzy 1, frenzy 2`!
  let gRem0 := addToHand (frEveryColor (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) frLoseFrenzy2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Raging Berserker Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Calm Frenzy Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := frDeclareBlockersToStack (frAttackIntoBlockers gRem1 #[remId]) #[]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk :=
    gRemStack.stack.size == 1 &&
    gRemRes.power (gRemRes.object! remId) == 3 &&
    gRemRes.toughness (gRemRes.object! remId) == 2
  -- `loseAllAbilities` BEFORE declare blockers prevents Frenzy from triggering
  let gLa0 := addPermanent frMain frRaider1 ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Frenzied Raider Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (frDeclareBlockersToStack (frAttackIntoBlockers gLa1 #[laId]) #[]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Frenzy 1 -> triggers; grant Frenzy 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent frMain frVanilla22 ⟨0⟩ ⟨0⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear Frenzy Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .frenzy 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (frDeclareBlockersToStack (frAttackIntoBlockers gTsA2 #[tsAId]) #[]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[.counted .frenzy 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (frDeclareBlockersToStack (frAttackIntoBlockers gTsB2 #[tsAId]) #[]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Frenzy 1 (printed & later-granted), keeps Frenzy 2!
  let gCh0 := addPermanent (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) frCantHaveFrenzy1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Raging Berserker Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[.counted .frenzy 1] } .none) .untilEndOfTurn)
  let gChStack := frDeclareBlockersToStack (frAttackIntoBlockers gCh1 #[chId]) #[]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk :=
    gChStack.stack.size == 1 &&
    gChRes.power (gChRes.object! chId) == 4 &&
    gChRes.toughness (gChRes.object! chId) == 2
  -- CR 613.8 Layer 6 dependency: `"Creatures with frenzy have first strike."` + `"All Sliver creatures have frenzy 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent frMain frPredicateDepFirstStrike ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩
  let depSliv1 := (namedPermanent gDep1 "Metallic Sliver Frenzy Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent frMain frFrenzySliver ⟨0⟩ ⟨0⟩) frVanillaSliver ⟨0⟩ ⟨0⟩) frPredicateDepFirstStrike ⟨0⟩ ⟨0⟩
  let depSliv2 := (namedPermanent gDep2 "Metallic Sliver Frenzy Test").id
  let depOk :=
    gDep1.hasFirstStrike (gDep1.object! depSliv1) &&
    gDep2.hasFirstStrike (gDep2.object! depSliv2)
  -- Keyword predicates: `"Creatures with frenzy get +1/+1"` (includes Frenzy 0!),
  -- `"Creatures without frenzy can't block"`, and graveyard creature-with-frenzy query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent frMain frPredicateBuff ⟨0⟩ ⟨0⟩) frWithoutCantBlock ⟨0⟩ ⟨0⟩) frZeroFrenzy ⟨0⟩ ⟨0⟩) frVanilla22 ⟨1⟩ ⟨1⟩) frRaider1 ⟨1⟩ ⟨1⟩)
    frHasteRaider ⟨0⟩ (.graveyard ⟨0⟩)
  let prZ := (namedPermanent gPr0 "Calm Striker Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Frenzy Test").id
  let prRdr := (namedPermanent gPr0 "Frenzied Raider Test").id
  let gPrBlk := frAttackIntoBlockers gPr0 #[prZ]
  let gyFrenzyMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.param (.counted .frenzy))]))
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prRdr) == 2 && gPr0.toughness (gPr0.object! prRdr) == 2 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prRdr) (gPrBlk.object! prZ) &&
    frIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    frIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prRdr, prZ)]) &&
    gyFrenzyMatches.size == 1
  -- Layer 7b setBasePT + Layer 7c Frenzy: set base P/T to 1/1 on 2/2 with Frenzy 1+2 (+3/+0) -> 4/1!
  let gL7b0 := addToHand (addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩) frSetBase11 ⟨0⟩
  let l7bId := (namedPermanent gL7b0 "Raging Berserker Test").id
  let l7bSpell := (handCardNamed gL7b0 ⟨0⟩ "Shrink Base Frenzy Test").id
  let gL7bRes := frEveryColor (Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gL7b0 #[l7bId]) #[]) 20) ⟨0⟩ 4
  let gL7bShrunk := Idle.settle (mustApply (mustApply (mustApply gL7bRes ⟨0⟩ (.cast l7bSpell)) ⟨0⟩ (.target (.permanent l7bId))) ⟨0⟩ .pay) 20
  let layer7bOk :=
    gL7bShrunk.power (gL7bShrunk.object! l7bId) == 4 &&
    gL7bShrunk.toughness (gL7bShrunk.object! l7bId) == 1
  -- Layer 7d switchPT + Layer 7c Frenzy: 1/5 Frenzy 2 gets +2/+0 -> 3/5 -> switched -> 5/3!
  let gL7d0 := addToHand (addPermanent frMain frSwitchCandidate ⟨0⟩ ⟨0⟩) frSwitchPT ⟨0⟩
  let l7dId := (namedPermanent gL7d0 "Bulwark Berserker Test").id
  let l7dSpell := (handCardNamed gL7d0 ⟨0⟩ "Switch Stats Frenzy Test").id
  let gL7dRes := frEveryColor (Idle.settle (frDeclareBlockersToStack (frAttackIntoBlockers gL7d0 #[l7dId]) #[]) 20) ⟨0⟩ 4
  let gL7dSw := Idle.settle (mustApply (mustApply (mustApply gL7dRes ⟨0⟩ (.cast l7dSpell)) ⟨0⟩ (.target (.permanent l7dId))) ⟨0⟩ .pay) 20
  let layer7dOk :=
    gL7dSw.power (gL7dSw.object! l7dId) == 5 &&
    gL7dSw.toughness (gL7dSw.object! l7dId) == 3
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk && layer7bOk && layer7dOk

-- 5d. Face-down Morph masking (CR 708.2a): hidden while face down, works if turned face up before
-- blockers, does NOT retroactively trigger if turned face up after blockers, and Layer 6 grant works face down
#guard
  let gFd0 := frEveryColor (addPermanent frMain frMorphRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Marauder Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when unblocked -> no Frenzy trigger, stays 2/2
  let gFdStack := frDeclareBlockersToStack (frAttackIntoBlockers gFd #[mId]) #[]
  let faceDownNoTrig := gFdStack.stack.isEmpty && gFdStack.power (gFdStack.object! mId) == 2
  -- (ii) Turning face up AFTER blockers are declared (in declare-blockers priority) does NOT retroactively trigger Frenzy!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (frEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterBlockNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    gTurnedAfter.power (gTurnedAfter.object! mId) == 2
  -- (iii) Turning face up BEFORE blockers are declared -> Frenzy 2 triggers -> 4/2!
  let gTurnedBefore := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := frDeclareBlockersToStack (frAttackIntoBlockers gTurnedBefore #[mId]) #[]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeBlockTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    gBeforeRes.power (gBeforeRes.object! mId) == 4 &&
    gBeforeRes.toughness (gBeforeRes.object! mId) == 2
  -- (iv) Face-down Morph granted Frenzy 2 in Layer 6 -> triggers while still face down -> 4/2!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[.counted .frenzy 2] } .none) .untilEndOfTurn)
  let gFdGrantStack := frDeclareBlockersToStack (frAttackIntoBlockers gFdGrant #[mId]) #[]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    gFdGrantRes.power (gFdGrantRes.object! mId) == 4 &&
    gFdGrantRes.toughness (gFdGrantRes.object! mId) == 2
  faceDownNoTrig && afterBlockNoRetroOk && beforeBlockTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling (Sliver doubler doubles Frenzy; attack-trigger doubler does NOT per CR 509.3g),
-- 3-player FFA (mixed blocked/unblocked + CR 506.4c / 509.1h / 800.4 departed defender before & during Declare Blockers),
-- Two-Headed Giant joint blocking & shared team life (CR 810.7 / 805.10d / 810.9), and `Game.replayEvents` determinism
#guard
  -- (i) Sliver permanent trigger doubler DOUBLES Frenzy 1 -> 2 triggers -> +2/+0 (3/1)
  let gSd0 := addPermanent (addPermanent frMain frSliverDoubler ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩
  let sdSliv := (namedPermanent gSd0 "Frenzy Sliver Test").id
  let gSdStack := frDeclareBlockersToStack (frAttackIntoBlockers gSd0 #[sdSliv]) #[]
  let gSdRes := Idle.settle gSdStack 20
  let sliverDoublerOk :=
    gSdStack.stack.size == 2 &&
    gSdRes.power (gSdRes.object! sdSliv) == 3 &&
    gSdRes.toughness (gSdRes.object! sdSliv) == 1
  -- (ii) Attack-trigger-only doubler does NOT double Frenzy 1 (CR 509.3g) -> 1 trigger -> +1/+0 (2/1)
  let gAd0 := addPermanent (addPermanent frMain frAttackDoubler ⟨0⟩ ⟨0⟩) frFrenzySliver ⟨0⟩ ⟨0⟩
  let adSliv := (namedPermanent gAd0 "Frenzy Sliver Test").id
  let gAdStack := frDeclareBlockersToStack (frAttackIntoBlockers gAd0 #[adSliv]) #[]
  let gAdRes := Idle.settle gAdStack 20
  let attackDoublerNoDoubleOk :=
    gAdStack.stack.size == 1 &&
    gAdRes.power (gAdRes.object! adSliv) == 2 &&
    gAdRes.toughness (gAdRes.object! adSliv) == 1
  -- (iii-a) 3-player FFA: attack Player 1 (blocked) and Player 2 (unblocked) simultaneously ->
  -- ONLY the unblocked attacker triggers Frenzy!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent g3p0 frRaider1 ap3 ap3) frHasteRaider ap3 ap3) frVanilla22 opp3A opp3A
  let r3 := (namedPermanent g3p1 "Frenzied Raider Test").id
  let h3 := (namedPermanent g3p1 "Hasty Marauder Test").id
  let blk3A := (namedPermanent g3p1 "Vanilla Bear Frenzy Test").id
  let g3pAtk := skipToPending g3p1 .declareAttackers 40
  let g3pDecl := mustApply g3pAtk ap3 (.declareAttackers #[r3, h3] (each := #[some opp3A, some opp3B]))
  let g3pBlk1 := skipToPending g3pDecl .declareBlockers 40
  -- opp3A blocks r3; opp3B leaves h3 unblocked
  let g3pBlk2 := mustApply g3pBlk1 opp3A (.declareBlockers #[(blk3A, r3)])
  let g3pStack := frStackWaitingTriggers (mustApply g3pBlk2 opp3B (.declareBlockers #[]))
  let g3pRes := Idle.settle g3pStack 30
  let threePlayerMixedOk :=
    g3pStack.stack.size == 1 &&
    g3pRes.power (g3pRes.object! r3) == 1 &&
    g3pRes.power (g3pRes.object! h3) == 3
  -- (iii-b) 3-player FFA CR 506.4c / 509.1h / 509.3g / 800.4: Player 0 attacks ONLY Player 1 with Frenzy 2;
  -- Player 1 concedes BEFORE Declare Blockers (during Declare Attackers priority) while Player 2 lives ->
  -- attacker remains attacking (CR 506.4c), becomes unblocked in Declare Blockers (`Turns.lean`, CR 509.1h),
  -- and triggers Frenzy 2 (+2/+0 -> 3/1)!
  let g3d0 := addPermanent g3p0 frRaider1 ap3 ap3
  let r3d := (namedPermanent g3d0 "Frenzied Raider Test").id
  let g3dAtk := mustApply (skipToPending g3d0 .declareAttackers 40) ap3 (.declareAttackers #[r3d] (defender := some opp3A))
  let g3dConc := mustApply g3dAtk opp3A .concede
  let g3dPost := skipTo g3dConc .postcombatMain 80
  let departedBeforeBlockersOk :=
    !g3dPost.over &&
    !g3dPost.stillInGame opp3A &&
    g3dPost.power (g3dPost.object! r3d) == 3 &&
    g3dPost.toughness (g3dPost.object! r3d) == 1
  -- (iii-c) 3-player FFA CR 506.4c / 509.1h / 800.4j: Player 1 concedes DURING `Pending.declareBlockers` ->
  -- `Leaving/Redirect.lean` emits `remainedUnblocked` -> triggers Frenzy 2 (+2/+0 -> 3/1)!
  let g3eBlk := frAttackIntoBlockers g3d0 #[r3d] (defender := opp3A)
  let g3eConc := mustApply g3eBlk opp3A .concede
  let g3ePost := skipTo g3eConc .postcombatMain 80
  let departedDuringBlockersOk :=
    !g3ePost.over &&
    !g3ePost.stillInGame opp3A &&
    g3ePost.power (g3ePost.object! r3d) == 3 &&
    g3ePost.toughness (g3ePost.object! r3d) == 1
  -- (iv) Two-Headed Giant (CR 810.7 / 805.10d / 810.9):
  -- (a) Teammate `oppB` blocks Frenzy attacker attacking `oppA` -> blocked -> Frenzy does NOT trigger!
  -- (b) Unblocked against defending team -> Frenzy 2 triggers once (1/1 -> 3/1) and deals 3 to team life (30 -> 27)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2h1 := addPermanent (addPermanent g2h0 frRaider1 p0 p0) frVanilla22 oppB oppB
  let r2h := (namedPermanent g2h1 "Frenzied Raider Test").id
  let blkB2h := (namedPermanent g2h1 "Vanilla Bear Frenzy Test").id
  let g2hBlk := frAttackIntoBlockers g2h1 #[r2h] (defender := oppA)
  let g2hBlockedStack := frDeclareBlockersToStack g2hBlk #[(blkB2h, r2h)]
  let g2hUnbStack := frDeclareBlockersToStack g2hBlk #[]
  let g2hUnbPost := skipTo g2hUnbStack .postcombatMain 80
  let twoHgOk :=
    g2hBlockedStack.stack.isEmpty &&
    g2hBlockedStack.power (g2hBlockedStack.object! r2h) == 1 &&
    g2hUnbStack.stack.size == 1 &&
    g2hUnbPost.power (g2hUnbPost.object! r2h) == 3 &&
    frLife g2hUnbPost oppA == 27 &&
    frLife g2hUnbPost oppB == 27
  -- (v) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent frMain frDoubleMixed ⟨0⟩ ⟨0⟩
  let rpId := (namedPermanent gRp0 "Raging Berserker Test").id
  let gRpEnd := skipTo (frDeclareBlockersToStack (frAttackIntoBlockers gRp0 #[rpId]) #[]) .postcombatMain 100
  let replayed := Game.replayEvents gRpEnd.events
  let replayOk :=
    replayed == gRpEnd &&
    replayed.power (replayed.object! rpId) == 5 &&
    replayed.toughness (replayed.object! rpId) == 2 &&
    frLife replayed ⟨1⟩ == 15
  sliverDoublerOk && attackDoublerNoDoubleOk && threePlayerMixedOk &&
    departedBeforeBlockersOk && departedDuringBlockersOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Frenzy
end

/-! ## Consolidated from `JobSelect.lean` -/

section
/-!
# Job Select (CR 702.182)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.182 (`702.182a`):
- Parser, AST, `MechanicKeyword.jobSelect`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasJobSelect`, `KeywordAbility.expand`, `KeywordAbility.displayOrder`,
  `TokenSpec.jobSelectHero`, `HasTextChange` identity, negative invalid/parameterized parse
  guards, and `renderFullOracle` structural `BEq CardDef` round-trips across standalone,
  inline, duplicate, static/tribal/temporary/mass grant, Equipment/Aura, token, mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate (`with` / `without job select`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.182a core ETB trigger semantics: casting and direct-to-battlefield entry trigger
  onto the stack with a priority window before token creation, creating an exact `1/1`
  colorless Hero creature token (`isToken = true`, `name = "Hero"`, `types = #[.creature]`,
  `subtypes = #[.hero]`, `colors = ColorSet.empty`, `manaValue = 0`, untapped, summoning sick)
  and immediately attaching the Equipment to it; Equipment static buffs/subtypes/haste apply
  immediately; re-equipping leaves the `1/1` Hero alive; mid-resolution CR 704.3 SBA safety
  under static `-1 / -1` when the Equipment grants toughness vs. CR 704.5f death without toughness;
  CR 115.10a non-targeting bypasses Shroud/Hexproof; CR 702.16d / 701.3b protection blocks
  attachment while still creating the Hero token; non-battlefield cast-countered/discard/mill
  events do NOT trigger Job select
- Mid-stack resolution & CR 113.7a / 301.5c–d / 400.7 / 609.3 / 700.7 / 701.3b / 702.26b edge
  cases: Equipment destroyed/bounced/exiled before resolution still creates the Hero token;
  blinked Equipment creates a new object (CR 400.7) so the old trigger creates a Hero without
  attaching while the new trigger attaches to its own Hero; phased-out Equipment (CR 702.26b);
  ability loss mid-stack (CR 113.7a); opponent stealing Equipment mid-stack (CR 301.5d / 701.3a:
  original controller creates the Hero and the opponent-controlled Equipment still attaches);
  animated creature-Equipment (CR 301.5c) and non-Equipment permanents (CR 700.7) still create
  the Hero without attaching; losing Equipment subtype mid-stack; re-attaching from an existing
  creature when a second trigger resolves
- CR 113.2c cumulative multiple instances: printed duplicate `Job select`, printed + static
  grant, dual static grants, *Stifle* countering one trigger while the other resolves, and
  token/creature ETB watcher counts
- CR 616.1 token-creation replacements & CR 301.5c / 701.3a–b legal-host attachment pool
  filtering: token doubler (*Anointed Procession*) creates two Heroes and prompts interactive
  `Pending.chooseObjects` selection; extra noncreature Food token replacement (*Peregrin Took*
  wording) filters out the illegal Food and attaches directly to the Hero with zero spurious
  prompt; token doubler with an animated creature-Equipment or protection-from-artifacts Heroes
  produces zero spurious prompt; token-type replacement (*Divine Visitation*-style) attaches to
  the replaced creature token; non-commuting CR 616.1 doubler + extra-Food replacement pauses
  for ordering and then offers ONLY the legal Hero creatures for attachment
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): clones/copies (CR 707.2),
  Layer 3 text-change immunity (CR 612.2), Layer 6 grants (static Equipment grant, Aura, Emblem,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup), Layer 6
  removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, `"with"`/`"without job select"` predicates
  (battlefield & graveyard), and Morph/Manifest face-down masking
- CR 603.2d trigger doubling (artifact/permanent ETB doubler doubles Job select; attack-trigger-only
  doubler does not; artifact-and-creature ETB suppressor suppresses it), 3-player FFA multiplayer
  (incl. CR 800.4a controller departure), Two-Headed Giant per-head control isolation (CR 810.5),
  and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.JobSelect
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def jsMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def jsEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def jsRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def jsStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Cast a non-targeted spell from `caster`'s hand, pay its cost, and resolve the spell onto the
battlefield, stopping with any resulting ETB triggers sitting on the stack. -/
private def jsCastToEtbStack (g : Game) (caster : PlayerId) (cardId : ObjectId) : Game :=
  let g1 := mustApply (mustApply g caster (.cast cardId)) caster .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  jsStackWaitingTriggers g2

/-- Put `c` directly onto the battlefield under `ctrl` via a resolution move (without casting),
stopping with any ETB triggers sitting on the stack. -/
private def jsPutToBattlefieldEtbStack (g : Game) (c : CardDef) (ctrl : PlayerId) : Game × ObjectId :=
  let g0 := addToHand g c ctrl
  let cid := (handCardNamed g0 ctrl c.name).id
  let g1 := g0.applyAbilityEffect ctrl
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some cid)
  let g2 := jsStackWaitingTriggers (g1.receivePriority g1.activePlayer)
  let pid := (g2.battlefield.filter (fun o => g2.name o == c.name && g2.controlledBy o ctrl)).back?.map (·.id)
    |>.getD cid
  (g2, pid)

/-- All live Hero creature tokens on the battlefield controlled by `p`. -/
private def jsHeroTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .hero

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def jsFoodTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

/-- All live Treasure tokens on the battlefield controlled by `p`. -/
private def jsTreasureTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .treasure

/-- All live Angel tokens on the battlefield controlled by `p`. -/
private def jsAngelTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .angel

private def jsIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def jsIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.182a) -/

private def jsWarriorsSword : CardDef :=
  fromOracle [
    "Warrior's Sword Test", "{3}{R}", "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this Equipment to it.)",
    "Equipped creature gets +3/+2 and is a Warrior in addition to its other types.",
    "Equip {5}"
  ]

private def jsWhiteMagesStaff : CardDef :=
  fromOracle [
    "White Mage's Staff Test", "{1}{W}", "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +1/+1, has \"Whenever this creature attacks, you gain 1 life,\" and is a Cleric in addition to its other types.",
    "Equip {3}"
  ]

private def jsPlainJobEquipment : CardDef :=
  fromOracle [
    "Heroic Blade Test", "{2}", "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +2/+2.",
    "Equip {2}"
  ]

private def jsZeroBuffEquipment : CardDef :=
  fromOracle [
    "Ceremonial Emblem Test", "{1}", "Artifact — Equipment",
    "Job select",
    "Equip {1}"
  ]

private def jsHasteEquipment : CardDef :=
  fromOracle [
    "Swift Boots Test", "{2}", "Artifact — Equipment",
    "Job select",
    "Equipped creature has haste.",
    "Equip {1}"
  ]

private def jsInlineFlash : CardDef :=
  fromOracle [
    "Ambush Gear Test", "{2}", "Artifact — Equipment",
    "Flash, job select",
    "Equipped creature gets +1/+0.",
    "Equip {2}"
  ]

private def jsDoublePrinted : CardDef :=
  fromOracle [
    "Twin Job Gear Test", "{3}", "Artifact — Equipment",
    "Job select",
    "Job select",
    "Equipped creature gets +1/+1.",
    "Equip {2}"
  ]

private def jsDoubleInline : CardDef :=
  fromOracle [
    "Twin Inline Gear Test", "{3}", "Artifact — Equipment",
    "Job select, job select",
    "Equip {2}"
  ]

private def jsNonEquipmentArtifact : CardDef :=
  fromOracle [
    "Relic of Heroes Test", "{2}", "Artifact",
    "Job select"
  ]

private def jsNonEquipmentCreature : CardDef :=
  fromOracle [
    "Recruiter Automaton Test", "{2}", "Artifact Creature — Construct", "2/2",
    "Job select"
  ]

private def jsPlainEquipment : CardDef :=
  fromOracle [
    "Plain Short Sword Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def jsVanillaBear : CardDef :=
  fromOracle [
    "Vanilla Bear Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def jsStaticEquipmentGrant : CardDef :=
  fromOracle [
    "Job Armory Test", "{2}{W}", "Enchantment",
    "Equipment you control have job select."
  ]

private def jsStaticArtifactGrant : CardDef :=
  fromOracle [
    "Guild Hall Test", "{3}{W}", "Enchantment",
    "Artifacts you control have job select."
  ]

private def jsTempGrantSpell : CardDef :=
  fromOracle [
    "Assign Job Test", "{W}", "Instant",
    "Target artifact gains job select until end of turn."
  ]

private def jsEquipGrant : CardDef :=
  fromOracle [
    "Mentor's Mantle Test", "{2}", "Artifact — Equipment",
    "Equipped creature has job select.",
    "Equip {1}"
  ]

private def jsAuraGrant : CardDef :=
  fromOracle [
    "Job Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent has job select."
  ]

private def jsTokenWithJobSelect : CardDef :=
  fromOracle [
    "Forge Job Blade Test", "{2}{W}", "Sorcery",
    "Create a colorless Equipment artifact token with job select."
  ]

private def jsMaxSpeedEquip : CardDef :=
  fromOracle [
    "Speed Blade Test", "{2}", "Artifact — Equipment",
    "Max speed — Job select",
    "Equipped creature gets +2/+1.",
    "Equip {2}"
  ]

private def jsSolvedCase : CardDef :=
  fromOracle [
    "Case of the Guild Jobs Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Equipment you control have job select."
  ]

private def jsInfinityEquip : CardDef :=
  fromOracle [
    "Harnessed Blade Test", "{2}", "Artifact — Equipment",
    "{1}: Harness Harnessed Blade Test.",
    "∞ — Job select",
    "Equip {1}"
  ]

private def jsBackupCreature : CardDef :=
  fromOracle [
    "Job Trainer Test", "{3}{W}", "Creature — Human Advisor", "2/2",
    "Backup 1",
    "Job select"
  ]

private def jsPredBuff : CardDef :=
  fromOracle [
    "Heroic Forge Test", "{2}{W}", "Enchantment",
    "Creatures with job select get +1/+1."
  ]

private def jsPredDepIndestructible : CardDef :=
  fromOracle [
    "Guild Protection Test", "{2}{W}", "Enchantment",
    "Artifacts with job select have indestructible."
  ]

private def jsWithoutCantBlock : CardDef :=
  fromOracle [
    "Job Barrier Test", "{2}{W}", "Enchantment",
    "Creatures without job select can't block."
  ]

private def jsLoseJobSelectSpell : CardDef :=
  fromOracle [
    "Strip Job Test", "{U}", "Instant",
    "Target permanent loses job select until end of turn."
  ]

private def jsStaticLoseAllArtifacts : CardDef :=
  fromOracle [
    "Nullify Artifacts Test", "{2}{U}", "Enchantment",
    "Artifacts lose all abilities."
  ]

private def jsStaticLoseJobSelect : CardDef :=
  fromOracle [
    "Ban Jobs Test", "{2}{W}", "Enchantment",
    "Equipment lose job select."
  ]

private def jsCantHaveJobSelect : CardDef :=
  fromOracle [
    "Job Embargo Test", "{2}{W}", "Enchantment",
    "Artifacts your opponents control can't have job select."
  ]

private def jsNightOfSouls : CardDef :=
  fromOracle [
    "Cursed Miasma Test", "{2}{B}{B}", "Enchantment",
    "All creatures get -1/-1."
  ]

private def jsShroudEnchantment : CardDef :=
  fromOracle [
    "Veil of Heroes Test", "{2}{U}", "Enchantment",
    "Creatures you control have shroud."
  ]

private def jsHexproofEnchantment : CardDef :=
  fromOracle [
    "Aegis of Heroes Test", "{2}{G}", "Enchantment",
    "Creatures you control have hexproof."
  ]

private def jsHeroProtArtifacts : CardDef :=
  fromOracle [
    "Artifact Ward Test", "{2}{W}", "Enchantment",
    "Hero creatures have protection from artifacts."
  ]

private def jsHeroProtRed : CardDef :=
  fromOracle [
    "Crimson Ward Test", "{2}{W}", "Enchantment",
    "Colorless creatures have protection from red."
  ]

private def jsAnimateArtifact : CardDef :=
  fromOracle [
    "Animate Gear Test", "{1}{U}", "Instant",
    "Target artifact becomes a 4/4 artifact creature until end of turn."
  ]

private def jsShatter : CardDef :=
  fromOracle [
    "Shatter Test", "{1}{R}", "Instant",
    "Destroy target artifact."
  ]

private def jsUnsummonArtifact : CardDef :=
  fromOracle [
    "Bounce Artifact Test", "{U}", "Instant",
    "Return target artifact to its owner's hand."
  ]

private def jsBlinkArtifact : CardDef :=
  fromOracle [
    "Blink Artifact Test", "{W}", "Instant",
    "Exile target artifact you control, then return it to the battlefield under its owner's control."
  ]

private def jsPhaseOutArtifact : CardDef :=
  fromOracle [
    "Phase Artifact Test", "{U}", "Instant",
    "Target artifact phases out."
  ]

private def jsStealArtifact : CardDef :=
  fromOracle [
    "Gain Control Gear Test", "{2}{U}", "Instant",
    "Gain control of target artifact."
  ]

private def jsStifle : CardDef :=
  fromOracle [
    "Stifle Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def jsCounterspell : CardDef :=
  fromOracle [
    "Counterspell Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def jsMorphJobEquipment : CardDef :=
  fromOracle [
    "Hidden Blade Test", "{2}", "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +2/+2.",
    "Equip {2}",
    "Morph {1}"
  ]

private def jsSculptingSteel : CardDef :=
  fromOracle [
    "Sculpting Steel Test", "{3}", "Artifact",
    "You may have Sculpting Steel Test enter as a copy of any artifact on the battlefield."
  ]

private def jsTokenDoubler : CardDef :=
  fromOracle [
    "Anointed Procession Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def jsExtraFoodRepl : CardDef :=
  fromOracle [
    "Extra Food Token Test", "{2}{G}", "Enchantment",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def jsAngelRepl : CardDef :=
  fromOracle [
    "Divine Mirror Test", "{3}{W}{W}", "Enchantment",
    "If one or more tokens would be created under your control, that many 4/4 white Angel creature tokens with flying and vigilance are created instead."
  ]

private def jsAllToTreasureRepl : CardDef :=
  fromOracle [
    "Gilded Mirror Test", "{3}{R}", "Enchantment",
    "If one or more tokens would be created under your control, that many Treasure tokens are created instead."
  ]

private def jsHeroWatcher : CardDef :=
  fromOracle [
    "Hero Welcome Test", "{1}{W}", "Enchantment",
    "Whenever a Hero you control enters, you gain 1 life."
  ]

private def jsPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def jsAttackDoubler : CardDef :=
  fromOracle [
    "Attack Doubler Test", "{3}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def jsEtbSuppressor : CardDef :=
  fromOracle [
    "Hush Orb Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

-- 1a. AST identity, parsing, tag round-trip, cumulative (CR 113.2c / 702.182a),
-- displayOrder, TokenSpec.jobSelectHero, KeywordAbility.expand, HasTextChange, and negative guards
#guard
  let tag := KeywordTag.simple (.mechanic .jobSelect)
  MechanicKeyword.ofName? "job select" == some .jobSelect &&
  MechanicKeyword.jobSelect.oracleName == "job select" &&
  MechanicKeyword.jobSelect.isCumulative &&
  MechanicKeyword.jobSelect.displayOffset == 26 &&
  SimpleKeyword.ofName? "job select" == some (.mechanic .jobSelect) &&
  SimpleKeyword.ofName? "JOB SELECT" == some (.mechanic .jobSelect) &&
  KeywordAbility.ofSimpleName? "job select" == some Keyword.jobSelect &&
  KeywordTag.ofOracle? "job select" == some tag &&
  KeywordTag.ofOracle? "Job Select" == some tag &&
  Keyword.jobSelect.isCumulative &&
  KeywordAbility.hasJobSelect #[Keyword.jobSelect] &&
  !KeywordAbility.hasJobSelect #[Keyword.flying] &&
  Keyword.jobSelect.matchesTag tag &&
  !Keyword.jobSelect.matchesTag (.simple .flying) &&
  Keyword.jobSelect.displayOrder == 61 &&
  Keyword.jobSelect.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  -- HasTextChange identity (CR 612.2)
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] Keyword.jobSelect == Keyword.jobSelect &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .hero .goblin] Keyword.jobSelect == Keyword.jobSelect &&
  -- Pure CR 702.182a expansion check
  (let exp := KeywordAbility.expand Keyword.jobSelect
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty) &&
  -- Exact TokenSpec.jobSelectHero characteristics (1/1 colorless Hero creature token)
  (match TokenSpec.jobSelectHero with
   | .custom s =>
     s.name?.isNone &&
     s.supertypes.isEmpty &&
     s.types == #[.creature] &&
     s.subtypes == #[.hero] &&
     s.colors == ColorSet.empty &&
     s.power? == some (.const 1) &&
     s.toughness? == some (.const 1) &&
     s.keywords.isEmpty &&
     s.abilities.isEmpty
   | _ => false) &&
  -- Negative parse guards: parameterized or malformed strings must NOT parse as Job select
  Parser.parseKeywordAbility "job select 1" == none &&
  Parser.parseKeywordAbility "job select {1}" == none &&
  Parser.parseKeywordAbility "job" == none &&
  Parser.parseKeywordAbility "job selection" == none &&
  jsIsErr (parseOracleCard "Bad Job Test\n{2}\nArtifact — Equipment\nJob select 2")

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all Oracle forms
#guard
  jsWarriorsSword.hasSimpleKeyword (.mechanic .jobSelect) &&
  jsWhiteMagesStaff.hasSimpleKeyword (.mechanic .jobSelect) &&
  jsInlineFlash.hasSimpleKeyword .flash &&
  jsInlineFlash.hasSimpleKeyword (.mechanic .jobSelect) &&
  KeywordAbility.countSimple jsDoublePrinted.keywords (.mechanic .jobSelect) == 2 &&
  KeywordAbility.countSimple jsDoubleInline.keywords (.mechanic .jobSelect) == 2 &&
  jsRoundtripOk jsWarriorsSword &&
  jsRoundtripOk jsWhiteMagesStaff &&
  jsRoundtripOk jsPlainJobEquipment &&
  jsRoundtripOk jsZeroBuffEquipment &&
  jsRoundtripOk jsHasteEquipment &&
  jsRoundtripOk jsInlineFlash &&
  jsRoundtripOk jsDoublePrinted &&
  jsRoundtripOk jsDoubleInline &&
  jsRoundtripOk jsNonEquipmentArtifact &&
  jsRoundtripOk jsNonEquipmentCreature &&
  jsRoundtripOk jsStaticEquipmentGrant &&
  jsRoundtripOk jsStaticArtifactGrant &&
  jsRoundtripOk jsTempGrantSpell &&
  jsRoundtripOk jsEquipGrant &&
  jsRoundtripOk jsAuraGrant &&
  jsRoundtripOk jsTokenWithJobSelect &&
  jsRoundtripOk jsMaxSpeedEquip &&
  jsRoundtripOk jsSolvedCase &&
  jsRoundtripOk jsInfinityEquip &&
  jsRoundtripOk jsBackupCreature &&
  jsRoundtripOk jsPredBuff &&
  jsRoundtripOk jsPredDepIndestructible &&
  jsRoundtripOk jsWithoutCantBlock &&
  jsRoundtripOk jsLoseJobSelectSpell &&
  jsRoundtripOk jsStaticLoseJobSelect &&
  jsRoundtripOk jsCantHaveJobSelect &&
  jsIsOk (parseOracleCard jsWarriorsSword.renderFullOracle)

/-! ### 2. CR 702.182a Core ETB Semantics, Token Characteristics, Re-Equip & SBA/Protection -/

-- 2a. Casting Warrior's Sword: enters unattached with Job select on the stack (priority window),
-- resolves to create a 1/1 colorless Hero creature token and immediately attach Warrior's Sword
-- (making the Hero a 4/3 colorless Hero Warrior); re-equipping later leaves the 1/1 Hero alive!
#guard
  let g0 := addToHand (addPermanent (jsEveryColor jsMain ⟨0⟩ 10) jsVanillaBear ⟨0⟩ ⟨0⟩) jsWarriorsSword ⟨0⟩
  let swordCardId := (handCardNamed g0 ⟨0⟩ "Warrior's Sword Test").id
  let bearId := (namedPermanent g0 "Vanilla Bear Test").id
  let gStack := jsCastToEtbStack g0 ⟨0⟩ swordCardId
  let swordPerm := namedPermanent gStack "Warrior's Sword Test"
  let beforeResOk :=
    gStack.stack.size == 1 &&
    (jsHeroTokensOf gStack ⟨0⟩).isEmpty &&
    swordPerm.attachedTo.isNone
  let gDone := Idle.settle gStack 20
  let heroes := jsHeroTokensOf gDone ⟨0⟩
  let swordAfter := namedPermanent gDone "Warrior's Sword Test"
  let afterResOk :=
    match heroes[0]? with
    | some hero =>
      heroes.size == 1 &&
      hero.printed.isToken &&
      hero.name == "Hero" &&
      gDone.types hero == #[.creature] &&
      gDone.hasSubtype hero .hero &&
      gDone.hasSubtype hero .warrior &&
      gDone.colors hero == ColorSet.empty &&
      gDone.objectManaValue hero == 0 &&
      !hero.status.tapped &&
      hero.status.summoningSick &&
      gDone.power hero == 4 &&
      gDone.toughness hero == 3 &&
      swordAfter.attachedTo == some hero.id
    | none => false
  -- Re-equip Warrior's Sword to Vanilla Bear -> Hero remains alive as a 1/1 colorless Hero (not Warrior)!
  let gReEquip := Idle.settle
    (mustApply (mustApply (mustApply gDone ⟨0⟩ (.activate swordAfter.id 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let reEquipOk :=
    match (jsHeroTokensOf gReEquip ⟨0⟩)[0]? with
    | some hero =>
      let swordMoved := namedPermanent gReEquip "Warrior's Sword Test"
      let bear := namedPermanent gReEquip "Vanilla Bear Test"
      swordMoved.attachedTo == some bearId &&
      gReEquip.power bear == 5 &&
      gReEquip.toughness bear == 4 &&
      gReEquip.power hero == 1 &&
      gReEquip.toughness hero == 1 &&
      gReEquip.hasSubtype hero .hero &&
      !gReEquip.hasSubtype hero .warrior
    | none => false
  beforeResOk && afterResOk && reEquipOk

-- 2b. White Mage's Staff (grants +1/+1, Cleric subtype, and attack life-gain trigger),
-- direct put-onto-battlefield entry (without casting, CR 603.6a), and Haste Equipment enabling
-- immediate attack on the entering turn!
#guard
  let (gStaffStack, staffId) := jsPutToBattlefieldEtbStack (jsEveryColor jsMain ⟨0⟩ 6) jsWhiteMagesStaff ⟨0⟩
  let gStaffDone := Idle.settle gStaffStack 20
  let directPutOk :=
    gStaffStack.stack.size == 1 &&
    match (jsHeroTokensOf gStaffDone ⟨0⟩)[0]? with
    | some hero =>
      (gStaffDone.object! staffId).attachedTo == some hero.id &&
      gStaffDone.power hero == 2 &&
      gStaffDone.toughness hero == 2 &&
      gStaffDone.hasSubtype hero .hero &&
      gStaffDone.hasSubtype hero .cleric &&
      gStaffDone.colors hero == ColorSet.empty &&
      !gStaffDone.canAttack hero
    | none => false
  -- Swift Boots grants haste -> Hero token can attack immediately despite entering this turn!
  let (gHasteStack, hasteEqId) := jsPutToBattlefieldEtbStack jsMain jsHasteEquipment ⟨0⟩
  let gHasteDone := Idle.settle gHasteStack 20
  let hasteOk :=
    match (jsHeroTokensOf gHasteDone ⟨0⟩)[0]? with
    | some hero =>
      (gHasteDone.object! hasteEqId).attachedTo == some hero.id &&
      gHasteDone.hasHaste hero &&
      gHasteDone.canAttack hero
    | none => false
  directPutOk && hasteOk

-- 2c. CR 704.3 mid-resolution SBA safety under static -1/-1:
-- (i) Heroic Blade (+2/+2) attaches BEFORE SBAs check -> 1/1 - 1/1 + 2/2 = 2/2 Hero SURVIVES!
-- (ii) Ceremonial Emblem (+0/+0) leaves Hero at 0/0 when SBAs run -> Hero dies to CR 704.5f!
#guard
  let gMiasma := addPermanent jsMain jsNightOfSouls ⟨1⟩ ⟨1⟩
  let (gSurvStack, survEqId) := jsPutToBattlefieldEtbStack gMiasma jsPlainJobEquipment ⟨0⟩
  let gSurvDone := Idle.settle gSurvStack 20
  let survivesWithBuffOk :=
    match (jsHeroTokensOf gSurvDone ⟨0⟩)[0]? with
    | some hero =>
      (gSurvDone.object! survEqId).attachedTo == some hero.id &&
      gSurvDone.power hero == 2 &&
      gSurvDone.toughness hero == 2
    | none => false
  let (gDieStack, dieEqId) := jsPutToBattlefieldEtbStack gMiasma jsZeroBuffEquipment ⟨0⟩
  let gDieDone := Idle.settle gDieStack 20
  let diesWithoutBuffOk :=
    (jsHeroTokensOf gDieDone ⟨0⟩).isEmpty &&
    (gDieDone.object! dieEqId).attachedTo.isNone
  survivesWithBuffOk && diesWithoutBuffOk

-- 2d. Non-targeting (CR 115.10a) bypasses Shroud & Hexproof, whereas Protection from artifacts
-- or from the Equipment's color (CR 702.16d / 701.3b) blocks attachment while still creating
-- the 1/1 colorless Hero token!
#guard
  -- Shroud does NOT block Job select attachment
  let gShr0 := addPermanent jsMain jsShroudEnchantment ⟨0⟩ ⟨0⟩
  let (gShrStack, shrEqId) := jsPutToBattlefieldEtbStack gShr0 jsPlainJobEquipment ⟨0⟩
  let gShrDone := Idle.settle gShrStack 20
  let shroudOk :=
    match (jsHeroTokensOf gShrDone ⟨0⟩)[0]? with
    | some hero => gShrDone.hasShroud hero && (gShrDone.object! shrEqId).attachedTo == some hero.id
    | none => false
  -- Hexproof does NOT block Job select attachment
  let gHex0 := addPermanent jsMain jsHexproofEnchantment ⟨0⟩ ⟨0⟩
  let (gHexStack, hexEqId) := jsPutToBattlefieldEtbStack gHex0 jsPlainJobEquipment ⟨0⟩
  let gHexDone := Idle.settle gHexStack 20
  let hexproofOk :=
    match (jsHeroTokensOf gHexDone ⟨0⟩)[0]? with
    | some hero => gHexDone.hasHexproof hero && (gHexDone.object! hexEqId).attachedTo == some hero.id
    | none => false
  -- Protection from artifacts DOES block attachment (Hero still created, Equipment stays unattached)
  let gProtArt0 := addPermanent jsMain jsHeroProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtArtStack, protArtEqId) := jsPutToBattlefieldEtbStack gProtArt0 jsPlainJobEquipment ⟨0⟩
  let gProtArtDone := Idle.settle gProtArtStack 20
  let protArtOk :=
    match (jsHeroTokensOf gProtArtDone ⟨0⟩)[0]? with
    | some hero =>
      (jsHeroTokensOf gProtArtDone ⟨0⟩).size == 1 &&
      (gProtArtDone.object! protArtEqId).attachedTo.isNone &&
      gProtArtDone.power hero == 1 &&
      gProtArtDone.toughness hero == 1
    | none => false
  -- Protection from red blocks red Warrior's Sword from attaching to colorless Hero!
  let gProtRed0 := addPermanent jsMain jsHeroProtRed ⟨0⟩ ⟨0⟩
  let (gProtRedStack, protRedEqId) := jsPutToBattlefieldEtbStack gProtRed0 jsWarriorsSword ⟨0⟩
  let gProtRedDone := Idle.settle gProtRedStack 20
  let protRedOk :=
    match (jsHeroTokensOf gProtRedDone ⟨0⟩)[0]? with
    | some hero =>
      (jsHeroTokensOf gProtRedDone ⟨0⟩).size == 1 &&
      (gProtRedDone.object! protRedEqId).attachedTo.isNone &&
      gProtRedDone.power hero == 1 &&
      gProtRedDone.toughness hero == 1
    | none => false
  shroudOk && hexproofOk && protArtOk && protRedOk

-- 2e. Non-battlefield guards: countered Equipment spell, discarded Equipment, and milled Equipment
-- never enter the battlefield and never trigger Job select (CR 603.6a).
#guard
  -- Countered spell on the stack
  let gCnt0 := addToHand (addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsPlainJobEquipment ⟨0⟩) jsCounterspell ⟨1⟩
  let eqCardId := (handCardNamed gCnt0 ⟨0⟩ "Heroic Blade Test").id
  let csCardId := (handCardNamed gCnt0 ⟨1⟩ "Counterspell Test").id
  let gCast := mustApply (mustApply gCnt0 ⟨0⟩ (.cast eqCardId)) ⟨0⟩ .pay
  let gPass0 := mustApply gCast ⟨0⟩ .pass
  let eqStackId := gPass0.stack.back!.objectId
  let gCountered := Idle.settle (mustApply (proposeTargeted gPass0 ⟨1⟩ csCardId (.card eqStackId)) ⟨1⟩ .pay) 20
  let counteredNoTrig :=
    (jsHeroTokensOf gCountered ⟨0⟩).isEmpty &&
    gCountered.battlefield.all (fun o => gCountered.name o != "Heroic Blade Test")
  -- Discarded from hand
  let gDisc0 := addToHand jsMain jsPlainJobEquipment ⟨0⟩
  let discCardId := (handCardNamed gDisc0 ⟨0⟩ "Heroic Blade Test").id
  let gDisc := Idle.settle (gDisc0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.inZones .yourHand (.sameAs .this)) .graveyard .discard {} } #[] (some discCardId)) 20
  let discardNoTrig := (jsHeroTokensOf gDisc ⟨0⟩).isEmpty
  -- Milled from library
  let gMill0 := addToLibraryTop jsMain jsPlainJobEquipment ⟨0⟩
  let gMill := Idle.settle (gMill0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.topOfLibrary .you (.const 1)) .graveyard .mill {} } #[] none) 20
  let millNoTrig := (jsHeroTokensOf gMill ⟨0⟩).isEmpty
  counteredNoTrig && discardNoTrig && millNoTrig

/-! ### 3. Mid-Stack Resolution & Non-Equipment / Zone-Change / Control-Change Edge Cases -/

-- 3a. Equipment destroyed, bounced, phased out, or loses all abilities while Job select is on stack:
-- in every case the 1/1 colorless Hero token IS STILL created (CR 113.7a / 609.3 / 702.26b);
-- attachment happens ONLY when the Equipment is still a phased-in noncreature Equipment on the battlefield!
#guard
  -- (i) Destroyed in response (Shatter) -> Hero still created, Equipment in graveyard
  let gDes0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsShatter ⟨1⟩
  let (gDesStack, desEqId) := jsPutToBattlefieldEtbStack gDes0 jsPlainJobEquipment ⟨0⟩
  let shatId := (handCardNamed gDesStack ⟨1⟩ "Shatter Test").id
  let gDesPass := mustApply gDesStack ⟨0⟩ .pass
  let gDesDone := Idle.settle (mustApply (proposeTargeted gDesPass ⟨1⟩ shatId (.permanent desEqId)) ⟨1⟩ .pay) 20
  let destroyedOk :=
    (jsHeroTokensOf gDesDone ⟨0⟩).size == 1 &&
    (gDesDone.findObject? desEqId).isNone &&
    (gDesDone.player ⟨0⟩).graveyard.any (fun id => (gDesDone.object! id).name == "Heroic Blade Test")
  -- (ii) Bounced in response -> Hero still created, Equipment in hand
  let gBnc0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsUnsummonArtifact ⟨1⟩
  let (gBncStack, bncEqId) := jsPutToBattlefieldEtbStack gBnc0 jsPlainJobEquipment ⟨0⟩
  let bncSpellId := (handCardNamed gBncStack ⟨1⟩ "Bounce Artifact Test").id
  let gBncPass := mustApply gBncStack ⟨0⟩ .pass
  let gBncDone := Idle.settle (mustApply (proposeTargeted gBncPass ⟨1⟩ bncSpellId (.permanent bncEqId)) ⟨1⟩ .pay) 20
  let bouncedOk :=
    (jsHeroTokensOf gBncDone ⟨0⟩).size == 1 &&
    (gBncDone.findObject? bncEqId).isNone &&
    (gBncDone.player ⟨0⟩).hand.any (fun id => (gBncDone.object! id).name == "Heroic Blade Test")
  -- (iii) Phased out in response (CR 702.26b) -> Hero still created, Equipment stays phased out & unattached
  let gPh0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsPhaseOutArtifact ⟨1⟩
  let (gPhStack, phEqId) := jsPutToBattlefieldEtbStack gPh0 jsPlainJobEquipment ⟨0⟩
  let phSpellId := (handCardNamed gPhStack ⟨1⟩ "Phase Artifact Test").id
  let gPhPass := mustApply gPhStack ⟨0⟩ .pass
  let gPhDone := Idle.settle (mustApply (proposeTargeted gPhPass ⟨1⟩ phSpellId (.permanent phEqId)) ⟨1⟩ .pay) 20
  let phasedOutOk :=
    (jsHeroTokensOf gPhDone ⟨0⟩).size == 1 &&
    (gPhDone.object! phEqId).status.phasedOut &&
    (gPhDone.object! phEqId).attachedTo.isNone
  -- (iv) Equipment loses all abilities mid-stack (CR 113.7a) -> trigger still creates Hero & attaches!
  let (gLoseStack, loseEqId) := jsPutToBattlefieldEtbStack jsMain jsPlainJobEquipment ⟨0⟩
  let gLoseMid := gLoseStack.createEffect (.layered (.objects #[loseEqId]) (.abilities {} .all) .untilEndOfTurn)
  let gLoseDone := Idle.settle gLoseMid 20
  let loseAbMidStackOk :=
    match (jsHeroTokensOf gLoseDone ⟨0⟩)[0]? with
    | some hero => (gLoseDone.object! loseEqId).attachedTo == some hero.id
    | none => false
  destroyedOk && bouncedOk && phasedOutOk && loseAbMidStackOk

-- 3b. CR 400.7 blinked Equipment, CR 301.5d stolen Equipment, CR 301.5c animated Equipment,
-- and CR 700.7 non-Equipment permanents with Job select!
#guard
  -- (i) Blinked in response (CR 400.7): returning Equipment has a new ObjectId and triggers a new
  -- Job select (which resolves first, creating Hero #1 and attaching the new Equipment to Hero #1);
  -- then the ORIGINAL trigger resolves, creating Hero #2, and does NOT move the new Equipment off Hero #1!
  let gBlk0 := addToHand (jsEveryColor jsMain ⟨0⟩ 6) jsBlinkArtifact ⟨0⟩
  let (gBlkStack, oldEqId) := jsPutToBattlefieldEtbStack gBlk0 jsPlainJobEquipment ⟨0⟩
  let blkSpellId := (handCardNamed gBlkStack ⟨0⟩ "Blink Artifact Test").id
  let gBlkCast := mustApply (proposeTargeted gBlkStack ⟨0⟩ blkSpellId (.permanent oldEqId)) ⟨0⟩ .pay
  let gBlkDone := Idle.settle gBlkCast 30
  let newEq := namedPermanent gBlkDone "Heroic Blade Test"
  let blkHeroes := jsHeroTokensOf gBlkDone ⟨0⟩
  let blinkedOk :=
    newEq.id != oldEqId &&
    blkHeroes.size == 2 &&
    -- Attached to the first-created Hero (from the new trigger), NOT moved by the original trigger!
    newEq.attachedTo == some blkHeroes[0]!.id
  -- (ii) Opponent steals the Equipment while Job select is on the stack (CR 301.5d / 701.3a):
  -- Trigger controller (P0) still creates the 1/1 Hero under P0's control, and the Equipment
  -- (now controlled by P1) STILL attaches to P0's Hero while remaining controlled by P1!
  let gStl0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsStealArtifact ⟨1⟩
  let (gStlStack, stlEqId) := jsPutToBattlefieldEtbStack gStl0 jsPlainJobEquipment ⟨0⟩
  let stlSpellId := (handCardNamed gStlStack ⟨1⟩ "Gain Control Gear Test").id
  let gStlPass := mustApply gStlStack ⟨0⟩ .pass
  let gStlDone := Idle.settle (mustApply (proposeTargeted gStlPass ⟨1⟩ stlSpellId (.permanent stlEqId)) ⟨1⟩ .pay) 20
  let stolenOk :=
    match (jsHeroTokensOf gStlDone ⟨0⟩)[0]? with
    | some hero =>
      let eq := gStlDone.object! stlEqId
      (jsHeroTokensOf gStlDone ⟨1⟩).isEmpty &&
      gStlDone.controlledBy eq ⟨1⟩ &&
      gStlDone.controlledBy hero ⟨0⟩ &&
      eq.attachedTo == some hero.id &&
      gStlDone.power hero == 3 &&
      gStlDone.toughness hero == 3
    | none => false
  -- (iii) Animated into a creature mid-stack (CR 301.5c / 701.3b): Hero still created,
  -- creature-Equipment CANNOT attach and stays unattached!
  let gAni0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsAnimateArtifact ⟨1⟩
  let (gAniStack, aniEqId) := jsPutToBattlefieldEtbStack gAni0 jsPlainJobEquipment ⟨0⟩
  let aniSpellId := (handCardNamed gAniStack ⟨1⟩ "Animate Gear Test").id
  let gAniPass := mustApply gAniStack ⟨0⟩ .pass
  let gAniDone := Idle.settle (mustApply (proposeTargeted gAniPass ⟨1⟩ aniSpellId (.permanent aniEqId)) ⟨1⟩ .pay) 20
  let animatedNoAttachOk :=
    (jsHeroTokensOf gAniDone ⟨0⟩).size == 1 &&
    gAniDone.isCreature (gAniDone.object! aniEqId) &&
    (gAniDone.object! aniEqId).attachedTo.isNone
  -- (iv) Non-Equipment artifact & creature with Job select (CR 700.7 / 701.3b):
  -- both still trigger on ETB and create the 1/1 Hero token, without attaching!
  let (gNonEqArtStack, nonEqArtId) := jsPutToBattlefieldEtbStack jsMain jsNonEquipmentArtifact ⟨0⟩
  let gNonEqArtDone := Idle.settle gNonEqArtStack 20
  let (gNonEqCrStack, nonEqCrId) := jsPutToBattlefieldEtbStack jsMain jsNonEquipmentCreature ⟨0⟩
  let gNonEqCrDone := Idle.settle gNonEqCrStack 20
  let nonEquipmentOk :=
    gNonEqArtStack.stack.size == 1 &&
    (jsHeroTokensOf gNonEqArtDone ⟨0⟩).size == 1 &&
    (gNonEqArtDone.object! nonEqArtId).attachedTo.isNone &&
    gNonEqCrStack.stack.size == 1 &&
    (jsHeroTokensOf gNonEqCrDone ⟨0⟩).size == 1 &&
    (gNonEqCrDone.object! nonEqCrId).attachedTo.isNone
  -- (v) Equipment loses Equipment subtype mid-stack (CR 301.5c / 701.3b): Hero created, stays unattached!
  let (gNoSubStack, noSubEqId) := jsPutToBattlefieldEtbStack jsMain jsPlainJobEquipment ⟨0⟩
  let gNoSubMid := gNoSubStack.createEffect
    (.layered (.objects #[noSubEqId]) (.types .add #[] #[] #[] (removeSubtypes := #[.equipment])) .untilEndOfTurn)
  let gNoSubDone := Idle.settle gNoSubMid 20
  let lostSubtypeOk :=
    (jsHeroTokensOf gNoSubDone ⟨0⟩).size == 1 &&
    !gNoSubDone.isEquipment (gNoSubDone.object! noSubEqId) &&
    (gNoSubDone.object! noSubEqId).attachedTo.isNone
  blinkedOk && stolenOk && animatedNoAttachOk && nonEquipmentOk && lostSubtypeOk

/-! ### 4. CR 113.2c Cumulative Multiple Instances & *Stifle* -/

#guard
  -- (i) Printed duplicate `Job select` + `Job select` -> 2 triggers, 2 Hero tokens created in sequence;
  -- first trigger attaches to Hero #1, second trigger moves the Equipment onto Hero #2 while Hero #1 remains!
  let gDup0 := addPermanent jsMain jsHeroWatcher ⟨0⟩ ⟨0⟩
  let lifeBefore := (gDup0.player ⟨0⟩).life
  let (gDupStack, dupEqId) := jsPutToBattlefieldEtbStack gDup0 jsDoublePrinted ⟨0⟩
  let gDupDone := Idle.settle gDupStack 30
  let dupHeroes := jsHeroTokensOf gDupDone ⟨0⟩
  let dupPrintedOk :=
    gDupStack.stack.size == 2 &&
    dupHeroes.size == 2 &&
    (gDupDone.object! dupEqId).attachedTo == some dupHeroes[1]!.id &&
    gDupDone.power dupHeroes[0]! == 1 &&
    gDupDone.power dupHeroes[1]! == 2 &&
    (gDupDone.player ⟨0⟩).life == lifeBefore + 2
  -- (ii) Printed Job select + static `Equipment you control have job select` -> 2 triggers -> 2 Heroes!
  let gStat0 := addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gStatStack, statEqId) := jsPutToBattlefieldEtbStack gStat0 jsPlainJobEquipment ⟨0⟩
  let gStatDone := Idle.settle gStatStack 30
  let printedPlusStaticOk :=
    gStatStack.stack.size == 2 &&
    (jsHeroTokensOf gStatDone ⟨0⟩).size == 2 &&
    (gStatDone.object! statEqId).attachedTo == some (jsHeroTokensOf gStatDone ⟨0⟩)[1]!.id
  -- (iii) Two static `Equipment you control have job select` on plain Equipment -> 2 triggers -> 2 Heroes!
  let gTwoStat0 := addPermanent (addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩) jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTwoStatStack, _) := jsPutToBattlefieldEtbStack gTwoStat0 jsPlainEquipment ⟨0⟩
  let gTwoStatDone := Idle.settle gTwoStatStack 30
  let twoStaticsOk :=
    gTwoStatStack.stack.size == 2 &&
    (jsHeroTokensOf gTwoStatDone ⟨0⟩).size == 2
  -- (iv) Stifle counters one of two Job select triggers -> exactly 1 Hero created & Equipment attached!
  let gStf0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsStifle ⟨1⟩
  let (gStfStack, stfEqId) := jsPutToBattlefieldEtbStack gStf0 jsDoublePrinted ⟨0⟩
  let topTrigId := gStfStack.stack.back!.objectId
  let stifleId := (handCardNamed gStfStack ⟨1⟩ "Stifle Test").id
  let gStfPass := mustApply gStfStack ⟨0⟩ .pass
  let gStfDone := Idle.settle (mustApply (proposeTargeted gStfPass ⟨1⟩ stifleId (.card topTrigId)) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    (jsHeroTokensOf gStfDone ⟨0⟩).size == 1 &&
    (gStfDone.object! stfEqId).attachedTo == some (jsHeroTokensOf gStfDone ⟨0⟩)[0]!.id
  dupPrintedOk && printedPlusStaticOk && twoStaticsOk && stifleOneOk

/-! ### 5. CR 616.1 Token-Creation Replacements & CR 301.5c / 701.3a–b Legal-Host Filtering -/

-- 5a. Token doubler (Anointed Procession) creates 2 Heroes and prompts interactive choice
-- (`Pending.resolutionChoice` / `.chooseObjects`) to choose which Hero to attach to; both choices
-- work cleanly! Also verify CR 301.5c: when the opponent steals the Equipment mid-stack while P0
-- controls the doubler, P0 creates 2 Heroes and the Equipment's controller (P1) chooses which Hero
-- the Equipment attaches to!
#guard
  let gDbl0 := addPermanent jsMain jsTokenDoubler ⟨0⟩ ⟨0⟩
  let (gDblStack, dblEqId) := jsPutToBattlefieldEtbStack gDbl0 jsPlainJobEquipment ⟨0⟩
  let gDblPaused := mustApply (mustApply gDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let normalDoublerOk :=
    match gDblPaused.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let heroes := jsHeroTokensOf gDblPaused ⟨0⟩
      p == ⟨0⟩ &&
      heroes.size == 2 &&
      spec.candidates.size == 2 &&
      spec.candidates.contains heroes[0]!.id &&
      spec.candidates.contains heroes[1]!.id &&
      -- Pick Hero #1 (index 0)
      (let gPick0 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[heroes[0]!.id])) 20
       (gPick0.object! dblEqId).attachedTo == some heroes[0]!.id &&
       gPick0.power heroes[0]! == 3 && gPick0.power heroes[1]! == 1) &&
      -- Pick Hero #2 (index 1)
      (let gPick1 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[heroes[1]!.id])) 20
       (gPick1.object! dblEqId).attachedTo == some heroes[1]!.id &&
       gPick1.power heroes[0]! == 1 && gPick1.power heroes[1]! == 3)
    | _ => false
  -- CR 301.5c: P1 steals the Equipment mid-stack while P0 controls the token doubler ->
  -- P0 creates 2 Heroes, and P1 (Equipment's controller!) receives the attach choice!
  let gStlDbl0 := addToHand (addPermanent (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsTokenDoubler ⟨0⟩ ⟨0⟩) jsStealArtifact ⟨1⟩
  let (gStlDblStack, stlDblEqId) := jsPutToBattlefieldEtbStack gStlDbl0 jsPlainJobEquipment ⟨0⟩
  let stlSpId := (handCardNamed gStlDblStack ⟨1⟩ "Gain Control Gear Test").id
  let gStlDblPass := mustApply gStlDblStack ⟨0⟩ .pass
  let gStlDblCast := mustApply (proposeTargeted gStlDblPass ⟨1⟩ stlSpId (.permanent stlDblEqId)) ⟨1⟩ .pay
  let gStlDblResSteal := mustApply (mustApply gStlDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gStlDblPaused := mustApply (mustApply gStlDblResSteal ⟨0⟩ .pass) ⟨1⟩ .pass
  let stolenDoublerControllerChoosesOk :=
    match gStlDblPaused.pending with
    | .resolutionChoice chooser (.chooseObjects spec) =>
      let heroes := jsHeroTokensOf gStlDblPaused ⟨0⟩
      chooser == ⟨1⟩ &&
      heroes.size == 2 &&
      spec.candidates.size == 2 &&
      (let gFin := Idle.settle (mustApply gStlDblPaused ⟨1⟩ (.choosePermanents #[heroes[1]!.id])) 20
       gFin.controlledBy (gFin.object! stlDblEqId) ⟨1⟩ &&
       (gFin.object! stlDblEqId).attachedTo == some heroes[1]!.id &&
       gFin.power heroes[0]! == 1 &&
       gFin.power heroes[1]! == 3)
    | _ => false
  normalDoublerOk && stolenDoublerControllerChoosesOk

-- 5b. Extra noncreature Food token replacement (Peregrin Took wording) creates 1 Hero + 1 Food;
-- legal-host filtering excludes the noncreature Food (CR 301.5c / 701.3b) so the Equipment
-- attaches directly to the Hero with ZERO spurious choice prompt!
-- Also verify: doubler + animated creature-Equipment and doubler + protection-from-artifacts
-- produce ZERO spurious choice prompt when no created token is a legal attachment host!
#guard
  -- (i) Extra Food + Job select -> 1 Hero + 1 Food, NO prompt, directly attached to Hero!
  let gFd0 := addPermanent jsMain jsExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gFdStack, fdEqId) := jsPutToBattlefieldEtbStack gFd0 jsPlainJobEquipment ⟨0⟩
  let gFdAfterPass := mustApply (mustApply gFdStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let extraFoodNoPromptOk :=
    gFdAfterPass.pending == .none &&
    (jsHeroTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (jsFoodTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (gFdAfterPass.object! fdEqId).attachedTo == some (jsHeroTokensOf gFdAfterPass ⟨0⟩)[0]!.id
  -- (ii) Token doubler + animated Equipment -> 2 Heroes, NO prompt, Equipment unattached!
  let gAniDbl0 := addToHand (addPermanent (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsTokenDoubler ⟨0⟩ ⟨0⟩) jsAnimateArtifact ⟨1⟩
  let (gAniDblStack, aniDblEqId) := jsPutToBattlefieldEtbStack gAniDbl0 jsPlainJobEquipment ⟨0⟩
  let aniSpId := (handCardNamed gAniDblStack ⟨1⟩ "Animate Gear Test").id
  let gAniDblPass := mustApply gAniDblStack ⟨0⟩ .pass
  let gAniDblCast := mustApply (proposeTargeted gAniDblPass ⟨1⟩ aniSpId (.permanent aniDblEqId)) ⟨1⟩ .pay
  -- Resolve Animate Gear (P1 retains priority after casting per CR 117.3c), then resolve Job select
  -- without pausing for any object choice
  let gAniDblResAni := mustApply (mustApply gAniDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gAniDblResJs := mustApply (mustApply gAniDblResAni ⟨0⟩ .pass) ⟨1⟩ .pass
  let animatedDoublerNoPromptOk :=
    gAniDblResJs.pending == .none &&
    (jsHeroTokensOf gAniDblResJs ⟨0⟩).size == 2 &&
    (gAniDblResJs.object! aniDblEqId).attachedTo.isNone
  -- (iii) Token doubler + Hero protection from artifacts -> 2 Heroes, NO prompt, Equipment unattached!
  let gProtDbl0 := addPermanent (addPermanent jsMain jsTokenDoubler ⟨0⟩ ⟨0⟩) jsHeroProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtDblStack, protDblEqId) := jsPutToBattlefieldEtbStack gProtDbl0 jsPlainJobEquipment ⟨0⟩
  let gProtDblRes := mustApply (mustApply gProtDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let protDoublerNoPromptOk :=
    gProtDblRes.pending == .none &&
    (jsHeroTokensOf gProtDblRes ⟨0⟩).size == 2 &&
    (gProtDblRes.object! protDblEqId).attachedTo.isNone
  extraFoodNoPromptOk && animatedDoublerNoPromptOk && protDoublerNoPromptOk

-- 5c. Token-type replacement (Divine Visitation -> 4/4 Angel gets equipped; Gilded Mirror ->
-- noncreature Treasure is created and stays unequipped), plus non-commuting CR 616.1 doubler +
-- extra Food replacement pausing for ordering and then offering ONLY the 2 legal Heroes (not Foods)!
#guard
  -- (i) Divine Visitation-style replacement -> 4/4 white Angel token created and equipped (+2/+2 -> 6/6)!
  let gAng0 := addPermanent jsMain jsAngelRepl ⟨0⟩ ⟨0⟩
  let (gAngStack, angEqId) := jsPutToBattlefieldEtbStack gAng0 jsPlainJobEquipment ⟨0⟩
  let gAngDone := Idle.settle gAngStack 20
  let angelReplOk :=
    (jsHeroTokensOf gAngDone ⟨0⟩).isEmpty &&
    match (jsAngelTokensOf gAngDone ⟨0⟩)[0]? with
    | some ang =>
      (jsAngelTokensOf gAngDone ⟨0⟩).size == 1 &&
      (gAngDone.object! angEqId).attachedTo == some ang.id &&
      gAngDone.power ang == 6 &&
      gAngDone.toughness ang == 6
    | none => false
  -- (ii) All tokens become Treasure (noncreature) -> Treasure created, Equipment stays unattached!
  let gTr0 := addPermanent jsMain jsAllToTreasureRepl ⟨0⟩ ⟨0⟩
  let (gTrStack, trEqId) := jsPutToBattlefieldEtbStack gTr0 jsPlainJobEquipment ⟨0⟩
  let gTrDone := Idle.settle gTrStack 20
  let treasureReplOk :=
    (jsHeroTokensOf gTrDone ⟨0⟩).isEmpty &&
    (jsTreasureTokensOf gTrDone ⟨0⟩).size == 1 &&
    (gTrDone.object! trEqId).attachedTo.isNone
  -- (iii) Non-commuting Doubler + Extra Food:
  --   Extra Food first -> (1 Hero + 1 Food) × 2 = 2 Heroes + 2 Foods, attach prompt lists ONLY the 2 Heroes!
  --   Doubler first -> (1 Hero × 2) + 1 Food = 2 Heroes + 1 Food, attach prompt lists ONLY the 2 Heroes!
  let gNc0 := addPermanent (addPermanent jsMain jsTokenDoubler ⟨0⟩ ⟨0⟩) jsExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gNcStack, ncEqId) := jsPutToBattlefieldEtbStack gNc0 jsPlainJobEquipment ⟨0⟩
  let gNcPaused := mustApply (mustApply gNcStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonCommutingOk :=
    match gNcPaused.pending with
    | .chooseReplacement p choices =>
      let dblId? := choices.find? (fun c : ReplacementId => c.kind == .tokenDoubling)
      let exId? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match exId?, dblId? with
      | some exId, some dbId =>
        let gExFirst := mustApply gNcPaused p (.chooseReplacement exId)
        let gDbFirst := mustApply gNcPaused p (.chooseReplacement dbId)
        let checkAttachChoice (gStep : Game) (expectedFoods : Nat) : Bool :=
          match gStep.pending with
          | .resolutionChoice _ (.chooseObjects spec) =>
            let hs := jsHeroTokensOf gStep ⟨0⟩
            let fs := jsFoodTokensOf gStep ⟨0⟩
            hs.size == 2 &&
            fs.size == expectedFoods &&
            spec.candidates.size == 2 &&
            spec.candidates.all (fun cid => hs.any (·.id == cid)) &&
            (let gFin := Idle.settle (mustApply gStep ⟨0⟩ (.choosePermanents #[hs[1]!.id])) 20
             (gFin.object! ncEqId).attachedTo == some hs[1]!.id)
          | _ => false
        checkAttachChoice gExFirst 2 && checkAttachChoice gDbFirst 1
      | _, _ => false
    | _ => false
  angelReplOk && treasureReplOk && nonCommutingOk

/-! ### 6. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 6a. Layer 1a copy (Sculpting Steel copying a Job select Equipment triggers Job select on ETB!)
-- and Layer 3 text-change immunity (CR 612.2: changing Hero -> Goblin still creates a Hero token!).
#guard
  -- (i) Sculpting Steel entering as a copy of Heroic Blade triggers Job select and attaches to its Hero!
  let gCp0 := addToHand (addPermanent (jsEveryColor jsMain ⟨0⟩ 6) jsPlainJobEquipment ⟨0⟩ ⟨0⟩) jsSculptingSteel ⟨0⟩
  let origEqId := (namedPermanent gCp0 "Heroic Blade Test").id
  let steelCardId := (handCardNamed gCp0 ⟨0⟩ "Sculpting Steel Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast steelCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpDone : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origEqId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 30
      | none => Idle.settle gCpPrompt 30
    | _ => Idle.settle gCpPrompt 30
  let copyEq? := gCpDone.battlefield.find? fun o => o.id != origEqId && gCpDone.name o == "Heroic Blade Test"
  let copyOk :=
    match copyEq?, (jsHeroTokensOf gCpDone ⟨0⟩)[0]? with
    | some cpEq, some hero =>
      (jsHeroTokensOf gCpDone ⟨0⟩).size == 1 &&
      cpEq.attachedTo == some hero.id &&
      gCpDone.power hero == 3 &&
      gCpDone.toughness hero == 3
    | _, _ => false
  -- (ii) Token copy of a Job select Equipment (CR 707.2) also triggers Job select on ETB!
  let gTokCp0 := addPermanent jsMain jsPlainJobEquipment ⟨0⟩ ⟨0⟩
  let tokSrcId := (namedPermanent gTokCp0 "Heroic Blade Test").id
  let gTokCp1 := gTokCp0.applyAbilityEffect ⟨0⟩
    { body := .create (.tokens .you (.const 1) (.copyOf (.inZones .battlefield (.sameAs .this)) #[]) {}) }
    #[] (some tokSrcId)
  let gTokCpDone := Idle.settle (jsStackWaitingTriggers (gTokCp1.receivePriority gTokCp1.activePlayer)) 30
  let tokCopyEq? := gTokCpDone.battlefield.find? fun o => o.id != tokSrcId && o.printed.isToken && gTokCpDone.name o == "Heroic Blade Test"
  let tokenCopyOk :=
    match tokCopyEq?, (jsHeroTokensOf gTokCpDone ⟨0⟩)[0]? with
    | some tEq, some hero =>
      (jsHeroTokensOf gTokCpDone ⟨0⟩).size == 1 &&
      tEq.attachedTo == some hero.id &&
      gTokCpDone.power hero == 3 &&
      gTokCpDone.toughness hero == 3
    | _, _ => false
  -- (iii) Layer 3 Text-Change immunity (CR 612.1 / 612.2): replacing Hero -> Goblin does NOT alter Job select's Hero token!
  let (gTcStack, tcEqId) := jsPutToBattlefieldEtbStack jsMain jsPlainJobEquipment ⟨0⟩
  let gTcMid := gTcStack.createEffect (.layered (.objects #[tcEqId]) (.text (.replaceCreatureType .hero .goblin)) .untilEndOfTurn)
  let gTcDone := Idle.settle gTcMid 20
  let textChangeOk :=
    match (jsHeroTokensOf gTcDone ⟨0⟩)[0]? with
    | some hero =>
      gTcDone.hasSubtype hero .hero &&
      !gTcDone.hasSubtype hero .goblin &&
      (gTcDone.object! tcEqId).attachedTo == some hero.id
    | none => false
  copyOk && tokenCopyOk && textChangeOk

-- 6b. Layer 6 grants: static Equipment grant, Emblem grant, Max speed (incl. CR 702.178b
-- non-battlefield guard), Solved Case granting Job select to Equipment, ∞ (Infinity) harness,
-- and Backup granting the Job select keyword!
#guard
  -- (i) Emblem granting `Equipment you control have job select` triggers on plain Equipment ETB
  let emblemDef : CardDef := {
    name := "Job Select Emblem"
    types := #[]
    staticAbilities := jsStaticEquipmentGrant.staticAbilities
  }
  let gEmb0 := jsMain.createCommandObject ⟨0⟩ emblemDef
  let (gEmbStack, embEqId) := jsPutToBattlefieldEtbStack gEmb0 jsPlainEquipment ⟨0⟩
  let gEmbDone := Idle.settle gEmbStack 20
  let emblemOk :=
    gEmbStack.stack.size == 1 &&
    match (jsHeroTokensOf gEmbDone ⟨0⟩)[0]? with
    | some hero => (gEmbDone.object! embEqId).attachedTo == some hero.id
    | none => false
  -- (ii) `Max speed — Job select`: does NOT trigger at speed 3, DOES trigger at speed 4,
  -- and does NOT grant Job select while in hand (CR 702.178b)!
  let gSp3 := jsMain.record (GameEvent.speedSet jsMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gSp4 := jsMain.record (GameEvent.speedSet jsMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let (gMs3Stack, _) := jsPutToBattlefieldEtbStack gSp3 jsMaxSpeedEquip ⟨0⟩
  let (gMs4Stack, ms4EqId) := jsPutToBattlefieldEtbStack gSp4 jsMaxSpeedEquip ⟨0⟩
  let gMs4Done := Idle.settle gMs4Stack 20
  let gMsHand := addToHand gSp4 jsMaxSpeedEquip ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Blade Test"
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Stack.stack.size == 1 &&
    match (jsHeroTokensOf gMs4Done ⟨0⟩)[0]? with
    | some hero =>
      (gMs4Done.object! ms4EqId).attachedTo == some hero.id &&
      !gMsHand.hasSimpleKeyword msHandObj (.mechanic .jobSelect)
    | none => false
  -- (iii) `Solved — Equipment you control have job select`: inactive before solved, active once solved!
  let gSol0 := addPermanent jsMain jsSolvedCase ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Guild Jobs Test").id
  let (gSolUnsolvedStack, _) := jsPutToBattlefieldEtbStack gSol0 jsPlainEquipment ⟨0⟩
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gSolSolvedStack, solEqId) := jsPutToBattlefieldEtbStack gSol1 jsPlainEquipment ⟨0⟩
  let gSolSolvedDone := Idle.settle gSolSolvedStack 20
  let solvedOk :=
    gSolUnsolvedStack.stack.isEmpty &&
    gSolSolvedStack.stack.size == 1 &&
    match (jsHeroTokensOf gSolSolvedDone ⟨0⟩)[0]? with
    | some hero => (gSolSolvedDone.object! solEqId).attachedTo == some hero.id
    | none => false
  -- (iv) `∞ — Job select`: unharnessed lacks keyword, harnessed has keyword
  let gInf0 := addPermanent jsMain jsInfinityEquip ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Blade Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    !gInf0.hasSimpleKeyword (gInf0.object! infId) (.mechanic .jobSelect) &&
    gInf1.hasSimpleKeyword (gInf1.object! infId) (.mechanic .jobSelect)
  -- (v) Backup 1 grants `Job select` keyword to target creature until end of turn
  let gBk0 := addPermanent (addToHand (jsEveryColor jsMain ⟨0⟩ 6) jsBackupCreature ⟨0⟩) jsVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Job Trainer Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := jsStackWaitingTriggers (mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 30
    | _ => Idle.settle gBkEtb 30
  let backupOk :=
    gBkResolved.hasSimpleKeyword (gBkResolved.object! bkBearId) (.mechanic .jobSelect) &&
    -- Job Trainer itself also had Job select -> created 1 Hero token on ETB!
    (jsHeroTokensOf gBkResolved ⟨0⟩).size == 1
  emblemOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 6c. Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
-- CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, and `with` / `without job select` predicates
-- (battlefield & graveyard)!
#guard
  -- (i) Entering under `Artifacts lose all abilities` or `Equipment lose job select` suppresses ETB trigger!
  let gNoAll0 := addPermanent jsMain jsStaticLoseAllArtifacts ⟨0⟩ ⟨0⟩
  let (gNoAllStack, _) := jsPutToBattlefieldEtbStack gNoAll0 jsPlainJobEquipment ⟨0⟩
  let gNoJs0 := addPermanent jsMain jsStaticLoseJobSelect ⟨0⟩ ⟨0⟩
  let (gNoJsStack, _) := jsPutToBattlefieldEtbStack gNoJs0 jsPlainJobEquipment ⟨0⟩
  let removalsSuppressOk := gNoAllStack.stack.isEmpty && gNoJsStack.stack.isEmpty
  -- (ii) CR 613.7a timestamps: lose job select THEN grant job select -> triggers; grant THEN lose -> does NOT!
  let gTsA := addPermanent (addPermanent jsMain jsStaticLoseJobSelect ⟨0⟩ ⟨0⟩) jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTsAStack, _) := jsPutToBattlefieldEtbStack gTsA jsPlainEquipment ⟨0⟩
  let gTsB := addPermanent (addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩) jsStaticLoseJobSelect ⟨0⟩ ⟨0⟩
  let (gTsBStack, _) := jsPutToBattlefieldEtbStack gTsB jsPlainEquipment ⟨0⟩
  let timestampsOk := gTsAStack.stack.size == 1 && gTsBStack.stack.isEmpty
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses both printed and later-granted Job select!
  let gCh0 := addPermanent (addPermanent jsMain jsCantHaveJobSelect ⟨1⟩ ⟨1⟩) jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gChStack, _) := jsPutToBattlefieldEtbStack gCh0 jsPlainJobEquipment ⟨0⟩
  let cantHaveOk := gChStack.stack.isEmpty
  -- (iv) CR 613.8 Layer 6 dependency: `Artifacts with job select have indestructible` sees
  -- `Equipment you control have job select` regardless of entry order!
  let gDepA := addPermanent (addPermanent (addPermanent jsMain jsPredDepIndestructible ⟨0⟩ ⟨0⟩)
    jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩) jsPlainEquipment ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩)
    jsPredDepIndestructible ⟨0⟩ ⟨0⟩) jsPlainEquipment ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasIndestructible (namedPermanent gDepA "Plain Short Sword Test") &&
    gDepB.hasIndestructible (namedPermanent gDepB "Plain Short Sword Test")
  -- (v) `with job select` / `without job select` predicates + selective `loseKeywords` spell
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (jsEveryColor jsMain ⟨0⟩ 6)
    jsPredBuff ⟨0⟩ ⟨0⟩) jsWithoutCantBlock ⟨0⟩ ⟨0⟩) jsNonEquipmentCreature ⟨1⟩ ⟨1⟩) jsVanillaBear ⟨1⟩ ⟨1⟩
  let predCr := namedPermanent gPred0 "Recruiter Automaton Test"
  let predBear := namedPermanent gPred0 "Vanilla Bear Test"
  let predBeforeOk :=
    gPred0.power predCr == 3 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predCr &&
    !gPred0.mayDeclareAsBlocker predBear
  -- Cast `Strip Job Test` on Recruiter Automaton -> loses job select until EOT!
  let gPredHand := addToHand gPred0 jsLoseJobSelectSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Job Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predCr.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predCr.id) == 2 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predCr.id)
  -- Graveyard `hasKeyword` check
  let gGy := addToGraveyard jsMain jsPlainJobEquipment ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := gGy.hasSimpleKeyword gyObj (.mechanic .jobSelect)
  removalsSuppressOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && gyPredOk

-- 6d. Face-down Morph masking (CR 708.2a / 708.8):
-- Casting Hidden Blade face down for {3} does NOT trigger Job select; turning it face up for {1}
-- does NOT trigger Job select either (it didn't enter the battlefield)!
#guard
  let gM0 := addToHand (jsEveryColor jsMain ⟨0⟩ 8) jsMorphJobEquipment ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Hidden Blade Test").id
  let gMCast := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMRes := jsStackWaitingTriggers (mustApply (mustApply gMCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let faceDownNoTrig :=
    gMRes.stack.isEmpty &&
    (jsHeroTokensOf gMRes ⟨0⟩).isEmpty &&
    mPerm.isSome
  let faceUpNoTrig :=
    match mPerm with
    | some mp =>
      let gTurnUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
      !(gTurnUp.object! mp.id).status.faceDown &&
      gTurnUp.hasSimpleKeyword (gTurnUp.object! mp.id) (.mechanic .jobSelect) &&
      (jsHeroTokensOf gTurnUp ⟨0⟩).isEmpty
    | none => false
  faceDownNoTrig && faceUpNoTrig

/-! ### 7. CR 603.2d Trigger Doubling, Multiplayer (3-Player FFA & 2HG), & Replay Determinism -/

#guard
  -- (i) Panharmonicon doubles Job select ETB trigger (2 triggers -> 2 Heroes, attached to Hero #2)!
  let gPan0 := addPermanent jsMain jsPanharmonicon ⟨0⟩ ⟨0⟩
  let (gPanStack, panEqId) := jsPutToBattlefieldEtbStack gPan0 jsPlainJobEquipment ⟨0⟩
  let gPanDone := Idle.settle gPanStack 30
  let panharmoniconOk :=
    gPanStack.stack.size == 2 &&
    (jsHeroTokensOf gPanDone ⟨0⟩).size == 2 &&
    (gPanDone.object! panEqId).attachedTo == some (jsHeroTokensOf gPanDone ⟨0⟩)[1]!.id
  -- (ii) Attack-trigger-only doubler does NOT double Job select (1 trigger -> 1 Hero)!
  let gAtk0 := addPermanent jsMain jsAttackDoubler ⟨0⟩ ⟨0⟩
  let (gAtkStack, _) := jsPutToBattlefieldEtbStack gAtk0 jsPlainJobEquipment ⟨0⟩
  let gAtkDone := Idle.settle gAtkStack 20
  let attackDoublerNoDoubleOk :=
    gAtkStack.stack.size == 1 &&
    (jsHeroTokensOf gAtkDone ⟨0⟩).size == 1
  -- (iii) Artifact-and-creature ETB suppressor suppresses Job select (0 triggers -> 0 Heroes)!
  let gSup0 := addPermanent jsMain jsEtbSuppressor ⟨1⟩ ⟨1⟩
  let (gSupStack, _) := jsPutToBattlefieldEtbStack gSup0 jsPlainJobEquipment ⟨0⟩
  let etbSuppressOk := gSupStack.stack.isEmpty
  -- (iv) 3-player FFA: Equipment entering under nonactive player P1 creates Hero under P1
  -- and attaches to P1's Hero; if P1 concedes while trigger is on stack (CR 800.4a), trigger
  -- is removed and no Hero is created!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let (g3pStack, eq3Id) := jsPutToBattlefieldEtbStack g3p0 jsPlainJobEquipment opp3A
  let g3pDone := Idle.settle g3pStack 20
  let threePlayerOk :=
    (jsHeroTokensOf g3pDone ap3).isEmpty &&
    match (jsHeroTokensOf g3pDone opp3A)[0]? with
    | some hero =>
      (jsHeroTokensOf g3pDone opp3A).size == 1 &&
      (g3pDone.object! eq3Id).attachedTo == some hero.id
    | none => false
  let g3pConcede := Idle.settle (mustApply g3pStack opp3A .concede) 20
  let threePlayerDepartedOk :=
    !g3pConcede.over &&
    !g3pConcede.stillInGame opp3A &&
    (jsHeroTokensOf g3pConcede opp3A).isEmpty &&
    (jsHeroTokensOf g3pConcede ap3).isEmpty
  -- (v) Two-Headed Giant (CR 810.5): Equipment entering under teammate P0 creates the 1/1 Hero
  -- strictly under P0's control (NOT teammate's control) and attaches P0's Equipment to P0's Hero!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let (g2hStack, eq2hId) := jsPutToBattlefieldEtbStack g2h0 jsPlainJobEquipment p0
  let g2hDone := Idle.settle g2hStack 20
  let twoHgOk :=
    (jsHeroTokensOf g2hDone mate).isEmpty &&
    match (jsHeroTokensOf g2hDone p0)[0]? with
    | some hero =>
      (jsHeroTokensOf g2hDone p0).size == 1 &&
      (g2hDone.object! eq2hId).attachedTo == some hero.id
    | none => false
  -- (vi) `Game.replayEvents` determinism across cast + Job select + interactive Doubling Season choice
  let gRep0 := addToHand (addPermanent (jsEveryColor jsMain ⟨0⟩ 6) jsTokenDoubler ⟨0⟩ ⟨0⟩) jsWarriorsSword ⟨0⟩
  let repCardId := (handCardNamed gRep0 ⟨0⟩ "Warrior's Sword Test").id
  let gRepStack := jsCastToEtbStack gRep0 ⟨0⟩ repCardId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let repHeroes := jsHeroTokensOf gRepPaused ⟨0⟩
  let gRepEnd := Idle.settle (mustApply gRepPaused ⟨0⟩ (.choosePermanents #[repHeroes[1]!.id])) 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (jsHeroTokensOf replayed ⟨0⟩).size == 2 &&
    (namedPermanent replayed "Warrior's Sword Test").attachedTo == some repHeroes[1]!.id
  panharmoniconOk && attackDoublerNoDoubleOk && etbSuppressOk &&
    threePlayerOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests.JobSelect
end

/-! ## Consolidated from `Intimidate.lean` -/

section
/-!
# Intimidate (CR 702.13)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.13 (`702.13a–c`):
- Parser, AST, `MechanicKeyword.intimidate`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  `ColorSet.sharesColor` (CR 105.2c), negative parse guards, and `renderFullOracle`
  structural `BEq CardDef` round-trips across standalone, inline, duplicate, static/temporary
  grant, Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate, `loseKeywords`, `cantHaveKeywords`, and shared-keyword Oracle forms
- CR 702.13a–b core evasion semantics across all five colors (W, U, B, R, G), multicolored
  attackers and blockers, colorless and colored artifact blockers, colorless non-artifact
  attackers and blockers (CR 105.2c — colorless shares a color with nothing), Devoid
  (CR 702.114), face-down Morph/Manifest permanents (CR 708.2a), and Color Indicators (CR 204)
- CR 702.13c redundancy (multiple printed/granted instances collapse to one when merged in
  Layer 6, behave identically to a single instance, and are removed cleanly together)
- CR 509 Declare Blockers Step enforcement (`declareBlockers`, CR 509.1c `"must be blocked if
  able"` with `optimalMustBlockAssignments`, CR 509.1h already-blocked permanence after gaining
  intimidate or changing color/artifact type, combined Flying/Menace/Skulk/Shadow evasions,
  attacking planeswalkers, and Two-Headed Giant CR 810.7 joint blocking)
- CR 613 Layers 1a, 3, 4, 5, and 6: clones/copies (CR 707), Layer 3 text-change immunity
  (CR 612.2), Layer 4 artifact type addition/removal, Layer 5 attacker/blocker color changes,
  Layer 6 grants (Equipment, Aura, global static, Emblem, `Max speed —`, `Solved —`, `∞ —`,
  Backup, temporary spell grant & cleanup expiry, tokens, shared keywords), Layer 6 removals
  (`loseKeywords`, `loseAllAbilities`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`,
  CR 613.8 Layer 6 dependencies, and keyword-predicate queries (on and off battlefield)
- `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Intimidate
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def intMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def intEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def intRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from precombat main (player `0` active) into declare blockers with `attackerIds`
attacking `defender` (or `pwId?` if attacking a planeswalker). -/
private def intAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Advance through combat damage to postcombat main after declaring blockers. -/
private def intFinishCombat (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  skipTo g1 .postcombatMain 120

private def intNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "intNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def isExceptErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def isExceptOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST, `ColorSet.sharesColor` & Canonical `ToOracle` Round-Trip -/

private def intBlackSpirit : CardDef :=
  fromOracle [
    "Accursed Spirit Test", "{3}{B}", "Creature — Spirit", "3/2",
    "Intimidate (This creature can't be blocked except by artifact creatures and/or creatures that share a color with it.)"
  ]

private def intWhiteKnight : CardDef :=
  fromOracle [
    "Intimidating Knight Test", "{1}{W}", "Creature — Human Knight", "2/2",
    "Intimidate"
  ]

private def intBlueDrake : CardDef :=
  fromOracle [
    "Intimidating Drake Test", "{2}{U}", "Creature — Drake", "2/2",
    "Flying, intimidate"
  ]

private def intRedVampire : CardDef :=
  fromOracle [
    "Heirs of Stromkirk Test", "{2}{R}{R}", "Creature — Vampire", "2/2",
    "Haste, intimidate"
  ]

private def intGreenBeast : CardDef :=
  fromOracle [
    "Intimidating Beast Test", "{2}{G}", "Creature — Beast", "3/3",
    "Intimidate, trample"
  ]

private def intDuplicate : CardDef :=
  fromOracle [
    "Double Intimidate Test", "{2}{B}", "Creature — Horror", "2/2",
    "Intimidate, intimidate"
  ]

private def intMultiUB : CardDef :=
  fromOracle [
    "Vela Shade Test", "{2}{U}{B}", "Creature — Wizard", "3/3",
    "Intimidate"
  ]

private def intColorlessEldrazi : CardDef :=
  fromOracle [
    "Colorless Stalker Test", "{4}", "Creature — Eldrazi", "3/3",
    "Intimidate"
  ]

private def intColorlessArtifact : CardDef :=
  fromOracle [
    "Clockwork Stalker Test", "{4}", "Artifact Creature — Construct", "3/3",
    "Intimidate"
  ]

private def intDevoidStalker : CardDef :=
  fromOracle [
    "Devoid Stalker Test", "{2}{B}", "Creature — Eldrazi Drone", "3/2",
    "Devoid",
    "Intimidate"
  ]

private def intRedIndicator : CardDef :=
  fromOracle [
    "Crimson Pact Stalker Test", "Creature — Horror", "2/2", "Color indicator: Red",
    "Intimidate"
  ]

private def intGlobalLord : CardDef :=
  fromOracle [
    "Vela Banner Test", "{3}{B}", "Enchantment",
    "Creatures you control have intimidate."
  ]

private def intEquipHood : CardDef :=
  fromOracle [
    "Executioner's Hood Test", "{2}", "Artifact — Equipment",
    "Equipped creature has intimidate.",
    "Equip {2}"
  ]

private def intAuraCloak : CardDef :=
  fromOracle [
    "Shadow Cloak Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has intimidate."
  ]

private def intGrantSpell : CardDef :=
  fromOracle [
    "Terrifying Surge Test", "{B}", "Instant",
    "Target creature gains intimidate until end of turn."
  ]

private def intPumpGrantSpell : CardDef :=
  fromOracle [
    "Dread Charge Test", "{1}{R}", "Instant",
    "Target creature gets +2/+0 and gains intimidate until end of turn."
  ]

private def intTeamGrantSpell : CardDef :=
  fromOracle [
    "Mass Terror Test", "{2}{B}", "Sorcery",
    "Creatures you control gain intimidate until end of turn."
  ]

private def intTokenSpell : CardDef :=
  fromOracle [
    "Summon Intimidator Test", "{2}{B}", "Sorcery",
    "Create a 2/2 black Zombie creature token with intimidate."
  ]

private def intMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Stalker Test", "{2}{R}", "Creature — Human Pilot", "3/2",
    "Start your engines!",
    "Max speed — This creature has intimidate."
  ]

private def intSolvedCase : CardDef :=
  fromOracle [
    "Case of the Dread Shadow Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have intimidate."
  ]

private def intInfinityCard : CardDef :=
  fromOracle [
    "Infinity Stalker Test", "{2}{B}", "Creature — Mutant", "3/2",
    "∞ — This creature has intimidate."
  ]

private def intBackupCard : CardDef :=
  fromOracle [
    "Backup Stalker Test", "{2}{B}", "Creature — Human Rogue", "2/2",
    "Backup 1",
    "Intimidate"
  ]

private def intCloneCard : CardDef :=
  fromOracle [
    "Intimidate Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Intimidate Clone Test enter as a copy of any creature on the battlefield."
  ]

private def intPredicateLord : CardDef :=
  fromOracle [
    "Dread Marshal Test", "{2}{B}", "Creature — Vampire", "2/2",
    "Creatures with intimidate get +1/+1."
  ]

private def intPredicateDepGrant : CardDef :=
  fromOracle [
    "Dread Lifelinker Test", "{2}{W}", "Enchantment",
    "Creatures with intimidate have lifelink."
  ]

private def intPredicateKill : CardDef :=
  fromOracle [
    "Slay Intimidator Test", "{1}{W}", "Instant",
    "Destroy target creature with intimidate."
  ]

private def intWithoutPredicate : CardDef :=
  fromOracle [
    "Only Bold Block Test", "{2}{B}", "Enchantment",
    "Creatures without intimidate can't block."
  ]

private def intLoseSpell : CardDef :=
  fromOracle [
    "Calm Nerves Test", "{W}", "Instant",
    "Target creature loses intimidate until end of turn."
  ]

private def intLoseAllSpell : CardDef :=
  fromOracle [
    "Humble Wave Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def intCantHaveRule : CardDef :=
  fromOracle [
    "Fearless Ward Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have intimidate."
  ]

private def intCantHaveSpell : CardDef :=
  fromOracle [
    "Arcane Fearless Test", "{1}{W}", "Instant",
    "Creatures your opponents control lose intimidate and can't have intimidate until end of turn."
  ]

private def intShareKeywords : CardDef :=
  fromOracle [
    "Concerted Terror Test", "{2}{W}{W}", "Enchantment",
    "At the beginning of each upkeep, creatures you control gain flying until end of turn if a creature you control has flying. The same is true for intimidate and trample."
  ]

-- Vanilla/colored/artifact/evasion test creatures for blocking matrices
private def blkWhite : CardDef :=
  fromOracle ["White Guard Test", "{1}{W}", "Creature — Human Soldier", "2/2"]
private def blkBlue : CardDef :=
  fromOracle ["Blue Guard Test", "{1}{U}", "Creature — Merfolk", "2/2"]
private def blkBlack : CardDef :=
  fromOracle ["Black Guard Test", "{1}{B}", "Creature — Zombie", "2/2"]
private def blkRed : CardDef :=
  fromOracle ["Red Guard Test", "{1}{R}", "Creature — Goblin", "2/2"]
private def blkGreen : CardDef :=
  fromOracle ["Green Guard Test", "{1}{G}", "Creature — Elf", "2/2"]
private def blkColorless : CardDef :=
  fromOracle ["Colorless Guard Test", "{2}", "Creature — Eldrazi", "2/2"]
private def blkArtifactColorless : CardDef :=
  fromOracle ["Iron Guard Test", "{2}", "Artifact Creature — Construct", "2/2"]
private def blkArtifactWhite : CardDef :=
  fromOracle ["Brass Knight Test", "{1}{W}", "Artifact Creature — Knight", "2/2"]
private def blkArtifactBlue : CardDef :=
  fromOracle ["Chrome Sphinxling Test", "{1}{U}", "Artifact Creature — Construct", "2/2"]
private def blkMultiWB : CardDef :=
  fromOracle ["Orzhov Guard Test", "{W}{B}", "Creature — Cleric", "2/2"]
private def blkMultiRG : CardDef :=
  fromOracle ["Gruul Guard Test", "{R}{G}", "Creature — Warrior", "2/2"]
private def blkMultiUG : CardDef :=
  fromOracle ["Simic Guard Test", "{U}{G}", "Creature — Mutant", "2/2"]
private def blkGreenReach : CardDef :=
  fromOracle ["Green Archer Test", "{1}{G}", "Creature — Elf Archer", "2/2", "Reach"]
private def blkBlackFlyer : CardDef :=
  fromOracle ["Black Bat Test", "{1}{B}", "Creature — Bat", "2/2", "Flying"]
private def blkArtifactReach : CardDef :=
  fromOracle ["Clockwork Archer Test", "{2}", "Artifact Creature — Construct", "2/2", "Reach"]
private def blkBigBlack : CardDef :=
  fromOracle ["Big Zombie Test", "{3}{B}", "Creature — Zombie", "4/4"]
private def blkSmallBlack : CardDef :=
  fromOracle ["Small Zombie Test", "{B}", "Creature — Zombie", "1/1"]
private def blkSmallGreen : CardDef :=
  fromOracle ["Small Elf Test", "{G}", "Creature — Elf", "1/1"]
private def blkSmallArtifact : CardDef :=
  fromOracle ["Small Construct Test", "{1}", "Artifact Creature — Construct", "1/1"]
private def blkBlackShadow : CardDef :=
  fromOracle ["Dauthi Shade Test", "{1}{B}", "Creature — Dauthi", "2/2", "Shadow"]
private def blkWhiteShadow : CardDef :=
  fromOracle ["Soltari Shade Test", "{1}{W}", "Creature — Soltari", "2/2", "Shadow"]
private def blkArtifactShadow : CardDef :=
  fromOracle ["Shadow Automaton Test", "{2}", "Artifact Creature — Construct", "2/2", "Shadow"]

-- Combined-evasion and requirement attackers
private def atkFlyIntimidateB : CardDef :=
  fromOracle ["Night Shade Flyer Test", "{2}{B}", "Creature — Shade", "2/2", "Flying, intimidate"]
private def atkMenaceIntimidateB : CardDef :=
  fromOracle ["Dread Menace Test", "{2}{B}", "Creature — Demon", "3/3", "Menace, intimidate"]
private def atkSkulkIntimidateB : CardDef :=
  fromOracle ["Skulking Terror Test", "{2}{B}", "Creature — Horror", "2/2", "Skulk, intimidate"]
private def atkShadowIntimidateB : CardDef :=
  fromOracle ["Shadow Terror Test", "{2}{B}", "Creature — Shade", "2/2", "Shadow, intimidate"]
private def atkLureIntimidateB : CardDef :=
  fromOracle [
    "Lured Terror Test", "{2}{B}", "Creature — Horror", "2/2",
    "Intimidate",
    "Lured Terror Test must be blocked if able."
  ]
private def atkLureMenaceIntimidateB : CardDef :=
  fromOracle [
    "Lured Menace Terror Test", "{3}{B}", "Creature — Demon", "3/3",
    "Menace, intimidate",
    "Lured Menace Terror Test must be blocked if able."
  ]
private def intTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Intimidate", "{3}{W}", "Legendary Planeswalker — Jace", "Loyalty: 4",
    "+1: You gain 1 life."
  ]

#guard
  -- 1a. AST identity, parsing, tag round-trip, non-cumulative (CR 702.13c), displayOrder, HasTextChange
  SimpleKeyword.ofName? "intimidate" == some (.mechanic .intimidate) &&
  SimpleKeyword.ofName? "INTIMIDATE" == some (.mechanic .intimidate) &&
  KeywordAbility.ofSimpleName? "Intimidate" == some Keyword.intimidate &&
  KeywordTag.ofOracle? "intimidate" == some (.simple (.mechanic .intimidate)) &&
  (KeywordTag.simple (.mechanic .intimidate)).oracleName == "intimidate" &&
  !Keyword.intimidate.isCumulative &&
  KeywordAbility.expand Keyword.intimidate == ExpandedKeyword.empty &&
  Keyword.intimidate.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  HasTextChange.applyTextChanges #[.replaceColorWord .black .green] Keyword.intimidate == Keyword.intimidate &&
  -- Negative parse guards: parameterized/malformed forms do not parse as intimidate
  Parser.parseKeywordAbility "Intimidate 2" == none &&
  Parser.parseKeywordAbility "Intimidate foo" == none &&
  -- 1b. Parsed keyword presence
  intBlackSpirit.keywords == #[Keyword.intimidate] &&
  KeywordAbility.hasIntimidate intDuplicate.keywords &&
  intBlueDrake.keywords == #[Keyword.flying, Keyword.intimidate] &&
  intRedVampire.keywords == #[Keyword.haste, Keyword.intimidate] &&
  intGreenBeast.keywords == #[Keyword.intimidate, Keyword.trample] &&
  intDevoidStalker.keywords == #[Keyword.devoid, Keyword.intimidate] &&
  intDevoidStalker.colors.isColorless &&
  intRedIndicator.colors == ColorSet.singleton .red &&
  -- 1c. Canonical `renderFullOracle` structural `BEq CardDef` round-trips
  [intBlackSpirit, intWhiteKnight, intBlueDrake, intRedVampire, intGreenBeast,
   intDuplicate, intMultiUB, intColorlessEldrazi, intColorlessArtifact,
   intDevoidStalker, intRedIndicator, intGlobalLord, intEquipHood, intAuraCloak,
   intGrantSpell, intPumpGrantSpell, intTeamGrantSpell, intTokenSpell,
   intMaxSpeedCard, intSolvedCase, intInfinityCard, intBackupCard, intCloneCard,
   intPredicateLord, intPredicateDepGrant, intPredicateKill, intWithoutPredicate,
   intLoseSpell, intLoseAllSpell, intCantHaveRule, intCantHaveSpell, intShareKeywords,
   atkFlyIntimidateB, atkMenaceIntimidateB, atkSkulkIntimidateB,
   atkShadowIntimidateB, atkLureIntimidateB, atkLureMenaceIntimidateB].all intRoundtripOk &&
  -- 1d. `ColorSet.sharesColor` (CR 105.2c)
  (ColorSet.singleton .black).sharesColor (ColorSet.singleton .black) &&
  !(ColorSet.singleton .black).sharesColor (ColorSet.singleton .red) &&
  (ColorSet.ofList [.blue, .black]).sharesColor (ColorSet.singleton .blue) &&
  (ColorSet.ofList [.blue, .black]).sharesColor (ColorSet.ofList [.black, .red]) &&
  !(ColorSet.ofList [.blue, .black]).sharesColor (ColorSet.ofList [.red, .green]) &&
  !ColorSet.empty.sharesColor ColorSet.empty &&
  !ColorSet.empty.sharesColor (ColorSet.singleton .white) &&
  !(ColorSet.singleton .white).sharesColor ColorSet.empty

/-! ### 2. CR 702.13a–b Core Evasion Across All Colors, Multicolored, Colorless, Devoid, Face-Down & Indicators -/

/-- Place `attackerCard` for player 0 and all `blockerCards` for player 1, attack into
declare blockers, and check exact `canBlock` boolean vector + `declareBlockers` acceptance/rejection. -/
private def checkIntimidateMatrix (attackerCard : CardDef) (blockers : Array (CardDef × Bool)) : Bool := Id.run do
  let mut g := intMain
  g := addPermanent g attackerCard ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g attackerCard.name).id
  let mut blkIds : Array (ObjectId × Bool) := #[]
  for (bc, expect) in blockers do
    g := addPermanent g bc ⟨1⟩ ⟨1⟩
    blkIds := blkIds.push ((namedPermanent g bc.name).id, expect)
  let gBlk := intAttackIntoBlockers g #[atkId]
  let atkObj := gBlk.object! atkId
  for (bid, expect) in blkIds do
    let bObj := gBlk.object! bid
    if gBlk.canBlock bObj atkObj != expect then
      return false
    match gBlk.declareBlockers ⟨1⟩ #[(bid, atkId)] with
    | .ok _ => if !expect then return false
    | .error _ => if expect then return false
  return true

#guard
  -- 2a. All five monocolored attackers (W, U, B, R, G)
  checkIntimidateMatrix intWhiteKnight #[
    (blkWhite, true), (blkBlue, false), (blkBlack, false), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactBlue, true),
    (blkMultiWB, true), (blkMultiRG, false)
  ] &&
  checkIntimidateMatrix
    (fromOracle ["Blue Stalker Test", "{1}{U}", "Creature — Merfolk", "2/2", "Intimidate"]) #[
    (blkWhite, false), (blkBlue, true), (blkBlack, false), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiUG, true), (blkMultiRG, false)
  ] &&
  checkIntimidateMatrix intBlackSpirit #[
    (blkWhite, false), (blkBlue, false), (blkBlack, true), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiWB, true), (blkMultiRG, false)
  ] &&
  checkIntimidateMatrix intRedVampire #[
    (blkWhite, false), (blkBlue, false), (blkBlack, false), (blkRed, true), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactBlue, true),
    (blkMultiRG, true), (blkMultiWB, false)
  ] &&
  checkIntimidateMatrix intGreenBeast #[
    (blkWhite, false), (blkBlue, false), (blkBlack, false), (blkRed, false), (blkGreen, true),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiRG, true), (blkMultiUG, true), (blkMultiWB, false)
  ] &&
  -- 2b. Multicolored attacker (U/B): shares color with U, B, W/B, U/G; NOT W, R, G, R/G, colorless
  checkIntimidateMatrix intMultiUB #[
    (blkWhite, false), (blkBlue, true), (blkBlack, true), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiWB, true), (blkMultiUG, true), (blkMultiRG, false)
  ] &&
  -- 2c. Colorless attackers (CR 105.2c: colorless shares a color with nothing, not even colorless!)
  checkIntimidateMatrix intColorlessEldrazi #[
    (blkWhite, false), (blkBlue, false), (blkBlack, false), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true), (blkArtifactBlue, true)
  ] &&
  checkIntimidateMatrix intColorlessArtifact #[
    (blkWhite, false), (blkBlack, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactWhite, true)
  ] &&
  -- 2d. Devoid attacker (CR 702.114): mana cost has {B}, but Layer 5 makes it colorless!
  checkIntimidateMatrix intDevoidStalker #[
    (blkBlack, false), (blkMultiWB, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactWhite, true)
  ] &&
  -- 2e. Color Indicator (CR 204): zero mana cost, red color indicator
  checkIntimidateMatrix intRedIndicator #[
    (blkRed, true), (blkMultiRG, true), (blkBlack, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactBlue, true)
  ] &&
  -- 2e2. Colored artifact creature with intimidate can be blocked by same-color non-artifact OR any artifact
  checkIntimidateMatrix
    (fromOracle ["Brass Stalker Test", "{1}{W}", "Artifact Creature — Knight", "2/2", "Intimidate"]) #[
    (blkWhite, true), (blkMultiWB, true), (blkBlack, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactBlue, true)
  ] &&
  -- 2e3. Intimidate does NOT restrict what a creature with intimidate CAN block (unlike Shadow)
  (let g0 := addPermanent (addPermanent intMain blkGreen ⟨0⟩ ⟨0⟩) intBlackSpirit ⟨1⟩ ⟨1⟩
   let gAtkId := (namedPermanent g0 "Green Guard Test").id
   let bBlkId := (namedPermanent g0 "Accursed Spirit Test").id
   let gBlk := intAttackIntoBlockers g0 #[gAtkId]
   gBlk.canBlock (gBlk.object! bBlkId) (gBlk.object! gAtkId) &&
   isExceptOk (gBlk.declareBlockers ⟨1⟩ #[(bBlkId, gAtkId)]))

-- 2f. Face-down 2/2 Morph/Manifest creature (CR 708.2a) granted intimidate is colorless
#guard
  let g0 := addPermanent intMain blkRed ⟨0⟩ ⟨0⟩
  let fdId := (namedPermanent g0 "Red Guard Test").id
  let g1 := addPermanent g0 blkRed ⟨1⟩ ⟨1⟩
  let oppRedId := (g1.permanentsOf ⟨1⟩)[0]!.id
  let g2 := addPermanent g1 blkColorless ⟨1⟩ ⟨1⟩
  let oppClId := (namedPermanent g2 "Colorless Guard Test").id
  let g3 := addPermanent g2 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let oppArtId := (namedPermanent g3 "Iron Guard Test").id
  -- Turn attacker face down (colorless 2/2) AND grant intimidate in Layer 6
  let g4 := setFaceDown g3 fdId true
  let g5 := g4.createEffect
    (.layered (.objects #[fdId]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let gBlk := intAttackIntoBlockers g5 #[fdId]
  let atk := gBlk.object! fdId
  (gBlk.colors atk).isColorless &&
  gBlk.hasIntimidate atk &&
  !gBlk.canBlock (gBlk.object! oppRedId) atk &&
  !gBlk.canBlock (gBlk.object! oppClId) atk &&
  gBlk.canBlock (gBlk.object! oppArtId) atk

/-! ### 3. CR 702.13c Redundancy & Non-Cumulative Behavior -/

#guard
  -- (a) Printed single intimidate + static lord + temporary grant deduplicates in Layer 6 (`countSimple == 1`)
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent g0 intGlobalLord ⟨0⟩ ⟨0⟩
  let g2 := g1.createEffect
    (.layered (.objects #[id]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let countMerged := KeywordAbility.countSimple (g2.currentKeywords (g2.object! id)) (.mechanic .intimidate)
  -- Removing intimidate in Layer 6 after all earlier grants removes it cleanly
  let g3 := g2.createEffect
    (.layered (.objects #[id]) (.abilities {} (.loseKeywords #[Keyword.intimidate])) .untilEndOfTurn)
  -- (b) Printed duplicate `"Intimidate, intimidate"` is also removed cleanly by a single `loseKeywords`
  let d0 := addPermanent intMain intDuplicate ⟨0⟩ ⟨0⟩
  let dId := (namedPermanent d0 "Double Intimidate Test").id
  let d1 := d0.createEffect
    (.layered (.objects #[dId]) (.abilities {} (.loseKeywords #[Keyword.intimidate])) .untilEndOfTurn)
  -- (c) `CardDef.withKeyword` deduplicates non-cumulative `Keyword.intimidate`
  let dedupCard := (intBlackSpirit.withKeyword Keyword.intimidate)
  countMerged == 1 &&
  g2.hasIntimidate (g2.object! id) &&
  !g3.hasIntimidate (g3.object! id) &&
  d0.hasIntimidate (d0.object! dId) &&
  !d1.hasIntimidate (d1.object! dId) &&
  dedupCard.keywords == #[Keyword.intimidate]

/-! ### 4. CR 509 Combat, CR 509.1c Requirements, CR 509.1h Already-Blocked, Combined Evasions, Planeswalkers & 2HG -/

-- 4a. Unblocked intimidate attacker deals combat damage; legal artifact block trades in combat
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩
  let greenId := (namedPermanent g1 "Green Guard Test").id
  let g2 := addPermanent g1 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let artId := (namedPermanent g2 "Iron Guard Test").id
  let gBlk := intAttackIntoBlockers g2 #[atkId]
  let illegalRejected := isExceptErr (gBlk.declareBlockers ⟨1⟩ #[(greenId, atkId)])
  let gUnblocked := intFinishCombat gBlk #[]
  let unblockedDmgOk := (gUnblocked.player ⟨1⟩).life == 17
  let gBlocked := intFinishCombat gBlk #[(artId, atkId)]
  let blockedTradeOk :=
    (gBlocked.player ⟨1⟩).life == 20 &&
    !onBattlefield gBlocked "Accursed Spirit Test" &&
    !onBattlefield gBlocked "Iron Guard Test"
  illegalRejected && unblockedDmgOk && blockedTradeOk

-- 4b. CR 509.1h: gaining intimidate, changing color, or removing artifact from the blocker
-- AFTER blockers are declared does NOT un-block an already-blocked creature!
#guard
  -- (i) Gaining intimidate after being legally blocked by an off-color non-artifact creature
  let g0 := addPermanent intMain blkBlack ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Black Guard Test").id
  let g1 := addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩
  let blkId := (namedPermanent g1 "Green Guard Test").id
  let gBlk := intAttackIntoBlockers g1 #[atkId]
  let gAfterBlk := mustApply gBlk ⟨1⟩ (.declareBlockers #[(blkId, atkId)])
  let gMid := gAfterBlk.createEffect
    (.layered (.objects #[atkId]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let gDone := skipTo gMid .postcombatMain 120
  let gainAfterOk :=
    gMid.hasIntimidate (gMid.object! atkId) &&
    (gMid.object! atkId).status.blocked &&
    (gDone.player ⟨1⟩).life == 20 &&
    !onBattlefield gDone "Black Guard Test" &&
    !onBattlefield gDone "Green Guard Test"
  -- (ii) Attacker with intimidate blocked by a colored artifact creature, then artifact type stripped
  -- and attacker color changed in Layer 4/5: remains blocked!
  let h0 := addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) blkArtifactWhite ⟨1⟩ ⟨1⟩
  let hAtk := (namedPermanent h0 "Accursed Spirit Test").id
  let hBlk := (namedPermanent h0 "Brass Knight Test").id
  let hAfter := mustApply (intAttackIntoBlockers h0 #[hAtk]) ⟨1⟩ (.declareBlockers #[(hBlk, hAtk)])
  let hShifted := hAfter.createEffect
    (.layered (.objects #[hBlk]) (.types .set #[.creature] #[] #[]) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[hAtk]) (.colors .set (ColorSet.singleton .green)) .untilEndOfTurn)
  let hDone := skipTo hShifted .postcombatMain 120
  let shiftAfterOk :=
    (hShifted.object! hAtk).status.blocked &&
    (hDone.player ⟨1⟩).life == 20 &&
    !onBattlefield hDone "Accursed Spirit Test" &&
    !onBattlefield hDone "Brass Knight Test"
  gainAfterOk && shiftAfterOk

-- 4c. CR 509.1c: "must be blocked if able" respects intimidate (and menace + intimidate)
#guard
  -- Case 1: Only ineligible (off-color non-artifact) blocker → 0 requirements obeyable, `#[]` legal
  let g0 := addPermanent intMain atkLureIntimidateB ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Lured Terror Test").id
  let g1 := addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩
  let gBlk1 := intAttackIntoBlockers g1 #[atkId]
  let case1Ok :=
    (gBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    isExceptOk (gBlk1.declareBlockers ⟨1⟩ #[])
  -- Case 2: Add an eligible artifact blocker → 1 requirement obeyable, `#[]` rejected, artifact block accepted
  let g2 := addPermanent g1 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let artId := (namedPermanent g2 "Iron Guard Test").id
  let gBlk2 := intAttackIntoBlockers g2 #[atkId]
  let case2Ok :=
    (gBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    isExceptErr (gBlk2.declareBlockers ⟨1⟩ #[]) &&
    isExceptOk (gBlk2.declareBlockers ⟨1⟩ #[(artId, atkId)])
  -- Case 3: Menace + Intimidate + must be blocked if able:
  -- With 1 black + 1 green non-artifact → only 1 legal blocker, menace needs 2 → 0 obeyable!
  let m0 := addPermanent intMain atkLureMenaceIntimidateB ⟨0⟩ ⟨0⟩
  let mAtkId := (namedPermanent m0 "Lured Menace Terror Test").id
  let m1 := addPermanent (addPermanent m0 blkBlack ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let mBlkId := (namedPermanent m1 "Black Guard Test").id
  let mBlk1 := intAttackIntoBlockers m1 #[mAtkId]
  let case3aOk :=
    (mBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    isExceptOk (mBlk1.declareBlockers ⟨1⟩ #[])
  -- Add a colorless artifact creature → now 2 legal blockers (black + artifact), menace satisfied, BOTH required!
  let m2 := addPermanent m1 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let mArtId := (namedPermanent m2 "Iron Guard Test").id
  let mBlk2 := intAttackIntoBlockers m2 #[mAtkId]
  let case3bOk :=
    (mBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    isExceptErr (mBlk2.declareBlockers ⟨1⟩ #[]) &&
    isExceptErr (mBlk2.declareBlockers ⟨1⟩ #[(mBlkId, mAtkId)]) &&
    isExceptOk (mBlk2.declareBlockers ⟨1⟩ #[(mBlkId, mAtkId), (mArtId, mAtkId)])
  case1Ok && case2Ok && case3aOk && case3bOk

-- 4d. Combined evasions: Flying+Intimidate, Menace+Intimidate, Skulk+Intimidate, Shadow+Intimidate
#guard
  -- Flying + Intimidate (black)
  let flyOk := checkIntimidateMatrix atkFlyIntimidateB #[
    (blkGreenReach, false), (blkBlack, false), (blkArtifactColorless, false),
    (blkBlackFlyer, true), (blkArtifactReach, true)
  ]
  -- Menace + Intimidate (black): needs >= 2 legal blockers
  let mg0 := addPermanent intMain atkMenaceIntimidateB ⟨0⟩ ⟨0⟩
  let matk := (namedPermanent mg0 "Dread Menace Test").id
  let mg1 := addPermanent (addPermanent (addPermanent mg0 blkBlack ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩) blkArtifactColorless ⟨1⟩ ⟨1⟩
  let mB := (namedPermanent mg1 "Black Guard Test").id
  let mG := (namedPermanent mg1 "Green Guard Test").id
  let mA := (namedPermanent mg1 "Iron Guard Test").id
  let mgBlk := intAttackIntoBlockers mg1 #[matk]
  let menaceOk :=
    isExceptErr (mgBlk.declareBlockers ⟨1⟩ #[(mB, matk)]) &&
    isExceptErr (mgBlk.declareBlockers ⟨1⟩ #[(mB, matk), (mG, matk)]) &&
    isExceptOk (mgBlk.declareBlockers ⟨1⟩ #[(mB, matk), (mA, matk)])
  -- Skulk + Intimidate (2/2 black)
  let skulkOk := checkIntimidateMatrix atkSkulkIntimidateB #[
    (blkBigBlack, false), (blkSmallGreen, false),
    (blkSmallBlack, true), (blkBlack, true), (blkSmallArtifact, true)
  ]
  -- Shadow + Intimidate (black)
  let shadowOk := checkIntimidateMatrix atkShadowIntimidateB #[
    (blkBlack, false), (blkWhiteShadow, false), (blkArtifactColorless, false),
    (blkBlackShadow, true), (blkArtifactShadow, true)
  ]
  flyOk && menaceOk && skulkOk && shadowOk

-- 4e. Attacking a Planeswalker with intimidate (CR 509.1b / 702.13b)
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := FraRulingTests.enterPermanent g0 intTestPlaneswalker ⟨1⟩
  let pwId := (namedPermanent g1 "Test Walker Intimidate").id
  let g2 := addPermanent (addPermanent (addPermanent g1 blkGreen ⟨1⟩ ⟨1⟩) blkBlack ⟨1⟩ ⟨1⟩) blkArtifactColorless ⟨1⟩ ⟨1⟩
  let greenId := (namedPermanent g2 "Green Guard Test").id
  let blackId := (namedPermanent g2 "Black Guard Test").id
  let artId := (namedPermanent g2 "Iron Guard Test").id
  let gBlk := intAttackIntoBlockers g2 #[atkId] (pwId? := some pwId)
  let rejectGreen := isExceptErr (gBlk.declareBlockers ⟨1⟩ #[(greenId, atkId)])
  let acceptBlack := isExceptOk (gBlk.declareBlockers ⟨1⟩ #[(blackId, atkId)])
  let acceptArt := isExceptOk (gBlk.declareBlockers ⟨1⟩ #[(artId, atkId)])
  let gUnblk := intFinishCombat gBlk #[]
  let pwDamaged := (gUnblk.object! pwId).status.counterCount .loyalty == 1
  rejectGreen && acceptBlack && acceptArt && pwDamaged

-- 4f. Two-Headed Giant (CR 810.7) joint blocking respects intimidate across teammates
#guard
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g0.activePlayer
  let oppTeam := g0.livingPlayers.filter fun pl => pl.id != p0 && !g0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g1 := addPermanent g0 intBlackSpirit p0 p0
  let atkId := (namedPermanent g1 "Accursed Spirit Test").id
  -- Put blockers on teammate `oppB` while attacking `oppA`
  let g2 := addPermanent g1 blkGreen oppB oppB
  let greenId := (namedPermanent g2 "Green Guard Test").id
  let g3 := addPermanent g2 blkBlack oppB oppB
  let blackId := (namedPermanent g3 "Black Guard Test").id
  let g4 := addPermanent g3 blkArtifactColorless oppB oppB
  let artId := (namedPermanent g4 "Iron Guard Test").id
  let gAtk := skipToPending g4 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk p0 (.declareAttackers #[atkId] (defender := some oppA))) .declareBlockers 40
  let atk := gBlk.object! atkId
  let bp := gBlk.currentBlockersPlayer
  !gBlk.canBlock (gBlk.object! greenId) atk &&
  gBlk.canBlock (gBlk.object! blackId) atk &&
  gBlk.canBlock (gBlk.object! artId) atk &&
  isExceptErr (gBlk.declareBlockers bp #[(greenId, atkId)]) &&
  isExceptOk (gBlk.declareBlockers bp #[(blackId, atkId)]) &&
  isExceptOk (gBlk.declareBlockers bp #[(artId, atkId)])

/-! ### 5. CR 613 Layers 1a, 3, 4, 5, and 6 (Copies, Text, Types, Colors, Grants, Removals, Timestamps, Dependencies) -/

-- 5a. Layer 1a Copy (CR 707): Clone copies printed intimidate + color; copy-over with new color; temp Layer 6 grant NOT copied
#guard
  let g0 := addPermanent (addToHand (intEveryColor intMain ⟨0⟩ 8) intCloneCard ⟨0⟩) intRedVampire ⟨0⟩ ⟨0⟩
  let srcId := (namedPermanent g0 "Heirs of Stromkirk Test").id
  let g1 := addPermanent (addPermanent (addPermanent g0 blkRed ⟨1⟩ ⟨1⟩) blkBlue ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let oppRedId := (namedPermanent g1 "Red Guard Test").id
  let oppBlueId := (namedPermanent g1 "Blue Guard Test").id
  let oppGreenId := (namedPermanent g1 "Green Guard Test").id
  let cloneHandId := (handCardNamed g1 ⟨0⟩ "Intimidate Clone Test").id
  let gCast := mustApply (mustApply g1 ⟨0⟩ (.cast cloneHandId)) ⟨0⟩ .pay
  let gPrompt := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gEntered : Game :=
    match gPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some srcId) with
      | some cid => Idle.settle (mustApply gPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gPrompt 20
    | _ => Idle.settle gPrompt 20
  let clonePerm? := gEntered.battlefield.find? fun o => o.id != srcId && gEntered.name o == "Heirs of Stromkirk Test"
  let directCopyOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      -- Copied `Haste, intimidate` so clone can attack immediately!
      let gCopyBlk := intAttackIntoBlockers gEntered #[cl.id]
      gCopyBlk.hasIntimidate (gCopyBlk.object! cl.id) &&
      gCopyBlk.canBlock (gCopyBlk.object! oppRedId) (gCopyBlk.object! cl.id) &&
      !gCopyBlk.canBlock (gCopyBlk.object! oppBlueId) (gCopyBlk.object! cl.id) &&
      !gCopyBlk.canBlock (gCopyBlk.object! oppGreenId) (gCopyBlk.object! cl.id)
  -- Copy effect with color exception ("except it's blue")
  let gBc0 := addPermanent g1 blkGreen ⟨0⟩ ⟨0⟩
  let bcId := ((gBc0.permanentsOf ⟨0⟩).find? (·.name == "Green Guard Test")).get!.id
  let blueVampire : CardDef := { intRedVampire with colorIndicator := some (ColorSet.singleton .blue), manaCost := ManaCost.empty }
  let gBlueCopy := gBc0.createEffect (.layered (.objects #[bcId]) (.copy blueVampire) .indefinite)
  let gBlueBlk := intAttackIntoBlockers gBlueCopy #[bcId]
  let blueCopyOk :=
    gBlueBlk.hasIntimidate (gBlueBlk.object! bcId) &&
    !gBlueBlk.canBlock (gBlueBlk.object! oppRedId) (gBlueBlk.object! bcId) &&
    gBlueBlk.canBlock (gBlueBlk.object! oppBlueId) (gBlueBlk.object! bcId)
  -- Clone copying a vanilla creature that only has a temporary Layer 6 intimidate grant does NOT copy intimidate
  let gTemp0 := addPermanent (addToHand (intEveryColor intMain ⟨0⟩ 8) intCloneCard ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩
  let tempSrcId := (namedPermanent gTemp0 "Red Guard Test").id
  let gTemp1 := gTemp0.createEffect
    (.layered (.objects #[tempSrcId]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let tempCloneHand := (handCardNamed gTemp1 ⟨0⟩ "Intimidate Clone Test").id
  let gTempCast := mustApply (mustApply gTemp1 ⟨0⟩ (.cast tempCloneHand)) ⟨0⟩ .pay
  let gTempPrompt := mustApply (mustApply gTempCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTempEnt : Game :=
    match gTempPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tempSrcId) with
      | some cid => Idle.settle (mustApply gTempPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTempPrompt 20
    | _ => Idle.settle gTempPrompt 20
  let tempClone? := gTempEnt.battlefield.find? fun o => o.id != tempSrcId && gTempEnt.name o == "Red Guard Test"
  let tempNotCopiedOk :=
    gTempEnt.hasIntimidate (gTempEnt.object! tempSrcId) &&
    match tempClone? with
    | some cl => !gTempEnt.hasIntimidate cl
    | none => false
  directCopyOk && blueCopyOk && tempNotCopiedOk

-- 5b. Layer 3 text-change immunity (CR 612.2)
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent (addPermanent g0 blkBlack ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let blkBId := (namedPermanent g1 "Black Guard Test").id
  let blkGId := (namedPermanent g1 "Green Guard Test").id
  let gText := g1.createEffect
    (.layered (.objects #[atkId]) (.text (.replaceColorWord .black .green)) .untilEndOfTurn)
  let gBlk := intAttackIntoBlockers gText #[atkId]
  let atk := gBlk.object! atkId
  gBlk.hasIntimidate atk &&
  gBlk.canBlock (gBlk.object! blkBId) atk &&
  !gBlk.canBlock (gBlk.object! blkGId) atk

-- 5c. Layer 4 type changes (CR 613.1d): non-artifact becoming artifact CAN block; artifact losing artifact CANNOT block
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent (addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩) blkArtifactWhite ⟨1⟩ ⟨1⟩
  let greenId := (namedPermanent g1 "Green Guard Test").id
  let artWId := (namedPermanent g1 "Brass Knight Test").id
  -- Make green non-artifact into an artifact in Layer 4, and strip artifact from white artifact creature
  let g2 := g1.createEffect
    (.layered (.objects #[greenId]) (.types .add #[.artifact] #[] #[]) .untilEndOfTurn)
  let g3 := g2.createEffect
    (.layered (.objects #[artWId]) (.types .set #[.creature] #[] #[]) .untilEndOfTurn)
  let gBlk := intAttackIntoBlockers g3 #[atkId]
  let atk := gBlk.object! atkId
  gBlk.isArtifact (gBlk.object! greenId) &&
  !gBlk.isArtifact (gBlk.object! artWId) &&
  gBlk.canBlock (gBlk.object! greenId) atk &&
  !gBlk.canBlock (gBlk.object! artWId) atk

-- 5d. Layer 5 color changes (CR 613.1e) on both attacker and blocker
#guard
  let g0 := addPermanent intMain intRedVampire ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Heirs of Stromkirk Test").id
  let g1 := addPermanent (addPermanent (addPermanent g0 blkRed ⟨1⟩ ⟨1⟩) blkBlue ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let rId := (namedPermanent g1 "Red Guard Test").id
  let uId := (namedPermanent g1 "Blue Guard Test").id
  let gId := (namedPermanent g1 "Green Guard Test").id
  -- Attacker becomes blue in Layer 5 → blue blocks, red cannot
  let gAtkBlue := g1.createEffect
    (.layered (.objects #[atkId]) (.colors .set (ColorSet.singleton .blue)) .untilEndOfTurn)
  let gBlk1 := intAttackIntoBlockers gAtkBlue #[atkId]
  let atkBlueOk :=
    !gBlk1.canBlock (gBlk1.object! rId) (gBlk1.object! atkId) &&
    gBlk1.canBlock (gBlk1.object! uId) (gBlk1.object! atkId) &&
    !gBlk1.canBlock (gBlk1.object! gId) (gBlk1.object! atkId)
  -- Attacker becomes colorless in Layer 5 → neither red nor blue nor green can block
  let gAtkCl := g1.createEffect
    (.layered (.objects #[atkId]) (.colors .set ColorSet.empty) .untilEndOfTurn)
  let gBlk2 := intAttackIntoBlockers gAtkCl #[atkId]
  let atkColorlessOk :=
    !gBlk2.canBlock (gBlk2.object! rId) (gBlk2.object! atkId) &&
    !gBlk2.canBlock (gBlk2.object! uId) (gBlk2.object! atkId) &&
    !gBlk2.canBlock (gBlk2.object! gId) (gBlk2.object! atkId)
  -- Blocker green becomes red in Layer 5, and blocker red becomes colorless → green blocks, red cannot
  let gBlkShift := g1.createEffect
    (.layered (.objects #[gId]) (.colors .set (ColorSet.singleton .red)) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[rId]) (.colors .set ColorSet.empty) .untilEndOfTurn)
  let gBlk3 := intAttackIntoBlockers gBlkShift #[atkId]
  let blkShiftOk :=
    !gBlk3.canBlock (gBlk3.object! rId) (gBlk3.object! atkId) &&
    gBlk3.canBlock (gBlk3.object! gId) (gBlk3.object! atkId)
  atkBlueOk && atkColorlessOk && blkShiftOk

-- 5e. Layer 6 grants: global static, Equipment, Aura, Emblem, Max speed, Solved, ∞, Backup, temp spell & expiry, token, shared keywords
#guard
  -- (i) Global static (`Creatures you control have intimidate`)
  let gs0 := addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) intGlobalLord ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩
  let gsAtk := (namedPermanent gs0 "Red Guard Test").id
  let gsBlk := (namedPermanent gs0 "Green Guard Test").id
  let gsCbt := intAttackIntoBlockers gs0 #[gsAtk]
  let globalOk := gsCbt.hasIntimidate (gsCbt.object! gsAtk) && !gsCbt.canBlock (gsCbt.object! gsBlk) (gsCbt.object! gsAtk)
  -- (ii) Equipment (`Executioner's Hood Test`: equip onto red creature)
  let eq0 := intEveryColor (addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) intEquipHood ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let eqHost := (namedPermanent eq0 "Red Guard Test").id
  let eqId := (namedPermanent eq0 "Executioner's Hood Test").id
  let eqBlk := (namedPermanent eq0 "Green Guard Test").id
  let eq1 := Idle.settle (mustApply (mustApply (mustApply eq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqHost))) ⟨0⟩ .pay) 20
  let eqCbt := intAttackIntoBlockers eq1 #[eqHost]
  let equipOk := eqCbt.hasIntimidate (eqCbt.object! eqHost) && !eqCbt.canBlock (eqCbt.object! eqBlk) (eqCbt.object! eqHost)
  -- (iii) Aura (`Shadow Cloak Test`: attached to red creature)
  let au0 := addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩
  let auHost := namedPermanent au0 "Red Guard Test"
  let auBlk := (namedPermanent au0 "Green Guard Test").id
  let au1 := addAttachedAura au0 intAuraCloak auHost ⟨0⟩ ⟨0⟩
  let auCbt := intAttackIntoBlockers au1 #[auHost.id]
  let auraOk := auCbt.hasIntimidate (auCbt.object! auHost.id) && !auCbt.canBlock (auCbt.object! auBlk) (auCbt.object! auHost.id)
  -- (iv) Command-zone Emblem static grant
  let emblemDef : CardDef := {
    name := "Dread Emblem"
    types := #[]
    staticAbilities := intGlobalLord.staticAbilities
  }
  let em0 := (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ emblemDef
  let emAtk := (namedPermanent em0 "Red Guard Test").id
  let emBlk := (namedPermanent em0 "Green Guard Test").id
  let emCbt := intAttackIntoBlockers em0 #[emAtk]
  let emblemOk := emCbt.hasIntimidate (emCbt.object! emAtk) && !emCbt.canBlock (emCbt.object! emBlk) (emCbt.object! emAtk)
  -- (v) Mechanic labels: `Max speed —`, `Solved —`, `∞ —`
  let ms0 := addPermanent intMain intMaxSpeedCard ⟨0⟩ ⟨0⟩
  let msId := (namedPermanent ms0 "Speed Stalker Test").id
  let ms3 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let ms4 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk := !ms3.hasIntimidate (ms3.object! msId) && ms4.hasIntimidate (ms4.object! msId)
  let sv0 := addPermanent (addPermanent intMain intSolvedCase ⟨0⟩ ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩
  let svCase := (namedPermanent sv0 "Case of the Dread Shadow Test").id
  let svCreat := (namedPermanent sv0 "Red Guard Test").id
  let sv1 := sv0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some svCase)
  let solvedOk := !sv0.hasIntimidate (sv0.object! svCreat) && sv1.hasIntimidate (sv1.object! svCreat)
  let inf0 := addPermanent intMain intInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent inf0 "Infinity Stalker Test").id
  let inf1 := inf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk := !inf0.hasIntimidate (inf0.object! infId) && inf1.hasIntimidate (inf1.object! infId)
  -- (vi) Backup (`Backup 1` + `Intimidate`): grants intimidate to another target creature until EOT
  let bk0 := addToHand (intEveryColor (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) intBackupCard ⟨0⟩
  let bkAlly := (namedPermanent bk0 "Red Guard Test").id
  let bkOpp := (namedPermanent bk0 "Green Guard Test").id
  let bkCardId := (handCardNamed bk0 ⟨0⟩ "Backup Stalker Test").id
  let bkCast := mustApply (mustApply bk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let bkEtb := mustApply (mustApply bkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let bkResolved :=
    match bkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply bkEtb p (.target (.permanent bkAlly))) 20
    | _ => Idle.settle bkEtb 20
  let bkCbt := intAttackIntoBlockers bkResolved #[bkAlly]
  let backupOk :=
    bkResolved.hasIntimidate (bkResolved.object! bkAlly) &&
    (bkResolved.object! bkAlly).status.plusOnePlusOne == 1 &&
    !bkCbt.canBlock (bkCbt.object! bkOpp) (bkCbt.object! bkAlly)
  -- (vii) Temporary spell grant (`Terrifying Surge Test`) + cleanup expiry
  let sp0 := addToHand (intEveryColor (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) intGrantSpell ⟨0⟩
  let spAtk := (namedPermanent sp0 "Red Guard Test").id
  let spBlk := (namedPermanent sp0 "Green Guard Test").id
  let spCardId := (handCardNamed sp0 ⟨0⟩ "Terrifying Surge Test").id
  let sp2 := Idle.settle (mustApply (proposeTargeted sp0 ⟨0⟩ spCardId (.permanent spAtk)) ⟨0⟩ .pay) 20
  let spCbt := intAttackIntoBlockers sp2 #[spAtk]
  let spNext := intNextMainOf sp2 ⟨0⟩
  let tempSpellOk :=
    sp2.hasIntimidate (sp2.object! spAtk) &&
    !spCbt.canBlock (spCbt.object! spBlk) (spCbt.object! spAtk) &&
    !spNext.hasIntimidate (spNext.object! spAtk)
  -- (viii) Token creation with intimidate (`Summon Intimidator Test`)
  let tk0 := addToHand (intEveryColor (addPermanent (addPermanent intMain blkGreen ⟨1⟩ ⟨1⟩) blkBlack ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) intTokenSpell ⟨0⟩
  let tkGreen := (namedPermanent tk0 "Green Guard Test").id
  let tkBlack := (namedPermanent tk0 "Black Guard Test").id
  let tkSpellId := (handCardNamed tk0 ⟨0⟩ "Summon Intimidator Test").id
  let tk2 := Idle.settle (mustApply (mustApply tk0 ⟨0⟩ (.cast tkSpellId)) ⟨0⟩ .pay) 20
  let tkObj? := tk2.battlefield.find? fun o => o.printed.isToken && tk2.hasSubtype o .zombie
  let tokenOk :=
    match tkObj? with
    | none => false
    | some z =>
      let tk3 := tk2.createEffect
        (.layered (.objects #[z.id]) (.abilities { keywords := #[Keyword.haste] } .none) .untilEndOfTurn)
      let tkCbt := intAttackIntoBlockers tk3 #[z.id]
      let zAtk := tkCbt.object! z.id
      tkCbt.hasIntimidate zAtk &&
      (tkCbt.colors zAtk) == ColorSet.singleton .black &&
      !tkCbt.canBlock (tkCbt.object! tkGreen) zAtk &&
      tkCbt.canBlock (tkCbt.object! tkBlack) zAtk
  -- (ix) Shared keywords (`Concerted Terror Test`: upkeep trigger shares intimidate)
  let sh0 := addPermanent (addPermanent (addPermanent intMain intShareKeywords ⟨0⟩ ⟨0⟩) intBlackSpirit ⟨0⟩ ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩
  let shRed := (namedPermanent sh0 "Red Guard Test").id
  let shNext := intNextMainOf sh0 ⟨0⟩
  let shareOk :=
    !sh0.hasIntimidate (sh0.object! shRed) &&
    shNext.hasIntimidate (shNext.object! shRed)
  globalOk && equipOk && auraOk && emblemOk && maxSpeedOk && solvedOk && infinityOk &&
    backupOk && tempSpellOk && tokenOk && shareOk

-- 5f. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies & predicates
#guard
  -- (i) `loseKeywords` & `loseAllAbilities` allow off-color blockers again
  let r0 := intEveryColor (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let rAtk := (namedPermanent r0 "Accursed Spirit Test").id
  let rBlk := (namedPermanent r0 "Green Guard Test").id
  let r1 := addToHand r0 intLoseSpell ⟨0⟩
  let loseId := (handCardNamed r1 ⟨0⟩ "Calm Nerves Test").id
  let r2 := Idle.settle (mustApply (proposeTargeted r1 ⟨0⟩ loseId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let rCbt := intAttackIntoBlockers r2 #[rAtk]
  let loseKwOk := !r2.hasIntimidate (r2.object! rAtk) && rCbt.canBlock (rCbt.object! rBlk) (rCbt.object! rAtk)
  let la1 := addToHand r0 intLoseAllSpell ⟨0⟩
  let laId := (handCardNamed la1 ⟨0⟩ "Humble Wave Test").id
  let la2 := Idle.settle (mustApply (proposeTargeted la1 ⟨0⟩ laId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let laCbt := intAttackIntoBlockers la2 #[rAtk]
  let loseAllOk := !la2.hasIntimidate (la2.object! rAtk) && laCbt.canBlock (laCbt.object! rBlk) (laCbt.object! rAtk)
  -- (ii) CR 613.7a timestamps: lose-all THEN grant intimidate → has intimidate; grant THEN lose intimidate → no intimidate
  let tsA := la2.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let tsB := r0.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[rAtk]) (.abilities {} (.loseKeywords #[Keyword.intimidate])) .untilEndOfTurn)
  let timestampsOk := tsA.hasIntimidate (tsA.object! rAtk) && !tsB.hasIntimidate (tsB.object! rAtk)
  -- (iii) CR 101.2 `cantHaveKeywords`: static and one-shot spell forms suppress both printed and
  -- later-timestamped granted intimidate (and the one-shot spell expires at cleanup)
  let ch0 := addPermanent (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) intCantHaveRule ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let chAtk := (namedPermanent ch0 "Accursed Spirit Test").id
  let chBlk := (namedPermanent ch0 "Green Guard Test").id
  let chRegrant := ch0.createEffect
    (.layered (.objects #[chAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let chCbt := intAttackIntoBlockers chRegrant #[chAtk]
  let chSp0 := addToHand (intEveryColor (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨1⟩ 4) intCantHaveSpell ⟨1⟩
  let chSpAtk := (namedPermanent chSp0 "Accursed Spirit Test").id
  let chSpId := (handCardNamed chSp0 ⟨1⟩ "Arcane Fearless Test").id
  let chSp1 := mustApply chSp0 ⟨0⟩ .pass
  let chSp2 := Idle.settle (mustApply (mustApply chSp1 ⟨1⟩ (.cast chSpId)) ⟨1⟩ .pay) 20
  let chSpRegrant := chSp2.createEffect
    (.layered (.objects #[chSpAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let chSpNext := intNextMainOf chSp2 ⟨0⟩
  let cantHaveOk :=
    !ch0.hasIntimidate (ch0.object! chAtk) &&
    !chRegrant.hasIntimidate (chRegrant.object! chAtk) &&
    chCbt.canBlock (chCbt.object! chBlk) (chCbt.object! chAtk) &&
    !chSp2.hasIntimidate (chSp2.object! chSpAtk) &&
    !chSpRegrant.hasIntimidate (chSpRegrant.object! chSpAtk) &&
    chSpNext.hasIntimidate (chSpNext.object! chSpAtk)
  -- (iv) CR 613.8 Layer 6 dependency: earlier "Creatures with intimidate have lifelink"
  -- depends on later "Creatures you control have intimidate"!
  let dp0 := addPermanent intMain intPredicateDepGrant ⟨0⟩ ⟨0⟩
  let dp1 := addPermanent dp0 blkRed ⟨0⟩ ⟨0⟩
  let dpRed := (namedPermanent dp1 "Red Guard Test").id
  let dp2 := addPermanent dp1 intGlobalLord ⟨0⟩ ⟨0⟩
  let depOk :=
    !dp1.hasIntimidate (dp1.object! dpRed) &&
    !dp1.hasLifelink (dp1.object! dpRed) &&
    dp2.hasIntimidate (dp2.object! dpRed) &&
    dp2.hasLifelink (dp2.object! dpRed)
  -- (v) Keyword predicates: lord pump, targeted destroy, "without intimidate can't block", and off-battlefield graveyard query
  let pr0 := addToHand (intEveryColor (addPermanent (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) intPredicateLord ⟨0⟩ ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) intPredicateKill ⟨0⟩
  let prInt := (namedPermanent pr0 "Accursed Spirit Test").id
  let prVan := (namedPermanent pr0 "Red Guard Test").id
  let killId := (handCardNamed pr0 ⟨0⟩ "Slay Intimidator Test").id
  let lordPumpOk :=
    pr0.power (pr0.object! prInt) == 4 && pr0.toughness (pr0.object! prInt) == 3 &&
    pr0.power (pr0.object! prVan) == 2 && pr0.toughness (pr0.object! prVan) == 2
  let prProposed := mustApply pr0 ⟨0⟩ (.cast killId)
  let killTargetOk :=
    isExceptErr (prProposed.apply ⟨0⟩ (.target (.permanent prVan))) &&
    isExceptOk (prProposed.apply ⟨0⟩ (.target (.permanent prInt)))
  let pr2 := Idle.settle (mustApply (mustApply prProposed ⟨0⟩ (.target (.permanent prInt))) ⟨0⟩ .pay) 20
  let gyMatchesOk :=
    (EvalExpr.evalObjects pr2 ({ controller := ⟨0⟩ } : EvalEnv)
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .intimidate))]))).size == 1
  let wo0 := addPermanent (addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) intWithoutPredicate ⟨0⟩ ⟨0⟩) blkRed ⟨1⟩ ⟨1⟩) intRedVampire ⟨1⟩ ⟨1⟩
  let woAtk := ((wo0.permanentsOf ⟨0⟩).find? (·.name == "Red Guard Test")).get!.id
  let woVanBlk := ((wo0.permanentsOf ⟨1⟩).find? (·.name == "Red Guard Test")).get!.id
  let woIntBlk := (namedPermanent wo0 "Heirs of Stromkirk Test").id
  let woCbt := intAttackIntoBlockers wo0 #[woAtk]
  let withoutOk :=
    !woCbt.canBlock (woCbt.object! woVanBlk) (woCbt.object! woAtk) &&
    woCbt.canBlock (woCbt.object! woIntBlk) (woCbt.object! woAtk)
  loseKwOk && loseAllOk && timestampsOk && cantHaveOk && depOk &&
    lordPumpOk && killTargetOk && gyMatchesOk && withoutOk

/-! ### 6. `Game.replayEvents` Determinism -/

#guard
  let g0 := addToHand (intEveryColor (addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) blkArtifactColorless ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) intGrantSpell ⟨0⟩
  let atkId := (namedPermanent g0 "Red Guard Test").id
  let greenId := (namedPermanent g0 "Green Guard Test").id
  let artId := (namedPermanent g0 "Iron Guard Test").id
  let spId := (handCardNamed g0 ⟨0⟩ "Terrifying Surge Test").id
  let g2 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ spId (.permanent atkId)) ⟨0⟩ .pay) 20
  let gBlk := intAttackIntoBlockers g2 #[atkId]
  let gDone := intFinishCombat gBlk #[(artId, atkId)]
  let replayedBlk := g0.replayEvents (gBlk.events.extract g0.events.size gBlk.events.size)
  let replayedDone := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  replayedBlk.hasIntimidate (replayedBlk.object! atkId) == gBlk.hasIntimidate (gBlk.object! atkId) &&
  replayedBlk.canBlock (replayedBlk.object! greenId) (replayedBlk.object! atkId) == false &&
  replayedBlk.canBlock (replayedBlk.object! artId) (replayedBlk.object! atkId) == true &&
  (replayedDone.player ⟨1⟩).life == (gDone.player ⟨1⟩).life &&
  onBattlefield replayedDone "Red Guard Test" == onBattlefield gDone "Red Guard Test" &&
  onBattlefield replayedDone "Iron Guard Test" == onBattlefield gDone "Iron Guard Test"

end Mtg.Engine.Tests.Intimidate
end
