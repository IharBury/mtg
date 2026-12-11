import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
