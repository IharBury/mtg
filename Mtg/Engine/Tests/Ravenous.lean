import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
