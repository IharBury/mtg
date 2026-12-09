import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# `∞` (Infinity, CR 702.186) & Harness (CR 701.64)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
CR 702.186 (`702.186a–b`), CR 701.64 (`701.64a–b`), and official Gatherer
rulings 423, 455, and 671:
- `∞ — [Ability]` parses strictly as a static ability granting `[Ability]` while
  this permanent is harnessed (CR 702.186a–b), never as a printed keyword,
  activated ability, or triggered ability
- Off-battlefield and unharnessed battlefield permanents do not have the ability
  listed after `∞` (CR 702.186b / Ruling 671), while still possessing the `∞`
  static ability itself
- `∞ — [Keyword]` abilities: bare inline keywords, Ward, Equip, and Prowess
- `∞ — [Activated]` abilities: regular activated abilities, activated mana
  abilities with `ManaSolver` integration (CR 605.1a), Equip with cost
  reduction, and Exhaust
- `∞ — [Triggered]` abilities: *The Mind Stone* end-step trigger, cast triggers
  resolving after source removal (CR 113.7a), look-back dies triggers
  (CR 603.10a), state-triggered abilities (CR 603.8), and triggered mana
  abilities (CR 605.1b)
- `∞ — [Static]` abilities: Layer 7c buffs, Layer 6 peer keyword and Chromatic
  Lantern mana grants, Layer 6 `cantHaveKeywords` prohibitions, cost reductions,
  replacement effects, and player rules
- Explicit `"As long as this permanent is harnessed, it has ..."` wording
  canonicalizes to `∞ — [Ability]`, while non-grant harnessed statics remain
  distinct and round-trip cleanly
- CR 701.64a–b: Harness idempotence, persistence across control change, phasing,
  Layer 6 ability removal, and copy effects; CR 613.7a timestamps; reset on
  leaving the battlefield; and non-copiability (Rulings 423, 455)
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def infMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def infNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "infNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def infRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Harness `oid` by activating its index-0 `Harness` ability (or direct effect). -/
private def harnessViaEffect (g : Game) (p : PlayerId) (oid : ObjectId) : Game :=
  g.applyAbilityEffect p { body := .permanent (.setDesignation .this .harnessed true) } #[] (some oid)

/-! ### 1. Parser, Structural CR 702.186a AST & Canonical `ToOracle` Round-Trip -/

private def infKeywordCard : CardDef :=
  fromOracle [
    "Sky Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Sky Stone.",
    "∞ — Flying, lifelink"
  ]

private def infKeywordExplicitCard : CardDef :=
  fromOracle [
    "Sky Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Sky Stone.",
    "As long as Sky Stone is harnessed, it has flying and lifelink."
  ]

private def infWardCard : CardDef :=
  fromOracle [
    "Aegis Stone", "{2}", "Artifact",
    "{1}: Harness Aegis Stone.",
    "∞ — Ward {2}"
  ]

private def infEquipCard : CardDef :=
  fromOracle [
    "Blade Stone", "{2}", "Artifact — Equipment",
    "{1}: Harness Blade Stone.",
    "Equipped creature gets +2/+0.",
    "∞ — Equip {2}"
  ]

private def infProwessCard : CardDef :=
  fromOracle [
    "Spark Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Spark Stone.",
    "∞ — Prowess"
  ]

private def infActivatedDrawCard : CardDef :=
  fromOracle [
    "Tome Stone", "{2}", "Artifact",
    "{1}: Harness Tome Stone.",
    "∞ — {1}: Draw a card."
  ]

private def infActivatedDrawExplicitCard : CardDef :=
  fromOracle [
    "Tome Stone", "{2}", "Artifact",
    "{1}: Harness Tome Stone.",
    "As long as Tome Stone is harnessed, it has \"{1}: Draw a card.\""
  ]

private def infActivatedManaCard : CardDef :=
  fromOracle [
    "Prism Stone", "{2}", "Artifact",
    "{1}: Harness Prism Stone.",
    "∞ — {T}: Add {W}."
  ]

private def infActivatedExhaustCard : CardDef :=
  fromOracle [
    "Surge Stone", "{2}", "Artifact",
    "{1}: Harness Surge Stone.",
    "∞ — Exhaust — {1}: Draw a card."
  ]

private def infActivatedEquipReductionCard : CardDef :=
  fromOracle [
    "Forge Stone", "{2}", "Artifact — Equipment",
    "{1}: Harness Forge Stone.",
    "Equipped creature gets +2/+2.",
    "∞ — Equip {3}. This ability costs {1} less to activate for each Equipment you control."
  ]

private def infTriggeredCastCard : CardDef :=
  fromOracle [
    "Echo Stone", "{2}", "Artifact",
    "{1}: Harness Echo Stone.",
    "∞ — Whenever you cast an instant or sorcery spell, draw a card."
  ]

private def infTriggeredCastExplicitCard : CardDef :=
  fromOracle [
    "Echo Stone", "{2}", "Artifact",
    "{1}: Harness Echo Stone.",
    "As long as Echo Stone is harnessed, it has \"Whenever you cast an instant or sorcery spell, draw a card.\""
  ]

private def infTriggeredDiesCard : CardDef :=
  fromOracle [
    "Legacy Stone", "{2}", "Artifact",
    "{1}: Harness Legacy Stone.",
    "∞ — When Legacy Stone dies, draw two cards."
  ]

private def infStateTriggerCard : CardDef :=
  fromOracle [
    "Fragile Stone", "{2}", "Artifact",
    "{1}: Harness Fragile Stone.",
    "∞ — When you control no creatures, sacrifice Fragile Stone."
  ]

private def infStateCounterCard : CardDef :=
  fromOracle [
    "Charged Stone", "{2}", "Artifact",
    "{1}: Harness Charged Stone.",
    "∞ — When there are two or more charge counters on this artifact, exile it."
  ]

private def infTriggeredManaCard : CardDef :=
  fromOracle [
    "Bloom Stone", "{2}", "Artifact",
    "{1}: Harness Bloom Stone.",
    "∞ — Whenever you tap a land for mana, add an additional {G}."
  ]

private def infStaticLordCard : CardDef :=
  fromOracle [
    "Banner Stone", "{2}", "Artifact",
    "{1}: Harness Banner Stone.",
    "∞ — Creatures you control get +1/+1."
  ]

private def infStaticLordExplicitCard : CardDef :=
  fromOracle [
    "Banner Stone", "{2}", "Artifact",
    "{1}: Harness Banner Stone.",
    "As long as Banner Stone is harnessed, it has \"Creatures you control get +1/+1.\""
  ]

private def infStaticPeerFlyCard : CardDef :=
  fromOracle [
    "Gale Stone", "{2}", "Artifact",
    "{1}: Harness Gale Stone.",
    "∞ — Creatures you control have flying."
  ]

private def infStaticLanternCard : CardDef :=
  fromOracle [
    "Rainbow Stone", "{2}", "Artifact",
    "{1}: Harness Rainbow Stone.",
    "∞ — Lands you control have \"{T}: Add one mana of any color.\""
  ]

private def infStaticCostCard : CardDef :=
  fromOracle [
    "Focus Stone", "{2}", "Artifact",
    "{1}: Harness Focus Stone.",
    "∞ — Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def infStaticReplCard : CardDef :=
  fromOracle [
    "Vitality Stone", "{2}", "Artifact",
    "{1}: Harness Vitality Stone.",
    "∞ — If you would gain life, you gain twice that much life instead."
  ]

private def infStaticPlayerHexproofCard : CardDef :=
  fromOracle [
    "Sanctuary Stone", "{2}", "Artifact",
    "{1}: Harness Sanctuary Stone.",
    "∞ — You have hexproof."
  ]

private def infStaticCantHaveHexproofCard : CardDef :=
  fromOracle [
    "Beacon Stone", "{2}", "Artifact",
    "{1}: Harness Beacon Stone.",
    "∞ — Creatures your opponents control can't have hexproof."
  ]

private def infNonGrantHarnessStaticCard : CardDef :=
  fromOracle [
    "Golem Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Golem Stone.",
    "As long as Golem Stone is harnessed, it gets +2/+2."
  ]

private def infModalActivatedCard : CardDef :=
  fromOracle [
    "Oracle Stone", "{2}", "Artifact",
    "{1}: Harness Oracle Stone.",
    "∞ — {T}: Choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def infQuotedGrantEquipCard : CardDef :=
  fromOracle [
    "Infinity Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — Flying.\"",
    "Equip {1}"
  ]

private def infQuotedCantHaveEquipCard : CardDef :=
  fromOracle [
    "Beacon Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — Creatures your opponents control can't have hexproof.\"",
    "Equip {1}"
  ]

private def infManaSpentPrintedCard : CardDef :=
  fromOracle [
    "Wellspring Stone", "{2}", "Artifact",
    "{1}: Harness Wellspring Stone.",
    "∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card."
  ]

private def infQuotedManaSpentEquipCard : CardDef :=
  fromOracle [
    "Wellspring Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card.\"",
    "Equip {1}"
  ]

private def infQuotedAncestryEquipCard : CardDef :=
  fromOracle [
    "Ancestry Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"∞ — {T}: Add one mana of any color in your commander's color identity. When that mana is spent to cast a creature spell that shares a creature type with your commander, scry 1.\"",
    "Equip {1}"
  ]

private def infModalTriggeredCard : CardDef :=
  fromOracle [
    "Prophet Stone", "{2}", "Artifact",
    "{1}: Harness Prophet Stone.",
    "∞ — At the beginning of your end step, choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def infCompoundHarnessExplicitCard : CardDef :=
  fromOracle [
    "Dual Stone", "{2}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Dual Stone.",
    "As long as Dual Stone is harnessed, it has flying and \"{1}: Draw a card.\""
  ]

-- Structural CR 702.186a checks: `∞ — [Ability]` lives strictly on `staticAbilities`, never on
-- `keywords`, `activatedAbilities`, or `triggeredAbilities`; direct activated/triggered parsers reject `∞ —`.
#guard
  theMindStone.triggeredAbilities.isEmpty &&
    theMindStone.staticAbilities.size == 1 &&
    infRoundtripOk theMindStone &&
    theMindStone.renderFullOracle.contains "∞ — At the beginning of your end step," &&
    infKeywordCard.keywords.isEmpty && infKeywordCard.staticAbilities.size == 1 &&
    infWardCard.keywords.isEmpty && infWardCard.staticAbilities.size == 1 &&
    infEquipCard.keywords.isEmpty && infEquipCard.activatedAbilities.size == 1 &&
    infProwessCard.keywords.isEmpty && infProwessCard.staticAbilities.size == 1 &&
    infActivatedDrawCard.activatedAbilities.size == 1 && infActivatedDrawCard.staticAbilities.size == 1 &&
    infActivatedManaCard.activatedAbilities.size == 1 && infActivatedManaCard.staticAbilities.size == 1 &&
    infActivatedExhaustCard.activatedAbilities.size == 1 && infActivatedExhaustCard.staticAbilities.size == 1 &&
    infActivatedEquipReductionCard.activatedAbilities.size == 1 &&
    infTriggeredCastCard.triggeredAbilities.isEmpty && infTriggeredCastCard.staticAbilities.size == 1 &&
    infTriggeredDiesCard.triggeredAbilities.isEmpty && infTriggeredDiesCard.staticAbilities.size == 1 &&
    infStateTriggerCard.triggeredAbilities.isEmpty && infStateTriggerCard.staticAbilities.size == 1 &&
    infTriggeredManaCard.triggeredAbilities.isEmpty && infTriggeredManaCard.staticAbilities.size == 1 &&
    infStaticLordCard.staticAbilities.size == 1 &&
    infStaticPeerFlyCard.staticAbilities.size == 1 &&
    infStaticLanternCard.staticAbilities.size == 1 &&
    infStaticCostCard.staticAbilities.size == 1 &&
    infStaticReplCard.staticAbilities.size == 1 &&
    infStaticPlayerHexproofCard.staticAbilities.size == 1 &&
    infStaticCantHaveHexproofCard.staticAbilities.size == 1 &&
    infManaSpentPrintedCard.staticAbilities.size == 1 &&
    infManaSpentPrintedCard.activatedAbilities.size == 1 &&
    infManaSpentPrintedCard.triggeredAbilities.isEmpty &&
    (Parser.parseActivatedAbilityComp "∞ — {T}: Draw a card.").isNone &&
    (Parser.parseTriggeredAbilityComp "∞ — At the beginning of your end step, draw a card.").isNone

-- Canonical `ToOracle` round-trip across all `∞ —` forms and explicit CR 702.186b equivalence.
#guard infRoundtripOk infKeywordCard
#guard infRoundtripOk infWardCard
#guard infRoundtripOk infEquipCard
#guard infRoundtripOk infProwessCard
#guard infRoundtripOk infActivatedDrawCard
#guard infRoundtripOk infActivatedManaCard
#guard infRoundtripOk infActivatedExhaustCard
#guard infRoundtripOk infActivatedEquipReductionCard
#guard infRoundtripOk infTriggeredCastCard
#guard infRoundtripOk infTriggeredDiesCard
#guard infRoundtripOk infStateCounterCard
#guard infRoundtripOk infTriggeredManaCard
#guard infRoundtripOk infStaticLordCard
#guard infRoundtripOk infStaticPeerFlyCard
#guard infRoundtripOk infStaticLanternCard
#guard infRoundtripOk infStaticCostCard
#guard infRoundtripOk infStaticReplCard
#guard infRoundtripOk infStaticPlayerHexproofCard
#guard infRoundtripOk infStaticCantHaveHexproofCard
#guard infRoundtripOk infNonGrantHarnessStaticCard
#guard infRoundtripOk infModalActivatedCard
#guard infRoundtripOk infModalTriggeredCard
#guard infRoundtripOk infCompoundHarnessExplicitCard
#guard infRoundtripOk infQuotedGrantEquipCard
#guard infRoundtripOk infQuotedCantHaveEquipCard
#guard infRoundtripOk infManaSpentPrintedCard
#guard infManaSpentPrintedCard.renderFullOracle.contains
  "∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card."
#guard infRoundtripOk infQuotedManaSpentEquipCard
#guard infQuotedManaSpentEquipCard.renderFullOracle.contains
  "Equipped creature has \"∞ — {T}: Add {G}. When that mana is spent to cast a spell, draw a card.\""
#guard infRoundtripOk infQuotedAncestryEquipCard
#guard infKeywordExplicitCard == infKeywordCard
#guard infActivatedDrawExplicitCard == infActivatedDrawCard
#guard infTriggeredCastExplicitCard == infTriggeredCastCard
#guard infStaticLordExplicitCard == infStaticLordCard
#guard infNonGrantHarnessStaticCard.renderFullOracle.contains "As long as this permanent is harnessed, this creature gets +2/+2."

/-! ### 2. CR 702.186b & Ruling 671: No Granted Ability While Unharnessed or Off Battlefield -/

#guard
  let gBf := addPermanent infMain theMindStone ⟨0⟩ ⟨0⟩
  let bfStone := namedPermanent gBf "The Mind Stone"
  let gHand := addToHand infMain theMindStone ⟨0⟩
  let handStone := handCardNamed gHand ⟨0⟩ "The Mind Stone"
  let gGy := addToGraveyard infMain theMindStone ⟨0⟩
  let gyStone := namedGraveyardCard gGy ⟨0⟩ "The Mind Stone"
  let (gEx, exStone) := infMain.allocObject theMindStone ⟨0⟩ .exile none
  let (gStk, stkStone) := infMain.allocObject theMindStone ⟨0⟩ .stack (some ⟨0⟩)
  -- Off-battlefield and unharnessed battlefield Mind Stone does not have its ∞ trigger (Ruling 671).
  let noTrigUnharnessed := (gBf.triggeredAbilities bfStone).isEmpty
  let noTrigOffBf :=
    (gHand.triggeredAbilities handStone).isEmpty &&
    (gGy.triggeredAbilities gyStone).isEmpty &&
    (gEx.triggeredAbilities exStone).isEmpty &&
    (gStk.triggeredAbilities stkStone).isEmpty
  -- Once harnessed on the battlefield, it gains its ∞ trigger.
  let gHar := harnessViaEffect gBf ⟨0⟩ bfStone.id
  let hasTrigHarnessed := (gHar.triggeredAbilities (gHar.object! bfStone.id)).size == 1
  -- Same check for keyword/activated ∞ cards off the battlefield, plus `noAbilities` = false (it has the ∞ static!).
  let gKwHand := addToHand infMain infKeywordCard ⟨0⟩
  let kwHand := handCardNamed gKwHand ⟨0⟩ "Sky Stone"
  let gKwBf := addPermanent infMain infKeywordCard ⟨0⟩ ⟨0⟩
  let kwBf := namedPermanent gKwBf "Sky Stone"
  let kwOffBfAndNoAb :=
    !gKwHand.hasFlying kwHand && !gKwBf.hasFlying kwBf && !gKwBf.objectHasNoAbilities kwBf
  noTrigUnharnessed && noTrigOffBf && hasTrigHarnessed && kwOffBfAndNoAb

/-! ### 3. CR 702.186b: `∞ — [Keyword]` Abilities (Flying/Lifelink, Ward, Equip, Prowess) -/

#guard
  -- (a) Flying & lifelink (checked in real combat declaration!)
  let g0 := addPermanent (addPermanent infMain infKeywordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let sid := (namedPermanent g0 "Sky Stone").id
  let bid := (namedPermanent g0 "Grizzly Bears").id
  let gAtkU := mustApply (skipToPending g0 .declareAttackers 20) ⟨0⟩ (.declareAttackers #[sid])
  let unharNoKw := !g0.hasFlying (g0.object! sid) && !g0.hasLifelink (g0.object! sid) &&
    gAtkU.canBlock (gAtkU.object! bid) (gAtkU.object! sid)
  let gH := harnessViaEffect g0 ⟨0⟩ sid
  let gAtkH := mustApply (skipToPending gH .declareAttackers 20) ⟨0⟩ (.declareAttackers #[sid])
  let harHasKw := gH.hasFlying (gH.object! sid) && gH.hasLifelink (gH.object! sid) &&
    !gAtkH.canBlock (gAtkH.object! bid) (gAtkH.object! sid)
  -- (b) Ward {2}
  let gW0 := addPermanent infMain infWardCard ⟨0⟩ ⟨0⟩
  let wid := (namedPermanent gW0 "Aegis Stone").id
  let unharNoWard := (gW0.wardCostsOn (gW0.object! wid)).isEmpty
  let gWH := harnessViaEffect gW0 ⟨0⟩ wid
  let harHasWard := (gWH.wardCostsOn (gWH.object! wid)).size == 1
  -- (c) Equip {2}
  let gE0 := withWhiteMana (addPermanent (addPermanent infMain infEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let eid := (namedPermanent gE0 "Blade Stone").id
  let eBear := (namedPermanent gE0 "Grizzly Bears").id
  let unharNoEquip := (gE0.activatedAbilitiesOf (gE0.object! eid)).size == 1
  let gEH := harnessViaEffect gE0 ⟨0⟩ eid
  let harHasEquip := (gEH.activatedAbilitiesOf (gEH.object! eid)).size == 2
  let gEq := mustApply (mustApply gEH ⟨0⟩ (.activate eid 1)) ⟨0⟩ (.target (.permanent eBear))
  let gEq := Idle.settle (mustApply gEq ⟨0⟩ .pay) 20
  let equippedAfterHarness := (gEq.object! eid).attachedTo == some eBear &&
    gEq.power (gEq.object! eBear) == 4
  -- (d) Prowess
  let ping := fromOracle ["Tiny Spark", "{U}", "Instant", "You gain 1 life."]
  let gP0 := addToHand (withBlueMana (addPermanent infMain infProwessCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) ping ⟨0⟩
  let pid := (namedPermanent gP0 "Spark Stone").id
  let gPU := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.cast (handCardNamed gP0 ⟨0⟩ "Tiny Spark").id)) ⟨0⟩ .pay) 20
  let unharNoProwess := gPU.power (gPU.object! pid) == 2
  let gPH := harnessViaEffect gP0 ⟨0⟩ pid
  let gPH := Idle.settle (mustApply (mustApply gPH ⟨0⟩ (.cast (handCardNamed gPH ⟨0⟩ "Tiny Spark").id)) ⟨0⟩ .pay) 20
  let harProwessPumps := gPH.power (gPH.object! pid) == 3 && gPH.toughness (gPH.object! pid) == 3
  unharNoKw && harHasKw && unharNoWard && harHasWard &&
    unharNoEquip && harHasEquip && equippedAfterHarness &&
    unharNoProwess && harProwessPumps

/-! ### 4. CR 702.186b: `∞ — [Activated]` Abilities (Regular, Mana + `ManaSolver`, Exhaust) -/

#guard
  -- (a) Regular activated ability `{1}: Draw a card.`
  let g0 := withWhiteMana (addPermanent infMain infActivatedDrawCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let tid := (namedPermanent g0 "Tome Stone").id
  let unharNoAct := (g0.activatedAbilitiesOf (g0.object! tid)).size == 1 &&
    !(g0.applyAction ⟨0⟩ (.activate tid 1)).isOk
  -- Activate index 0 (`{1}: Harness Tome Stone.`) through normal gameplay!
  let gH := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tid 0)) ⟨0⟩ .pay) 20
  let handBefore := (gH.player ⟨0⟩).hand.size
  let gDraw := Idle.settle (mustApply (mustApply gH ⟨0⟩ (.activate tid 1)) ⟨0⟩ .pay) 20
  let harActDrew := (gH.object! tid).status.harnessed &&
    (gH.activatedAbilitiesOf (gH.object! tid)).size == 2 &&
    (gDraw.player ⟨0⟩).hand.size == handBefore + 1
  -- (b) Activated mana ability (`∞ — {T}: Add {W}.`) + `ManaSolver`
  let whiteSpell := fromOracle ["White Gleam", "{W}", "Instant", "You gain 1 life."]
  let gM0 := addToHand (addPermanent infMain infActivatedManaCard ⟨0⟩ ⟨0⟩) whiteSpell ⟨0⟩
  let mid := (namedPermanent gM0 "Prism Stone").id
  let spId := (handCardNamed gM0 ⟨0⟩ "White Gleam").id
  let sp0 := gM0.object! spId
  let unharNoMana := (gM0.manaAbilityDefs (gM0.object! mid)).isEmpty &&
    !gM0.canPaySpellCostFromSources ⟨0⟩ sp0 (gM0.playManaCost sp0 sp0.printed)
  let gMH := harnessViaEffect gM0 ⟨0⟩ mid
  let spH := gMH.object! spId
  let harSolverReady := gMH.canPaySpellCostFromSources ⟨0⟩ spH (gMH.playManaCost spH spH.printed)
  let gMTap := mustApply gMH ⟨0⟩ (.activateManaAbility mid 0 #[.colored .white])
  let harManaStackless := gMTap.stack.isEmpty && (gMTap.player ⟨0⟩).manaPool.white == 1
  let lifeBefore := (gMTap.player ⟨0⟩).life
  let gMCast := Idle.settle (mustApply (mustApply gMTap ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let harCastOk := (gMCast.player ⟨0⟩).life == lifeBefore + 1 && (gMCast.object! mid).status.tapped
  -- (c) `∞ — Exhaust — {1}: Draw a card.`
  let gX0 := withWhiteMana (addPermanent infMain infActivatedExhaustCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let xid := (namedPermanent gX0 "Surge Stone").id
  let unharNoExh := !(gX0.applyAction ⟨0⟩ (.activate xid 1)).isOk
  let gXH := harnessViaEffect gX0 ⟨0⟩ xid
  let xHand0 := (gXH.player ⟨0⟩).hand.size
  let gX1 := Idle.settle (mustApply (mustApply gXH ⟨0⟩ (.activate xid 1)) ⟨0⟩ .pay) 20
  let exhOnceOk := (gX1.player ⟨0⟩).hand.size == xHand0 + 1
  let exhTwiceBlocked := !(gX1.applyAction ⟨0⟩ (.activate xid 1)).isOk
  unharNoAct && harActDrew && unharNoMana && harSolverReady && harManaStackless && harCastOk &&
    unharNoExh && exhOnceOk && exhTwiceBlocked

/-! ### 5. CR 702.186b: `∞ — [Triggered]` Abilities (Mind Stone, Destroy-in-Response, LKI Dies, State, Mana) -/

#guard
  let ping := fromOracle ["Quick Note", "{U}", "Instant", "You gain 1 life."]
  let shatter := fromOracle ["Shatter Test", "{R}", "Instant", "Destroy target artifact."]
  let doom := fromOracle ["Doom Test", "{B}", "Instant", "Destroy target creature."]
  -- (a) The Mind Stone end-step trigger via real `{5}{W}, {T}: Harness The Mind Stone.` activation
  let gMS0 := withWhiteMana (addPermanent (addPermanent infMain theMindStone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let msId := (namedPermanent gMS0 "The Mind Stone").id
  let gMSEndU := skipTo gMS0 .end 40
  let msUnharNoTrig := gMSEndU.stack.isEmpty && gMSEndU.pending == .none
  let gMSHar := Idle.settle (mustApply (mustApply gMS0 ⟨0⟩ (.activate msId 1)) ⟨0⟩ .pay) 20
  let gMSEndH := skipTo gMSHar .end 40
  let msHarPrompted := (gMSHar.object! msId).status.harnessed && gMSEndH.stack.size == 1 &&
    (Idle.settle gMSEndH 20).log.any (fun s => mentions s "exiled, then returned")
  -- (b) Cast trigger + destroying harnessed permanent in response still resolves (CR 113.7a)
  let gC0 := addToHand (withBlueMana (addPermanent infMain infTriggeredCastCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) ping ⟨0⟩
  let cid := (namedPermanent gC0 "Echo Stone").id
  let gCU := mustApply (mustApply gC0 ⟨0⟩ (.cast (handCardNamed gC0 ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let castUnharNoTrig := gCU.stack.size == 1
  let gCH := addToHand (withRedMana (harnessViaEffect gC0 ⟨0⟩ cid) ⟨1⟩ 2) shatter ⟨1⟩
  let cHand0 := (gCH.player ⟨0⟩).hand.size
  let gCHCast := mustApply (mustApply gCH ⟨0⟩ (.cast (handCardNamed gCH ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let castHarTrigOnStack := gCHCast.stack.size == 2
  let gCHPass := mustApply gCHCast ⟨0⟩ .pass
  let gCHResp := proposeTargeted gCHPass ⟨1⟩ (handCardNamed gCHPass ⟨1⟩ "Shatter Test").id (.permanent cid)
  let gCHResp := Idle.settle (mustApply gCHResp ⟨1⟩ .pay) 20
  let castStillResolved := !onBattlefield gCHResp "Echo Stone" &&
    (gCHResp.player ⟨0⟩).hand.size == cHand0 - 1 + 1
  -- (c) CR 603.10a look-back dies trigger: unharnessed dies -> no draw; harnessed dies -> draws 2!
  let gDU := addToHand (withRedMana (addPermanent infMain infTriggeredDiesCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) shatter ⟨0⟩
  let duId := (namedPermanent gDU "Legacy Stone").id
  let duHand := (gDU.player ⟨0⟩).hand.size
  let gDU := Idle.settle (mustApply (proposeTargeted gDU ⟨0⟩ (handCardNamed gDU ⟨0⟩ "Shatter Test").id (.permanent duId)) ⟨0⟩ .pay) 20
  let diesUnharNoDraw := !onBattlefield gDU "Legacy Stone" && (gDU.player ⟨0⟩).hand.size == duHand - 1
  let gDH := addToHand (withRedMana (addPermanent infMain infTriggeredDiesCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) shatter ⟨0⟩
  let dhId := (namedPermanent gDH "Legacy Stone").id
  let gDH := harnessViaEffect gDH ⟨0⟩ dhId
  let dhHand := (gDH.player ⟨0⟩).hand.size
  let gDH := Idle.settle (mustApply (proposeTargeted gDH ⟨0⟩ (handCardNamed gDH ⟨0⟩ "Shatter Test").id (.permanent dhId)) ⟨0⟩ .pay) 20
  let diesHarDrewTwo := !onBattlefield gDH "Legacy Stone" && (gDH.player ⟨0⟩).hand.size == dhHand - 1 + 2
  -- (d) CR 603.8 state trigger: unharnessed w/ no creatures stays; harnessed w/ no creatures sacrifices itself!
  let gStU := Idle.settle (addPermanent infMain infStateTriggerCard ⟨0⟩ ⟨0⟩) 10
  let stUnharStays := onBattlefield gStU "Fragile Stone"
  let gStH := addPermanent (addPermanent infMain infStateTriggerCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gStH := harnessViaEffect gStH ⟨0⟩ (namedPermanent gStH "Fragile Stone").id
  let gStH := addToHand (withBlackMana gStH ⟨0⟩ 2) doom ⟨0⟩
  let stStaysWithBear := onBattlefield gStH "Fragile Stone"
  let gStH := Idle.settle (mustApply (proposeTargeted gStH ⟨0⟩ (handCardNamed gStH ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gStH "Grizzly Bears").id)) ⟨0⟩ .pay) 20
  let stFiresNoCreatures := !onBattlefield gStH "Fragile Stone"
  -- (e) CR 605.1b triggered mana ability + `ManaSolver`
  let twoGreen := fromOracle ["Double Leaf", "{G}{G}", "Instant", "You gain 2 life."]
  let gTM0 := addToHand (addForests (addPermanent infMain infTriggeredManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) twoGreen ⟨0⟩
  let fid := (namedPermanent gTM0 "Forest").id
  let bsid := (namedPermanent gTM0 "Bloom Stone").id
  let spId := (handCardNamed gTM0 ⟨0⟩ "Double Leaf").id
  let gTMU := mustApply gTM0 ⟨0⟩ (.tapForMana fid (.colored .green))
  let tmUnharOneG := gTMU.stack.isEmpty && (gTMU.player ⟨0⟩).manaPool.green == 1 &&
    !gTM0.canPaySpellCostFromSources ⟨0⟩ (gTM0.object! spId) (gTM0.playManaCost (gTM0.object! spId) (gTM0.object! spId).printed)
  let gTMH := harnessViaEffect gTM0 ⟨0⟩ bsid
  let tmHarSolverOk := gTMH.canPaySpellCostFromSources ⟨0⟩ (gTMH.object! spId)
    (gTMH.playManaCost (gTMH.object! spId) (gTMH.object! spId).printed)
  let gTMHTap := mustApply gTMH ⟨0⟩ (.tapForMana fid (.colored .green))
  let tmHarTwoG := gTMHTap.stack.isEmpty && (gTMHTap.player ⟨0⟩).manaPool.green == 2
  msUnharNoTrig && msHarPrompted && castUnharNoTrig && castHarTrigOnStack && castStillResolved &&
    diesUnharNoDraw && diesHarDrewTwo && stUnharStays && stStaysWithBear && stFiresNoCreatures &&
    tmUnharOneG && tmHarSolverOk && tmHarTwoG

/-! ### 6. CR 702.186b: `∞ — [Static]` Abilities (Layers 6/7, Cost Mod, Replacement, Player & Game Rules) -/

#guard
  -- (a) Layer 7c buff (`∞ — Creatures you control get +1/+1.`)
  let gL0 := addPermanent (addPermanent infMain infStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let lBear := (namedPermanent gL0 "Grizzly Bears").id
  let lUnhar := gL0.power (gL0.object! lBear) == 2 && gL0.toughness (gL0.object! lBear) == 2
  let gLH := harnessViaEffect gL0 ⟨0⟩ (namedPermanent gL0 "Banner Stone").id
  let lHar := gLH.power (gLH.object! lBear) == 3 && gLH.toughness (gLH.object! lBear) == 3
  -- (b) Layer 6 peer keyword grant (`∞ — Creatures you control have flying.`)
  let gF0 := addPermanent (addPermanent infMain infStaticPeerFlyCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fBear := (namedPermanent gF0 "Grizzly Bears").id
  let fUnhar := !gF0.hasFlying (gF0.object! fBear)
  let gFH := harnessViaEffect gF0 ⟨0⟩ (namedPermanent gF0 "Gale Stone").id
  let fHar := gFH.hasFlying (gFH.object! fBear)
  -- (c) Layer 6 peer Chromatic Lantern (`∞ — Lands you control have "{T}: Add one mana of any color."`)
  let gLan0 := addForests (addPermanent infMain infStaticLanternCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let lanF := (namedPermanent gLan0 "Forest").id
  let lanUnhar := !gLan0.landHasLanternGrant (gLan0.object! lanF) &&
    !(gLan0.manaAbilitiesOf (gLan0.object! lanF)).contains (.colored .blue)
  let gLanH := harnessViaEffect gLan0 ⟨0⟩ (namedPermanent gLan0 "Rainbow Stone").id
  let lanHar := gLanH.landHasLanternGrant (gLanH.object! lanF) &&
    (gLanH.manaAbilitiesOf (gLanH.object! lanF)).contains (.colored .blue)
  -- (d) Cost reduction (`∞ — Instant and sorcery spells you cast cost {1} less to cast.`)
  let redSpell := fromOracle ["Arcane Spark", "{1}{R}", "Instant", "You gain 1 life."]
  let gCost0 := addToHand (withRedMana (addPermanent infMain infStaticCostCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) redSpell ⟨0⟩
  let cSpId := (handCardNamed gCost0 ⟨0⟩ "Arcane Spark").id
  let costUnhar := !gCost0.canPaySpellCostFromSources ⟨0⟩ (gCost0.object! cSpId)
    (gCost0.playManaCost (gCost0.object! cSpId) (gCost0.object! cSpId).printed)
  let gCostH := harnessViaEffect gCost0 ⟨0⟩ (namedPermanent gCost0 "Focus Stone").id
  let costHar := gCostH.canPaySpellCostFromSources ⟨0⟩ (gCostH.object! cSpId)
    (gCostH.playManaCost (gCostH.object! cSpId) (gCostH.object! cSpId).printed)
  -- (e) Replacement effect (`∞ — If you would gain life, you gain twice that much life instead.`)
  let heal := fromOracle ["Heal Test", "{W}", "Instant", "You gain 2 life."]
  let gR0 := addToHand (withWhiteMana (addPermanent infMain infStaticReplCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) heal ⟨0⟩
  let rLife0 := (gR0.player ⟨0⟩).life
  let gRU := Idle.settle (mustApply (mustApply gR0 ⟨0⟩ (.cast (handCardNamed gR0 ⟨0⟩ "Heal Test").id)) ⟨0⟩ .pay) 20
  let replUnhar := (gRU.player ⟨0⟩).life == rLife0 + 2
  let gRH := harnessViaEffect gR0 ⟨0⟩ (namedPermanent gR0 "Vitality Stone").id
  let gRH := Idle.settle (mustApply (mustApply gRH ⟨0⟩ (.cast (handCardNamed gRH ⟨0⟩ "Heal Test").id)) ⟨0⟩ .pay) 20
  let replHar := (gRH.player ⟨0⟩).life == rLife0 + 4
  -- (f) Player rule (`∞ — You have hexproof.`)
  let gP0 := addPermanent infMain infStaticPlayerHexproofCard ⟨0⟩ ⟨0⟩
  let pUnhar := !gP0.playerHasHexproof ⟨0⟩
  let gPH := harnessViaEffect gP0 ⟨0⟩ (namedPermanent gP0 "Sanctuary Stone").id
  let pHar := gPH.playerHasHexproof ⟨0⟩
  -- (g) Layer 6 keyword prohibition (`∞ — Creatures your opponents control can't have hexproof.`)
  let hexBear := fromOracle ["Slippery Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gH0 := addPermanent (addPermanent infMain infStaticCantHaveHexproofCard ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩
  let hBear := (namedPermanent gH0 "Slippery Bear").id
  let hexUnhar := gH0.hasHexproof (gH0.object! hBear)
  let gHH := harnessViaEffect gH0 ⟨0⟩ (namedPermanent gH0 "Beacon Stone").id
  let hexHar := !gHH.hasHexproof (gHH.object! hBear)
  lUnhar && lHar && fUnhar && fHar && lanUnhar && lanHar &&
    costUnhar && costHar && replUnhar && replHar && pUnhar && pHar && hexUnhar && hexHar

/-! ### 7. CR 701.64a–b & CR 613.7–8: Idempotence, Persistence, Timestamps, Reset & Non-Copiability -/

#guard
  -- (a) CR 701.64a idempotence: harnessing an already-harnessed permanent emits no second designation event.
  let g0 := addPermanent infMain infActivatedManaCard ⟨0⟩ ⟨0⟩
  let mid := (namedPermanent g0 "Prism Stone").id
  let countHarnessEvents (g : Game) : Nat :=
    (g.events.filter fun ev =>
      match ev.change with
      | .rules (.permanent (.designation eo .harnessed true)) => eo.id == some mid
      | _ => false).size
  let gH1 := harnessViaEffect g0 ⟨0⟩ mid
  let gH2 := harnessViaEffect gH1 ⟨0⟩ mid
  let idempotentOk := (gH1.object! mid).status.harnessed &&
    (gH2.object! mid).status.harnessed &&
    countHarnessEvents gH1 == 1 &&
    countHarnessEvents gH2 == 1 &&
    (gH2.log.filter (fun s => mentions s "is harnessed")).size == 1
  -- (b) Control change (CR 701.64b): opponent steals harnessed Stone -> stays harnessed, opponent can tap it for {W}!
  let gStolen := gH1.createEffect (.layered (.objects #[mid]) (.control ⟨1⟩) .indefinite)
  let staysHarOnSteal := (gStolen.object! mid).status.harnessed &&
    gStolen.controllerOf (gStolen.object! mid) == some ⟨1⟩
  let gP1Turn := infNextMainOf gStolen ⟨1⟩
  let gP1Tap := mustApply gP1Turn ⟨1⟩ (.activateManaAbility mid 0 #[.colored .white])
  let newCtrlActivates := (gP1Tap.player ⟨1⟩).manaPool.white == 1
  -- (c) Phasing (CR 701.64b / 702.26d): phased-out harnessed Stone stays harnessed, pauses buff, resumes on phase-in!
  let gPh0 := addPermanent (addPermanent infMain infStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let phStone := (namedPermanent gPh0 "Banner Stone").id
  let phBear := (namedPermanent gPh0 "Grizzly Bears").id
  let gPhH := harnessViaEffect gPh0 ⟨0⟩ phStone
  let gPhOut := gPhH.phaseOut (gPhH.object! phStone)
  let phasedOutOk := (gPhOut.object! phStone).status.phasedOut &&
    (gPhOut.object! phStone).status.harnessed &&
    gPhOut.power (gPhOut.object! phBear) == 2
  let gPhIn := infNextMainOf gPhOut ⟨0⟩
  let phasedInOk := !(gPhIn.object! phStone).status.phasedOut &&
    (gPhIn.object! phStone).status.harnessed &&
    gPhIn.power (gPhIn.object! phBear) == 3
  -- (d) Layer 6 `loseAllAbilities` (CR 613.8 / 701.64b): harnessed designation survives ability loss,
  -- ∞ ability disappears while abilities are lost, and resumes when ability loss ends.
  let gLost := gH1.createEffect (.layered (.objects #[mid]) (.abilities {} .all) .untilEndOfTurn)
  let harSurvivesLoseAll := (gLost.object! mid).status.harnessed &&
    (gLost.manaAbilityDefs (gLost.object! mid)).isEmpty
  let gRec := infNextMainOf gLost ⟨0⟩
  let harResumesAfterLoseAll := (gRec.object! mid).status.harnessed &&
    !(gRec.manaAbilityDefs (gRec.object! mid)).isEmpty
  -- (e) CR 613.7a timestamps: Artifact with `∞ — Creatures you control have flying.` uses its entry timestamp,
  -- NOT the harness timestamp, relative to `Creatures lose all abilities`!
  let dressDownTest := fromOracle ["Humility Blanket", "{1}{U}", "Enchantment", "Creatures lose all abilities."]
  let gTsA := addPermanent (addPermanent (addPermanent infMain infStaticPeerFlyCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) dressDownTest ⟨1⟩ ⟨1⟩
  let gTsA := harnessViaEffect gTsA ⟨0⟩ (namedPermanent gTsA "Gale Stone").id
  let tsStoneBeforeBlanketNoFly := !gTsA.hasFlying (namedPermanent gTsA "Grizzly Bears")
  let gTsB := addPermanent (addPermanent (addPermanent infMain dressDownTest ⟨1⟩ ⟨1⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) infStaticPeerFlyCard ⟨0⟩ ⟨0⟩
  let gTsB := harnessViaEffect gTsB ⟨0⟩ (namedPermanent gTsB "Gale Stone").id
  let tsStoneAfterBlanketHasFly := gTsB.hasFlying (namedPermanent gTsB "Grizzly Bears")
  -- (f) Leaving the battlefield resets harnessed (CR 701.64b / 400.7)
  let (gEx, exId) := gH1.move mid .exile none
  let (gRet, retId) := gEx.putOntoBattlefield exId ⟨0⟩
  let resetOnBlink := !(gRet.object! retId).status.harnessed &&
    (gRet.manaAbilityDefs (gRet.object! retId)).isEmpty
  -- (g) Non-copiability (CR 701.64b / Ruling 455):
  --   1. Another permanent copying a harnessed Stone is NOT harnessed and lacks its ∞ ability.
  --   2. A harnessed Stone temporarily copying Grizzly Bears stays harnessed (without ∞ while copying)
  --      and regains its ∞ ability when the copy effect ends.
  --   3. A harnessed Stone becoming a copy of a different Infinity card stays harnessed and immediately
  --      gains the copied card's ∞ ability!
  let gCp0 := addPermanent gH1 grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gCp0 "Grizzly Bears").id
  let gCp1 := gCp0.createEffect (.copy bearId infActivatedManaCard)
  let copyNotHarnessed := !(gCp1.object! bearId).status.harnessed &&
    (gCp1.manaAbilityDefs (gCp1.object! bearId)).isEmpty
  let gCpTemp := gH1.createEffect (.layered (.objects #[mid]) (.copy grizzlyBears) .untilEndOfTurn)
  let tempCopyStillHarNoMana := (gCpTemp.object! mid).status.harnessed &&
    (gCpTemp.manaAbilityDefs (gCpTemp.object! mid)).isEmpty
  let gCpEnded := infNextMainOf gCpTemp ⟨0⟩
  let afterTempCopyRegainsMana := (gCpEnded.object! mid).status.harnessed &&
    !(gCpEnded.manaAbilityDefs (gCpEnded.object! mid)).isEmpty
  let gCpOther := gH1.createEffect (.copy mid infKeywordCard)
  let harCopyGainsOtherInf := (gCpOther.object! mid).status.harnessed &&
    gCpOther.hasFlying (gCpOther.object! mid)
  -- (h) Quoted `∞ —` granted by an Equipment to another permanent: applies only when the equipped creature is harnessed!
  let gQ0 := withWhiteMana (addPermanent (addPermanent infMain infQuotedGrantEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let qEqId := (namedPermanent gQ0 "Infinity Harness").id
  let qBearId := (namedPermanent gQ0 "Grizzly Bears").id
  let gQEq := Idle.settle (mustApply (mustApply (mustApply gQ0 ⟨0⟩ (.activate qEqId 0)) ⟨0⟩ (.target (.permanent qBearId))) ⟨0⟩ .pay) 20
  let quotedUnharNoFly := !gQEq.hasFlying (gQEq.object! qBearId)
  let gQHar := harnessViaEffect gQEq ⟨0⟩ qBearId
  let quotedHarHasFly := gQHar.hasFlying (gQHar.object! qBearId)
  -- (i) Quoted `∞ —` `cantHaveKeywords` granted by Equipment onto a vanilla creature (empty printed statics)
  let hexBear := fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gQC0 := withWhiteMana (addPermanent (addPermanent (addPermanent infMain infQuotedCantHaveEquipCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let qcEqId := (namedPermanent gQC0 "Beacon Harness").id
  let qcBearId := (namedPermanent gQC0 "Grizzly Bears").id
  let qcHexId := (namedPermanent gQC0 "Hex Bear").id
  let gQCEq := Idle.settle (mustApply (mustApply (mustApply gQC0 ⟨0⟩ (.activate qcEqId 0)) ⟨0⟩ (.target (.permanent qcBearId))) ⟨0⟩ .pay) 20
  let quotedCantHaveUnhar := gQCEq.hasHexproof (gQCEq.object! qcHexId)
  let gQCHar := harnessViaEffect gQCEq ⟨0⟩ qcBearId
  let quotedCantHaveHar := !gQCHar.hasHexproof (gQCHar.object! qcHexId)
  -- (j) Quoted `∞ —` linked mana ability + `"When that mana is spent ..."` trigger preserves BOTH abilities
  -- via `qp.parseStatic` (`·[0]?`) and fires the draw trigger when that mana is spent!
  let sproutSpell := fromOracle ["Sprout Pulse", "{G}", "Sorcery", "You gain 1 life."]
  let gQM0 := infNextMainOf (addPermanent (addPermanent infMain infQuotedManaSpentEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gQM0 := withWhiteMana (emptyHand gQM0 ⟨0⟩) ⟨0⟩ 1
  let qmEqId := (namedPermanent gQM0 "Wellspring Harness").id
  let qmBearId := (namedPermanent gQM0 "Grizzly Bears").id
  let gQMEq := Idle.settle (mustApply (mustApply (mustApply gQM0 ⟨0⟩ (.activate qmEqId 0)) ⟨0⟩ (.target (.permanent qmBearId))) ⟨0⟩ .pay) 20
  let quotedManaSpentUnhar :=
    (gQMEq.manaAbilityDefs (gQMEq.object! qmBearId)).isEmpty &&
      (gQMEq.triggeredAbilities (gQMEq.object! qmBearId)).isEmpty
  let gQMHar := harnessViaEffect gQMEq ⟨0⟩ qmBearId
  let quotedManaSpentHarHasBoth :=
    (gQMHar.manaAbilityDefs (gQMHar.object! qmBearId)).size == 1 &&
      (gQMHar.triggeredAbilities (gQMHar.object! qmBearId)).size == 1
  let gQMCast0 := addToHand gQMHar sproutSpell ⟨0⟩
  let sproutId := (handCardNamed gQMCast0 ⟨0⟩ "Sprout Pulse").id
  let lifeBefore := (gQMCast0.player ⟨0⟩).life
  let gQMTapped := mustApply gQMCast0 ⟨0⟩ (.activateManaAbility qmBearId 0 #[.colored .green])
  let gQMCast := Idle.settle (mustApply (mustApply gQMTapped ⟨0⟩ (.cast sproutId)) ⟨0⟩ .pay) 40
  let quotedManaSpentTriggered :=
    (gQMCast.player ⟨0⟩).life == lifeBefore + 1 &&
      (gQMCast.player ⟨0⟩).hand.size == 1
  -- (k) Quoted `∞ —` Path of Ancestry mana + scry trigger preserves `isManaSpentCastScry` when harnessed
  let gQA0 := withWhiteMana (addPermanent (addPermanent infMain infQuotedAncestryEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let qaEqId := (namedPermanent gQA0 "Ancestry Harness").id
  let qaBearId := (namedPermanent gQA0 "Grizzly Bears").id
  let gQAEq := Idle.settle (mustApply (mustApply (mustApply gQA0 ⟨0⟩ (.activate qaEqId 0)) ⟨0⟩ (.target (.permanent qaBearId))) ⟨0⟩ .pay) 20
  let gQAHar := harnessViaEffect gQAEq ⟨0⟩ qaBearId
  let quotedAncestryPreserved :=
    (gQAEq.triggeredAbilities (gQAEq.object! qaBearId)).isEmpty &&
      (gQAHar.manaAbilityDefs (gQAHar.object! qaBearId)).size == 1 &&
      (gQAHar.triggeredAbilities (gQAHar.object! qaBearId)).any (·.isManaSpentCastScry)
  idempotentOk && staysHarOnSteal && newCtrlActivates &&
    phasedOutOk && phasedInOk && harSurvivesLoseAll && harResumesAfterLoseAll &&
    tsStoneBeforeBlanketNoFly && tsStoneAfterBlanketHasFly &&
    resetOnBlink && copyNotHarnessed && tempCopyStillHarNoMana &&
    afterTempCopyRegainsMana && harCopyGainsOtherInf &&
    quotedUnharNoFly && quotedHarHasFly &&
    quotedCantHaveUnhar && quotedCantHaveHar &&
    quotedManaSpentUnhar && quotedManaSpentHarHasBoth &&
    quotedManaSpentTriggered && quotedAncestryPreserved

end Mtg.Engine.Tests
