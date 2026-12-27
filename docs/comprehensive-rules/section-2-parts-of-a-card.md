# Comprehensive Rules Support — Section 2: Parts of a Card (CR 200–213)

Rule-by-rule support audit for **Section 2: Parts of a Card** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 200. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **200.1–200.3** | Parts of a card and printed characteristics | **Supported** | `CardDef` models all rules-relevant printed card parts (name, mana cost, color indicator, type line, rules text/abilities, P/T, loyalty, defense, hand/life modifiers, back faces, sub-faces); cosmetic parts (CR 203, 206, 207.3, 213) are intentionally omitted. | [`CardDef`](../../Mtg/Engine/Card/CardDef.lean), [`SubFace`](../../Mtg/Engine/Card/CardDef.lean), [`splitCardFrame`](../../Mtg/Engine/Card/Parser/FrameSplit.lean) |

---

## 201. Name

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **201.1** | Printed card name | **Supported** | Stored on `CardDef.name` / `SubFace.name` and evaluated through Layer 1 copy and face-down masking (`Game.name`). | [`CardDef`](../../Mtg/Engine/Card/CardDef.lean), [`Game.name`](../../Mtg/Engine/Game/Layers/Layer13.lean) |
| **201.2** (201.2a–c) | English name identity; nameless face-down objects never share a name | **Partial** | **201.2a Supported** in expression and target-constraint checks (`evalSharesWith`, `.allShare .name`, `.distinctNames`). **Edge gap**: `legendGroupsForPlayer` in `StateBasedActions.lean` groups legendary permanents by `g.name o` without skipping `""`, so two face-down nameless permanents made legendary by Layer 4 would erroneously collide. | [`Game.isFaceDownMasked`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`EvalExpr.evalSharesWith`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`Game.satisfiesPreparedConstraintWith`](../../Mtg/Engine/Game/Targeting.lean), [`Game.legendRuleGroups`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **201.3** (201.3a–c) | Interchangeable names (*Universes Within* / flavor equivalences) | **Not supported** | No interchangeable-name equivalence table exists in `CardDef` or `countNames`; name equality is exact string equality. | [`countNames`](../../Mtg/Engine/Deck.lean) |
| **201.4** (201.4a–g) | Choosing a card name | **Partial** | `Action.chooseName`, `Status.chosenName`, `CardDef.choosableNames` (covering front face, `otherFace`, Adventure, and Prepare faces), `Game.knownCardFaces`, `Game.isNonlandCardName`, and `.asEntersChooseCardName` handle card-name choices (including sideboard faces per 201.4f and land-only filters). **Gap**: validation checks `knownCardFaces` (cards present in the game and sideboards) rather than the full Oracle card universe, and split/Room halves are unmodeled. | [`CardDef.choosableNames`](../../Mtg/Engine/Card/CardDef.lean), [`Game.knownCardFaces`](../../Mtg/Engine/Game/Casting.lean), [`Game.isNonlandCardName`](../../Mtg/Engine/Game/Casting.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`ResolutionChoices/Option.lean`](../../Mtg/Engine/Game/ResolutionChoices/Option.lean) |
| **201.5** (201.5a–c) | Self-references by name (and shortened legendary aliases) | **Supported** | Stage-2 lexing normalizes full card names and shortened legendary aliases outside quotes to self-references (`ObjectExpr.this`), preserving copy semantics (201.5b). | [`replaceCardNameOutsideQuotes`](../../Mtg/Engine/Card/Parser/Lexer.lean), [`safeShortAlias?`](../../Mtg/Engine/Card/Parser/Lexer.lean), [`titleSurnameAlias?`](../../Mtg/Engine/Card/Parser/Lexer.lean) |
| **201.6** | Secondary flavor title bar | **N/A** | Cosmetic promotional feature with no rules effect. | — |

---

## 202. Mana Cost and Color

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **202.1** (202.1a–b) | Mana cost and nonexistent mana cost | **Supported** | `ManaCost` distinguishes `ManaCost.empty` (no mana cost, unpayable per 202.1b) from `ManaCost.zero` (`{0}`, payable), preserved across cost reductions (`ManaCost.afterReduction`). *(Hybrid Phyrexian `{G/W/P}` and generic Phyrexian `{H}` symbols are not in `ManaSymbol`; see CR 107.4.)* | [`ManaSymbol`](../../Mtg/Engine/Mana.lean), [`ManaCost`](../../Mtg/Engine/Mana.lean), [`ManaCost.empty`](../../Mtg/Engine/Mana.lean), [`ManaCost.zero`](../../Mtg/Engine/Mana.lean), [`ManaCost.afterReduction`](../../Mtg/Engine/Mana.lean) |
| **202.2** (202.2a–f) | Object colors derived from mana cost, color indicator, and CDAs | **Supported** | `ManaSymbol.colorContribution`, `ManaCost.colors`, `CardDef.colors` (unioning `manaCost.colors` and `colorIndicator` per 202.2e / 204.2 while isolating Layer-1a copy color overrides on `CardDef.copyColors?` per CR 707.9b/d), and Layer 5 (`baseColorsL5`, `evalLayer5Aux`, `Game.colors`, `ColorSetMod.apply`) handle monocolored, multicolored, colorless, hybrid/Phyrexian, color-indicator, and CDA colors across all zones (including split cards, fused spells, Rooms, and Prototype), with scoped kernel-checked proofs in `Proofs/RulesColorIndicator.lean` and runtime tests in `Tests/ColorIndicator.lean`. *(Hybrid Phyrexian `{G/W/P}` and generic Phyrexian `{H}` symbols are not in `ManaSymbol`; see CR 107.4.)* | [`ManaCost.colors`](../../Mtg/Engine/Mana.lean), [`CardDef.colors`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.copyColors?`](../../Mtg/Engine/Card/CardDef.lean), [`Game.baseColorsL5`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Game.colors`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`RulesColorIndicator.lean`](../../Mtg/Engine/Proofs/RulesColorIndicator.lean), [`ColorIndicator.lean`](../../Mtg/Engine/Tests/ColorIndicator.lean) |
| **202.3** (202.3a–g) | Mana value (incl. `{X}` on/off stack, split cards & Rooms, no mana cost / face-down, hybrid/twobrid, transformed TDFCs) | **Supported** | `ManaCost.manaValue`, `CardDef.manaValue`, `Game.objectManaValue`, and `snapshotManaValue` handle standard mana costs, `{X}` = chosen X on stack and `0` off stack (202.3e), split-card combined mana value off the stack and active half/fused mana value on the stack (202.3d / 709.4b), battlefield Room unlocked-door-only mana value (the CR 709.5 static abilities remove each locked half's mana cost, yielding mana value `0` when both doors are locked per 202.3a, preserved across LKI in `lkiEventObjectAsGameObject`), transformed nonmodal DFCs and CR 707.8a double-faced tokens using their front face's mana cost while copies of back faces evaluate to `0` even if the copying object is double-faced (`Game.isCopyObject`, 202.3b / 712.6d), objects with no mana cost including face-down permanents = `0` (202.3a / 708.2a), twobrid = `2`, and hybrid/Phyrexian = `1`. | [`ManaCost.manaValue`](../../Mtg/Engine/Mana.lean), [`CardDef.manaValue`](../../Mtg/Engine/Card/CardDef.lean), [`Game.objectManaValue`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Game.isCopyObject`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.snapshot`](../../Mtg/Engine/Game/Layers/Snapshot.lean), [`Game.faceManaValue`](../../Mtg/Engine/Game/Timing.lean), [`Game.actualCastManaValue`](../../Mtg/Engine/Game/Timing.lean) |
| **202.4** | Additional costs are not part of mana cost and are paid with other costs | **Supported** | Additional costs printed in rules text (`SpellAbility.additionalCosts`, `AdditionalCostSpec`) or imposed by effects (`CostModification.increaseGeneric`) remain separate from `CardDef.manaCost` (not affecting mana value or color) and are combined and paid alongside the spell's other costs during CR 601.2f / 601.2h. *(Color identity is documented under CR 903.4.)* | [`AdditionalCostSpec`](../../Mtg/Engine/Card/Cost.lean), [`SpellAbility`](../../Mtg/Engine/Card/Ability.lean), [`Game.playManaCost`](../../Mtg/Engine/Game/Costs.lean), [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean) |

---

## 203. Illustration

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **203.1** | Card illustration | **N/A** | Cosmetic card art with no game effect. | — |

---

## 204. Color Indicator

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **204.1–204.2** | Color indicator presence and color contribution | **Supported** | **Proof gap.** `colors_colorIndicator_allZones_noL5` excludes split faces, copy overrides, color CDAs and active color effects. Connect the separate face and copy lemmas to `Game.colors` for the selected face or combined faces, including the order in which CDAs and later Layer 5 changes replace or augment indicator colors. CR 204.1–204.2 support with scoped kernel-checked proofs (`Proofs/RulesColorIndicator.lean`) with end-to-end runtime tests (`Tests/ColorIndicator.lean`): parsed onto `CardDef.colorIndicator` / `SubFace.colorIndicator` (`Parser.parseColorIndicator`, enforcing non-empty subsets of the five colors and canonical `ToOracle` round-trip across all non-empty `ColorSet` values in `CardDefPrint.lean`), unioned with `manaCost.colors` in `CardDef.colors` across single-faced cards, split cards, fused split spells (`Game.fusedCardDef?`), unlocked Room permanents (`CardDef.roomActiveCardDef`), and Prototype (`CardDef.prototypedCardDef`), separated from Layer-1a copy color overrides (`CardDef.copyColors?`, with CR 707.9d non-copying of color indicators and color CDAs in `Game.applyCopyModification`), evaluated across all zones in Layer 5 (`Game.baseColorsL5` / `Game.colors` / `Game.snapshot`, immune to CR 305.7 basic-land stripping, CR 612.1 Layer-3 text changes, and CR 613.1f Layer-6 ability removal, masked by CR 708.2a / 406.3a face-down status, and overridden by CR 604.3 / 702.114a CDAs and CR 105.3 Layer-5 effects), and folded into Commander color identity (`CardDef.faceColorIdentity`, `CardDef.colorIdentity`, `faceFullColorIdentity`, `cardFullColorIdentity`, CR 903.4). | [`CardDef.colorIndicator`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.copyColors?`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.colors`](../../Mtg/Engine/Card/CardDef.lean), [`parseColorIndicator`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Game.applyCopyModification`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Game.baseColorsL5`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Game.colors`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`RulesColorIndicator.lean`](../../Mtg/Engine/Proofs/RulesColorIndicator.lean), [`ColorIndicator.lean`](../../Mtg/Engine/Tests/ColorIndicator.lean) |

---

## 205. Type Line

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **205.1** (205.1a–b) | Type line structure & setting vs. adding types | **Supported** | `TypeSetMod` / `SetOrAdd` implement setting vs. adding types, supertypes, and subtypes in Layer 4 (`evalLayer4Full`, `setAndKeepNoncreatureSubtypes`, CR 305.7 land-subtype stripping). | [`SetOrAdd`](../../Mtg/Engine/Card/Primitives.lean), [`TypeSetMod`](../../Mtg/Engine/Card/Primitives.lean), [`Game.evalLayer4Full`](../../Mtg/Engine/Game/Layers/Layer4.lean) |
| **205.2** (205.2a–c) | Card types | **Supported** | `CardType` defines all CR 205.2a card types (`artifact`, `battle`, `creature`, `enchantment`, `instant`, `land`, `planeswalker`, `sorcery`, `kindred`, `dungeon`, `plane`, `phenomenon`, `vanguard`, `scheme`, `conspiracy`). | [`CardType`](../../Mtg/Engine/TypeLine.lean), [`CardType.isPermanentType`](../../Mtg/Engine/TypeLine.lean), [`CardType.isInstantOrSorcery`](../../Mtg/Engine/TypeLine.lean) |
| **205.3** (205.3a–r) | Subtypes, correlation, multi-word subtypes, Changeling | **Supported** | Interned `CardSubtype` backed by `subtypeEntries` covers all CR 205.3 subtype lists, enforces subtype-to-type correlation (`isCorrelatedWith`), shares creature subtypes across Creature and Kindred (205.3m), supports multi-word subtypes (`Time Lord` and planar types via `splitPrintedSubtypes`), and expands Changeling in Layer 4. *(Minor note: `Spacecraft` resolves solely to `.artifact` rather than dual artifact/planar.)* | [`CardSubtype`](../../Mtg/Engine/TypeLine.lean), [`SubtypeCategory`](../../Mtg/Engine/TypeLine.lean), [`subtypeEntries`](../../Mtg/Engine/TypeLine.lean), [`CardSubtype.isCorrelatedWith`](../../Mtg/Engine/TypeLine.lean), [`splitPrintedSubtypes`](../../Mtg/Engine/TypeLine.lean) |
| **205.4** (205.4a–h) | Supertypes (`Basic`, `Legendary`, `Ongoing`, `Snow`, `World`) | **Partial** | All five supertypes exist in `Supertype`. **Supported**: `basic` (205.4c), `legendary` legend rule (205.4d) and legendary sorceries (205.4e; note `canCastFrontFace` omits the legendary check that `validateFrontFaceCast` enforces), `world` supertype and world rule SBA (205.4f / 704.5k via `Status.worldSupertypeSince`, `closeBatchWorldSupertypes`, `Game.worldPermanents`, `Game.worldRuleVictims`, `Game.worldRuleMoves`, and `SbaSweepStage.worldRule`, with scoped kernel-checked proofs in `Proofs/RulesWorldRule.lean` and end-to-end tests in `Tests/WorldRule.lean`), and `snow` permanent predicates and snow mana `{S}` (205.4g / 107.4h). **Not supported**: `ongoing` Archenemy schemes (205.4h). | [`Supertype`](../../Mtg/Engine/TypeLine.lean), [`isBasicLandCard`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.isLegendarySorcery`](../../Mtg/Engine/Card/CardDef.lean), [`Game.castRestrictionError?`](../../Mtg/Engine/Game/Casting.lean), [`Game.legendRuleGroups`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.worldRuleMoves`](../../Mtg/Engine/Game/StateBasedActions.lean), [`StateBasedAction.worldRule`](../../Mtg/Engine/Game/Object.lean), [`RulesWorldRule.lean`](../../Mtg/Engine/Proofs/RulesWorldRule.lean), [`WorldRule.lean`](../../Mtg/Engine/Tests/WorldRule.lean) |

---

## 206. Expansion Symbol

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **206.1–206.5** | Expansion symbol, rarity, set identity | **N/A** | Cosmetic / set metadata with no gameplay effect (catalog modules group cards by set purely for organization). | — |

---

## 207. Text Box

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **207.1** | Rules text | **Supported** | Parsed compositionally into structured abilities (`Mtg/Engine/Card/Parser/*`) and printed back via `ToOracle`. | [`parseOracleCard`](../../Mtg/Engine/Card/ParseOracle.lean), [`CardDef.renderFullOracle`](../../Mtg/Engine/Card/CardDefPrint.lean) |
| **207.2** (207.2a–d) | Reminder text, flavor text, ability words, flavor words | **Supported** | `dropReminderText` / `dropReminderTextKeepSemantic` strip reminder text (207.2a); flavor text is omitted (207.2b); `stripAbilityWords` / `stripAbilityWord` strip CR ability words (207.2c) and flavor words (207.2d) after `extractLeadingLabel` preserves mechanic-carrying labels (`MechanicLabel`). | [`dropReminderText`](../../Mtg/Engine/Card/OracleNorm.lean), [`abilityWords`](../../Mtg/Engine/Card/OracleNorm.lean), [`stripAbilityWords`](../../Mtg/Engine/Card/OracleNorm.lean), [`extractLeadingLabel`](../../Mtg/Engine/Card/Parser/Lexer.lean) |
| **207.3** | Watermarks | **N/A** | Decorative background icon with no gameplay effect in traditional rules. | — |
| **207.4** | Plane card `{CHAOS}` symbol | **Partial** | Leading `{CHAOS}` introducers are normalized by `stripChaosSymbol` and parsed into `TriggerPattern.chaosEnsues`, which fires on `PlayerEvent.chaosEnsued` (emitted by `PlayerOp.chaosEnsues`, `Game.rollPlanarDie`, and `.planeswalkBecomesChaos` replacements). **Gap**: the CR 901.9 sorcery-speed planar-die special action is not yet modeled. | [`stripChaosSymbol`](../../Mtg/Engine/Card/OracleNorm.lean), [`TriggerPattern.chaosEnsues`](../../Mtg/Engine/Card/TriggerPattern.lean), [`PlayerEvent.chaosEnsued`](../../Mtg/Engine/Game/Event/Rules.lean), [`Game.rollPlanarDie`](../../Mtg/Engine/Game/Movement.lean) |
| **207.5** | *Cryptic Spires* pregame color-marking symbols | **Not supported** | Draft-time physical color-circling card mechanic is not modeled. | — |

---

## 208. Power/Toughness

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **208.1–208.2** (208.2a–b) | Fixed and `*`-based P/T and P/T-defining CDAs | **Supported** | `PrintedStat` (`.fixed`, `.star addend`) parses `N/M`, `*/*`, `1+*`, etc.; Layer 7a CDAs (`cdaBasePT`) function in all zones and default undetermined `*` to `0`. | [`PrintedStat`](../../Mtg/Engine/Card/CardDef.lean), [`parsePT`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Game.cdaBasePT`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **208.3** (208.3a) | Noncreature permanents have no P/T (off-battlefield cards retain printed P/T) | **Supported** | `EvalExpr.viewStatWith?` and `viewBaseStatWith?` return `none` for noncreature battlefield permanents while preserving printed P/T for off-battlefield Vehicles/Spacecraft. *(Low-level `Game.power`/`Game.toughness` return `Int` defaulting to `0`, so callers gate on `isCreature` or use `viewStatWith?`.)* | [`EvalExpr.viewStatWith?`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean), [`EvalExpr.viewBaseStatWith?`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean) |
| **208.4–208.5** (208.4a–b) | Base P/T and missing P/T defaulting to 0 | **Supported** | `characteristicBasePT` / `evalLayer7b` evaluate base P/T separately from Layer 7c–d modifiers; missing values default to `0`. | [`Game.evalLayer7b`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.characteristicBasePT`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.snapshotPT`](../../Mtg/Engine/Game/Layers/Layer7.lean) |

---

## 209. Loyalty

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **209.1–209.2** | Printed loyalty, entering with loyalty counters, loyalty queries | **Supported** | `CardDef.loyalty : Option Int` and `CardDef.loyaltyIsX : Bool` (for `Loyalty: X` planeswalkers such as *Nissa, Steward of Elements*) parsed by `detachLoyaltyWithX`; planeswalkers enter with printed or `chosenX` loyalty counters (`applyEtbReplacements`); `viewStatWith?` reads battlefield `.loyalty` counters and off-battlefield printed loyalty. | [`CardDef.loyalty`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.loyaltyIsX`](../../Mtg/Engine/Card/CardDef.lean), [`detachLoyaltyWithX`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Status.loyaltyCounters`](../../Mtg/Engine/Game/Status.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`EvalExpr.viewStatWith?`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean) |

---

## 210. Defense

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **210.1** | Printed Battle defense | **Supported** | `CardDef.defense : Option Nat` is parsed by `detachDefense`, exposed in `viewStatWith?`, applied as `CounterKind.defense` ETB counters (`entersWithDefense` in `EtbReplacements.lean`, participating in CR 616.1g counter replacements), removed by Battle damage (`applyMarkedDamage`, CR 120.3h / 310.6), and checked by zero-defense Battle SBAs (`runSingleSbaPassWith`, CR 704.5v–w). | [`CardDef.defense`](../../Mtg/Engine/Card/CardDef.lean), [`CounterKind.defense`](../../Mtg/Engine/Card/Counter.lean), [`detachDefense`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`EtbReplacements.lean`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Damage.lean`](../../Mtg/Engine/Game/Damage.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean), [`EvalExpr.viewStatWith?`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean) |

---

## 211. Hand Modifier

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **211.1** | Vanguard hand modifier | **AST / Reserved** | `CardDef.handModifier : Option Int` is parsed by `detachHandLife` / `parseHandLifeLine` and round-trip printed, but never applied at game start (`Start.materializeSeat`). | [`CardDef.handModifier`](../../Mtg/Engine/Card/CardDef.lean), [`detachHandLife`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |

---

## 212. Life Modifier

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **212.1** | Vanguard life modifier | **AST / Reserved** | `CardDef.lifeModifier : Option Int` is parsed by `detachHandLife` / `parseHandLifeLine` and round-trip printed, but never applied at game start (`Start.materializeSeat`). | [`CardDef.lifeModifier`](../../Mtg/Engine/Card/CardDef.lean), [`detachHandLife`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |

---

## 213. Information Below the Text Box

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **213.1** | Collector number, artist credit, legal line | **N/A** | Non-rules print metadata with no game effect. | — |
