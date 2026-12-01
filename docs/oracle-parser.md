# Compositional Oracle Parser & Canonical `ToOracle` Printer

`Mtg.Engine.Card` parses official *Magic: The Gathering* Oracle card text through a five-stage compositional pipeline under `Mtg/Engine/Card/Parser/` and formats any `CardDef` back into canonical Oracle text purely via `ToOracle` instances—with zero stored raw-text strings and 100% structural `BEq CardDef` round-trip verification across all cards in `supportedCatalogCards`. Catalog Oracle text follows official Gatherer Oracle text; when Scryfall does not match Gatherer, Gatherer is authoritative.

See [`architecture.md`](./architecture.md) for the overall system map, [`card-and-ability-model.md`](./card-and-ability-model.md) for the AST types produced, and [`game-evaluation.md`](./game-evaluation.md) for how the runtime engine evaluates parsed abilities.

## Five-Stage Pipeline

```mermaid
flowchart LR
    S1["1. FrameSplit (DFC //, //ADV//, //PREP//, Header, TypeLine, Stats)"] --> S2["2. Lexer & OracleNorm (Reminder strip, Labels, Quoted spans)"]
    S2 --> S3["3. ParagraphClass (DeckLimit, Saga, Loyalty, Activated, Triggered, Keyword, Spell, Static)"]
    S3 --> S4["4. Compositional Sub-Grammars + Recursive Quoted-Ability Parser"]
    S4 --> S5["5. DiscourseBind (Anaphora, Instruction.bind, Reflexive Triggers)"]
```

Instead of template or prototype enumeration, the parser uses **deterministic leading-word/prefix dispatch** over quote-aware normalized clauses. Compositional sub-grammars allow $M$ triggers, $K$ conditions, and $N$ instructions to compose in $O(M + K + N)$ grammar rules, including unseen cross-product combinations outside the catalog.

## Module Map

| Module | Stage / Responsibility |
| :--- | :--- |
| [`OracleNorm.lean`](../Mtg/Engine/Card/OracleNorm.lean) | Linear text utilities (whitespace collapsing, balanced reminder-text `(...)` and `{CHAOS}` stripping, flavor ability-word stripping, ASCII lowercasing). |
| [`Parser/TextScan.lean`](../Mtg/Engine/Card/Parser/TextScan.lean) | Shared zero-alloc [`LowerSlice`](../Mtg/Engine/Card/Parser/TextScan.lean) (`orig`/`low` pair with byte-index case-insensitive prefix/suffix/split scanning), quote-aware list splitting ([`splitTopLevelList`](../Mtg/Engine/Card/Parser/TextScan.lean)), reminder stripping, Roman chapter header parsing ([`parseChapterHeader`](../Mtg/Engine/Card/Parser/TextScan.lean)), and brace/P/T helpers. |
| [`Parser/FrameSplit.lean`](../Mtg/Engine/Card/Parser/FrameSplit.lean) | **Stage 1**: Face splitting (`//`, `//ADV//`, `//PREP//`), name/mana header, `TypeLine`, P/T `PrintedStat`, color indicator, loyalty, defense, Vanguard modifiers, and loyalty activation headers. |
| [`Parser/Lexer.lean`](../Mtg/Engine/Card/Parser/Lexer.lean) | **Stage 2**: Mechanic-label extraction (`MechanicLabel`), quote-aware span extraction (`extractQuotedSpans`), and top-level splitting (`splitTopLevelColon`, `splitTopLevelSentences`). |
| [`Parser/ParagraphClass.lean`](../Mtg/Engine/Card/Parser/ParagraphClass.lean) | **Stage 3**: Top-level [`parseOracleCardCompositional`](../Mtg/Engine/Card/Parser/ParagraphClass.lean) deterministic paragraph classification and face assembly. |
| [`Parser/ExprGrammar.lean`](../Mtg/Engine/Card/Parser/ExprGrammar.lean) | **Stage 4 (leaf)**: Noun phrases, `ObjectFilter` / `ObjectPred` / `PlayerFilter`, `ValueExpr`, `DurationExpr`, and unified parameterized [`parseConditionWith`](../Mtg/Engine/Card/Parser/ExprGrammar.lean) (serving general, static, and instruction conditions). |
| [`Parser/TargetGrammar.lean`](../Mtg/Engine/Card/Parser/TargetGrammar.lean) | **Stage 4 (leaf)**: `TargetSlot` and `TargetSpec` parsers (`parseTargetSlot`, `parseTargetSpec`, `parseTargetSpecPrefix`). |
| [`Parser/CostKeywordGrammar.lean`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean) | **Stage 4 (leaf)**: `CostItem`, `CostSpec`, `AdditionalCostSpec`, `KeywordAbility`, and keyword-line parsers. |
| [`Parser/ManaGrammar.lean`](../Mtg/Engine/Card/Parser/ManaGrammar.lean) | **Stage 4 (leaf)**: `ManaSpendRestriction`, `ManaSpec`, `ManaProductionSpec`, and mana-ability line parsers. |
| [`Parser/TriggerGrammar.lean`](../Mtg/Engine/Card/Parser/TriggerGrammar.lean) | **Stage 4 (leaf)**: Trigger header parsing (`parseTriggerClauses`, `parseTriggerClause`), batch grouping, and `ManaSpentPred` folding. |
| [`Parser/TokenEmblemGrammar.lean`](../Mtg/Engine/Card/Parser/TokenEmblemGrammar.lean) | **Stage 4 (mid)**: Compositional parsers for `TokenSpec` (predefined, custom, copy + `CopyModification` + quoted `GrantedAbility`), `EnterMods`, and `EmblemSpec`. |
| [`Parser/RefObjGrammar.lean`](../Mtg/Engine/Card/Parser/RefObjGrammar.lean) | **Stage 4 (mid)**: Discourse-aware player/object/value resolution, `GrantPlayPermSpec`, `MoveMods`, and `LowerSlice`-backed [`peelTrailingDuration`](../Mtg/Engine/Card/Parser/RefObjGrammar.lean). |
| [`Parser/InspectSearchGrammar.lean`](../Mtg/Engine/Card/Parser/InspectSearchGrammar.lean) | **Stage 4 (mid)**: Compositional parsers for `InspectLibrarySpec` and `SearchLibrarySpec`. |
| [`Parser/ContinuousModGrammar.lean`](../Mtg/Engine/Card/Parser/ContinuousModGrammar.lean) | **Stage 4 (mid)**: `ContinuousModification` parser with `Std.HashMap` exact-clause lookup. |
| [`Parser/StaticGrammar.lean`](../Mtg/Engine/Card/Parser/StaticGrammar.lean) | **Stage 4 (mid)**: Unified static-ability parser [`parseStaticAbilityWith`](../Mtg/Engine/Card/Parser/StaticGrammar.lean) (and standalone wrappers [`parseStaticAbilityLine`](../Mtg/Engine/Card/Parser/StaticGrammar.lean) / [`parseNovelStaticAbilityLine`](../Mtg/Engine/Card/Parser/StaticGrammar.lean)) with `Std.HashMap` dispatch and CR 722.2 Station striation support. |
| [`Parser/AtomicInstr/{ZoneMove,PermanentCounter,DamageLifePlayer,ContinuousRule}.lean`](../Mtg/Engine/Card/Parser/AtomicInstr) | **Stage 4 (leaf-effect)**: Verb-dispatched domain modules for zone-movement, permanent/counter, damage/life/player, and continuous/rule atomic instructions. |
| [`Parser/InstructionGrammar.lean`](../Mtg/Engine/Card/Parser/InstructionGrammar.lean) | **Stage 4**: Lead-verb `parseAtomicInstr` dispatcher, `parseSingleClause`, and [`EffectParseOpts`](../Mtg/Engine/Card/Parser/DiscourseBind.lean)-configured [`parseCompositionalEffect`](../Mtg/Engine/Card/Parser/InstructionGrammar.lean) sentence-combinator pipeline (modal headers, conditional branches, optional/reflexive folding, `StackOp.counterStack` follow-ups). |
| [`Parser/AbilityGrammar.lean`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean) | **Stage 4**: Recursive quoted `"..."` ability tie-in (`mkQuotedParsers`) and top-level static, activated, triggered, and effect parsers (decoupled from `FrameSplit` and `PrintOracle`). |
| [`Parser/DiscourseBind.lean`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) | **Stage 5**: `DiscourseCtx`, `QuotedAbilityParsers`, `EffectParseOpts`, `AtomicInstrHooks`, anaphora resolution (`"it"`, `"that player"`, `"exiled this way"`, `"where X is"`), automatic `Instruction.bind` wrapping, and `VarId` normalization. |
| [`PrintOracle.lean`](../Mtg/Engine/Card/PrintOracle.lean) | Unified `Ability`-layer `ToOracle` mutual printer (`TokenSpec`, `Effect`/`Instruction`, `ActivatedAbility`, `TriggeredAbility`, `StaticAbility`), kept off `Parser/*`'s import path. |
| [`ParseOracle.lean`](../Mtg/Engine/Card/ParseOracle.lean) | Public `@[irreducible, noinline]` entry points (`parseOracleCard`, `parseOracleCard!`), `renderFullOracle`, and structural `oracleRoundtripDiff`. |

---

## Stage-by-Stage Architecture

### Stage 1 — Frame Splitting ([`FrameSplit.lean`](../Mtg/Engine/Card/Parser/FrameSplit.lean))

[`splitCardFrame`](../Mtg/Engine/Card/Parser/FrameSplit.lean) divides raw printed text into structured face frames before rules-text parsing:

- **Multi-face markers**: Splits `//` back faces (CR 712) via [`splitBackFace`](../Mtg/Engine/Card/Parser/FrameSplit.lean) and `//ADV//` / `//PREP//` sub-faces (CR 716 Adventure / CR 723 Prepare) via [`splitAdventure`](../Mtg/Engine/Card/Parser/FrameSplit.lean) and [`splitPrepare`](../Mtg/Engine/Card/Parser/FrameSplit.lean).
- **Headers & printed stats**: Parses name + [`parseManaCost`](../Mtg/Engine/Card/Parser/FrameSplit.lean) (`{W}`, `{2/W}`, `{W/U}`, `{X}`, `{C}`), [`parseTypeLine`](../Mtg/Engine/Card/Parser/FrameSplit.lean) (supertypes, card types, and interned `Array CardSubtype` via [`CardSubtype.ofOracle?`](../Mtg/Engine/TypeLine.lean)), [`parseColorIndicator`](../Mtg/Engine/Card/Parser/FrameSplit.lean), `"Token"`, [`parsePT`](../Mtg/Engine/Card/Parser/FrameSplit.lean) (`2/2`, `*/*`, `1+*`, `*+1` into `PrintedStat`), [`parseLoyaltyLabel`](../Mtg/Engine/Card/Parser/FrameSplit.lean), [`parseDefenseLabel`](../Mtg/Engine/Card/Parser/FrameSplit.lean), and Vanguard modifiers ([`parseHandLifeLine`](../Mtg/Engine/Card/Parser/FrameSplit.lean), [`parseBareModifierPair`](../Mtg/Engine/Card/Parser/FrameSplit.lean)).
- **Chapter & loyalty headers**: Recognizes Roman chapter prefixes (`I, II — ...` via [`parseChapterHeader`](../Mtg/Engine/Card/Parser/TextScan.lean)) and loyalty activation headers (`[+1]:`, `[0]:`, `[-2]:`, `[-X]:` via [`parseLoyaltyAbilityLine`](../Mtg/Engine/Card/Parser/FrameSplit.lean)).

### Stage 2 — Normalization & Quote-Aware Lexing ([`Lexer.lean`](../Mtg/Engine/Card/Parser/Lexer.lean), [`TextScan.lean`](../Mtg/Engine/Card/Parser/TextScan.lean) & [`OracleNorm.lean`](../Mtg/Engine/Card/OracleNorm.lean))

- **Linear text normalization & zero-alloc scanning**: [`OracleNorm.lean`](../Mtg/Engine/Card/OracleNorm.lean) collapses whitespace, strips balanced reminder text `(...)` (CR 207.2a) via [`dropReminderText`](../Mtg/Engine/Card/OracleNorm.lean) and `{CHAOS}` headers (CR 207.4) via [`stripChaosSymbol`](../Mtg/Engine/Card/OracleNorm.lean), and strips flavor-only ability words via [`stripAbilityWords`](../Mtg/Engine/Card/OracleNorm.lean). [`TextScan.lean`](../Mtg/Engine/Card/Parser/TextScan.lean) provides [`LowerSlice`](../Mtg/Engine/Card/Parser/TextScan.lean) (lowercased once per clause with byte-index scanning and no per-branch `Array Char` / `String.ofList` allocations) shared across all Stage 2–4 parsers.
- **Mechanic labels vs. flavor ability words**: [`extractLeadingLabel`](../Mtg/Engine/Card/Parser/Lexer.lean) extracts mechanic-carrying labels ([`MechanicLabel`](../Mtg/Engine/Card/Parser/Lexer.lean) — `Power-up —`, `Exhaust —`, `Boast —`, `Eminence —`, `Infinity —`, modal anchors, etc.) *before* stripping flavor-only CR 207.2c ability words (such as `Landfall —`).
- **Quote-aware delimiters**: [`extractQuotedSpans`](../Mtg/Engine/Card/Parser/Lexer.lean), [`splitTopLevelColon`](../Mtg/Engine/Card/Parser/Lexer.lean), [`splitTopLevelSentences`](../Mtg/Engine/Card/Parser/Lexer.lean), and [`splitTopLevelList`](../Mtg/Engine/Card/Parser/TextScan.lean) ignore delimiters inside `"..."` spans so granted abilities (`Other artifacts you control have "{T}: Add {C}."`, planeswalker emblem text, and token abilities) stay intact for recursive Stage 3–5 parsing.

### Stage 3 — Paragraph Classification ([`ParagraphClass.lean`](../Mtg/Engine/Card/Parser/ParagraphClass.lean))

[`parseOracleCardCompositional`](../Mtg/Engine/Card/Parser/ParagraphClass.lean) dispatches each rules paragraph deterministically in order:

1. **Deck-limit rules** (`"A deck can have any number / up to N cards named ..."` → `CardDef.deckLimitOverride : Option DeckLimit`).
2. **Saga chapters** (`I, II — <effect>` → `TriggeredAbility` with `BatchGrouping.counterThreshold .lore`).
3. **Loyalty abilities** (`[+N]:` / `[0]:` / `[-N]:` / `[-X]:` → `ActivatedAbility` with `CostItem.loyalty`).
4. **Activated abilities** (unquoted top-level `:` → `parseActivatedAbilityComp`, including all `{T}: Add ...` mana abilities; redundant basic-land reminder lines like `({T}: Add {R}.)` are omitted because CR 305.6 synthesizes them from Layer 4 basic land subtypes).
5. **Triggered abilities** (leading `When` / `Whenever` / `At`, or `If <cond>, when/whenever ...` → `parseTriggeredAbilityComp`).
6. **Keyword lines** (comma/semicolon keyword lists and standalone parameterized keywords, including `Equip` and `Cycling`/`Typecycling` stored directly on `CardDef.keywords` and expanded uniformly via `KeywordAbility.expand`).
7. **Spell abilities** (instant/sorcery/`SubFace` paragraphs → `SpellAbility`, detaching `"As an additional cost..."` into `SpellAbility.additionalCosts`, `"This spell costs..."` into `StaticAbility.costModifier`, `"This spell can't be countered"` into `StaticAbility.ruleModifying`, and modal `•` bullets into `Instruction.chooseModes`).
8. **Static abilities** (remaining permanent paragraphs → `StaticAbility`: `Enchant ...`, CDAs, `"As this enters..."`, `"This enters tapped..."`, `"If ... would ..., ... instead"`, CR 722.2 Station threshold striations `N+ | [P/T] ...`, and continuous characteristic/rule/cost modifiers).

### Stage 4 — Parallel Compositional Sub-Grammars & Recursive Quoted Abilities

Stage 4 compiles as a wide, parallel DAG of focused domain grammars rather than one monolithic module:

- **Parallel leaf grammars**:
  - Expressions & unified conditions ([`ExprGrammar.lean`](../Mtg/Engine/Card/Parser/ExprGrammar.lean)): [`parseNounPhrase`](../Mtg/Engine/Card/Parser/ExprGrammar.lean), [`parseValueExpr`](../Mtg/Engine/Card/Parser/ExprGrammar.lean), [`parseDuration`](../Mtg/Engine/Card/Parser/ExprGrammar.lean), and [`parseConditionWith`](../Mtg/Engine/Card/Parser/ExprGrammar.lean) (unifying general, static, and instruction condition parsing under one parameterized parser with `Std.HashMap` exact-condition lookup).
  - Targets ([`TargetGrammar.lean`](../Mtg/Engine/Card/Parser/TargetGrammar.lean)): [`parseTargetSlot`](../Mtg/Engine/Card/Parser/TargetGrammar.lean), [`parseTargetSpec`](../Mtg/Engine/Card/Parser/TargetGrammar.lean), [`parseTargetSpecPrefix`](../Mtg/Engine/Card/Parser/TargetGrammar.lean).
  - Costs & keywords ([`CostKeywordGrammar.lean`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean)): [`parseCostItem`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean), [`parseCostSpec`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean), [`parseAdditionalCostSpec`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean), [`parseKeywordAbility`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean), [`parseKeywordLine`](../Mtg/Engine/Card/Parser/CostKeywordGrammar.lean).
  - Mana ([`ManaGrammar.lean`](../Mtg/Engine/Card/Parser/ManaGrammar.lean)): [`ManaSpendRestriction.parseOracle?`](../Mtg/Engine/Card/Parser/ManaGrammar.lean), [`parseManaSpec`](../Mtg/Engine/Card/Parser/ManaGrammar.lean), [`parseManaProductionSpec`](../Mtg/Engine/Card/Parser/ManaGrammar.lean), [`parseManaAbilityLine`](../Mtg/Engine/Card/Parser/ManaGrammar.lean).
  - Trigger headers ([`TriggerGrammar.lean`](../Mtg/Engine/Card/Parser/TriggerGrammar.lean)): [`parseTriggerClauses`](../Mtg/Engine/Card/Parser/TriggerGrammar.lean), [`parseTriggerClause`](../Mtg/Engine/Card/Parser/TriggerGrammar.lean) (including folding printable `ManaSpentPred` intervening-`"if"` clauses onto `TriggerPattern.castSpell.manaSpent?`).
- **Parallel mid-layer grammars**:
  - Tokens & emblems ([`TokenEmblemGrammar.lean`](../Mtg/Engine/Card/Parser/TokenEmblemGrammar.lean)): [`parseTokenDesc?`](../Mtg/Engine/Card/Parser/TokenEmblemGrammar.lean) and [`parseEmblemSpec?`](../Mtg/Engine/Card/Parser/TokenEmblemGrammar.lean) parse predefined/custom/copy tokens, `EnterMods`, `CopyModification`s, and command-zone emblems, delegating quoted `"..."` abilities through `QuotedAbilityParsers`.
  - Discourse references & play permissions ([`RefObjGrammar.lean`](../Mtg/Engine/Card/Parser/RefObjGrammar.lean)): discourse-aware player/object/value resolution, [`parseGrantPlayPermClause?`](../Mtg/Engine/Card/Parser/RefObjGrammar.lean) (distinguishing immediate CR 608.2g `castNow := true` from timed impulse permissions), and `LowerSlice`-backed [`peelTrailingDuration`](../Mtg/Engine/Card/Parser/RefObjGrammar.lean).
  - Library inspection & search ([`InspectSearchGrammar.lean`](../Mtg/Engine/Card/Parser/InspectSearchGrammar.lean)): [`parseInspectLibrarySeq?`](../Mtg/Engine/Card/Parser/InspectSearchGrammar.lean) and [`parseSearchLibrarySeq?`](../Mtg/Engine/Card/Parser/InspectSearchGrammar.lean).
  - Continuous modifications & unified static abilities ([`ContinuousModGrammar.lean`](../Mtg/Engine/Card/Parser/ContinuousModGrammar.lean) & [`StaticGrammar.lean`](../Mtg/Engine/Card/Parser/StaticGrammar.lean)): `Std.HashMap`-dispatched [`parseContinuousMod?`](../Mtg/Engine/Card/Parser/ContinuousModGrammar.lean) and unified [`parseStaticAbilityWith`](../Mtg/Engine/Card/Parser/StaticGrammar.lean) handling standalone static clauses, quoted abilities, and CR 722.2 Station striations.
- **Verb-dispatched atomic instructions & effect combinators ([`Parser/AtomicInstr/*`](../Mtg/Engine/Card/Parser/AtomicInstr) & [`InstructionGrammar.lean`](../Mtg/Engine/Card/Parser/InstructionGrammar.lean))**: [`parseAtomicInstr`](../Mtg/Engine/Card/Parser/InstructionGrammar.lean) dispatches by leading verb across [`AtomicInstr/ZoneMove.lean`](../Mtg/Engine/Card/Parser/AtomicInstr/ZoneMove.lean), [`AtomicInstr/PermanentCounter.lean`](../Mtg/Engine/Card/Parser/AtomicInstr/PermanentCounter.lean), [`AtomicInstr/DamageLifePlayer.lean`](../Mtg/Engine/Card/Parser/AtomicInstr/DamageLifePlayer.lean), and [`AtomicInstr/ContinuousRule.lean`](../Mtg/Engine/Card/Parser/AtomicInstr/ContinuousRule.lean), while [`parseCompositionalEffect`](../Mtg/Engine/Card/Parser/InstructionGrammar.lean) takes [`EffectParseOpts`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) and runs a modular sentence-combinator pipeline (modal headers, multi-sentence idioms, instead/bonus branches, optional/conditional pairs, and post-step modifiers).
- **Ability assembly & recursive quotes ([`AbilityGrammar.lean`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean))**: [`mkQuotedParsers`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean) ties [`parseStaticAbilityComp`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean), [`parseActivatedAbilityComp`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean), [`parseTriggeredAbilityComp`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean), and [`parseEffectComp`](../Mtg/Engine/Card/Parser/AbilityGrammar.lean) together so arbitrarily nested quoted abilities become real AST values. `parseActivatedAbilityComp` also sets `CostSpec.bindVar?` automatically whenever `Effect.usesCostPaidObjects eff.body` is true, and `parseTriggeredAbilityComp` binds cast-target anaphors to `.filter (.targetsOf .triggerSubject)`.

### Stage 5 — Discourse & Anaphora Binding ([`DiscourseBind.lean`](../Mtg/Engine/Card/Parser/DiscourseBind.lean))

[`DiscourseCtx`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) tracks accumulated target slots, cross-slot constraints, recent subjects/players, and lexical `VarId` bindings across clauses and sentences, delegating AST queries and rewrites across `DiscourseBind`, `RefObjGrammar`, `InstructionGrammar`, and `ParagraphClass` to total [`ExprFold`](../Mtg/Engine/Card/Expr.lean)/[`ExprTransform`](../Mtg/Engine/Card/Expr.lean) and [`AstFold`](../Mtg/Engine/Card/AstTraverse.lean)/[`AstTransform`](../Mtg/Engine/Card/AstTraverse.lean) traversals:

- [`resolveObjectAnaphor?`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) resolves `"it"`, `"that creature"`, `"those creatures"`, and `"[cards/creatures/tokens] [exiled/milled/destroyed/created/sacrificed/discarded] this way"` into `.target slot`, `.stepObjects var`, or `.triggerSubject`.
- [`resolvePlayerAnaphor?`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) resolves `"its controller"`, `"its owner"`, and `"that player"` into `.controllerOf ...`, `.ownerOf ...`, or `.target slot`.
- [`resolveStepMetric?`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) resolves `"excess damage dealt this way"` and `"where X is ..."` counts into `.stepMetric ... var` (with [`substValueX`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) / [`substInstrX`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) substituting `X` via `ExprTransform`/`AstTransform`).
- [`assembleBoundSteps`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) wraps antecedent steps in `Instruction.bind var step cont`, [`mkReflexiveWhenYouDo`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) folds `"You may <action>. When you do, <reflexive>."` into `Instruction.optional` + `Instruction.queueReflexiveTrigger` (CR 603.12), and [`normalizeBoundVars`](../Mtg/Engine/Card/Parser/DiscourseBind.lean) canonicalizes lexical `VarId` indices via `AstTransform` (preserving independent `VarId` scopes inside granted `ActivatedAbility` and `TriggeredAbility` nodes via `onActivatedAbility?` / `onTriggeredAbility?`) so structurally identical effects have identical ASTs.

---

## Entry Points, Canonical `ToOracle`, and Round-Trip Verification

- **Public parser API ([`ParseOracle.lean`](../Mtg/Engine/Card/ParseOracle.lean))**:
  - [`parseOracleCard`](../Mtg/Engine/Card/ParseOracle.lean) (`@[irreducible, noinline]`): delegates directly to `Parser.parseOracleCardCompositional`.
  - [`parseOracleCard!`](../Mtg/Engine/Card/ParseOracle.lean) (`@[irreducible, noinline]`): panics with the unrecognized line on failure; used by `Catalog.fromOracle` across all catalog cards.
- **Canonical `ToOracle` rendering ([`PrintOracle.lean`](../Mtg/Engine/Card/PrintOracle.lean) & [`CardDef.lean`](../Mtg/Engine/Card/CardDef.lean))**:
  - Every AST type implements `ToOracle` (`PrintCtx → α → String`), with all `Ability`-layer printers (`TokenSpec`, `Effect`/`Instruction`, `ActivatedAbility`, `TriggeredAbility`, `StaticAbility`) consolidated into one compositional mutual block in [`PrintOracle.lean`](../Mtg/Engine/Card/PrintOracle.lean) (zero card-hardcoded trigger-phrase overrides). [`CardDef.renderFullOracle`](../Mtg/Engine/Card/CardDef.lean) (re-exported as [`ParseOracle.renderFullOracle`](../Mtg/Engine/Card/ParseOracle.lean)) reconstructs the complete printed card—header, type line, stats, color indicator, keywords, spell/activated/triggered/static abilities, deck-limit override, `//` back face, and `//ADV//` / `//PREP//` sub-faces—purely from structured fields.
- **Structural `BEq CardDef` round-trip verification**:
  - [`oracleRoundtripDiff`](../Mtg/Engine/Card/ParseOracle.lean) compares `source == parsed` using structural `BEq CardDef`.
  - [`Mtg/OracleRoundtrip.lean`](../Mtg/OracleRoundtrip.lean) (`lake exe oracle-roundtrip`) checks smoke parses and verifies `parseOracleCard (renderFullOracle c) == .ok c` for every card in `supportedCatalogCards`.
  - [`Mtg/Engine/Tests/ParseOracle.lean`](../Mtg/Engine/Tests/ParseOracle.lean) enforces the full-catalog round-trip at compile time alongside unseen cross-product compositional cards, Stage 1–3 unit `#guard`s, and semantic AST checks covering tricky Stage 4–5 bindings.
