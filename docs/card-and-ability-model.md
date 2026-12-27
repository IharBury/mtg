# Card, Expression, and Ability Model (`Mtg.Engine.Card`)

The precompiled `Mtg.Engine.CardBase` (`-O1` leaf `Color`, `Turn`, `Zone`, `TypeLine`, `Card/Primitives`, and `Card/TextChangeDerive`) and `Mtg.Engine.CardModel` (`-O0` `Mana` and pure AST/model modules under `Mtg/Engine/Card/` up through [`CardDef.lean`](../Mtg/Engine/Card/CardDef.lean), re-exported alongside the `-O0` `Mtg.Engine.CardPrint` library and `Mtg.Engine.OracleParserCore`/`Mtg.Engine.OracleParser` via `Mtg.Engine.Card`) define the card-agnostic, CR-aligned AST shared by the compositional Oracle parser, the canonical `ToOracle` printer, and the runtime rules engine.

See [`architecture.md`](./architecture.md) for the overall system map, [`oracle-parser.md`](./oracle-parser.md) for how printed Oracle text parses into these types, [`event-architecture.md`](./event-architecture.md) for the CR-aligned event journal and state model, [`game-evaluation.md`](./game-evaluation.md) for how `Mtg.Engine.Game` evaluates them, and [`function-contracts.md`](./function-contracts.md) for formal pre-conditions, total traversals, and kernel-checked post-condition suites across `Mtg.Engine.Card` and `Mtg.Engine.Proofs`.

## Module Stratification

Imports inside `Mtg.Engine.Card` are strictly layered so runtime mana pools (`Mtg/Engine/Mana.lean`) stay independent of the expression and ability ASTs while `CardPrint`, `GameCore`, and Stage 1–5 parser modules compile in parallel once `CardDef` links:

```mermaid
flowchart TD
    L0["Layer 0: Turn, Zone, Color, TypeLine (interned CardSubtype), Card/Primitives, Card/TextChangeDerive, Card/ManaTypes, Mana, Card/Text, Card/Counter"]
    L1["Layer 1: Card/ExprTypes (leaf types) -> Card/Expr (mutual core & conditions) -> Card/ExprTraverse (ExprFold/ExprTransform)"]
    L2["Layer 2: Card/ManaSpec, Card/Cost, Card/Keywords, Card/Targeting, Card/TriggerPattern"]
    L3["Layer 3 & 4: Card/AbilityTypes (non-mutual leaf types) -> Card/Ability (mutual ability/instruction block + SpellAbility), parallel Card/AstFold || Card/AstTransform (AstTraverse barrel) & helpers"]
    L4["CardDef & KeywordExpand (CardDef narrowed onto AstFold, PrintedStat, DeckLimit, SubFace, CR 702.1 expand)"]
    PO["Mtg.Engine.CardPrint (-O0): Card/ExprPrint -> parallel Card/CostManaPrint & Card/TargetTriggerPrint -> Card/PrintOracle/*, Card/PrintOracle, Card/CardDefPrint, Card/NamedCards"]
    CR["Mtg.Engine.CardRepr (-O0, non-precompiled): Card/CardRepr (Repr + oracleRoundtripDiff, oracle-roundtrip & Proofs.ParserText only)"]
    P["Mtg.Engine.OracleParser: Parser/* (Stage 1-5 off CardPrint) -> ParseOracle (imports CardDefPrint, off CardRepr)"]
    L0 --> L1 --> L2 --> L3 --> L4
    L1 --> PO
    L2 --> PO
    L4 --> PO
    L4 --> CR
    L4 --> P
    PO --> P
```

- **Layer-0 mana split**: Evaluated runtime mana types ([`ManaTypes.lean`](../Mtg/Engine/Card/ManaTypes.lean)) sit strictly **below** [`Mtg/Engine/Mana.lean`](../Mtg/Engine/Mana.lean), keeping `ManaPool.canPay` / `ManaPool.pay?` pure and acyclic. Symbolic mana production specs ([`ManaSpec.lean`](../Mtg/Engine/Card/ManaSpec.lean)) sit **above** [`Expr.lean`](../Mtg/Engine/Card/Expr.lean) without any `ToOracle` dependency, while Oracle parsing of `ManaSpendRestriction` lives in [`Parser/ManaGrammar.lean`](../Mtg/Engine/Card/Parser/ManaGrammar.lean).
- **Decoupled `-O0` `Mtg.Engine.CardPrint` & non-precompiled `-O0` `Mtg.Engine.CardRepr` off `CardBase`/`CardModel`**: All Layer-1, Layer-2, `Ability`-layer, and `CardDef` `ToOracle` formatting and named-card tables live in a separate `-O0` precompiled Lake library (`Mtg.Engine.CardPrint`) outside `CardBase`/`CardModel`: [`ExprPrint.lean`](../Mtg/Engine/Card/ExprPrint.lean) (with `printObjectPredParts` factored via `PredPartAcc` and `@[noinline]` helpers), parallel [`CostManaPrint.lean`](../Mtg/Engine/Card/CostManaPrint.lean) and [`TargetTriggerPrint.lean`](../Mtg/Engine/Card/TargetTriggerPrint.lean) (with `TriggerPattern.renderClause` factored into `@[noinline]` domain helpers), [`PrintOracle/Helpers.lean`](../Mtg/Engine/Card/PrintOracle/Helpers.lean) (narrowed off `Card.TriggeredAbility`, with `printMoveZone` and `ModalSpec.modalHeader` factored into `@[noinline]` domain helpers), [`PrintOracle/RuleHelpers.lean`](../Mtg/Engine/Card/PrintOracle/RuleHelpers.lean) (with `printRuleModOne`, `eventPrefixPattern`, `renderCostReduction`, and `renderDynamicModifyPT` factored into `@[noinline]` domain helpers), parallel [`PrintOracle/Instruction.lean`](../Mtg/Engine/Card/PrintOracle/Instruction.lean) (with `printInstructionWithCore` and `printReplSpecCore` factored into `@[noinline]` domain helpers) and [`PrintOracle/Abilities.lean`](../Mtg/Engine/Card/PrintOracle/Abilities.lean) (importing `Card.TriggeredAbility` directly), thin [`PrintOracle.lean`](../Mtg/Engine/Card/PrintOracle.lean), [`CardDefPrint.lean`](../Mtg/Engine/Card/CardDefPrint.lean) (`PrintedStat`/`DeckLimit` `ToOracle`, `renderFullOracle`, `summary`, `abilitiesText`, `abilityOracleLines`, `ptString`/`formatPowerToughness`, `basicLandReminderLines`/`isKeywordRestatement`, `renderSpellEffectLines`/`renderSpellAbilityLines`/`spellLines`/`subFaceSummaryLines`, `faceModellingError?`/`modellingError?`), and [`NamedCards.lean`](../Mtg/Engine/Card/NamedCards.lean). Standalone cross-module `deriving instance Repr` for `Card/*` AST types up through `CardDef` alongside `firstDiff` and `oracleRoundtripDiff` live in the dedicated non-precompiled `-O0` library `Mtg.Engine.CardRepr` ([`CardRepr.lean`](../Mtg/Engine/Card/CardRepr.lean), keeping only `CardSubtype`'s compact custom `Repr` and small leaf-enum `Repr` instances in `TypeLine`/`Color`/`Mana`/`Turn`/`Zone`), imported only by [`Mtg/OracleRoundtrip.lean`](../Mtg/OracleRoundtrip.lean) and non-precompiled [`Proofs/ParserText.lean`](../Mtg/Engine/Proofs/ParserText.lean) so it stays off `ParseOracle → Card → Catalog → Fixture → Tests` and Windows double-compile. Neither `Mtg.Engine.CardBase`, `Mtg.Engine.CardModel`, `Mtg.Engine.GameData`, `Mtg.Engine.GameCore`, nor Stage 1–5 parser modules (`TextScan` through `ParagraphClass`) import `CardPrint` or `CardRepr`; outside `CardPrint` itself, only [`ParseOracle.lean`](../Mtg/Engine/Card/ParseOracle.lean) (which imports `CardDefPrint`), `Card.lean`, the printing/named-card sites in `Mtg.Engine.Game` (`ManaAbilities/PlainTap.lean`, `ActivationCosts.lean`, `Casting.lean`, `Pumps.lean`, `CastSpell.lean`, `Tokens.lean`, `Interpreter/InstrStep.lean`, `ResolutionChoices/Option.lean`), `Mtg/Demo/Render.lean`, `Mtg/OracleRoundtrip.lean`, and `Tests/CardGuards.lean`/`CardGuards.lean` / `Tests/CardModelGuards.lean` import `CardPrint` directly.
- **Constructor budget**: Every `inductive` type under `Mtg/Engine/Card/` stays under a `< 100`-constructor budget (well below Lean 4's `LeanMaxCtorTag = 243`), keeping large domains stratified into focused sub-enums in [`ExprTypes.lean`](../Mtg/Engine/Card/ExprTypes.lean), [`Expr.lean`](../Mtg/Engine/Card/Expr.lean), [`AbilityTypes.lean`](../Mtg/Engine/Card/AbilityTypes.lean), [`Ability.lean`](../Mtg/Engine/Card/Ability.lean), and [`TriggerPattern.lean`](../Mtg/Engine/Card/TriggerPattern.lean).

---

## Layer 0: Shared CR Primitives

- **Turn, Zone, and Interned `TypeLine` primitives**: [`Turn.lean`](../Mtg/Engine/Turn.lean) defines `Step`, `Phase`, `StepOrPhase`, `TurnRef`, `PhaseRef`, and `StepAnchor`; [`Zone.lean`](../Mtg/Engine/Zone.lean) defines player-instantiated `Zone`; [`TypeLine.lean`](../Mtg/Engine/TypeLine.lean) defines `CardType`, `Supertype`, unified [`SubtypeCategory`](../Mtg/Engine/TypeLine.lean), and interned [`CardSubtype`](../Mtg/Engine/TypeLine.lean) (`structure CardSubtype where id : UInt16` indexing the single-source-of-truth [`subtypeEntries`](../Mtg/Engine/TypeLine.lean) table with [`CardSubtype.Valid`](../Mtg/Engine/TypeLine.lean), bounds-proven [`CardSubtype.entry`](../Mtg/Engine/TypeLine.lean), named constants constructed via indexed `subtypeNameChunks` `List.mem_of_getElem?` witnesses without local parser extensions, proof-carrying [`CardSubtype.ofName`](../Mtg/Engine/TypeLine.lean), checked [`CardSubtype.ofName?`](../Mtg/Engine/TypeLine.lean) and [`CardSubtype.ofOracle?`](../Mtg/Engine/TypeLine.lean), concise custom `Repr`, and CR 305.6–7 basic-land helpers [`CardSubtype.basicLandManaColor?`](../Mtg/Engine/TypeLine.lean) / [`CardSubtype.isBasicLandType`](../Mtg/Engine/TypeLine.lean)).
- **Shared CR value enums ([`Primitives.lean`](../Mtg/Engine/Card/Primitives.lean))**:
  - [`ZoneKind`](../Mtg/Engine/Card/Primitives.lean) (owner-parametric counterpart of `Zone`: `.library`, `.hand`, `.battlefield`, `.graveyard`, `.stack`, `.exile`, `.command`, `.ante`, `.outside`) and [`ZoneVerb`](../Mtg/Engine/Card/Primitives.lean) (`.cast`, `.draw`, `.discard`, `.mill`, `.sacrifice`, `.destroy`, `.exile`, `.counter`, `.resolve`, `.put`, `.returnToHand`, `.shuffleIntoLibrary`, `.playLand`).
  - [`LibraryPosition`](../Mtg/Engine/Card/Primitives.lean) (concrete `.top`, `.bottom`, `.fromTop`, `.shuffledIn`), [`PermanentDesignationTag`](../Mtg/Engine/Card/Primitives.lean) / [`PermanentDesignation`](../Mtg/Engine/Card/Primitives.lean) (`.ringBearer`, `.goaded`, `.prepared`, `.harnessed`), and [`PlayerDesignation`](../Mtg/Engine/Card/Primitives.lean) (`.citysBlessing`, `.enduringStory`).
  - [`CostKind`](../Mtg/Engine/Card/Primitives.lean) (cost-payment cause tags), [`ReplacementTier`](../Mtg/Engine/Card/Primitives.lean), [`SetOrAdd`](../Mtg/Engine/Card/Primitives.lean), and compositional Layer 4/5 modifiers [`TypeSetMod`](../Mtg/Engine/Card/Primitives.lean) (implementing CR 305.7 / 205.3m land-only subtype replacement in `TypeSetMod.apply`) and [`ColorSetMod`](../Mtg/Engine/Card/Primitives.lean).
- **Derived functorial Layer 3 text changes ([`Primitives.lean`](../Mtg/Engine/Card/Primitives.lean) & [`TextChangeDerive.lean`](../Mtg/Engine/Card/TextChangeDerive.lean))**: [`TextChange`](../Mtg/Engine/Card/Primitives.lean) and the [`HasTextChange`](../Mtg/Engine/Card/Primitives.lean) typeclass (`applyTextChanges : Array TextChange → α → α`) keep their leaf semantic instances handwritten—the instances in [`Primitives.lean`](../Mtg/Engine/Card/Primitives.lean) for [`CardSubtype`](../Mtg/Engine/TypeLine.lean), [`Color`](../Mtg/Engine/Color.lean), [`ColorSet`](../Mtg/Engine/Color.lean), [`TypeSetMod`](../Mtg/Engine/Card/Primitives.lean), and [`ColorSetMod`](../Mtg/Engine/Card/Primitives.lean) (plus container combinators for `Option`, `Array`, `List`, and `Prod`) perform CR 612.2 / 613.1c creature-type and color-word substitution by value, while the instance for [`ManaOutput`](../Mtg/Engine/Card/ManaTypes.lean) in [`ManaTypes.lean`](../Mtg/Engine/Card/ManaTypes.lean) stays a handwritten identity because mana symbols are not color words (CR 107.4 / 612.2). Structural traversal instances across the AST inductives and structures (`ManaTypes` predicates/restrictions, `ManaSpec`, `ExprTypes`, `Expr`, `Targeting`, `Cost`, `Keywords`, `KeywordExpand`, `TriggerPattern`, the non-mutual leaf types in [`AbilityTypes.lean`](../Mtg/Engine/Card/AbilityTypes.lean), the `GrantedAbility`–`StaticAbility` mutual block in [`Ability.lean`](../Mtg/Engine/Card/Ability.lean), and [`SpellAbility`](../Mtg/Engine/Card/Ability.lean)) are generated via `deriving HasTextChange` ([`TextChangeDerive.lean`](../Mtg/Engine/Card/TextChangeDerive.lean)), automatically covering every field and nested container.
- **Counters ([`Counter.lean`](../Mtg/Engine/Card/Counter.lean))**: [`CounterKind`](../Mtg/Engine/Card/Counter.lean) (covering all CR 122.1b keyword counters alongside `+1/+1`, `-1/-1`, loyalty, lore, stun, shield, time, fade, defense, peace, promotion, etc.) and [`CounterBag`](../Mtg/Engine/Card/Counter.lean) (`Array (CounterKind × Nat)`).
- **Evaluated mana types ([`ManaTypes.lean`](../Mtg/Engine/Card/ManaTypes.lean))**: [`ManaType`](../Mtg/Engine/Card/ManaTypes.lean), [`ManaOutput`](../Mtg/Engine/Card/ManaTypes.lean), [`SpellRiderSpec`](../Mtg/Engine/Card/ManaTypes.lean) (`.cantBeCountered`, `.gainsHaste`, `.entersWithPlusOneCounters`), [`ManaObjectPred`](../Mtg/Engine/Card/ManaTypes.lean), [`ManaAbilityPred`](../Mtg/Engine/Card/ManaTypes.lean), [`ManaSpend`](../Mtg/Engine/Card/ManaTypes.lean), and [`ManaSpendRestriction`](../Mtg/Engine/Card/ManaTypes.lean) (`onlyForSpells`, `onlyForAbilities`, `onlyForSpellsOrAbilities`, `cantSpendOnSpells`, `notFromZone`), stored directly on [`ManaUnit`](../Mtg/Engine/Mana.lean) (`restriction` and `riders`).

---

## Layer 1: Pure Expression Algebra (`Card/ExprTypes.lean`, `Card/Expr.lean`, `Card/ExprTraverse.lean`)

Non-mutual Layer-1 leaf types (`VarId` through `ObjectCategory`) live in [`ExprTypes.lean`](../Mtg/Engine/Card/ExprTypes.lean), ahead of [`Expr.lean`](../Mtg/Engine/Card/Expr.lean), which defines the mutually recursive pure, side-effect-free query language shared across targeting, costs, static abilities, trigger patterns, conditions, and one-shot instructions, with a total traversal companion in [`ExprTraverse.lean`](../Mtg/Engine/Card/ExprTraverse.lean) and decoupled `-O0` `ToOracle` rendering in [`ExprPrint.lean`](../Mtg/Engine/Card/ExprPrint.lean) (`Mtg.Engine.CardPrint`).

- **Lexical slots, keyword tags & scalar operators ([`ExprTypes.lean`](../Mtg/Engine/Card/ExprTypes.lean))**: [`VarId`](../Mtg/Engine/Card/ExprTypes.lean) identifies an earlier bound step's post-replacement outcome (CR 608.2c / 614.6); [`SimpleKeyword`](../Mtg/Engine/Card/ExprTypes.lean) (stratified via [`MechanicKeyword`](../Mtg/Engine/Card/ExprTypes.lean)) defines unit CR 702 keywords shared between [`KeywordAbility`](../Mtg/Engine/Card/Keywords.lean) and [`KeywordTag`](../Mtg/Engine/Card/ExprTypes.lean) (`.simple (k : SimpleKeyword) | .param (k : ParamKeywordTag)`), while [`CountedKeyword`](../Mtg/Engine/Card/ExprTypes.lean) factors `Nat`-counted keywords across `KeywordAbility.counted` and `ParamKeywordTag.counted`; `CmpOp` (`eq`, `ne`, `lt`, `le`, `gt`, `ge`), `ArithOp` (`add`, `sub`, `mul`, `divFloor`, `max`, `min`), and `AggOp` (`count`, `sum`, `max`, `min`, `countDistinct`) compose numeric queries.
- **Mutual expression core (`PlayerFilter`–`ValueExpr` in [`Expr.lean`](../Mtg/Engine/Card/Expr.lean))** with single-tuple `BEq` projections derived from `PlayerFilter` (and single-tuple `Repr` projections in `-O0` [`CardRepr.lean`](../Mtg/Engine/Card/CardRepr.lean)):
  - **[`PlayerFilter`](../Mtg/Engine/Card/Expr.lean), [`PlayerPred`](../Mtg/Engine/Card/Expr.lean), & [`PlayerExpr`](../Mtg/Engine/Card/Expr.lean)**: `.you`, `.activePlayer`, `.defendingPlayer`, `.monarch` (CR 726), `.target`, `.controllerOf`, `.ownerOf`, `.triggerPlayer` (roles including `giftOpponent`), `.stepPlayers`, `.matching` (relation × `PlayerPred`, including `.isSeat` for expanded `forEach?` slots, `.thatPlayer` for anaphoric references, and `.matchesExpr`), and `.chosenBy`.
  - **[`ObjectPred`](../Mtg/Engine/Card/Expr.lean), [`ObjectFilter`](../Mtg/Engine/Card/Expr.lean), & [`ObjectExpr`](../Mtg/Engine/Card/Expr.lean)**:
    - *Characteristics (CR 109.3 / 613)*: `.all`, `.any`, `.not`, `.hasType`, `.hasSupertype`, `.hasSubtype` (literal, `.chosenOnSource`, `.fromStep`), `.hasColor` (literal, `.chosenOnSource`, `.commanderIdentity`), `.colorCount`, `.named`, `.hasKeyword` ([`KeywordTag`](../Mtg/Engine/Card/ExprTypes.lean)), `.stat`, `.statParity`.
    - *Status & identity*: `.isToken`, `.isFaceDown`, `.isCopy`, `.isCommander`, `.isKind` ([`ObjectCategory`](../Mtg/Engine/Card/ExprTypes.lean): `.card` CR 108.2/111.6, `.permanentCard` CR 110.4a/111.6, `.spell` CR 112.1), `.tapped`, `.phasedOut`, `.combatRole`, `.hasDesignation`, `.counterCount`, `.chosenAnchorIs`.
    - *Relations & event/cast history*: `.sameAs`, `.otherThan`, `.controlledBy`, `.ownedBy`, `.attachedTo`, `.hasAttachment`, `.targets`, `.shares`, `.wasCast`, `.castFrom`, and `.history` ([`ObjectHistoryPred`](../Mtg/Engine/Card/Expr.lean): `.enteredThisTurn`, `.attackedThisTurn`, `.dealtDamageThisTurn` with `thisTurnOnly` and [`RecipientFilter`](../Mtg/Engine/Card/Expr.lean), `.wasDealtDamageThisTurn`, `.receivedCounterThisTurn`, `.putIntoGraveyardFromBattlefieldThisTurn`).
    - *`ObjectExpr` sets*: `.this`, `.target`, `.allTargets`, `.attachedHost`, `.triggerSubject`, `.targetsOf`, `.stepObjects`, `.linkedExile`, `.costPaidObjects`, `.inZones`, `.topOfLibrary`, `.extremum`, `.filter`, `.union`, `.diff`.
  - **[`ValueExpr`](../Mtg/Engine/Card/Expr.lean)**: `.const`, `.chosenX`, `.eventAmount`, `.objectStat`, `.counterCount`, `.aggregate` (incl. `countDistinct`), `.basicLandTypeCount` (Domain), `.cardTypeCount` (Delirium), `.subtypeCount`, `.colorCountAmong`, `.playerMetric` ([`PlayerMetric`](../Mtg/Engine/Card/ExprTypes.lean)), `.maxControlled`, `.manaSymbols`, `.manaSpent`, `.stepMetric` (`movedCount`, `createdCount`, `damageDealt`, `excessDamage`, `lifeChanged`, `countersChanged`, `sumPower`, `chosenNumber`), `.chosenNumberOnSource`, `.binary`.
- **Symbolic library positions, conditions, durations & total traversals**:
  - [`LibraryPosSpec`](../Mtg/Engine/Card/Expr.lean) (`.top`, `.bottom`, `.bottomRandom`, `.fromTop ValueExpr`, `.shuffledIn`).
  - [`Condition`](../Mtg/Engine/Card/Expr.lean) (`.cmp`, `.exists`, `.forAll`, `.allShare`, `.playerPred`, `.castPred` over [`CastContextPred`](../Mtg/Engine/Card/ExprTypes.lean), `.turnHistory` over [`EventHistoryPred`](../Mtg/Engine/Card/Expr.lean) + [`EventPattern`](../Mtg/Engine/Card/Expr.lean), `.stepSucceeded`, `.duringStep`, `.duringPhase`, `.isYourTurn`, `.isNight`, `.all`, `.any`, `.not`).
  - [`DurationExpr`](../Mtg/Engine/Card/Expr.lean) (1-to-1 with runtime [`EffectDuration`](../Mtg/Engine/Game/Event/Specs.lean): `.untilEndOfTurn`, `.untilEndOfCombat`, `.untilEndOfStepOrPhase`, `.untilStepOrPhase`, `.untilNextTurnOf`, `.untilEndOfNextTurnOf`, `.whileControlledBy`, `.untilLeavesBattlefield`, `.whileHasCounter`, `.whilePlayerHasCounter`, `.whileInZone`—with `.whileInZone _ .battlefield` evaluating to `EffectDuration.whileSourceOnBattlefield`—`.whileTapped`, `.indefinite`).
  - [`ExprFold`](../Mtg/Engine/Card/ExprTraverse.lean) and [`ExprTransform`](../Mtg/Engine/Card/ExprTraverse.lean) (in [`ExprTraverse.lean`](../Mtg/Engine/Card/ExprTraverse.lean)): total structural fold and rewrite traversals across the Layer-1 expression AST (with leaf/node hooks including `onObjectPred`, `onEventHistoryPred`, `onSubtypeRef`, `onColorRef`, and `onParityRef`), reused by `Condition.mentionsTarget`, `TargetDomain.substituteForEach`, [`Layers/LkiHelpers.lean`](../Mtg/Engine/Game/Layers/LkiHelpers.lean) keyword and P/T dependency queries, parser expression rewriters, [`Interpreter.lean`](../Mtg/Engine/Game/Interpreter.lean) transforms, and [`AstFold.lean`](../Mtg/Engine/Card/AstFold.lean) / [`AstTransform.lean`](../Mtg/Engine/Card/AstTransform.lean).
- **Canonical printing (`Mtg.Engine.CardPrint`)**: [`PrintCtx`](../Mtg/Engine/Card/ExprPrint.lean) and [`ToOracle`](../Mtg/Engine/Card/ExprPrint.lean) (in `-O0` [`ExprPrint.lean`](../Mtg/Engine/Card/ExprPrint.lean)) provide context-aware Oracle rendering across every AST layer.

---

## Layer 2: Targeting, Costs, Mana, and Tokens

### Targeting (`Card/Targeting.lean`)

Every instance of the word `"target"` in Oracle text corresponds to one [`TargetSlot`](../Mtg/Engine/Card/Targeting.lean) (CR 115.1):

```lean
inductive DivisionKind where
  | damage | counters (kind : CounterKind)

inductive GroupTargetConstraint where
  | totalManaValueAtMost (cap : ValueExpr)
  | shareCharacteristic (char : SharedCharacteristic)
  | distinctControllers | distinctNames | distinctCardTypes

inductive TargetDomain where
  | object (zones : ZoneSetSpec) (pred : ObjectPred)
  | player (filter : PlayerFilter)
  | anyTarget (pred : RecipientPred := .any) -- CR 115.4
  | stackAbility (controller : PlayerFilter := .you) (sourcePred : ObjectPred := .anyObject) -- CR 115.5
  | anyOf (domains : Array TargetDomain)

structure TargetSlot where
  domain : TargetDomain
  count : CountRange := .exact 1
  division? : Option (DivisionKind × ValueExpr) := none        -- CR 601.2d
  groupConstraint? : Option GroupTargetConstraint := none      -- CR 115.3 / 601.2c / 608.2b
  forEach? : Option PlayerFilter := none                       -- per-seat expansion
  altDomainIf? : Option (Condition × TargetDomain) := none     -- e.g. Teamwork / Kicker override

structure TargetSpec where
  slots : Array TargetSlot := #[]
  crossSlotConstraints : Array CrossSlotConstraint := #[]      -- .distinct or .group across slots
```

Oracle wording renders canonically via [`TargetSlot.renderOracle`](../Mtg/Engine/Card/TargetTriggerPrint.lean), `ToOracle TargetSpec`, and [`TargetSpec.announcedPosNoun`](../Mtg/Engine/Card/TargetTriggerPrint.lean) in `-O0` `Mtg.Engine.CardPrint` (zero stored noun strings).

### Costs (`Card/Cost.lean`)

[`CostSpec`](../Mtg/Engine/Card/Cost.lean) (`items : Array CostItem`, `bindVar? : Option VarId`) unifies activation, ward, additional, alternative, and resolution-time optional/`unlessPays` costs (CR 118). Its [`CostItem`](../Mtg/Engine/Card/Cost.lean) syntax maps onto [`CostKind`](../Mtg/Engine/Card/Primitives.lean) event-cause tags via [`CostItem.costKind?`](../Mtg/Engine/Card/Cost.lean):

| `CostItem` Constructor | `CostKind` Emission | Notes |
| :--- | :--- | :--- |
| `.mana ManaCost` | `.mana` | Standard mana cost |
| `.loyalty LoyaltySymbol` | `.loyalty` | [`LoyaltySymbol`](../Mtg/Engine/Card/Cost.lean); [`CostSpec.netLoyaltyDelta`](../Mtg/Engine/Card/Cost.lean) combines multi-loyalty costs per CR 606.5 |
| `.tapSelf` / `.untapSelf` | `.tap` / `.untap` | CR 701.26 |
| `.tapObjects count filter` | `.tap` | Covers `.count`, `.anyNumber`, `.totalPowerAtLeast` (Crew CR 702.122, Teamwork CR 702.194) |
| `.payLife ValueExpr` / `.payAnyLife` | `.life` | CR 118.3b / 119.4 (fixed/dynamic or arbitrary life payment) |
| `.sacrifice count what` | `.sacrifice` | CR 701.21 (`SelfOrFilter`) |
| `.discard count what` | `.discard` | CR 701.9 (`DiscardCostTarget`: `.self`, `.hand`, `.random`, `.matching`) |
| `.exile count zones what isCollectEvidence` | `.collectEvidence` / `.exile` | Supports `totalManaValueAtLeast` (CR 701.59) and `totalManaSymbolsAtLeast` |
| `.removeCounters count kind? fromObj` | `.removeCounters` | Any or specific `CounterKind` |
| `.putCounters count kind target` | `.putCounters` | `CounterCostTarget` (`.self`, `.filter`, `.payer`) |
| `.returnToHand count what` | `.returnToHand` | Returns to owner's hand (e.g. Sneak CR 702.190a, Beam me up CR 702.196a) |
| `.putOnLibrary count zones what pos` | `.putOnLibrary` | Puts a card/permanent on library (e.g. bottom of owner's library) |
| `.behold CardSubtype` | `.behold` | CR 701.4 |
| `.reveal count filter` | `.reveal` | CR 701.20 (reveal matching card(s) from hand) |
| `.waterbend ValueExpr` | `.waterbend` | CR 701.67 |
| `.havePlayerDraw who count` | *(none)* | Resolution-time `unless` cost (`costKind? = none`) |
| `.havePlayerGainLife who amount` | `.life` | Alternative/additional opponent life-gain cost (CR 118.9 / 119.7) |
| `.forage` | *(none)* | CR 701.61 (`costKind? = none`; exile 3 graveyard cards or sacrifice a Food) |
| `.unattach count filter fromObj` | `.unattach` | CR 701.3 (unattach matching Equipment as a cost) |
| `.or choices` | *(chosen branch)* | CR 118.8 / 601.2b disjunctive cost choice (`costKind? = none`) |

Keyword-specific `CostKind` tags (`convoke`, `ward`, `teamwork`, `cycle`) are emitted by their respective keyword payment pipelines, while additional tags (`delve`, `emerge`, `casualty`, `bargain`) are reserved in `Primitives.lean`. [`AdditionalCostSpec`](../Mtg/Engine/Card/Cost.lean) and [`AlternativeCostSpec`](../Mtg/Engine/Card/Cost.lean) wrap `CostSpec` for spell casting and keyword expansion, with canonical Oracle rendering and notation formatting (`CostSpec.toNotation`, `ToOracle`) in [`CostManaPrint.lean`](../Mtg/Engine/Card/CostManaPrint.lean).

### Symbolic Mana Production (`Card/ManaSpec.lean`)

[`ManaSpec.lean`](../Mtg/Engine/Card/ManaSpec.lean) models printed mana-producing abilities above `Expr.lean`:

- [`ManaPoolPalette`](../Mtg/Engine/Card/ManaSpec.lean): `.explicit`, `.anyColor`, `.chosenColorOnSource`, `.commanderColorIdentity`, `.colorsAmong`, `.typesLandsCouldProduce` (CR 106.7).
- [`ManaSpec`](../Mtg/Engine/Card/ManaSpec.lean): `.sequence`, `.oneOf`, `.combination`, `.colorAmong (palette) (includeColorless : Bool := false)` (distinguishing *"any color"* from *"any type"*).
- [`ManaProductionSpec`](../Mtg/Engine/Card/ManaSpec.lean) bundles `spec`, `restriction : Option ManaSpendRestriction`, `riders : Array SpellRiderSpec`, and `damageYou`, with canonical Oracle printing in [`ManaProductionSpec.toOracleSentence`](../Mtg/Engine/Card/CostManaPrint.lean).

### Tokens (`Card/AbilityTypes.lean`, `Card/Ability.lean` & `Card/Token.lean`)

[`TokenSpec`](../Mtg/Engine/Card/Ability.lean) unifies all token creation across spells, activated abilities, triggered abilities, and Saga chapters (with helper constructors in [`Token.lean`](../Mtg/Engine/Card/Token.lean) and canonical `ToOracle` in [`PrintOracle.lean`](../Mtg/Engine/Card/PrintOracle.lean)):

- `.predefined (kind : PredefinedToken) (mods : Array CopyModification)` ([`PredefinedToken`](../Mtg/Engine/Card/AbilityTypes.lean)): CR 111.10a–x predefined tokens (`.treasure`, `.food`, `.gold`, `.walker`, `.shard`, `.clue`, `.blood`, `.powerstone`, `.incubator` with back face *"Phyrexian Token"*, `.cursedRole`, `.monsterRole`, `.royalRole`, `.sorcererRole`, `.virtuousRole`, `.wickedRole`, `.youngHeroRole`, `.map`, `.junk`, `.lander`, `.mutagen`, `.vibranium`, `.heartwood`, plus Mystery Booster 2 playtest `.questingRole`), with optional CR 111.10 sentence-3 `CopyModification` overrides and additions.
- `.custom` [`CustomTokenSpec`](../Mtg/Engine/Card/Ability.lean): dynamic `ValueExpr` power/toughness, `Array CardSubtype`, `Array KeywordAbility`, and `Array GrantedAbility` for CR 111.11 custom tokens.
- `.copyOf (ref : ObjectExpr) (mods : Array CopyModification)`: [`CopyModification`](../Mtg/Engine/Card/Ability.lean) covers CR 707.9 overrides (including P/T override stripping P/T-setting CDAs per CR 707.9d, added supertypes/types/subtypes/colors/keywords/abilities, creature-subtype replacement, and removed supertypes).

---

## Layer 3: Unified One-Shot `Instruction` AST & `Effect`

[`Instruction`](../Mtg/Engine/Card/Ability.lean) pairs action wrappers aligned with the [`RulesEvent`](../Mtg/Engine/Game/Event/Rules.lean) families with compositional control-flow combinators:

| `RulesEvent` Family | `Instruction` Constructor & Sub-Family | Coverage |
| :--- | :--- | :--- |
| `ZoneEvent.moved` | `.moveZone objs dest verb mods` | Destroy, exile (incl. CR 610.3 `.exileUntilLeaves`), sacrifice, bounce, reanimate, put onto battlefield (tapped/attacking/attached/with counters), library placement, discard, mill; zone destination owners and selection choosers share [`DestOwnerSpec`](../Mtg/Engine/Card/AbilityTypes.lean). |
| `ZoneEvent.created` | `.create op` (`CreateOp`: `.tokens`, `.emblem`, `.conjure`, `.populate`) | Token batches, command-zone emblems, MBA conjured non-token cards, and CR 701.36 Populate (`ZoneEvent.ceasedToExist` is SBA-only, CR 704.5d–e). |
| `PermanentEvent` | `.permanent op` (`PermanentOp`: `.setTapped`, `.tapOrUntap`, `.modifyCounters`, `.attach`, `.attachToPlayer`, `.transform`, `.turnFaceUp`, `.phaseOut`, `.setDesignation`, `.removeFromCombat`, `.noteActivationManaType`, `.assimilate`, `.reselectAttackTarget`, `.shareKeywords`, `.monstrosity`, `.regenerate`, `.detain`, `.evolve`) | Tap/untap (incl. interactive tap-or-untap), counter modification (incl. `copyMissingKeywords`, `distribute`, `putAnotherOfChosen`), permanent/player attachment, transform, face-up, phase out, designations, combat removal, noted mana types, Assimilate (CR 701.72), attack reselection, keyword sharing, Monstrosity (CR 701.37), Regenerate (CR 701.19), Detain (CR 701.35), and Evolve (CR 702.100). |
| `DamageEvent` | `.damage op` (`DamageOp`: `.deal`, `.fight`) | Targeted, mass, divided, excess-tracked, and scaled damage; two-way fight and one-way bite. |
| `LifeEvent` | `.life op` (`LifeOp`: `.gain`, `.lose`, `.set`) | Life gain, life loss, drain, and life-total setting. |
| `PlayerEvent` | `.player op` ([`PlayerOp`](../Mtg/Engine/Card/AbilityTypes.lean): `.drawCards`, `.scry`, `.surveil`, `.fateseal`, `.inspectLibrary`, `.searchLibrary`, `.reveal`, `.shuffle`, `.addMana`, `.emptyManaPool`, `.proliferate`, `.bolster`, `.temptWithRing`, `.explore`, `.amass`, `.connive`, `.empowerPlaneswalker`, `.discover`, `.setStatus`, `.choose`, `.giveCounters`, `.removeCounters`, `.secretNumberBid`, `.flipCoin`, `.rollDie`) | Declarative library inspection/partitioning, tutors, mana production/emptying, keyword actions (CR 701.29 Fateseal, 701.34 Proliferate, 701.39 Bolster, 701.44 Explore, 701.57 Discover, etc.), player counters, secret bidding, coin flipping (CR 705), die rolling (CR 706), Monarch (CR 726), and win/lose-game (CR 104.2). |
| `TurnEvent` | `.turn op` (`TurnOp`: `.extraTurn`, `.extraPhase`, `.extraStep`, `.endPhase`, `.endTurn`, `.skipTurns`) | Extra turns, extra combat/main phases, extra steps, ending a phase or turn (CR 725), and skipping turns (CR 614.10). |
| `StackObjectEvent` / `CastEvent` | `.stack op` (`StackOp`: `.counterStack`, `.copyStackObject`, `.chooseNewTargets`, `.mayCastOrPlay`, `.setChosenX`, `.demonstrateCopy`, `.createNamedCopyAndMayCast`) | Counterspells (incl. exile/free-cast/battlefield follow-ups), stack copies (incl. `nonlegendary`/`enterMods?`), retargeting, mid-resolution/impulse casts (`GrantPlayPermSpec`), `X` modification, Demonstrate (CR 702.144), and CR 707.13 named card-copy casting. |
| `ContinuousEffectEvent` / `DelayedTriggerEvent` | `.installEffect op` (`InstallEffectOp`: `.applyContinuous`, `.applyRule`, `.applyReplacement`, `.createDelayedTrigger`) | Timed/indefinite continuous effects, player/game rules (incl. turn control CR 724), temporary replacements/preventions, and delayed triggers (CR 603.7). |
| `TriggerQueueEvent` | `.queueReflexiveTrigger whenDone` | `"When you do"` reflexive triggers (CR 603.12). |
| **Combinators** | `.noop`, `.seq`, `.bind var step cont`, `.ifCond`, `.optional who cost? onYes onNo maxTimes`, `.unlessPays`, `.chooseModes spec`, `.forEach iter var body` | Sequencing, CR 608.2c/614.6 lexical binding over post-replacement `RulesEvent` slices, branching, CR 118.12/118.12a resolution-time costs, unified [`ModalSpec`](../Mtg/Engine/Card/Ability.lean) modes (incl. `altCountIf?` and `unusedEver`), and APNAP iteration. |

*(Turn-based `CombatEvent` has no standalone `Instruction` wrapper; one-shot `"put onto the battlefield attacking"` lives on `MoveMods` and fight/bite lives on `DamageOp.fight`.)*

[`Effect`](../Mtg/Engine/Card/Ability.lean) pairs `targets : TargetSpec` with `body : Instruction`. All derived queries in [`Effect.lean`](../Mtg/Engine/Card/Effect.lean) are computed purely from those fields:
- [`Effect.targetPreference`](../Mtg/Engine/Card/Effect.lean) & [`Effect.isPreferredDefaultMode`](../Mtg/Engine/Card/Effect.lean)
- [`Effect.classifyForAgent`](../Mtg/Engine/Card/Effect.lean) (`SpellCastKind` in [`SpellResolution.lean`](../Mtg/Engine/Card/SpellResolution.lean)) & [`Effect.classifyAbilityForAgent`](../Mtg/Engine/Card/Effect.lean)
- [`Effect.doesNothingAsTrigger`](../Mtg/Engine/Card/Effect.lean), [`Effect.hasOwnTargets`](../Mtg/Engine/Card/Effect.lean), [`Effect.usesCostPaidObjects`](../Mtg/Engine/Card/Effect.lean) (built on `AstFold`), and canonical [`Effect.toOracle`](../Mtg/Engine/Card/PrintOracle.lean)

---

## Layer 4: CR 113.3 Four-Category Abilities, Keywords, and `CardDef`

Non-mutual ability leaf definitions (`ActivationTiming`, `ActivationCostReduction`, `ActivationMechanicTag`, `PredefinedToken`, `DestOwnerSpec`, `PlayerOp`, `CdaSpec`, `RuleModification`, `CostTargetSpec`, `CostModification`, `ForEachSpec`, etc.) live in [`AbilityTypes.lean`](../Mtg/Engine/Card/AbilityTypes.lean). Above it, to support granted abilities (`"Creatures you control have '{T}: ...'"`), token abilities, emblems, and reflexive triggers without well-founded recursion blowup, [`Ability.lean`](../Mtg/Engine/Card/Ability.lean) groups its mutually recursive ability and instruction types (`GrantedAbility`, `CustomTokenSpec`, `CopyModification`, `TokenSpec`, `StaticReplacementSpec`, `EmblemSpec`, `CreateOp`, `DelayedTriggerSpec`, `ModalSpec`, `InstallEffectOp`, `Instruction`, `Effect`, `ActivatedAbility`, `TriggeredAbility`, `ContinuousModification`, `StaticAbility`) into one `mutual` block with single-tuple `BEq` projections and derived `HasTextChange` instances from [`TextChangeDerive.lean`](../Mtg/Engine/Card/TextChangeDerive.lean) (while single-tuple `Repr` projections live off `CardModel` and precompiled `CardPrint` in non-precompiled `-O0` [`CardRepr.lean`](../Mtg/Engine/Card/CardRepr.lean)). Parallel [`AstFold.lean`](../Mtg/Engine/Card/AstFold.lean) and [`AstTransform.lean`](../Mtg/Engine/Card/AstTransform.lean) (re-exported by thin [`AstTraverse.lean`](../Mtg/Engine/Card/AstTraverse.lean)) sit immediately above `Ability.lean`, providing total [`AstFold`](../Mtg/Engine/Card/AstFold.lean) (with scope hooks `onKeyword`, `onRecipientExpr`, `skipEffect`, `skipActivated`, `skipTriggered`, `skipDelayed`, and `skipBoundBody`; imported directly by `Effect.lean` and `CardDef.lean` so `CardDef` and `GameCore` never wait on `AstTransform`) and [`AstTransform`](../Mtg/Engine/Card/AstTransform.lean) (with `onRecipientExpr`, `onInstr?`, `onInstrPost`, `onEffect?`, `onActivatedAbility?`, `onTriggeredAbility?`, and `onDelayedTriggerSpec?`) traversals reused across `Effect.usesCostPaidObjects`, `CardDef.manaSpentInterest`, [`PrintOracle/Helpers.lean`](../Mtg/Engine/Card/PrintOracle/Helpers.lean) target-slot tracking, [`TriggerMatch.triggerUsesEventAmount`](../Mtg/Engine/Game/TriggerMatch/Patterns.lean), parser passes (with `DiscourseBind` narrowed directly onto `AstFold` + `AstTransform` off `AstTraverse`), [`SpellTargets.shiftInstrTargetSlots`](../Mtg/Engine/Game/SpellTargets.lean), and the interpreter (`freezeReflexiveTargetEffect` in [`Interpreter/InstrStep.lean`](../Mtg/Engine/Game/Interpreter/InstrStep.lean), `resolveFromStepPred` in [`Interpreter/InstallEffect.lean`](../Mtg/Engine/Game/Interpreter/InstallEffect.lean), and `hasNthResolutionCheck` in [`Interpreter.lean`](../Mtg/Engine/Game/Interpreter.lean)).

### 1. `SpellAbility` (CR 113.3a)

[`SpellAbility`](../Mtg/Engine/Card/Ability.lean) combines the resolving `effect` with spell-level `additionalCosts`:

```lean
structure SpellAbility where
  effect : Effect := {}
  additionalCosts : Array AdditionalCostSpec := #[]
deriving Inhabited, BEq, HasTextChange
```

Spell-casting restrictions and cost modifiers live canonically on `StaticAbility` (`.ruleModifying` / `.costModifier`, CR 113.3d / 604.2), while keyword alternative costs expand through `KeywordAbility.expand`.

### 2. `ActivatedAbility` (CR 113.3b / 602 / 605.1a / 606.2–6)

[`ActivatedAbility`](../Mtg/Engine/Card/Ability.lean) unifies stack activated abilities, CR 605.1a mana abilities (`PlayerOp.addMana` inside `effect.body`), CR 606.2 loyalty abilities, and CR 305.6 intrinsic basic-land mana abilities with fields `cost`, `effect`, `timing` ([`ActivationTiming`](../Mtg/Engine/Card/AbilityTypes.lean)), `activeZones`, `turnLimit?`, `lifetimeLimit?`, `condition?`, `costReductions` ([`ActivationCostReduction`](../Mtg/Engine/Card/AbilityTypes.lean)), and `tag?` ([`ActivationMechanicTag`](../Mtg/Engine/Card/AbilityTypes.lean)).

Key predicates and helpers in [`ActivatedAbility.lean`](../Mtg/Engine/Card/ActivatedAbility.lean):
- [`isLoyaltyAbility`](../Mtg/Engine/Card/ActivatedAbility.lean): detects CR 606.2 loyalty symbols in `cost`.
- [`isCycling`](../Mtg/Engine/Card/ActivatedAbility.lean): identifies cycling/typecycling abilities expanded from `KeywordAbility.cycling`.
- [`isManaAbility`](../Mtg/Engine/Card/ActivatedAbility.lean): enforces all **four CR 605.1a criteria** across every mode of `effect` (not a loyalty ability, no targets, could add mana, and neither cost nor effect moves cards to/from a library).
- [`intrinsicBasicLandMana`](../Mtg/Engine/Card/ActivatedAbility.lean): synthesizes `{T}: Add {M}` for CR 305.6 basic land subtypes.
- [`toOracle`](../Mtg/Engine/Card/PrintOracle.lean): canonical Oracle rendering.

### 3. `TriggeredAbility` & `TriggerPattern` (CR 113.3c / 603 / 605.1b / 715)

[`TriggeredAbility`](../Mtg/Engine/Card/Ability.lean) combines `word`, `pattern`, `grouping`, `interveningIf? : Option Condition` (CR 603.4), `activeZones`, `limit`, and `effect : Effect` (carrying modal branches inside `Instruction.chooseModes`, accessed via [`TriggeredAbility.modalSpec?`](../Mtg/Engine/Card/Trigger.lean) / [`modeEffects`](../Mtg/Engine/Card/Trigger.lean)).

[`TriggerPattern.lean`](../Mtg/Engine/Card/TriggerPattern.lean) defines:
- [`TriggerPattern`](../Mtg/Engine/Card/TriggerPattern.lean) aligned with `RulesEvent`, plus [`BatchGrouping`](../Mtg/Engine/Card/TriggerPattern.lean) (`.perOccurrence` CR 603.2c, `.oncePerBatch` / `.perPlayerInBatch` / `.perSourceInBatch` CR 700.1, and `.counterThreshold` for CR 715.2b Saga chapters), [`TriggerLimit`](../Mtg/Engine/Card/TriggerPattern.lean), and [`PlayerActionTrigger`](../Mtg/Engine/Card/TriggerPattern.lean).
- [`usesLookBack`](../Mtg/Engine/Card/TriggerPattern.lean): structural CR 603.10a–f look-back predicate.
- [`flattenDisjuncts`](../Mtg/Engine/Card/TriggerPattern.lean): distributes outer CR 603.2 `.whenCond` clauses across `.or` disjuncts so each disjunct independently chooses `pre` vs. `post`.
- [`TriggeredAbility.isManaAbility`](../Mtg/Engine/Card/Trigger.lean) (CR 605.1b) and [`TriggeredAbility.chapterNumbers?`](../Mtg/Engine/Card/Trigger.lean) (CR 715.2b/d).

### 4. Stratified `StaticAbility` (CR 113.3d / 604 / 613 / 614–616)

[`StaticAbility`](../Mtg/Engine/Card/Ability.lean) stratifies static abilities by CR domain, backed by domain-scoped supporting enums:

```lean
inductive StaticAbility where
  | characteristicDefining (cda : CdaSpec)
  | continuous (cond? : Option Condition) (scope : ObjectFilter) (mod : ContinuousModification)
  | ruleModifying (cond? : Option Condition) (rule : RuleModification)
  | costModifier (cond? : Option Condition) (appliesTo : CostTargetSpec) (mod : CostModification)
  | replacement (cond? : Option Condition) (spec : StaticReplacementSpec)
  | enchantRestriction (filter : TargetSlot)
```

Supporting non-mutual types in [`AbilityTypes.lean`](../Mtg/Engine/Card/AbilityTypes.lean) include [`CdaSpec`](../Mtg/Engine/Card/AbilityTypes.lean), [`RuleModification`](../Mtg/Engine/Card/AbilityTypes.lean) (over `StaticPlayerRule`, `StaticPlayRule`, `StaticCombatRule`, `StaticTriggerRule`, and `StaticGameRule`), and [`CostTargetSpec`](../Mtg/Engine/Card/AbilityTypes.lean) / [`CostModification`](../Mtg/Engine/Card/AbilityTypes.lean), while mutually recursive [`ContinuousModification`](../Mtg/Engine/Card/Ability.lean) and [`StaticReplacementSpec`](../Mtg/Engine/Card/Ability.lean) stay in [`Ability.lean`](../Mtg/Engine/Card/Ability.lean), with smart constructors in [`StaticAbility.lean`](../Mtg/Engine/Card/StaticAbility.lean) and canonical `ToOracle` in [`PrintOracle.lean`](../Mtg/Engine/Card/PrintOracle.lean).

### 5. Parameterized `KeywordAbility` & Pure Expansion (CR 702)

[`Keywords.lean`](../Mtg/Engine/Card/Keywords.lean) models CR 702 keywords as `Array KeywordAbility` (preserving multiplicity for cumulative keywords like Sunburst, Prowess, Cascade, Exalted, Ward, Toxic, and Affinity):
- Reuses [`SimpleKeyword`](../Mtg/Engine/Card/ExprTypes.lean) (stratified with [`MechanicKeyword`](../Mtg/Engine/Card/ExprTypes.lean) for expansion-mechanic unit keywords such as `intimidate` CR 702.13, `flanking` CR 702.25, `horsemanship` CR 702.31, `provoke` CR 702.39, `bloodthirstX` CR 702.54b, `infect` CR 702.90, `unleash` CR 702.98, `delve` CR 702.66, `storm` CR 702.40, `dethrone` CR 702.105, `ingest` CR 702.115, `training` CR 702.149, `livingMetal` CR 702.161, `ravenous` CR 702.156, `spree` CR 702.172, `forMirrodin` CR 702.163, `jobSelect` CR 702.182, `paradigm` CR 702.192, `increment` CR 702.191, `fuse` CR 702.102, and `riot` CR 702.136) and [`CountedKeyword`](../Mtg/Engine/Card/ExprTypes.lean) (`.counted` for `Nat`-counted keywords such as `hideaway`, `saddle`, `vanishing`, `dredge`, `firebending`, `devour`, `casualty`, `annihilator`, `backup`, `graft`, `modular`, `afterlife` CR 702.135, `bushido` CR 702.45, `soulshift` CR 702.46, `fading` CR 702.32, `bloodthirst` CR 702.54a, `absorb` CR 702.64a, `frenzy` CR 702.68, `poisonous` CR 702.70, `renown` CR 702.112a, `fabricate` CR 702.123, `afflict` CR 702.130, and `rampage` CR 702.23) inside [`KeywordAbility`](../Mtg/Engine/Card/Keywords.lean) (`.simple`, `.counted`, and parameterized/flag constructors including `hexproof`, `ward`, `protection`, `landwalk`, `toxic`, `affinity`, `equip`, `cycling`, `kicker`, `gift`, `flashback`, `morph`, `impending`, `sneak`, `crew`, `teamwork`, `beamMeUp`, `squad`, `multikicker`, `suspend`, `replicate`, `livingWeapon`, `assist`, `demonstrate`, `startYourEngines`, `evoke`, `escape`, `champion`, `overload`, `webSlinging`, `mayhem`, `unearth`, `miracle`, `escalate`, `entwine`, `echo`, `encore`, `bestow`, `partnerLabel`, `partnerWith`, `foretell`, `companion`, `cumulativeUpkeep`, `outlast` CR 702.107, `warp` CR 702.185, `reinforce` CR 702.77, `transfigure` CR 702.71, `transmute` CR 702.53, `scavenge` CR 702.97, and `recover` CR 702.59).
- [`CounterKind.grantedKeyword?`](../Mtg/Engine/Card/Keywords.lean) maps all CR 122.1b keyword counters to their corresponding `KeywordAbility`.
- Pure [`KeywordAbility.expand`](../Mtg/Engine/Card/KeywordExpand.lean) (CR 702.1) lowers any keyword directly into [`ExpandedKeyword`](../Mtg/Engine/Card/KeywordExpand.lean): `activatedAbilities`, `triggeredAbilities`, `staticAbilities`, `specialActions` ([`SpecialActionSpec`](../Mtg/Engine/Card/KeywordExpand.lean) for CR 116.2b Morph), `additionalCosts`, `alternativeCosts`, and `spellInstructions`.

### 6. `CardDef`, `PrintedStat`, `DeckLimit`, and `SubFace`

[`CardDef.lean`](../Mtg/Engine/Card/CardDef.lean) defines the printed card representation from CR 201–212 printed characteristics, `keywords` (CR 702), the four CR 113.3a–d ability containers, and token/face/deck-limit fields:

```lean
inductive PrintedStat where
  | fixed (n : Int)
  | star (addend : Int := 0) -- CR 208.1 / 208.2a

inductive DeckLimit where
  | unlimited
  | maxCopies (n : Nat)      -- CR 100.2a

inductive SubFaceKind where
  | adventure                -- CR 716
  | prepare                  -- CR 723 prepare spell sub-face

structure SubFace where
  kind : SubFaceKind
  name : String
  manaCost : ManaCost := ManaCost.empty
  colorIndicator : Option ColorSet := none
  supertypes : Array Supertype := #[]
  types : Array CardType := #[.sorcery]
  subtypes : Array CardSubtype := #[]
  keywords : Array KeywordAbility := #[]
  spellAbility : Option SpellAbility := none
  staticAbilities : Array StaticAbility := #[]

structure CardDef where
  name : String
  manaCost : ManaCost := ManaCost.empty
  colorIndicator : Option ColorSet := none
  supertypes : Array Supertype := #[]
  types : Array CardType := #[]
  subtypes : Array CardSubtype := #[]
  isToken : Bool := false
  power : Option PrintedStat := none
  toughness : Option PrintedStat := none
  loyalty : Option Int := none
  defense : Option Nat := none
  handModifier : Option Int := none
  lifeModifier : Option Int := none
  keywords : Array KeywordAbility := #[]
  spellAbility : Option SpellAbility := none
  activatedAbilities : Array ActivatedAbility := #[]
  triggeredAbilities : Array TriggeredAbility := #[]
  staticAbilities : Array StaticAbility := #[]
  otherFace : Option CardDef := none
  subFaces : Array SubFace := #[]
  deckLimitOverride : Option DeckLimit := none
```

[`CardDef.faceModellingError?`](../Mtg/Engine/Card/CardDefPrint.lean) (and [`CardDef.modellingError?`](../Mtg/Engine/Card/CardDefPrint.lean) in `Mtg.Engine.CardPrint`) validates parsed card faces (including triggered-ability active zones, modal arity, and non-trivial trigger effects via `Effect.doesNothingAsTrigger`), [`CardDef.allActivatedAbilities`](../Mtg/Engine/Card/CardDef.lean) combines printed and keyword-expanded activated abilities (such as `Equip` and `Cycling`), [`CardDef.manaSpentInterest`](../Mtg/Engine/Card/CardDef.lean) computes precompiled mana-spent interest via [`AstFold`](../Mtg/Engine/Card/AstFold.lean), and [`beqCardDef`](../Mtg/Engine/Card/CardDef.lean) provides structural `BEq CardDef`.
