# Comprehensive Rules Support — Section 9: Casual Variants (CR 900–905)

Rule-by-rule support audit for **Section 9: Casual Variants** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 900. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **900.1–900.2** | Introductory rules for casual variants | **N/A** | Scope/definitions framing CR 901–905. | — |

---

## 901. Planechase

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **901.1–901.15** | Planar deck, command-zone face-up plane, planar controller, planar die & `{CHAOS}`, planeswalking, phenomena | **Partial** | `CardType.plane`, `CardType.phenomenon`, `SubtypeCategory.planar` / `planarTypes`, and leading `{CHAOS}` stripping (`stripChaosSymbol`) parse Plane and Phenomenon cards; `Game.isCommandActiveCard`, `Game.battlefieldAndEmblems`, Layers 4–7, `Movement.lean`, and `TriggerMatch` activate static and triggered abilities of face-up planes and phenomena in `.command` (while keeping face-down planar cards inactive); `Game.planeswalk` / `PlayerOp.planeswalk` / `Game.rollPlanarDie` cycle face-up and face-down command-zone planar cards and emit `PlayerEvent.planeswalked` / `PlayerEvent.encounteredPhenomenon` / `PlayerEvent.chaosEnsued` / `PlayerEvent.rolledPlanarDie` (honoring `StaticReplacementSpec.planeswalkLookTopTwo` / `OptionChoiceKind.susanPlaneswalkOrder` on *Susan Foreman*, `GameRule.planeswalkBecomesChaos` on *Fixed Point in Time*, and CR 701.31c no-op when no planar cards exist in `.command`); and the CR 704.6f / 312.7 state-based action (`StateBasedAction.phenomenonDeparture`, `Game.phenomenonTriggerPending`, `finishSbaSweep` / `runSingleSbaPass`) automatically planeswalks away under CR 901.11a once a face-up phenomenon's encounter trigger has left the stack and is not waiting. **Gaps**: no `StartConfig` planar-deck construction or starting face-up plane setup, no sorcery-speed planar-die special action with escalating `{1}` cost (CR 901.9), and no automatic planar-controller transfer on turn/leave changes. | [`CardType.plane`](../../Mtg/Engine/TypeLine.lean), [`CardType.phenomenon`](../../Mtg/Engine/TypeLine.lean), [`planarTypes`](../../Mtg/Engine/TypeLine.lean), [`stripChaosSymbol`](../../Mtg/Engine/Card/OracleNorm.lean), [`Game.isCommandActiveCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.planeswalk`](../../Mtg/Engine/Game/Movement.lean), [`Game.rollPlanarDie`](../../Mtg/Engine/Game/Movement.lean), [`OptionChoiceKind.susanPlaneswalkOrder`](../../Mtg/Engine/Game/Pending.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean) |

---

## 902. Vanguard

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **902.1–902.7** | Vanguard command-zone cards, hand and life modifiers | **AST / Reserved** | `CardType.vanguard`, `CardDef.handModifier`, `CardDef.lifeModifier`, `CardDef.isVanguard`, and frame parsing (`detachHandLife`) exist. **Not supported at runtime**: `Start.materializeSeat` never loads Vanguard cards or applies their hand/life modifiers. | [`CardType.vanguard`](../../Mtg/Engine/TypeLine.lean), [`CardDef.isVanguard`](../../Mtg/Engine/Card/CardDef.lean), [`detachHandLife`](../../Mtg/Engine/Card/Parser/FrameSplit.lean) |

---

## 903. Commander

> [!IMPORTANT]
> Commander **deck construction validation** (`validateCommanderDeck`, including Partner, `Partner—[label]`, `Partner with`, and `Doctor's companion`), **color identity** (`cardFullColorIdentity`, wired into `Start.materializeSeat`), **card-level commander queries** (`isCommander`, `commanderColorIdentity`, *Command Tower* / *Arcane Signet* / *Path of Ancestry* / *Opal Palace* / *Commander's Plate* / Eminence triggers), and **CR 903.8 command-zone spell casting with independent per-commander `{2}` tax** (`Game.mayPlayFromCommand`, `Game.playManaCost`, `GameEvent.commanderCastCountFromCommandFor`) are implemented, **but other core runtime Commander gameplay rules** (40 starting life, command-zone return SBA/replacement, and 21 commander combat damage) are **not yet implemented**.

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **903.1–903.2** | Commander overview & 2-player/multiplayer FFA setup | **Partial** | `Seat` carries `commanders`, `hasCommander`, `commanderColorIdentity`, and `commanderCreatureTypes`. **Gap**: `Format` (`Deck.lean`) has only `.constructed` and `.limited`, with no `.commander` mode flag on `StartConfig`. | [`Format`](../../Mtg/Engine/Deck.lean), [`Seat`](../../Mtg/Engine/Game/Player.lean), [`StartConfig`](../../Mtg/Engine/Game/Player.lean) |
| **903.3** (903.3a–e) | Commander eligibility, Partner, persistent commander-ness across zones | **Partial** | `isEligibleCommander` accepts legendary creatures and `CardDef.canBeCommander` (903.3a); `canPartnerCommanders` pairs two commanders with bare `Partner`, matching `Partner—[label]` (`Partner—Character select`), mutual `Partner with [name]`, or `Doctor's companion` (`MechanicKeyword.doctorsCompanion` paired with `isTheDoctorCard` — a legendary Time Lord Doctor creature with no other creature types and no changeling/all-creature-types CDA, CR 702.124m) in `validateCommanderDeck`, alongside `RulebreakerSpec.chooseCommanderColor` pre-game color-identity selection (*Clara Oswald*); runtime `GameObject.isCommander` / `EventObject.isCommander` persist across zone changes, stay `false` on spell copies, and back `ObjectPred.isCommander`, `condControlCommander`, `ManaObjectPred.isCommander`, and *Path of Ancestry*. **Gaps**: (1) Nov 2026 CR 903.3 eligibility for legendary Vehicles and legendary Spacecraft with P/T boxes is not checked in `isEligibleCommander`; (2) `Choose a Background` is unmodeled; (3) meld/merge commander tracking (903.3b–c) is unmodeled. | [`isEligibleCommander`](../../Mtg/Engine/Deck.lean), [`isTheDoctorCard`](../../Mtg/Engine/Deck.lean), [`canPartnerCommanders`](../../Mtg/Engine/Deck.lean), [`CardDef.canBeCommander`](../../Mtg/Engine/Card/CardDef.lean), [`GameObject.isCommander`](../../Mtg/Engine/Game/Object.lean), [`EvalExprViews.lean`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean) |
| **903.4** (903.4a–f) | Color identity (mana cost, indicator, rules text, DFC faces, sub-faces, basic lands; ignoring reminder text) | **Partial** | `cardFullColorIdentity` / `faceFullColorIdentity` / `commanderColorIdentity` cover mana cost, color indicator, rules-text mana symbols, basic land types, Split/Adventure/Prepare sub-faces, and both DFC faces (excluding stripped reminder text); `Start.materializeSeat` computes default `Player.commanderColorIdentity` via `cardFullColorIdentity`, powering `ManaPoolPalette.commanderColorIdentity`, `ColorRef.commanderIdentity`, and `ProtectionQuality.notInCommanderIdentity`. **Gap**: color-defining CDAs are not folded into `faceColorIdentity`. | [`cardFullColorIdentity`](../../Mtg/Engine/Deck.lean), [`commanderColorIdentity`](../../Mtg/Engine/Deck.lean), [`CardDef.colorIdentity`](../../Mtg/Engine/Card/CardDef.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |
| **903.5** (903.5a–f) | 100-card singleton deck construction & color-identity limits | **Partial** | Standalone `validateCommanderDeck` / `CommanderDeckValid` validate exact 100-card size (relaxed by MBC `RulebreakerSpec.noMaxDeckSize`), singleton across commanders + main deck (exempting basic lands and `deckLimitOverride`), full color identity, and basic land subtypes. **Gaps**: `Start.materializeSeat` never invokes `validateCommanderDeck` (it calls `validateDeck` for `.constructed`/`.limited`); non-traditional card types (903.5e) and zero-sideboard rules (903.5f) are not rejected. | [`validateCommanderDeck`](../../Mtg/Engine/Deck.lean), [`CommanderDeckValid`](../../Mtg/Engine/Deck.lean), [`Proofs/Deck.lean`](../../Mtg/Engine/Proofs/Deck.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |
| **903.6** | Commanders start face up in the command zone | **Partial** | `Start.materializeSeat` places `Seat.commanders` into `Zone.command` with `isCommander := true` without invoking `validateCommanderDeck`. | [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean), [`allocObject`](../../Mtg/Engine/Game/Allocation.lean) |
| **903.7** | Starting life total of 40 | **Not supported** | `Start.materializeSeat` hardcodes 20 solo / `15 * teamSize` team life and never sets 40 life for Commander. | [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |
| **903.8** | Casting commander from command zone & `{2}` commander tax | **Partial** | `Game.mayPlayFromCommand` allows casting nonland commanders from `.command` (`Game.mayPlay`, `PriorityActions.lean`), and `Game.playManaCost` adds `{2}` per prior command-zone cast of that specific commander card via `GameEvent.commanderCastCountFromCommandFor` (so Partner commanders track tax independently; `commanderCastCountFromCommand` aggregates per player for `PlayerMetric.commanderCastCount` and commander-cast mana riders). **Gap**: playing a commander as a land from `.command` (e.g., an MDFC commander's land back face) is excluded by `!g.isLand o`. | [`Game.mayPlayFromCommand`](../../Mtg/Engine/Game/Timing.lean), [`Game.playManaCost`](../../Mtg/Engine/Game/Costs.lean), [`GameEvent.commanderCastCountFromCommandFor`](../../Mtg/Engine/Game/Event/TurnQueries.lean), [`PriorityActions.lean`](../../Mtg/Engine/Game/PriorityActions.lean) |
| **903.9** (903.9a–c) | Returning commander to command zone (SBA from graveyard/exile; replacement from hand/library) | **Not supported** | Neither the CR 903.9a / 704.6d SBA nor the CR 903.9b replacement exists in `StateBasedActions.lean` or `Movement.lean`. | — |
| **903.10** (903.10a) | 21 combat damage from the same commander loss SBA | **Not supported** | No per-commander combat-damage tracker or CR 704.6c SBA exists. | — |
| **903.11** (903.11a) | Outside-the-game / wish restriction in Commander | **Not supported** | Sideboard / wish effects are not restricted in Commander games. | — |
| **903.12** (903.12a–h) | Brawl option | **Partial** | **903.12g Supported**: `StartConfig.brawl` → `CoreGameState.brawl` enables `Game.freeFirstMulligan` in 2-player and multiplayer Brawl (and inherits CR 903.8 command-zone spell casting & tax with the caveats above). **Not supported (903.12a–f, h)**: no Standard legality check, no planeswalker-as-commander eligibility, no 60-card Brawl deck validation, no colorless-commander basic-land exception, no 25/30 starting life totals, and missing CR 903.9 command-zone return. | [`StartConfig.brawl`](../../Mtg/Engine/Game/Player.lean), [`CoreGameState.brawl`](../../Mtg/Engine/Game/State/Core.lean), [`Game.freeFirstMulligan`](../../Mtg/Engine/Game/Mulligans.lean) |
| **903.13** (903.13a–g) | Commander Draft option | **Not supported** | No draft/limited Commander pack or deck rules exist. | — |

---

## 904. Archenemy

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **904.1–904.13** | Archenemy 1vN variant, 40 starting life, scheme deck, precombat-main schemes, ongoing schemes | **Partial** | Individual scheme cards (`CardType.scheme`, `Supertype.ongoing`), command-zone static and triggered abilities on face-up schemes (`Game.isCommandActiveCard`), setting schemes in motion (`Game.setSchemeInMotion`, `Game.setTopSchemeInMotion`, `TriggerPattern.setSchemeInMotion`, `ReplacementKind.setSchemeMultiple`), and abandoning ongoing schemes (`Game.abandonScheme`, `PlayerOp.schemeAction`) are modeled. Dedicated 1vN Archenemy variant setup (40 starting life, archenemy team seating, separate ordered scheme deck, automatic CR 703.4e precombat-main turn-based scheme turning, and CR 704.6e SBA auto-turning non-ongoing schemes face down) remain unmodeled (see [`architecture.md`](../architecture.md#non-goals-unmodeled-cr-subsystems)). | [`CardType.scheme`](../../Mtg/Engine/TypeLine.lean), [`Supertype.ongoing`](../../Mtg/Engine/TypeLine.lean), [`Game.setSchemeInMotion`](../../Mtg/Engine/Game/Movement.lean), [`Game.abandonScheme`](../../Mtg/Engine/Game/Movement.lean), [`PlayerEvent.schemeSetInMotion`](../../Mtg/Engine/Game/Event/Rules.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean) |

---

## 905. Conspiracy Draft

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **905.1–905.6** | Conspiracy Draft cards, command-zone conspiracies, hidden agenda | **AST / Reserved** | Only `CardType.conspiracy` exists in `TypeLine.lean`; zero runtime Conspiracy Draft support. | [`CardType.conspiracy`](../../Mtg/Engine/TypeLine.lean) |
