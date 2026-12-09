# Comprehensive Rules Support — Section 1: Game Concepts (CR 100–123)

Rule-by-rule support audit for **Section 1: Game Concepts** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend, full section index, and cross-cutting gap summary.

---

## 100. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **100.1** (100.1a–b) | Two-player and multiplayer scope | **Supported** | Games require at least two players; `isMultiplayer` distinguishes multiplayer (`> 2` players) from two-player games. | [`Start.startWithRng`](../../Mtg/Engine/Game/Start.lean), [`Game.isMultiplayer`](../../Mtg/Engine/Game/Timing.lean), [`playersFromFlags`](../../Mtg/Demo/Cli.lean) |
| **100.2** (100.2a–d) | Decks, Constructed/Limited, Commander, supplementary decks | **Partial** | **100.2a–b Supported**: Constructed (≥ 60 cards, 4-of limit exempting basic lands and `deckLimitOverride`) and Limited (≥ 40 cards, unlimited copies) validated via `validateDeck` / `DeckValid`. **100.2c Partial**: standalone `validateCommanderDeck` / `CommanderDeckValid` (plus MBC `RulebreakerSpec`) exists, but `Start.materializeSeat` always calls `validateDeck` instead of `validateCommanderDeck`. **100.2d Not supported**: no supplementary Attraction, Planar, or Scheme decks. | [`Format`](../../Mtg/Engine/Deck.lean), [`validateDeck`](../../Mtg/Engine/Deck.lean), [`DeckValid`](../../Mtg/Engine/Deck.lean), [`validateCommanderDeck`](../../Mtg/Engine/Deck.lean), [`CommanderDeckValid`](../../Mtg/Engine/Deck.lean), [`DeckLimit`](../../Mtg/Engine/Card/CardDef.lean), [`isBasicLandCard`](../../Mtg/Engine/Card/CardDef.lean), [`RulebreakerSpec`](../../Mtg/Engine/Card/AbilityTypes.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |
| **100.3** | Coins, dice, and variant items | **Partial** | Coin flipping (CR 705) and standard die rolling (CR 706) are supported via `Rng` or `--norandom`; specialized variant dice (planar die) and physical items are not supported. | [`Rng`](../../Mtg/Engine/Rng.lean), [`PlayerOp.flipCoin`](../../Mtg/Engine/Card/AbilityTypes.lean), [`PlayerOp.rollDie`](../../Mtg/Engine/Card/AbilityTypes.lean) |
| **100.4** (100.4a–d) | Sideboards | **Partial** | Sideboards are parsed (`parseDeckListWithSideboard`), stored on `Seat.sideboard` / `Player.sideboard`, and materialized into `Zone.outside` (`materializeSideboard`) for wish effects. **Gaps**: no 15-card Constructed sideboard cap, no combined deck+sideboard 4-of check, no Limited card-pool sideboard rule, and no 2HG/team sideboard rules. | [`Seat`](../../Mtg/Engine/Game/Player.lean), [`Player`](../../Mtg/Engine/Game/Player.lean), [`Game.materializeSideboard`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`Game.outsideCards`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`parseDeckListWithSideboard`](../../Mtg/Demo/DeckList.lean) |
| **100.5** | Minimum deck size and no maximum | **Supported** | Constructed (≥ 60) and Limited (≥ 40) enforce minimum sizes with no upper bound. | [`validateDeck`](../../Mtg/Engine/Deck.lean) |
| **100.6** (100.6a–b) | Tournaments, matches, Store Locator | **N/A** | Outside single-game rules-engine scope. | — |
| **100.7** | Casual / silver-border / acorn cards | **Partial** | *Mystery Booster Commander Edition (Acorn)* cards are parsed and playable (including Conjure, `RulebreakerSpec`, and `CounterKind.acorn`), though `Deck.lean` enforces no format or acorn-legality filter. | [`RulebreakerSpec`](../../Mtg/Engine/Card/AbilityTypes.lean), [`CounterKind.acorn`](../../Mtg/Engine/Card/Counter.lean), [`MysteryBoosterCommanderAcorn.lean`](../../Mtg/Engine/Catalog/MysteryBoosterCommanderAcorn.lean) |

---

## 101. The Magic Golden Rules

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **101.1** | Card text overrides rules (except concession) | **Supported** | Card-authored continuous effects, static rules, replacement effects, and `DeckLimit` override defaults while concession always remains allowed (`Action.concede`). | [`StaticAbility`](../../Mtg/Engine/Card/Ability.lean), [`Game.concede`](../../Mtg/Engine/Game/PriorityActions.lean), [`Game.applyAction`](../../Mtg/Engine/Game/Actions.lean) |
| **101.2** (101.2a) | "Can't" beats "can" (excluding ability add/remove) | **Partial** | Enforced across static player/game/combat/play restrictions (`cantGainLife`, `cantLoseGame`, `cantWinGame`, `cantCastSpells`, `cantSacrifice`, `cantAttack`, `lifeTotalCantChange`, `cantActivateAbilities`, `cantPlayLands`, `cantBeTargetedBy`, `cantHaveCountersPutOn`, `cantPhaseIn`, `cantBlock`, `cantBeBlocked`, `spellCantBeCountered`, `damageCantBePrevented`, `cantBeRegenerated`); ability add/remove follows Layer 6 timestamp order per 101.2a. **Gap**: no `"can't draw cards"` or per-turn draw-cap rule in `StaticPlayerRule` (only `skipStep .draw` and draw replacements). | [`StaticPlayerRule`](../../Mtg/Engine/Card/AbilityTypes.lean), [`StaticGameRule`](../../Mtg/Engine/Card/AbilityTypes.lean), [`StaticCombatRule`](../../Mtg/Engine/Card/AbilityTypes.lean), [`StaticPlayRule`](../../Mtg/Engine/Card/AbilityTypes.lean), [`evalLayer6Aux`](../../Mtg/Engine/Game/Layers/Layer6.lean) |
| **101.3** | Impossible instructions ignored | **Supported** | One-shot instructions ignore impossible parts and execute as much as possible (partial draws/mills/discards, missing objects, unpayable guards, remaining legal targets). | [`Interpreter.lean`](../../Mtg/Engine/Game/Interpreter.lean), [`SpellResolution.lean`](../../Mtg/Engine/Game/SpellResolution.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`Library.lean`](../../Mtg/Engine/Game/Library.lean) |
| **101.4** (101.4a–e) | APNAP order | **Supported** | `apnapPlayers` / `apnapOrder` / `playersInOrderFrom` order simultaneous choices, trigger stacking, CR 616.1 replacement ties, hidden-choice multi-player discards (101.4a), and pregame actions from the starting player (101.4e). | [`Game.apnapPlayers`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.apnapOrder`](../../Mtg/Engine/Game/Leaving/Permanent.lean), [`Game.playersInOrderFrom`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`TriggerMatch/Batch.lean`](../../Mtg/Engine/Game/TriggerMatch/Batch.lean), [`Interpreter/Player.lean`](../../Mtg/Engine/Game/Interpreter/Player.lean) |

---

## 102. Players

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **102.1** | Players, active and nonactive players | **Supported** | Modeled via `PlayerId`, `Player`, `CoreGameState.activePlayer`, and `Game.stillInGame` / `livingPlayers`. | [`PlayerId`](../../Mtg/Engine/Zone.lean), [`Player`](../../Mtg/Engine/Game/Player.lean), [`CoreGameState`](../../Mtg/Engine/Game/State/Core.lean) |
| **102.2** | Opponents in two-player games | **Supported** | `livingOpponents`, `isLivingOpponentOf`, and `opponent` resolve the other player. | [`Game.livingOpponents`](../../Mtg/Engine/Game/State/Core.lean), [`Game.isLivingOpponentOf`](../../Mtg/Engine/Game/Layers/History.lean), [`Game.opponent`](../../Mtg/Engine/Game/Layers/History.lean) |
| **102.3** | Teammates and opponents in team games | **Supported** | `Player.teammate`, `teamMembers`, `areTeammates`, `isOnActiveTeam`, and `PlayerRelation.teammate` support shared-team play (Two-Headed Giant / N-Headed Giant). | [`Player`](../../Mtg/Engine/Game/Player.lean), [`Game.teamMembers`](../../Mtg/Engine/Game/State/Core.lean), [`Game.areTeammates`](../../Mtg/Engine/Game/State/Core.lean), [`EvalExpr.matchesPlayerRelation`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean) |
| **102.4** | "Your team" shorthand | **Partial** | Shared team life, poison, and active-team queries follow `teamMembers`; general Oracle `"your team"` phrasing outside Two-Headed Giant shared rules is not separately parsed as a distinct `PlayerRelation`. | [`Game.teamMembers`](../../Mtg/Engine/Game/State/Core.lean), [`Game.isOnActiveTeam`](../../Mtg/Engine/Game/State/Core.lean) |

---

## 103. Starting the Game

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **103.1** (103.1a–c) | Determining the starting player / team | **Partial** | `Mtg/Demo/Cli.lean` selects a random deciding player who chooses who goes first (`--decides`, `first <name>`). Inside `Start.startAfterSeats`, when `StartConfig.startingPlayer = none`, RNG directly picks a starting team representative (`teamFirstSeats`, supporting 103.1a) without an in-engine play-or-draw choice prompt. **Not supported**: Archenemy first turn (103.1b) and *Power Play* override (103.1c). | [`Start.startWithRng`](../../Mtg/Engine/Game/Start.lean), [`Start.startAfterSeats`](../../Mtg/Engine/Game/Start.lean), [`StartConfig`](../../Mtg/Engine/Game/Player.lean), [`assignDecider`](../../Mtg/Demo/Cli.lean), [`parseFirstPlayer`](../../Mtg/Demo/Cli.lean) |
| **103.2** (103.2a–e) | Additional pregame steps | **Partial** | **103.2a Partial**: sideboards are stored on `Player.sideboard` (no substitute-card setup). **103.2c Partial**: `Start.materializeSeat` places `Seat.commanders` into `.command` with `isCommander := true`. **Not supported**: Companion reveal (103.2b), sticker sheet selection (103.2d), Conspiracy command-zone placement (103.2e). | [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean), [`Seat`](../../Mtg/Engine/Game/Player.lean), [`Game.materializeSideboard`](../../Mtg/Engine/Game/ResolutionHelpers.lean) |
| **103.3** (103.3a) | Shuffling decks into libraries | **Partial** | **103.3 Supported**: opening shuffles run via `continueOpeningShufflesWith` / `resolvePendingRandom` (RNG or `--norandom`). **103.3a Not supported**: no supplementary decks. | [`continueOpeningShufflesWith`](../../Mtg/Engine/Game/ProposalResume.lean), [`continueOpeningShuffles`](../../Mtg/Engine/Game/Trampoline.lean), [`resolvePendingRandom`](../../Mtg/Engine/Game/Decisions.lean) |
| **103.4** (103.4a–e) | Starting life totals | **Partial** | **103.4 & 103.4a Supported**: solo players start at 20 life; teams start at `15 * teamSize` (30 in Two-Headed Giant). **Not supported**: Vanguard `lifeModifier` (103.4b, parsed on `CardDef` but unread in `Start.lean`), Commander 40 life (103.4c), Brawl 25/30 life (103.4d — stays 20 even when `StartConfig.brawl := true`), Archenemy 40 life (103.4e). | [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean), [`Player.startingLife`](../../Mtg/Engine/Game/Player.lean), [`CardDef.lifeModifier`](../../Mtg/Engine/Card/CardDef.lean) |
| **103.5** (103.5a–d) | Opening hands and London mulligans | **Partial** | **103.5 & 103.5c Supported**: 7-card hands, turn-order keep/mulligan declarations, simultaneous mulligans, bottoming `countedMulligans` cards, 0-card cap, and free first mulligan in multiplayer and Brawl (`freeFirstMulligan`). **Not supported**: Vanguard `handModifier` (103.5a), `"any time you could mulligan"` actions such as *Serum Powder* (103.5b), and shared-team mulligan grouping (103.5d — `Mulligans.lean` iterates individual players in seat order). | [`beginMulliganRoundWith`](../../Mtg/Engine/Game/Mulligans.lean), [`takeMulligan`](../../Mtg/Engine/Game/Decisions.lean), [`keepOpeningHand`](../../Mtg/Engine/Game/Decisions.lean), [`putCardsOnBottom`](../../Mtg/Engine/Game/Decisions.lean), [`freeFirstMulligan`](../../Mtg/Engine/Game/Mulligans.lean), [`countedMulligans`](../../Mtg/Engine/Game/Mulligans.lean) |
| **103.6** (103.6a–c) | Opening-hand actions | **Partial** | **103.6a Supported**: Leyline-style `StaticPlayRule.mayBeginOnBattlefield` cards enter in turn order from the starting player via `applyOpeningHandActionsWith`. **Not supported**: opening-hand reveals (103.6b, e.g., Chancellors), pregame exile actions (e.g., *Gemstone Caverns*), and team-ordered opening actions (103.6c). | [`applyOpeningHandActionsWith`](../../Mtg/Engine/Game/Mulligans.lean), [`openingBeginCandidates`](../../Mtg/Engine/Game/Mulligans.lean), [`StaticPlayRule.mayBeginOnBattlefield`](../../Mtg/Engine/Card/AbilityTypes.lean) |
| **103.7** | Starting Planechase plane | **Not supported** | Planechase is unmodeled. | — |
| **103.8** (103.8a–c) | First turn & skipped first draw step | **Supported** | `Game.skipsFirstDraw` skips the first draw step in two-player (103.8a) and Two-Headed Giant (103.8b) games and preserves it in 3+-player / 3+-team multiplayer games (103.8c). | [`Game.skipsFirstDraw`](../../Mtg/Engine/Game/Timing.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |

---

## 104. Ending the Game

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **104.1** | Immediate game end | **Supported** | Setting `CoreGameState.result` ends the game immediately; `applyAction` rejects further actions once `g.over`. | [`GameResult`](../../Mtg/Engine/Game/Player.lean), [`Game.decideGameIfFinished`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Game.applyAction`](../../Mtg/Engine/Game/Actions.lean) |
| **104.2** (104.2a–d) | Winning the game | **Partial** | **104.2a–c Supported**: last surviving player/team wins immediately overriding `cantWinGame`; `PlayerStatusKind.winGame` and empty-library win replacement honor `cantWinGame` (including 2HG teammates). **104.2d Not supported**: Emperor variant is unmodeled. | [`Game.decideGameIfFinished`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Game.playerCantWin`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`execPlayerSetStatus`](../../Mtg/Engine/Game/Interpreter/Player.lean), [`cantWinGameLocal`](../../Mtg/Engine/Game/Library.lean) |
| **104.3** (104.3a–k) | Losing the game | **Partial** | **104.3a–e, 104.3g Supported**: concession (`Game.concede`, immediate departure), ≤ 0 life / empty-library draw / poison SBAs (`sbaApplyPlayerLosses`), effect-caused loss (`PlayerStatusKind.loseGame`), and team loss (note: `execPlayer .loseGame` in `Interpreter/Player.lean` does not propagate to 2HG teammates, unlike SBAs and concession). **Gaps**: simultaneous win+lose precedence (104.3f — `execPlayerSetStatus` iterates players sequentially), Limited Range of Influence (104.3h), Emperor (104.3i), 21 Commander combat damage (104.3j), tournament judge penalties (104.3k, N/A). | [`Game.concede`](../../Mtg/Engine/Game/PriorityActions.lean), [`stepConcedeTailWith`](../../Mtg/Engine/Game/Concede.lean), [`sbaApplyPlayerLosses`](../../Mtg/Engine/Game/StateBasedActions.lean), [`execPlayerSetStatus`](../../Mtg/Engine/Game/Interpreter/Player.lean) |
| **104.4** (104.4a–i) | Drawn games | **Partial** | **104.4a & 104.4d Supported**: simultaneous loss of all remaining players/teams yields `GameResult.draw`. **104.4b Partial**: mandatory infinite damage-reflection loops (e.g., dual *Comeuppance*) are detected in `dealDamageToPlayer` and end in `.draw`, whereas arbitrary mandatory trigger/SBA loops stop on fuel caps rather than declaring a draw. **Not supported**: effect-caused draw (104.4c), Limited Range / Emperor draws (104.4e–h), intentional draws (104.4i, N/A). | [`Game.decideGameIfFinished`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Game.dealDamageToPlayer`](../../Mtg/Engine/Game/Damage.lean) |
| **104.5** | Multiplayer continuation when a player leaves | **Supported** | Departed players leave via CR 800.4 while remaining players continue until one player/team survives or all lose. | [`Game.playerLeavesGameWith`](../../Mtg/Engine/Game/Leaving/PlayerLeave.lean), [`Game.leavePlayersWhoLostWith`](../../Mtg/Engine/Game/Leaving/PlayerLeave.lean) |
| **104.6** | Restarting the game | **Not supported** | See CR 728. | — |

---

## 105. Colors

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **105.1** | The five colors | **Supported** | `Color` defines `.white`, `.blue`, `.black`, `.red`, `.green` with `Color.all`. | [`Color`](../../Mtg/Engine/Color.lean) |
| **105.2** (105.2a–c) | Colorless, monocolored, multicolored | **Supported** | `ColorSet` models colorless (`empty`), monocolored, multicolored, and color pairs; colorless is never treated as a color (including CR 105.2c `.shareCharacteristic .color`). | [`ColorSet`](../../Mtg/Engine/Color.lean), [`Game.satisfiesPreparedConstraintWith`](../../Mtg/Engine/Game/Targeting.lean) |
| **105.3** | Changing an object's color | **Supported** | Evaluated in Layer 5 (`evalLayer5Aux`, `ColorSetMod`) in CR 613.7 timestamp and CR 613.8 dependency order. | [`Game.baseColorsL5`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`evalLayer5Aux`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`Game.colors`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`ColorSetMod`](../../Mtg/Engine/Card/Primitives.lean) |
| **105.4** | Choosing a color | **Supported** | As-enters and resolution color choices restrict to the five colors (`Color`). | [`AsEntersChoiceKind.color`](../../Mtg/Engine/Card/AbilityTypes.lean), [`ReplacementKind.asEntersChooseColor`](../../Mtg/Engine/Game/Event/Specs.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean) |
| **105.5** | Color of an effect | **Supported** | Effects inherit characteristics from their source object via live state or LKI snapshot. | [`Game.colors`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`Game.snapshot`](../../Mtg/Engine/Game/Layers/Snapshot.lean) |

---

## 106. Mana

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **106.1** (106.1a–b) | Six types of mana (five colors + colorless) | **Supported** | `ManaType` represents `.colored c` and `.colorless`. | [`ManaType`](../../Mtg/Engine/Card/ManaTypes.lean) |
| **106.2–106.3** | Mana symbols and production | **Supported** | Mana is added by mana abilities (CR 605) and resolving spells/abilities (`PlayerOp.addMana`) using symbolic `ManaSpec`. | [`ManaSpec`](../../Mtg/Engine/Card/ManaSpec.lean), [`ManaProductionSpec`](../../Mtg/Engine/Card/ManaSpec.lean), [`ManaAbilities.lean`](../../Mtg/Engine/Game/ManaAbilities.lean) |
| **106.4** (106.4a–b) | Mana pool and emptying on step/phase end | **Supported** | `ManaPool` stores provenance-bearing `ManaUnit`s; `emptyManaPools` empties pools on step/phase transitions while respecting `keepUntilEndOfTurn`, `keepUntilEndOfCombat` (Firebending), and `unspentManaBecomesColorless`. | [`ManaUnit`](../../Mtg/Engine/Mana.lean), [`ManaPool`](../../Mtg/Engine/Mana.lean), [`Game.emptyManaPools`](../../Mtg/Engine/Game/Leaving/Permanent.lean), [`applyPlayerManaEvent`](../../Mtg/Engine/Game/State/PlayerReducers.lean) |
| **106.5** | Producing mana of an undefined type | **Supported** | Empty `ManaPoolPalette` evaluations (e.g., empty commander identity or no lands) add no mana. | [`evalManaPalette`](../../Mtg/Engine/Game/EvalExpr.lean), [`ManaAbilities/Defs.lean`](../../Mtg/Engine/Game/ManaAbilities/Defs.lean) |
| **106.6** (106.6a) | Spending restrictions, riders, and additional effects | **Partial** | `ManaSpendRestriction` (spell/ability/zone restrictions), `SpellRiderSpec` (`cantBeCountered`, `gainsHaste`, `entersWithPlusOneCounters`), `fromTreasure`, and `damageYou` are tracked per `ManaUnit` and solved non-greedily by `ManaPool.payUnits?` and `ManaSolver`. **Gap**: exotic custom restrictions outside the structured `ManaSpendRestriction` variants are not represented. | [`ManaSpendRestriction`](../../Mtg/Engine/Card/ManaTypes.lean), [`SpellRiderSpec`](../../Mtg/Engine/Card/ManaTypes.lean), [`ManaPool.payUnits?`](../../Mtg/Engine/Mana.lean), [`ManaSolver/FlowNet.lean`](../../Mtg/Engine/Game/ManaSolver/FlowNet.lean), [`ManaSolver/Plan.lean`](../../Mtg/Engine/Game/ManaSolver/Plan.lean) |
| **106.7** | Mana a permanent "could produce" | **Supported** | `ManaPoolPalette.typesLandsCouldProduce` evaluates `Game.landsCouldProduce`, excluding recursive `.usesLandsCouldProduce` abilities to avoid cycles. | [`ManaPoolPalette.typesLandsCouldProduce`](../../Mtg/Engine/Card/ManaSpec.lean), [`Game.landsCouldProduce`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean) |
| **106.8–106.11** | Adding hybrid, Phyrexian, generic, or snow mana symbols | **Partial** | Hybrid choice (`ManaSpec.oneOf`) and colorless production from generic amounts are modeled; snow mana (`{S}`, 106.11) and adding Phyrexian symbols (106.9) are not modeled. | [`ManaSpec`](../../Mtg/Engine/Card/ManaSpec.lean), [`ManaSymbol`](../../Mtg/Engine/Mana.lean) |
| **106.12** (106.12a–b) | Tapping a permanent for mana & triggered mana abilities | **Partial** | `triggeredTapForManaUnits` and `applyTriggeredTapForMana` resolve `{T}`-triggered mana abilities (such as *Wild Growth* and *High Tide*) immediately without the stack. **Gap**: generic delayed triggered mana abilities beyond `mountainExtraRed` are not modeled, and non-tap triggered mana abilities are not handled stacklessly. | [`triggeredTapForManaUnits`](../../Mtg/Engine/Game/ManaAbilities/Defs.lean), [`applyTriggeredTapForMana`](../../Mtg/Engine/Game/ManaAbilities.lean), [`mountainExtraRedEntriesThisTurn`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean) |
| **106.13** | *Drain Power* lost-mana transfer | **Not supported** | No lost-mana-transfer instruction exists (`PlayerOp.emptyManaPool` empties without transferring). | [`PlayerOp.emptyManaPool`](../../Mtg/Engine/Card/AbilityTypes.lean) |

---

## 107. Numbers and Symbols

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **107.1** (107.1a–c) | Integers, negative numbers, zero clamping | **Supported** | Signed `Int` for P/T and life; `ArithOp` covers floor/ceil division; draws, damage, life gain, and counter counts clamp negative inputs to `0` (`assignNegativePowerAsPositive` override supported). | [`ArithOp`](../../Mtg/Engine/Card/ExprTypes.lean), [`Player.life`](../../Mtg/Engine/Game/Player.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`CombatAssignment.lean`](../../Mtg/Engine/Game/CombatAssignment.lean) |
| **107.2** | Undetermined numbers default to zero | **Supported** | `PrintedStat.undeterminedValue` and `ValueExpr` evaluations default undetermined values to `0`. | [`PrintedStat.undeterminedValue`](../../Mtg/Engine/Card/CardDef.lean), [`Layers/EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean) |
| **107.3** (107.3a–p) | Variable `X` (and `Y`/`Z`) | **Partial** | Single variable `{X}` is supported across casting (`Pending.chooseX`, `ManaCost.substituteX`, `GameObject.chosenX`), stack copies, off-stack `X = 0`, and `StackOp.setChosenX`. **Gap**: secondary variables (`{Y}`, `{Z}`) are not stored alongside `chosenX`. | [`ManaSymbol.x`](../../Mtg/Engine/Mana.lean), [`ManaCost.substituteX`](../../Mtg/Engine/Mana.lean), [`Game.announceX`](../../Mtg/Engine/Game/CastSpell.lean), [`ValueExpr.chosenX`](../../Mtg/Engine/Card/Expr.lean) |
| **107.4** (107.4a–h) | Mana symbols | **Partial** | **Supported (107.4a–f)**: `{W}`/`{U}`/`{B}`/`{R}`/`{G}`, generic `{N}`/`{X}`, `{C}`, `{0}`, two-color hybrid `{A/B}`, twobrid `{2/C}`, and monocolored Phyrexian `{C/P}` (with interactive 2-life vs. colored-mana payment). **Not supported**: colorless hybrid `{C/W}` (107.4e), hybrid Phyrexian `{G/W/P}` (107.4f), generic Phyrexian `{H}` (107.4g), and snow `{S}` (107.4h). | [`ManaSymbol`](../../Mtg/Engine/Mana.lean), [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean), [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean) |
| **107.5** | Tap symbol `{T}` | **Supported** | Modeled by `CostItem.tapSelf`, enforcing untapped status and CR 302.6 summoning sickness. | [`CostItem.tapSelf`](../../Mtg/Engine/Card/Cost.lean), [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean), [`ManaAbilities/PlainTap.lean`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean) |
| **107.6** | Untap symbol `{Q}` | **AST / Reserved** | `CostItem.untapSelf` is defined, printed (`"{Q}"`), and parsed (`"{q}"`), but has zero runtime validation or untapping execution in `Activation.lean` / `ActivationCosts.lean`. | [`CostItem.untapSelf`](../../Mtg/Engine/Card/Cost.lean), [`CostGrammar.lean`](../../Mtg/Engine/Card/Parser/CostGrammar.lean), [`CostManaPrint.lean`](../../Mtg/Engine/Card/CostManaPrint.lean) |
| **107.7** | Loyalty symbols | **Supported** | `LoyaltySymbol` (`.plus`, `.minus`, `.zero`, `.plusX`, `.minusX`) parsed and paid via `payLoyaltyDelta`. | [`LoyaltySymbol`](../../Mtg/Engine/Card/Cost.lean), [`Game.payLoyaltyDelta`](../../Mtg/Engine/Game/ActivationCosts.lean) |
| **107.8** (107.8a–b) | Level symbols | **Not supported** | Leveler cards (CR 711) are unmodeled. | — |
| **107.9–107.10** | Tombstone and *Future Sight* type icons | **N/A** | Cosmetic frame indicators with no rules effect. | — |
| **107.11** | Planeswalker symbol `{PW}` | **Not supported** | Planechase planar die is unmodeled. | — |
| **107.12** | Chaos symbol `{CHAOS}` | **AST / Reserved** | Leading `{CHAOS}` intro symbols are stripped by `stripChaosSymbol`; no planar die or chaos mechanics exist. | [`stripChaosSymbol`](../../Mtg/Engine/Card/OracleNorm.lean) |
| **107.13** | Color indicator | **Supported** | Parsed onto `CardDef.colorIndicator` / `SubFace.colorIndicator` (see CR 204 for the rare simultaneous mana-cost + color-indicator union nuance). | [`CardDef.colorIndicator`](../../Mtg/Engine/Card/CardDef.lean), [`parseColorIndicator`](../../Mtg/Engine/Card/Parser/FrameSplit.lean) |
| **107.14** | Energy symbol `{E}` | **Not supported** | No energy counter or `{E}` cost symbol exists. | — |
| **107.15** (107.15a–b) | Saga chapter symbols | **Supported** | Parsed via `parseChapterHeader` into `TriggeredAbility` with `BatchGrouping.counterThreshold .lore`. | [`parseChapterHeader`](../../Mtg/Engine/Card/Parser/TextScan.lean), [`TriggeredAbility.sagaChapters`](../../Mtg/Engine/Card/TriggeredAbility.lean), [`Game.finalChapterNumber`](../../Mtg/Engine/Game/Layers/Layer56.lean) |
| **107.16** (107.16a) | Class level bars | **Not supported** | Class cards (CR 717) are unmodeled. | — |
| **107.17** (107.17a) | Ticket symbol `{TK}` | **Not supported** | Stickers/tickets (CR 123) are unmodeled. | — |
| **107.18** | Pawprint symbol `{P}` | **Not supported** | Pawprint modal budgets (CR 700.2i) are unmodeled. | — |

---

## 108. Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **108.1** | Official Oracle text authority | **Supported** | All catalog cards are authored from official Gatherer Oracle text via `parseOracleCard!` and round-trip verified by `oracle-roundtrip`. | [`parseOracleCard`](../../Mtg/Engine/Card/ParseOracle.lean), [`Mtg/OracleRoundtrip.lean`](../../Mtg/OracleRoundtrip.lean) |
| **108.2** (108.2a–b) | Traditional vs. nontraditional cards; substitute cards | **Partial** | Traditional cards, DFCs, Adventures, Prepare cards, and conjured cards are modeled (`isDiscardableCard`, `Game.representedByCard`, `ObjectCategory.card`). **Not supported**: nontraditional card gameplay (108.2a — Planes, Phenomena, Vanguards, Schemes, Conspiracies exist as `CardType`s only) and substitute cards (108.2b, N/A). | [`CardDef`](../../Mtg/Engine/Card/CardDef.lean), [`Game.representedByCard`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`isDiscardableCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`CardType`](../../Mtg/Engine/TypeLine.lean) |
| **108.3** (108.3a–b) | Card ownership | **Supported** | Tracked permanently on `GameObject.owner` across zone changes, including sideboard cards brought into the game and conjured cards. | [`GameObject`](../../Mtg/Engine/Game/Object.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean), [`Game.conjureCards`](../../Mtg/Engine/Game/Tokens.lean) |
| **108.4** (108.4a) | Card controller (only on battlefield/stack) | **Supported** | Off-battlefield/off-stack cards carry `controller := none` and resolve owner when an ability references controller. | [`GameObject`](../../Mtg/Engine/Game/Object.lean), [`Game.controllerOf`](../../Mtg/Engine/Game/Layers/Layer13.lean) |
| **108.5** | Nontraditional cards start in command zone | **Not supported** | Nontraditional card gameplay is unmodeled. | — |
| **108.6** | Cross-reference to Section 2 | **N/A** | See [`section-2-parts-of-a-card.md`](./section-2-parts-of-a-card.md). | — |

---

## 109. Objects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **109.1–109.2** | Object definition and "permanent" shorthand | **Supported** | `GameObject` unifies cards, permanents, tokens, spells, spell copies, stack abilities, and emblems; unqualified noun phrases default to battlefield permanents in `Parser/RefObjCore.lean` and `EvalExprCore.lean`. | [`GameObject`](../../Mtg/Engine/Game/Object.lean), [`ObjectId`](../../Mtg/Engine/Zone.lean) |
| **109.3** | Object characteristics | **Supported** | Name, mana cost, color, color indicator, card type, subtype, supertype, rules text, abilities, power, toughness, loyalty, and defense (printed) are represented on `CardDef` and evaluated through CR 613 Layers 1–7d. | [`CardDef`](../../Mtg/Engine/Card/CardDef.lean), [`EventObject`](../../Mtg/Engine/Game/Object.lean), [`Game.snapshot`](../../Mtg/Engine/Game/Layers/Snapshot.lean) |
| **109.4** (109.4a–c) | Object controller & spell/ability controller | **Supported** | Tracked on `GameObject.controller` / `defaultController` and Layer 2 `controllerOf`. | [`Game.controllerOf`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`GameObject`](../../Mtg/Engine/Game/Object.lean) |
| **109.5** | Self-referencing text ("this" / card name) | **Supported** | Parser rewrites card self-references outside quotes to `ObjectExpr.this`. | [`replaceCardNameOutsideQuotes`](../../Mtg/Engine/Card/Parser/Lexer.lean), [`ObjectExpr.this`](../../Mtg/Engine/Card/Expr.lean) |

---

## 110. Permanents

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **110.1–110.3** | Permanents, default controller, leaving battlefield | **Supported** | Battlefield objects (`GameObject.isOnBattlefield` / `isBattlefieldObject`) track `defaultController`, Layer 2 control, and zone-leave expiry. | [`GameObject`](../../Mtg/Engine/Game/Object.lean), [`Game.move`](../../Mtg/Engine/Game/Movement.lean), [`Game.putOntoBattlefield`](../../Mtg/Engine/Game/Movement.lean) |
| **110.4** (110.4a–c) | Permanent types & non-permanent exclusion | **Partial** | `CardType.isPermanentType` covers artifact, battle, creature, enchantment, land, and planeswalker; Battles lack runtime defense/protector/combat semantics (see CR 310), and single-faced instant/sorcery cards lack an entry block in `move` (see CR 304.4 / 307.4). | [`CardType.isPermanentType`](../../Mtg/Engine/TypeLine.lean), [`EtbReplacementResult.stayInOriginInstantOrSorceryDfc`](../../Mtg/Engine/Game/EtbReplacements.lean) |
| **110.5** (110.5a–b) | Permanent statuses and default entry | **Partial** | `Status` models tapped/untapped, phased-in/phased-out, and face-up/face-down (Morph and Manifest), defaulting to untapped, face up, and phased in unless modified by ETB replacements. **Gaps**: flipped/unflipped status (CR 710 Kamigawa flip cards) is not modeled; Disguise and Cloak face-down statuses are not modeled. | [`Status`](../../Mtg/Engine/Game/Status.lean), [`Phasing.lean`](../../Mtg/Engine/Game/Phasing.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean) |

---

## 111. Tokens

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **111.1–111.4, 111.6, 111.9** | Token creation, ownership, characteristics, legendary tokens, non-cards | **Supported** | `TokenSpec` / `CustomTokenSpec` / `NamedCardToken` create tokens owned and controlled by the creating player (honoring CR 800.4b); tokens are permanents (`isToken := true`) and excluded from `ObjectCategory.card`. | [`TokenSpec`](../../Mtg/Engine/Card/Ability.lean), [`Token.lean`](../../Mtg/Engine/Card/Token.lean), [`Game.createOneToken`](../../Mtg/Engine/Game/Tokens.lean), [`Game.resolveTokenPrinted?`](../../Mtg/Engine/Game/Tokens.lean) |
| **111.5** | Instant/sorcery tokens cannot be created | **Supported** | Blocked in `tokenPrinted?`, `finalizeCopyTokenPrinted`, and `resolveTokenPrinted?`. | [`Game.resolveTokenPrinted?`](../../Mtg/Engine/Game/Tokens.lean), [`finalizeCopyTokenPrinted`](../../Mtg/Engine/Game/Tokens.lean) |
| **111.7–111.8** | Token SBA outside battlefield & cannot change zones after leaving | **Supported** | `runSingleSbaPassWith` ceases off-battlefield tokens (CR 704.5d); `Game.move` refuses to move tokens already outside `.battlefield`. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.move`](../../Mtg/Engine/Game/Movement.lean) |
| **111.10** (111.10a–x) | Predefined tokens | **Partial** | `PredefinedToken` and `predefinedTokenPrinted` implement Treasure (111.10a), Food (111.10b), Clue (111.10f), Powerstone (111.10h), Incubator (111.10i, DFC with *Phyrexian Token* back face), Monster Role (111.10k), Map (111.10s), Junk (111.10t), Lander (111.10u), Mutagen (111.10v), Vibranium (111.10w), and Heartwood (111.10x). **Not supported**: Gold (111.10c), Walker (111.10d), Shard (111.10e), Blood (111.10g), and the other Role tokens (Cursed 111.10j, Royal 111.10m, Sorcerer 111.10n, Virtuous 111.10p, Wicked 111.10q, Young Hero 111.10r). | [`PredefinedToken`](../../Mtg/Engine/Card/AbilityTypes.lean), [`predefinedTokenPrinted`](../../Mtg/Engine/Game/Tokens.lean) |
| **111.11** | Named card tokens | **Supported** | `NamedCardToken` resolves printed Oracle definitions for named-card tokens (e.g., *Black Lotus*, *Akroma, Angel of Wrath*, *Llanowar Elves*). | [`NamedCardToken`](../../Mtg/Engine/Card/AbilityTypes.lean), [`NamedCardToken.toCardDef`](../../Mtg/Engine/Card/NamedCards.lean) |
| **111.12** | Copy token of a nonexistent object (and LKI fallback) | **Supported** | Handled in `resolveTokenPrinted?` and `resolveCopyTokenCandidates`. | [`Game.resolveTokenPrinted?`](../../Mtg/Engine/Game/Tokens.lean), [`Game.resolveCopyTokenCandidates`](../../Mtg/Engine/Game/Tokens.lean) |
| **111.13** | Permanent spell copy becomes a token on resolution | **Supported** | `buildMoveArrival` marks resolving permanent spell copies as tokens on entering the battlefield. | [`buildMoveArrival`](../../Mtg/Engine/Game/Movement.lean) |

---

## 112. Spells

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **112.1–112.4** | Spells on the stack, casting, copies, resolution, countering | **Supported** | Covers card spells, stack spell copies (CR 707.10), permanent vs. instant/sorcery resolution, countering (`counterStackSpell`), and uncast-copy distinction (`Game.wasCast`). | [`StackEntry`](../../Mtg/Engine/Game/Stack.lean), [`ProposedSpell`](../../Mtg/Engine/Game/Stack.lean), [`Game.canCast`](../../Mtg/Engine/Game/Casting.lean), [`Game.castSpell`](../../Mtg/Engine/Game/CastSpell.lean), [`Game.resolveTopWith`](../../Mtg/Engine/Game/SpellResolution.lean), [`Game.counterStackSpell`](../../Mtg/Engine/Game/Movement.lean) |

---

## 113. Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **113.1–113.2** (113.1a–c, 113.2a–d) | Ability definitions, multiplicity, cumulative keywords | **Supported** | Distinguishes printed/granted abilities, stack ability objects, and ability text; preserves multiplicity for cumulative keywords (`KeywordAbility.isCumulative`). | [`Ability.lean`](../../Mtg/Engine/Card/Ability.lean), [`KeywordAbility.isCumulative`](../../Mtg/Engine/Card/Keywords.lean) |
| **113.3** (113.3a–d) | The four ability categories | **Supported** | Explicitly partitioned into `SpellAbility` (113.3a), `ActivatedAbility` (113.3b), `TriggeredAbility` (113.3c), and `StaticAbility` (113.3d). | [`SpellAbility`](../../Mtg/Engine/Card/Ability.lean), [`ActivatedAbility`](../../Mtg/Engine/Card/Ability.lean), [`TriggeredAbility`](../../Mtg/Engine/Card/Ability.lean), [`StaticAbility`](../../Mtg/Engine/Card/Ability.lean) |
| **113.4–113.5** | Mana abilities and loyalty abilities | **Supported** | Identified structurally via `ActivatedAbility.isManaAbility`, `TriggeredAbility.isManaAbility`, and `ActivatedAbility.isLoyaltyAbility` (see CR 605 and CR 606). | [`ActivatedAbility.isManaAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`ActivatedAbility.isLoyaltyAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`TriggeredAbility.isManaAbility`](../../Mtg/Engine/Card/Trigger.lean) |
| **113.6** (113.6a–p) | Zones where abilities function | **Partial** | `activeZones` controls triggered abilities across battlefield, command, stack, hand, graveyard, and exile; `validateActivationZone` supports battlefield, hand, graveyard, and exile; CDAs work in all zones; self-replacement statics work in any zone; `isGraveyardActiveL6Static` supports graveyard keyword grants. **Gaps**: `validateActivationZone` rejects `.command`, `.stack`, and `.library` activations (blocking activated abilities on emblems, commanders, or stack/library objects); arbitrary non-battlefield Layer 4/5/7 static abilities outside CDAs and cost modifiers are not generally scanned. | [`validateActivationZone`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean), [`isGraveyardActiveL6Static`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean) |
| **113.7** (113.7a) | Source of an ability & independence once on stack | **Supported** | Stack abilities live as independent `GameObject`s with `sourceId` and LKI fallback (`lastKnownBefore?`, `EventObject`). | [`Game.putStackAbility`](../../Mtg/Engine/Game/Allocation.lean), [`Game.lastKnownBefore?`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean) |
| **113.8–113.9** | Controller of stack abilities; abilities are not spells | **Supported** | `StackEntry` records ability controller and distinguishes stack abilities from spells so spell-only counters cannot counter abilities. | [`StackEntry`](../../Mtg/Engine/Game/Stack.lean), [`Game.counterStackSpell`](../../Mtg/Engine/Game/Movement.lean) |
| **113.10–113.12** | Adding, removing, preventing abilities; characteristic-setting distinction | **Partial** | Layer 6 (`evalLayer6Aux`, `applyLayer6Removal`) handles ability grants and timestamp-ordered removals (`AbilityRemoval.{loseIndestructible,loseKeywords,all}`), distinct from Layer 4/5/7 characteristic changes (113.11–113.12). **Gap (113.10)**: persistent `"can't have or gain [ability]"` rules that override later-timestamp grants are not separately modeled in `AbilityRemoval`. | [`evalLayer6Aux`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`applyLayer6Removal`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`AbilityRemoval`](../../Mtg/Engine/Game/Event/Specs.lean) |

---

## 114. Emblems

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **114.1–114.3, 114.5** | Command-zone non-card/non-permanent objects | **Supported** | `EmblemSpec` creates typeless `.command` objects (`Game.createCommandObject`, `representedByCard = false`), cleaned up when their owner leaves the game (CR 800.4a). | [`EmblemSpec`](../../Mtg/Engine/Card/Ability.lean), [`parseEmblemSpec?`](../../Mtg/Engine/Card/Parser/TokenEmblemGrammar.lean), [`Game.createCommandObject`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`Game.representedByCard`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean) |
| **114.4** | Abilities on emblems function in command zone | **Partial** | Static abilities across Layers 4–7 (`battlefieldAndEmblems`) and triggered abilities (`TriggerMatch/Match.lean`) function on emblems. **Gaps**: (1) `EmblemSpec.activatedAbilities` are parsed onto the emblem `CardDef`, but `validateActivationZone` rejects `.command`, so emblem activated abilities cannot be activated at runtime; (2) several replacement loops (`replaceZoneMove`, `gainLife`, `replaceLifeLossAmount`, `replaceMillCount`, `replaceCountersPutChoice`) scan `g.battlefield` rather than `g.battlefieldAndEmblems`, so replacement abilities on emblems are skipped there. | [`Game.battlefieldAndEmblems`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`validateActivationZone`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean) |

---

## 115. Targets

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **115.1–115.4** | Target slots, Aura targets, optional targets, "any target" | **Supported** | Every `"target"` word maps to a `TargetSlot` with `TargetDomain` (including `.anyTarget` for creatures, planeswalkers, battles, players), `GroupTargetConstraint`, and `CrossSlotConstraint`; single-slot duplicate targets are prohibited (115.3). | [`Target`](../../Mtg/Engine/Game/Object.lean), [`TargetSpec`](../../Mtg/Engine/Card/Targeting.lean), [`TargetSlot`](../../Mtg/Engine/Card/Targeting.lean), [`Game.legalTargetsForSpec`](../../Mtg/Engine/Game/Targeting.lean), [`Game.findValidAssignment`](../../Mtg/Engine/Game/Targeting.lean) |
| **115.5** | Spells and abilities cannot target themselves | **Supported** | Enforced via explicit `stackSelfId` across targeting, proposal legality, and resolution rechecks. | [`Game.legalTargetsForDomain`](../../Mtg/Engine/Game/Targeting.lean), [`Game.targetsAllIllegalForSpec`](../../Mtg/Engine/Game/SpellTargets.lean) |
| **115.6** | Only targeted spells/abilities target | **Supported** | Non-targeted choices (`"choose ..."`) bypass targeting, hexproof, shroud, protection-from-targeting, and ward. | [`ResolutionChoice`](../../Mtg/Engine/Game/Pending.lean), [`Targeting.lean`](../../Mtg/Engine/Game/Targeting.lean) |
| **115.7** (115.7a–d) | Changing or choosing new targets | **Partial** | **115.7a & 115.7d Supported**: mandatory single-target retargeting (`mustChange := true`) and optional copy retargeting (`mustChange := false`) via `StackOp.chooseNewTargets` and `ResolutionChoice.retargetStackObjects`. **Gaps**: holistic multi-target `"change the targets of"` feasibility (115.7b) and two-spell `"switch the targets of"` (115.7c) are not modeled. | [`StackOp.chooseNewTargets`](../../Mtg/Engine/Card/AbilityTypes.lean), [`retargetStackObjectAtSlot`](../../Mtg/Engine/Game/ResolutionChoices/Common.lean), [`Game.validTargetArrayForEntry`](../../Mtg/Engine/Game/SpellTargets.lean) |
| **115.8–115.10** | Targets of copies, "that target" references, resolution recheck | **Supported** | Copies inherit targets; `"target"` word check governs targeting; resolution rechecks every target slot (CR 608.2b). | [`Game.resolveTopWith`](../../Mtg/Engine/Game/SpellResolution.lean), [`Game.targetsAllIllegalForSpec`](../../Mtg/Engine/Game/SpellTargets.lean) |

---

## 116. Special Actions

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **116.1, 116.3** | Special actions do not use the stack; priority retained | **Supported** | Special actions execute immediately with `EventCause.specialAction` without stacking and preserve priority. | [`SpecialActionKind`](../../Mtg/Engine/Game/Object.lean), [`EventCause.specialAction`](../../Mtg/Engine/Game/Object.lean) |
| **116.2a** | Playing a land | **Supported** | `Action.playLand` → `Game.playLandWith` / `finishPlayLand`. | [`Action.playLand`](../../Mtg/Engine/Game/Player.lean), [`Game.playLandWith`](../../Mtg/Engine/Game/LandsAndMana.lean) |
| **116.2b** | Turning a face-down creature face up | **Partial** | Supported for Morph (mana morph costs) and Manifest creatures, bypassing Split Second (CR 702.61b). **Not supported**: non-mana morph costs, Disguise, and Cloak. | [`SpecialActionSpec.turnFaceUp`](../../Mtg/Engine/Card/KeywordExpand.lean), [`Game.activateAbility`](../../Mtg/Engine/Game/Activation.lean), [`Game.completeTurnFaceUpWith`](../../Mtg/Engine/Game/Casting/Completion.lean) |
| **116.2c–e** | Ending continuous effects, ignoring static abilities, *Circling Vultures* | **Not supported** | No special-action infrastructure for these card-specific actions. | — |
| **116.2f** | Suspending a card from hand | **Supported** | `Action.suspend` → `Game.suspendCard`. | [`Action.suspend`](../../Mtg/Engine/Game/Player.lean), [`Game.suspendCard`](../../Mtg/Engine/Game/Activation.lean) |
| **116.2g** | Putting a Companion into hand | **AST / Reserved** | `SpecialActionKind.companionToHand` declared in `Object.lean` only; no runtime handler. | [`SpecialActionKind.companionToHand`](../../Mtg/Engine/Game/Object.lean) |
| **116.2h** | Foretelling a card | **AST / Reserved** | `SpecialActionKind.foretell` declared in `Object.lean` only; no runtime handler. | [`SpecialActionKind.foretell`](../../Mtg/Engine/Game/Object.lean) |
| **116.2i–j** | Rolling the planar die; turning a Conspiracy face up | **Not supported** | Planechase and Conspiracy Draft are unmodeled. | — |
| **116.2k** | Plotting a card | **AST / Reserved** | `SpecialActionKind.plot` declared in `Object.lean` only; no runtime handler. | [`SpecialActionKind.plot`](../../Mtg/Engine/Game/Object.lean) |
| **116.2m** | Unlocking a locked Room door | **AST / Reserved** | `SpecialActionKind.unlockDoor` declared in `Object.lean` only; no runtime handler. | [`SpecialActionKind.unlockDoor`](../../Mtg/Engine/Game/Object.lean) |

---

## 117. Timing and Priority

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **117.1–117.7** | Priority windows, retention, passing, stack resolution, SBA/trigger check before priority, untap/cleanup rules | **Supported** | Full priority cycle (`Game.hasPriority`, `Game.pass`, `consecutivePasses`), SBA fixpoint + APNAP trigger stacking before priority (117.5), no priority in untap (117.6) or normal cleanup, and priority loop in cleanup when SBAs/triggers occur (CR 514.3a). | [`Game.hasPriority`](../../Mtg/Engine/Game/Timing.lean), [`Game.pass`](../../Mtg/Engine/Game/PriorityActions.lean), [`Game.applyAction`](../../Mtg/Engine/Game/Actions.lean), [`Game.runSbaFixpointCore`](../../Mtg/Engine/Game/Trampoline.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |

---

## 118. Costs

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **118.1–118.4** | Mana/non-mana costs, mana-ability windows, resource sufficiency, `X` | **Partial** | `CostSpec` / `CostItem` cover mana, loyalty, tap, life, sacrifice, discard, exile, counters, return-to-hand, put-on-library, behold, reveal, unattach, forage (optional), and disjunctive `.or` costs. **Gaps**: `{Q}` untap (`CostItem.untapSelf`), Collect Evidence, Waterbend, Energy (`{E}`), Ticket (`{TK}`), and Snow (`{S}`) costs are not executed at runtime; `ManaAbilityDef.hasUnmodeledCostItem` limits exotic non-mana costs on mana abilities. | [`CostSpec`](../../Mtg/Engine/Card/Cost.lean), [`CostItem`](../../Mtg/Engine/Card/Cost.lean), [`Game.playManaCost`](../../Mtg/Engine/Game/Costs.lean), [`ActivationCosts.lean`](../../Mtg/Engine/Game/ActivationCosts.lean), [`ManaAbilityDef.hasUnmodeledCostItem`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean) |
| **118.5–118.6** | Zero `{0}` costs and unpayable nonexistent costs | **Supported** | `ManaCost.zero` (payable `{0}`) is strictly distinguished from `ManaCost.empty` (unpayable nonexistent cost, e.g., Suspend-only cards). | [`ManaCost.zero`](../../Mtg/Engine/Mana.lean), [`ManaCost.empty`](../../Mtg/Engine/Mana.lean), [`Game.isNoManaCostSuspendCard`](../../Mtg/Engine/Game/Casting.lean) |
| **118.7** (118.7a–g) | Cost reductions and cost changes | **Supported** | `CostModification` (`.increaseGeneric`, `.reduceGeneric`, `.reduceMana`) handles generic and colored reductions (including excess colored reduction spilling to generic when specified). | [`CostModification`](../../Mtg/Engine/Card/AbilityTypes.lean), [`Game.playManaCost`](../../Mtg/Engine/Game/Costs.lean) |
| **118.8–118.9** (118.8a–d, 118.9a–d) | Additional costs and alternative costs (at most one alternative) | **Supported** | Enforces the single-alternative-cost rule (CR 118.9a) and supports additional costs (Kicker, Multikicker, Squad, Replicate, Casualty, Gift, Teamwork, Escalate, Entwine, sacrifice/discard/behold) and alternative costs (Morph, Impending, Evoke, Escape, Overload, Web-slinging, Mayhem, Flashback, Miracle, Sneak, Beam me up, static free/alt costs, life-for-mana). | [`AdditionalCostSpec`](../../Mtg/Engine/Card/Cost.lean), [`AlternativeCostSpec`](../../Mtg/Engine/Card/Cost.lean), [`CastExtras.lean`](../../Mtg/Engine/Game/CastExtras.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean) |
| **118.10–118.14** | Single-use payments, cost modification, optional/`unless` costs, hybrid/Phyrexian, mana of any type | **Supported** | Enforces reservation disjointness (`ActivationCosts/Reservations.lean`), resolution `optional`/`unlessPays` costs, non-greedy hybrid/twobrid/Phyrexian payment, and `spendManaAsAnyColor` / `anyMana` rules. | [`ActivationCosts/Reservations.lean`](../../Mtg/Engine/Game/ActivationCosts/Reservations.lean), [`stepInterpOptional`](../../Mtg/Engine/Game/Interpreter/OptionalStep.lean), [`stepInterpUnlessPays`](../../Mtg/Engine/Game/Interpreter/OptionalStep.lean), [`ManaPool.payUnits?`](../../Mtg/Engine/Mana.lean) |

---

## 119. Life

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **119.1** | Starting life totals | **Partial** | 20 solo / 30 Two-Headed Giant supported; Commander/Brawl/Vanguard/Archenemy starting life totals are not auto-applied (see CR 103.4). | [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean), [`Player.life`](../../Mtg/Engine/Game/Player.lean) |
| **119.2–119.9** | Damage→life loss, paying life, setting life, 0-life loss, "can't gain life" / "life total can't change", 0 life, simultaneous lifelink aggregation | **Supported** | Signed `Player.life : Int`, `canPayLife` / `payLifeCost` (allowing `0` at ≤ 0 life), `setLife` converting deltas to gain/loss with replacements, `cantGainLife` / `lifeLocked` / `lifeCantChange`, and aggregated lifelink. *(Note: in Two-Headed Giant, `cantGainLife` does not currently propagate across teammates; see CR 810.9g.)* | [`Game.gainLife`](../../Mtg/Engine/Game/Damage.lean), [`Game.loseLife`](../../Mtg/Engine/Game/Damage.lean), [`Game.setLife`](../../Mtg/Engine/Game/Damage.lean), [`Game.applyAggregatedLifelinkSince`](../../Mtg/Engine/Game/Damage.lean), [`Game.payLifeCost`](../../Mtg/Engine/Game/ActivationCosts.lean), [`applyLifeEvent`](../../Mtg/Engine/Game/State/PlayerReducers.lean) |
| **119.10** | Two-Headed Giant shared team life | **Partial** | `applyLifeEvent` synchronizes life across teammates; see CR 810.9 for `cantGainLife` and life-setting edge gaps. | [`applyLifeEvent`](../../Mtg/Engine/Game/State/PlayerReducers.lean) |

---

## 120. Damage

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **120.1–120.2, 120.4–120.10** | Damage recipients, sources, processing sequence, excess damage, cleanup clearing, 0 damage, triggers | **Partial** | Full batched damage pipeline (`DamageEvent.dealt` + single-writer result events), LKI sources, `lethalDamageThreshold` excess damage (120.4a / 120.10), 0-damage suppression (120.8), and cleanup clearing (120.6). **Gap**: Battles (120.1 / 120.3h) do not receive defense-counter removal. | [`Game.replaceDamage`](../../Mtg/Engine/Game/Damage.lean), [`Game.dealDamageFrom`](../../Mtg/Engine/Game/Damage.lean), [`Game.dealDamageToPlayer`](../../Mtg/Engine/Game/Damage.lean), [`Game.lethalDamageThreshold`](../../Mtg/Engine/Game/Damage.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean) |
| **120.3a–c, 120.3e–g** | Life loss, Infect poison, planeswalker loyalty, marked creature damage, lifelink, toxic | **Supported** | Committed atomically inside the damage batch as single-writer sibling events (`LifeEvent.lost`, `PermanentEvent.counters`, `DamageEvent.marked`, `LifeEvent.gained`). | [`Game.applyMarkedDamage`](../../Mtg/Engine/Game/Damage.lean), [`Game.dealDamageToPlayer`](../../Mtg/Engine/Game/Damage.lean), [`Game.damageSourceHasInfect`](../../Mtg/Engine/Game/Damage.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean) |
| **120.3d** | Infect / Wither `-1/-1` counters on creatures | **Partial** | **Infect Supported** (`applyMarkedDamage` places `-1/-1` counters). **Wither Not supported** (no `wither` keyword). | [`Game.applyMarkedDamage`](../../Mtg/Engine/Game/Damage.lean), [`Game.damageSourceHasInfect`](../../Mtg/Engine/Game/Damage.lean) |
| **120.3h** | Damage to Battles removes defense counters | **AST / Reserved** | `DamageRecipient.battle` slot exists, but `applyMarkedDamage` and `lethalDamageThreshold` check only creatures and planeswalkers. | [`DamageRecipient.battle`](../../Mtg/Engine/Game/Event/Rules.lean), [`Game.applyMarkedDamage`](../../Mtg/Engine/Game/Damage.lean) |

---

## 121. Drawing a Card

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **121.1–121.5** | Drawing one card at a time, empty-library loss attempt, distinct from "put into hand" | **Partial** | `Game.draw` / `drawOneCard` / `drawOneWithReplacements` draw sequentially (`ZoneVerb.draw` distinct from `.put`) and record `drawFromEmptyAttempted` for CR 704.5b. **Gap**: no static `"can't draw cards"` or per-turn draw-cap rule (121.2). | [`Game.draw`](../../Mtg/Engine/Game/Library.lean), [`Game.drawOneCard`](../../Mtg/Engine/Game/Library.lean), [`Game.drawOneWithReplacements`](../../Mtg/Engine/Game/Library.lean), [`sbaApplyPlayerLosses`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **121.6–121.9** | Draw replacements, replacement-generated draws, mid-cast draws, reveal-as-drawn (Miracle) | **Supported** | Handles extra draws, draw redirection (*Notion Thief*), reveal-until (*Abundance*), empty-library win (*Laboratory Maniac*), Dredge, and Miracle reveal prompts (`OptionChoiceKind.miracleReveal` / `Game.drawPaused`). | [`Game.drawOneWithReplacements`](../../Mtg/Engine/Game/Library.lean), [`Game.drawPaused`](../../Mtg/Engine/Game/Library.lean), [`Game.miracleCostOf?`](../../Mtg/Engine/Game/Timing.lean) |

---

## 122. Counters

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **122.1a** | `+X/+Y` and `-X/-Y` counters | **Partial** | `+1/+1` and `-1/-1` counters are fully modeled in `CounterKind` and Layer 7c `snapshotPTAux`. **Not supported**: non-standard P/T counters (`+2/+2`, `+1/+0`, `-0/-1`, etc.). | [`CounterKind`](../../Mtg/Engine/Card/Counter.lean), [`snapshotPTAux`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **122.1b** | Keyword counters | **Supported** | All CR 122.1b keyword counters (`CounterKind.keywordCounters` / `CounterKind.grantedKeyword?`) apply in Layer 6 at their CR 613.7c counter timestamps. | [`CounterKind.grantedKeyword?`](../../Mtg/Engine/Card/Keywords.lean), [`CounterKind.keywordCounters`](../../Mtg/Engine/Card/Keywords.lean), [`evalLayer6Prepare`](../../Mtg/Engine/Game/Layers/Layer6.lean) |
| **122.1c–f, 122.1h, 122.1j** | Shield, Stun, Loyalty, Poison, Finality, and Hone counters | **Supported** | Shield damage/destroy replacement (122.1c), stun untap replacement (122.1d), planeswalker loyalty (122.1e), player/team poison (122.1f), finality exile replacement (122.1h), and Equipment hone `+1/+0` bonus in Layer 7c (122.1j) are all modeled. | [`CounterKind`](../../Mtg/Engine/Card/Counter.lean), [`Damage.lean`](../../Mtg/Engine/Game/Damage.lean), [`Leaving/Permanent.lean`](../../Mtg/Engine/Game/Leaving/Permanent.lean), [`Pumps.lean`](../../Mtg/Engine/Game/Pumps.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **122.1g, 122.1i** | Defense counters and Rad counters | **Not supported** | Neither `defense` nor `rad` (nor `energy`, `experience`, `ticket`) exists in `CounterKind`. | [`CounterKind`](../../Mtg/Engine/Card/Counter.lean) |
| **122.2–122.3** | Counters lost on zone change; `+1/+1` & `-1/-1` annihilation | **Supported** | Zone transitions reset `Status.counters`; CR 704.5q annihilation removes matched pairs in `.counterAnnihilation`. | [`Game.applyZoneMovedEvent`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **122.4** | Counter-limit SBA | **AST / Reserved** | `StateBasedAction.counterLimit` is declared in `Object.lean` but never checked in `StateBasedActions.lean`. | [`StateBasedAction.counterLimit`](../../Mtg/Engine/Game/Object.lean) |
| **122.5–122.9** | Moving counters, "put a counter" (incl. ETB counters), Nth-counter triggers, LKI counter copying | **Partial** | **122.5–122.6 & 122.8–122.9 Supported**: moving counters emits paired removal+placement, `GameEvent.countersPut` unifies ETB/created/standalone counter placement (CR 122.6), and LKI counter copying (`CounterModifyMode.copyFromLki`) works across simultaneous deaths. **Gap**: generic `"When the Nth [kind] counter is put"` triggers outside Saga `.counterThreshold` (122.7) and persistent cross-zone counters (e.g., *Skullbriar*) are not generally modeled. | [`GameEvent.countersPut`](../../Mtg/Engine/Game/Event/TurnQueries.lean), [`Game.putCountersCore`](../../Mtg/Engine/Game/Expiry.lean), [`Game.replaceCountersPutChoice`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`execCounterOpStep`](../../Mtg/Engine/Game/Interpreter/Permanent.lean) |

---

## 123. Stickers

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **123.1–123.9** | Sticker sheets, placing/retaining stickers, name/art/ability/P&T stickers | **Not supported** | Stickers and ticket counters are intentionally unmodeled (see [`architecture.md`](../architecture.md#non-goals-unmodeled-cr-subsystems)). | — |
