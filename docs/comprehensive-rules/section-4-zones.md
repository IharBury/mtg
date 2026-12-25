# Comprehensive Rules Support — Section 4: Zones (CR 400–408)

Rule-by-rule support audit for **Section 4: Zones** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 400. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **400.1–400.2** | Standard zones, shared vs. player-owned, public vs. hidden | **Supported** | `Zone` and `ZoneKind` model library, hand, battlefield, graveyard, stack, exile, command, ante, and outside-the-game, with `isPublic`, `isHidden`, `isOwned`, `owner?`, per-player arrays, and `StateIndex` zone caches. | [`Zone`](../../Mtg/Engine/Zone.lean), [`ZoneKind`](../../Mtg/Engine/Card/Primitives.lean), [`StateIndex`](../../Mtg/Engine/Game/State/Index.lean) |
| **400.3** | Cards only enter their owner's library, graveyard, or hand | **Formally proved** | Centrally enforced across every owned-zone transition via `Zone.toOwnerZone`: `materializeMovedObject`, `Game.applyZoneMovedEvent` (both existing and fresh-object branches), and `Game.applyZoneCreatedEvent` clamp any `.library _`, `.hand _`, or `.graveyard _` destination to `owner`'s corresponding zone while preserving shared zones (`.battlefield`, `.stack`, `.exile`, `.command`, `.ante`) and `.outside _`. `Game.replaceZoneMove` and `replaceMergedCardComponent` clamp `initialDest` to `old.owner` *before* evaluating CR 616.1 replacements (so owner-scoped and opponent-graveyard replacements see the owner's graveyard) and clamp the resulting `dest` afterward; `Game.move` clamps `dest` prior to pause deferral, replacement evaluation, movement recording, and CR 731.3 merged-component splitting; `Game.returnToHand`, `Game.moveIdsInOrder` / `requestOrderInto`, `Game.flushQueuedLinkedExile`, `Game.runMoveBatch`, `finishLibraryPlacement`, `moveOneObject`, `execMoveZone` (grouping mixed-owner `.bottomRandom` permanents by `o.owner` in CR 101.4 APNAP order), `ContStep`, `distinctSearchMoveStep`, `stepTakeOnePerCardType`, `stepTakeOnePerExactColorPair`, `Leaving/Redirect`, and `ResolutionChoices/BoolAndObjects` all route hand/library/graveyard destinations, logs, shuffles, and `followMovedToZone?` checks to `o.owner`. Kernel-checked formal proofs in [`Zone.lean`](../../Mtg/Engine/Zone.lean) (Tier-A) and [`Proofs/RulesOwnerZone.lean`](../../Mtg/Engine/Proofs/RulesOwnerZone.lean) (Tier-B) cover `Zone.toOwnerZone` algebraic/classification/idempotence laws, `materializeMovedObject` invariants, `insertIntoZoneList` seat-isolation theorems (including CR 810.5 Two-Headed Giant teammate isolation), `applyZoneMovedEvent` (existing + fresh branches), `applyZoneEvent`, `applyZoneCreatedEvent`, `replaceZoneMove` pre/post clamping and player-independence, `returnToHand`, `finishLibraryPlacement`, `moveOneObject`, `stepTakeOnePerCardType`, and `stepTakeOnePerExactColorPair`; `partial` `Game.move` delegates directly to kernel-proved `Zone.toOwnerZone`, `replaceZoneMove`, and `applyZoneMovedEvent` and is exercised end-to-end across stolen permanents, stack spells, CR 616.1 replacements, tokens, face-down/melded/mutated objects, 3-player FFA, 2HG, and `Game.replayEvents` determinism in [`Tests/OwnerZone.lean`](../../Mtg/Engine/Tests/OwnerZone.lean). | [`Zone.toOwnerZone`](../../Mtg/Engine/Zone.lean), [`materializeMovedObject`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.applyZoneMovedEvent`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.applyZoneCreatedEvent`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.replaceZoneMove`](../../Mtg/Engine/Game/Movement.lean), [`Game.move`](../../Mtg/Engine/Game/Movement.lean), [`Game.returnToHand`](../../Mtg/Engine/Game/Costs.lean), [`Game.moveIdsInOrder`](../../Mtg/Engine/Game/Library.lean), [`Game.finishLibraryPlacement`](../../Mtg/Engine/Game/Interpreter/MoveZoneHelpers.lean), [`Game.moveOneObject`](../../Mtg/Engine/Game/Interpreter/MoveZoneHelpers.lean), [`RulesOwnerZone.lean`](../../Mtg/Engine/Proofs/RulesOwnerZone.lean), [`OwnerZone.lean`](../../Mtg/Engine/Tests/OwnerZone.lean) |
| **400.4** (400.4a–b) | Zone-entry prohibitions for certain card types | **Partial** | **400.4a Supported**: all instant and sorcery cards (single-faced, Kindred/multi-type, non-Room split, and DFC faces) remain in their previous zone when instructed to enter the battlefield face up (`cardFaceIsInstantOrSorcery`, `etbBlockedAsInstantOrSorcery`, `stayInOriginInstantOrSorcery`, `tokenProhibited`, see CR 304.4 / 307.4; scoped proofs in `Proofs/RulesInstantSorceryNoBf.lean`). **400.4b Not supported**: nontraditional command-zone card confinement (conspiracy, phenomenon, plane, scheme, vanguard) is unmodeled. | [`cardFaceIsInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`EtbReplacementResult.stayInOriginInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Game.resolveTokenPrinted?`](../../Mtg/Engine/Game/Tokens.lean), [`RulesInstantSorceryNoBf.lean`](../../Mtg/Engine/Proofs/RulesInstantSorceryNoBf.lean) |
| **400.5–400.6** | Ordered zones; zone-change event determination & replacements | **Supported** | Library, graveyard, and stack preserve exact order (`Player.library`, `Player.graveyard`, `Game.stack`); `replaceZoneMove` and `applyEtbReplacements` run CR 614–616 replacements before recording `ZoneEvent.moved`. | [`Game.insertIntoZoneList`](../../Mtg/Engine/Game/State/Core.lean), [`Game.replaceZoneMove`](../../Mtg/Engine/Game/Movement.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean) |
| **400.7** (400.7a–m) | New object identity on zone change and exceptions | **Partial** | `Game.move` allocates a fresh `ObjectId`, bumps `timestamp`, resets `Status`, and expires leaving-zone effects. **Supported exceptions**: spell-to-permanent effects/abilities/history (`stackSpellIdOf`, `chosenXOf?`, `wasCast`, `manaUnitsSpentOn`, 400.7a–d), single-hop zone-change followers (`followMovedToZone?`, `followMovedWithOrigin?`, `followMilledPublic?`, 400.7e–f, 400.7j), granted cast/play permissions (`hasFlashbackPermission`, `exilePlayPermissions`, 400.7g–i), linked exile (`linkedExile`), and perpetual/commander persistence (`remapPerpetualEffects`, `isCommander`). **Not supported**: Madness exile tracking (400.7k) and Sticker retention (400.7m). | [`Game.move`](../../Mtg/Engine/Game/Movement.lean), [`Game.followMoved`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.followMovedToZone?`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.followMilledPublic?`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.remapPerpetualEffects`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`GameEvent.stackSpellIdOf`](../../Mtg/Engine/Game/Event/CastQueries.lean), [`Game.lastKnownBefore?`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean) |
| **400.8** | Exiling an already-exiled card creates a new object | **Partial** | `Game.move` mints a new `ObjectId` when called with `dest == old.zone` (supporting re-exiling), though individual callers such as `moveOneObject .exile` guard against same-zone moves depending on context. | [`Game.move`](../../Mtg/Engine/Game/Movement.lean), [`Game.moveOneObject`](../../Mtg/Engine/Game/Interpreter/MoveZoneHelpers.lean) |
| **400.9–400.10** | Command-zone face-down turn and command-zone re-entry | **Not supported** | Conspiracy face-down command-zone actions and command-zone re-entry are unmodeled. | — |
| **400.11** (400.11a–c) | Outside the game & sideboards | **Supported** | Sideboard cards live in `Zone.outside p` (`Player.sideboard`, `Game.materializeSideboard`) so wish effects can access them while keeping them outside gameplay zones. | [`Zone.outside`](../../Mtg/Engine/Zone.lean), [`Game.materializeSideboard`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`Game.outsideCards`](../../Mtg/Engine/Game/ResolutionHelpers.lean) |
| **400.12** | Operations on all objects in a zone | **Supported** | `ObjectExpr.inZones` and zone-wide move/shuffle instructions act on all objects currently in the named zone. | [`ObjectExpr.inZones`](../../Mtg/Engine/Card/Expr.lean), [`Interpreter/MoveZone.lean`](../../Mtg/Engine/Game/Interpreter/MoveZone.lean) |

---

## 401. Library

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **401.1–401.7** | Hidden ordered deck, top/bottom/Nth placement, shuffling, top-card visibility & casting from top | **Supported** | `Player.library : Array ObjectId` (back = top), `LibraryPosition` (`.top`, `.bottom`, `.fromTop` clamping to bottom per 401.7, `.shuffledIn`), `drawOneCard`, `shuffleLibrary`, `LibrarySearch.lean`, and `canLookAtLibraryTop` / `mayPlayFromLibraryTop` (respecting `castingFromTop` so the next top card stays hidden mid-cast per 401.5). | [`Player.library`](../../Mtg/Engine/Game/Player.lean), [`LibraryPosition`](../../Mtg/Engine/Card/Primitives.lean), [`Game.insertIntoZoneList`](../../Mtg/Engine/Game/State/Core.lean), [`Library.lean`](../../Mtg/Engine/Game/Library.lean), [`LibrarySearch.lean`](../../Mtg/Engine/Game/LibrarySearch.lean), [`Game.canLookAtLibraryTop`](../../Mtg/Engine/Game/Timing.lean) |

---

## 402. Hand

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **402.1, 402.3** | Hidden player hand; looking at / playing from opponent's hand | **Supported** | `Player.hand : Array ObjectId`, visible-mode hand hiding (`Demo/Render.lean`), hand reveals (`execMoveZoneRevealChoice`), and play-from-opponent's-hand permissions (`mayPlayFromOtherHand`, `mayPlayLandFromOtherHand`). | [`Player.hand`](../../Mtg/Engine/Game/Player.lean), [`Game.mayPlayFromOtherHand`](../../Mtg/Engine/Game/Timing.lean), [`Mtg/Demo/Render.lean`](../../Mtg/Demo/Render.lean) |
| **402.2** | Maximum hand size (default 7, continuous modifiers, no maximum) | **Partial** | `Player.maxHandSize := some 7` and timestamp-ordered `Game.effectiveMaxHandSize` (including `none` for no maximum) work. **Gaps**: (1) `discardToMaxHandSize` auto-discards from the back of the hand instead of letting the active player choose cards (see CR 514.1); (2) `effectiveMaxHandSize` scans `g.battlefield` and `g.activeEffects`, omitting command-zone emblems. | [`Player.maxHandSize`](../../Mtg/Engine/Game/Player.lean), [`Game.effectiveMaxHandSize`](../../Mtg/Engine/Game/Pumps.lean), [`Game.discardToMaxHandSize`](../../Mtg/Engine/Game/Turns.lean) |

---

## 403. Battlefield

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **403.1–403.5** | Shared public permanent zone, controller, re-entry identity, non-permanent exclusion | **Supported** | `Zone.battlefield` indexed via `StateIndex.battlefieldIds`, separating phased-in (`isOnBattlefield`) from phased-out (`isBattlefieldObject`) permanents, Layer 2 control, ETB replacements, new `ObjectId` on re-entry, and full instant/sorcery battlefield exclusion (see CR 304.4 / 307.4). | [`Zone.battlefield`](../../Mtg/Engine/Zone.lean), [`StateIndex.battlefieldIds`](../../Mtg/Engine/Game/State/Index.lean), [`GameObject.isOnBattlefield`](../../Mtg/Engine/Game/Object.lean), [`Game.putOntoBattlefield`](../../Mtg/Engine/Game/Movement.lean) |

---

## 404. Graveyard

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **404.1–404.2** | Public ordered discard/death pile, graveyard targeting, casting, and graveyard abilities | **Supported** | `Player.graveyard : Array ObjectId` preserves insertion order; supports graveyard targeting, graveyard casting/plays (Flashback, Escape, Retrace, Mayhem, Beam me up, `selfGraveyardAltCosts`, once-per-turn graveyard permanent/land plays), graveyard-active activations (Unearth, Encore), and graveyard Layer 6 statics (`isGraveyardActiveL6Static`). | [`Player.graveyard`](../../Mtg/Engine/Game/Player.lean), [`Game.moveToOwnerGraveyard`](../../Mtg/Engine/Game/Movement.lean), [`Game.legalGraveyardCardTargets`](../../Mtg/Engine/Game/Targeting.lean), [`Game.mayPlayFromGraveyard`](../../Mtg/Engine/Game/Timing.lean), [`isGraveyardActiveL6Static`](../../Mtg/Engine/Game/Layers/Layer6.lean) |
| **404.3** | Owner chooses order when multiple cards enter graveyard simultaneously | **Not supported** | `moveSimultaneousToGraveyard` inserts simultaneous cards in deterministic array order without prompting the owner for relative graveyard ordering. | [`Game.moveSimultaneousToGraveyard`](../../Mtg/Engine/Game/Movement.lean) |

---

## 405. Stack

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **405.1–405.6** | Shared LIFO zone for spells and abilities; special actions and mana abilities bypass stack | **Supported** | `Zone.stack` / `Game.stack : Array StackEntry` resolves LIFO from `stack.back?`; stores spells, spell copies, activated/triggered/delayed/reflexive abilities; special actions and CR 605 mana abilities resolve without using the stack. | [`Zone.stack`](../../Mtg/Engine/Zone.lean), [`StackEntry`](../../Mtg/Engine/Game/Stack.lean), [`Game.resolveTopWith`](../../Mtg/Engine/Game/SpellResolution.lean), [`LandsAndMana.lean`](../../Mtg/Engine/Game/LandsAndMana.lean), [`ManaAbilities.lean`](../../Mtg/Engine/Game/ManaAbilities.lean) |

---

## 406. Exile

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **406.1–406.2, 406.4–406.8** | Shared public exile zone, counters on exiled cards, play permissions, linked exile | **Supported** | `Zone.exile` indexed via `StateIndex.exileIds`; supports counters on exiled cards (Suspend time, Dauthi void), exile play permissions (`PlayPermission`, Adventure, Prepare, Rebound, impulse casts), and CR 607/610.3 linked exile (`linkedExile`, `exiledBy`, `runLinkedExileBatch`). | [`Zone.exile`](../../Mtg/Engine/Zone.lean), [`StateIndex.exileIds`](../../Mtg/Engine/Game/State/Index.lean), [`PlayPermissions.lean`](../../Mtg/Engine/Game/Layers/PlayPermissions.lean), [`Game.runLinkedExileBatch`](../../Mtg/Engine/Game/Movement.lean) |
| **406.3** | Face-down exiled cards & per-player viewing permissions | **Partial** | `Status.faceDown` is preserved in `.exile` (`Game.isFaceDownExiled`), masking live and LKI characteristic queries to no characteristics per CR 406.3a (empty name/types/subtypes/colors, mana value 0) while preserving card identity in `viewIsCard` (CR 108.2) and unmasking authorized play/cast paths via `Game.playBaseCard`, `Game.unmaskExiledForPlay`, and `Game.actualPrintedManaCost?`. Demo rendering (`Mtg.Demo.Render.canSeeExiledObject`) hides face-down exiled cards by default (including from their owner) and reveals them only to authorized viewers (Foretell `foretoldBy`, active `mayLookAt`/`faceDown` play permissions, and `PlayerEvent.lookedAt` while still in the game, plus CR 724.4 turn control). **Gap**: no dedicated engine-level per-player viewing ACL tracks non-`PlayPermission` look-then-exile-face-down permissions (such as Hideaway) independently of `PlayerEvent.lookedAt`. | [`Game.applyZoneMovedEvent`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Game.isFaceDownExiled`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.playBaseCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.unmaskExiledForPlay`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`viewIsCard`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean), [`Game.actualPrintedManaCost?`](../../Mtg/Engine/Game/Layers/PlayPermissions.lean), [`Mtg.Demo.Render.canSeeExiledObject`](../../Mtg/Demo/Render.lean) |

---

## 407. Ante

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **407.1–407.4** | Ante zone and ownership-wager rules | **AST / Reserved** | `Zone.ante`, `ZoneKind.ante`, `StateIndex.anteIds`, and CR 800.4n leave-game preservation exist (`Targeting.lean` excludes `.ante`); no ante game setup or ante card mechanics exist. | [`Zone.ante`](../../Mtg/Engine/Zone.lean), [`StateIndex.anteIds`](../../Mtg/Engine/Game/State/Index.lean), [`objectLeavesTheGame`](../../Mtg/Engine/Game/Leaving/Permanent.lean) |

---

## 408. Command

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **408.1–408.3** | Command zone for emblems, commanders, and variant cards | **Partial** | `Zone.command` / `StateIndex.commandIds` host emblems (static, triggered, and activated abilities work; see CR 114.4 for the replacement-loop gap) and materialized `Seat.commanders` (with `isCommander` predicates, `.command` Eminence triggers, and CR 903.8 command-zone spell casting & independent per-commander `{2}` tax via `Game.mayPlayFromCommand` / `playManaCost` / `GameEvent.commanderCastCountFromCommandFor`). **Not supported**: command-zone return SBA/replacement (CR 903.9), command-zone land plays, and Plane/Phenomenon/Vanguard/Scheme/Conspiracy/Dungeon command-zone gameplay. | [`Zone.command`](../../Mtg/Engine/Zone.lean), [`StateIndex.commandIds`](../../Mtg/Engine/Game/State/Index.lean), [`Game.createCommandObject`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`Game.battlefieldAndEmblems`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.mayPlayFromCommand`](../../Mtg/Engine/Game/Timing.lean), [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean) |
