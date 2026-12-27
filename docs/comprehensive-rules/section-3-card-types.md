# Comprehensive Rules Support — Section 3: Card Types (CR 300–315)

Rule-by-rule support audit for **Section 3: Card Types** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 300. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **300.1–300.2** | List of card types; multi-type objects inherit all rules of each type | **Supported** | All CR 300.1 card types exist in `CardType`, `CardDef.types : Array CardType` supports multi-type cards, and Layer 4 (`evalLayer4Full`) evaluates all types uniformly. *(Supplemental/non-traditional types CR 309–315 lack runtime subsystems as detailed below.)* | [`CardType`](../../Mtg/Engine/TypeLine.lean), [`CardDef`](../../Mtg/Engine/Card/CardDef.lean), [`Game.evalLayer4Full`](../../Mtg/Engine/Game/Layers/Layer4.lean) |

---

## 301. Artifacts

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **301.1–301.4** | Casting, resolving, artifact subtypes, artifact characteristics | **Supported** | Standard permanent casting, resolution, Layer 4 subtype correlation (`artifactTypes`), Improvise (`tapArtifactsForImprovise`), and predefined artifact tokens (Treasure, Food, Clue, Powerstone, Incubator, Map, Junk, Lander, Mutagen, Vibranium, Heartwood). | [`CardType.artifact`](../../Mtg/Engine/TypeLine.lean), [`artifactTypes`](../../Mtg/Engine/TypeLine.lean), [`Game.tapArtifactsForImprovise`](../../Mtg/Engine/Game/Pumps.lean), [`predefinedTokenPrinted`](../../Mtg/Engine/Game/Tokens.lean) |
| **301.5** (301.5a–f) | Equipment | **Supported** | Equip sorcery-speed activation (CR 702.6), `canAttachEquipmentTo` / `attachSourceTo` (preventing creature/battle attachment and enforcing protection), Living Weapon, Hone counters, and illegal Equipment SBA unattachment (CR 704.5n). | [`Game.canAttachEquipmentTo`](../../Mtg/Engine/Game/Attachments.lean), [`Game.attachSourceTo`](../../Mtg/Engine/Game/Attachments.lean), [`KeywordAbility.equipActivatedAbility`](../../Mtg/Engine/Card/KeywordExpand.lean), [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **301.6** | Fortifications | **Supported** | `CardSubtype.fortification`, `Game.isFortification`, `Game.attachedFortificationCount`, Fortify sorcery-speed activation (CR 702.67), `canAttachFortificationTo` / `canAttachSourceTo` / `attachSourceTo` (adapting CR 301.5a–f to lands, enforcing CR 301.6's creature-vs-land clarification so creature Fortifications cannot fortify while non-creature land Fortifications can fortify other lands without fortifying themselves, CR 101.2 dual Equipment+Fortification requiring a land creature, CR 310.10 battle non-attachment, and CR 702.16d protection), CR 301.5e / 303.4h ETB unattachment on illegal/missing hosts or players (`applyEtbReplacements`), CR 301.5f non-Fortification `"fortified land"` scope resolution (`StaticAbility.scopeFortifiedLand`, `matchesStaticScopeCore`, `scopeMatchesL4`), and CR 704.5n–p illegal/player-attachment SBA unattachment (`runSingleSbaPassWith`). Scoped kernel-checked formal proofs live in `Proofs/RulesFortifyLayer6.lean` and `Proofs/RulesFortify.lean`, backed by end-to-end tests in `Tests/Fortify.lean`. | [`CardSubtype.fortification`](../../Mtg/Engine/TypeLine.lean), [`Game.isFortification`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Game.canAttachFortificationTo`](../../Mtg/Engine/Game/Attachments.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`RulesFortifyLayer6.lean`](../../Mtg/Engine/Proofs/RulesFortifyLayer6.lean), [`RulesFortify.lean`](../../Mtg/Engine/Proofs/RulesFortify.lean), [`Fortify.lean`](../../Mtg/Engine/Tests/Fortify.lean) |
| **301.7** (301.7a–b) | Vehicles (and Spacecraft) | **Supported** | Vehicles (`CardSubtype.vehicle`, Crew CR 702.122, `effectiveCrewPowerInt`, CR 208.3 noncreature P/T) and Spacecraft (`CardSubtype.spacecraft`, Station CR 702.184 / 722) are fully supported. | [`ActivatedAbility.crewAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`ActivatedAbility.stationAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`Game.effectiveCrewPowerInt`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.crewStationPowerMultiplier`](../../Mtg/Engine/Game/Layers/CombatQueries.lean) |

---

## 302. Creatures

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **302.1–302.5, 302.7** | Casting, resolving, subtypes, P/T, combat, damage, lethality | **Supported** | Sorcery-speed casting, battlefield entry, creature subtypes + Changeling, Layer 7 P/T, combat attacking/blocking/damage, and 0-toughness / lethal / deathtouch SBAs. | [`CardType.creature`](../../Mtg/Engine/TypeLine.lean), [`creatureTypes`](../../Mtg/Engine/TypeLine.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **302.6** | Summoning sickness | **Supported** | `Status.summoningSick` and `Game.hasSummoningSickness` enforce continuous control since the start of the controller's most recent turn (including Layer 2 control changes and 2HG shared turns) for attacking, `{T}` and `{Q}` activated abilities (`validateActivationTapUntapCosts`), and `{T}` and `{Q}` mana abilities (`canTapForPlainMana` and `manaAbilityTapUntapReady`), bypassed by Haste (and `activatesAsThoughHaste` for `{T}`/`{Q}` abilities). **Proof gap.** The local sickness checks do not prove continuous control across arbitrary control changes and shared turns through to declaration and cost payment. See the scoped proofs in `Proofs/RulesHaste.lean` (re-exporting `Proofs/RulesHasteCombat.lean`) alongside `Proofs/RulesUntapSymbol.lean`. | [`Status.summoningSick`](../../Mtg/Engine/Game/Status.lean), [`Game.hasSummoningSickness`](../../Mtg/Engine/Game/Layers/Layer56.lean), [`applyTurnBeganEvent`](../../Mtg/Engine/Game/Layers/ApplyChange.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean), [`ManaAbilities/Defs.lean`](../../Mtg/Engine/Game/ManaAbilities/Defs.lean), [`RulesHaste.lean`](../../Mtg/Engine/Proofs/RulesHaste.lean), [`RulesUntapSymbol.lean`](../../Mtg/Engine/Proofs/RulesUntapSymbol.lean) |

---

## 303. Enchantments

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **303.1–303.3** | Casting, resolving, enchantment subtypes | **Supported** | Standard permanent rules plus all CR 205.3h enchantment subtypes in `enchantmentTypes` (Aura, Background, Cartouche, Case, Class, Curse, Plan, Role, Room, Rune, Saga, Shard, Shrine). | [`CardType.enchantment`](../../Mtg/Engine/TypeLine.lean), [`enchantmentTypes`](../../Mtg/Engine/TypeLine.lean) |
| **303.4** (303.4a–m) | Auras | **Partial** | **Supported (303.4a–e, 303.4g–m)**: `StaticAbility.enchantRestriction` evaluated through Layer 6 (`effectiveEnchantRestriction?`, incl. graveyard hosts like *Animate Dead* and CR 702.16n `keepProtectionSourceAuras` like *Flickering Ward*), Aura targeting on cast/resolution (`resolveAuraSpell`, incl. CR 702.103e Bestow creature fallback), player-attached Auras (`attachedToPlayer`, `attachAuraToPlayer`), non-cast permanent-Aura host selection without targeting (`applyEtbReplacements` `.asEntersAttachAura`, `stayInOriginNoAuraHost`), illegal/unattached Aura SBA (CR 704.5m, incl. CR 702.103f Bestow unattach fallback), and creature/battle non-attachment (CR 704.5p). **Edge gap (303.4f)**: `collectEtbOtherReplacements` only gathers battlefield `GameObject` hosts (`ReplacementKind.asEntersAttachAura` takes an `ObjectId`), so a non-cast `"Enchant player"` Aura entering without a pre-set `attachedToPlayer` cannot select a player host. | [`Game.effectiveEnchantRestriction?`](../../Mtg/Engine/Game/Layers/Layer56.lean), [`Game.auraObjCanEnchant`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.auraObjCanEnchantPlayer`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.attachAuraToPlayer`](../../Mtg/Engine/Game/Attachments.lean), [`Game.resolveAuraSpell`](../../Mtg/Engine/Game/Entering.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **303.5** | Sagas | **Supported** | Full Saga lifecycle supported (ETB lore, Read Ahead CR 702.155 as-it-enters lore choice and entering-turn chapter skip, precombat main lore TBA, chapter triggers, Layer 6 dynamic chapters, final-chapter SBA). See CR 715. | [`Game.finalChapterNumber`](../../Mtg/Engine/Game/Layers/Layer56.lean), [`Game.addLoreAfterDrawStep`](../../Mtg/Engine/Game/Triggers.lean), [`EtbReplacements.lean`](../../Mtg/Engine/Game/EtbReplacements.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **303.6** | Classes | **Partial** | Level 1 default designation (`Status.classLevel`, CR 717.2b/d), sorcery-speed `{cost}: Level N` activations & Layer 6 level-gated abilities (CR 717.2a), `"When this Class becomes level N"` triggers (`TriggerPattern.becomesDesignation`), and base abilities (CR 717.3) are supported; `"to gain a Class level"` references (CR 717.2c) are unmodeled. See CR 717. | [`Status.classLevel`](../../Mtg/Engine/Game/Status.lean), [`AbilityGrammar.lean`](../../Mtg/Engine/Card/Parser/AbilityGrammar.lean), [`ParagraphClass.lean`](../../Mtg/Engine/Card/Parser/ParagraphClass.lean), [`TriggerPattern.becomesDesignation`](../../Mtg/Engine/Card/TriggerPattern.lean) |
| **303.7** (303.7a) | Roles | **Supported** | Cursed Role (`PredefinedToken.cursedRole`, CR 111.10j), Monster Role (`PredefinedToken.monsterRole`, CR 111.10k), Royal Role (`PredefinedToken.royalRole`, CR 111.10m), Sorcerer Role (`PredefinedToken.sorcererRole`, CR 111.10n), Virtuous Role (`PredefinedToken.virtuousRole`, CR 111.10p), Wicked Role (`PredefinedToken.wickedRole`, CR 111.10q), Young Hero Role (`PredefinedToken.youngHeroRole`, CR 111.10r), `PredefinedToken.isRole`, and the CR 704.5z per-controller Role limit (`supersededRoles` in `StateBasedActions.lean`, recorded with `StateBasedAction.illegalAura`) are supported. | [`PredefinedToken`](../../Mtg/Engine/Card/AbilityTypes.lean), [`PredefinedToken.isRole`](../../Mtg/Engine/Card/Token.lean), [`predefinedTokenPrinted`](../../Mtg/Engine/Game/Tokens.lean), [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **303.8** | Rooms | **Supported** | Room split enchantments (`CardSubtype.room` / `CardDef.isRoomCard`, CR 709.5a–j) support left- and right-door casting, non-copiable `Status.leftDoorUnlocked` / `rightDoorUnlocked` designations (CR 709.5c) given on entry only when cast (CR 709.5d), locked-door battlefield masking for names (CR 201.2a / 709.4a / 709.5), mana costs/value (CR 709.5 / 202.3a), and abilities, sorcery-speed `Action.unlockDoor` special actions (CR 116.2m / 709.5e), unlock/lock effects (`PermanentOp.changeRoomDoor`, CR 709.5f–g), unlock-time static timestamps (matching *Porcelain Gallery*'s Gatherer ruling), and unlock/fully-unlocked triggers (CR 709.5h–i). See CR 709.5. | [`CardDef.isRoomCard`](../../Mtg/Engine/Card/CardDef.lean), [`Game.baseCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.unlockDoor`](../../Mtg/Engine/Game/Activation.lean), [`PermanentOp.changeRoomDoor`](../../Mtg/Engine/Card/AbilityTypes.lean) |

---

## 304. Instants

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **304.1–304.3, 304.5** | Instant-speed casting, resolution, instant subtypes | **Supported** | Castable whenever the player has priority (`hasInstantSpeed`, `timingAllowsCast`); resolves `spellEffect` and moves to owner's graveyard (or exile via Flashback/Rebound/Adventure/Paradigm); `spellTypes` covers Arcane, Trap, Adventure, Lesson, Omen. | [`CardDef.hasInstantSpeed`](../../Mtg/Engine/Card/CardDef.lean), [`Game.timingAllowsCast`](../../Mtg/Engine/Game/Timing.lean), [`Game.finishOneResolution`](../../Mtg/Engine/Game/Entering.lean), [`spellTypes`](../../Mtg/Engine/TypeLine.lean) |
| **304.4** | Instants cannot enter the battlefield or become tokens | **Supported** | Enforced across all battlefield-entry, resolution (including Aura, permanent, and Mutate resolution), token, conjuring, transform, and turn-face-up boundaries: `cardFaceIsInstantOrSorcery`, `etbBlockedAsInstantOrSorcery`, `canEnterTransformedFace`, `enteringBackFaceUpTarget?`, `effectiveEnteringFace`, and `hasEnteringCopyReplacement` in `EtbReplacements.lean` (`stayInOriginInstantOrSorcery`) reject face-up instant cards (single-faced, Kindred/multi-type, non-Room split halves per CR 709.4 / 709.4c, and DFC instant faces, while enforcing that `.entersBackFaceUp` replacements cannot flip modal DFCs and deferring to CR 616.1c copy replacements) in `Game.move` and `conjureCards` — keeping non-stack cards and non-resolving single-faced stack spells in their previous zone (CR 304.4 / 400.4a), redirecting DFC and resolving stack spells to their owner's graveyard (CR 701.27j / 701.28h / 712.11b / 608.2n / 608.3e), allowing face-down entry (Manifest/Cloak/optional face-down resolved before defender selection, CR 701.40a / 701.58a) and permanent-front Adventure/Omen/Prepare/Room/back-face-land entries, preserving `enterTransformed` through entering-attack choices and suppressing spurious ETB/`enterAsEnchant?`/`attacking`/opening-hand-exile follow-ups (`enteringMoveBlockedAsInstantOrSorcery`, `moveOneObjectToBattlefield`), preventing multi-type instant spells (including mutate spells) from entering or merging on resolution (`Entering.finishOneResolution`), blocking instant tokens, replacement-token fallbacks, and bonus-token replacements in `Tokens.lean` (`tokenProhibited`, `tokenPrinted?`, `finalizeCopyTokenPrinted`, `resolveReplacementTokenCard?`, `resolveTokenPrinted?`, `createOneToken`, `createToken`, `createOneTokenCommit`, CR 111.5), blocking transforms into instant faces (`ResolutionHelpers.transformPermanent`), and revealing while keeping face down on blocked turn-face-up (`Casting/Completion.turnPermanentFaceUp`, CR 701.40g / 701.58g). Scoped kernel-checked formal proofs live in `Proofs/RulesInstantSorceryNoBf.lean`, backed by end-to-end tests in `Tests/InstantSorceryNoBf.lean`. | [`cardFaceIsInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`etbBlockedAsInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`canEnterTransformedFace`](../../Mtg/Engine/Game/EtbReplacements.lean), [`EtbReplacementResult.stayInOriginInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`instantOrSorceryStackGoesToGraveyard`](../../Mtg/Engine/Game/Movement.lean), [`Game.tokenProhibited`](../../Mtg/Engine/Game/Tokens.lean), [`Game.resolveReplacementTokenCard?`](../../Mtg/Engine/Game/Tokens.lean), [`Game.resolveTokenPrinted?`](../../Mtg/Engine/Game/Tokens.lean), [`Game.turnPermanentFaceUp`](../../Mtg/Engine/Game/Casting/Completion.lean), [`RulesInstantSorceryNoBf.lean`](../../Mtg/Engine/Proofs/RulesInstantSorceryNoBf.lean), [`InstantSorceryNoBf.lean`](../../Mtg/Engine/Tests/InstantSorceryNoBf.lean) |

---

## 305. Lands

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **305.1–305.5** | Playing lands as a special action, land-play limits, non-active-player restriction, putting lands onto battlefield, land subtypes | **Supported** | `playLandWith` / `finishPlayLand` bypass the stack; `landPlaysAllowed` accumulates additional land plays (305.2); active-player-only restriction enforced in `asSorcery?` / `canPlayLand` / resolution casts (305.3); effects putting lands onto the battlefield do not consume land plays (305.4); `isCorrelatedWith` enforces land subtype correlation (305.5). | [`Game.playLandWith`](../../Mtg/Engine/Game/LandsAndMana.lean), [`Game.canPlayLand`](../../Mtg/Engine/Game/Timing.lean), [`Game.landPlaysAllowed`](../../Mtg/Engine/Game/Timing.lean), [`Game.playerCantPlayLands`](../../Mtg/Engine/Game/Layers/CombatQueries.lean) |
| **305.6–305.7** | Basic land subtypes intrinsic mana & stripping abilities on basic-land-type setting | **Supported** | Layer 6 synthesizes `{T}: Add {W/U/B/R/G}` from Layer 4 basic land types (`basicLandManaColor?`, `intrinsicBasicLandMana`); Layer 4 `stepLayer4Stripped` strips printed rules text when a basic-land-subtype-setting effect applies without "in addition", respecting CR 613.8 dependencies (*Blood Moon* + *Urborg*). | [`CardSubtype.basicLandManaColor?`](../../Mtg/Engine/TypeLine.lean), [`ActivatedAbility.intrinsicBasicLandMana`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`Game.stepLayer4Stripped`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`evalLayer6Aux`](../../Mtg/Engine/Game/Layers/Layer6.lean) |
| **305.8–305.9** | Basic lands and `"play"` vs. `"cast"` permissions | **Supported** | `isBasicLandCard` / `Game.isBasicLand` identify basic lands; `PlayPermission.landsAllowed` distinguishes playing lands from casting spells across hand, exile, graveyard, library top, and opponent's hand. | [`isBasicLandCard`](../../Mtg/Engine/Card/CardDef.lean), [`Game.mayPlayLand`](../../Mtg/Engine/Game/Timing.lean), [`Game.mayPlayLandFromExile`](../../Mtg/Engine/Game/Timing.lean), [`Game.mayPlayLandFromGraveyard`](../../Mtg/Engine/Game/Timing.lean) |

---

## 306. Planeswalkers

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **306.1–306.9** | Casting, resolving, subtypes, loyalty entry/abilities, attacking planeswalkers, damage→loyalty, 0-loyalty SBA | **Supported** | All planeswalker subtypes in `planeswalkerTypes`; enters with printed loyalty counters (`applyEtbReplacements`, 306.5b); CR 606 loyalty activations (306.5d); attackable via `AttackTarget.planeswalker` (306.6–7); damage removes loyalty counters (`applyMarkedDamage`, 306.8); 0-loyalty SBA (`runSingleSbaPassWith`, respecting `planeswalkersSurviveZeroLoyalty`, 306.9); planeswalker tokens (*Empower Jace*). | [`planeswalkerTypes`](../../Mtg/Engine/TypeLine.lean), [`AttackTarget.planeswalker`](../../Mtg/Engine/Game/Status.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Game.validateActivation`](../../Mtg/Engine/Game/Activation.lean), [`Game.applyMarkedDamage`](../../Mtg/Engine/Game/Damage.lean), [`Game.planeswalkersSurviveZeroLoyalty`](../../Mtg/Engine/Game/StateBasedActions.lean) |

---

## 307. Sorceries

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **307.1–307.3, 307.5** | Sorcery-speed casting, resolution, subtypes, "any time you could cast a sorcery" | **Supported** | `asSorcery?` / `timingAllowsCast` enforce active player's main phase with empty stack (overridden by Flash); resolution moves to graveyard/exile; legendary sorceries enforced (CR 205.4e). | [`CardDef.hasSorcerySpeed`](../../Mtg/Engine/Card/CardDef.lean), [`Game.asSorcery?`](../../Mtg/Engine/Game/Timing.lean), [`Game.finishOneResolution`](../../Mtg/Engine/Game/Entering.lean) |
| **307.4** | Sorceries cannot enter the battlefield or become tokens | **Supported** | Enforced uniformly alongside CR 304.4 across all single-faced, Kindred/multi-type, split, and DFC sorcery cards, tokens, token replacements, conjuring, spell and mutate resolution, transforms, and face-down Manifest/Cloak/optional-face-down blink and turn-face-up boundaries (`cardFaceIsInstantOrSorcery`, `etbBlockedAsInstantOrSorcery`, `canEnterTransformedFace`, `enteringBackFaceUpTarget?`, `effectiveEnteringFace`, `hasEnteringCopyReplacement`, `stayInOriginInstantOrSorcery`, `enteringMoveBlockedAsInstantOrSorcery`, `moveOneObjectToBattlefield`, `instantOrSorceryStackGoesToGraveyard`, `tokenProhibited`, `resolveReplacementTokenCard?`, `resolveTokenPrinted?`, `turnPermanentFaceUp`). Scoped kernel-checked formal proofs live in `Proofs/RulesInstantSorceryNoBf.lean`, backed by end-to-end tests in `Tests/InstantSorceryNoBf.lean`. | [`cardFaceIsInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`EtbReplacementResult.stayInOriginInstantOrSorcery`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Game.tokenProhibited`](../../Mtg/Engine/Game/Tokens.lean), [`Game.resolveTokenPrinted?`](../../Mtg/Engine/Game/Tokens.lean), [`Game.move`](../../Mtg/Engine/Game/Movement.lean), [`RulesInstantSorceryNoBf.lean`](../../Mtg/Engine/Proofs/RulesInstantSorceryNoBf.lean), [`InstantSorceryNoBf.lean`](../../Mtg/Engine/Tests/InstantSorceryNoBf.lean) |

---

## 308. Kindreds

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **308.1–308.3** | Kindred card type sharing creature subtypes | **Supported** | `CardType.kindred` (`isPermanentType = false`) correlates with `.creature` subtypes (`isCorrelatedWith`, CR 205.3m), participates in Changeling expansion and card-type choices, and parses `"kindred"`. *(Legacy `"Tribal"` wording is not aliased.)* | [`CardType.kindred`](../../Mtg/Engine/TypeLine.lean), [`CardSubtype.isCorrelatedWith`](../../Mtg/Engine/TypeLine.lean), [`Game.evalLayer4Full`](../../Mtg/Engine/Game/Layers/Layer4.lean) |

---

## 309. Dungeons

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **309.1–309.7** | Command-zone dungeon cards, rooms, venture markers, room triggers, completion | **AST / Reserved** | `CardType.dungeon`, `SubtypeCategory.dungeon`, `dungeonTypes`, and unused `StateBasedAction.dungeonCompleted` exist; no dungeon cards, room graphs, venture markers, Venture into the Dungeon (CR 701.49), or completion SBA exist. | [`CardType.dungeon`](../../Mtg/Engine/TypeLine.lean), [`dungeonTypes`](../../Mtg/Engine/TypeLine.lean), [`StateBasedAction.dungeonCompleted`](../../Mtg/Engine/Game/Object.lean) |

---

## 310. Battles

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **310.1–310.12** | Battle cards, defense counters, protectors, attacking battles, Siege triggers, Battle SBAs | **Supported** | `CardType.battle` (`isPermanentType = true`), `battleTypes` (`Siege`), `CardDef.defense`, `CounterKind.defense`, Battle ETB defense counters (`entersWithDefense` in `EtbReplacements.lean`, participating in CR 616.1g counter replacements), ETB protector selection (`Status.protector`: living opponent for Sieges per 310.12a, controller for non-Siege battles per 310.9a), attacking Battles in combat (`AttackTarget.battle`, honoring 310.9b / 508.1b so a battle's protector cannot attack it while opponents of the protector can, and non-creature battles cannot attack or block per 508.1a / 302.6), damage removing defense counters (310.6 / 120.3h via `DamageRecipient.battle` in `Damage.lean`), intrinsic Siege defeated triggered ability (`DelayedTriggerKind.siegeDefeated` per 310.12b exiling the Siege and letting its controller cast the transformed back face without paying its mana cost), `.anyTarget` targeting (CR 115.4), non-attachment (CR 310.9 / 704.5p), and Battle SBAs: Siege 0-defense waiting on any triggered ability of that Siege (`siegeTriggeredAbilityPending`, `StateBasedAction.siegeCompleted`, CR 704.5v / 310.7), non-Siege 0-defense moving to graveyard immediately (`StateBasedAction.zeroDefenseBattle`, CR 704.5w / 310.8), missing/departed protector reassignment waiting while attacked (`battleIsBeingAttacked`, CR 704.5x), and illegal living protector reassignment immediately (`sbaApplySiegeProtectors` / `StateBasedAction.illegalBattleProtector`, CR 704.5y / 310.11, e.g., *Invasion of Innistrad // Deluge of the Dead*). | [`CardType.battle`](../../Mtg/Engine/TypeLine.lean), [`CardDef.defense`](../../Mtg/Engine/Card/CardDef.lean), [`CounterKind.defense`](../../Mtg/Engine/Card/Counter.lean), [`EtbReplacements.lean`](../../Mtg/Engine/Game/EtbReplacements.lean), [`AttackTarget.battle`](../../Mtg/Engine/Game/Status.lean), [`DamageRecipient.battle`](../../Mtg/Engine/Game/Event/Rules.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean), [`CombatQueries.lean`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`OracleRulingSuites03.lean`](../../Mtg/Engine/OracleRulingSuites03.lean) |

---

## 311. Planes

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **311.1–311.7** | Planechase Plane cards and planar subtypes | **Partial** | `CardType.plane`, `planarTypes`, and `stripChaosSymbol` parse all WHO Plane cards; `Game.isCommandActiveCard`, `Game.battlefieldAndEmblems`, Layers 4–7, `Movement.lean`, and `TriggerMatch` activate static and triggered abilities of face-up planes in `.command` (while keeping face-down planes inactive), and `Game.planeswalk` / `Game.rollPlanarDie` cycle planes and emit `PlayerEvent.planeswalked` / `PlayerEvent.chaosEnsued`. **Gaps**: no `StartConfig` planar-deck setup, no sorcery-speed planar-die special action (CR 901.9), and no automatic planar-controller transfer. | [`CardType.plane`](../../Mtg/Engine/TypeLine.lean), [`planarTypes`](../../Mtg/Engine/TypeLine.lean), [`stripChaosSymbol`](../../Mtg/Engine/Card/OracleNorm.lean), [`Game.isCommandActiveCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.planeswalk`](../../Mtg/Engine/Game/Movement.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean) |

---

## 312. Phenomena

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **312.1–312.7** | Planechase Phenomenon cards | **Partial** | `CardType.phenomenon` parses all WHO Phenomenon cards; `Game.isCommandActiveCard`, `Game.battlefieldAndEmblems`, `Game.planeswalk`, `PlayerEvent.encounteredPhenomenon`, and `TriggerPattern.encounterThis` activate face-up phenomena and their encounter triggers in `.command` (including interactive multi-player choices on *Caught in a Parallel Universe* and *Human–Time Lord Meta-Crisis*), and the CR 704.6f / 312.7 state-based action (`StateBasedAction.phenomenonDeparture`, `Game.phenomenonTriggerPending`, `finishSbaSweep` / `runSingleSbaPass`) automatically planeswalks away once the encounter trigger has left the stack and is not waiting. **Gap**: no `StartConfig` planar-deck setup. | [`CardType.phenomenon`](../../Mtg/Engine/TypeLine.lean), [`Game.isCommandActiveCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.planeswalk`](../../Mtg/Engine/Game/Movement.lean), [`Game.phenomenonTriggerPending`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean), [`PlayerEvent.encounteredPhenomenon`](../../Mtg/Engine/Game/Event/Rules.lean), [`TriggerPattern.encounterThis`](../../Mtg/Engine/Card/TriggerPattern.lean) |

---

## 313. Vanguards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **313.1–313.7** | Vanguard cards, hand/life modifiers, command-zone abilities | **AST / Reserved** | `CardType.vanguard`, `CardDef.handModifier`, `CardDef.lifeModifier`, `CardDef.isVanguard`, and frame parsing (`detachHandLife`) exist; never loaded or applied at runtime. | [`CardType.vanguard`](../../Mtg/Engine/TypeLine.lean), [`CardDef.isVanguard`](../../Mtg/Engine/Card/CardDef.lean), [`detachHandLife`](../../Mtg/Engine/Card/Parser/FrameSplit.lean) |

---

## 314. Schemes

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **314.1–314.7** | Archenemy Scheme cards and Ongoing supertype | **Partial** | `CardType.scheme` and `Supertype.ongoing` are parsed and modeled across all DSC scheme cards; `Game.isCommandActiveCard`, `Game.battlefieldAndEmblems`, Layers 4–7, and `TriggerMatch` activate static and triggered abilities of face-up schemes in `.command` (while keeping face-down schemes inactive), and `Game.setSchemeInMotion` / `Game.abandonScheme` / `PlayerEvent.schemeSetInMotion` / `PlayerEvent.schemeAbandoned` manage face-up/face-down scheme state. Separate scheme-deck ordering and the CR 704.6e state-based action automatically turning non-ongoing schemes face down after their abilities leave the stack remain unmodeled. | [`CardType.scheme`](../../Mtg/Engine/TypeLine.lean), [`Supertype.ongoing`](../../Mtg/Engine/TypeLine.lean), [`Game.isCommandActiveCard`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.setSchemeInMotion`](../../Mtg/Engine/Game/Movement.lean), [`Game.abandonScheme`](../../Mtg/Engine/Game/Movement.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean) |

---

## 315. Conspiracies

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **315.1–315.7** | Conspiracy Draft cards in command zone | **AST / Reserved** | `CardType.conspiracy` exists in `TypeLine.lean` only; zero runtime Conspiracy Draft support. | [`CardType.conspiracy`](../../Mtg/Engine/TypeLine.lean) |
