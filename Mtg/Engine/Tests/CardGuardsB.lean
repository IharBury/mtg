import Mtg.Engine.Tests.Builders
import Mtg.Engine.Card.CardDef
import Mtg.Engine.Card.CardDefPrint
import Mtg.Engine.Card.ManaSpec
import Mtg.Engine.Card.Parser.AbilityGrammar


/-!
# Compile-time guards (part B)

Parallel shard of cross-abstraction `#guard` regression tests for Oracle
wording, sub-faces, triggers, and effect wiring.
-/

namespace Mtg.Engine

#guard
  let adv : SubFace := {
    kind := .adventure
    name := "Spew Flame"
    manaCost := ManaCost.ofGenericAndColor 4 .red
    subtypes := #[.adventure]
    spellAbility := some { effect := Effect.dealDamageToCreature 5 }
  }
  let c := adv.toCardDef
  c.name == "Spew Flame" && c.isSorcery && c.requiresTarget &&
    c.hasSubtype .adventure

#guard
  let adv : SubFace := {
    kind := .adventure
    name := "Till and Tend"
    manaCost := ManaCost.ofGenericAndColor 1 .green
    subtypes := #[.adventure]
    spellAbility := some { effect := Effect.playAdditionalLandThisTurn }
  }
  let c := adv.toCardDef
  c.name == "Till and Tend" && c.isSorcery && !c.requiresTarget &&
    c.hasSubtype .adventure

#guard TriggeredAbility.toNotation .onEnterDestroyOppPermanentIfSixLands ==
  "When this permanent enters, if you control six or more lands, destroy target permanent an opponent controls. Its controller creates a Treasure token."
#guard (TriggeredAbility.toNotation .onYourBeginCombatIfDrawnTwoPumpFirstStrike).startsWith
  "At the beginning of combat on your turn,"
#guard (TriggeredAbility.toNotation .onTokenYouControlEntersBelladonna).startsWith
  "Whenever a token you control enters,"
#guard TriggeredAbility.toNotation .onActivateCreatureAbilityDrawOnce ==
  "Whenever you activate an ability of a creature, draw a card. This ability triggers only once each turn."
#guard TriggeredAbility.toNotation .onYourBeginCombatCastInstantSorceryFromHand ==
  "At the beginning of combat on your turn, you may cast instant or sorcery card in your hand with total mana value twice the number of legendary Wizard you control or less now without paying their mana costs."
#guard TriggeredAbility.toNotation .onEquippedCombatDamageCastInstantSorcery ==
  "Whenever equipped creature deals combat damage to a player, you may cast instant or sorcery card in your hand with total mana value that much or less now without paying their mana costs."
#guard (TriggeredAbility.toNotation .onAttackCastFromGyArtifactInstantSorcery).startsWith
  "Whenever this creature attacks,"
#guard (TriggeredAbility.toNotation .onCombatDamageImpulseInstantSorcery).startsWith
  "Whenever this deals combat damage to a player,"
#guard TriggeredAbility.firesOn .onTokenYouControlEntersBelladonna .tokenYouControlEnters
#guard TriggeredAbility.firesOn .onActivateCreatureAbilityDrawOnce .youActivateCreatureAbility
#guard TriggeredAbility.onceEachTurn .onActivateCreatureAbilityDrawOnce
#guard
  let c : CardDef := {
    name := "Smaug, the Great Calamity"
    types := #[.creature]
    subFaces := #[{
      kind := .adventure
      name := "Spew Flame"
      manaCost := ManaCost.ofGenericAndColor 4 .red
      subtypes := #[.adventure]
      spellAbility := some { effect := Effect.dealDamageToCreature 5 }
    }]
  }
  c.choosableNames == #["Smaug, the Great Calamity", "Spew Flame"]

-- Phase 1 foundation `#guard`s: Primitives, ManaSpec, TokenSpec, and HasTextChange.
#guard Zone.battlefield.kind == .battlefield
#guard (Zone.hand ⟨0⟩).kind == .hand
#guard (Zone.graveyard ⟨1⟩).kind == .graveyard
#guard (Zone.library ⟨0⟩).kind == .library
#guard Zone.stack.kind == .stack
#guard Zone.exile.kind == .exile
#guard Zone.command.kind == .command
#guard (Zone.outside ⟨0⟩).kind == .outside
#guard ZoneKind.hand.toZone ⟨2⟩ == .hand ⟨2⟩
#guard ZoneKind.battlefield.isPublic && !ZoneKind.hand.isPublic && ZoneKind.library.isHidden
#guard ZoneKind.graveyard.isOwned && !ZoneKind.exile.isOwned
#guard (PermanentDesignation.goaded ⟨0⟩).tag == .goaded
#guard PermanentDesignation.ringBearer.tag == .ringBearer
#guard ReplacementTier.self.rank < ReplacementTier.control.rank
#guard ReplacementTier.control.rank < ReplacementTier.copy.rank
#guard ReplacementTier.copy.rank < ReplacementTier.backFaceUp.rank
#guard ReplacementTier.backFaceUp.rank < ReplacementTier.auraHost.rank
#guard ReplacementTier.auraHost.rank < ReplacementTier.other.rank

-- Layer 4 `TypeSetMod.apply` and Layer 5 `ColorSetMod.apply` (CR 205.1a–b / 205.3d / 613.1d–e).
#guard
  let m : TypeSetMod := { mode := .add, types := #[.artifact], removeTypes := #[.creature] }
  m.apply #[.creature] #[.elf, .warrior] #[] == (#[.artifact], #[], #[])
#guard
  let m : TypeSetMod := { mode := .add, removeTypes := #[.creature] }
  m.apply #[.kindred, .creature] #[.elf] #[] == (#[.kindred], #[.elf], #[])
#guard
  let m : TypeSetMod := { mode := .add, types := #[.artifact], removeTypes := #[.creature] }
  m.apply #[.artifact, .creature] #[.construct, .food] #[] == (#[.artifact], #[.food], #[])
#guard
  let m : TypeSetMod := { mode := .set, types := #[.artifact], subtypes := #[.food] }
  m.apply #[.creature] #[.bear] #[.legendary] == (#[.artifact], #[.food], #[.legendary])
#guard
  let m : ColorSetMod := { mode := .add, colors := ColorSet.singleton .red, removeColors := ColorSet.singleton .green }
  m.apply (ColorSet.singleton .green) == ColorSet.singleton .red

-- `ManaSpec` / `ManaOutput` / `ManaSpendRestriction` (CR 106.1 / 106.6 / 106.12).
#guard (ManaSpec.ofOutput (.fixed #[.colored .red, .colored .red])).toConstantOutput? ==
  some (.fixed #[.colored .red, .colored .red])
#guard (ManaSpec.ofOutput (.oneOf anyColorMana 2)).toConstantOutput? ==
  some (.oneOf anyColorMana 2)
#guard (ManaSpec.ofOutput (.combination #[.colored .blue, .colored .red] 2)).toConstantOutput? ==
  some (.combination #[.colored .blue, .colored .red] 2)
#guard ManaSpendRestriction.parseOracle? "Dwarf, Equipment, and Saga spells" ==
  some .dwarfEquipmentSagaSpell
#guard ManaSpendRestriction.parseOracle? "Dragon spells" == some .dragonSpell
#guard ManaSpendRestriction.parseOracle? "a Goblin spell" == some (.subtypeSpell .goblin)
#guard ManaSpendRestriction.legendarySpell.grantsRider .cantBeCountered
#guard !ManaSpendRestriction.dragonSpell.grantsRider .cantBeCountered
#guard ManaSpendRestriction.elf.isNarrow && !ManaSpendRestriction.cantNonartifact.isNarrow
#guard !ManaSpendRestriction.notSpellsFromHand.isNarrow
#guard ManaSpendRestriction.legendarySpell.allows { spell := true, supertypes := #[.legendary] }
#guard !ManaSpendRestriction.legendarySpell.allows { spell := true, supertypes := #[] }
#guard ManaSpendRestriction.cantNonartifact.allows { spell := true, types := #[.artifact] }
#guard !ManaSpendRestriction.cantNonartifact.allows { spell := true, types := #[.creature] }
#guard ManaSpendRestriction.cantNonartifact.allows { spell := false }
#guard ManaSpendRestriction.creatureSource.allows { spell := false, abilitySourceTypes := #[.creature] }
#guard !ManaSpendRestriction.creatureSource.allows { spell := true, types := #[.creature] }
#guard ManaSpendRestriction.notSpellsFromHand.allows { spell := true, fromHand := false }
#guard !ManaSpendRestriction.notSpellsFromHand.allows { spell := true, fromHand := true }
#guard !ManaSpendRestriction.notSpellsFromHand.allows { spell := true, castFromZone := some .hand }
#guard ManaSpendRestriction.notSpellsFromHand.allows { spell := true, castFromZone := some .graveyard }
#guard !(ManaSpendRestriction.notFromZone .graveyard).allows { spell := true, castFromZone := some .graveyard }
#guard (ManaSpendRestriction.notFromZone .graveyard).allows { spell := true, castFromZone := some .exile }
#guard (ManaSpendRestriction.notFromZone .graveyard).allows { spell := true, fromHand := true, castFromZone := some .hand }
#guard (ManaSpendRestriction.notFromZone .graveyard).allows { spell := false, castFromZone := some .graveyard }
#guard !(ManaSpendRestriction.notFromZone .exile).allows { spell := true, castFromZone := some .exile }
#guard (ManaSpendRestriction.notFromZone .exile).allows { spell := true, castFromZone := some .graveyard }

-- `HasTextChange` identity, composition, and token/mana/ability traversal (CR 612.2 / 613.1c).
#guard
  let tcs : Array TextChange := #[.replaceCreatureType .dwarf .bear, .replaceColorWord .red .blue]
  HasTextChange.applyTextChanges #[] ManaSpendRestriction.dwarfEquipmentSagaSpell ==
    ManaSpendRestriction.dwarfEquipmentSagaSpell &&
  HasTextChange.applyTextChanges tcs ManaSpendRestriction.dwarfEquipmentSagaSpell ==
    .subtypeEquipmentSagaSpell .bear &&
  HasTextChange.applyTextChanges tcs TokenSpec.dwarf ==
    TokenSpec.creature #[.bear] 2 2 (ColorSet.singleton .blue) &&
  HasTextChange.applyTextChanges tcs (TokenSpec.copyOf .target #[.addSubtypes #[.dwarf], .addColors (ColorSet.singleton .red)]) ==
    TokenSpec.copyOf .target #[.addSubtypes #[.bear], .addColors (ColorSet.singleton .blue)] &&
  HasTextChange.applyTextChanges tcs (Instruction.createTokensFixed .dwarf 2) ==
    Instruction.createTokensFixed (TokenSpec.creature #[.bear] 2 2 (ColorSet.singleton .blue)) 2 &&
  HasTextChange.applyTextChanges #[] (StaticAbility.otherCreaturesGet #[.elf] 1 1) ==
    StaticAbility.otherCreaturesGet #[.elf] 1 1 &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .elf .goblin]
    (StaticAbility.otherCreaturesGet #[.elf] 1 1) ==
    StaticAbility.otherCreaturesGet #[.goblin] 1 1

-- Phase 2: Pure Expression Algebra (`Expr`), generalized `ManaSpec` & `TokenSpec`,
-- `ToOracle`, and Stage-4 Sub-Grammar Parsers (CR 106, 107, 111, 611, 612).
#guard ValueExpr.evalConst? 5 (.binary .add (.const 2) .chosenX) == some 7
#guard ValueExpr.evalConst? 0 (.binary .max (.const (-3)) (.const 0)) == some 0
#guard ValueExpr.evalConst? 0 (.binary .divFloor (.const 7) (.const 2)) == some 3
#guard ValueExpr.evalConst? 0 (.binary .min (.const 7) (.const 2)) == some 2
#guard ValueExpr.evalConst? 0 (.playerMetric .life .you) == none
#guard CmpOp.ge.eval 4 4 && !CmpOp.gt.eval 4 4 && CmpOp.le.eval 3 4 && CmpOp.ne.eval 3 4
#guard
  let tcs : Array TextChange := #[.replaceCreatureType .elf .goblin, .replaceColorWord .green .red]
  let objs : ObjectExpr :=
    .inZones .battlefield
      (.all #[.hasSubtype (.literal .elf), .hasColor (.literal .green), .controlledBy .you])
  let spec : ManaSpec := .sequence #[(ManaType.colored .green, .count objs)]
  HasTextChange.applyTextChanges tcs spec ==
    .sequence #[(ManaType.colored .green,
      .count (.inZones .battlefield
        (.all #[.hasSubtype (.literal .goblin), .hasColor (.literal .red), .controlledBy .you])))]
#guard
  let tcs : Array TextChange := #[.replaceCreatureType .elf .goblin]
  let tok : TokenSpec := .custom {
    subtypes := #[.elf]
    power? := some (.count (.inZones .battlefield (.hasSubtype (.literal .elf))))
    toughness? := some (.const 1)
  }
  HasTextChange.applyTextChanges tcs tok == .custom {
    subtypes := #[.goblin]
    power? := some (.count (.inZones .battlefield (.hasSubtype (.literal .goblin))))
    toughness? := some (.const 1)
  }
#guard
  let s : ManaSpec := .oneOf (.commanderColorIdentity .you) (.const 1)
  toOracleStr s == "one mana of any color in your commander's color identity"
#guard
  let s : ManaSpec := .sequence #[(ManaType.colored .green,
    .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))]
  toOracleStr s == "{G} for each Elf you control"
#guard
  (Parser.parseNounPhrase "target untapped red Elf creature you control").map (·.isTarget) ==
    some true
#guard
  Parser.parseValueExpr "the number of Elves you control" ==
    some (.aggregate .count .one
      (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))
#guard
  Parser.parseCondition "you control three or more artifacts" ==
    some (.cmp .ge
      (.aggregate .count .one
        (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you])))
      (.const 3))
#guard
  Parser.parseDuration "until end of turn" == some .untilEndOfTurn
#guard
  Parser.parseDuration "until this enchantment leaves the battlefield" ==
    some (.untilLeavesBattlefield .this)
#guard
  Parser.parseDuration "for as long as it remains exiled" ==
    some (.whileInZone .this .exile)

-- Phase 3: Unified `TargetSpec`, `ToOracle`, `HasTextChange`, and compositional `parseTargetSpec`.
#guard
  let specs : Array TargetSpec := #[
    .creature, .creatureYouControl, .anotherCreatureYouControl, .anotherCreature,
    .anyTarget, .anyOtherTarget, .player, .opponent, .oppCreature, .oppTappedCreature,
    .creatureWithFlying, .artifactOrLand, .colorlessNonland, .artifactOrEnchantment,
    .artifactOrCreatureYouControl, .nonland, .oppNonland, .attackingCreatureWithoutFlying,
    .creatureYouControlSubtype .elf, .creatureYouControlAnySubtype #[.goblin, .orc],
    .creatureYouControlAnySubtype #[.bear, .spider, .wolf],
    .spell, .creatureSpell, .creatureSpellPTAtMost 3, .defendingPlayerCreature,
    .creaturePowerAtLeast 4, .creaturePowerAtMost 2, .creatureYouControlPowerAtMost 3,
    .anotherCreatureYouControlPowerAtMost 2, .oppCreaturePowerAtMost 3,
    .permanent, .permanentYouControl, .oppPermanent, .legendaryCreatureYouControl,
    .artifact, .oppArtifact, .artifactYouControl, .artifactToken, .land,
    .attackingCreature, .attackingOrBlockingCreature, .attackingAloneCreatureYouControl,
    .equipmentYouControl, .creatureOrLandYouControl, .creatureMvAtMost 3,
    .creatureToughnessAtLeast 4, .enchantmentMvAtLeast 3, .noncreatureArtifact,
    .noncreatureArtifactOrEnchantment, .oppCreatureDealtDamageThisTurn,
    .nonlandNontoken, .creatureOrPlaneswalker, .planeswalkerYouControl,
    .oppCreatureOrPlaneswalker, .worthyCreatureYouControl, .elfInYourGraveyard,
    .oppGraveyardCard, .creatureCardInYourGraveyard, .creatureCardInYourGraveyardMvAtMost 3,
    .permanentCardInYourGraveyard, .equipmentInstantOrSorceryInYourGraveyard,
    .artEnchCardInYourGraveyard, .creatureOrGyCreatureCard, .spellOrCreature,
    .permanentOrPlayer, .stackAbilityFromSource .artifact,
    .twoNonlandsSharingType, .twoCreaturesOrLandsYouControl, .twoPlayers,
    .twoArtifactsYouControl, .upToTwoCreaturesTotalMvAtMost 4,
    .playerThenCreature, .creatureYouControlThenOppCreature,
    .oppCreatureThenUpToOneCreatureYouControl, .equipmentYouControlThenCreatureYouControl,
    .upToOneEquipmentThenCreatureYouControl, .upToOneCreatureThenPlayer,
    .creatureYouControlThenOppCreatureOrPlaneswalker,
    .planeswalkerYouControlThenOppCreatureOrPlaneswalker,
    .forEachOpponentControlled (.not (.hasType .land)) (.upTo 1),
    .forEachPlayerControlled (.hasType .creature) (.upTo 1)
  ]
  specs.all fun ts => Parser.parseTargetSpec ts.noun == some ts

-- Phase 3: Layer-3 `HasTextChange` transforms `TargetSpec` and updates rendered `ToOracle` wording.
#guard
  let ts := TargetSpec.creatureYouControlSubtype .elf
  let changed := HasTextChange.applyTextChanges #[.replaceCreatureType .elf .bear] ts
  changed == TargetSpec.creatureYouControlSubtype .bear &&
    changed.noun == "target Bear you control"
#guard
  let ts : TargetSpec := .single {
    domain := .object .battlefield (.all #[.hasColor (.literal .green), .hasSubtype (.literal .elf), .hasType .creature])
    count := .upTo 1 }
  let changed := HasTextChange.applyTextChanges
    #[.replaceColorWord .green .red, .replaceCreatureType .elf .goblin] ts
  changed.noun == "up to one target red Goblin creature"

-- Phase 3: Novel compositional target specs parsed without any new constructors.
#guard
  match Parser.parseTargetSpec "up to two target untapped multicolored creatures an opponent controls with different names" with
  | some ts =>
    ts.slots.size == 1 &&
      ts.slots[0]!.count == .upTo 2 &&
      ts.slots[0]!.groupConstraint? == some .distinctNames &&
      Parser.parseTargetSpec ts.noun == some ts
  | none => false
#guard
  match Parser.parseTargetSpec "two target creatures with different controllers" with
  | some ts =>
    ts.slots.size == 1 && ts.slots[0]!.groupConstraint? == some .distinctControllers
  | none => false
#guard
  match Parser.parseTargetSpec "one or two other targets" with
  | some ts =>
    ts.slots.size == 1 &&
      ts.slots[0]!.domain == .anyTarget (.otherThan .this) &&
      ts.slots[0]!.count == .between 1 2 &&
      ts.noun == "one or two other targets"
  | none => false
-- Phase 3: `"for each player"` uses `PlayerFilter.thatPlayer` (never concrete `.seat 0`) and round-trips cleanly.
#guard
  match Parser.parseTargetSpec "for each player, up to one target creature that player controls" with
  | some ts =>
    ts == TargetSpec.forEachPlayerControlled (.hasType .creature) (.upTo 1) &&
      ts.slots[0]!.forEach? == some .any &&
      ts.slots[0]!.domain == .object .battlefield (.all #[.hasType .creature, .controlledBy .thatPlayer]) &&
      ts.noun == "for each player, up to one target creature that player controls"
  | none => false
#guard
  match Parser.parseTargetSpec "for each player, target creature card from that player's graveyard" with
  | some ts =>
    ts.slots.size == 1 &&
      ts.slots[0]!.forEach? == some .any &&
      ts.slots[0]!.domain == .object { zones := #[.graveyard], owner := .matching .thatPlayer }
        (.all #[.hasType .creature, .isKind .card]) &&
      Parser.parseTargetSpec ts.noun == some ts
  | none => false
#guard
  match Parser.parseTargetSpec "for each player, target creature" with
  | some ts =>
    ts.slots.size == 1 &&
      ts.slots[0]!.forEach? == some .any &&
      ts.slots[0]!.domain == .creature &&
      ts.noun == "for each player, target creature"
  | none => false

-- Phase 4 Stage-4 Cost & Keyword Sub-Grammar guards (CR 118, 122.1b, 509.1b, 606.2–6, 702)
#guard Parser.parseCostSpec "{1}{B}, {T}, Sacrifice a creature" ==
  some (CostSpec.ofItems #[.mana (ManaCost.ofGenericAndColor 1 .black), .tapSelf, .sacrifice (.exact 1) (.filter (.hasType .creature))])
#guard Parser.parseCostSpec "Discard a card or pay {2}." ==
  some (CostSpec.discardCardOrPayGeneric 2)
#guard Parser.parseCostSpec "Sacrifice an artifact or creature or pay {4}." ==
  some (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 4)
#guard Parser.parseCostSpec "Sacrifice a creature or planeswalker or pay {3}." ==
  some (CostSpec.sacrificeCreatureOrPlaneswalkerOrPayGeneric 3)
#guard Parser.parseCostSpec "Behold a Jace or pay {1}." ==
  some (CostSpec.beholdOrPayGeneric .jace 1)
#guard Parser.parseCostSpec "Get five poison counters." ==
  some (CostSpec.getPoisonCounters 5)
#guard Parser.parseCostSpec "Sacrifice three permanents." ==
  some (CostSpec.sacrificePermanents 3)
#guard Parser.parseCostSpec "Discard an enchantment, instant, or sorcery card." ==
  some CostSpec.discardEnchantmentInstantOrSorcery
#guard Parser.parseCostSpec "Sacrifice a legendary artifact or legendary creature." ==
  some CostSpec.sacrificeLegendaryArtifactOrCreature
#guard Parser.parseAdditionalCostSpec "As an additional cost to cast this spell, sacrifice an artifact or creature or pay {4}." ==
  some (AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 4))
#guard Parser.parseAdditionalCostSpec "As an additional cost to cast this spell, you may discard a card." ==
  some (AdditionalCostSpec.opt CostSpec.discardCard)
#guard Parser.parseKeywordAbility "Flying" == some Keyword.flying
#guard Parser.parseKeywordAbility "Decayed" == some Keyword.decayed
#guard Parser.parseKeywordAbility "Exalted" == some Keyword.exalted
#guard Parser.parseKeywordAbility "Storied" == some Keyword.storied
#guard Parser.parseKeywordAbility "Hexproof" == some Keyword.hexproof
#guard Parser.parseKeywordAbility "Hexproof from black" == some (.hexproof (some (.color (.literal .black))))
#guard Parser.parseKeywordAbility "Islandwalk" == some Keyword.islandwalk
#guard Parser.parseKeywordAbility "Swampwalk" == some (.landwalk (.hasSubtype (.literal .swamp)))
#guard Parser.parseKeywordAbility "Nonbasic landwalk" ==
  some (.landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)]))
#guard Parser.parseKeywordAbility "Legendary landwalk" ==
  some (.landwalk (.all #[.hasType .land, .hasSupertype .legendary]))
#guard Parser.parseKeywordAbility "Snow landwalk" ==
  some (.landwalk (.all #[.hasType .land, .hasSupertype .snow]))
#guard Parser.parseKeywordAbility "Wizardwalk" == none
#guard ["Nonbasic landwalk", "Legendary landwalk", "Snow landwalk", "Islandwalk", "Swampwalk", "Wizardwalk"].all fun s =>
  Parser.parseKeywordAbility s == KeywordAbility.ofSimpleName? s
#guard [Keyword.islandwalk, KeywordAbility.subtypeLandwalk .swamp,
        KeywordAbility.nonbasicLandwalk, KeywordAbility.legendaryLandwalk,
        KeywordAbility.snowLandwalk].all fun kw =>
  Parser.parseKeywordAbility (ToOracle.toOracle {} kw) == some kw &&
  Parser.parseKeywordAbility (ToOracle.toOracle { capitalize := true } kw) == some kw
#guard ToOracle.toOracle { capitalize := true } KeywordAbility.nonbasicLandwalk == "Nonbasic landwalk"
#guard ToOracle.toOracle { capitalize := true } KeywordAbility.legendaryLandwalk == "Legendary landwalk"
#guard ToOracle.toOracle { capitalize := true } KeywordAbility.snowLandwalk == "Snow landwalk"
-- Qualified Equip parsing and ToOracle round-trip (CR 702.6a).
#guard Parser.parseKeywordAbility "Equip {2}" ==
  some (.equip (.all #[.hasType .creature, .controlledBy .you]) (CostSpec.ofGeneric 2))
#guard Parser.parseKeywordAbility "Equip Soldier {1}" ==
  some (.equip (.all #[.hasType .creature, .hasSubtype (.literal .soldier), .controlledBy .you]) (CostSpec.ofGeneric 1))
#guard Parser.parseKeywordAbility "Equip legendary creature {2}" ==
  some (.equip (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]) (CostSpec.ofGeneric 2))
#guard (Parser.parseKeywordAbility "Equip {2}").map (ToOracle.toOracle { capitalize := true }) == some "Equip {2}"
#guard (Parser.parseKeywordAbility "Equip Soldier {1}").map (ToOracle.toOracle { capitalize := true }) == some "Equip Soldier {1}"
#guard (Parser.parseKeywordAbility "Equip Soldier—Pay 2 life.").map (ToOracle.toOracle { capitalize := true }) == some "Equip Soldier—Pay 2 life."
#guard (Parser.parseKeywordAbility "Equip legendary creature {2}").map (ToOracle.toOracle { capitalize := true }) ==
  some "Equip legendary creature {2}"
#guard (Parser.parseKeywordAbility "Equip worthy creature {2}").map (ToOracle.toOracle { capitalize := true }) ==
  some "Equip worthy creature {2}"
#guard (Parser.parseKeywordAbility "Equip legendary creature—{2}, Pay 2 life.").map (ToOracle.toOracle { capitalize := true }) ==
  some "Equip legendary creature—{2}, Pay 2 life."
#guard ["Equip {2}", "Equip—{2}, Pay 2 life.", "Equip Soldier {1}", "Equip Soldier—Pay 2 life.",
        "Equip legendary creature {2}", "Equip worthy creature {2}",
        "Equip legendary creature—{2}, Pay 2 life."].all fun s =>
  match Parser.parseKeywordAbility s with
  | some kw =>
    Parser.parseKeywordAbility (ToOracle.toOracle {} kw) == some kw &&
    Parser.parseKeywordAbility (ToOracle.toOracle { capitalize := true } kw) == some kw
  | none => false
#guard Parser.parseKeywordAbility "Ward {2}" == some (.ward (CostSpec.ofGeneric 2))
#guard Parser.parseKeywordAbility "Ward—Discard a card or pay {2}." ==
  some (.ward (CostSpec.discardCardOrPayGeneric 2))
#guard Parser.parseKeywordAbility "Ward—Get five poison counters." ==
  some (.ward (CostSpec.getPoisonCounters 5))
#guard Parser.parseKeywordAbility "Gift a Treasure" == some (.gift .treasure)
#guard Parser.parseKeywordAbility "Flashback—{1}{B}, Discard a card." ==
  some (.flashback (CostSpec.ofItems #[.mana (ManaCost.ofGenericAndColor 1 .black), .discard (.exact 1) .hand]))
#guard Parser.parseKeywordAbility "Impending 4—{1}{W}{W}" ==
  some (.impending 4 (CostSpec.ofMana (ManaCost.ofGenericAndColors 1 [.white, .white])))
#guard Parser.parseKeywordAbility "Morph {3}{U}" ==
  some (.morph (CostSpec.ofMana (ManaCost.ofGenericAndColor 3 .blue)))
#guard Parser.parseKeywordAbility "Toxic 2" == some (.toxic 2)
#guard Parser.parseKeywordAbility "Can't be blocked" == none
#guard Parser.parseKeywordLine "Prowess, prowess" == some #[Keyword.prowess, Keyword.prowess]
#guard Parser.parseKeywordLine "Flying, protection from white and from black" ==
  some #[Keyword.flying, .protection (.color (.literal .white)), .protection (.color (.literal .black))]
#guard HasTextChange.applyTextChanges #[TextChange.replaceCreatureType .island .swamp] Keyword.islandwalk ==
  KeywordAbility.subtypeLandwalk .swamp
#guard HasTextChange.applyTextChanges #[TextChange.replaceColorWord .red .blue]
    (KeywordAbility.protection (.color (.literal .red))) ==
  KeywordAbility.protection (.color (.literal .blue))
#guard CounterKind.grantedKeyword? .decayed == some Keyword.decayed
#guard CounterKind.grantedKeyword? .exalted == some Keyword.exalted
#guard CounterKind.grantedKeyword? .hexproof == some Keyword.hexproof

-- Phase 5: Compositional `parseManaSpec` / `parseManaProductionSpec` /
-- `parseManaAbilityLine`, CR 605.1a all 4 criteria, `HasTextChange`, and
-- `ToOracle` round-trips (anchored to 6 November 2026 CR).

-- All 4 `ManaSpec` ctors & all 6 `ManaPoolPalette` ctors, including novel combinations.
#guard Parser.parseManaSpec "{G}" == some (.fixed #[.colored .green])
#guard Parser.parseManaSpec "{C}{C}" == some (.fixed #[.colorless, .colorless])
#guard Parser.parseManaSpec "{W}{U}{B}" == some (.fixed #[.colored .white, .colored .blue, .colored .black])
#guard Parser.parseManaSpec "{G} for each Elf you control" ==
  some (.sequence #[(.colored .green, ValueExpr.count (.controlledOfSubtype .elf))])
#guard Parser.parseManaSpec "{R} for each Goblin you control" ==
  some (.sequence #[(.colored .red, ValueExpr.count (.controlledOfSubtype .goblin))])
#guard Parser.parseManaSpec "{U} or {B}" ==
  some (.oneOf (.explicit #[.colored .blue, .colored .black]) (.const 1))
#guard Parser.parseManaSpec "{W}, {U}, or {B}" ==
  some (.oneOf (.explicit #[.colored .white, .colored .blue, .colored .black]) (.const 1))
#guard Parser.parseManaSpec "one mana of any color" == some (.oneOf .anyColor (.const 1))
#guard Parser.parseManaSpec "three mana of any one color" == some (.oneOf .anyColor (.const 3))
#guard Parser.parseManaSpec "X mana of any one color, where X is this creature's power" ==
  some (.oneOf .anyColor (.objectStat .power .this))
-- CR 201.5c comma-shortened legendary self-reference normalization.
#guard Parser.parseManaSpec "X mana of any one color, where X is Doc Samson's power"
    "Doc Samson, Super Psychiatrist" ==
  some (.oneOf .anyColor (.objectStat .power .this))
#guard Parser.parseManaSpec "one mana of the chosen color" ==
  some (.oneOf .chosenColorOnSource (.const 1))
#guard Parser.parseManaSpec "two mana of the chosen color" ==
  some (.oneOf .chosenColorOnSource (.const 2))
#guard Parser.parseManaSpec "four mana in any combination of colors" ==
  some (.combination .anyColor (.const 4))
#guard Parser.parseManaSpec "two mana in any combination of {U}, {B}, and/or {R}" ==
  some (.combination (.explicit #[.colored .blue, .colored .black, .colored .red]) (.const 2))
#guard Parser.parseManaSpec "{W}{W}, {W}{B}, or {B}{B}" ==
  some (.combination (.explicit #[.colored .white, .colored .black]) (.const 2))
#guard Parser.parseManaSpec "one mana of any color in your commander's color identity" ==
  some (.colorAmong (.commanderColorIdentity .you) false)
#guard Parser.parseManaSpec "one mana of any color among legendary creatures and planeswalkers you control" ==
  some (.colorAmong (.colorsAmong .legendaryCreaturesAndPlaneswalkersYouControl) false)
#guard Parser.parseManaSpec "one mana of any color that a land an opponent controls could produce" ==
  some (.colorAmong (.typesLandsCouldProduce .landsOpponentsControl) false)
#guard Parser.parseManaSpec "one mana of any type that a land you control could produce" ==
  some (.colorAmong (.typesLandsCouldProduce .otherLandsYouControl) true)

-- `parseManaProductionSpec`: self-damage, restrictions, riders, "Choose a color.", & rejection.
#guard Parser.parseManaProductionSpec #["Add {R} or {W}", "This land deals 1 damage to you"] ==
  some { spec := .oneOf (.explicit #[.colored .red, .colored .white]) (.const 1), damageYou := 1 }
#guard
  match Parser.parseManaProductionSpec #[
    "Add one mana of any color",
    "Spend this mana only to cast a legendary spell, and that spell can't be countered"
  ] with
  | some mp => mp.restriction == some .legendarySpell && mp.allRiders == #[.cantBeCountered]
  | none => false
#guard Parser.parseManaProductionSpec #[
    "Add {G}", "If that mana is spent on a creature spell, it gains haste"
  ] == some { spec := .fixedOne (.colored .green), riders := #[.gainsHaste] }
#guard Parser.parseManaProductionSpec #[
    "Add {C}", "If that mana is spent on a creature spell, that creature enters with a +1/+1 counter on it"
  ] == some { spec := .fixedOne .colorless, riders := #[.entersWithPlusOneCounters 1] }
#guard Parser.parseManaProductionSpec #[
    "Add {C}", "If that mana is spent on a creature spell, that creature enters with two additional +1/+1 counters on it"
  ] == some { spec := .fixedOne .colorless, riders := #[.entersWithPlusOneCounters 2] }
#guard
  match Parser.parseManaProductionSpec #[
    "Choose a color",
    "Add one mana of that color for each different power among creatures you control"
  ] with
  | some mp =>
      mp.spec == .oneOf .anyColor (.aggregate .countDistinct (.stat .power) .creaturesYouControl)
  | none => false
#guard Parser.parseManaProductionSpec #["Add {G}", "Draw a card"] == none

-- `parseManaAbilityLine`: Exhaust, Boast, timing, turn limits, zones, conditions, & rejections.
#guard
  match Parser.parseManaAbilityLine "Exhaust — {T}: Add {G}{G}{G}." with
  | some ab => ab.isManaAbility && ab.isExhaust && ab.lifetimeLimit? == some 1 &&
      ab.cost == CostSpec.tapOnly &&
      (ab.manaProduction?.map (·.spec)) == some (.fixed #[.colored .green, .colored .green, .colored .green])
  | none => false
#guard
  match Parser.parseManaAbilityLine "Boast — {1}: Add {R}{R}." with
  | some ab => ab.isManaAbility && ab.isBoast && ab.turnLimit? == some 1 &&
      ab.condition? == some ActivatedAbility.condSourceAttackedThisTurn
  | none => false
#guard
  match Parser.parseManaAbilityLine "{T}: Add {U}. Activate only as a sorcery." with
  | some ab => ab.isManaAbility && ab.timing == .sorcery
  | none => false
#guard
  match Parser.parseManaAbilityLine "{T}: Add {B}. Activate no more than two times each turn." with
  | some ab => ab.isManaAbility && ab.turnLimit? == some 2
  | none => false
#guard
  match Parser.parseManaAbilityLine "{T}: Add {C}. Activate only from your graveyard." with
  | some ab => ab.isManaAbility && ab.activeZones == #[.graveyard]
  | none => false
#guard
  match Parser.parseManaAbilityLine
      "{T}: Add {U} or {R}. Activate only if this land entered this turn or if you control a basic land." with
  | some ab => ab.isManaAbility &&
      ab.condition? == some ActivatedAbility.condEnteredThisTurnOrControlBasicLand
  | none => false
-- Rejects loyalty abilities, triggered abilities, and library-moving / non-mana abilities.
#guard Parser.parseManaAbilityLine "[+1]: Add {R}." == none
#guard Parser.parseManaAbilityLine "Whenever a land enters, add {G}." == none
#guard Parser.parseManaAbilityLine "{T}: Add {G}. Draw a card." == none

-- CR 605.1a (6 November 2026) all 4 criteria on `ActivatedAbility.isManaAbility`:
#guard (ActivatedAbility.manaSimple (.colored .green)).isManaAbility
#guard (ActivatedAbility.intrinsicBasicLandMana .red).isManaAbility
-- Fails criterion 1 (requires target).
#guard !({ cost := CostSpec.tapOnly,
           effect := { targets := TargetSpec.creature,
                       body := Instruction.addSimpleMana #[.colored .green] } } : ActivatedAbility).isManaAbility
-- Fails criterion 2 (does not add mana).
#guard !({ cost := CostSpec.tapOnly, effect := Effect.gainLife 1 } : ActivatedAbility).isManaAbility
-- Fails criterion 3 (loyalty ability, CR 606.2).
#guard !({ cost := CostSpec.ofLoyalty (.plus 1), timing := .loyalty,
           effect := { body := Instruction.addSimpleMana #[.colored .red] } } : ActivatedAbility).isManaAbility
-- Fails criterion 4 (effect moves cards from library).
#guard !({ cost := CostSpec.tapOnly,
           effect := { body := .seq #[Instruction.addSimpleMana #[.colored .green], Instruction.drawFixed 1] } } : ActivatedAbility).isManaAbility
-- Fails criterion 4 (cost exiles from library).
#guard !({ cost := CostSpec.ofItems #[.tapSelf, .exile (.exact 1) { zones := #[.library], owner := .ofPlayer .you } (.filter .isCard)],
           effect := { body := Instruction.addSimpleMana #[.colored .green] } } : ActivatedAbility).isManaAbility
-- Fails criterion 4 (library-moving `Instruction` steps: draw, mill, search, inspect-to-hand, explore),
-- while `.scry` only reorders cards inside a library and remains a mana ability.
#guard [
  Instruction.drawFixed 1,
  Instruction.millFixed 2,
  .player (.searchLibrary { filter := .hasType .land, dest := .hand .controller }),
  .player (.explore .this)
].all fun instr =>
  !({ cost := CostSpec.tapOnly,
      effect := { body := .seq #[Instruction.addSimpleMana #[.colored .green], instr] } } : ActivatedAbility).isManaAbility
#guard ({ cost := CostSpec.tapOnly,
          effect := { body := .seq #[Instruction.addSimpleMana #[.colored .green], Instruction.scryFixed 1] } } : ActivatedAbility).isManaAbility
-- Modal activated abilities follow the exact four CR 605.1a criteria across every mode:
-- untargeted non-library modal abilities that could add mana ARE mana abilities,
-- while a targeted or library-moving mode disqualifies them.
#guard (ActivatedAbility.mkModal CostSpec.tapOnly #[Effect.addMana #[.colored .green], Effect.gainLife 1]).isManaAbility
#guard (ActivatedAbility.mkModal CostSpec.tapOnly #[Effect.addMana #[.colored .red], Effect.addMana #[.colored .green]]).isManaAbility
#guard (ActivatedAbility.mkModal CostSpec.tapOnly #[Effect.gainLife 1, Effect.addMana #[.colored .red]]).isManaAbility
#guard !(ActivatedAbility.mkModal CostSpec.tapOnly
  #[Effect.addMana #[.colored .green], { targets := TargetSpec.creature, body := Instruction.gainLifeFixed 1 }]).isManaAbility
#guard !(ActivatedAbility.mkModal CostSpec.tapOnly
  #[Effect.addMana #[.colored .green], Effect.draw 1]).isManaAbility

-- Functorial `HasTextChange` on `ManaSpec`, `ManaProductionSpec`, `ActivationCostReduction`,
-- `ActivationMechanicTag`, and `ActivatedAbility` (CR 612.2 / 613.1c).
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let ab := ActivatedAbility.manaAbility
    (.sequence #[(.colored .green, ValueExpr.count (.controlledOfSubtype .elf))])
    (restriction := some (.subtypeSpellOrSource .elf))
  let ab' := HasTextChange.applyTextChanges tcs ab
  ab'.manaProduction? == some {
    spec := .sequence #[(.colored .green, ValueExpr.count (.controlledOfSubtype .goblin))]
    restriction := some (.subtypeSpellOrSource .goblin)
  }
#guard
  let tcs := #[TextChange.replaceCreatureType .human .soldier]
  HasTextChange.applyTextChanges tcs (ActivationMechanicTag.equip (some (.hasSubtype (.literal .human)))) ==
    ActivationMechanicTag.equip (some (.hasSubtype (.literal .soldier)))
#guard
  let tcs := #[TextChange.replaceCreatureType .equipment .aura]
  let red' := HasTextChange.applyTextChanges tcs (ActivationCostReduction.perEquipment 1)
  red' == { amount := ValueExpr.count (.inZones .battlefield (.all #[.hasSubtype (.literal .aura), .controlledBy .you])) }

-- Canonical `ToOracle` round-trips through `Parser.parseManaAbilityLine`
-- (including dynamic-amount `.oneOf .anyColor` and `.combination` pairs).
#guard [
  ActivatedAbility.manaSimple (.colored .green),
  ActivatedAbility.manaTapSacrificeAnyColor,
  ActivatedAbility.manaTapSacrificeThreeOfOneColor,
  ActivatedAbility.manaTapChosenColor,
  ActivatedAbility.manaAbility (.fixedOne (.colored .green)) (riders := #[.gainsHaste]),
  ActivatedAbility.manaAbility (.fixedOne .colorless) (riders := #[.entersWithPlusOneCounters 2]),
  ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .red, .colored .white]) (.const 1)) (damageYou := 1),
  ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) (restriction := some .legendarySpell) (riders := #[.cantBeCountered]),
  ActivatedAbility.manaAbility (.oneOf .anyColor (.aggregate .countDistinct (.stat .power) .creaturesYouControl)),
  ActivatedAbility.manaAbility (.oneOf .anyColor (ValueExpr.count (.controlledOfSubtype .elf))),
  ActivatedAbility.manaAbility (.oneOf .anyColor (.basicLandTypeCount .landsYouControl)),
  ActivatedAbility.manaAbility (.oneOf .anyColor (.counterCount (some .charge) .this)),
  ActivatedAbility.manaAbility (.colorAmong (.commanderColorIdentity .you) false),
  ActivatedAbility.manaAbility (.colorAmong (.colorsAmong .legendaryCreaturesAndPlaneswalkersYouControl) false),
  ActivatedAbility.manaAbility (.colorAmong (.typesLandsCouldProduce .otherLandsYouControl) true),
  ActivatedAbility.manaAbility (.colorAmong (.typesLandsCouldProduce .landsOpponentsControl) false),
  ActivatedAbility.manaAbility (.combination (.explicit #[.colored .white, .colored .black]) (.const 2))
    (cost := CostSpec.ofItems #[.mana (ManaCost.ofHybrid .white .black), .tapSelf]),
  ActivatedAbility.manaAbility (.fixedOne (.colored .blue)) (turnLimit? := some 2),
  ActivatedAbility.manaAbility (.fixedOne (.colored .black)) (timing := .sorcery)
].all fun ab =>
  Parser.parseManaAbilityLine (ab.toOracle {}) == some ab

-- Phase 6: Functorial `HasTextChange` on stratified `StaticAbility` (CR 612.2 / 613.1c).
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  HasTextChange.applyTextChanges tcs (StaticAbility.costReductionIfYouControl 2 .elf) ==
    StaticAbility.costReductionIfYouControl 2 .goblin
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  HasTextChange.applyTextChanges tcs (StaticAbility.flashIfYouControlSubtype .elf) ==
    StaticAbility.flashIfYouControlSubtype .goblin
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  HasTextChange.applyTextChanges tcs (StaticAbility.extraLandIfOtherSubtype .elf) ==
    StaticAbility.extraLandIfOtherSubtype .goblin
#guard
  let tcs := #[TextChange.replaceCreatureType .dragon .angel]
  HasTextChange.applyTextChanges tcs (StaticAbility.entersTappedUnlessBehold .dragon) ==
    StaticAbility.entersTappedUnlessBehold .angel
#guard
  let tcs := #[TextChange.replaceCreatureType .sphinx .wizard]
  HasTextChange.applyTextChanges tcs (StaticAbility.eminenceSubtypeSpellsCostLess .sphinx 1) ==
    StaticAbility.eminenceSubtypeSpellsCostLess .wizard 1
#guard
  let tcs := #[TextChange.replaceCreatureType .army .zombie]
  HasTextChange.applyTextChanges tcs StaticAbility.armiesYouControlHaveTrample ==
    StaticAbility.continuous none (StaticAbility.scopeCreaturesOfSubtypeYouControl .zombie) (.grantKeywords #[Keyword.trample])

-- Phase 6: Stage-4 `Parser.parseStaticAbilityLine` & `Parser.parseNovelStaticAbilityLine`.
#guard Parser.parseStaticAbilityLine "Enchant creature you control" ==
  some #[StaticAbility.enchantCreatureYouControl]
#guard Parser.parseStaticAbilityLine "Enchant artifact or non-Aura enchantment" ==
  some #[StaticAbility.enchantArtifactOrNonAuraEnchantment]
#guard (Parser.parseStaticAbilityLine "Enchant nonland permanent").isSome
#guard Parser.parseStaticAbilityLine "This spell can't be countered." ==
  some #[StaticAbility.spellCantBeCountered]
#guard Parser.parseStaticAbilityLine "Your opponents can't gain life." ==
  some #[StaticAbility.opponentsCantGainLife]
#guard Parser.parseStaticAbilityLine "You can't lose the game and your opponents can't win the game." ==
  some #[StaticAbility.cantLoseAndOpponentsCantWin]
#guard Parser.parseStaticAbilityLine "This land enters tapped unless you pay 2 life." ==
  some #[StaticAbility.entersTappedUnlessPayLife 2]
#guard Parser.parseStaticAbilityLine "As this creature enters, choose a creature type." ==
  some #[StaticAbility.asEntersChooseCreatureType]
#guard Parser.parseStaticAbilityLine
    "Eminence — As long as this creature is in the command zone or on the battlefield, Sphinx spells you cast cost {1} less to cast." ==
  some #[StaticAbility.eminenceSubtypeSpellsCostLess .sphinx 1]
#guard Parser.parseNovelStaticAbilityLine "During your turn, creatures you control get +3/+1." ==
  some #[.continuous (some .isYourTurn) StaticAbility.scopeCreaturesYouControl (.modifyPT (.const 3) (.const 1))]
#guard Parser.parseNovelStaticAbilityLine "Other Elves you control have vigilance and lifelink." ==
  some #[.continuous none (StaticAbility.scopeOtherSubtypeYouControl .elf) (.grantKeywords #[Keyword.vigilance, Keyword.lifelink])]

-- Phase 6: Canonical `ToOracle` round-trip through `Parser.parseStaticAbilityLine`.
#guard [
  StaticAbility.spellCantBeCountered,
  StaticAbility.canBeCommander,
  StaticAbility.opponentsCantGainLife,
  StaticAbility.cantLoseAndOpponentsCantWin,
  StaticAbility.creaturesCantGetMinusCounters,
  StaticAbility.unspentManaBecomesColorless,
  StaticAbility.tokenDoubling,
  StaticAbility.foodAlsoCreatesTreasure,
  StaticAbility.drawTwoExceptFirstDrawStep,
  StaticAbility.entersTapped,
  StaticAbility.entersPrepared,
  StaticAbility.entersWithShield 1,
  StaticAbility.entersWithIndestructibleCounter,
  StaticAbility.entersTappedUnlessPayLife 2,
  StaticAbility.entersTappedUnlessBehold .dragon,
  StaticAbility.entersTappedUnlessNBasics 2,
  StaticAbility.entersTappedUnlessAnySubtype #[.plains, .swamp],
  StaticAbility.asEntersChooseCreatureType,
  StaticAbility.asEntersChooseCardType,
  StaticAbility.asEntersChooseOddEven,
  StaticAbility.protectionFromChosenCardType,
  StaticAbility.corruptedToxicLifelink,
  StaticAbility.eminenceSubtypeSpellsCostLess .sphinx 1,
  StaticAbility.enchantCreatureYouControl,
  StaticAbility.enchantArtifactOrNonAuraEnchantment
].all fun ab =>
  Parser.parseStaticAbilityLine (ab.toOracle {}) == some #[ab]

-- Phase 7: CR 603.10a–f structural look-back (`TriggerPattern.usesLookBack`).
#guard TriggerPattern.thisDies.usesLookBack
#guard TriggerPattern.thisLeaves.usesLookBack
#guard TriggerPattern.otherCreaturesDie.usesLookBack
#guard TriggerPattern.creatureCardLeavesYourGy.usesLookBack
#guard (TriggerPattern.zoneChange (.sameAs .this) .battlefield .hand).usesLookBack
#guard (TriggerPattern.zoneChange .isCard .graveyard .library).usesLookBack
#guard (TriggerPattern.zoneChange .isCard .exile .hand).usesLookBack
#guard (TriggerPattern.sacrifice .you (.hasType .creature)).usesLookBack
#guard (TriggerPattern.phasesOut (.sameAs .this)).usesLookBack
#guard (TriggerPattern.becomesUnattached (.sameAs .this)).usesLookBack
#guard (TriggerPattern.controlLost (.sameAs .this)).usesLookBack
#guard (TriggerPattern.spellCountered .anyObject).usesLookBack
#guard (TriggerPattern.playerAction .any .losesGame).usesLookBack
#guard !TriggerPattern.thisEnters.usesLookBack
#guard !TriggerPattern.thisAttacks.usesLookBack
#guard !TriggerPattern.thisBecomesBlocked.usesLookBack
#guard !TriggerPattern.thisDealsCombatDamageToPlayer.usesLookBack
#guard !TriggerPattern.creaturesYouControlBecomeTapped.usesLookBack
#guard !(TriggerPattern.becomesTapped (.sameAs .this)).usesLookBack
#guard !TriggerPattern.youCastSpell.usesLookBack
#guard !(TriggerPattern.drawCard .you).usesLookBack
#guard !TriggerPattern.stepYourUpkeep.usesLookBack
#guard !TriggerPattern.youScry.usesLookBack
#guard !(TriggerPattern.zoneChange .isCard .hand .graveyard).usesLookBack
#guard !(TriggerPattern.zoneChange .isCard .library .graveyard).usesLookBack
-- `.or` propagates `usesLookBack` if any disjunct looks back, while `flattenOr`
-- lets `matchTriggers` inspect each disjunct independently.
#guard (TriggerPattern.or .thisEnters .thisDies).usesLookBack
#guard (TriggerPattern.or .thisEnters .thisDies).flattenOr.map TriggerPattern.usesLookBack ==
  #[false, true]

-- Phase 7: CR 605.1b triggered mana ability classification (`TriggeredAbility.isManaAbility`).
#guard ({
  pattern := .activateAbility .you .anyObject .manaAbility
  effect := Effect.addMana #[.colored .green]
} : TriggeredAbility).isManaAbility
#guard ({
  pattern := .playerAction .you .manaAdded
  effect := Effect.addMana #[.colored .red]
} : TriggeredAbility).isManaAbility
-- CR 605.1b has NO library-movement exclusion (unlike CR 605.1a).
#guard ({
  pattern := .activateAbility .you .anyObject .manaAbility
  effect := { body := .seq #[Instruction.addSimpleMana #[.colored .green], Instruction.drawFixed 1] }
} : TriggeredAbility).isManaAbility
-- Fails criterion 1 (requires target).
#guard !({
  pattern := .activateAbility .you .anyObject .manaAbility
  effect := { targets := .creature, body := Instruction.addSimpleMana #[.colored .green] }
} : TriggeredAbility).isManaAbility
-- Fails criterion 2 (triggers on landfall, not activated mana ability / mana added).
#guard !({
  pattern := .landYouControlEnters
  effect := Effect.addMana #[.colored .green]
} : TriggeredAbility).isManaAbility
-- Fails criterion 2 (`.or` where one disjunct does not trigger on mana ability / mana added).
#guard !({
  pattern := .or (.activateAbility .you .anyObject .manaAbility) .landYouControlEnters
  effect := Effect.addMana #[.colored .green]
} : TriggeredAbility).isManaAbility
-- Fails criterion 3 (cannot add mana).
#guard !({
  pattern := .activateAbility .you .anyObject .manaAbility
  effect := Effect.gainLife 1
} : TriggeredAbility).isManaAbility

-- Phase 7: Functorial `HasTextChange` on `TriggerPattern` and `TriggeredAbility` (CR 612.2 / 613.1c).
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  HasTextChange.applyTextChanges tcs (TriggerPattern.anotherSubtypeYouControlEnters .elf) ==
    TriggerPattern.anotherSubtypeYouControlEnters .goblin
#guard
  let tcs := #[TextChange.replaceColorWord .green .blue]
  HasTextChange.applyTextChanges tcs (TriggerPattern.youCastColor .green) ==
    TriggerPattern.youCastColor .blue
#guard
  let tcs := #[TextChange.replaceColorWord .green .blue]
  HasTextChange.applyTextChanges tcs TriggerPattern.castGreenOrForestEnters ==
    .or (.youCastColor .blue) .forestYouControlEnters
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let ab := TriggeredAbility.onAttackWithElvesScry 1
  (HasTextChange.applyTextChanges tcs ab).pattern == .youAttackWithSubtype .goblin

-- Phase 7: Unified Saga chapters as `TriggeredAbility` with `.counterThreshold .lore` (CR 715.2b/d).
#guard
  let sagaCard : CardDef := {
    name := "Test Saga"
    types := #[.enchantment]
    subtypes := #[.saga]
    triggeredAbilities := #[
      TriggeredAbility.sagaChapter 1 (Effect.chapterDraw 1),
      TriggeredAbility.sagaChapters #[2, 3] (Effect.chapterAmassGoblins 2)
    ]
  }
  sagaCard.hasSagaChapters &&
    sagaCard.sagaChapters.size == 2 &&
    sagaCard.finalChapterNumber == 3 &&
    TriggeredAbility.finalChapterNumberOf #[] == 0

-- Phase 7 / 8: `CardDef.modellingError?` trigger validation.
#guard
  let badNoop : CardDef := {
    name := "Bad Trigger"
    types := #[.creature]
    triggeredAbilities := #[{ pattern := .thisEnters, effect := { body := .noop } }]
  }
  badNoop.modellingError?.isSome
#guard
  let badEmptySeq : CardDef := {
    name := "Empty Seq Trigger"
    types := #[.creature]
    triggeredAbilities := #[{ pattern := .thisEnters, effect := { body := .seq #[] } }]
  }
  badEmptySeq.modellingError?.isSome
#guard
  let badNoZones : CardDef := {
    name := "No Active Zones"
    types := #[.creature]
    triggeredAbilities := #[{ pattern := .thisEnters, activeZones := #[], effect := Effect.draw 1 }]
  }
  badNoZones.modellingError?.isSome
#guard
  let badModal : CardDef := {
    name := "Broken Modal Trigger"
    types := #[.creature]
    triggeredAbilities := #[TriggeredAbility.mkModal .thisEnters #[Effect.draw 1]
      (minModes := .const 2) (maxModes := .const 2)]
  }
  badModal.modellingError?.isSome
#guard
  let goodMayNoElse : CardDef := {
    name := "Valid May Trigger"
    types := #[.creature]
    triggeredAbilities := #[{
      pattern := .thisEnters
      effect := { body := Instruction.may .you none (Instruction.drawFixed 1) }
    }]
  }
  goodMayNoElse.modellingError?.isNone

-- Phase 7: Stage-4 compositional `Parser.parseTriggerClause`.
#guard
  match Parser.parseTriggerClause "When this creature enters, draw a card." with
  | some h => h.word == .when && h.pattern == .thisEnters && h.grouping == .perOccurrence &&
      h.interveningIf?.isNone && h.activeZones == #[.battlefield] && h.limit == .unlimited &&
      h.effectText == "draw a card"
  | none => false
#guard
  match Parser.parseTriggerClause "Whenever one or more other creatures die, scry 1." with
  | some h => h.word == .whenever && h.pattern == .otherCreaturesDie && h.grouping == .oncePerBatch &&
      h.effectText == "scry 1"
  | none => false
#guard
  match Parser.parseTriggerClause
      "Whenever this creature attacks while you control a creature with power 4 or greater, you gain 2 life." with
  | some h =>
      (match h.pattern with
      | .whenCond .thisAttacks (.exists (.inZones .battlefield _)) => true
      | _ => false) &&
      h.interveningIf?.isNone && h.effectText == "you gain 2 life"
  | none => false
#guard
  match Parser.parseTriggerClause
      "At the beginning of each end step, if you gained 3 or more life this turn, draw a card." with
  | some h => h.word == .at && h.pattern == .stepEachEndStep &&
      h.interveningIf? == some (.turnHistory (.eventOccurredThisTurn .you (.gainedLife 3))) &&
      h.effectText == "draw a card"
  | none => false
#guard
  match Parser.parseTriggerClause
      "Whenever an artifact you control enters, draw a card. This ability triggers only once each turn." with
  | some h => h.pattern == .artifactYouControlEnters && h.limit == .onceEachTurn &&
      h.effectText == "draw a card"
  | none => false
#guard
  match Parser.parseTriggerClause "When you cast this spell, draw a card." with
  | some h => h.pattern == .thisCast && h.activeZones == #[.stack]
  | none => false
#guard
  match Parser.parseTriggerClause
      "Whenever a land you control enters, you may pay {1}{B}. If you do, return this card from your graveyard to the battlefield." with
  | some h => h.pattern == .landYouControlEnters && h.activeZones == #[.graveyard]
  | none => false
#guard
  match Parser.parseTriggerClause "When you cycle this card, draw a card." with
  | some h => h.activeZones == #[.hand]
  | none => false

-- Phase 8: Unified `Instruction` AST, computed agent classification, `CardDef.modalSpec?` /
-- `empowerPlaneswalkerAmount?`, `HasTextChange` on `Instruction`/`Effect`, and Stage-4
-- compositional `Parser.parseEffectComp`.
#guard (Effect.dealDamage 3).classifyForAgent == .burn
#guard (Effect.dealDamageToCreature 5).classifyForAgent == .creatureDamage
#guard Effect.destroyCreatureWithFlying.classifyForAgent == .destroyFlying
#guard Effect.destroyCreature.classifyForAgent == .destroyCreature
#guard Effect.destroyArtifactOrLandNonflyersCantBlock.classifyForAgent == .destroyArtifactOrLand
#guard (Effect.pump 3 3).classifyForAgent == .pump
#guard (Effect.allCreaturesGet (-4) (-4)).classifyForAgent == .massPump
#guard Effect.playAdditionalLandThisTurn.classifyForAgent == .extraLand
#guard (Effect.drawAndLoseLife 2 2).classifyForAgent == .draw
#guard Effect.counterSpell.classifyForAgent == .counter
#guard Effect.creatureYouControlDealsPowerToOppCreature.classifyForAgent == .fight
#guard (Effect.dealDamageToTargetCreature 2).classifyAbilityForAgent == .creatureDamage
#guard Effect.destroyTargetColorlessNonland.classifyAbilityForAgent == .destroyColorless
#guard (Effect.sourceGets 1 0).classifyAbilityForAgent == .other
#guard
  let c : CardDef := {
    name := "Test Modal"
    types := #[.instant]
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 1
          maxModes := .const 2
          modes := #[Effect.draw 1, Effect.gainLife 3]
        }
      }
    }
  }
  c.isModal && c.modes.size == 2 &&
    (c.modalSpec?.map CardDef.modalHeader) == some "Choose one or both —"
#guard
  let c : CardDef := {
    name := "Test Empower"
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .seq #[Instruction.drawFixed 1, Instruction.empowerJace 3]
      }
    }
  }
  c.empowerPlaneswalkerAmount? == some 3 &&
    c.abilitiesText.contains "Empower Jace 3"
#guard
  let c1 : CardDef := {
    name := "Relentless Rats"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    deckLimitOverride := some .unlimited
  }
  let c2 : CardDef := { c1 with deckLimitOverride := some (.maxCopies 7) }
  c1 == c1 && c1 != c2 && c1.anyNumberInDeck && !c2.anyNumberInDeck &&
    c1.abilitiesText.contains "any number of cards named Relentless Rats" &&
    c2.abilitiesText.contains "up to 7 cards named Relentless Rats"
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let i : Instruction :=
    .ifCond (.forAll (.target 0) (.hasSubtype (.literal .elf)))
      (Instruction.createTokensFixed .elf 1) .noop
  HasTextChange.applyTextChanges tcs i ==
    .ifCond (.forAll (.target 0) (.hasSubtype (.literal .goblin)))
      (Instruction.createTokensFixed (HasTextChange.applyTextChanges tcs TokenSpec.elf) 1) .noop
#guard
  match Parser.parseEffectComp "Draw two cards. You gain 3 life." with
  | some e =>
    e.body == .seq #[.player (.drawCards .you (.const 2)), .life (.gain .you (.const 3))]
  | none => false
#guard
  match Parser.parseEffectComp "Destroy target creature. Scry 2." with
  | some e =>
    e.targetSpec == .creature &&
      e.body == .seq #[Instruction.destroy (.target 0), Instruction.scryFixed 2]
  | none => false
#guard
  match Parser.parseEffectComp "Exile target artifact. Draw a card." with
  | some e =>
    e.targetSpec == .artifact &&
      e.body == .seq #[Instruction.exile (.target 0), Instruction.drawFixed 1]
  | none => false

end Mtg.Engine


