import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.CardDef
import Mtg.Engine.Card.CardDefPrint

/-!
# CardModel compile-time guards

Relocated out of precompiled `Mtg.Engine.CardModel` modules so `CardModel` builds
without elaboration-time `#guard` work on the critical path of `Mtg.Engine.Game`.
-/

/-! ### From `Mtg/Engine/Color.lean` -/

namespace Mtg.Engine.ColorSet

#guard colorPairs.length == 10
#guard (ofList [.white, .blue]).isColorPair
#guard !(singleton .red).isColorPair
#guard (ofList [.white, .blue, .black]).isMulticolored

end Mtg.Engine.ColorSet

/-! ### From `Mtg/Engine/Mana.lean` -/

namespace Mtg.Engine.ManaCost

#guard (ofGenericAndColor 1 .green).manaValue == 2
#guard (ofGenericAndColor 1 .green).includesManaPayment
#guard !ManaCost.empty.includesManaPayment
#guard ({ symbols := #[.x, .colored .blue, .colored .blue] } : ManaCost).containsX
#guard !({ symbols := #[.colored .blue, .colored .blue] } : ManaCost).containsX
#guard ({ symbols := #[.x, .colored .blue] } : ManaCost).substituteX 3 ==
  ({ symbols := #[.generic 3, .colored .blue] } : ManaCost)
#guard ({ symbols := #[.x, .x] } : ManaCost).substituteX 2 ==
  ({ symbols := #[.generic 2, .generic 2] } : ManaCost)
#guard ({ symbols := #[.x, .colored .blue] } : ManaCost).substituteX 0 ==
  ({ symbols := #[.colored .blue] } : ManaCost)
#guard (ofGenericAndColor 1 .green).colors.isMonocolored
#guard (ofGeneric 4).colors.isColorless
#guard (ofColors [.blue, .black]).colors.isColorPair
#guard toString ManaCost.empty == ""
#guard toString ManaCost.zero == "{0}"
#guard ManaCost.zero != ManaCost.empty
#guard !ManaCost.zero.includesManaPayment
#guard toString (ofGeneric 0) == ""
#guard toString ({ symbols := #[.generic 0] } : ManaCost) == "{0}"
#guard toString (ofGeneric 1) == "{1}"
#guard toString ((ofGenericAndColor 6 .red).reduceByCost (ofGenericAndColor 2 .red)) == "{4}"
#guard toString ((ofColors [.white, .blue, .black, .red, .green]).reduceByCost
  (ofColor .white)) == "{U}{B}{R}{G}"
#guard toString (ofColor .red) == "{R}"
#guard (ofGenericAndColor 4 .black).reduceGeneric 3 == ofGenericAndColor 1 .black
#guard (ofGenericAndColor 3 .black).reduceGeneric 3 == ofColor .black
#guard (ofGenericAndColor 1 .black).reduceGeneric 3 == ofColor .black
#guard afterReduction (ofGeneric 2) ((ofGeneric 2).reduceGeneric 2) == zero
#guard afterReduction empty empty == empty
#guard (ofColor .black).addGeneric 4 == ofGenericAndColor 4 .black
#guard (ofGenericAndColor 1 .black).addGeneric 4 == ofGenericAndColor 5 .black
#guard toString (ofHybrid .black .green) == "{B/G}"
#guard (ofGenericAndHybrids 3 .black .green 2).manaValue == 5
#guard (ofGenericAndHybrids 3 .black .green 2).colors.isColorPair

end Mtg.Engine.ManaCost

namespace Mtg.Engine.ManaPool

#guard (ManaPool.empty.add (.colored .red) 2 |>.add .colorless 1).total == 3
#guard ((ManaPool.empty.add (.colored .green) 1 |>.add .colorless 1).pay?
         (ManaCost.ofGenericAndColor 1 .green)).isSome
#guard ((ManaPool.empty.add (.colored .green) 1).pay?
         (ManaCost.ofGenericAndColor 1 .green)).isNone
#guard
  let p := ManaPool.empty.add (.colored .blue) 1 |>.add (.colored .red) 1
  toString p == "{U}×1 {R}×1" &&
    (p.pay? (ManaCost.ofGenericAndColor 1 .blue)).isSome &&
    p.canPay (ManaCost.ofGenericAndColor 1 .blue) &&
    p.coveredMana (ManaCost.ofGenericAndColor 1 .blue) == 2
#guard
  let p := ManaPool.empty.add (.colored .red) 1 |>.add (.colored .green) 1
  (p.pay? (ManaCost.ofGenericAndColor 1 .blue)).isNone &&
    p.coveredMana (ManaCost.ofGenericAndColor 1 .blue) == 1
#guard
  let p := ManaPool.empty.add (.colored .green) 2 (restriction := some .elf)
  let elfSpell := ManaSpend.forSpell (subtypes := #[.elf])
  p.total == 2 && p.elfGreen == 2 && p.unrestricted (.colored .green) == 0 &&
    (p.pay? (ManaCost.ofColor .green)).isNone &&
    (p.pay? (ManaCost.ofColor .green) elfSpell).isSome
#guard
  let p := ManaPool.empty.add (.colored .green) 1 |>.add (.colored .green) 1
    (restriction := some .elf)
  let elfSpell := ManaSpend.forSpell (subtypes := #[.elf])
  (p.pay? (ManaCost.ofColor .green)).isSome &&
    ((p.pay? (ManaCost.ofColor .green)).getD p).elfGreen == 1 &&
    (p.pay? (ManaCost.ofGeneric 2)).isNone &&
    (p.pay? (ManaCost.ofGeneric 2) elfSpell).isSome
#guard (ManaPool.empty.add (.colored .green) 1).coveredMana (ManaCost.ofColor .red) == 0
#guard (ManaPool.empty.add (.colored .green) 1).coveredMana (ManaCost.ofGenericAndColor 1 .red) == 1
#guard (ManaPool.empty.add (.colored .red) 1).coveredMana (ManaCost.ofColor .red) == 1
#guard
  let p := ManaPool.empty.add (.colored .green) 1 (restriction := some .elf)
  let elfSpell := ManaSpend.forSpell (subtypes := #[.elf])
  p.coveredMana (ManaCost.ofColor .green) == 0 &&
    p.coveredMana (ManaCost.ofColor .green) elfSpell == 1 &&
    p.usable (.colored .green) == 0 &&
    p.usable (.colored .green) elfSpell == 1
#guard (ManaCost.ofGenericAndColor 1 .green).coloredCount .green == 1
#guard (ManaCost.ofGenericAndColor 1 .green).coloredCount .red == 0
#guard (ManaCost.ofHybrid .black .red).coloredCount .black == 0
#guard (ManaCost.ofHybrid .black .red).symbolsIncludingColor .black == 1
#guard (ManaCost.ofHybrid .black .red).symbolsIncludingColor .red == 1
#guard (ManaCost.ofHybrid .black .red).symbolsIncludingColor .green == 0
#guard toString (ManaPool.empty.add (.colored .green) 2 (restriction := some .elf)) ==
  "{G}×2 (Elf)"
#guard
  let p := ManaPool.empty.add (.colored .black) 1
  (p.pay? (ManaCost.ofHybrid .black .green)).isSome
#guard
  let p := ManaPool.empty.add (.colored .green) 1
  (p.pay? (ManaCost.ofHybrid .black .green)).isSome
#guard
  let p := ManaPool.empty.add (.colored .red) 1
  (p.pay? (ManaCost.ofHybrid .black .green)).isNone
#guard
  let p := ManaPool.empty.add (.colored .white) 1 (restriction := some .hero)
  let heroSpell := ManaSpend.forSpell (subtypes := #[.hero])
  p.heroWhite == 1 && (p.pay? (ManaCost.ofColor .white)).isNone &&
    (p.pay? (ManaCost.ofColor .white) heroSpell).isSome
#guard
  let p := ManaPool.empty.add .colorless 1 (restriction := some .cantNonartifact)
  let nonArtSpell := ManaSpend.forSpell (types := #[.creature])
  let artSpell := ManaSpend.forSpell (types := #[.artifact])
  (p.pay? (ManaCost.ofGeneric 1) nonArtSpell).isNone &&
    (p.pay? (ManaCost.ofGeneric 1) artSpell).isSome &&
    (p.pay? (ManaCost.ofGeneric 1)).isSome
#guard
  let p := ManaPool.empty.add (.colored .blue) 1 (restriction := some .cantNonartifact)
  let nonArtSpell := ManaSpend.forSpell (types := #[.instant])
  let artSpell := ManaSpend.forSpell (types := #[.artifact])
  (p.pay? (ManaCost.ofColor .blue) nonArtSpell).isNone &&
    (p.pay? (ManaCost.ofColor .blue) artSpell).isSome
#guard
  let p := ManaPool.empty.add (.colored .green) 2 (restriction := some .creatureSource)
  let creatureAb := ManaSpend.forAbility (sourceTypes := #[.creature])
  p.creatureGreen == 2 && (p.pay? (ManaCost.ofGeneric 2)).isNone &&
    (p.pay? (ManaCost.ofGeneric 2) creatureAb).isSome
#guard
  let cost : ManaCost := { symbols := #[.hybrid .black .green, .colored .black] }
  let p := ManaPool.empty.add (.colored .black) 1 |>.add (.colored .green) 1
  (p.payUnits? cost).isSome && p.coveredMana cost == 2
#guard
  let cost : ManaCost := { symbols := #[.hybrid .white .blue, .hybrid .white .black] }
  let p := ManaPool.empty.add (.colored .white) 1 |>.add (.colored .blue) 1
  (p.payUnits? cost).isSome && p.coveredMana cost == 2
#guard
  let cost : ManaCost := { symbols := #[.twobrid .white, .colored .white] }
  let p := ManaPool.empty.add (.colored .white) 1 |>.add .colorless 2
  (p.payUnits? cost).isSome && p.coveredMana cost == 3
#guard
  let cost : ManaCost := { symbols := #[.twobrid .white, .hybrid .white .blue] }
  let p := ManaPool.empty.add (.colored .white) 1 |>.add .colorless 2
  (p.payUnits? cost).isSome && p.coveredMana cost == 3

end Mtg.Engine.ManaPool

/-! ### From `Mtg/Engine/Turn.lean` -/

namespace Mtg.Engine.Step

#guard Step.all.length == 12
#guard Step.precombatMain.isMainPhase
#guard !Step.untap.playersReceivePriority
#guard !Step.cleanup.playersReceivePriority
#guard Step.end.playersReceivePriority
#guard (Step.cleanup.next?).isNone
#guard Step.untap.next? == some .upkeep

end Mtg.Engine.Step

/-! ### From `Mtg/Engine/TypeLine.lean` -/

namespace Mtg.Engine

#guard isNoncreatureSubtype "Equipment"
#guard isNoncreatureSubtype "Plan"
#guard !isNoncreatureSubtype "Human"
#guard !isNoncreatureSubtype "Construct"
#guard basicLandTypes.length == 5
#guard Supertype.all.length == 5
#guard Supertype.all == [.basic, .legendary, .ongoing, .snow, .world]
#guard Supertype.all.all fun s =>
  Supertype.ofOracle? s.englishName == some s &&
    Supertype.ofOracle? (s.englishName.map Char.toLower) == some s &&
    Supertype.ofOracle? (s.englishName.map Char.toUpper) == some s
#guard Supertype.ofOracle? "SNOW" == some .snow
#guard Supertype.ofOracle? "World" == some .world
#guard Supertype.ofOracle? "nonbasic" == none
#guard Supertype.ofOracle? "legendaries" == none
#guard Supertype.ofOracle? "Snow-Covered" == none
#guard CardType.all.length == 15
#guard CardType.all.all fun t =>
  CardType.ofOracle? t.englishName == some t &&
    CardType.ofOracle? t.pluralName == some t &&
    CardType.all.all fun u =>
      t == u || (t.pluralName != u.englishName && t.pluralName != u.pluralName)
#guard CardType.ofOracle? "Sorceries" == some .sorcery
#guard CardType.ofOracle? "conspiracies" == some .conspiracy
#guard CardType.ofOracle? "phenomena" == some .phenomenon
#guard CardType.ofOracle? "planeswalkers" == some .planeswalker
#guard CardType.ofOracle? "KINDREDS" == some .kindred
#guard CardType.creature.isPermanentType
#guard !CardType.instant.isPermanentType
#guard !CardType.kindred.isPermanentType
#guard !CardType.dungeon.isPermanentType
#guard !CardType.plane.isPermanentType
#guard !CardType.phenomenon.isPermanentType
#guard !CardType.vanguard.isPermanentType
#guard !CardType.scheme.isPermanentType
#guard !CardType.conspiracy.isPermanentType
#guard CardType.battle.isPermanentType
#guard CardType.planeswalker.isPermanentType
#guard CardType.sorcery.isInstantOrSorcery
#guard formatTypeLine #[.basic] #[.land] #[.forest] == "Basic Land — Forest"
#guard formatTypeLine #[] #[.creature] #[.bear] == "Creature — Bear"
#guard formatTypeLine #[] #[.instant] #[] == "Instant"
#guard artifactTypes.length == 25
#guard enchantmentTypes.length == 15
#guard landTypes.length == 19
#guard planeswalkerTypes.length == 89
#guard spellTypes.length == 5
#guard creatureTypes.length == 374
#guard planarTypes.length == 82
#guard dungeonTypes == ["Undercity"]
#guard battleTypes == ["Siege"]
#guard conspiracyTypes == ["Secret Mission"]
#guard basicLandTypes.all fun s => landTypes.any (· == s.englishName)
#guard subtypeEntries.size == 611
#guard subtypeClashes == []
#guard subtypeEntries.all fun e =>
  ofOracle? e.name == some e.name &&
    pluralizeName e.name == e.plural &&
    -- `Urzas` is the plural of planeswalker type Urza and also `Urza's`
    -- after Oracle drops the apostrophe. The land type wins that spelling.
    (e.name == "Urza" || ofOracle? e.plural == some e.name)
#guard ofOracle? "ELVES" == some "Elf"
#guard ofOracle? "time lords" == some "Time Lord"
#guard ofOracle? "URZA'S" == some "Urza's"
#guard ofOracle? "urzas" == some "Urza's"
#guard ofOracle? "c'tan" == some "C'tan"
#guard ofOracle? "C\u2019tan" == some "C'tan"
#guard ofOracle? "bolass meditation realm" == some "Bolas's Meditation Realm"
#guard ofOracle? "power-plant" == some "Power-Plant"
#guard ofOracle? "assembly-workers" == some "Assembly-Worker"
#guard ofOracle? "mice" == some "Mouse"
#guard ofOracle? "siege" == some "Siege"
#guard ofOracle? "undercity" == some "Undercity"
#guard ofOracle? "terminus" == some "Terminus"
#guard ofOracle? "phenomenon" == none
#guard pluralizeName "Mouse" == "Mice"
#guard pluralizeName "Ox" == "Oxen"
#guard pluralizeName "Harpy" == "Harpies"
#guard pluralizeName "Spy" == "Spies"
#guard pluralizeName "Monkey" == "Monkeys"
#guard pluralizeName "Sheep" == "Sheep"
#guard pluralizeName "Phoenix" == "Phoenixes"
#guard pluralizeName "Time Lord" == "Time Lords"
#guard pluralizeName "Werewolf" == "Werewolves"
#guard pluralizeName "Merfolk" == "Merfolk"
#guard isCreatureType "Time Lord"
#guard isCreatureType "C'tan"
#guard !isNoncreatureSubtype "Time Lord"
#guard isNoncreatureSubtype "Siege"
#guard isNoncreatureSubtype "Jace"
#guard isNoncreatureSubtype "Adventure"
#guard isNoncreatureSubtype "Undercity"
#guard isNoncreatureSubtype "Spacecraft"
#guard isNoncreatureSubtype "The Abyss"
#guard isNoncreatureSubtype "Urza's"
#guard isNoncreatureSubtype "Power-Plant"
#guard !isNoncreatureSubtype "NotARealType"
#guard splitPrintedSubtypes #[.creature] "Human Time Lord" == #["Human", "Time Lord"]
#guard splitPrintedSubtypes #[.creature] "Time Lord Human" == #["Time Lord", "Human"]
#guard splitPrintedSubtypes #[.artifact] "Time Lord" == #["Time", "Lord"]
#guard splitPrintedSubtypes #[.kindred, .sorcery] "Time Lord" == #["Time Lord"]
#guard splitPrintedSubtypes #[.plane] "Bolas\u2019s Meditation Realm" == #["Bolas's Meditation Realm"]
#guard splitPrintedSubtypes #[.land] "Urza\u2019s Power-Plant" == #["Urza's", "Power-Plant"]
#guard splitPrintedSubtypes #[.creature] "C\u2019tan" == #["C'tan"]
#guard splitPrintedSubtypes #[.creature] "Shi'ar" == #["Shi'ar"]
#guard CardSubtype.all.length == 611
#guard CardSubtype.all.all fun s =>
  reprStr s == s!"CardSubtype.ofName {reprStr s.englishName}" &&
    CardSubtype.ofName? s.englishName == some s &&
    CardSubtype.ofOracle? s.englishName == some s &&
    (s.englishName == "Urza" || CardSubtype.ofOracle? s.pluralName == some s)
#guard CardSubtype.ofOracle? "ELVES" == some .elf
#guard CardSubtype.ofOracle? "time lords" == some .timeLord
#guard CardSubtype.ofOracle? "URZA'S" == some .urzas
#guard CardSubtype.ofOracle? "Urza" == some .urza
#guard CardSubtype.ofOracle? "c'tan" == some .ctan
#guard CardSubtype.ofOracle? "Shi'ar" == some .shiar
#guard CardSubtype.ofOracle? "bolass meditation realm" == some .bolassMeditationRealm
#guard CardSubtype.ofOracle? "power-plant" == some .powerPlant
#guard CardSubtype.ofOracle? "assembly-workers" == some .assemblyWorker
#guard CardSubtype.ofOracle? "Class" == some .«class»
#guard CardSubtype.ofOracle? "siege" == some .siege
#guard CardSubtype.ofOracle? "undercity" == some .undercity
#guard CardSubtype.timeLord.isCreatureType
#guard !CardSubtype.timeLord.isNoncreature
#guard CardSubtype.equipment.isNoncreature
#guard CardSubtype.ofOracle? "Communicator" == some .communicator
#guard CardSubtype.communicator.isNoncreature
#guard CardSubtype.ofOracle? "Terminus" == some .terminus
#guard CardSubtype.terminus.isNoncreature
#guard CardSubtype.ofOracle? "Greensleeves" == some .greensleeves
#guard CardSubtype.greensleeves.isNoncreature
#guard CardSubtype.ofOracle? "Arzakon" == some .arzakon
#guard CardSubtype.ofOracle? "Borg" == some .borg
#guard CardSubtype.borg.isCreatureType
#guard CardSubtype.ofOracle? "Jem'Hadar" == some .jemHadar
#guard CardSubtype.ofOracle? "jemhadar" == some .jemHadar
#guard CardSubtype.ofOracle? "Na’kuhl" == some .nakuhl
#guard CardSubtype.ofOracle? "Vau-N'Akat" == some .vauNakat
#guard CardSubtype.ofOracle? "El-Aurian" == some .elAurian
#guard CardSubtype.ofOracle? "Q" == some .q
#guard CardSubtype.ofOracle? "Officer" == some .officer
#guard CardSubtype.ofOracle? "Vulcan" == some .vulcan

end Mtg.Engine

/-! ### From `Mtg/Engine/Zone.lean` -/

namespace Mtg.Engine.Zone

#guard (Zone.hand ⟨0⟩).isHidden
#guard Zone.battlefield.isPublic
#guard !(Zone.stack.isOwned)

end Mtg.Engine.Zone

/-! ### From `Mtg/Engine/Card/Primitives.lean` -/

namespace Mtg.Engine

#guard pluralSubtype "Orc" == "Orcs"
#guard pluralSubtype "Wolf" == "Wolves"
#guard pluralSubtype "Army" == "Armies"
#guard pluralSubtype "Hero" == "Heroes"
#guard pluralSubtype "Merfolk" == "Merfolk"

end Mtg.Engine

/-! ### From `Mtg/Engine/Card/Text.lean` -/

namespace Mtg.Engine

#guard englishNumber 2 == "two"
#guard englishNumber 5 == "five"
#guard englishNumber 12 == "12"
#guard timesPhrase 2 == "twice"
#guard timesPhrase 3 == "3 times"
#guard orJoin ["Elf"] == "Elf"
#guard orJoin ["Goblin", "Orc"] == "Goblin or Orc"
#guard orJoin ["Bear", "Spider", "Wolf"] == "Bear, Spider, or Wolf"
#guard indefinite "Elf" == "an"
#guard indefinite "Hero" == "a"
#guard indefinite "Orc" == "an"
#guard indefinite "Bear" == "a"
#guard manaSymbolsText #[.colored .green, .colored .blue] == "{G}{U}"
#guard manaSymbolsText #[.colored .green, .colored .blue] " or " == "{G} or {U}"
#guard searchLibraryToHandPhrase "a basic land card" ==
  "search your library for a basic land card, reveal it, put it into your hand, then shuffle"
#guard searchBasicLandTappedPhrase "their" ==
  "search their library for a basic land card, put it onto the battlefield tapped, then shuffle"

end Mtg.Engine

/-! ### From `Mtg/Engine/Card/Counter.lean` -/

namespace Mtg.Engine.CounterKind

private def guardWords (s : String) : List String :=
  s.splitOn " " |>.filter (· != "")

#guard (.plusOnePlusOne : CounterKind).countersPhrase 1 == plusOnePlusOneCountersPhrase 1
#guard (.plusOnePlusOne : CounterKind).countersPhrase 3 == plusOnePlusOneCountersPhrase 3
#guard (.stun : CounterKind).countersPhrase 1 == "a stun counter"
#guard (.shield : CounterKind).countersPhrase 2 == "2 shield counters"
#guard (.indestructible : CounterKind).countersPhrase 1 == "an indestructible counter"
#guard (.firstStrike : CounterKind).countersPhrase 1 == "a first strike counter"
#guard (.minusOneMinusOne : CounterKind).countersPhrase 1 == "a -1/-1 counter"
#guard all.all fun k =>
  match matchPhrase (guardWords (k.countersPhrase 1)) with
  | some (1, k', _) => k' == k
  | _ => false
#guard all.all fun k =>
  match matchPhrase (guardWords (k.countersPhrase 4)) with
  | some (4, k', _) => k' == k
  | _ => false
#guard matchPhrase ["counter", "target", "spell"] == none
#guard matchPhrase ["a", "target", "creature"] == none

end Mtg.Engine.CounterKind

/-! ### From `Mtg/Engine/Card/Cost.lean` -/

namespace Mtg.Engine

#guard (CostSpec.ofItems #[.loyalty (.plus 1), .loyalty (.minus 4)]).netLoyaltyDelta 0 == some (-3)
#guard (CostSpec.ofItems #[.loyalty .minusX]).netLoyaltyDelta 5 == some (-5)
#guard (CostSpec.ofGeneric 2).soleGenericMana? == some 2
#guard (CostSpec.getPoisonCounters 5).solePoisonCounters? == some 5
#guard CostItem.tapSelf.costKind? == some .tap
#guard (CostItem.exile (.totalManaValueAtLeast (.const 4)) .yourGraveyard (.filter (.isKind .card)) true).costKind? == some .collectEvidence
#guard (CostItem.or #[]).costKind? == none
#guard (HasTextChange.applyTextChanges #[TextChange.replaceCreatureType .goblin .elf]
    (CostSpec.beholdOrPayGeneric .goblin 2)) == CostSpec.beholdOrPayGeneric .elf 2

end Mtg.Engine

/-! ### From `Mtg/Engine/Card/Keywords.lean` -/

namespace Mtg.Engine

#guard CounterKind.keywordCounters.size == 15
#guard KeywordAbility.ofSimpleName? "trample" == some Keyword.trample
#guard KeywordAbility.ofSimpleName? "Flying" == some Keyword.flying
#guard KeywordAbility.ofSimpleName? "islandwalk" == some Keyword.islandwalk
#guard KeywordAbility.ofSimpleName? "swampwalk" == some (KeywordAbility.subtypeLandwalk .swamp)
#guard KeywordAbility.ofSimpleName? "nonbasic landwalk" == some KeywordAbility.nonbasicLandwalk
#guard KeywordAbility.ofSimpleName? "legendary landwalk" == some KeywordAbility.legendaryLandwalk
#guard KeywordAbility.ofSimpleName? "snow landwalk" == some KeywordAbility.snowLandwalk
#guard (KeywordAbility.ofSimpleName? "wizardwalk").isNone
#guard KeywordAbility.toOracleStr { capitalize := true } KeywordAbility.nonbasicLandwalk == "Nonbasic landwalk"
#guard KeywordAbility.toOracleStr { capitalize := true } KeywordAbility.legendaryLandwalk == "Legendary landwalk"
#guard KeywordAbility.toOracleStr { capitalize := true } KeywordAbility.snowLandwalk == "Snow landwalk"
#guard KeywordAbility.ofSimpleName? "decayed" == some Keyword.decayed
#guard KeywordAbility.ofSimpleName? "exalted" == some Keyword.exalted
#guard (KeywordAbility.ofSimpleName? "can't be blocked").isNone
#guard (KeywordAbility.ofSimpleName? "not a keyword").isNone
#guard KeywordAbility.joinedAnd #[Keyword.trample] == "trample"
#guard KeywordAbility.joinedAnd #[Keyword.trample, Keyword.haste] == "haste and trample"
#guard KeywordAbility.joinedAnd #[Keyword.haste, Keyword.trample, Keyword.flying] ==
  "haste, flying, trample"
#guard (KeywordAbility.merge #[Keyword.prowess] #[Keyword.prowess]).size == 2
#guard (KeywordAbility.merge #[Keyword.flying] #[Keyword.flying]).size == 1
#guard (HasTextChange.applyTextChanges #[TextChange.replaceCreatureType .island .swamp] Keyword.islandwalk) ==
  KeywordAbility.subtypeLandwalk .swamp
#guard CounterKind.grantedKeyword? .decayed == some Keyword.decayed
#guard CounterKind.grantedKeyword? .exalted == some Keyword.exalted
#guard CounterKind.grantedKeyword? .hexproof == some Keyword.hexproof

end Mtg.Engine

/-! ### From `Mtg/Engine/Card/Token.lean` -/

namespace Mtg.Engine.TokenSpec

#guard oracleNoun .treasure == "Treasure token"
#guard oracleNoun .food == "Food token"
#guard oracleNoun .humanSoldier == "1/1 white Human Soldier creature token"
#guard oracleNoun .wolf == "2/2 green Wolf creature token"
#guard oracleNoun .dwarf == "2/2 red Dwarf creature token"
#guard oracleNoun .bear == "2/2 green Bear creature token"
#guard oracleNoun .elf == "1/1 green Elf creature token"
#guard oracleNoun .spirit == "1/1 white Spirit creature token with flying"
#guard oracleNoun .birdSoldier == "4/4 white Bird Soldier creature token with flying"
#guard oracleNoun .wall == "3/1 colorless Wall artifact creature token with defender named Stone Boulder"
#guard oracleNoun .dragon == "6/6 red Dragon creature token with flying"
#guard oracleNoun .clue == "Clue token"
#guard oracleNoun .hero32vigilance == "3/2 white Hero creature token with vigilance"
#guard oracleNoun .villain21menace == "2/1 black Villain creature token with menace"
#guard oracleNoun .robotVillain22 == "2/2 colorless Robot Villain artifact creature token"
#guard oracleNoun .leviathan65hexproof == "6/5 blue Leviathan creature token with hexproof"
#guard oracleNoun .soldier11white == "1/1 white Soldier creature token"
#guard oracleNoun .squirrel11green == "1/1 green Squirrel creature token"
#guard oracleNoun .wall04defender == "0/4 colorless Wall creature token with defender"
#guard oracleNoun .doombot == "3/3 colorless Robot Villain artifact creature token named Doombot"
#guard oracleNoun .insect11green == "1/1 green Insect creature token"
#guard oracleNoun .vibranium == "Vibranium token"
#guard oracleNoun .moloid ==
  "1/1 green Minion creature token named Moloid with \"Whenever this token attacks, you may mill a card.\""
#guard oracleNoun .cadet == "2/2 colorless Wizard Soldier creature token named Cadet"
#guard oracleNoun .heartwood == "Heartwood token"
#guard oracleNoun .lotus ==
  "colorless artifact token named Lotus with \"{T}, Sacrifice this token: Add three mana of any one color.\""
#guard oracleNoun .jace ==
  "blue Jace planeswalker token with \"[-1]: Surveil 1.\" and \"[-3]: Draw a card.\""
#guard oracleNoun .sculpture ==
  "1/1 colorless Sculpture Treasure artifact creature token with \"{T}, Sacrifice this token: Add one mana of any color.\""
#guard oracleNoun .mowu == "legendary 3/3 green Dog creature token named Mowu"
#guard oracleNoun .pridemate ==
  "2/2 white Cat Soldier creature token named Ajani's Pridemate with \"Whenever you gain life, put a +1/+1 counter on this token.\""
#guard oracleNoun .beast44trample == "4/4 green Beast creature token with trample"
#guard oracleNoun .dragon55flying == "5/5 red Dragon creature token with flying"
#guard oracleNoun .forestTentacle == "3/3 green Forest Tentacle land creature token"
#guard oracleNoun .thopter == "1/1 colorless Thopter artifact creature token with flying"
#guard oracleNoun .angel33blue == "3/3 blue Angel creature token with flying"
#guard oracleNoun .illusion11blue == "1/1 blue Illusion creature token"
#guard oracleNoun .leviathan88hexproof == "8/8 blue Leviathan creature token with hexproof"
#guard oracleNoun .gingerbrute ==
  "1/1 colorless Food Golem artifact creature token with haste named Gingerbrute with \"{1}: This token can't be blocked by permanents without haste until end of turn.\" and \"{2}, {T}, Sacrifice this: You gain 3 life.\""
#guard oracleNoun .incubator == "Incubator token"
#guard oracleNoun .map == "Map token"
#guard pluralNoun .treasure == "Treasure tokens"
#guard pluralNoun .spirit == "1/1 white Spirit creature tokens with flying"
#guard pluralNoun .doombot ==
  "3/3 colorless Robot Villain artifact creature tokens named Doombot"
#guard createPhrase .wolf 2 == "create two 2/2 green Wolf creature tokens"
#guard createPhrase .elf 3 == "create three 1/1 green Elf creature tokens"

end Mtg.Engine.TokenSpec

/-! ### From `Mtg/Engine/Card/KeywordExpand.lean` -/

namespace Mtg.Engine

#guard (KeywordAbility.expand (.morph (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] }))).alternativeCosts[0]!.cost ==
  CostSpec.ofGeneric 3
#guard (KeywordAbility.expand (.morph (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] }))).alternativeCosts[0]!.faceDown == true
#guard (KeywordAbility.expand (.morph (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] }))).specialActions ==
  #[.turnFaceUp (CostSpec.ofMana { symbols := #[.generic 2, .colored .blue] })]
#guard (KeywordAbility.expand (.morph (CostSpec.ofGeneric 2))).activatedAbilities.isEmpty
#guard (KeywordAbility.expand Keyword.decayed).hasCantBlock == true
#guard (KeywordAbility.expand Keyword.decayed).triggeredAbilities.size == 1
#guard (KeywordAbility.expand Keyword.changeling).hasChangelingCda == true
#guard (KeywordAbility.expand (.impending 4 (CostSpec.ofGeneric 2))).triggeredAbilities[0]!.interveningIf?.isSome
#guard (KeywordAbility.expand (.impending 4 (CostSpec.ofGeneric 2))).staticAbilities.size == 2
#guard (KeywordAbility.expand (.gift .treasure)).triggeredAbilities[0]!.interveningIf? ==
  some (.castPred (.giftPromised .this))
#guard (KeywordAbility.expand (.gift .treasure)).spellInstructions.size == 1
#guard (KeywordAbility.expand (.crew 3)).activatedAbilities.size == 1
#guard (KeywordAbility.expand (.simple .station)).activatedAbilities.size == 1
#guard (KeywordAbility.expand (.flashback (CostSpec.ofGeneric 2))).staticAbilities ==
  #[.replacement (some (.castPred (.castFrom .graveyard .this))) .exileOnLeaveStack]
#guard (KeywordAbility.expand (.beamMeUp (CostSpec.ofGeneric 2))).alternativeCosts[0]!.fromZones == #[.graveyard]
#guard (KeywordAbility.expand (.beamMeUp (CostSpec.ofGeneric 2))).staticAbilities ==
  #[.replacement (some (.castPred (.beamMeUpPaid .this))) .exileOnLeaveStack]
#guard (KeywordAbility.expand (.sneak (CostSpec.ofGeneric 1))).alternativeCosts[0]!.condition? ==
  some (.duringStep .declareBlockers)
#guard (KeywordAbility.expandAll #[.ward (CostSpec.ofGeneric 2), .ward CostSpec.discardCard]).triggeredAbilities.size == 2

/-! ### Phase 10: Derived `HasTextChange`, Total Traversals, Interned `CardSubtype`, & AST Hygiene -/

-- Derived `HasTextChange` traverses `EnterMods.attackingPlayer?` (previously omitted by handwritten boilerplate).
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let mods : EnterMods := {
    tapped := true
    attacking := true
    attackingPlayer? := some (.matching .opponent (.controls { zones := .battlefield, pred := .hasSubtype (.literal .elf) } (.const 1)))
  }
  let mods' := HasTextChange.applyTextChanges tcs mods
  mods'.attackingPlayer? ==
    some (.matching .opponent (.controls { zones := .battlefield, pred := .hasSubtype (.literal .goblin) } (.const 1)))

-- Derived `HasTextChange` on `ManaSpec.sequence` leaves `ManaType` unchanged while transforming nested `ValueExpr`.
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let ms : ManaSpec := .sequence #[(.colored .green, ValueExpr.count (.inZones .battlefield (.hasSubtype (.literal .elf))))]
  HasTextChange.applyTextChanges tcs ms ==
    .sequence #[(.colored .green, ValueExpr.count (.inZones .battlefield (.hasSubtype (.literal .goblin))))]

-- Derived `HasTextChange` on `SpellAbility` reaches both `effect` and `additionalCosts`.
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let sa : SpellAbility := {
    effect := { body := .create (.tokens .you (.const 1) .elf {
      attackingPlayer? := some (.matching .opponent (.controls { zones := .battlefield, pred := .hasSubtype (.literal .elf) } (.const 1)))
    }) }
    additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.ofItem (.behold .elf))]
  }
  let sa' := HasTextChange.applyTextChanges tcs sa
  sa'.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.ofItem (.behold .goblin))] &&
    match sa'.effect.body with
    | .create (.tokens _ _ _ em) =>
      em.attackingPlayer? == some (.matching .opponent (.controls { zones := .battlefield, pred := .hasSubtype (.literal .goblin) } (.const 1)))
    | _ => false

-- Total `ExprFold`: `Condition.mentionsTarget` detects targets inside `beamMeUpPaid` and `allShare`.
#guard Condition.mentionsTarget (.castPred (.beamMeUpPaid (.target 0)))
#guard Condition.mentionsTarget (.allShare (.target 0) .color)
#guard !Condition.mentionsTarget (.castPred (.beamMeUpPaid .this))

-- Total `AstFold`: `Effect.usesCostPaidObjects` detects `.costPaidObjects` inside `StackOp.mayCastOrPlay`.
#guard Effect.usesCostPaidObjects ActivatedAbility.zemoBoastAbility.effect.body
#guard ActivatedAbility.zemoBoastAbility.cost.bindVar? == some ⟨0⟩

-- Interned `CardSubtype` & unified `SubtypeCategory.matchesSubtype`.
#guard CardSubtype.ofName "Elf" == .elf
#guard reprStr CardSubtype.elf == "CardSubtype.ofName \"Elf\""
#guard SubtypeCategory.basicLand.matchesSubtype .plains
#guard !SubtypeCategory.basicLand.matchesSubtype .cave
#guard SubtypeCategory.land.matchesSubtype .cave
#guard SubtypeCategory.creature.matchesSubtype .elf
#guard !SubtypeCategory.creature.matchesSubtype .equipment
#guard SubtypeCategory.artifact.matchesSubtype .equipment
#guard SubtypeCategory.any.matchesSubtype .siege
#guard CardSubtype.allCreatureSubtypes.contains .elf && !CardSubtype.allCreatureSubtypes.contains .equipment

-- Collapsed `KeywordTag` (`SimpleKeyword` + `ParamKeywordTag`), grouped `ObjectPred.history`, and merged `DestOwnerSpec`.
#guard KeywordAbility.hasTag #[Keyword.flying, .ward (CostSpec.ofGeneric 2)] (.simple .flying)
#guard KeywordAbility.hasTag #[Keyword.flying, .ward (CostSpec.ofGeneric 2)] (.param .ward)
#guard !KeywordAbility.hasTag #[Keyword.doubleStrike] (.simple .firstStrike)
#guard
  let tcs := #[TextChange.replaceCreatureType .elf .goblin]
  let pred : ObjectPred := .history (.dealtDamageThisTurn true (some (.object { zones := .battlefield, pred := .hasSubtype (.literal .elf) })))
  HasTextChange.applyTextChanges tcs pred ==
    .history (.dealtDamageThisTurn true (some (.object { zones := .battlefield, pred := .hasSubtype (.literal .goblin) })))
#guard ({ chooser := DestOwnerSpec.owner, count := .exact (.const 1) } : MoveChoiceSpec).chooser == .owner

/-! ### Phase 11: `AstTraverse` Scope Hooks & `PrintOracle` Target-Slot Tracking -/

-- `AstFold.skipDelayed` and `AstFold.skipActivated` gate traversal into nested delayed and activated abilities.
#guard
  let hasEventAmt (skipDel skipAct : Bool) (instr : Instruction) : Bool :=
    let f : AstFold Bool := {
      expr := {
        shortCircuit := id
        onValueExpr := fun v acc => acc || match v with | .eventAmount => true | _ => false
      }
      skipDelayed := fun _ => skipDel
      skipActivated := fun _ => skipAct
    }
    f.foldInstruction false instr
  let delInstr : Instruction :=
    .installEffect (.createDelayedTrigger {
      pattern := .stepEachEndStep
      effect := { body := .player (.drawCards .you .eventAmount) }
    })
  let actInstr : Instruction :=
    .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[{
      cost := CostSpec.tapOnly
      effect := { body := .player (.drawCards .you .eventAmount) }
    }]))
  hasEventAmt false false delInstr && !hasEventAmt true false delInstr &&
    hasEventAmt false false actInstr && !hasEventAmt false true actInstr

-- `AstTransform.onDelayedTriggerSpec?` overrides delayed-trigger traversal cleanly.
#guard
  let orig : DelayedTriggerSpec := {
    pattern := .stepEachEndStep
    effect := { body := .player (.drawCards .you (.const 1)) }
  }
  let repl : DelayedTriggerSpec := {
    pattern := .stepYourEndStep
    effect := { body := .life (.gain .you (.const 2)) }
  }
  let tr : AstTransform := { onDelayedTriggerSpec? := fun _ => some repl }
  tr.mapInstruction (.installEffect (.createDelayedTrigger orig)) ==
    .installEffect (.createDelayedTrigger repl)

-- `PrintOracle` total `AstFold` slot tracking:
-- (a) Target slot 0 referenced inside `EnterMods.attachTo?` is marked seen for subsequent anaphora.
#guard
  let eff : Effect := {
    targets := TargetSpec.single { domain := .object .battlefield (.hasType .creature) }
    body := .seq #[
      .create (.tokens .you (.const 1) (.predefined .treasure #[]) { attachTo? := some (.target 0) }),
      .moveZone (.target 0) .graveyard .destroy {}
    ]
  }
  let rendered := eff.toOracle { capitalize := true }
  rendered.contains "attached to target creature" && !rendered.contains "Destroy target creature"

-- (b) Nested delayed or granted abilities declaring their own target slot 0 do NOT pollute outer slot 0.
#guard
  let artSlot : TargetSlot := { domain := .object .battlefield (.hasType .artifact) }
  let creSlot : TargetSlot := { domain := .object .battlefield (.hasType .creature) }
  let delayedOwnTgt : Instruction :=
    .installEffect (.createDelayedTrigger {
      pattern := .stepEachEndStep
      effect := {
        targets := TargetSpec.single creSlot
        body := .moveZone (.target 0) .graveyard .destroy {}
      }
    })
  let effDelayed : Effect := {
    targets := TargetSpec.single artSlot
    body := .seq #[delayedOwnTgt, .moveZone (.target 0) .graveyard .destroy {}]
  }
  let grantedOwnTgt : Instruction :=
    .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[{
      cost := CostSpec.tapOnly
      effect := {
        targets := TargetSpec.single creSlot
        body := .moveZone (.target 0) .graveyard .destroy {}
      }
    }]))
  let effGranted : Effect := {
    targets := TargetSpec.single artSlot
    body := .seq #[grantedOwnTgt, .moveZone (.target 0) .graveyard .destroy {}]
  }
  (effDelayed.toOracle { capitalize := true }).contains "Destroy target artifact" &&
    (effGranted.toOracle { capitalize := true }).contains "Destroy target artifact"

/-! ### Phase 19: Deduplicated `PrintOracle` Rendering & Total `Effect` Walkers -/

-- Unified `printReplSpec` distinguishes static `"dealt to"` from one-shot `"dealt by"` (`amt? = none`)
-- and `"dealt to"` (`amt? = some amt`), and routes emblem / granted static `.replacement` through static mode.
#guard
  let creaturesYouCtrl : ObjectFilter := { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
  let staticSelf := (StaticAbility.replacement none (.preventDamage .self none)).toOracle {}
  let staticScope := (StaticAbility.replacement none (.preventDamage (.matching creaturesYouCtrl) none)).toOracle {}
  let oneShotAll := Effect.toOracle { capitalize := true } {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage (.matching creaturesYouCtrl) none))
  }
  let oneShotNext := Effect.toOracle { capitalize := true } {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 3))))
  }
  let emblemTxt := Effect.toOracle { capitalize := true } {
    body := .create (.emblem .you {
      staticAbilities := #[.replacement none (.preventDamage .self none)]
      triggeredAbilities := #[], activatedAbilities := #[]
    })
  }
  let tokenStaticTxt := TokenSpec.oracleNoun (.custom {
    name? := some "Wardstone", types := #[.artifact]
    abilities := #[.static (.replacement none (.preventDamage .self none))]
  })
  staticSelf == "Prevent all damage that would be dealt to this." &&
    staticScope.contains "dealt to creatures you control" &&
    oneShotAll.contains "dealt by" &&
    oneShotNext.contains "next 3 damage that would be dealt to" &&
    emblemTxt.contains "dealt to" && !emblemTxt.contains "dealt by" &&
    tokenStaticTxt.contains "dealt to" && !tokenStaticTxt.contains "dealt by"

-- `printTriggeredAbility` preserves `interveningIf?` even when the body itself begins with `"if "`.
#guard
  let trig : TriggeredAbility := {
    word := .at
    pattern := .stepYourUpkeep
    interveningIf? := some (.exists (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you])))
    effect := {
      body := .ifCond (.cmp .ge (.playerMetric .life .you) (.const 10)) (Instruction.drawFixed 1) .noop
    }
  }
  let txt := ToOracle.toOracle {} trig
  txt.contains "if there is an artifact you control" &&
    txt.contains "if your life total is 10 or greater" &&
    txt.contains "draw a card" &&
    (txt.splitOn "if ").length >= 3

-- Modal `printActivatedAbility` uses `ModalSpec.modalHeader` (e.g., `"Choose two —"` instead of hardcoding `"Choose one —"`).
#guard
  let modalAct : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := {
      body := .chooseModes {
        minModes := .const 2, maxModes := .const 2
        modes := #[
          { body := Instruction.drawFixed 1 },
          { body := Instruction.gainLifeFixed 2 },
          { body := Instruction.scryFixed 1 }
        ]
      }
    }
  }
  let txt := ToOracle.toOracle {} modalAct
  txt.contains "Choose two —" && !txt.contains "Choose one —"

-- `printGrantedAbilityQuote?` emits `"Equipped creature ..."` only for `scopeEquippedCreature`,
-- rendering other scopes faithfully (e.g., `"Other creatures you control get +1/+1."`).
#guard
  let otherCreaturesScope : ObjectFilter := {
    zones := .battlefield
    pred := .all #[.otherThan .this, .hasType .creature, .controlledBy .you]
  }
  let lordTok := TokenSpec.oracleNoun (.custom {
    name? := some "Banner", types := #[.creature], power? := some (.const 1), toughness? := some (.const 1)
    abilities := #[.static (.continuous none otherCreaturesScope (.modifyPT (.const 1) (.const 1)))]
  })
  let equipTok := TokenSpec.oracleNoun (.custom {
    name? := some "Blade", types := #[.artifact], subtypes := #[.equipment]
    abilities := #[.static (.continuous none StaticAbility.scopeEquippedCreature (.modifyPT (.const 2) (.const 0)))]
  })
  !lordTok.contains "Equipped creature" && lordTok.contains "+1/+1" &&
    equipTok.contains "Equipped creature gets +2/+0"

-- Total `AstFold`/`ExprFold` walkers in `Effect.lean` (`couldAddMana`, `objExprReadsLibrary`,
-- `movesToOrFromLibrary`) traverse nested control flow while respecting predicate/zone-owner/child skips.
#guard
  let addC : Instruction := .player (.addMana .you { spec := .fixed #[.colorless] })
  let draw1 : Instruction := .player (.drawCards .you (.const 1))
  let libCountPred : ObjectPred :=
    .stat .power .eq (.aggregate .count .one (.inZones .yourLibrary .anyObject))
  let grantedMana : Instruction :=
    .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[{
      cost := CostSpec.tapOnly, effect := { body := addC }
    }]))
  Instruction.couldAddMana (.unlessPays .you (CostSpec.ofGeneric 1) (.forEach (.eachPlayer .you) ⟨0⟩ addC)) &&
    !Instruction.couldAddMana grantedMana &&
    Instruction.movesToOrFromLibrary (.moveZone (.union #[.this, .topOfLibrary .you (.const 1)]) .exile .exile {}) &&
    !Instruction.movesToOrFromLibrary (.moveZone (.inZones .battlefield libCountPred) .exile .exile {}) &&
    Instruction.movesToOrFromLibrary (.unlessPays .you (CostSpec.ofGeneric 1) (.forEach (.eachPlayer .you) ⟨0⟩ draw1)) &&
    !Instruction.movesToOrFromLibrary (.player (.scry .you (.const 2))) &&
    !Instruction.movesToOrFromLibrary (.installEffect (.createDelayedTrigger {
      pattern := .stepEachEndStep, effect := { body := draw1 }
    }))

/-! ### Phase 21: `Effect.beneficialHint`, Hardened `Effect` Predicates, `PrintOracle` & `CardDef` Fixes -/

-- 1. `Effect.beneficialHint` & `Effect.targetPreference`: handles `ContinuousModification.all`,
--    dynamic positive `.modifyPT`, `.setTapped _ false`, positive counters, `.bind`, and
--    non-target-0 `.seq` prefixes while keeping harmful mods/counters `.opponent`.
#guard
  let mkEff (body : Instruction) : Effect := { targets := .creature, body }
  let negX : ValueExpr := .binary .sub (.const 0) (.aggregate .count .one (.inZones .yourGraveyard .anyObject))
  (mkEff (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
    (.all #[.modifyPT (.const 2) (.const 2), .grantKeywords #[Keyword.flying]])))).targetPreference == .own &&
  (mkEff (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
    (.all #[.modifyPT (.const 2) (.const 2), .loseAllAbilities])))).targetPreference == .opponent &&
  (mkEff (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
    (.modifyPT (.objectStat .power .this) (.const 0))))).targetPreference == .own &&
  (mkEff (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
    (.modifyPT negX negX)))).targetPreference == .opponent &&
  (mkEff (.permanent (.setTapped (.target 0) false))).targetPreference == .own &&
  (mkEff (.permanent (.setTapped (.target 0) true))).targetPreference == .opponent &&
  (mkEff (.permanent (.modifyCounters (.put .shield (.const 1)) (.target 0)))).targetPreference == .own &&
  (mkEff (.permanent (.modifyCounters (.distribute .plusOnePlusOne (.const 2)) (.target 0)))).targetPreference == .own &&
  (mkEff (.permanent (.modifyCounters (.put .minusOneMinusOne (.const 1)) (.target 0)))).targetPreference == .opponent &&
  (mkEff (.permanent (.modifyCounters (.put .stun (.const 1)) (.target 0)))).targetPreference == .opponent &&
  (mkEff (.bind ⟨0⟩ (Instruction.drawFixed 1) (Instruction.pumpFixed (.target 0) 2 2))).targetPreference == .own &&
  (mkEff (.seq #[Instruction.drawFixed 1, Instruction.pumpFixed (.target 0) 2 2])).targetPreference == .own &&
  (mkEff (.seq #[.permanent (.setTapped (.target 0) true), Instruction.pumpFixed (.target 0) 1 1])).targetPreference == .opponent

-- 2. Hardened `Instruction.doesNothing`, `Effect.hasOwnTargets`, `Instruction.couldAddMana`,
--    and `Instruction.movesToOrFromLibrary`.
#guard
  let draw1 : Instruction := .player (.drawCards .you (.const 1))
  let addC : Instruction := .player (.addMana .you { spec := .fixed #[.colorless] })
  let modalWithTgt : Instruction := .chooseModes {
    modes := #[{ targets := .creature, body := Instruction.pumpFixed (.target 0) 1 1 }, { body := draw1 }]
  }
  let pureLook : InspectLibrarySpec := {
    source := .topCards .you (.const 3), action := .none, rest := .leaveInPlace
  }
  let movingLook : InspectLibrarySpec := {
    source := .topCards .you (.const 3), action := .moveAll (.hand .owner) {} .anyObject, rest := .leaveInPlace
  }
  let searchToLib : SearchLibrarySpec := {
    searcher := .you, zones := .yourLibrary, filter := .anyObject
    dest := .library .owner .top
  }
  let exileLibCost : CostSpec := CostSpec.ofItem (.exile (.exact 1) .yourLibrary (.filter .anyObject) false)
  Instruction.doesNothing (.bind ⟨0⟩ .noop .noop) &&
    !Instruction.doesNothing (.bind ⟨0⟩ .noop draw1) &&
    Instruction.doesNothing (.ifCond .isYourTurn .noop .noop) &&
    !Instruction.doesNothing (.ifCond .isYourTurn draw1 .noop) &&
    Instruction.doesNothing (.optional .you none .noop .noop) &&
    !Instruction.doesNothing (.optional .you (some (CostSpec.ofGeneric 1)) .noop .noop) &&
    Instruction.doesNothing (.unlessPays .you (CostSpec.ofGeneric 1) .noop) &&
    !Instruction.doesNothing (.unlessPays .you (CostSpec.ofGeneric 1) draw1) &&
    Instruction.doesNothing (.forEach (.eachPlayer .you) ⟨0⟩ .noop) &&
    !Instruction.doesNothing (.forEach (.eachPlayer .you) ⟨0⟩ draw1) &&
    Instruction.doesNothing (.chooseModes { modes := #[] }) &&
    Instruction.doesNothing (.chooseModes { modes := #[{ body := .noop }, { body := .noop }] }) &&
    !Instruction.doesNothing (.chooseModes { modes := #[{ body := .noop }, { body := draw1 }] }) &&
    Effect.hasOwnTargets { body := .ifCond .isYourTurn modalWithTgt .noop } &&
    Effect.hasOwnTargets { body := .optional .you none modalWithTgt .noop } &&
    !Effect.hasOwnTargets { body := .ifCond .isYourTurn draw1 .noop } &&
    !Instruction.couldAddMana (.queueReflexiveTrigger { word := .when, pattern := .thisEnters, effect := { body := addC } }) &&
    !Instruction.movesToOrFromLibrary (.queueReflexiveTrigger { word := .when, pattern := .thisEnters, effect := { body := draw1 } }) &&
    Instruction.movesToOrFromLibrary (.optional .you (some exileLibCost) .noop .noop) &&
    Instruction.movesToOrFromLibrary (.unlessPays .you exileLibCost .noop) &&
    Instruction.movesToOrFromLibrary (.player (.searchLibrary searchToLib)) &&
    !Instruction.movesToOrFromLibrary (.player (.inspectLibrary pureLook)) &&
    Instruction.movesToOrFromLibrary (.player (.inspectLibrary movingLook))

-- 3. `CardDef.isModal`, `ActivatedAbility.isModal`, and shared `CardDef.spellLines` /
--    `renderSpellAbilityLines` consistency (`chooseAtResolution := true` is not cast-time modal).
#guard
  let resModal : Instruction := .chooseModes {
    chooseAtResolution := true
    modes := #[{ body := Instruction.createTokensFixed .food 1 }, { body := Instruction.createTokensFixed .treasure 1 }]
  }
  let card : CardDef := {
    name := "P21 Token Choice", types := #[.sorcery]
    spellAbility := some { effect := { body := resModal } }
    activatedAbilities := #[{ cost := CostSpec.tapOnly, effect := { body := resModal } }]
  }
  let plainSpell : CardDef := {
    name := "P21 Plain Spell", types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  !card.isModal &&
    !card.activatedAbilities[0]!.isModal &&
    plainSpell.spellLines == CardDef.renderSpellAbilityLines plainSpell.spellAbility.get! &&
    plainSpell.spellLines == ["Draw a card."]

-- 4. `PrintOracle.lean` fixes: explicit self-damage subject, negative dynamic P/T,
--    `"put a card from your hand"`, `ctx.selfRef` in `asEntersChoose`, `.castSpell` chosen subtype,
--    `cantAttackPlayer` fields, delegated emblem/exile abilities, non-EOT `.applyRule` duration,
--    `renderCostMod` metadata, `isStationStriationMod` fallback, player protection/hexproof, and
--    zero `reprStr` formatting leaks.
#guard
  let dmgTxt := Effect.toOracle { capitalize := true } {
    targets := .anyTarget, body := .damage (.deal .this (.targetSlot 0) (.const 2) {})
  }
  let negX : ValueExpr := .binary .sub (.const 0) (.aggregate .count .one (.inZones .yourGraveyard .anyObject))
  let negPtTxt := Effect.toOracle { capitalize := true } {
    targets := .creature
    body := .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.modifyPT negX negX))
  }
  let putHandTxt := Effect.toOracle { capitalize := true } {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let asEntersArt := StaticAbility.asEntersChooseCreatureType.toOracle { selfRef := "this artifact" }
  let castChosen := TriggerPattern.renderClause {} .perOccurrence .unlimited
    (.castSpell .you (.hasSubtype .chosenOnSource))
  let cantAtkJaceOnly := Effect.toOracle { capitalize := true } {
    body := .installEffect (.applyContinuous .untilEndOfTurn (.inZones .battlefield (.hasType .creature))
      (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false))))
  }
  let cantAtkYouOrJace := Effect.toOracle { capitalize := true } {
    body := .installEffect (.applyContinuous .untilEndOfTurn (.inZones .battlefield (.hasType .creature))
      (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) true))))
  }
  let emblemTxt := Effect.toOracle { capitalize := true } {
    body := .create (.emblem .you {
      staticAbilities := #[
        .continuous (some .isYourTurn) StaticAbility.scopeCreaturesYouControl (.modifyPT (.const 1) (.const 1))
      ]
      triggeredAbilities := #[]
      activatedAbilities := #[{
        cost := CostSpec.ofGeneric 2, activeZones := #[.exile], condition? := some .isYourTurn
        effect := { body := Instruction.drawFixed 1 }
      }]
    })
  }
  let nonEotCantBlock := Effect.toOracle { capitalize := true } {
    targets := .creature
    body := .installEffect (.applyContinuous (.untilNextTurnOf .you) (.target 0)
      (.applyRule (.combat (.cantBlock .self none))))
  }
  let costModAb := (StaticAbility.costModifier (some .isYourTurn)
    (.abilities .you (some .boast) StaticAbility.scopeCreaturesYouControl (some (.sameAs .this)) (some 1))
    (.reduceGeneric (.objectStat .power .this))).toOracle {}
  let nonStationCharge := (StaticAbility.continuous
    (some (.cmp .ge (.counterCount (some .charge) .this) (.const 3)))
    StaticAbility.scopeSelf (.modifyPT (.const 2) (.const 2))).toOracle {}
  let validStation := (StaticAbility.continuous
    (some (.cmp .ge (.counterCount (some .charge) .this) (.const 7)))
    StaticAbility.scopeSelf (.all #[
      .modifyTypes { mode := .add, types := #[.creature] },
      .setBasePT (some (.const 4)) (some (.const 4)),
      .grantKeywords #[Keyword.flying]
    ])).toOracle {}
  let playerProtRed := (StaticAbility.continuous none StaticAbility.scopeCreaturesYouControl
    (.all #[.modifyPT (.const 1) (.const 1), .applyRule (.player (.protectionFrom .you (.color (.literal .red))))])).toOracle {}
  let noReprShare := Effect.toOracle { capitalize := true } {
    body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 2), groupConstraint? := some (.shareCharacteristic .color) } }
  }
  let noReprDesig := Effect.toOracle { capitalize := true } {
    body := .installEffect (.applyRule .indefinite (.player (.gainDesignation { relation := .opponent, pred := .any } .citysBlessing)))
  }
  let noReprPermTag := Effect.toOracle { capitalize := true } {
    targets := .creature
    body := .permanent (.setDesignation (.target 0) .ringBearer true)
  }
  let noReprStep := Effect.toOracle { capitalize := true } {
    body := .turn (.extraStep .draw false)
  }
  dmgTxt.startsWith "This permanent deals 2 damage" &&
    negPtTxt.contains "-X/-X until end of turn, where X is" && !negPtTxt.contains "+0 minus" &&
    putHandTxt.contains "Put a card from your hand" && !putHandTxt.contains "put a from" &&
    asEntersArt == "As this artifact enters, choose a creature type." &&
    castChosen.contains "a spell of the chosen type" && !castChosen.contains "spell spell" &&
    cantAtkJaceOnly.contains "can't attack Jaces you control" && !cantAtkJaceOnly.contains "you or" &&
    cantAtkYouOrJace.contains "can't attack you or Jaces you control" &&
    emblemTxt.contains "During your turn," && emblemTxt.contains "only if this card is exiled" &&
    nonEotCantBlock.contains "until your next turn" && !nonEotCantBlock.contains "this turn" &&
    costModAb.contains "During your turn," && costModAb.contains "first boast ability" &&
      costModAb.contains "where X is" &&
    !nonStationCharge.contains "3+ |" && nonStationCharge.contains "+2/+2" &&
    validStation.startsWith "7+ | [4/4]" &&
    playerProtRed.contains "protection from red" &&
    noReprShare.contains "share a color" && !noReprShare.contains "SharedCharacteristic" &&
    noReprDesig.contains "the city's blessing" && !noReprDesig.contains "PlayerDesignation" &&
    noReprPermTag.contains "Ring-bearer" && !noReprPermTag.contains "PermanentDesignationTag" &&
    noReprStep.contains "draw step" && !noReprStep.contains "Step."

-- 5. Mass-destroy `PrintOracle` rendering uses plural `"all <objects>"` for unchosen
--    zone-filtered sets (and unions/diffs of them), while keeping single-target and
--    `"your commander"` phrasing singular.
#guard
  let allCreatures : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.hasType .creature))
  }
  let allOtherCreatures : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature]))
  }
  let allNonland : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.not (.hasType .land)))
  }
  let blockingAndBlocked : Effect := {
    body := Instruction.destroy (.union #[
      .inZones .battlefield (.all #[.hasType .creature, .combatRole .blocking]),
      .inZones .battlefield (.all #[.hasType .creature, .combatRole .blocked])
    ])
  }
  let diffStep : Effect := {
    body := Instruction.destroy (.diff (.inZones .battlefield (.hasType .creature)) (.stepObjects ⟨0⟩))
  }
  let yourCommander : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.all #[.isCommander, .ownedBy .you]))
  }
  let targetCreature : Effect := {
    targets := .creature
    body := Instruction.destroy (.target 0)
  }
  let notChosenType : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype .chosenOnSource)]))
  }
  let notChosenTypeSing := toOracleStr
    (ObjectPred.all #[.hasType .creature, .not (.hasSubtype .chosenOnSource)])
    { plural := false, capitalize := false }
  let scourglassEff : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.not (.any #[.hasType .artifact, .hasType .land])))
  }
  let windsOfRathEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[
      .hasType .creature,
      .not (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) })
    ])) .graveyard .destroy { cantBeRegenerated := true }
  }
  let wrathEff : Effect := {
    body := .moveZone (.inZones .battlefield (.hasType .creature)) .graveyard .destroy
      { cantBeRegenerated := true }
  }
  let singleNoRegen : Effect := {
    targets := .creature
    body := .moveZone (.target 0) .graveyard .destroy { cantBeRegenerated := true }
  }
  let commanderNoRegen : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.isCommander, .ownedBy .you])) .graveyard .destroy
      { cantBeRegenerated := true }
  }
  let twoTargetsNoRegen : Effect := {
    targets := { slots := #[{ domain := .object .battlefield (.hasType .creature), count := .exact 2 }] }
    body := .moveZone .allTargets .graveyard .destroy { cantBeRegenerated := true }
  }
  let dealtDamageEff : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.all #[
      .hasType .creature, .not (.controlledBy .you), .history .wasDealtDamageThisTurn
    ]))
  }
  let noFateCountersEff : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.all #[
      .not (.hasType .land), .counterCount (some .fate) .eq (.const 0)
    ]))
  }
  let notEnchantedSing := toOracleStr
    (ObjectPred.all #[
      .hasType .creature,
      .not (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) })
    ])
    { plural := false, capitalize := false }
  let allWalls : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.hasSubtype (.literal .wall)))
  }
  let allEquipment : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.hasSubtype (.literal .equipment)))
  }
  let allSpacecraft : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.hasSubtype (.literal .spacecraft)))
  }
  let allOutlaws : Effect := {
    body := Instruction.destroy (.inZones .battlefield (.isKind .outlaw))
  }
  let allGoblinsOrElves : Effect := {
    body := Instruction.destroy (.inZones .battlefield
      (.any #[.hasSubtype (.literal .goblin), .hasSubtype (.literal .elf)]))
  }
  let allHumanSoldiers : Effect := {
    body := Instruction.destroy (.inZones .battlefield
      (.all #[.hasSubtype (.literal .human), .hasSubtype (.literal .soldier)]))
  }
  let allDragonCreatures : Effect := {
    body := Instruction.destroy (.inZones .battlefield
      (.all #[.hasSubtype (.literal .dragon), .hasType .creature]))
  }
  let wallSing := toOracleStr
    (ObjectPred.hasSubtype (.literal .wall))
    { plural := false, capitalize := false }
  allCreatures.toOracle { capitalize := true } == "Destroy all creatures" &&
    allCreatures.toNotation == "destroy all creatures" &&
    allOtherCreatures.toOracle { capitalize := true } == "Destroy all other creatures" &&
    allNonland.toOracle { capitalize := true } == "Destroy all nonland permanents" &&
    blockingAndBlocked.toOracle { capitalize := true } ==
      "Destroy all blocking creatures and all blocked creatures" &&
    diffStep.toOracle { capitalize := true } == "Destroy all creatures other than those cards" &&
    yourCommander.toOracle { capitalize := true } == "Destroy your commander" &&
    targetCreature.toOracle { capitalize := true } == "Destroy target creature" &&
    notChosenType.toOracle { capitalize := true } ==
      "Destroy all creatures that aren't of the chosen type" &&
    notChosenTypeSing == "creature that isn't of the chosen type" &&
    scourglassEff.toOracle { capitalize := true } ==
      "Destroy all permanents that aren't artifacts or lands" &&
    windsOfRathEff.toOracle { capitalize := true } ==
      "Destroy all creatures that aren't enchanted. They can't be regenerated" &&
    wrathEff.toOracle { capitalize := true } ==
      "Destroy all creatures. They can't be regenerated" &&
    singleNoRegen.toOracle { capitalize := true } ==
      "Destroy target creature. It can't be regenerated" &&
    commanderNoRegen.toOracle { capitalize := true } ==
      "Destroy your commander. It can't be regenerated" &&
    twoTargetsNoRegen.toOracle { capitalize := true } ==
      "Destroy two target creatures. They can't be regenerated" &&
    dealtDamageEff.toOracle { capitalize := true } ==
      "Destroy all creatures you don't control that were dealt damage this turn" &&
    noFateCountersEff.toOracle { capitalize := true } ==
      "Destroy all nonland permanents with no fate counters on them" &&
    notEnchantedSing == "creature that isn't enchanted" &&
    allWalls.toOracle { capitalize := true } == "Destroy all Walls" &&
    allEquipment.toOracle { capitalize := true } == "Destroy all Equipment" &&
    allSpacecraft.toOracle { capitalize := true } == "Destroy all Spacecraft" &&
    allOutlaws.toOracle { capitalize := true } == "Destroy all outlaws" &&
    allGoblinsOrElves.toOracle { capitalize := true } == "Destroy all Goblins or Elves" &&
    allHumanSoldiers.toOracle { capitalize := true } == "Destroy all Human Soldiers" &&
    allDragonCreatures.toOracle { capitalize := true } == "Destroy all Dragon creatures" &&
    wallSing == "Wall"

end Mtg.Engine


