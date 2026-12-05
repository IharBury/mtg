import Mtg.Engine.Tests.Builders
import Mtg.Engine.Card.ParseOracle
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Oracle parser checks

`#guard` regression tests for `parseOracleCard` and its helpers. They are kept
out of `Mtg.Engine.Card.ParseOracle` so they run the compiled parser and the
catalog does not wait for them.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open OracleNorm

/-! ### Live `OracleNorm` decoration-stripping guards (CR 207.2a, 207.2c, 207.2d, 207.4) -/

#guard dropReminderText
  "Menace (This creature can't be blocked except by two or more creatures.)" ==
  "Menace"
#guard dropReminderText
  "(This creature can't be blocked except by two or more creatures.)" == ""
#guard dropReminderText "({T}: Add {U} or {R}.)" == ""
#guard dropReminderText "Menace (outer (inner) still reminder)" == "Menace"
#guard dropReminderText
  "Kicker {1}{R} (You may pay an additional {2}{G} as you cast this spell.)" ==
  "Kicker {1}{R}"

-- CR 207.2c: every ability word is ignored, in any case, wherever it labels
-- an ability. A word that merely shares letters with an ability word is not.
#guard abilityWords.length == 66
#guard abilityWords.head? == some "adamant"
#guard abilityWords.getLast? == some "will of the council"
#guard abilityWords.all fun w =>
  stripAbilityWords s!"{w} — Draw a card." == "Draw a card."
#guard abilityWords.all fun w =>
  stripAbilityWords s!"{w.map Char.toUpper} — Draw a card." == "Draw a card."
#guard stripAbilityWords "Battlefront — Draw a card." == "Draw a card."
#guard stripAbilityWords "Federation — Draw a card." == "Draw a card."
#guard stripAbilityWords "Rulebreaker — Draw a card." == "Draw a card."
#guard stripAbilityWords "Seek out — Draw a card." == "Draw a card."
#guard stripAbilityWords "Strange new worlds — Draw a card." == "Draw a card."
#guard stripAbilityWords
    ("Council" ++ String.ofList [Char.ofNat 0x2019] ++
      "s Dilemma — Starting with you, each player votes.") ==
  "Starting with you, each player votes."
#guard stripAbilityWords "Descend 4 — {T}: Add {B}{B}." == "{T}: Add {B}{B}."
#guard stripAbilityWords "Descend 8 — {T}: Add {U}{B}." == "{T}: Add {U}{B}."
#guard stripAbilityWords "Descend — This creature gets +1/+1." ==
  "Descend — This creature gets +1/+1."
#guard stripAbilityWords
    "This Saga gains \"Landfall — Whenever a land you control enters, draw a card.\"" ==
  "This Saga gains \"Whenever a land you control enters, draw a card.\""
#guard stripAbilityWords "Ferocious — Landfall — Whenever you attack, draw a card." ==
  "Whenever you attack, draw a card."
#guard stripAbilityWords "Choose one — • Draw a card. • Create a Treasure token." ==
  "Choose one — • Draw a card. • Create a Treasure token."
#guard stripAbilityWords "You have the will of the council in hand." ==
  "You have the will of the council in hand."
#guard stripAbilityWords
    "You have the will of the council — Starting with you, each player votes." ==
  "You have the will of the council — Starting with you, each player votes."
#guard stripAbilityWords "I — Spell Mastery — Draw a card." == "I — Draw a card."
#guard stripAbilityWords "• Pack Tactics — Draw a card." == "• Draw a card."
#guard stripAbilityWords "afraid — draw a card." == "afraid — draw a card."
#guard stripAbilityWords "Boast — {1}: Draw a card." == "Boast — {1}: Draw a card."
#guard stripAbilityWords "Exhaust — {4}{G}: Draw a card." ==
  "Exhaust — {4}{G}: Draw a card."
#guard stripAbilityWords "Power-up — {4}{W}: Draw a card." ==
  "Power-up — {4}{W}: Draw a card."
#guard stripAbilityWord "Boast — {1}: Draw a card." == "{1}: Draw a card."
#guard stripAbilityWord "Power-up — {4}{W}: Draw a card." == "{4}{W}: Draw a card."
#guard stripAbilityWord "Street Justice — Exile target creature." ==
  "Exile target creature."

-- CR 207.4: the chaos symbol to the left of a chaos ability has no rules
-- meaning. Towashi is read as the ability that follows the symbol.
#guard stripChaosSymbol
    "{CHAOS} Whenever chaos ensues, distribute three +1/+1 counters among one, two, or three target creatures you control." ==
  "Whenever chaos ensues, distribute three +1/+1 counters among one, two, or three target creatures you control."
#guard stripChaosSymbol
    "{chaos} Whenever chaos ensues, distribute three +1/+1 counters among one, two, or three target creatures you control." ==
  "Whenever chaos ensues, distribute three +1/+1 counters among one, two, or three target creatures you control."
#guard stripChaosSymbol "{Chaos}Menace" == "Menace"
#guard stripChaosSymbol "{CHAOS}" == ""
#guard stripChaosSymbol "{CHAOS} {CHAOS} Whenever chaos ensues, draw a card." ==
  "Whenever chaos ensues, draw a card."
#guard stripChaosSymbol
    "This gains \"{CHAOS} Whenever chaos ensues, draw a card.\"" ==
  "This gains \"Whenever chaos ensues, draw a card.\""
#guard stripChaosSymbol "• {CHAOS} Draw a card." == "• Draw a card."
#guard stripChaosSymbol "{C} Whenever chaos ensues, draw a card." ==
  "{C} Whenever chaos ensues, draw a card."
#guard stripChaosSymbol "Whenever you roll {CHAOS}, draw a card." ==
  "Whenever you roll {CHAOS}, draw a card."
#guard stripAbilityWords (stripChaosSymbol
    "{CHAOS} Landfall — Whenever a land you control enters, draw a card.") ==
  "Whenever a land you control enters, draw a card."

#guard parseManaCost "{1}{G}" == some (ManaCost.ofGenericAndColor 1 .green)
#guard parseManaCost "{W}" == some (ManaCost.ofColor .white)
#guard parseManaCost "{G/U}" == some (ManaCost.ofHybrid .green .blue)
#guard (parseTypeLine "Legendary Creature — Dwarf Scout").toOption ==
  some (#[.legendary], #[.creature], #[.dwarf, .scout])
#guard parsePT "2/2" == some (.fixed 2, .fixed 2)
#guard parsePT "2/3" == some (.fixed 2, .fixed 3)
#guard parsePT "-1/-1" == some (.fixed (-1), .fixed (-1))
#guard parsePT "*/*" == some (.star 0, .star 0)
#guard parsePT "1/*" == some (.fixed 1, .star 0)
#guard parsePT "*/3" == some (.star 0, .fixed 3)
#guard parsePT "*/4" == some (.star 0, .fixed 4)
#guard parsePT "1+*/1+*" == some (.star 1, .star 1)
#guard parsePT "*+1/*+1" == parsePT "1+*/1+*"
#guard parsePT "1 + */1 + *" == parsePT "1+*/1+*"
#guard parsePT "*/1+*" == some (.star 0, .star 1)
#guard parsePT "2+*/2+*" == some (.star 2, .star 2)
#guard parsePT "*-1/*-1" == some (.star (-1), .star (-1))
#guard (parsePT "1+*/1+*").map (fun (p, t) => (p.undetermined, t.undetermined)) == some (1, 1)
#guard (parsePT "*/*").map (fun (p, t) => (p.undetermined, t.undetermined)) == some (0, 0)
#guard parsePT "+1/+1" == none
#guard parsePT "2*/2*" == none
#guard parsePT "1+/1" == none
#guard parsePT "*+/*+" == none
#guard parsePT "*1/*1" == none
#guard (parseOracleCard "Grizzly Bears\n{1}{G}\nCreature — Bear\n2/2").toOption.map
    (fun c => c.name == "Grizzly Bears" && c.manaCost == ManaCost.ofGenericAndColor 1 .green &&
      c.power == some (.fixed 2) && c.toughness == some (.fixed 2) &&
      c.isCreature && c.modellingError?.isNone) == some true

-- A line the engine does not recognize is rejected, and an effect that would
-- not resolve is rejected by `modellingError?`.
#guard
  match parseOracleCard "Bogus\n{R}\nInstant\nFrobnicate the widget." with
  | .error e => e.contains "unrecognized" || e.contains "unparsed" || e.contains "not fully modelled"
  | .ok _ => false
#guard
  let bogus : CardDef := {
    name := "Bogus"
    types := #[.instant]
    spellAbility := some { effect := { body := .noop } }
  }
  match bogus.modellingError? with
  | some e => e.contains "not fully modelled"
  | none => false

-- CR 208.2 / 208.2a: power and toughness may include a star. Lost Order of
-- Jarkeld is `1+*`. With no chosen player, the star is 0, so the card is 1/1.
-- `*+1` is that same printed value. A bare star is 0.
#guard (parseOracleCard "Lost Order of Jarkeld\n{3}{W}{U}\nCreature — Human Knight\n1+*/1+*\nVigilance").toOption.map
    (fun c => c.power == some (.star 1) && c.toughness == some (.star 1) &&
      c.powerValue == some 1 && c.toughnessValue == some 1 && c.ptString == "1+*/1+*" &&
      KeywordAbility.hasVigilance c.keywords && c.hasSubtype .human && c.hasSubtype .knight) == some true
#guard (parseOracleCard "Lost Order of Jarkeld\n{3}{W}{U}\nCreature — Human Knight\n*+1/*+1").toOption.map
    (fun c => c.power == some (.star 1) && c.toughness == some (.star 1) &&
      c.ptString == "1+*/1+*") == some true
#guard (parseOracleCard "Lost Order of Jarkeld\n{3}{W}{U}\nCreature — Human Knight\n1 + * / 1 + *").toOption.map
    (fun c => c.ptString == "1+*/1+*" && c.powerValue == some 1) == some true
#guard
  match parseOracleCard "Lost Order of Jarkeld\n{3}{W}{U}\nCreature — Human Knight\n1+*/1+*\nVigilance" with
  | .ok c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok d => d == c && d.power == some (.star 1) && d.toughness == some (.star 1) &&
        d.ptString == "1+*/1+*" && KeywordAbility.hasVigilance d.keywords
    | .error _ => false
  | .error _ => false
#guard (parseOracleCard "Tarmogoyf\n{1}{G}\nCreature — Lhurgoyf\n*/1+*").toOption.map
    (fun c => c.power == some (.star 0) && c.toughness == some (.star 1) &&
      c.powerValue == some 0 && c.toughnessValue == some 1 && c.ptString == "*/1+*") == some true
#guard (parseOracleCard "Angry Mob\n{2}{W}{W}\nCreature — Human\n2+*/2+*").toOption.map
    (fun c => c.power == some (.star 2) && c.toughness == some (.star 2) &&
      c.powerValue == some 2 && c.ptString == "2+*/2+*") == some true
#guard (parseOracleCard "Maro\n{2}{G}{G}\nCreature — Elemental\n*/*").toOption.map
    (fun c => c.power == some (.star 0) && c.toughness == some (.star 0) &&
      c.powerValue == some 0 && c.toughnessValue == some 0 && c.ptString == "*/*") == some true
#guard (parseOracleCard "Namor the Sub-Mariner\n{1}{U}{U}\nLegendary Creature — Mutant Merfolk Villain\n*/4\nFlying").toOption.map
    (fun c => c.power == some (.star 0) && c.toughness == some (.fixed 4) &&
      c.ptString == "*/4" && KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Mountain\nBasic Land — Mountain\n({T}: Add {R}.)").toOption.map
    (fun c => c.isLand && c.hasSupertype .basic && c.hasSubtype .mountain &&
      c.activatedAbilities.isEmpty) == some true
#guard (parseOracleCard "Shock\n{R}\nInstant\nShock deals 5 damage to any target.").toOption.bind
    (·.spellEffect) == some (Effect.dealDamage 5)
#guard (parseOracleCard
    "Quiet\n{U}\nInstant\nCounter target spell. If that spell's mana value was 4 or less, recruit.").toOption.bind
    (·.spellEffect) == some (Effect.counterThenRecruitIfMvAtMost 4)
#guard (parseOracleCard "Insight\n{U}\nSorcery\nDraw seven cards.").toOption.bind
    (·.spellEffect) == some (Effect.draw 7)
#guard (parseOracleCard
    "Hour of Defeat\n{3}{B}\nInstant\nDestroy target creature. Surveil 1.").toOption.bind
    (·.spellEffect) == some Effect.destroyCreatureSurveil
#guard (parseOracleCard
    ("Depower\n{2}{U}\nInstant\nThis spell costs {2} less to cast if it targets an attacking creature.\n" ++
      "Target creature gets -4/-0 until end of turn.\nDraw a card.")).toOption.bind
    (fun c => c.spellEffect.map (·.body)) ==
    some (.seq #[Instruction.pumpFixed (.target 0) (-4) 0, Instruction.drawFixed 1])
#guard (parseOracleCard "Wander\n{G}\nInstant\nForestcycling {2}").toOption.map
    (fun c =>
      c.keywords == #[.cycling (some (.hasSubtype (.literal .forest))) (CostSpec.ofMana (ManaCost.ofGeneric 2))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.typecyclingAbility "Forest" (ManaCost.ofGeneric 2))) == some true
#guard (parseOracleCard "Sword\n{2}\nArtifact — Equipment\nEquip {5}").toOption.map
    (fun c =>
      c.keywords == #[.equip (.all #[.hasType .creature, .controlledBy .you]) (CostSpec.ofMana (ManaCost.ofGeneric 5))] &&
      c.allActivatedAbilities[0]? == some (Catalog.equipAbility (ManaCost.ofGeneric 5))) == some true
#guard (parseOracleCard "Warren Chief\n{1}{R}\nCreature — Goblin\n2/2\nOther Goblin creatures you control get +2/+2.").toOption.bind
    (fun c => c.staticAbilities[0]?) == some (.otherCreaturesGet #[.goblin] 2 2)
#guard (parseOracleCard "Test Saga\n{2}{R}\nEnchantment — Saga\nI — Draw seven cards.").toOption.bind
    (fun c => (c.sagaChapters[0]?).map (·.effect.body)) ==
    some (Instruction.drawFixed 7)

#guard CardType.all.all fun t =>
  (parseTypeLine t.englishName).toOption == some (#[], #[t], #[])
#guard (parseTypeLine "Artifact Creature — Golem").toOption ==
  some (#[], #[.artifact, .creature], #[.golem])
#guard (parseTypeLine "Kindred Enchantment — Faerie").toOption ==
  some (#[], #[.kindred, .enchantment], #[.faerie])
#guard (parseTypeLine "kindred instant — goblin").toOption ==
  some (#[], #[.kindred, .instant], #[.goblin])
#guard (parseTypeLine "Legendary Planeswalker — Jace").toOption ==
  some (#[.legendary], #[.planeswalker], #[.jace])
#guard (parseTypeLine "Battle — Siege").toOption ==
  some (#[], #[.battle], #[.siege])
#guard (parseTypeLine "Dungeon — Undercity").toOption ==
  some (#[], #[.dungeon], #[.undercity])
#guard Supertype.all.all fun s =>
  (parseTypeLine s!"{s} Creature").toOption == some (#[s], #[.creature], #[])
#guard Supertype.all.all fun s =>
  (parseTypeLine (s.englishName.map Char.toUpper ++ " Land")).toOption ==
    some (#[s], #[.land], #[])
#guard (parseTypeLine "Basic Snow Land — Island").toOption ==
  some (#[.basic, .snow], #[.land], #[.island])
#guard (parseTypeLine "LEGENDARY snow Creature — Elemental").toOption ==
  some (#[.legendary, .snow], #[.creature], #[.elemental])
#guard (parseTypeLine "World Enchantment — Aura").toOption ==
  some (#[.world], #[.enchantment], #[.aura])
#guard (parseTypeLine "Legendary Sorcery").toOption ==
  some (#[.legendary], #[.sorcery], #[])
#guard (parseTypeLine "Legendary Instant").toOption ==
  some (#[.legendary], #[.instant], #[])
#guard (parseTypeLine "Ongoing Scheme").toOption ==
  some (#[.ongoing], #[.scheme], #[])
#guard (parseTypeLine "Plane — Bolas's Meditation Realm").toOption ==
  some (#[], #[.plane], #[.bolassMeditationRealm])
#guard (parseTypeLine "Phenomenon").toOption == some (#[], #[.phenomenon], #[])
#guard (parseTypeLine "Conspiracy").toOption == some (#[], #[.conspiracy], #[])
#guard (parseTypeLine "Vanguard").toOption == some (#[], #[.vanguard], #[])

#guard (parseOracleCard "Jace\n{2}{U}{U}\nLegendary Planeswalker — Jace\n3").toOption.map
    (fun c => c.isPlaneswalker && c.hasSubtype .jace && c.loyalty == some 3) == some true

-- CR 209.1: the loyalty number is the corner number, labeled or bare, and it
-- may follow the rules text. It is that planeswalker's loyalty off the
-- battlefield. CR 209.2 / 107.7: `[+N]`, `[-N]`, `[0]`, `[+X]`, and `[-X]`
-- (with or without brackets) are loyalty abilities.
#guard parseLoyaltyAbilityLine "+2: Draw a card." == some (.plus 2, "Draw a card.")
#guard parseLoyaltyAbilityLine "[+1]: Draw a card." == some (.plus 1, "Draw a card.")
#guard parseLoyaltyAbilityLine "−1: Scry 2." == some (.minus 1, "Scry 2.")
#guard parseLoyaltyAbilityLine "–2: Draw a card." == some (.minus 2, "Draw a card.")
#guard parseLoyaltyAbilityLine "[-X]: Draw a card." == some (.minusX, "Draw a card.")
#guard parseLoyaltyAbilityLine "[+X]: Scry 1." == some (.plusX, "Scry 1.")
#guard parseLoyaltyAbilityLine "0: Draw two cards." == some (.zero, "Draw two cards.")
#guard parseLoyaltyAbilityLine "[0]: Draw a card." == some (.zero, "Draw a card.")
#guard parseLoyaltyAbilityLine "+1/+1" == none
#guard parseLoyaltyAbilityLine "Draw a card." == none
#guard (LoyaltySymbol.plus 2).counters == some 2
#guard (LoyaltySymbol.minus 1).counters == some (-1)
#guard LoyaltySymbol.zero.counters == some 0
#guard LoyaltySymbol.plusX.counters == none
#guard LoyaltySymbol.minusX.counters == none
#guard (LoyaltySymbol.minus 3).toNotation == "[-3]"
#guard (LoyaltySymbol.zero).toNotation == "[0]"
#guard (parseOracleCard "Jace\n{2}{U}{U}\nLegendary Planeswalker — Jace\nloyalty: 2").toOption.map
    (·.loyalty) == some (some 2)
#guard (parseOracleCard "Jace\n{2}{U}{U}\nLegendary Planeswalker — Jace\n+1: Draw a card.\nLoyalty: 5").toOption.map
    (fun c => c.loyalty == some 5 && c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.isLoyaltyAbility &&
      c.activatedAbilities[0]!.cost.loyalty == some (.plus 1) &&
      c.activatedAbilities[0]!.effect == Effect.draw 1) == some true
#guard
  match parseOracleCard "Jace\n{2}{U}{U}\nLegendary Planeswalker — Jace\n+2: Draw a card.\n−1: Scry 2.\n0: Draw two cards.\n[+X]: Scry 1.\n[-X]: Draw a card.\n3" with
  | .ok c =>
    c.loyalty == some 3 &&
    c.activatedAbilities.map (fun ab => ab.cost.loyalty) ==
      #[some (.plus 2), some (.minus 1), some .zero, some .plusX, some .minusX] &&
    c.activatedAbilities[0]!.effect == Effect.draw 1 &&
    c.activatedAbilities[1]!.effect == Effect.scry 2 &&
    c.activatedAbilities[2]!.effect == Effect.draw 2 &&
    c.activatedAbilities[3]!.effect == Effect.scry 1 &&
    c.activatedAbilities[4]!.effect == Effect.draw 1 &&
    match parseOracleCard (renderFullOracle c) with
    | .ok d => d.loyalty == c.loyalty && d.activatedAbilities == c.activatedAbilities
    | .error _ => false
  | .error _ => false
#guard
  match parseOracleCard "Jace\n{U}\nLegendary Planeswalker — Jace\n3\nLoyalty: 4" with
  | .error e => e == "Jace has more than one loyalty number"
  | .ok _ => false
#guard
  match parseOracleCard "Jace\n{U}\nLegendary Planeswalker — Jace\n3\n+1: Draw a card.\n4" with
  | .error e => e == "Jace has more than one loyalty number"
  | .ok _ => false
#guard (parseOracleCard "Jace\n{U}\nLegendary Planeswalker — Jace\n+1: Draw a card.\nLoyalty: 6\n0: Scry 1.").toOption.map
    (fun c => c.loyalty == some 6 &&
      c.activatedAbilities.map (fun ab => ab.cost.loyalty) ==
        #[some (.plus 1), some .zero]) == some true
#guard
  match parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nLoyalty: 3" with
  | .ok _ => false
  | .error _ => true
#guard (parseOracleCard "Relic\n{1}\nArtifact\n+1: Draw a card.").toOption.map
    (fun c => c.loyalty.isNone && c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.isLoyaltyAbility &&
      c.activatedAbilities[0]!.cost.loyalty == some (.plus 1) &&
      c.activatedAbilities[0]!.effect == Effect.draw 1) == some true
#guard (parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\nDefense: 4").toOption.map
    (fun c => c.isBattle && c.hasSubtype .siege && c.defense == some 4 &&
      c.loyalty.isNone) == some true

-- CR 210.1: the defense number is the corner number, labeled or bare, and it
-- may follow the rules text. It is that battle's defense off the battlefield,
-- and the battle enters with that many defense counters.
#guard (parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\n4").toOption.map
    (fun c => c.isBattle && c.defense == some 4) == some true
#guard (parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\ndefense: 4").toOption.map
    (·.defense) == some (some 4)
#guard (parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\nFlying\nDefense: 4").toOption.map
    (fun c => c.defense == some 4 && KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\n4\nFlying").toOption.map
    (fun c => c.defense == some 4 && KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\nFlying\n4").toOption.map
    (·.defense) == some (some 4)
#guard
  match parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\nFlying\n4" with
  | .ok c =>
    c.defense == some 4 && KeywordAbility.hasFlying c.keywords &&
    match parseOracleCard (renderFullOracle c) with
    | .ok d => d.defense == c.defense && KeywordAbility.hasFlying d.keywords
    | .error _ => false
  | .error _ => false
#guard
  match parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\n4\nDefense: 5" with
  | .error e => e == "Invasion of Zendikar has more than one defense number"
  | .ok _ => false
#guard
  match parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\n4\nFlying\n5" with
  | .error e => e == "Invasion of Zendikar has more than one defense number"
  | .ok _ => false
#guard
  match parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\nDefense: 4\nDefense: 5" with
  | .error e => e == "Invasion of Zendikar has more than one defense number"
  | .ok _ => false
#guard
  match parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nDefense: 3" with
  | .ok _ => false
  | .error _ => true
#guard
  match parseOracleCard "Relic\n{1}\nArtifact\n4" with
  | .ok _ => false
  | .error _ => true
#guard
  match parseOracleCard "Invasion of Zendikar\n{2}{G}\nBattle — Siege\nFlying\n4\n//\nAwakened Skyclave\nCreature — Elemental\n4/4" with
  | .ok c =>
    c.defense == some 4 && KeywordAbility.hasFlying c.keywords &&
    match c.otherFace with
    | some back => back.isCreature && back.power == some (.fixed 4) && back.toughness == some (.fixed 4) &&
        back.defense.isNone && back.loyalty.isNone
    | none => false
  | .error _ => false
#guard (parseOracleCard "Urza\nVanguard\nHand +1, Life +10").toOption.map
    (fun c => c.hasType .vanguard && c.isVanguard && c.handModifier == some 1 &&
      c.lifeModifier == some 10) == some true

-- CR 211.1 / 212.1: the hand modifier is the lower-left corner and the life
-- modifier is the lower-right corner. Each is `+N`, `-N`, or `0`. Labels and
-- a bare pair may sit before the rules text or after it.
#guard parseModifier "0" == some 0
#guard parseModifier "+0" == some 0
#guard parseModifier "-0" == some 0
#guard parseModifier "−0" == some 0
#guard parseModifier "+2" == some 2
#guard parseModifier "-3" == some (-3)
#guard parseModifier "−4" == some (-4)
#guard parseModifier "–5" == some (-5)
#guard parseModifier "+ 6" == some 6
#guard parseModifier "2" == none
#guard parseModifier "+" == none
#guard parseModifier "1+*" == none
#guard parseHandLifeLine "Hand +1, Life +10" == some (1, 10)
#guard parseHandLifeLine "Life -2, Hand modifier: +1" == some (1, -2)
#guard parseHandLifeLine "hand: +0, life: 0" == some (0, 0)
#guard parseBareModifierPair "+1 -2" == some (1, -2)
#guard parseBareModifierPair "+1, 0" == some (1, 0)
#guard parseBareModifierPair "Hand +1, Life +10" == none
#guard (parseOracleCard "Urza\nVanguard\nHand: +1\nLife: -2").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2)) == some true
#guard (parseOracleCard "Urza\nVanguard\nhand modifier: +1\nlife modifier: −2").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2)) == some true
#guard (parseOracleCard "Urza\nVanguard\nLife +10, Hand +1").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some 10) == some true
#guard (parseOracleCard "Urza\nVanguard\n+1\n+10").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some 10 &&
      c.loyalty.isNone && c.defense.isNone) == some true
#guard (parseOracleCard "Urza\nVanguard\n+1 -2").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2)) == some true
#guard (parseOracleCard "Urza\nVanguard\n0\n0").toOption.map
    (fun c => c.handModifier == some 0 && c.lifeModifier == some 0) == some true
#guard (parseOracleCard "Urza\nVanguard\nFlying\n+1\n-2").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2) &&
      KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Urza\nVanguard\n+1\n-2\nFlying").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2) &&
      KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Urza\nVanguard\nFlying\nHand: +1\nLife: 0").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some 0 &&
      KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Urza\nVanguard\n+1\nFlying\n-2").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2) &&
      KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Urza\nVanguard\nHand: +1\nFlying\n-2").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some (-2) &&
      KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Urza\nVanguard\n+1\nFlying\nLife: +10").toOption.map
    (fun c => c.handModifier == some 1 && c.lifeModifier == some 10 &&
      KeywordAbility.hasFlying c.keywords) == some true
#guard (parseOracleCard "Urza\nVanguard\n+1: Draw a card.\n+2\n-3").toOption.map
    (fun c => c.handModifier == some 2 && c.lifeModifier == some (-3) &&
      c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.cost.loyalty == some (.plus 1) &&
      c.activatedAbilities[0]!.effect == Effect.draw 1) == some true
#guard (parseOracleCard "Urza\nVanguard\nFlying").toOption.map
    (fun c => c.handModifier.isNone && c.lifeModifier.isNone && KeywordAbility.hasFlying c.keywords) ==
    some true
#guard
  match parseOracleCard "Urza\nVanguard\nFlying\n+1\n-2" with
  | .ok c =>
    c.handModifier == some 1 && c.lifeModifier == some (-2) && KeywordAbility.hasFlying c.keywords &&
    match parseOracleCard (renderFullOracle c) with
    | .ok d => d.handModifier == c.handModifier && d.lifeModifier == c.lifeModifier &&
        KeywordAbility.hasFlying d.keywords && d.isVanguard
    | .error _ => false
  | .error _ => false
#guard
  match parseOracleCard "Urza\nVanguard\nHand: +1\nHand: +2" with
  | .error e => e == "Urza has more than one hand modifier"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\nHand +1, Life +10\nLife: +3" with
  | .error e => e == "Urza has more than one life modifier"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\n+1\n+10\nHand: +2" with
  | .error e => e == "Urza has more than one hand modifier"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\n+1\n+2\nFlying\n+3\n+4" with
  | .error e => e == "Urza has more than one hand modifier"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\n+1\n+2\n+3" with
  | .error e => e == "Urza has more than one hand modifier"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\n+1" with
  | .error e => e == "Urza has only one of its hand and life modifiers"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\nFlying\n-2" with
  | .error e => e == "Urza has only one of its hand and life modifiers"
  | .ok _ => false
#guard
  match parseOracleCard "Urza\nVanguard\nHand 2\nLife +1" with
  | .error e => e == "unrecognized Oracle line on Urza: Hand 2"
  | .ok _ => false
#guard
  match parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nHand +1, Life +10" with
  | .ok _ => false
  | .error _ => true
#guard
  match parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nHand: +1" with
  | .ok _ => false
  | .error _ => true
#guard
  match parseOracleCard "Relic\n{1}\nArtifact\n+1\n+10" with
  | .ok _ => false
  | .error _ => true
#guard (parseOracleCard "Undercity\nDungeon — Undercity").toOption.map
    (fun c => c.hasType .dungeon && c.hasSubtype .undercity) == some true
#guard (parseOracleCard "Tazeem\nPlane — Zendikar").toOption.map
    (fun c => c.hasType .plane && c.subtypes == #[.zendikar]) == some true
#guard (parseOracleCard "Interplanar Tunnel\nPhenomenon").toOption.map
    (fun c => c.hasType .phenomenon && c.subtypes.isEmpty) == some true
#guard (parseOracleCard "All in Good Time\nOngoing Scheme").toOption.map
    (fun c => c.hasType .scheme && c.hasSupertype .ongoing) == some true
#guard (parseOracleCard "Snow-Covered Island\nBasic Snow Land — Island\n({T}: Add {U}.)").toOption.map
    (fun c => c.isLand && c.hasSupertype .basic && c.hasSupertype .snow &&
      c.hasSubtype .island && c.activatedAbilities.isEmpty &&
      c.typeLine == "Basic Snow Land — Island") == some true
#guard (parseOracleCard "Glacier\n{1}{U}\nSnow Creature — Elemental\n1/1").toOption.map
    (fun c => c.hasSupertype .snow && c.hasSubtype .elemental &&
      c.power == some (.fixed 1) && c.toughness == some (.fixed 1)) == some true
#guard (parseOracleCard "The Abyss\nWorld Enchantment").toOption.map
    (fun c => c.hasSupertype .world && c.isEnchantment && c.subtypes.isEmpty) == some true
#guard (parseOracleCard "Urza's Ruinous Blast\n{4}{W}{W}\nLegendary Sorcery").toOption.map
    (fun c => c.hasSupertype .legendary && c.isSorcery && !c.isCreature) == some true
#guard (parseOracleCard "Advantageous Proclamation\nConspiracy").toOption.map
    (fun c => c.hasType .conspiracy) == some true
#guard (parseOracleCard "Bitterblossom\n{1}{B}\nKindred Enchantment — Faerie").toOption.map
    (fun c => c.hasType .kindred && c.isEnchantment && c.hasSubtype .faerie) == some true

#guard CardType.all.all fun t =>
  match parseOracleCard s!"Relic\n\{1}\nArtifact\n{t} spells you cast cost \{{3}} less to cast." with
  | .ok c => c.staticAbilities[0]? == some (.typeSpellsCostLess t 3)
  | .error _ => false
#guard Supertype.all.all fun s =>
  match parseOracleCard s!"Relic\n\{1}\nArtifact\n{s} spells you cast cost \{{2}} less to cast." with
  | .ok c => c.staticAbilities[0]? == some (.supertypeSpellsCostLess s 2)
  | .error _ => false
#guard Supertype.all.all fun s =>
  match parseOracleCard s!"Surge\n\{R}\nSorcery\n{s} spells you cast this turn cost \{{3}} less to cast." with
  | .ok c => c.spellEffect.map (·.body) ==
      some (.installEffect (.applyRule .untilEndOfTurn
        (.costMod (.spells .you (.hasSupertype s)) (.reduceGeneric (.const 3)))))
  | .error _ => false
#guard (parseOracleCard "Walk\n{G}\nInstant\nSnowcycling {2}").toOption.map
    (fun c =>
      c.keywords == #[.cycling (some (.hasSupertype .snow)) (CostSpec.ofMana (ManaCost.ofGeneric 2))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.typecyclingAbility "Snow" (ManaCost.ofGeneric 2))) == some true
#guard (parseOracleCard "Walk\n{G}\nInstant\nBasic landcycling {2}").toOption.map
    (fun c =>
      c.keywords == #[.cycling (some (.all #[.hasSupertype .basic, .hasType .land])) (CostSpec.ofMana (ManaCost.ofGeneric 2))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.typecyclingAbility "Basic land" (ManaCost.ofGeneric 2))) == some true
#guard (parseOracleCard "Helm\n{1}\nArtifact\nVillain spells you cast cost {1} less to cast.").toOption.bind
    (fun c => c.staticAbilities[0]?) == some (.subtypeSpellsCostLess .villain 1)
#guard (parseOracleCard "Surge\n{R}\nSorcery\nPlaneswalker spells you cast this turn cost {2} less to cast.").toOption.bind
    (fun c => c.spellEffect.map (·.body)) ==
    some (.installEffect (.applyRule .untilEndOfTurn
      (.costMod (.spells .you (.hasType .planeswalker)) (.reduceGeneric (.const 2)))))

#guard artifactTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Artifact — {s}").toOption == some (#[], #[.artifact], #[sub])
  | none => false
#guard enchantmentTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Enchantment — {s}").toOption == some (#[], #[.enchantment], #[sub])
  | none => false
#guard landTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Land — {s}").toOption == some (#[], #[.land], #[sub])
  | none => false
#guard planeswalkerTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Planeswalker — {s}").toOption == some (#[], #[.planeswalker], #[sub])
  | none => false
#guard spellTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Instant — {s}").toOption == some (#[], #[.instant], #[sub])
  | none => false
#guard creatureTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Creature — {s}").toOption == some (#[], #[.creature], #[sub])
  | none => false
#guard planarTypes.all fun s =>
  match CardSubtype.ofName? s with
  | some sub => (parseTypeLine s!"Plane — {s}").toOption == some (#[], #[.plane], #[sub])
  | none => false
#guard (parseTypeLine "Dungeon — Undercity").toOption ==
  some (#[], #[.dungeon], #[.undercity])
#guard (parseTypeLine "Battle — Siege").toOption ==
  some (#[], #[.battle], #[.siege])
#guard (parseTypeLine "Creature — Human Time Lord").toOption ==
  some (#[], #[.creature], #[.human, .timeLord])
#guard (parseTypeLine "Kindred Instant — Time Lord").toOption ==
  some (#[], #[.kindred, .instant], #[.timeLord])
#guard (parseTypeLine "Land — Urza’s Mine").toOption ==
  some (#[], #[.land], #[.urzas, .mine])

#guard (parseOracleCard "Romana\n{2}{U}\nCreature — Time Lord\n1/1\nOther Time Lord creatures you control get +1/+1.").toOption.bind
    (fun c => c.subtypes == #[.timeLord] &&
      c.staticAbilities[0]? == some (.otherCreaturesGet #[.timeLord] 1 1)) == some true
#guard (parseOracleCard "Pack\n{1}{G}\nCreature — Mouse\n1/1\nOther Mice and Time Lords you control have trample.").toOption.bind
    (fun c => c.staticAbilities[0]?) ==
    some (.otherCreaturesHaveTrample #[.mouse, .timeLord])
#guard (parseOracleCard "Worker\n{3}\nArtifact Creature — Assembly-Worker\n2/2\nAssembly-Workercycling {4}").toOption.map
    (fun c => c.subtypes == #[.assemblyWorker] &&
      c.keywords == #[.cycling (some (.hasSubtype (.literal .assemblyWorker))) (CostSpec.ofMana (ManaCost.ofGeneric 4))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.typecyclingAbility "Assembly-Worker" (ManaCost.ofGeneric 4))) == some true
#guard (parseOracleCard "Doctor\n{U}\nCreature — Time Lord Doctor\n1/1\nTime Lordcycling {2}").toOption.map
    (fun c => c.subtypes == #[.timeLord, .doctor] &&
      c.keywords == #[.cycling (some (.hasSubtype (.literal .timeLord))) (CostSpec.ofMana (ManaCost.ofGeneric 2))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.typecyclingAbility "Time Lord" (ManaCost.ofGeneric 2))) == some true
#guard (parseOracleCard "Helm\n{1}\nArtifact\nC'tan spells you cast cost {1} less to cast.").toOption.bind
    (fun c => c.staticAbilities[0]?) == some (.subtypeSpellsCostLess .ctan 1)
#guard (parseOracleCard "Walk\n{G}\nSorcery\nSearch your library for a Power-Plant card, reveal it, put it into your hand, then shuffle.").toOption.bind
    (fun c => c.spellEffect) == some (Effect.searchLandTypeToHand "Power-Plant")
#guard (parseOracleCard "Walk\n{G}\nSorcery\nSearch your library for a Bolas's Meditation Realm card, reveal it, put it into your hand, then shuffle.").toOption.bind
    (fun c => c.spellEffect) == some (Effect.searchLandTypeToHand "Bolas's Meditation Realm")
#guard (parseOracleCard "Saga\n{2}\nEnchantment — Saga\nI — This Saga deals 3 damage to each non-Time Lord creature and each opponent.").toOption.bind
    (fun c => (c.sagaChapters[0]?).map (·.effect.body)) ==
    some (Effect.chapterDealDamageToEachNonSubtypeAndOpponents 3 "Time Lord").body

-- CR 207.2c: ability words are not rules text. The ability parses as if the
-- word were absent, including multi-word words and words inside a quote.
#guard abilityWords.all fun w =>
  (parseOracleCard s!"Walk\n\{G}\nSorcery\n{w} — Draw seven cards.").toOption.bind
      (·.spellEffect) ==
    (parseOracleCard "Walk\n{G}\nSorcery\nDraw seven cards.").toOption.bind
      (·.spellEffect)
#guard (parseOracleCard "Cloud\n{4}{B}\nSorcery\nSpell Mastery — This spell costs {3} less to cast if a creature died this turn.").toOption.map
    (fun c => c.staticAbilities.contains (.costReductionIfCreatureDied 3)) == some true
#guard (parseOracleCard "Cloud\n{4}{B}\nSorcery\nThis spell costs {3} less to cast if a creature died this turn.").toOption.map
    (fun c => c.staticAbilities.contains (.costReductionIfCreatureDied 3)) == some true
#guard (parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nWill of the Council — Menace").toOption.map
    (fun c => KeywordAbility.hasMenace c.keywords) == some true
#guard (parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nFathomless Descent — Flying (This creature can't be blocked except by creatures with flying or reach.)").toOption.map
    (fun c => KeywordAbility.hasFlying c.keywords && !KeywordAbility.hasReach c.keywords && c.staticAbilities.isEmpty) ==
    some true
#guard (parseOracleCard "Tale\n{2}\nEnchantment — Saga\nI — Spell Mastery — Draw seven cards.").toOption.map
    (fun c =>
      c.sagaChapters.size == 1 &&
        (c.sagaChapters[0]?).any (fun ch => ch.chapterNumbers? == some #[1] && ch.effect.body == Instruction.drawFixed 7)) == some true
#guard (parseOracleCard "Tale\n{2}\nEnchantment — Saga\nII — This Saga gains \"Landfall — Whenever a land you control enters, create a 1/1 green Elf creature token.\"").toOption.bind
    (fun c => (c.sagaChapters[0]?).map (·.effect.body)) ==
    some Effect.chapterGainLandfallCreateElf.body
#guard (parseOracleCard "Tale\n{2}\nEnchantment — Saga\nII — Council's Dilemma — This Saga gains \"Whenever a land you control enters, create a 1/1 green Elf creature token.\"").toOption.bind
    (fun c => (c.sagaChapters[0]?).map (·.effect.body)) ==
    some Effect.chapterGainLandfallCreateElf.body

-- CR 207.4: the chaos symbol is not rules text. Towashi's chaos ability is the
-- text after the symbol, and a `{CHAOS}` that names a planar-die face stays.
private def towashiChaosAbility : String :=
  "Whenever chaos ensues, distribute three +1/+1 counters among one, two, or three target creatures you control."

#guard
  match parseOracleCard s!"Towashi\nPlane — Kamigawa\nMenace\n\{CHAOS} {towashiChaosAbility}",
        parseOracleCard s!"Towashi\nPlane — Kamigawa\nMenace\n{towashiChaosAbility}" with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false
#guard (parseOracleCard "Towashi\nPlane — Kamigawa\n{CHAOS} Menace").toOption.map
    (fun c => c.hasType .plane && c.subtypes == #[.kamigawa] && KeywordAbility.hasMenace c.keywords) ==
    some true
#guard (parseOracleCard "Towashi\nPlane — Kamigawa\n{chaos}\nMenace").toOption.map
    (fun c => KeywordAbility.hasMenace c.keywords) == some true
#guard (parseOracleCard "Towashi\nPlane — Kamigawa\n{CHAOS} Draw seven cards.").toOption.bind
    (·.spellEffect) ==
  (parseOracleCard "Towashi\nPlane — Kamigawa\nDraw seven cards.").toOption.bind
    (·.spellEffect)
#guard
  match parseOracleCard "Roll\nInstant\nWhenever you roll {CHAOS}, draw a card." with
  | .error e => e == "unrecognized Oracle line on Roll: Whenever you roll {CHAOS}, draw a card."
  | .ok _ => false
#guard (parseOracleCard "Tale\n{2}\nEnchantment — Saga\nII — This Saga gains \"{CHAOS} Landfall — Whenever a land you control enters, create a 1/1 green Elf creature token.\"").toOption.bind
    (fun c => (c.sagaChapters[0]?).map (·.effect.body)) ==
    some Effect.chapterGainLandfallCreateElf.body

-- CR 207.2a: reminder text is not rules text, on the ability's line or its own line.
#guard (parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nMenace (This creature can't be blocked except by two or more creatures.)").toOption.map
    (fun c => KeywordAbility.hasMenace c.keywords && c.staticAbilities.isEmpty && !c.staticAbilities.contains .cantBeBlocked) ==
    some true
#guard (parseOracleCard "Bear\n{1}{G}\nCreature — Bear\n2/2\nMenace\n(This creature can't be blocked except by two or more creatures.)").toOption.map
    (fun c => KeywordAbility.hasMenace c.keywords && c.staticAbilities.isEmpty && c.triggeredAbilities.isEmpty) ==
    some true
#guard (parseOracleCard "Mage\n{U}\nCreature — Human Wizard\n1/1\nProwess\n(Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)").toOption.map
    (fun c => KeywordAbility.hasProwess c.keywords && c.triggeredAbilities.isEmpty && c.staticAbilities.isEmpty) ==
    some true
#guard (parseOracleCard "Elf\n{G}\nCreature — Elf Druid\n1/1\n({T}: Add {G}.)").toOption.map
    (fun c => c.activatedAbilities.isEmpty) ==
    some true
#guard (parseOracleCard "Elf\n{G}\nCreature — Elf Druid\n1/1\n{T}: Add {G}.").toOption.map
    (fun c => c.manaAbilities == #[.colored .green] && c.activatedAbilities.size == 1) == some true
#guard (parseOracleCard "Steam\nLand — Island Mountain\n({T}: Add {U} or {R}.)").toOption.map
    (fun c => c.activatedAbilities.isEmpty &&
      c.basicLandMana == #[.blue, .red]) == some true
#guard (parseOracleCard "Kick\n{1}{R}\nSorcery\nKicker {1}{R} (You may pay an additional {2}{G} as you cast this spell.)").toOption.map
    (fun c => c.kicker == some (ManaCost.ofGenericAndColor 1 .red)) == some true
#guard (parseOracleCard "Tale\n{2}\nEnchantment — Saga\n(As this Saga enters and after your draw step, add a lore counter. Sacrifice after I.)\nI — Draw seven cards.\nII — Draw seven cards.\nIII — Draw seven cards.").toOption.map
    (fun c =>
      c.sagaChapters.size == 3 && c.finalChapterNumber == 3 &&
        (c.triggeredAbilities.filter (!·.isSagaChapter)).isEmpty) == some true

-- CR 702.14: `keywordLineAbilities` delegates to `Parser.parseKeywordLine`, so
-- nonbasic, legendary, and snow landwalk parse and round-trip identically on the
-- catalog path, while non-land `*walk` stems are rejected.
#guard ["Nonbasic landwalk", "Legendary landwalk", "Snow landwalk", "Flying, legendary landwalk"].all fun line =>
  match parseOracleCard s!"Walker\n\{2}\{G}\nCreature — Elf\n2/2\n{line}" with
  | .ok c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok d => d.keywords == c.keywords && Parser.parseKeywordLine line == some c.keywords
    | .error _ => false
  | .error _ => false
#guard
  match parseOracleCard "Walker\n{2}{U}\nCreature — Wizard\n2/2\nWizardwalk" with
  | .error _ => true
  | .ok _ => false

-- Phase 5: Compositional `parseManaSpec` / `parseManaProductionSpec` /
-- `parseManaAbilityLine` and unified `ActivatedAbility` Oracle round-trips
-- (CR 106.6 / 106.7 / 201.5c / 305.6 / 602 / 605.1a).
private def roundTripsOracleCard (raw : String) : Bool :=
  match parseOracleCard raw with
  | .ok c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok d => d == c
    | .error _ => false
  | .error _ => false

#guard [
  "Llanowar Elves\n{G}\nCreature — Elf Druid\n1/1\n{T}: Add {G}.",
  "Birds of Paradise\n{G}\nCreature — Bird\n0/1\nFlying\n{T}: Add one mana of any color.",
  "Delighted Halfling\n{G}\nCreature — Halfling Citizen\n1/2\n{T}: Add {C}.\n{T}: Add one mana of any color. Spend this mana only to cast a legendary spell, and that spell can't be countered.",
  "Reflecting Pool\nLand\n{T}: Add one mana of any type that a land you control could produce.",
  "Exotic Orchard\nLand\n{T}: Add one mana of any color that a land an opponent controls could produce.",
  "Command Tower\nLand\n{T}: Add one mana of any color in your commander's color identity.",
  "Mox Amber\n{0}\nLegendary Artifact\n{T}: Add one mana of any color among legendary creatures and planeswalkers you control.",
  "Fetid Heath\nLand\n{T}: Add {C}.\n{W/B}, {T}: Add {W}{W}, {W}{B}, or {B}{B}.",
  "Battlefield Forge\nLand\n{T}: Add {C}.\n{T}: Add {R} or {W}. Battlefield Forge deals 1 damage to you.",
  "Sol Ring\n{1}\nArtifact\n{T}: Add {C}{C}.",
  "Elvish Archdruid\n{1}{G}{G}\nCreature — Elf Druid\n2/2\nOther Elf creatures you control get +1/+1.\n{T}: Add {G} for each Elf you control.",
  "Doc Samson, Super Psychiatrist\n{2}{G}\nLegendary Creature — Human Scientist\n2/4\n{T}: Add X mana of any one color, where X is Doc Samson's power.",
  -- Novel compositional cards never printed in the catalog:
  "Hall of Velocity\nLand\n{T}: Add {G}. If that mana is spent on a creature spell, it gains haste.",
  "Anvil of Growth\nLand\n{T}: Add {C}. If that mana is spent on a creature spell, that creature enters with two additional +1/+1 counters on it.",
  "Twice-Clock Conduit\n{2}\nArtifact\n{T}: Add {U}. Activate no more than two times each turn.",
  "Exhausted Sprout\n{G}\nCreature — Plant\n0/2\nExhaust — {T}: Add {G}{G}."
].all roundTripsOracleCard

-- Verify AST structure of novel Phase 5 cards parsed via `parseOracleCard`.
#guard
  match parseOracleCard "Hall of Velocity\nLand\n{T}: Add {G}. If that mana is spent on a creature spell, it gains haste." with
  | .ok c =>
    c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.isManaAbility &&
      (c.activatedAbilities[0]!.manaProduction?.map (·.riders)) == some #[.gainsHaste]
  | .error _ => false
#guard
  match parseOracleCard "Anvil of Growth\nLand\n{T}: Add {C}. If that mana is spent on a creature spell, that creature enters with two additional +1/+1 counters on it." with
  | .ok c =>
    c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.isManaAbility &&
      (c.activatedAbilities[0]!.manaProduction?.map (·.riders)) == some #[.entersWithPlusOneCounters 2]
  | .error _ => false
#guard
  match parseOracleCard "Twice-Clock Conduit\n{2}\nArtifact\n{T}: Add {U}. Activate no more than two times each turn." with
  | .ok c =>
    c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.isManaAbility &&
      c.activatedAbilities[0]!.turnLimit? == some 2
  | .error _ => false
#guard
  match parseOracleCard "Exhausted Sprout\n{G}\nCreature — Plant\n0/2\nExhaust — {T}: Add {G}{G}." with
  | .ok c =>
    c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.isManaAbility &&
      c.activatedAbilities[0]!.isExhaust &&
      c.activatedAbilities[0]!.lifetimeLimit? == some 1
  | .error _ => false

-- Phase 6: Stratified 6-constructor `StaticAbility` (CR 113.3d / 303.4a / 601.2f /
-- 604 / 613 / 614–616), migrated keywords (`Improvise`, `Extort`, `Sneak`, `Boast`),
-- Stage-4 compositional static parsers, and Layer 3 `HasTextChange` functoriality.
#guard [
  -- Characteristic-defining abilities (CR 604.3)
  "Tarmogoyf\n{1}{G}\nCreature — Lhurgoyf\n*/1+*\nTarmogoyf's power is equal to the number of card types among cards in all graveyards and its toughness is equal to that number plus 1.",
  "Land Cultivator\n{3}{G}\nCreature — Elemental\n*/*\nLand Cultivator's power and toughness are each equal to the number of lands you control.",
  -- Continuous abilities (Layers 4–7d) including stack keyword grants
  "Time Weaver\n{2}{U}\nCreature — Wizard\n2/2\nInstant and sorcery spells you control have split second.",
  "Gearsmith\n{2}{U}\nCreature — Artificer\n2/3\nNoncreature spells you cast have improvise.",
  "Ward Guardian\n{3}{W}\nArtifact\nAs Ward Guardian enters, choose a card type.\nYou and creatures you control have protection from the chosen card type.",
  "Toxic Priest\n{1}{W}\nCreature — Cleric\n2/2\nCorrupted — As long as an opponent has three or more poison counters, creatures you control with toxic have lifelink.",
  -- Rule-modifying abilities (Player / Play / Combat / Game)
  "Platinum Guardian\n{7}\nArtifact Creature — Angel\n4/4\nFlying\nYou can't lose the game and your opponents can't win the game.",
  "Life Blocker\n{2}{R}\nEnchantment\nYour opponents can't gain life.",
  "Combat Silence\n{2}{U}{B}\nCreature — Ninja\n2/3\nDuring combat, players can't cast spells or activate abilities that aren't mana abilities.",
  "Elvish Explorer\n{2}{G}\nCreature — Elf Scout\n2/2\nYou may play an additional land on each of your turns as long as you control another Elf.",
  "Dragon Ambush\n{2}{R}\nCreature — Dragon\n3/2\nYou may cast this spell as though it had flash if you control a Dragon.",
  "Phantom Striker\n{1}{U}\nCreature — Spirit\n1/1\nThis creature can't be blocked.",
  -- Cost modifiers (CR 601.2f) including command-zone Eminence and first-creature
  "Sphinx Sovereign\n{4}{U}{U}\nLegendary Creature — Sphinx\n5/5\nFlying\nEminence — Other Sphinx spells you cast cost {1} less to cast as long as this creature is in the command zone or on the battlefield.",
  "Wilderness Guide\n{2}{G}\nCreature — Elf\n2/3\nThe first creature spell you cast each turn costs {1} less to cast and can be cast as though it had flash.",
  "Exile Scholar\n{2}{U}\nCreature — Wizard\n2/2\nSpells you cast from anywhere other than your hand cost {1} less to cast.",
  "Commander's Grace\n{2}{W}\nInstant\nIf you control a commander, you may cast this spell without paying its mana cost.\nDraw a card.",
  -- Replacements / ETB / as-enters (CR 614–615)
  "Shocking Ground\nLand\nThis land enters tapped unless you pay 2 life.\n{T}: Add {R}.",
  "Dragon Haven\nLand\nAs this land enters, you may behold a Dragon. If you don't, it enters tapped.\n{T}: Add {R}.",
  "Doubling Shrine\n{3}{W}\nEnchantment\nIf one or more tokens would be created under your control, twice that many of those tokens are created instead.",
  "Colorless Reservoir\n{2}\nArtifact\nIf you would lose unspent mana, that mana becomes colorless instead.",
  -- Aura enchant restrictions (CR 303.4a)
  "Relic Seal\n{1}{W}\nEnchantment — Aura\nEnchant artifact or non-Aura enchantment\nEnchanted permanent is a Construct creature with base power and toughness 5/5 in addition to its other types.",
  "Loyal Aura\n{1}{G}\nEnchantment — Aura\nEnchant creature you control\nEnchanted creature gets +2/+2.",
  -- Migrated keywords (Improvise / Extort / Sneak) & Zemo Boast
  "Clockwork Automaton\n{4}{U}\nArtifact Creature — Construct\n3/3\nImprovise",
  "Syndicate Tithe\n{1}{W}\nCreature — Human Cleric\n2/2\nExtort",
  "Shadow Infiltrator\n{3}{U}\nCreature — Ninja\n3/2\nSneak {1}{U}",
  "Baron Helmut Zemo\n{2}{B}\nLegendary Creature — Human Villain\n3/3\nBoast — Exile any number of black cards from your graveyard with fifteen or more black mana symbols among their mana costs: Copy those exiled cards. You may cast up to three of the copies without paying their mana costs. (Activate only if this creature attacked this turn and only once each turn.)",
  -- Null Summoner graveyard-threshold exile-casting static (both "seven" and rendered "7"):
  "Null Summoner\n{1}{B}\nCreature — Human Wizard\n2/2\nAs long as there are seven or more cards in your graveyard, you may cast the exiled card, and mana of any type can be spent to cast that spell.",
  "Null Summoner Digit\n{1}{B}\nCreature — Human Wizard\n2/2\nAs long as there are 7 or more cards in your graveyard, you may cast the exiled card, and mana of any type can be spent to cast that spell.",
  -- Novel compositional static cards never printed in the catalog:
  "Archmage Tutor\n{2}{U}\nCreature — Human Wizard\n2/2\nOther Wizard creatures you control get +2/+1 and have vigilance and lifelink.",
  "Menacing Aura\n{1}{B}\nEnchantment — Aura\nEnchant creature\nEnchanted creature gets +3/+2 and has menace.",
  "Goblin Costcutter\n{1}{R}\nCreature — Goblin Shaman\n1/1\nGoblin spells you cast cost {2} less to cast.",
  "Dampening Arbiter\n{2}{W}\nCreature — Human Advisor\n2/3\nNoncreature spells your opponents cast cost {2} more to cast.",
  "Dragonkin Warden\n{2}{R}\nCreature — Human Warrior\n2/2\nAs long as you control a Dragon, this creature gets +3/+3 and has flying and trample.",
  "Tripling Procession\n{4}{W}\nEnchantment\nIf one or more tokens would be created under your control, three times that many of those tokens are created instead.",
  "Ward of Permanence\n{1}{W}\nEnchantment — Aura\nEnchant nonland permanent\nEnchanted permanent has hexproof.",
  "Total Power Avatar\n{3}{G}\nCreature — Avatar\n*/2\nTotal Power Avatar's power is equal to the total power of creatures you control.",
  "Greatest Power Avatar\n{3}{G}\nCreature — Avatar\n*/2\nGreatest Power Avatar's power is equal to the greatest power among creatures you control.",
  "Mourning Banner\n{2}{B}\nEnchantment\nAs long as a creature died last turn, creatures you control get +1/+1.",
  "Soul Chorus\n{2}{W}\nEnchantment\nAs long as you gained life this turn, creatures you control get +1/+1.",
  "Sky Power Avatar\n{3}{U}\nCreature — Avatar\n*/2\nSky Power Avatar's power is equal to the total power of creatures you control with flying.",
  "Grounded Sanctuary\n{2}{G}\nEnchantment\nCreatures you control without flying get +1/+1 and have hexproof.",
  "Skywatch Banner\n{2}{W}\nEnchantment\nAs long as you control a creature with flying, creatures you control get +1/+1 and have vigilance.",
  "Defender's Anthem\n{2}{W}\nEnchantment\nCreatures the defending player controls get +1/+1.",
  "Defending Life Avatar\n{4}{B}\nCreature — Avatar\n*/2\nDefending Life Avatar's power is equal to the defending player's life total."
].all roundTripsOracleCard

-- Verify exact AST structure of migrated keywords, Zemo Boast, and novel Phase 6 cards.
#guard
  match parseOracleCard "Clockwork Automaton\n{4}{U}\nArtifact Creature — Construct\n3/3\nImprovise" with
  | .ok c => c.keywords == #[.simple .improvise] && c.staticAbilities.isEmpty
  | .error _ => false
#guard
  match parseOracleCard "Syndicate Tithe\n{1}{W}\nCreature — Human Cleric\n2/2\nExtort" with
  | .ok c => c.keywords == #[.simple .extort] && c.staticAbilities.isEmpty
  | .error _ => false
#guard
  match parseOracleCard "Shadow Infiltrator\n{3}{U}\nCreature — Ninja\n3/2\nSneak {1}{U}" with
  | .ok c => c.keywords == #[.sneak (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .blue))] &&
      c.staticAbilities.isEmpty
  | .error _ => false
#guard
  match parseOracleCard "Baron Helmut Zemo\n{2}{B}\nLegendary Creature — Human Villain\n3/3\nBoast — Exile any number of black cards from your graveyard with fifteen or more black mana symbols among their mana costs: Copy those exiled cards. You may cast up to three of the copies without paying their mana costs." with
  | .ok c => c.activatedAbilities == #[ActivatedAbility.zemoBoastAbility] &&
      c.activatedAbilities[0]!.isBoast && c.staticAbilities.isEmpty
  | .error _ => false
#guard
  match parseOracleCard "Archmage Tutor\n{2}{U}\nCreature — Human Wizard\n2/2\nOther Wizard creatures you control get +2/+1 and have vigilance and lifelink." with
  | .ok c =>
    match c.staticAbilities with
    | #[.continuous none _ (.all #[.modifyPT (.const 2) (.const 1), .grantKeywords kws])] =>
      kws == #[Keyword.vigilance, Keyword.lifelink]
    | _ => false
  | .error _ => false
#guard
  match parseOracleCard "Goblin Costcutter\n{1}{R}\nCreature — Goblin Shaman\n1/1\nGoblin spells you cast cost {2} less to cast." with
  | .ok c =>
    c.staticAbilities == #[StaticAbility.subtypeSpellsCostLess .goblin 2]
  | .error _ => false
#guard
  match parseOracleCard "Dampening Arbiter\n{2}{W}\nCreature — Human Advisor\n2/3\nNoncreature spells your opponents cast cost {2} more to cast." with
  | .ok c =>
    c.staticAbilities == #[StaticAbility.opponentsNoncreatureSpellsCostMore 2]
  | .error _ => false
#guard
  match parseOracleCard "Dragonkin Warden\n{2}{R}\nCreature — Human Warrior\n2/2\nAs long as you control a Dragon, this creature gets +3/+3 and has flying and trample." with
  | .ok c =>
    c.staticAbilities == #[
      .continuous (some (StaticAbility.condControlSubtype .dragon)) StaticAbility.scopeSelf
        (.all #[.modifyPT (.const 3) (.const 3), .grantKeywords #[Keyword.flying, Keyword.trample]])
    ]
  | .error _ => false
#guard
  match parseOracleCard "Tripling Procession\n{4}{W}\nEnchantment\nIf one or more tokens would be created under your control, three times that many of those tokens are created instead." with
  | .ok c =>
    c.staticAbilities == #[.replacement none (.multiplyTokens .you 3)]
  | .error _ => false
#guard
  match parseOracleCard "Ward of Permanence\n{1}{W}\nEnchantment — Aura\nEnchant nonland permanent\nEnchanted permanent has hexproof." with
  | .ok c =>
    c.staticAbilities.size == 2 &&
      (c.staticAbilities[0]!.enchantRestriction?.isSome) &&
      c.staticAbilities[1]! ==
        .continuous none StaticAbility.scopeEnchantedPermanent (.grantKeywords #[Keyword.hexproof])
  | .error _ => false

-- Functorial Layer 3 `HasTextChange` on parsed stratified `StaticAbility` ASTs:
-- replacing `.goblin` → `.elf` and `.dragon` → `.sphinx` rewrites scopes, conditions,
-- cost targets, and replacements structurally.
#guard
  let tc : Array TextChange := #[.replaceCreatureType .goblin .elf]
  HasTextChange.applyTextChanges tc (StaticAbility.subtypeSpellsCostLess .goblin 2) ==
    StaticAbility.subtypeSpellsCostLess .elf 2 &&
  HasTextChange.applyTextChanges tc (StaticAbility.eminenceSubtypeSpellsCostLess .goblin 1) ==
    StaticAbility.eminenceSubtypeSpellsCostLess .elf 1 &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .dragon .sphinx]
      (StaticAbility.entersTappedUnlessBehold .dragon) ==
    StaticAbility.entersTappedUnlessBehold .sphinx &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .army .goblin]
      StaticAbility.armiesYouControlHaveTrample ==
    .continuous none (StaticAbility.scopeCreaturesOfSubtypeYouControl .goblin)
      (.grantKeywords #[Keyword.trample])

-- Phase 7: Unified `TriggerPattern`, Saga chapters in `triggeredAbilities`,
-- per-trigger `ModalSpec` modes, Path of Ancestry `isManaSpentCastScry`,
-- and novel compositional triggered abilities parsed by `AbilityGrammar`.
#guard [
  -- Novel compositional triggers never printed in the catalog:
  "Tap Scribe\n{1}{U}\nEnchantment\nWhenever a Wizard creature you control becomes tapped, you gain 2 life.",
  "Arcane Rebuke\n{2}{U}\nEnchantment\nWhenever a spell you control is countered, draw a card.",
  "Monarch's Goblin Shrine\n{2}{R}\nEnchantment\nWhenever a Goblin creature you control dies, if you're the monarch, you gain 3 life.",
  "Elven Watchtower\n{1}{G}\nEnchantment\nWhenever an Elf creature you control enters, scry 1. This ability triggers only once each turn.",
  -- Multi-chapter Saga round-trip (`I, II — ...` + `III — ...`):
  "Song of the Shire\n{2}{G}\nEnchantment — Saga\nI, II — Scry 1.\nIII — Draw two cards.",
  -- Path of Ancestry round-trip via `triggeredAbilities`:
  "Ancestral Path\nLand\nThis land enters tapped.\n{T}: Add one mana of any color in your commander's color identity. When that mana is spent to cast a creature spell that shares a creature type with your commander, scry 1."
].all roundTripsOracleCard

-- Saga chapters live directly in `triggeredAbilities` with `BatchGrouping.counterThreshold .lore`.
#guard
  match parseOracleCard "Song of the Shire\n{2}{G}\nEnchantment — Saga\nI, II — Scry 1.\nIII — Draw two cards." with
  | .ok c =>
    c.sagaChapters.size == 2 &&
      c.finalChapterNumber == 3 &&
      c.sagaChapters[0]!.chapterNumbers? == some #[1, 2] &&
      c.sagaChapters[1]!.chapterNumbers? == some #[3]
  | .error _ => false

-- Path of Ancestry parses onto `triggeredAbilities` (`isManaSpentCastScry == true`).
#guard
  match parseOracleCard "Ancestral Path\nLand\nThis land enters tapped.\n{T}: Add one mana of any color in your commander's color identity. When that mana is spent to cast a creature spell that shares a creature type with your commander, scry 1." with
  | .ok c =>
    c.triggeredAbilities.any (·.isManaSpentCastScry)
  | .error _ => false

-- Two distinct modal triggers on one card parse into independent `Instruction.chooseModes` arrays.
#guard
  match parseOracleCard
      ("Dual Modal Oracle\n{3}{U}\nCreature — Sphinx\n3/3\n" ++
        "When this creature enters, choose one —\n" ++
        "• You gain 2 life.\n" ++
        "• Draw a card.\n" ++
        "When this creature dies, choose one —\n" ++
        "• Scry 2.\n" ++
        "• Each opponent loses 2 life.") with
  | .ok c =>
    c.triggeredAbilities.size == 2 &&
      c.triggeredAbilities[0]!.pattern == .thisEnters &&
      c.triggeredAbilities[0]!.modeEffects.size == 2 &&
      c.triggeredAbilities[1]!.pattern == .thisDies &&
      c.triggeredAbilities[1]!.modeEffects.size == 2 &&
      c.triggeredAbilities[0]!.modeEffects != c.triggeredAbilities[1]!.modeEffects
  | .error _ => false

-- Novel compositional trigger ASTs: CR 603.10e look-back, CR 603.4 `interveningIf?`,
-- CR 603.2 `.whenCond`, `TriggerLimit.onceEachTurn`, and Layer 3 `HasTextChange`.
#guard
  match parseOracleCard "Arcane Rebuke\n{2}{U}\nEnchantment\nWhenever a spell you control is countered, draw a card." with
  | .ok c =>
    match c.triggeredAbilities with
    | #[ab] => ab.pattern.usesLookBack && ab.effect.body == Instruction.drawFixed 1
    | _ => false
  | .error _ => false
#guard
  match parseOracleCard "Monarch's Goblin Shrine\n{2}{R}\nEnchantment\nWhenever a Goblin creature you control dies, if you're the monarch, you gain 3 life." with
  | .ok c =>
    match c.triggeredAbilities with
    | #[ab] =>
      ab.pattern.usesLookBack &&
        ab.interveningIf? == some TriggeredAbility.condYouAreMonarch &&
        ab.effect.body == Instruction.gainLifeFixed 3
    | _ => false
  | .error _ => false
#guard
  match parseOracleCard "Elven Watchtower\n{1}{G}\nEnchantment\nWhenever an Elf creature you control enters, scry 1. This ability triggers only once each turn." with
  | .ok c =>
    match c.triggeredAbilities with
    | #[ab] =>
      !ab.pattern.usesLookBack &&
        ab.limit == .onceEachTurn &&
        ab.effect.body == Instruction.scryFixed 1 &&
        HasTextChange.applyTextChanges #[.replaceCreatureType .elf .goblin] ab.pattern ==
          TriggerPattern.permanentEnters (.all #[.hasSubtype (.literal .goblin), .hasType .creature, .controlledBy .you])
    | _ => false
  | .error _ => false
#guard
  match Parser.parseTriggerClause "Whenever this creature attacks while you're the monarch, you gain 2 life." "Test",
        Parser.parseTriggerClause "Whenever this creature attacks, if you're the monarch, you gain 2 life." "Test" with
  | some hWhile, some hIf =>
    (match hWhile.pattern with | .whenCond .thisAttacks _ => true | _ => false) &&
      hWhile.interveningIf?.isNone &&
      hIf.pattern == .thisAttacks &&
      hIf.interveningIf? == some TriggeredAbility.condYouAreMonarch
  | _, _ => false

-- Self-spell countered triggers activate from the stack (CR 603.10e / 113.6) and round-trip.
#guard
  match parseOracleCard "Unstoppable Insight\n{2}{U}\nSorcery\nDraw two cards.\nWhen this spell is countered, draw a card." with
  | .ok c =>
    match c.triggeredAbilities with
    | #[ab] =>
      ab.pattern == .spellCountered (.sameAs .this) &&
        ab.activeZones == #[.stack] &&
        ab.effect.body == Instruction.drawFixed 1 &&
        match parseOracleCard (renderFullOracle c) with
        | .ok c2 => c2 == c
        | .error _ => false
    | _ => false
  | .error _ => false

-- `while <cond>` over compound `"enters or attacks"` distributes `.whenCond` over `.or`.
#guard
  match parseOracleCard "Arcane Raider\n{2}{U}\nCreature — Human\n2/2\nWhenever this creature enters or attacks while you control a Wizard, draw a card." with
  | .ok c =>
    match c.triggeredAbilities with
    | #[ab] =>
      let disjs := ab.pattern.flattenDisjuncts
      disjs.size == 2 &&
        disjs[0]!.1 == .thisEnters && disjs[0]!.2.size == 1 &&
        disjs[1]!.1 == .thisAttacks && disjs[1]!.2.size == 1
    | _ => false
  | .error _ => false

-- Heterogeneous `"and when/whenever"` clauses split into independent abilities preserving
-- each clause's own `BatchGrouping`, `TriggerLimit`, and `activeZones`; homogeneous clauses
-- merge into one `.or` ability; heterogeneous clauses with a shared `onceEachTurn` cap are rejected.
#guard
  let hetGroupOk :=
    match parseOracleCard "Split Group\n{2}{G}\nEnchantment\nWhenever a creature enters and whenever one or more creatures die, draw a card." with
    | .ok c =>
      match c.triggeredAbilities with
      | #[a, b] => a.grouping == .perOccurrence && b.grouping == .oncePerBatch
      | _ => false
    | .error _ => false
  let hetLimitOk :=
    match parseOracleCard "Split Limit\n{2}{U}\nEnchantment\nWhenever a creature dies and whenever you draw your second card each turn, you gain 1 life." with
    | .ok c =>
      match c.triggeredAbilities with
      | #[a, b] => a.limit == .unlimited && b.limit == .nthEachTurn 2
      | _ => false
    | .error _ => false
  let hetZonesOk :=
    match parseOracleCard "Split Zones\n{2}{U}\nEnchantment\nWhen this spell is countered and whenever you draw a card, you gain 1 life." with
    | .ok c =>
      match c.triggeredAbilities with
      | #[a, b] =>
        a.word == .when && a.activeZones == #[.stack] &&
          b.word == .whenever && b.activeZones == #[.battlefield]
      | _ => false
    | .error _ => false
  let hetOnceRejected :=
    match parseOracleCard "Bad Shared Cap\n{2}{G}\nEnchantment\nWhenever a creature enters and whenever one or more creatures die, draw a card. This ability triggers only once each turn." with
    | .error _ => true
    | .ok _ => false
  let homMergedOk :=
    match parseOracleCard "Combat Mirror\n{2}{R}\nEnchantment\nWhenever one or more creatures you control deal combat damage to a player and whenever one or more creatures an opponent controls deal combat damage to a player, you gain 1 life." with
    | .ok c =>
      match c.triggeredAbilities with
      | #[ab] =>
        ab.grouping == .perPlayerInBatch &&
          (match ab.pattern with | .or _ _ => true | _ => false)
      | _ => false
    | .error _ => false
  hetGroupOk && hetLimitOk && hetZonesOk && hetOnceRejected && homMergedOk

-- Phase 8: Stage-4 compositional `Parser.parseEffectComp`, unified `ModalSpec`
-- (`Choose one or both`, teamwork `altCountIf?`, subtype `altCountIf?`), and folded
-- `"Empower Jace"` round-trip checks.
#guard
  (Parser.parseEffectComp "Draw two cards, then scry 1.").isSome &&
  (Parser.parseEffectComp "Destroy target creature. You gain 2 life.").isSome &&
  (Parser.parseEffectComp "Choose one or both — • Draw a card. • Each opponent loses 2 life.").isSome &&
  (Parser.parseEffectComp "You may pay {2}. If you do, draw two cards.").isSome

#guard [
  "Jace's Bolt\n{1}{R}\nSorcery\nJace's Bolt deals 2 damage to target creature. Empower Jace 3.",
  "Twin Boon\n{1}{W}\nSorcery\nChoose one or both —\n• Draw a card.\n• You gain 3 life.",
  "Teamwork Tactics\n{2}{U}\nSorcery\nTeamwork 2 (As you cast this spell, you may tap any number of untapped creatures you control with total power 2 or greater.)\nChoose one. If this spell was cast using teamwork, choose both instead.\n• Draw a card.\n• You gain 2 life.",
  "Elf Boon\n{1}{G}\nSorcery\nChoose one. If you control an Elf, you may choose two instead.\n• Draw a card.\n• You gain 2 life."
].all roundTripsOracleCard

#guard
  let empowerOk :=
    match parseOracleCard "Jace's Bolt\n{1}{R}\nSorcery\nJace's Bolt deals 2 damage to target creature. Empower Jace 3." with
    | .ok c => c.empowerPlaneswalkerAmount? == some 3
    | .error _ => false
  let bothOk :=
    match parseOracleCard "Twin Boon\n{1}{W}\nSorcery\nChoose one or both —\n• Draw a card.\n• You gain 3 life." with
    | .ok c =>
      c.modalSpec?.any fun (ms : ModalSpec) =>
        ms.minModes == ValueExpr.const 1 && ms.maxModes == ValueExpr.const 2 && ms.modes.size == 2
    | .error _ => false
  let teamworkOk :=
    match parseOracleCard
        ("Teamwork Tactics\n{2}{U}\nSorcery\n" ++
          "Teamwork 2 (As you cast this spell, you may tap any number of untapped creatures you control with total power 2 or greater.)\n" ++
          "Choose one. If this spell was cast using teamwork, choose both instead.\n" ++
          "• Draw a card.\n• You gain 2 life.") with
    | .ok c =>
      c.modalSpec?.any fun (ms : ModalSpec) =>
        match ms.altCountIf? with
        | some (.castPred (.teamworkPaid .this), .const 2, .const 2) => ms.modes.size == 2
        | _ => false
    | .error _ => false
  let subtypeOk :=
    match parseOracleCard
        ("Elf Boon\n{1}{G}\nSorcery\n" ++
          "Choose one. If you control an Elf, you may choose two instead.\n" ++
          "• Draw a card.\n• You gain 2 life.") with
    | .ok c =>
      c.modalSpec?.any fun (ms : ModalSpec) =>
        ms.altCountIf?.isSome && ms.modes.size == 2
    | .error _ => false
  empowerOk && bothOk && teamworkOk && subtypeOk

-- Phase 10: Slim 21-field `CardDef`, `PrintedStat` (CR 208.1-2), `DeckLimit` (CR 100.2a),
-- unified `SubFace` (CR 716 Adventure / CR 723 Prepare), `SpellAbility` functorial `HasTextChange`,
-- structural `BEq CardDef`, pure `Effect.targetPreference`, and canonical `ToOracle` regressions.
#guard
  let statOk :=
    PrintedStat.fixed 3 != PrintedStat.star 3 &&
    (PrintedStat.star 0).undeterminedValue == 0 &&
    (PrintedStat.star 1).undeterminedValue == 1 &&
    (PrintedStat.star 0).toOracleStr == "*" &&
    (PrintedStat.star 2).toOracleStr == "2+*" &&
    (PrintedStat.fixed (-1)).toOracleStr == "-1"
  let deckOk :=
    DeckLimit.unlimited.toOracleLine "Nazgûl" ==
      "A deck can have any number of cards named Nazgûl." &&
    (DeckLimit.maxCopies 9).toOracleLine "Nazgûl" ==
      "A deck can have up to 9 cards named Nazgûl."
  let sa : SpellAbility := {
    effect := Effect.draw 1
    additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .goblin 2)]
  }
  let saTc := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] sa
  let saOk :=
    saTc.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .elf 2)] &&
    saTc != sa
  let prefOk :=
    (Effect.pump 2 2).targetPreference == .own &&
    Effect.destroyCreature.targetPreference == .opponent &&
    (Effect.abilityTargetPlayerDraw 2).targetPreference == .selfPlayer
  let baseFace : CardDef := { name := "Front", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
  let backA : CardDef := { name := "BackA", types := #[.creature], power := some (.star 0), toughness := some (.star 0) }
  let backB : CardDef := { name := "BackB", types := #[.creature], power := some (.star 1), toughness := some (.star 1) }
  let beqOk :=
    ({ baseFace with otherFace := some backA } == { baseFace with otherFace := some backA }) &&
    ({ baseFace with otherFace := some backA } != { baseFace with otherFace := some backB }) &&
    ({ baseFace with deckLimitOverride := some .unlimited } != { baseFace with deckLimitOverride := some (.maxCopies 7) })
  statOk && deckOk && saOk && prefOk && beqOk

#guard [
  "Murmuring Volume\n{3}\nArtifact — Book\n{T}: Add one mana of any color.\n{2}, {T}, Discard a card: Draw a card.",
  "Jace, Reality Sculptor\n{3}{U}{U}\nLegendary Planeswalker — Jace\n+1: Empower Jace X, where X is the number of Islands you control.\n−3: Until your next turn, whenever a creature attacks you or a planeswalker you control, it gets -5/-0 until end of turn.\n0: Exile all but the bottom card of each opponent's library. Activate only if there are twenty-five or more loyalty counters among Jaces you control.\nLoyalty: 5",
  "Way of the Deathbringer\n{2}{B}\nLegendary Enchantment\nWhen Way of the Deathbringer enters, empower Jace 5.\nPlaneswalkers you control have \"[−2]: You may sacrifice a creature. If you do, create a 4/4 green Beast creature token with trample.\"",
  "My Precious\n{3}\nLegendary Artifact — Equipment\nEquipped creature has hexproof and can't be blocked.\nEquip—{2}, Pay 2 life.\n//ADV//\nAllure of Power\n{1}{B}\nInstant — Adventure\nAs an additional cost to cast this spell, sacrifice a creature.\nDraw two cards.",
  "Five Relics\n{2}\nArtifact\nA deck can have up to five cards named Five Relics.",
  "Seven Dwarves\n{1}{R}\nCreature — Dwarf\n2/2\nA deck can have up to seven cards named Seven Dwarves.",
  "Nazgûl\n{2}{B}\nCreature — Wraith Knight\n1/2\nDeathtouch\nA deck can have up to 9 cards named Nazgûl."
].all roundTripsOracleCard

#guard
  let volumeOk :=
    match parseOracleCard
        "Murmuring Volume\n{3}\nArtifact — Book\n{T}: Add one mana of any color.\n{2}, {T}, Discard a card: Draw a card." with
    | .ok c =>
      c.activatedAbilities.size == 2 &&
      c.activatedAbilities[1]!.cost.items.any (fun | .discard _ .hand => true | _ => false) &&
      c.activatedAbilities[1]!.toNotation == "{2}, {T}, Discard a card: Draw a card."
    | .error _ => false
  let jaceOk :=
    match parseOracleCard
        ("Jace, Reality Sculptor\n{3}{U}{U}\nLegendary Planeswalker — Jace\n" ++
          "0: Exile all but the bottom card of each opponent's library. Activate only if there are twenty-five or more loyalty counters among Jaces you control.\n" ++
          "Loyalty: 5") with
    | .ok c =>
      c.activatedAbilities.size == 1 &&
      c.activatedAbilities[0]!.toNotation.contains "Exile all but the bottom card of each opponent's library."
    | .error _ => false
  let wayOk :=
    match parseOracleCard
        ("Way of the Deathbringer\n{2}{B}\nLegendary Enchantment\n" ++
          "Planeswalkers you control have \"[−2]: You may sacrifice a creature. If you do, create a 4/4 green Beast creature token with trample.\"") with
    | .ok c =>
      match (c.staticAbilities[0]? : Option StaticAbility) with
      | some (.continuous _ _ (.grantActivated abs)) =>
        abs.size == 1 && abs[0]!.toNotation.contains "You may sacrifice a creature."
      | _ => false
    | .error _ => false
  let maxCopiesOk :=
    (parseOracleCard "Five Relics\n{2}\nArtifact\nA deck can have up to five cards named Five Relics.").toOption.map
      (·.deckLimitOverride) == some (some (.maxCopies 5)) &&
    (parseOracleCard "Seven Dwarves\n{1}{R}\nCreature — Dwarf\n2/2\nA deck can have up to seven cards named Seven Dwarves.").toOption.map
      (·.deckLimitOverride) == some (some (.maxCopies 7)) &&
    (parseOracleCard "Nazgûl\n{2}{B}\nCreature — Wraith Knight\n1/2\nDeathtouch\nA deck can have up to 9 cards named Nazgûl.").toOption.map
      (·.deckLimitOverride) == some (some (.maxCopies 9))
  volumeOk && jaceOk && wayOk && maxCopiesOk

-- Preserved regression `#guard`s migrated from legacy `ParseOracle.lean`:
#guard
  match parseOracleCard
      "Snack\n{B}\nSorcery\nPut a stun counter on up to one target creature. Target player gains 2 life." with
  | .ok c =>
    match c.spellEffect with
    | some e => e.body == (Effect.plusOneUpToOneAndPlayerGainsLife 2 .stun).body
    | none => false
  | .error _ => false

#guard
  match parseOracleCard
      "Snack\n{B}\nSorcery\nPut two first strike counters on up to one target creature. Target player gains 3 life." with
  | .ok c =>
    match c.spellEffect with
    | some e =>
      e.body == (Effect.plusOneUpToOneAndPlayerGainsLife 3 .firstStrike 2).body
    | none => false
  | .error _ => false

#guard
  match parseOracleCard
      "Tidings of War\n{R}\nSorcery\nAmass Goblins 1. If this spell was cast from a graveyard, amass Goblins 3 instead. (To amass Goblins X, put X +1/+1 counters on an Army you control. It's also a Goblin. If you don't control an Army, create a 0/0 black Goblin Army creature token first.)\nFlashback {3}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)" with
  | .ok c =>
    c.flashback == some (ManaCost.ofGenericAndColor 3 .red) &&
      match c.spellEffect with
      | some e => e == Effect.amassGoblinsOrFromGy 1 3
      | none => false
  | .error _ => false

-- Full-catalog structural `BEq CardDef` round-trip across `supportedCatalogCards`
-- is verified natively by `lake exe oracle-roundtrip` (`Mtg/OracleRoundtrip.lean`).

-- Phase 11: Open-ended compositional parser `#guard` tests across novel unseen
-- combinations of triggers, conditions, targets, instructions, recursive quoted
-- abilities, Equip/Cycling keyword expansion, CR 611.2a durations, and CR 608.2g
-- immediate cast permissions.
#guard [
  -- Novel cross-product trigger + condition + target + multi-sentence discourse:
  "Frostblade Sentinel\n{2}{U}{W}\nCreature — Elf Knight\n3/3\nWhenever an artifact you control enters, if you control a Plains, tap target creature an opponent controls and put a stun counter on it. Draw a card.",
  -- Novel trigger + optional cost + reflexive trigger (CR 603.12):
  "Cinder Archivist\n{1}{R}\nCreature — Dwarf Wizard\n2/1\nWhenever another creature you control dies, you may pay {1}{R}. When you do, exile target card from a graveyard and draw a card.",
  -- Novel CR 614.6 post-replacement discourse binding (`this way` / `that many`):
  "Ashen Reckoning\n{3}{B}{B}\nSorcery\nDestroy all artifacts and enchantments your opponents control. You gain 1 life for each permanent destroyed this way.",
  -- Novel CR 611.2a indefinite continuous modification vs. EOT pump:
  "Eternal Wingcraft\n{2}{W}\nSorcery\nTarget creature you control gains flying and vigilance.",
  "Fleet Blessing\n{1}{W}\nInstant\nTarget creature you control gets +2/+2 and gains flying and lifelink until end of turn.",
  -- Novel recursive quoted `"..."` ability granted by a static ability:
  "Runic Forge\n{3}\nArtifact\nOther artifacts you control have \"{T}: Add {C}.\"",
  -- Novel Equip + Cycling unified onto `CardDef.keywords` + `allActivatedAbilities`:
  "Skyrunner Blade\n{2}\nArtifact — Equipment\nEquipped creature gets +2/+1 and has flying.\nEquip Elf {1}\nIslandcycling {2}",
  -- Novel multi-mode spell combining unseen modes + static cost modifier:
  "Arcane Synthesis\n{3}{U}\nInstant\nThis spell costs {1} less to cast if you control a Wizard.\nChoose one —\n• Scry 3, then draw a card.\n• Counter target noncreature spell.\n• Return target creature an opponent controls to its owner's hand."
].all roundTripsOracleCard

#guard
  -- Verify Equip & Typecycling live on `keywords` and expand into `allActivatedAbilities`:
  let eqCycOk :=
    match parseOracleCard
        "Skyrunner Blade\n{2}\nArtifact — Equipment\nEquipped creature gets +2/+1 and has flying.\nEquip Elf {1}\nIslandcycling {2}" with
    | .ok c =>
      c.activatedAbilities.isEmpty &&
      c.keywords.size == 2 &&
      c.allActivatedAbilities.size == 2 &&
      c.allActivatedAbilities.any (·.isEquip) &&
      c.allActivatedAbilities.any (·.isCycling)
    | .error _ => false
  -- Verify CR 611.2a indefinite duration (no `"until end of turn"`) vs. EOT duration:
  let durOk :=
    let indefOk :=
      match parseOracleCard "Eternal Wingcraft\n{2}{W}\nSorcery\nTarget creature you control gains flying and vigilance." with
      | .ok c =>
        match (c.spellEffect.map (·.body) : Option Instruction) with
        | some (.installEffect (.applyContinuous .indefinite (.target 0) (.grantKeywords ks))) =>
          ks == #[Keyword.vigilance, Keyword.flying]
        | _ => false
      | .error _ => false
    let eotOk :=
      match parseOracleCard "Fleet Blessing\n{1}{W}\nInstant\nTarget creature you control gets +2/+2 and gains flying and lifelink until end of turn." with
      | .ok c =>
        match (c.spellEffect.map (·.body) : Option Instruction) with
        | some (.installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.all _))) => true
        | _ => false
      | .error _ => false
    indefOk && eotOk
  -- Verify CR 608.2g immediate `castNow := true` when no duration is stated vs. `castNow := false` when timed:
  let castNowOk :=
    let nowOk :=
      match parseOracleCard "Spontaneous Spark\n{2}{R}\nSorcery\nExile the top card of your library. You may cast it without paying its mana cost." with
      | .ok c =>
        match (c.spellEffect.map (·.body) : Option Instruction) with
        | some (.moveZone _ .exile .exile { grantPlayPerm? := some gpp, .. }) => gpp.castNow && gpp.freeCast
        | some (.bind _ _ (.stack (.mayCastOrPlay _ gpp))) => gpp.castNow && gpp.freeCast
        | _ => false
      | .error _ => false
    let timedOk :=
      match parseOracleCard "Measured Spark\n{1}{R}\nSorcery\nExile the top card of your library. Until end of turn, you may play it." with
      | .ok c =>
        match (c.spellEffect.map (·.body) : Option Instruction) with
        | some (.moveZone _ .exile .exile { grantPlayPerm? := some gpp, .. }) =>
          !gpp.castNow && gpp.duration == .untilEndOfTurn && gpp.landsAllowed
        | some (.bind _ _ (.stack (.mayCastOrPlay _ gpp))) =>
          !gpp.castNow && gpp.duration == .untilEndOfTurn && gpp.landsAllowed
        | _ => false
      | .error _ => false
    nowOk && timedOk
  -- Verify recursive quoted activated ability inside static grant:
  let quotedOk :=
    match parseOracleCard "Runic Forge\n{3}\nArtifact\nOther artifacts you control have \"{T}: Add {C}.\"" with
    | .ok c =>
      match (c.staticAbilities[0]? : Option StaticAbility) with
      | some (.continuous none _ (.grantActivated abs)) =>
        abs.size == 1 && abs[0]!.isManaAbility
      | _ => false
    | .error _ => false
  eqCycOk && durOk && castNowOk && quotedOk

-- Phase 11: Stage 1–5 unit & semantic-regression `#guard` coverage.
-- Stage 1 (`FrameSplit`): mana costs, type lines, P/T `PrintedStat`, color indicators, sub-faces, loyalty/defense.
#guard parseManaCost "{2}{W/U}{2/B}{X}{C}" == some { symbols := #[.generic 2, .hybrid .white .blue, .twobrid .black, .x, .colorless] }
#guard parsePT "3/4" == some (.fixed 3, .fixed 4)
#guard parsePT "*/*" == some (.star 0, .star 0)
#guard parsePT "1+*/2+*" == some (.star 1, .star 2)
#guard parsePT "*/1+*" == some (.star 0, .star 1)
#guard parseColorIndicator "Color indicator: Blue, Black" == some { blue := true, black := true }
#guard parseChapterHeader "I, II — Draw a card." == some ("I, II", "Draw a card.")
#guard parseChapterHeader "III — Destroy all creatures." == some ("III", "Destroy all creatures.")
#guard parseLoyaltyAbilityLine "[+1]: Draw a card." == some (.plus 1, "Draw a card.")
#guard parseLoyaltyAbilityLine "[-X]: Deal X damage to any target." == some (.minusX, "Deal X damage to any target.")
#guard parseHandLifeLine "Hand modifier: +1, Life modifier: -2" == some (1, -2)
#guard parseBareModifierPair "+0, +3" == some (0, 3)

-- Stage 2 (`Lexer`): reminder-text stripping, `{CHAOS}` stripping, mechanic labels, and quote-aware lexing.
#guard Parser.extractLeadingLabel "Power-up — {2}: Put a +1/+1 counter on this creature." == (some .powerUp, "{2}: Put a +1/+1 counter on this creature.")
#guard Parser.extractLeadingLabel "Exhaust — {4}{G}: Create two 1/1 green Elf tokens." == (some .exhaust, "{4}{G}: Create two 1/1 green Elf tokens.")
#guard Parser.extractLeadingLabel "Boast — {1}{R}: This creature deals 2 damage to any target." == (some .boast, "{1}{R}: This creature deals 2 damage to any target.")
#guard Parser.extractLeadingLabel "Eminence — Whenever you cast a Wizard spell, draw a card." == (some .eminence, "Whenever you cast a Wizard spell, draw a card.")
#guard Parser.extractLeadingLabel "Landfall — Whenever a land you control enters, gain 1 life." == (none, "Whenever a land you control enters, gain 1 life.")
#guard Parser.extractQuotedSpans "Other creatures have \"{T}: Add {G}.\" and vigilance." == #["{T}: Add {G}."]
#guard Parser.hasTopLevelColon "{2}, {T}: Draw a card."
#guard !(Parser.hasTopLevelColon "Other creatures you control have \"{T}: Add {G}.\"")
#guard Parser.splitTopLevelSentences "Target creature has \"{T}: Draw a card. Discard a card.\" Draw a card." ==
  #["Target creature has \"{T}: Draw a card. Discard a card.\"", "Draw a card"]

-- Stage 3 (`ParagraphClass`): deterministic paragraph classification and `DeckLimit` parsing.
#guard match parseOracleCard "Relentless Construct\n{2}\nArtifact Creature — Construct\n2/2\nA deck can have any number of cards named Relentless Construct." with
  | .ok c => c.deckLimitOverride == some .unlimited
  | .error _ => false
#guard match parseOracleCard "Sevenfold Mystic\n{1}{U}\nCreature — Wizard\n1/2\nA deck can have up to seven cards named Sevenfold Mystic." with
  | .ok c => c.deckLimitOverride == some (.maxCopies 7)
  | .error _ => false
#guard match parseOracleCard "Basic Grove\nBasic Land — Forest\n({T}: Add {G}.)" with
  | .ok c => c.activatedAbilities.isEmpty && c.hasSubtype .forest
  | .error _ => false
#guard match parseOracleCard "Split Blade\n{1}{W}\nCreature — Elf\n2/2\n//ADV//\nQuick Slash\n{W}\nInstant — Adventure\nTarget creature gets +1/+1 until end of turn." with
  | .ok c => c.subFaces.size == 1 && c.subFaces[0]!.kind == .adventure && c.subFaces[0]!.spellAbility.isSome
  | .error _ => false
#guard match parseOracleCard "Dual Aspect\n{1}{W}\nCreature — Human\n2/2\nVigilance\n//\nDark Aspect\nCreature — Zombie\n3/3\nColor indicator: Black\nMenace" with
  | .ok c => c.otherFace.isSome && c.otherFace.get!.name == "Dark Aspect" && c.otherFace.get!.colorIndicator == some { black := true } && c.otherFace.get!.keywords.contains (.simple .menace)
  | .error _ => false
#guard match parseOracleCard "Saga of Dawn\n{2}{W}\nEnchantment — Saga\nI, II — Create a 1/1 white Soldier creature token.\nIII — Creatures you control get +2/+2 until end of turn." with
  | .ok c => c.hasSagaChapters && c.triggeredAbilities.size == 2
  | .error _ => false

-- Stage 4 & 5 (parallel domain grammars + `DiscourseBind`):
-- Unseen compositional combinations & semantic regressions.
#guard roundTripsOracleCard "Aether Tutor\n{2}{U}\nSorcery\nSearch your library for an instant or sorcery card, reveal it, put it into your hand, then shuffle."
#guard roundTripsOracleCard "Tidecaller's Decree\n{3}{U}{U}\nInstant\nCounter target spell. If a permanent spell is countered this way, exile it instead of putting it into its owner's graveyard. You may cast that card without paying its mana cost for as long as it remains exiled."
#guard roundTripsOracleCard "Emblem Architect\n{2}{W}{W}\nLegendary Planeswalker — Elspeth\n4\n[+1]: Create a 1/1 white Soldier creature token.\n[-2]: Exile target tapped creature.\n[-6]: You get an emblem with \"Creatures you control get +2/+2 and have flying.\""
#guard roundTripsOracleCard "Gilded Hoarder\n{3}{R}\nCreature — Dragon\n4/4\nFlying\nWhenever you cast a spell, if mana from a Treasure was spent to cast it, draw a card and lose 1 life."
#guard roundTripsOracleCard "Graveyard Siphon\n{2}{B}\nCreature — Warlock\n2/3\n{1}, Sacrifice another creature: Draw cards equal to the sacrificed creature's power, then discard a card."
#guard roundTripsOracleCard "Tempest Channeler\n{2}{U}{W}\nCreature — Wizard\n3/3\nWhenever you cast a spell that targets one or more creatures, those creatures gain flying until end of turn."
#guard roundTripsOracleCard "Arcane Scribe\n{2}{U}\nEnchantment\nWhenever you cast a noncreature spell, you may draw X cards, where X is the amount of mana spent to cast that spell. If you do, discard two cards."
#guard roundTripsOracleCard "Bounty Hunter\n{2}{B}\nCreature — Assassin\n3/2\nWhen Bounty Hunter enters, you may sacrifice another creature. When you do, destroy target nonland permanent an opponent controls."
#guard roundTripsOracleCard "Gale Recall\n{1}{W}\nInstant\nKicker {2}{W}\nChoose target creature you own. If this spell was kicked, instead choose any number of target creatures you own. Return each chosen creature to your hand."

-- Semantic AST checks on tricky Stage 4/5 bindings:
-- 1. `Thranduil's Decree` folds `ifPermanentMayCastFree := true` onto `StackOp.counterStack`.
#guard match Catalog.thranduilsDecree.spellEffect with
  | some e => e.body == .stack (.counterStack (.target 0) true true)
  | none => false
-- 2. `Smaug, Wicked Worm` folds `manaSpent? := some .fromTreasure` onto `TriggerPattern.castSpell`.
#guard Catalog.smaugWickedWorm.triggeredAbilities.any fun ab =>
  match ab.pattern with
  | .castSpell _ _ _ (some .fromTreasure) _ _ _ => ab.interveningIf?.isNone
  | _ => false
-- 3. `Tom, Bert, and William` binds `cost.bindVar?` when effect references `ObjectExpr.costPaidObjects`.
#guard Catalog.tomBertAndWilliam.activatedAbilities.any fun ab =>
  ab.cost.bindVar?.isSome
-- 4. `Storm, Windrider` resolves `"those creatures"` to `.filter (.targetsOf .triggerSubject) (.hasType .creature)`.
#guard Catalog.stormWindrider.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .installEffect (.applyContinuous .untilEndOfTurn (.filter (.targetsOf .triggerSubject) (.hasType .creature)) _) => true
  | _ => false
-- 5. `Uncover the Moon-Letters` uses `ValueExpr.manaSpent .triggerSubject` (not `.eventAmount`).
#guard Catalog.uncoverTheMoonLetters.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you none (.seq #[.player (.drawCards .you (.manaSpent .triggerSubject)), _]) .noop _ => true
  | _ => false
-- 6. `Killmonger, Scourge of Wakanda` uses standard `.thisEnters` reflexive marker (not Bolg's `.sacrifice`).
#guard Catalog.killmongerScourgeOfWakanda.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you (some _) (.queueReflexiveTrigger refl) .noop _ => refl.pattern == .thisEnters
  | _ => false
-- 7. `Bolg of the North` preserves `.sacrifice` reflexive trigger with `cost.bindVar?`.
#guard Catalog.bolgOfTheNorth.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you (some cost) (.queueReflexiveTrigger refl) .noop _ =>
    cost.bindVar?.isSome && match refl.pattern with | .sacrifice .. => true | _ => false
  | _ => false
-- 8. `The Eagles Are Coming!` encodes kicked target override via `altDomainIf?`.
#guard match Catalog.theEaglesAreComing.spellEffect with
  | some e =>
    match e.targets.slots[0]?.bind (·.altDomainIf?) with
    | some (Condition.castPred (.wasKicked .this), _) => true
    | _ => false
  | none => false
-- 9. `Moonstone, Harsh Mistress` preserves optional exile + play-until-end-of-next-turn binding.
#guard Catalog.moonstoneHarshMistress.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .optional .you none (.bind _ (.moveZone .triggerSubject .exile .exile _) (.stack (.mayCastOrPlay (.stepObjects _) _))) .noop _ => true
  | _ => false
-- 10. `The Serpent Society` produces `forEach (.eachPlayer .opponent)` nontoken creature sacrifice.
#guard Catalog.theSerpentSociety.triggeredAbilities.any fun ab =>
  match ab.effect.body with
  | .forEach (.eachPlayer .opponent) _ (.moveZone _ .graveyard .sacrifice _) => true
  | _ => false

-- Phase 9: Zero-alloc `TextScan` (`LowerSlice` UTF-8 & quote-aware scanning),
-- unified `parseConditionWith`, `ManaGrammar` `ManaSpendRestriction.parseOracle?`,
-- `peelTrailingDuration`, and compositional `PrintOracle` round-trip checks.
#guard
  let sl := Parser.LowerSlice.of "Éowyn — \"If a, b\" and Target Creature gets −2/−2"
  sl.dropPrefixLow? "Éowyn — " == some "\"If a, b\" and Target Creature gets −2/−2" &&
  sl.dropSuffixLow? " gets −2/−2" == some "Éowyn — \"If a, b\" and Target Creature" &&
  sl.splitFirstLow? " and " true == some ("Éowyn — \"If a, b\"", "Target Creature gets −2/−2") &&
  sl.splitFirstLow? ", " true == none &&
  sl.splitFirstLow? ", " false == some ("Éowyn — \"If a", "b\" and Target Creature gets −2/−2")
#guard Parser.splitTopLevelList "flying, \"When this enters, draw, then discard\", and haste" ==
  #["flying", "\"When this enters, draw, then discard\"", "haste"]
#guard Parser.stripReminderText "Flying (This creature can't be blocked.) and haste" == "Flying and haste"
#guard Parser.parseChapterHeader "I, II — Draw a card." == some ("I, II", "Draw a card.")
#guard Parser.parseChapterHeader "NotRoman — Draw a card." == none
#guard Parser.parsePTBonus? "+3/−2" == some (3, -2)
#guard Parser.peelTrailingDuration "target creature gets +2/+2 until end of turn" ==
  ("target creature gets +2/+2", some .untilEndOfTurn)
#guard Parser.peelTrailingDuration "it gains flying until your next turn" ==
  ("it gains flying", some (.untilNextTurnOf .you))
#guard Parser.parseConditionWith { mode := .general } "you control a Plains" ==
  Parser.parseCondition "you control a Plains"
#guard (Parser.parseConditionWith { mode := .static } "its power is 3 or less").isSome
#guard Parser.parseStaticCondition? "it targets a creature that was dealt damage this turn" ==
  some (StaticAbility.condTargetsCreature (.history .wasDealtDamageThisTurn))
#guard Parser.parseConditionWith { mode := .instr } "this is the first time this ability has resolved this turn" ==
  some (.turnHistory (.nthResolutionThisTurn 1))
#guard (ManaSpendRestriction.parseOracle? "Spend this mana only to cast creature spells.").isSome
#guard [
  Catalog.bolgOfTheNorth,
  Catalog.doomReignsSupreme,
  Catalog.theMasterOfLakeTown,
  Catalog.klawSonicSubjugator,
  Catalog.cloakAndDaggerEntwined,
  Catalog.belladonnaTook,
  Catalog.namorTheSubMariner,
  Catalog.msMarvelKamalaKhan
].all fun c =>
  match parseOracleCard (renderFullOracle c) with
  | .ok c2 => c == c2
  | .error _ => false

/-! ### Phase 10: `parseTypeLine`, `DiscourseBind` Total Traversals, & Canonical Round-Trips -/

-- `parseTypeLine` rejects unknown subtypes and canonicalizes known subtypes into `Array CardSubtype`.
#guard (parseTypeLine "Creature — Flibbertigibbet").toOption.isNone
#guard (parseTypeLine "Creature — ELF warrior").toOption == some (#[], #[.creature], #[.elf, .warrior])

-- Total `AstFold`/`AstTransform` in `DiscourseBind`: `instrMentionsVar`, `substInstrX`, and
-- `normalizeBoundVars` reach nested `CreateOp`, `MoveMods`, `PermanentOp`, `InstallEffectOp`, and `ForEach`.
#guard Parser.instrMentionsVar ⟨7⟩
  (.create (.tokens .you (.const 1) .elf { attackingPlayer? := some (.stepPlayers ⟨7⟩) }))
#guard Parser.instrMentionsVar ⟨7⟩
  (.permanent (.attach (.stepObjects ⟨7⟩) .this))
#guard Parser.instrMentionsVar ⟨7⟩
  (.moveZone .this (.battlefield .controller) .put { enterCounters := #[(.plusOnePlusOne, .stepMetric .movedCount ⟨7⟩)] })
#guard Parser.substInstrX (.const 4)
  (.create (.tokens .you .chosenX .elf {})) ==
  .create (.tokens .you (.const 4) .elf {})
#guard Parser.substInstrX (.const 3)
  (.moveZone .this (.battlefield .controller) .put { enterCounters := #[(.plusOnePlusOne, .chosenX)] }) ==
  .moveZone .this (.battlefield .controller) .put { enterCounters := #[(.plusOnePlusOne, .const 3)] }

-- `normalizeBoundVars` preserves independent lexical `VarId` scopes inside granted `ActivatedAbility`
-- (`Q, Stacking the Deck` pattern) while normalizing outer `bind` variables sequentially from `0`.
#guard
  let innerGranted : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := {
      body := .bind ⟨9⟩ (Instruction.drawFixed 1)
        (Instruction.ifThen (.stepSucceeded ⟨9⟩) (Instruction.gainLifeFixed 1))
    }
  }
  let outer : Instruction :=
    .bind ⟨5⟩ (Instruction.drawFixed 1)
      (.installEffect (.applyContinuous .untilEndOfTurn (.stepObjects ⟨5⟩)
        (.grantActivated #[innerGranted])))
  let expectedInner : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := {
      body := .bind ⟨0⟩ (Instruction.drawFixed 1)
        (Instruction.ifThen (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 1))
    }
  }
  Parser.normalizeBoundVars outer ==
    .bind ⟨0⟩ (Instruction.drawFixed 1)
      (.installEffect (.applyContinuous .untilEndOfTurn (.stepObjects ⟨0⟩)
        (.grantActivated #[expectedInner])))

-- Canonicalized `ManaProductionSpec` (without `chooseColorPrefix`/`filterPairFormat`) and
-- `CustomTokenSpec` (without `useCardNameShorthand`) round-trip structurally.
#guard [
  "Filter Test\nLand\n{W/B}, {T}: Add {W}{W}, {W}{B}, or {B}{B}.",
  "Color Count Land\nLand\n{T}: Choose a color. Add one mana of that color for each Elf you control.",
  "Lotus Maker\n{2}\nSorcery\nCreate a Lotus token.",
  "Cookie Maker\n{2}\nSorcery\nCreate a Gingerbrute token."
].all fun raw =>
  match parseOracleCard raw with
  | .ok c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok c2 => c == c2
    | .error _ => false
  | .error _ => false

/-! ### Phase 11: `normalizeBoundVars` Outer-Scope Mapping & Parser `ExprFold`/`ExprTransform` -/

-- `normalizeBoundVars` maps outer-scope fields (`cost`, `condition?`, `costReductions`, `tag?`,
-- `pattern`, `interveningIf?`, `effect.targets`) under `trEnv` on nested `ActivatedAbility`,
-- `TriggeredAbility`, and `.queueReflexiveTrigger`; granted abilities reset inner `effect.body`
-- depth to `0`, whereas `.queueReflexiveTrigger` preserves the enclosing `depth` and `env`
-- so outer bound `VarId`s stay α-renamed and unshadowed inside the reflexive body.
#guard
  let innerBody : Instruction :=
    .bind ⟨9⟩ (Instruction.drawFixed 1)
      (Instruction.ifThen (.stepSucceeded ⟨9⟩) (Instruction.gainLifeFixed 1))
  let expectedInnerBody : Instruction :=
    .bind ⟨0⟩ (Instruction.drawFixed 1)
      (Instruction.ifThen (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 1))
  let expectedReflBody : Instruction :=
    .bind ⟨1⟩ (Instruction.drawFixed 1)
      (Instruction.ifThen (.stepSucceeded ⟨1⟩) (Instruction.gainLifeFixed 1))
  let actAb : ActivatedAbility := {
    cost := CostSpec.ofItem (.payLife (.stepMetric .movedCount ⟨5⟩))
    condition? := some (.stepSucceeded ⟨5⟩)
    costReductions := #[{ amount := .stepMetric .movedCount ⟨5⟩ }]
    tag? := some (.equip (some (.sameAs (.stepVar ⟨5⟩))))
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨5⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨5⟩)
      }
      body := innerBody
    }
  }
  let trigAb : TriggeredAbility := {
    word := .when
    pattern := .zoneChange (.sameAs (.stepVar ⟨5⟩)) .any .any
    interveningIf? := some (.stepSucceeded ⟨5⟩)
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨5⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨5⟩)
      }
      body := innerBody
    }
  }
  let outer : Instruction :=
    .bind ⟨5⟩ (Instruction.drawFixed 1) (.seq #[
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[actAb])),
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantTriggered #[trigAb])),
      .queueReflexiveTrigger trigAb,
      .installEffect (.createDelayedTrigger {
        pattern := .zoneChange (.sameAs (.stepVar ⟨5⟩)) .any .any
        effect := { body := .moveZone (.stepObjects ⟨5⟩) .exile .exile {} }
      })
    ])
  let expectedAct : ActivatedAbility := {
    cost := CostSpec.ofItem (.payLife (.stepMetric .movedCount ⟨0⟩))
    condition? := some (.stepSucceeded ⟨0⟩)
    costReductions := #[{ amount := .stepMetric .movedCount ⟨0⟩ }]
    tag? := some (.equip (some (.sameAs (.stepVar ⟨0⟩))))
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨0⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨0⟩)
      }
      body := expectedInnerBody
    }
  }
  let expectedTrig : TriggeredAbility := {
    word := .when
    pattern := .zoneChange (.sameAs (.stepVar ⟨0⟩)) .any .any
    interveningIf? := some (.stepSucceeded ⟨0⟩)
    effect := {
      targets := TargetSpec.single {
        domain := .object .battlefield (.sameAs (.stepVar ⟨0⟩))
        count := .upToX
        xBound? := some (.stepMetric .movedCount ⟨0⟩)
      }
      body := expectedInnerBody
    }
  }
  let expectedReflTrig : TriggeredAbility := {
    expectedTrig with
    effect := { expectedTrig.effect with body := expectedReflBody }
  }
  Parser.normalizeBoundVars outer ==
    .bind ⟨0⟩ (Instruction.drawFixed 1) (.seq #[
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[expectedAct])),
      .installEffect (.applyContinuous .untilEndOfTurn .this (.grantTriggered #[expectedTrig])),
      .queueReflexiveTrigger expectedReflTrig,
      .installEffect (.createDelayedTrigger {
        pattern := .zoneChange (.sameAs (.stepVar ⟨0⟩)) .any .any
        effect := { body := .moveZone (.stepObjects ⟨0⟩) .exile .exile {} }
      })
    ])

/-! ### Phase 19: Live-Catalog Silent Parser Drops, `DiscourseBind` Reflexive α-Renaming & Total Parser Walkers -/

-- 1. Live `Cloak and Dagger, Entwined`: pushes both target slots (mandatory opponent + up-to-1 creature they control)
--    and preserves optional choice between exiling a nonland hand card or the chosen creature until leaving.
#guard
  match Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]? with
  | some ab =>
    ab.effect.targets.slots.size == 2 &&
    ab.effect.targets.slots[0]!.count == .exact 1 &&
    ab.effect.targets.slots[1]!.count == .upTo 1 &&
    (match ab.effect.targets.slots[1]!.domain with
     | .object .battlefield (.all ps) =>
       ps.contains (.hasType .creature) &&
         ps.contains (.controlledBy { relation := .opponent, pred := .matchesExpr (.target 0) })
     | _ => false) &&
    (match ab.effect.body with
     | .seq #[
         .player (.reveal (.target 0) (.inZones (.handOf (.target 0)) .anyObject) none),
         .optional .you none
           (.moveZone (.union #[.inZones (.handOf (.target 0)) (.all #[.not (.hasType .land), .isKind .card]), .target 1])
             .exile .exile { choice? := some _, exileUntilSourceLeaves := true, .. })
           .noop _] => true
     | _ => false)
  | none => false

-- 2. Live `Namor the Sub-Mariner`: preserves `manaSymbolColor? := some .blue` on `.castSpell`.
#guard
  Catalog.namorTheSubMariner.triggeredAbilities.any fun ab =>
    match ab.pattern with
    | .castSpell _ _ _ _ _ _ _ (some .blue) => true
    | _ => false

-- 3. Live `Occult Epiphany`: parses `.cardTypeCount` bound strictly to the discard step (excluding draw).
#guard
  match Catalog.occultEpiphany.spellEffect with
  | some eff =>
    match eff.body with
    | .seq #[
        .player (.drawCards .you .chosenX),
        .bind v (.moveZone _ .graveyard .discard _)
          (.create (.tokens .you (.cardTypeCount (.stepObjects v')) tok _))] =>
      v == v' && tok == .spirit
    | _ => false
  | none => false

-- 4. Live `Iron Fist, Living Weapon` and `Red Hulk`: `"any other target"` preserves `.otherThan .this`.
#guard
  let ironFistOk := Catalog.ironFistLivingWeapon.triggeredAbilities.any fun ab =>
    match ab.effect.body with
    | .installEffect (.applyContinuous _ _ (.grantActivated abs)) =>
      abs.any (fun a => a.effect.targets == TargetSpec.single { domain := .anyTarget (.otherThan .this) })
    | _ => false
  let redHulkOk := Catalog.redHulk.triggeredAbilities.any fun ab =>
    match ab.effect.body with
    | .seq #[_, .queueReflexiveTrigger refl] =>
      refl.effect.targets == TargetSpec.single { domain := .anyTarget (.otherThan .this) }
    | _ => false
  ironFistOk && redHulkOk

-- 5. Live `Salt Vampire`: binds exile inside `.optional` and gates opponent draw on `.stepSucceeded`.
#guard
  Catalog.saltVampire.triggeredAbilities.any fun ab =>
    match ab.effect.body with
    | .seq #[
        .player (.reveal (.target 0) _ _),
        .optional .you none
          (.bind v (.moveZone _ .exile .exile _)
            (.ifCond (.stepSucceeded v') (.player (.drawCards (.target 0) (.const 1))) .noop))
          .noop _] => v == v'
    | _ => false

-- 6. Live Plan enchantments honor CR 608.2c order (plan counter placed LAST, not reordered to front).
#guard [
  Catalog.doomReignsSupreme,
  Catalog.rewriteHistory,
  Catalog.constructACosmicCube,
  Catalog.robotDomination
].all fun c =>
  match (c.triggeredAbilities[0]?.map (·.effect.body) : Option Instruction) with
  | some (.seq steps) =>
    match steps.back? with
    | some (.permanent (.modifyCounters (.put .plan (.const 1)) .this none)) => true
    | _ => false
  | _ => false

-- 7. `tryFoldPostStepModifier?` non-token delayed fallback preserves sacrifice vs exile,
--    end-of-combat vs end-step, and `unless` (cost payment & condition).
#guard
  let parseSpell (text : String) : Option Instruction :=
    (parseOracleCard s!"P19 Test\n\{2}\nSorcery\n{text}").toOption.bind (·.spellEffect.map (·.body))
  let sacEnd := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at the beginning of the next end step."
  let exEoc := parseSpell "Return target creature card from your graveyard to the battlefield. Exile it at end of combat."
  let sacEoc := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at end of combat."
  let sacUnlessPay := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at the beginning of the next end step unless you pay {2}."
  let sacUnlessCond := parseSpell "Return target creature card from your graveyard to the battlefield. Sacrifice it at the beginning of the next end step unless you control an artifact."
  (match sacEnd with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepEachEndStep, effect := { targets := _, body := .moveZone _ .graveyard .sacrifice _ }, .. })]) => true
   | _ => false) &&
  (match exEoc with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepBegins .endOfCombat (.player .any), effect := { targets := _, body := .moveZone _ .exile .exile _ }, .. })]) => true
   | _ => false) &&
  (match sacEoc with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepBegins .endOfCombat (.player .any), effect := { targets := _, body := .moveZone _ .graveyard .sacrifice _ }, .. })]) => true
   | _ => false) &&
  (match sacUnlessPay with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepEachEndStep, effect := { targets := _, body := .unlessPays .you _ (.moveZone _ .graveyard .sacrifice _) }, .. })]) => true
   | _ => false) &&
  (match sacUnlessCond with
   | some (.seq #[_, .installEffect (.createDelayedTrigger { pattern := .stepEachEndStep, effect := { targets := _, body := .ifCond (.not (.exists _)) (.moveZone _ .graveyard .sacrifice _) .noop }, .. })]) => true
   | _ => false)

-- 8. `peelActivatedRestrictions` conjoins multiple activation conditions (including Boast + extra restriction).
#guard
  let multiCond := (parseOracleCard "P19 Act\n{1}\nArtifact\n{T}: Draw a card. Activate only during your turn. Activate only if you control a creature.").toOption
  let boastCond := (parseOracleCard "P19 Boast\n{1}\nCreature — Warrior\n2/2\nBoast — {1}: Draw a card. Activate only if you control an artifact.").toOption
  (match (multiCond.bind (·.activatedAbilities[0]?.bind (·.condition?)) : Option Condition) with
   | some (.all cs) => cs.contains .isYourTurn && cs.size == 2
   | _ => false) &&
  (match boastCond.bind (·.activatedAbilities[0]?) with
   | some ab =>
     ab.isBoast &&
       match ab.condition? with
       | some (.all cs) => cs.size == 3
       | _ => false
   | none => false)

-- 9. `parseDurOrDefault` maps `"for as long as you control this permanent"` to `.whileControlledBy .this .you`.
#guard
  match (parseOracleCard "P19 Ctrl\n{2}{U}\nEnchantment\nWhen this enchantment enters, gain control of target creature for as long as you control this permanent.").toOption with
  | some c =>
    match (c.triggeredAbilities[0]?.map (·.effect.body) : Option Instruction) with
    | some (.installEffect (.applyContinuous (.whileControlledBy .this .you) (.target 0) (.gainControl .you))) => true
    | _ => false
  | none => false

-- 10. `DiscourseBind.normalizeBoundVars` preserves outer bound `VarId` α-renaming across
--     `.queueReflexiveTrigger` and prevents inner `.bind` shadowing of outer variables.
#guard
  let outer : Instruction :=
    .bind ⟨7⟩ (Instruction.drawFixed 1)
      (.queueReflexiveTrigger {
        word := .when
        pattern := .thisEnters
        effect := {
          body := .bind ⟨7⟩ (.moveZone (.stepObjects ⟨7⟩) .exile .exile {})
            (.ifCond (.stepSucceeded ⟨7⟩) (.player (.drawCards .you (.const 1))) .noop)
        }
      })
  let expected : Instruction :=
    .bind ⟨0⟩ (Instruction.drawFixed 1)
      (.queueReflexiveTrigger {
        word := .when
        pattern := .thisEnters
        effect := {
          body := .bind ⟨1⟩ (.moveZone (.stepObjects ⟨0⟩) .exile .exile {})
            (.ifCond (.stepSucceeded ⟨1⟩) (.player (.drawCards .you (.const 1))) .noop)
        }
      })
  Parser.normalizeBoundVars outer == expected

-- 11. Migrated total parser walkers cover all AST constructors (`.applyReplacement`, nested `.ifCond`/`.optional`,
--     `.cmp`, `.not`, `.any`, `.all`).
#guard
  let patched := Parser.patchInstrDur (.untilNextTurnOf .you)
    (.ifCond .isYourTurn
      (.optional .you none
        (.installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self none))) .noop)
      (.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1)))))
  let patchOk :=
    patched ==
      .ifCond .isYourTurn
        (.optional .you none
          (.installEffect (.applyReplacement (.untilNextTurnOf .you) (.preventDamage .self none))) .noop)
        (.installEffect (.applyContinuous (.untilNextTurnOf .you) .this (.modifyPT (.const 1) (.const 1))))
  let mentionsThisOk :=
    Parser.condMentionsThis (.cmp .ge (.objectStat .power .this) (.const 4)) &&
      !Parser.condMentionsThis (.cmp .ge (.playerMetric .life .you) (.const 10))
  let pwOk :=
    Parser.predHasPlaneswalker (.any #[.hasType .creature, .hasType .planeswalker]) &&
      !Parser.predHasPlaneswalker (.not (.hasType .planeswalker)) &&
      !Parser.predHasPlaneswalker (.all #[.hasType .creature, .not (.hasType .planeswalker)]) &&
      !Parser.predHasPlaneswalker (.all #[.hasType .creature, .attachedTo (.inZones .battlefield (.hasType .planeswalker))])
  let nonPwFightOk :=
    match Parser.parseEffectComp
        "Target creature you control deals damage equal to its power to target non-planeswalker creature an opponent controls." with
    | some eff =>
      match eff.body with
      | .damage (.fight (.target 0) (.target 1) true) => true
      | _ => false
    | none => false
  let castPredOk :=
    Parser.condHasCastPred (.not (.any #[.isYourTurn, .castPred .wasKicked])) &&
      !Parser.condHasCastPred (.not .isYourTurn)
  let animOk :=
    Parser.keepTypesOnAnim (.all #[
      .modifyTypes { mode := .set, types := #[.creature] },
      .modifyPT (.const 2) (.const 2)
    ]) == .all #[
      .modifyTypes { mode := .add, types := #[.creature] },
      .modifyPT (.const 2) (.const 2)
    ]
  patchOk && mentionsThisOk && pwOk && nonPwFightOk && castPredOk && animOk

/-! ### Phase 21: Live-Catalog Silent Parser Drops, Discourse Bindings & Canonical `renderFullOracle` Guards -/

-- 1. Live `Hawkeye, Master Marksman`: preserves leading optional `{1}` up to three times +
--    CR 603.12 reflexive modal trigger (`maxModes := .eventAmount`, 3 modes).
#guard
  match Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .optional .you (some cost) (.queueReflexiveTrigger refl) .noop 3 =>
      cost == CostSpec.ofGeneric 1 &&
        match refl.effect.body with
        | .chooseModes ms => ms.minModes == .const 0 && ms.maxModes == .eventAmount && ms.modes.size == 3
        | _ => false
    | _ => false
  | none => false

-- 2. Live `Night Nurse, Healer of Heroes`: models `"was put there from anywhere this turn"` via
--    `ObjectHistoryPred.putIntoGraveyardFromAnywhereThisTurn` (not `.anyObject`).
#guard
  match Catalog.nightNurseHealerOfHeroes.triggeredAbilities[0]? with
  | some ab =>
    match (ab.effect.targets.slots[0]?.map (·.domain) : Option TargetDomain) with
    | some (.object _ (.all ps)) => ps.contains (.history .putIntoGraveyardFromAnywhereThisTurn)
    | _ => false
  | none => false

-- 3. Live `Commander Spock`: preserves the revealed-card `VarId` across the intermediate land-drop
--    `ifCond` so the final `"still on top of your library"` check references `v0` (not a later `VarId`).
#guard
  match Catalog.commanderSpock.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .bind v0 (.player (.inspectLibrary ..)) (.seq steps) =>
      match steps.back? with
      | some (.ifCond (.exists (.filter (.topOfLibrary .you (.const 1)) (.sameAs (.stepVar v'))))
          (.player (.drawCards .you (.const 1))) .noop) =>
        v' == v0
      | _ => false
    | _ => false
  | none => false

-- 4. Live `Rules of Acquisition` Mode 1: binds prior controller via `stepPlayers` before control changes
--    so `"That opponent draws three cards."` does not evaluate `.controllerOf (.target 0)` after gain-control.
#guard
  match Catalog.rulesOfAcquisition.spellEffect.bind (·.modalSpec?) with
  | some ms =>
    match (ms.modes[0]?.map (·.body) : Option Instruction) with
    | some (.bind v (.installEffect (.applyContinuous .indefinite (.target 0) (.gainControl .you)))
        (.player (.drawCards (.stepPlayers v') (.const 3)))) => v == v'
    | _ => false
  | none => false

-- 5. Live `Jace, Multiverse Architect`: parses `"can't attack Jaces you control"` with `includePlayer := false`
--    and renders clean `"put a card from your hand"` / `"can't attack Jace planeswalkers"`.
#guard
  let astOk :=
    match Catalog.jaceMultiverseArchitect.triggeredAbilities[0]? with
    | some ab =>
      match ab.effect.body with
      | .unlessPays _ _ (.installEffect (.applyRule .untilEndOfTurn
          (.combat (.cantAttackPlayer _ _ (some _) false)))) => true
      | _ => false
    | none => false
  let txt := renderFullOracle Catalog.jaceMultiverseArchitect
  astOk &&
    txt.contains "Put a card from your hand" && !txt.contains "put a from" &&
    txt.contains "can't attack Jace planeswalkers" && !txt.contains "you or Jace"

-- 6. Live `Winter, Tormented Loner`: emits CR 603.12 `Instruction.queueReflexiveTrigger` even for
--    untargeted non-modal `"When you do,"`.
#guard
  match Catalog.winterTormentedLoner.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .optional .you (some _) (.queueReflexiveTrigger _) .noop 1 => true
    | _ => false
  | none => false

-- 7. Live `Ant-Man's Army`: marks `"create a Food token or a Treasure token"` with `chooseAtResolution := true`
--    so the choice happens on resolution rather than trigger announcement (CR 603.3c / 608.2d).
#guard
  match Catalog.antManSArmy.triggeredAbilities[0]? with
  | some ab =>
    match ab.effect.body with
    | .chooseModes ms => ms.chooseAtResolution && ms.modes.size == 2
    | _ => false
  | none => false

-- 8. Live `The Super Hero Civil War` Chapter III: emits `.distinct` cross-slot constraint between
--    slots 0 and 1 instead of `.otherThan .this` on slot 1.
#guard
  match Catalog.theSuperHeroCivilWar.triggeredAbilities[2]? with
  | some ab =>
    let ts := ab.effect.targets
    ts.slots.size == 2 &&
      ts.crossSlotConstraints.any (fun c => c.relation == .distinct && c.slots == #[0, 1]) &&
      match ts.slots[1]!.domain with
      | .object _ (.all ps) => !ps.contains (.otherThan .this)
      | .object _ p => p != .otherThan .this
      | _ => true
  | none => false

-- 9. Live `Windcrag Siege`: parses the Mardu attack-trigger doubling static ability into `staticAbilities`
--    and preserves it in `renderFullOracle`.
#guard
  let hasMarduStatic := Catalog.windcragSiege.staticAbilities.any fun sa =>
    match sa with
    | .ruleModifying (some (.exists (.filter .this (.chosenAnchorIs "Mardu"))))
        (.trigger (.extraTrigger _ 1 (some (.attackedWith _ 1)))) => true
    | _ => false
  let txt := renderFullOracle Catalog.windcragSiege
  hasMarduStatic && txt.contains "Mardu — " && txt.contains "attacking causes a triggered ability"

-- 10. Live `Extrapolate the Impossible`: preserves opponent chooser in `InspectLibrarySpec.chooser`
--     and renders `"chooses one of them"`.
#guard
  let astOk :=
    match Catalog.extrapolateTheImpossible.spellEffect.map (·.body) with
    | some (.optional .you none (.player (.inspectLibrary spec)) .noop _) => spec.chooser == .opponents
    | some (.player (.inspectLibrary spec)) => spec.chooser == .opponents
    | _ => false
  astOk && (renderFullOracle Catalog.extrapolateTheImpossible).contains "chooses one of them"

-- 11. Live `renderFullOracle` formatting & structural round-trip parity across all Phase 21 cards.
#guard
  let tolianTxt := renderFullOracle Catalog.tolianSoranNexusObsessed
  let doorTxt := renderFullOracle Catalog.doorOfDestinies
  let farragutTxt := renderFullOracle Catalog.uSSFarragutBoldExplorer
  let allRoundTrip := [
    Catalog.hawkeyeMasterMarksman,
    Catalog.nightNurseHealerOfHeroes,
    Catalog.commanderSpock,
    Catalog.rulesOfAcquisition,
    Catalog.jaceMultiverseArchitect,
    Catalog.winterTormentedLoner,
    Catalog.antManSArmy,
    Catalog.theSuperHeroCivilWar,
    Catalog.windcragSiege,
    Catalog.extrapolateTheImpossible,
    Catalog.tolianSoranNexusObsessed,
    Catalog.doorOfDestinies,
    Catalog.uSSFarragutBoldExplorer
  ].all fun c =>
    match parseOracleCard (renderFullOracle c) with
    | .ok c2 => c == c2
    | .error _ => false
  tolianTxt.contains "-X/-X until end of turn, where X is" && !tolianTxt.contains "+0 minus" &&
    doorTxt.contains "a spell of the chosen type" && !doorTxt.contains "spell spell" &&
    doorTxt.contains "As this permanent enters, choose a creature type." &&
    farragutTxt.contains "put a creature card from your hand" && !farragutTxt.contains "put a from" &&
    allRoundTrip

-- Committed Enchant and spell-cost failures in `parseCoreStaticRules` return `none`
-- without falling through into later play/board/replacement static rules.
#guard
  (Parser.parseCoreStaticRules
    "This spell costs less to cast except the first one you draw in each of your draw steps").isNone &&
  (Parser.parseCoreStaticRules
    "Enchant you can't lose the game and your opponents can't win the game").isNone &&
  (Parser.parseCoreStaticRules "Enchant creature").isNone

end Mtg.Engine.Tests



