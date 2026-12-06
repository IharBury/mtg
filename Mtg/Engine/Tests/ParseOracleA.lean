import Mtg.Engine.Tests.Builders
import Mtg.Engine.Catalog

/-!
# Oracle parser checks (Part A)

`#guard` regression tests for `OracleNorm` decoration stripping and core
`parseOracleCard` unit cases. Kept catalog-set-free so elaboration runs in
parallel with set catalog modules.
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


end Mtg.Engine.Tests
