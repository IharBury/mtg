import Mtg.Engine.Card.Ability

/-!
# Token specifications & canonical token constructors (CR 111, 707.9)

Smart constructors, `ToOracle` rendering, and regression guards for the unified
`TokenSpec` (`PredefinedToken`, `CustomTokenSpec`, `CopyModification`) defined
in `Mtg/Engine/Card/Ability.lean`, with token abilities represented directly as
mutual `GrantedAbility` values.
-/

namespace Mtg.Engine

namespace PredefinedToken

def name : PredefinedToken → String
  | .treasure => "Treasure"
  | .gold => "Gold"
  | .walker => "Walker"
  | .food => "Food"
  | .clue => "Clue"
  | .blood => "Blood"
  | .powerstone => "Powerstone"
  | .incubator => "Incubator"
  | .map => "Map"
  | .junk => "Junk"
  | .lander => "Lander"
  | .mutagen => "Mutagen"
  | .vibranium => "Vibranium"
  | .heartwood => "Heartwood"
  | .cursedRole => "Cursed Role"
  | .monsterRole => "Monster Role"
  | .royalRole => "Royal Role"
  | .sorcererRole => "Sorcerer Role"
  | .virtuousRole => "Virtuous Role"
  | .wickedRole => "Wicked Role"
  | .youngHeroRole => "Young Hero Role"
  | .questingRole => "Questing Role"
  | .shard => "Shard"

def oracleNoun (p : PredefinedToken) : String :=
  s!"{p.name} token"

def ofOracle? (s : String) : Option PredefinedToken :=
  match s.trimAscii.copy.map Char.toLower with
  | "treasure" => some .treasure
  | "gold" => some .gold
  | "walker" => some .walker
  | "food" => some .food
  | "clue" => some .clue
  | "blood" => some .blood
  | "powerstone" => some .powerstone
  | "incubator" => some .incubator
  | "map" => some .map
  | "junk" => some .junk
  | "lander" => some .lander
  | "mutagen" => some .mutagen
  | "vibranium" => some .vibranium
  | "heartwood" => some .heartwood
  | "cursed role" => some .cursedRole
  | "monster role" => some .monsterRole
  | "royal role" => some .royalRole
  | "sorcerer role" => some .sorcererRole
  | "virtuous role" => some .virtuousRole
  | "wicked role" => some .wickedRole
  | "young hero role" => some .youngHeroRole
  | "questing role" => some .questingRole
  | "shard" => some .shard
  | _ => none

/-- All CR 111.10a–x predefined tokens in exact Comprehensive Rules order. -/
def cr111_10All : Array PredefinedToken := #[
  .treasure, .food, .gold, .walker, .shard, .clue, .blood, .powerstone,
  .incubator, .cursedRole, .monsterRole, .royalRole, .sorcererRole,
  .virtuousRole, .wickedRole, .youngHeroRole, .map, .junk, .lander,
  .mutagen, .vibranium, .heartwood
]

/-- True iff `p` is one of the predefined Role Aura tokens (CR 111.10j–r / 303.7). -/
def isRole : PredefinedToken → Bool
  | .cursedRole | .monsterRole | .royalRole | .sorcererRole | .virtuousRole | .wickedRole
  | .youngHeroRole | .questingRole => true
  | _ => false

end PredefinedToken

namespace NamedCardToken

def name : NamedCardToken → String
  | .akromaAngelOfWrath => "Akroma, Angel of Wrath"
  | .scrybSprites => "Scryb Sprites"
  | .lordOfThePit => "Lord of the Pit"
  | .baneslayerAngel => "Baneslayer Angel"
  | .giantBadger => "Giant Badger"
  | .blackLotus => "Black Lotus"
  | .ferozsBan => "Feroz's Ban"
  | .mutavault => "Mutavault"
  | .lorthosTheTidemaker => "Lorthos, the Tidemaker"
  | .manaConfluence => "Mana Confluence"
  | .eleshNornMotherOfMachines => "Elesh Norn, Mother of Machines"
  | .jinGitaxiasProgressTyrant => "Jin-Gitaxias, Progress Tyrant"
  | .sheoldredTheApocalypse => "Sheoldred, the Apocalypse"
  | .urabraskHereticPraetor => "Urabrask, Heretic Praetor"
  | .vorinclexMonstrousRaider => "Vorinclex, Monstrous Raider"
  | .ebonPraetor => "Ebon Praetor"
  | .tarmogoyf => "Tarmogoyf"
  | .spellgorgerWeird => "Spellgorger Weird"

def oracleNoun (c : NamedCardToken) : String :=
  s!"{c.name} token"

def ofOracle? (s : String) : Option NamedCardToken :=
  match s.trimAscii.copy.map Char.toLower with
  | "akroma, angel of wrath" => some .akromaAngelOfWrath
  | "scryb sprites" => some .scrybSprites
  | "lord of the pit" => some .lordOfThePit
  | "baneslayer angel" => some .baneslayerAngel
  | "giant badger" => some .giantBadger
  | "black lotus" => some .blackLotus
  | "feroz's ban" => some .ferozsBan
  | "mutavault" => some .mutavault
  | "lorthos, the tidemaker" => some .lorthosTheTidemaker
  | "mana confluence" => some .manaConfluence
  | "elesh norn, mother of machines" => some .eleshNornMotherOfMachines
  | "jin-gitaxias, progress tyrant" => some .jinGitaxiasProgressTyrant
  | "sheoldred, the apocalypse" => some .sheoldredTheApocalypse
  | "urabrask, heretic praetor" => some .urabraskHereticPraetor
  | "vorinclex, monstrous raider" => some .vorinclexMonstrousRaider
  | "ebon praetor" => some .ebonPraetor
  | "tarmogoyf" => some .tarmogoyf
  | "spellgorger weird" => some .spellgorgerWeird
  | _ => none

end NamedCardToken

namespace NamedConjuredCard

def name : NamedConjuredCard → String
  | .moxRuby => "Mox Ruby"
  | .moxEmerald => "Mox Emerald"
  | .moxPearl => "Mox Pearl"
  | .moxSapphire => "Mox Sapphire"
  | .moxJet => "Mox Jet"
  | .ancestralRecall => "Ancestral Recall"
  | .blackLotus => "Black Lotus"
  | .timetwister => "Timetwister"
  | .timeWalk => "Time Walk"
  | .fblthpTheLost => "Fblthp, the Lost"
  | .stabWound => "Stab Wound"
  | .foodFight => "Food Fight"
  | .chitterspitter => "Chitterspitter"
  | .sigardianEvangel => "Sigardian Evangel"
  | .bloodArtist => "Blood Artist"
  | .lightningBolt => "Lightning Bolt"
  | .midnightClock => "Midnight Clock"
  | .deathOfAThousandStings => "Death of a Thousand Stings"
  | .lethalSting => "Lethal Sting"
  | .stingingShot => "Stinging Shot"
  | .gunk => "Gunk"

def ofOracle? (s : String) : Option NamedConjuredCard :=
  match s.trimAscii.copy.map Char.toLower with
  | "mox ruby" => some .moxRuby
  | "mox emerald" => some .moxEmerald
  | "mox pearl" => some .moxPearl
  | "mox sapphire" => some .moxSapphire
  | "mox jet" => some .moxJet
  | "ancestral recall" => some .ancestralRecall
  | "black lotus" => some .blackLotus
  | "timetwister" => some .timetwister
  | "time walk" => some .timeWalk
  | "fblthp, the lost" => some .fblthpTheLost
  | "stab wound" => some .stabWound
  | "food fight" => some .foodFight
  | "chitterspitter" => some .chitterspitter
  | "sigardian evangel" => some .sigardianEvangel
  | "blood artist" => some .bloodArtist
  | "lightning bolt" => some .lightningBolt
  | "midnight clock" => some .midnightClock
  | "death of a thousand stings" => some .deathOfAThousandStings
  | "lethal sting" => some .lethalSting
  | "stinging shot" => some .stingingShot
  | "gunk" => some .gunk
  | _ => none

end NamedConjuredCard

namespace ConjureSpec

def oraclePhrase : ConjureSpec → String
  | .namedCard c => s!"a card named {c.name}"
  | .powerNine => "the Power Nine"
  | .randomOf cs =>
    let names := cs.toList.map NamedConjuredCard.name
    let joined := match names.reverse with
      | [] => ""
      | [a] => a
      | [b, a] => s!"{a} or {b}"
      | last :: revRest => s!"{String.intercalate ", " revRest.reverse}, or {last}"
    s!"a card named {joined} at random"

end ConjureSpec

namespace NamedCopyCard

def name : NamedCopyCard → String
  | .disenchant => "Disenchant"
  | .braingeyser => "Braingeyser"
  | .terror => "Terror"
  | .shivanDragon => "Shivan Dragon"
  | .regrowth => "Regrowth"
  | .blackLotus => "Black Lotus"
  | .abruptDecay => "Abrupt Decay"
  | .blightning => "Blightning"
  | .bloodbraidElf => "Bloodbraid Elf"
  | .lightningBolt => "Lightning Bolt"
  | .lilianaOfTheVeil => "Liliana of the Veil"
  | .tarmogoyf => "Tarmogoyf"
  | .emrakulThePromisedEnd => "Emrakul, the Promised End"
  | .colossalDreadmaw => "Colossal Dreadmaw"

def ofOracle? (s : String) : Option NamedCopyCard :=
  match s.trimAscii.copy.map Char.toLower with
  | "disenchant" => some .disenchant
  | "braingeyser" => some .braingeyser
  | "terror" => some .terror
  | "shivan dragon" => some .shivanDragon
  | "regrowth" => some .regrowth
  | "black lotus" => some .blackLotus
  | "abrupt decay" => some .abruptDecay
  | "blightning" => some .blightning
  | "bloodbraid elf" => some .bloodbraidElf
  | "lightning bolt" => some .lightningBolt
  | "liliana of the veil" => some .lilianaOfTheVeil
  | "tarmogoyf" => some .tarmogoyf
  | "emrakul, the promised end" => some .emrakulThePromisedEnd
  | "colossal dreadmaw" => some .colossalDreadmaw
  | _ => none

end NamedCopyCard

namespace GrantedAbility

/-- `Toxic n` (CR 702.164). -/
def toxic (n : Nat) : GrantedAbility :=
  .keyword (.toxic n)

/-- `"This token can't block"` (CR 509.1b). -/
def cantBlock : GrantedAbility :=
  .static (.ruleModifying none (.combat (.cantBlock .self none)))

/-- `"This token attacks each combat if able"` (CR 508.1d). -/
def attacksEachCombatIfAble : GrantedAbility :=
  .static (.ruleModifying none (.combat (.attacksEachCombatIfAble .self)))

/-- `"This token can't be blocked by more than n creature(s)"` (CR 509.1b). -/
def cantBeBlockedByMoreThan (n : Nat) : GrantedAbility :=
  .static (.ruleModifying none (.combat (.maxBlockers .self n)))

/-- `"Equipped creature gets +power/+toughness"` (CR 301.5). -/
def equippedCreatureGets (power toughness : Int) : GrantedAbility :=
  .static (.continuous none ObjectFilter.equippedCreature
    (.modifyPT (.const power) (.const toughness)))

/-- `Equip {generic}` (CR 702.6a). -/
def equipGeneric (generic : Nat) : GrantedAbility :=
  .activated {
    cost := CostSpec.ofGeneric generic
    effect := {
      targets := .creatureYouControl
      body := .permanent (.attach .this (.target 0))
    }
    timing := .sorcery
    tag? := some (.equip none)
  }

/-- `"{T}, Sacrifice this token: Add <amount> mana of any one color."` -/
def tapSacrificeAddAnyOneColor (amount : Nat := 1) : GrantedAbility :=
  .activated {
    cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
    effect := {
      body := .player (.addMana .you { spec := .oneOf .anyColor (.const (Int.ofNat amount)) })
    }
  }

/-- `"{generic}, {T}, Sacrifice this token: You gain <life> life."` -/
def tapSacrificeGainLife (generic life : Nat) : GrantedAbility :=
  .activated {
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric generic), .tapSelf, .sacrifice (.exact 1) .self]
    effect := {
      body := .life (.gain .you (.const (Int.ofNat life)))
    }
  }

/-- `"{generic}: This token can't be blocked this turn except by creatures with haste."` -/
def payGenericCantBeBlockedExceptHaste (generic : Nat) : GrantedAbility :=
  .activated {
    cost := CostSpec.ofGeneric generic
    effect := {
      body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.applyRule (.combat (.cantBeBlockedBy .self (.not (.hasKeyword (.simple .haste)))))))
    }
  }

/-- `"[-cost]: Surveil n."` (CR 606). -/
def loyaltyMinusSurveil (cost n : Nat) : GrantedAbility :=
  .activated {
    cost := CostSpec.ofItem (.loyalty (.minus cost))
    timing := .loyalty
    effect := {
      body := .player (.surveil .you (.const (Int.ofNat n)))
    }
  }

/-- `"[-cost]: Draw n card(s)."` (CR 606). -/
def loyaltyMinusDraw (cost n : Nat) : GrantedAbility :=
  .activated {
    cost := CostSpec.ofItem (.loyalty (.minus cost))
    timing := .loyalty
    effect := {
      body := .player (.drawCards .you (.const (Int.ofNat n)))
    }
  }

/-- `"Whenever this token attacks, you may mill n card(s)."` -/
def onAttackMayMill (n : Nat) : GrantedAbility :=
  .triggered {
    word := .whenever
    pattern := .thisAttacks
    effect := {
      body := .optional .you none
        (.moveZone (.topOfLibrary .you (.const (Int.ofNat n))) .graveyard .mill) .noop
    }
  }

/-- `"Whenever this token attacks, destroy target land."` -/
def onAttackDestroyTargetLand : GrantedAbility :=
  .triggered {
    word := .whenever
    pattern := .thisAttacks
    effect := {
      targets := .land
      body := .moveZone (.target 0) .graveyard .destroy
    }
  }

/-- `"Whenever you gain life, put n +1/+1 counter(s) on this token."` -/
def onGainLifePutPlusOne (n : Nat := 1) : GrantedAbility :=
  .triggered {
    word := .whenever
    pattern := .gainLife .you
    effect := {
      body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this)
    }
  }

/-- `"Whenever a land you control enters, put n +1/+1 counter(s) on this token."` -/
def onLandYouControlEntersPutPlusOne (n : Nat := 1) : GrantedAbility :=
  .triggered {
    word := .whenever
    pattern := .landYouControlEnters
    effect := {
      body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this)
    }
  }

end GrantedAbility

namespace TokenSpec

-- CR 111.10a–x predefined token shortcuts.
def treasure : TokenSpec := .predefined .treasure #[]
def food : TokenSpec := .predefined .food #[]
def gold : TokenSpec := .predefined .gold #[]
def walker : TokenSpec := .predefined .walker #[]
def shard : TokenSpec := .predefined .shard #[]
def clue : TokenSpec := .predefined .clue #[]
def blood : TokenSpec := .predefined .blood #[]
def powerstone : TokenSpec := .predefined .powerstone #[]
def incubator : TokenSpec := .predefined .incubator #[]
def cursedRole : TokenSpec := .predefined .cursedRole #[]
def monsterRole : TokenSpec := .predefined .monsterRole #[]
def royalRole : TokenSpec := .predefined .royalRole #[]
def sorcererRole : TokenSpec := .predefined .sorcererRole #[]
def virtuousRole : TokenSpec := .predefined .virtuousRole #[]
def wickedRole : TokenSpec := .predefined .wickedRole #[]
def youngHeroRole : TokenSpec := .predefined .youngHeroRole #[]
def map : TokenSpec := .predefined .map #[]
def junk : TokenSpec := .predefined .junk #[]
def lander : TokenSpec := .predefined .lander #[]
def mutagen : TokenSpec := .predefined .mutagen #[]
def vibranium : TokenSpec := .predefined .vibranium #[]
def heartwood : TokenSpec := .predefined .heartwood #[]

/-- Helper for standard fixed-P/T custom creature tokens. -/
def creature (subtypes : Array CardSubtype) (power toughness : Int)
    (colors : ColorSet := ColorSet.empty)
    (keywords : Array KeywordAbility := #[])
    (types : Array CardType := #[.creature])
    (supertypes : Array Supertype := #[])
    (name? : Option String := none)
    (abilities : Array GrantedAbility := #[]) : TokenSpec :=
  .custom {
    name?, supertypes, types, subtypes, colors
    power? := some (.const power)
    toughness? := some (.const toughness)
    keywords, abilities
  }

/-- CR 702.92a: 0/0 black Phyrexian Germ creature token created by living weapon. -/
def phyrexianGerm : TokenSpec :=
  creature #[.phyrexian, .germ] 0 0 (ColorSet.singleton .black)

/-- CR 702.135a: 1/1 white and black Spirit creature token with flying created by afterlife. -/
def afterlifeSpirit : TokenSpec :=
  creature #[.spirit] 1 1 { white := true, black := true } #[Keyword.flying]

/-- CR 702.182a: 1/1 colorless Hero creature token created by job select. -/
def jobSelectHero : TokenSpec :=
  creature #[.hero] 1 1 ColorSet.empty

/-- CR 702.163a: 2/2 red Rebel creature token created by For Mirrodin!. -/
def forMirrodinRebel : TokenSpec :=
  creature #[.rebel] 2 2 (ColorSet.singleton .red)

/-- CR 702.123a: 1/1 colorless Servo artifact creature token created by fabricate. -/
def fabricateServo : TokenSpec :=
  creature #[.servo] 1 1 ColorSet.empty (types := #[.artifact, .creature])

/-- CR 702.181a: 1/1 red Warrior creature token created by mobilize. -/
def mobilizeWarrior : TokenSpec :=
  creature #[.warrior] 1 1 (ColorSet.singleton .red)

-- Canonical custom token definitions (CR 111.3 / 111.11).
def humanSoldier : TokenSpec :=
  creature #[.human, .soldier] 1 1 (ColorSet.singleton .white)

def wolf : TokenSpec :=
  creature #[.wolf] 2 2 (ColorSet.singleton .green)

def dwarf : TokenSpec :=
  creature #[.dwarf] 2 2 (ColorSet.singleton .red)

def bear : TokenSpec :=
  creature #[.bear] 2 2 (ColorSet.singleton .green)

def elf : TokenSpec :=
  creature #[.elf] 1 1 (ColorSet.singleton .green)

def spirit : TokenSpec :=
  creature #[.spirit] 1 1 (ColorSet.singleton .white) #[Keyword.flying]

def birdSoldier : TokenSpec :=
  creature #[.bird, .soldier] 4 4 (ColorSet.singleton .white) #[Keyword.flying]

def wall : TokenSpec :=
  creature #[.wall] 3 1 ColorSet.empty #[Keyword.defender]
    (types := #[.artifact, .creature]) (name? := some "Stone Boulder")

def dragon : TokenSpec :=
  creature #[.dragon] 6 6 (ColorSet.singleton .red) #[Keyword.flying]

def hero32vigilance : TokenSpec :=
  creature #[.hero] 3 2 (ColorSet.singleton .white) #[Keyword.vigilance]

def villain21menace : TokenSpec :=
  creature #[.villain] 2 1 (ColorSet.singleton .black) #[Keyword.menace]

def robotVillain22 : TokenSpec :=
  creature #[.robot, .villain] 2 2 ColorSet.empty
    (types := #[.artifact, .creature])

def leviathan65hexproof : TokenSpec :=
  creature #[.leviathan] 6 5 (ColorSet.singleton .blue) #[Keyword.hexproof]

def soldier11white : TokenSpec :=
  creature #[.soldier] 1 1 (ColorSet.singleton .white)

def squirrel11green : TokenSpec :=
  creature #[.squirrel] 1 1 (ColorSet.singleton .green)

def wall04defender : TokenSpec :=
  creature #[.wall] 0 4 ColorSet.empty #[Keyword.defender]

def doombot : TokenSpec :=
  creature #[.robot, .villain] 3 3 ColorSet.empty
    (types := #[.artifact, .creature]) (name? := some "Doombot")

def insect11green : TokenSpec :=
  creature #[.insect] 1 1 (ColorSet.singleton .green)

def moloid : TokenSpec :=
  creature #[.minion] 1 1 (ColorSet.singleton .green)
    (name? := some "Moloid") (abilities := #[.onAttackMayMill 1])

def cadet : TokenSpec :=
  creature #[.wizard, .soldier] 2 2 ColorSet.empty (name? := some "Cadet")

def lotus : TokenSpec :=
  .custom {
    name? := some "Lotus"
    types := #[.artifact]
    abilities := #[.tapSacrificeAddAnyOneColor 3]
  }

def jace : TokenSpec :=
  .custom {
    name? := some "Jace"
    types := #[.planeswalker]
    subtypes := #[.jace]
    colors := ColorSet.singleton .blue
    loyalty? := some 0
    abilities := #[.loyaltyMinusSurveil 1 1, .loyaltyMinusDraw 3 1]
  }

def sculpture : TokenSpec :=
  creature #[.sculpture, .treasure] 1 1 ColorSet.empty
    (types := #[.artifact, .creature]) (abilities := #[.tapSacrificeAddAnyOneColor 1])

def mowu : TokenSpec :=
  creature #[.dog] 3 3 (ColorSet.singleton .green)
    (supertypes := #[.legendary]) (name? := some "Mowu")

def pridemate : TokenSpec :=
  creature #[.cat, .soldier] 2 2 (ColorSet.singleton .white)
    (name? := some "Ajani's Pridemate") (abilities := #[.onGainLifePutPlusOne 1])

def beast44trample : TokenSpec :=
  creature #[.beast] 4 4 (ColorSet.singleton .green) #[Keyword.trample]

def dragon55flying : TokenSpec :=
  creature #[.dragon] 5 5 (ColorSet.singleton .red) #[Keyword.flying]

def forestTentacle : TokenSpec :=
  creature #[.forest, .tentacle] 3 3 (ColorSet.singleton .green)
    (types := #[.land, .creature])

def thopter : TokenSpec :=
  creature #[.thopter] 1 1 ColorSet.empty #[Keyword.flying]
    (types := #[.artifact, .creature])

def angel33blue : TokenSpec :=
  creature #[.angel] 3 3 (ColorSet.singleton .blue) #[Keyword.flying]

def illusion11blue : TokenSpec :=
  creature #[.illusion] 1 1 (ColorSet.singleton .blue)

def leviathan88hexproof : TokenSpec :=
  creature #[.leviathan] 8 8 (ColorSet.singleton .blue) #[Keyword.hexproof]

-- Named and specialized custom tokens.
def axe : TokenSpec :=
  .custom {
    name? := some "Axe"
    types := #[.artifact]
    subtypes := #[.equipment]
    abilities := #[.equippedCreatureGets 1 0, .equipGeneric 2]
  }

def zabu : TokenSpec :=
  creature #[.cat] 2 2 (ColorSet.singleton .green)
    (supertypes := #[.legendary]) (name? := some "Zabu")
    (abilities := #[.onLandYouControlEntersPutPlusOne 1])

def theVoid : TokenSpec :=
  creature #[.horror, .villain] 5 5 (ColorSet.singleton .black)
    #[Keyword.flying, Keyword.indestructible]
    (supertypes := #[.legendary]) (name? := some "The Void")
    (abilities := #[.attacksEachCombatIfAble])

def alien : TokenSpec :=
  creature #[.alien] 1 1 (ColorSet.singleton .red) #[Keyword.haste]
    (abilities := #[.attacksEachCombatIfAble])

def galactus : TokenSpec :=
  creature #[.elder, .alien] 16 16 (ColorSet.singleton .black)
    #[Keyword.flying, Keyword.trample]
    (supertypes := #[.legendary]) (name? := some "Galactus")
    (abilities := #[.onAttackDestroyTargetLand])

def merfolk : TokenSpec :=
  creature #[.merfolk] 1 1 (ColorSet.singleton .blue)

def tigerGod : TokenSpec :=
  creature #[.cat, .god] 4 4 (ColorSet.singleton .green)
    (supertypes := #[.legendary]) (name? := some "The Tiger God")
    (abilities := #[.cantBeBlockedByMoreThan 1])

-- Additional custom tokens (Commander / special sets).
def citizen : TokenSpec :=
  creature #[.citizen] 1 1 (ColorSet.ofList [.green, .white])

def warrior : TokenSpec :=
  creature #[.warrior] 1 1 (ColorSet.singleton .white)

def myr : TokenSpec :=
  creature #[.myr] 1 1 ColorSet.empty (types := #[.artifact, .creature])

def kobold : TokenSpec :=
  creature #[.kobold] 0 1 (ColorSet.singleton .red)
    (name? := some "Kobolds of Kher Keep")

def mite : TokenSpec :=
  creature #[.phyrexian, .mite] 1 1 ColorSet.empty
    (types := #[.artifact, .creature]) (abilities := #[.toxic 1, .cantBlock])

def gingerbrute : TokenSpec :=
  .custom {
    name? := some "Gingerbrute"
    types := #[.artifact, .creature]
    subtypes := #[.food, .golem]
    power? := some (.const 1)
    toughness? := some (.const 1)
    keywords := #[Keyword.haste]
    abilities := #[.payGenericCantBeBlockedExceptHaste 1, .tapSacrificeGainLife 2 3]
  }

def angel44white : TokenSpec :=
  creature #[.angel] 4 4 (ColorSet.singleton .white) #[Keyword.flying]

def fish11blue : TokenSpec :=
  creature #[.fish] 1 1 (ColorSet.singleton .blue)

def octopus88blue : TokenSpec :=
  creature #[.octopus] 8 8 (ColorSet.singleton .blue)

end TokenSpec

end Mtg.Engine
