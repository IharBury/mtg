import Std.Data.HashMap
import Std.Data.HashSet
import Mtg.Engine.Color

/-!
# Type line (CR 205, section 3)

A card’s type line contains its card type(s), any applicable subtypes, and
any applicable supertypes.

`CardSubtype` is a compact interned `UInt16` index into the single-source-of-truth
`subtypeEntries : Array SubtypeEntry` table built directly from CR 205.3g–q.
-/

namespace Mtg.Engine

/-- Card types, exactly the list in CR 205.2a / 300.1. -/
inductive CardType where
  | artifact
  | battle
  | creature
  | enchantment
  | instant
  | land
  | planeswalker
  | sorcery
  | kindred
  | dungeon
  | plane
  | phenomenon
  | vanguard
  | scheme
  | conspiracy
deriving DecidableEq, Repr, Inhabited, BEq

namespace CardType

def englishName : CardType → String
  | .artifact => "Artifact"
  | .battle => "Battle"
  | .creature => "Creature"
  | .enchantment => "Enchantment"
  | .instant => "Instant"
  | .land => "Land"
  | .planeswalker => "Planeswalker"
  | .sorcery => "Sorcery"
  | .kindred => "Kindred"
  | .dungeon => "Dungeon"
  | .plane => "Plane"
  | .phenomenon => "Phenomenon"
  | .vanguard => "Vanguard"
  | .scheme => "Scheme"
  | .conspiracy => "Conspiracy"

/-- Lowercase Oracle word (`artifact`, `creature`). -/
def oracleWord (t : CardType) : String :=
  t.englishName.map Char.toLower

instance : ToString CardType where
  toString := englishName

/-- Plural Oracle spelling of each card type (CR 205.2a). -/
def pluralName : CardType → String
  | .artifact => "artifacts"
  | .battle => "battles"
  | .conspiracy => "conspiracies"
  | .creature => "creatures"
  | .dungeon => "dungeons"
  | .enchantment => "enchantments"
  | .instant => "instants"
  | .kindred => "kindreds"
  | .land => "lands"
  | .phenomenon => "phenomena"
  | .plane => "planes"
  | .planeswalker => "planeswalkers"
  | .scheme => "schemes"
  | .sorcery => "sorceries"
  | .vanguard => "vanguards"

/-- Every card type in CR 205.2a, in that order. -/
def all : List CardType := [
  .artifact, .battle, .conspiracy, .creature, .dungeon, .enchantment, .instant,
  .kindred, .land, .phenomenon, .plane, .planeswalker, .scheme, .sorcery, .vanguard
]

/-- A printed card-type word, singular or plural, in any case. -/
def ofOracle? (s : String) : Option CardType :=
  let s := s.map Char.toLower
  all.find? fun t =>
    t.englishName.map Char.toLower == s || t.pluralName.map Char.toLower == s

/-- Permanent types (CR 110.4). Instant and sorcery cards can’t be permanents. -/
def isPermanentType : CardType → Bool
  | .artifact | .battle | .creature | .enchantment | .land | .planeswalker => true
  | _ => false

/-- Instant and sorcery share “spell-speed” restrictions unless flash is present. -/
def isInstantOrSorcery : CardType → Bool
  | .instant | .sorcery => true
  | _ => false

end CardType

/-- Supertypes (CR 205.4). -/
inductive Supertype where
  | basic
  | legendary
  | ongoing
  | snow
  | world
deriving DecidableEq, Repr, Inhabited, BEq

namespace Supertype

def englishName : Supertype → String
  | .basic => "Basic"
  | .legendary => "Legendary"
  | .ongoing => "Ongoing"
  | .snow => "Snow"
  | .world => "World"

/-- Lowercase Oracle word (`legendary`, `basic`). -/
def oracleWord (s : Supertype) : String :=
  s.englishName.map Char.toLower

instance : ToString Supertype where
  toString := englishName

/-- Every supertype in CR 205.4a, in that order. -/
def all : List Supertype :=
  [.basic, .legendary, .ongoing, .snow, .world]

/-- A printed supertype word, in any case. -/
def ofOracle? (s : String) : Option Supertype :=
  let s := s.map Char.toLower
  all.find? fun t => t.englishName.map Char.toLower == s

end Supertype

/-- Subtype category unifying CR 205.3 subtype ownership (`artifact`..`battle`)
with query categories (`any`, `basicLand` CR 305.6) used by `ValueExpr.subtypeCount`.
`spell` is shared by instants and sorceries (205.3k). `creature` is shared by
creatures and kindreds (205.3m). -/
inductive SubtypeCategory where
  | any
  | artifact
  | enchantment
  | land
  | basicLand
  | planeswalker
  | spell
  | creature
  | planar
  | dungeon
  | battle
deriving DecidableEq, Repr, Inhabited, BEq

namespace SubtypeCategory

def oraclePhrase : SubtypeCategory → String
  | .any => "subtypes"
  | .artifact => "artifact types"
  | .enchantment => "enchantment types"
  | .land => "land types"
  | .basicLand => "basic land types"
  | .planeswalker => "planeswalker types"
  | .spell => "spell types"
  | .creature => "creature types"
  | .planar => "planar types"
  | .dungeon => "dungeon types"
  | .battle => "battle types"

end SubtypeCategory

def artifactTypes : List String := [
  "Attraction", "Blood", "Bobblehead", "Book", "Clue", "Communicator",
  "Contraption", "Equipment", "Food", "Fortification", "Gold", "Heartwood",
  "Incubator", "Infinity", "Junk", "Lander", "Map", "Mutagen",
  "Powerstone", "Spacecraft", "Stone", "Treasure", "Vehicle", "Vibranium"
]

def enchantmentTypes : List String := [
  "Aura", "Background", "Cartouche", "Case", "Class", "Curse",
  "Plan", "Role", "Room", "Rune", "Saga", "Shard",
  "Shrine"
]

def landTypes : List String := [
  "Cave", "Desert", "Forest", "Gate", "Island", "Lair",
  "Locus", "Mine", "Mountain", "Plains", "Planet", "Power-Plant",
  "Sphere", "Swamp", "Tower", "Town", "Urza's"
]

def planeswalkerTypes : List String := [
  "Ajani", "Aminatou", "Angrath", "Arlinn", "Arzakon", "Ashiok",
  "Bahamut", "Basri", "Bolas", "Calix", "Chandra", "Comet",
  "Dack", "Dakkon", "Daretti", "Davriel", "Dellian", "Dihada",
  "Domri", "Dovin", "Dyfed", "Ellywick", "Elminster", "Elspeth",
  "Estrid", "Feroz", "Freyalise", "Garruk", "Gideon", "Greensleeves",
  "Grist", "Guff", "Huatli", "Jace", "Jared", "Jaya",
  "Jeska", "Kaito", "Karn", "Kasmina", "Kaya", "Kiora",
  "Koth", "Liliana", "Lolth", "Lukka", "Minsc", "Mordenkainen",
  "Nahiri", "Narset", "Niko", "Nissa", "Nixilis", "Oko",
  "Quintorius", "Ral", "Rowan", "Saheeli", "Samut", "Sarkhan",
  "Serra", "Sifa", "Sivitri", "Sorin", "Szat", "Tamiyo",
  "Tasha", "Teferi", "Teyo", "Tezzeret", "Thomil", "Tibalt",
  "Tyvar", "Ugin", "Urza", "Venser", "Vivien", "Vraska",
  "Vronos", "Will", "Windgrace", "Worzel", "Wrenn", "Xenagos",
  "Yanggu", "Yanling", "Zariel"
]

def spellTypes : List String := [
  "Adventure", "Arcane", "Lesson", "Omen", "Trap"
]

def creatureTypes : List String := [
  "Time Lord", "Advisor", "Aenar", "Aetherborn", "Alien", "Ally",
  "Andorian", "Android", "Angel", "Antelope", "Ape", "Archer",
  "Archon", "Armadillo", "Army", "Artificer", "Assassin", "Assembly-Worker",
  "Astartes", "Atog", "Aurochs", "Avatar", "Azra", "Badger",
  "Bajoran", "Balloon", "Barbarian", "Bard", "Basilisk", "Bat",
  "Bear", "Beast", "Beaver", "Beeble", "Beholder", "Berserker",
  "Betazoid", "Bird", "Bison", "Blinkmoth", "Boar", "Bolian",
  "Borg", "Brikar", "Bringer", "Brushwagg", "Caitian", "Camarid",
  "Camel", "Capybara", "Cardassian", "Caribou", "Carrier", "Cat",
  "Centaur", "Child", "Chimera", "Citizen", "Cleric", "Clown",
  "Cockatrice", "Construct", "Coward", "Coyote", "Crab", "Crocodile",
  "C'tan", "Custodes", "Cyberman", "Cyclops", "Dalek", "Dauthi",
  "Demigod", "Demon", "Denobulan", "Deserter", "Detective", "Devil",
  "Dinosaur", "Djinn", "Doctor", "Dog", "Dragon", "Drake",
  "Dreadnought", "Drix", "Drone", "Druid", "Dryad", "Dwarf",
  "Echidna", "Edosian", "Efreet", "Egg", "El-Aurian", "Elder",
  "Eldrazi", "Elemental", "Elephant", "Elf", "Elk", "Employee",
  "Eternal", "Excalbian", "Eye", "Faerie", "Ferengi", "Ferret",
  "Fish", "Flagbearer", "Fox", "Fractal", "Frog", "Fungus",
  "Gamer", "Gamma", "Gargoyle", "Germ", "Giant", "Giraffe",
  "Gith", "Glimmer", "Gnoll", "Gnome", "Goat", "Goblin",
  "God", "Golem", "Gorgon", "Gorn", "Graveborn", "Gremlin",
  "Griffin", "Guest", "Hag", "Halfling", "Hamster", "Harpy",
  "Hedgehog", "Hellion", "Hero", "Hippo", "Hippogriff", "Hirogen",
  "Homarid", "Homunculus", "Horror", "Horse", "Human", "Hydra",
  "Hyena", "Illusion", "Illyrian", "Imp", "Incarnation", "Inhuman",
  "Inkling", "Inquisitor", "Insect", "Jackal", "Jellyfish", "Jem'Hadar",
  "Juggernaut", "Kangaroo", "Kavu", "Kelpien", "Kirin", "Kithkin",
  "Klingon", "Knight", "Kobold", "Kor", "Kraken", "Kree",
  "Kwejian", "Llama", "Lamia", "Lammasu", "Lanthanite", "Leech",
  "Lemur", "Leviathan", "Lhurgoyf", "Licid", "Lizard", "Lobster",
  "Manticore", "Masticore", "Medusan", "Melkotian", "Mercenary", "Merfolk",
  "Metathran", "Minion", "Minotaur", "Mite", "Mole", "Monger",
  "Mongoose", "Monk", "Monkey", "Moogle", "Moonfolk", "Mount",
  "Mouse", "Mutant", "Myr", "Mystic", "Na'kuhl", "Nautilus",
  "Necron", "Nephilim", "Nightmare", "Nightstalker", "Ninja", "Noble",
  "Noggle", "Nomad", "Nymph", "Ocampa", "Octopus", "Officer",
  "Ogre", "Ooze", "Orb", "Orc", "Orgg", "Orion",
  "Otter", "Ouphe", "Ox", "Oyster",
  -- Gatherer TRC #144 (*Demanding Disassembler*); not yet listed in CR 205.3m (2026-11-06).
  "Pandronian", "Pangolin", "Peasant",
  "Pegasus", "Pentavite", "Performer", "Pest", "Phelddagrif", "Phoenix",
  "Phyrexian", "Pilot", "Pincher", "Pirate", "Plant", "Platypus",
  "Porcupine", "Possum", "Praetor", "Primarch", "Prism", "Processor",
  "Q", "Qu", "Rabbit", "Raccoon", "Ranger", "Rat",
  "Rebel", "Reflection", "Rhino", "Rigger", "Robot", "Rogue",
  "Romulan", "Sable", "Salamander", "Samurai", "Sand", "Saproling",
  "Satyr", "Scarecrow", "Scientist", "Scion", "Scorpion", "Scout",
  "Sculpture", "Seal", "Serf", "Serpent", "Servo", "Shade",
  "Shaman", "Shapeshifter", "Shark", "Sheep", "Shi'ar", "Siren",
  "Skeleton", "Skrull", "Skunk", "Slith", "Sliver", "Sloth",
  "Slug", "Snail", "Snake", "Soldier", "Soltari", "Sorcerer",
  "Spawn", "Specter", "Spellshaper", "Sphinx", "Spider", "Spike",
  "Spirit", "Splinter", "Sponge", "Spy", "Squid", "Squirrel",
  "Starfish", "Surrakar", "Survivor", "Symbiote", "Synth", "Talaxian",
  "Talosian", "Tamarian", "Tellarite", "Tentacle", "Tetravite", "Thalakos",
  "Tholian", "Thopter", "Thrull", "Tiefling", "Tosk", "Toy",
  "Treefolk", "Tribble", "Trill", "Trilobite", "Triskelavite", "Troll",
  "Turtle", "Tyranid", "Unicorn", "Utrom", "Vampire", "Varmint",
  "Vau-N'Akat", "Vedalken", "Villain", "Volver", "Vorta", "Vulcan",
  "Wall", "Walrus", "Warlock", "Warrior", "Weasel", "Weird",
  "Werewolf", "Whale", "Wizard", "Wolf", "Wolverine", "Wombat",
  "Worm", "Wraith", "Wurm", "Xindi", "Yeti", "Zombie",
  "Zubera"
]

def planarTypes : List String := [
  "The Abyss", "Alara", "Alfava Metraxis", "Amonkhet", "Androzani Minor", "Antausia",
  "Apalapucia", "Arcavios", "Arkhos", "Avishkar", "Azgol", "Belenon",
  "Bolas's Meditation Realm", "Capenna", "Cridhe", "The Dalek Asylum", "Darillium", "Dominaria",
  "Earth", "Echoir", "Eldraine", "Equilor", "Ergamon", "Fabacin",
  "Fiora", "Gallifrey", "Gargantikar", "Gobakhan", "Horsehead Nebula", "Ikoria",
  "Innistrad", "Iquatana", "Ir", "Ixalan", "Kaldheim", "Kamigawa",
  "Kandoka", "Karsus", "Kephalai", "Kinshala", "Kolbahan", "Kylem",
  "Kyneth", "The Library", "Lorwyn", "Luvion", "Mars", "Mercadia",
  "Mirrodin", "Moag", "Mongseng", "Moon", "Muraganda", "Necros",
  "New Earth", "New Phyrexia", "Outside Mutter's Spiral", "Phyrexia", "Pyrulea", "Rabiah",
  "Rath", "Ravnica", "Regatha", "Segovia", "Serra's Realm", "Shadowmoor",
  "Shandalar", "Shenmeng", "Skaro", "Spacecraft", "Tarkir", "Theros",
  "Time", "Trenzalore", "Ulgrotha", "Unknown Planet", "Valla", "Vryn",
  "Wildfire", "Xerex", "Zendikar", "Zhalfir"
]

def dungeonTypes : List String := [
  "Undercity"
]

def battleTypes : List String := [
  "Siege"
]

/-- Interned card subtype from CR 205.3g–q, stored as a compact `UInt16` index
into `subtypeEntries`. -/
structure CardSubtype where
  id : UInt16
deriving DecidableEq, Inhabited, BEq, Hashable

/-- One canonical subtype entry in `subtypeEntries` (CR 205.3g–q). -/
structure SubtypeEntry where
  subtype : CardSubtype
  name : String
  plural : String
  kind : SubtypeCategory
deriving Inhabited, BEq

/-- Fold curly apostrophes to `'` and lowercase. Apostrophes stay, so `Urza`
and `Urza's` remain different subtypes. -/
def subtypeKey (s : String) : String :=
  let rec go (cs : List Char) (acc : List Char) (sp : Bool) : List Char :=
    match cs with
    | [] => acc.reverse
    | c :: rest =>
      let c := if c == '\u2019' || c == '\u2018' then '\'' else c
      if c == ' ' || c == '\n' || c == '\t' then
        if sp || acc.isEmpty then go rest acc true else go rest (' ' :: acc) true
      else
        go rest (c.toLower :: acc) false
  String.ofList (go s.toList [] true)

/-- `subtypeKey` with apostrophes removed. Oracle normalization drops them
(`can't` → `cant`), so ability text for `Urza's` arrives as `urzas`. -/
def subtypeKeyStripped (s : String) : String :=
  String.ofList ((subtypeKey s).toList.filter (· != '\''))

def nameHasApostrophe (s : String) : Bool :=
  s.toList.any fun c => c == '\'' || c == '\u2019' || c == '\u2018'

def endsWithConsonantY (w : String) : Bool :=
  match w.toList.reverse with
  | 'y' :: c :: _ =>
    c != 'a' && c != 'e' && c != 'i' && c != 'o' && c != 'u'
  | _ => false

/-- Plural of one subtype word, using the irregular forms Oracle prints. -/
def pluralizeWord (w : String) : String :=
  match w with
  | "Elf" => "Elves"
  | "Dwarf" => "Dwarves"
  | "Wolf" => "Wolves"
  | "Werewolf" => "Werewolves"
  | "Hero" => "Heroes"
  | "Mouse" => "Mice"
  | "Ox" => "Oxen"
  | "Child" => "Children"
  | "Fungus" => "Fungi"
  | "Homunculus" => "Homunculi"
  | "Cyclops" => "Cyclopes"
  | "Leech" => "Leeches"
  | "Merfolk" => "Merfolk"
  | "Fish" | "Jellyfish" | "Starfish" => w
  | "Elk" | "Sheep" | "Bison" | "Caribou" => w
  | _ =>
    if w.endsWith "s" then w
    else if endsWithConsonantY w then (w.dropEnd 1).toString ++ "ies"
    else if w.endsWith "x" || w.endsWith "z" then w ++ "es"
    else w ++ "s"

/-- Plural of a subtype name. Only the last word changes (`Time Lord` → `Time Lords`). -/
def heuristicPlural (s : String) : String :=
  let parts := (s.splitOn " ").filter (· != "")
  match parts.getLast? with
  | none => s
  | some last =>
    String.intercalate " " (parts.dropLast ++ [pluralizeWord last])

/-- Single-source-of-truth table of every subtype in CR 205.3g–q. `Spacecraft`
is both an artifact type and a planar type; the artifact entry is kept. -/
def subtypeEntries : Array SubtypeEntry := Id.run do
  let groups : Array (SubtypeCategory × List String) := #[
    (.artifact, artifactTypes),
    (.enchantment, enchantmentTypes),
    (.land, landTypes),
    (.planeswalker, planeswalkerTypes),
    (.spell, spellTypes),
    (.creature, creatureTypes),
    (.planar, planarTypes),
    (.dungeon, dungeonTypes),
    (.battle, battleTypes)
  ]
  let mut seen : Std.HashSet String := {}
  let mut out : Array SubtypeEntry := #[]
  for (kind, names) in groups do
    for name in names do
      if !seen.contains name then
        seen := seen.insert name
        let sub : CardSubtype := ⟨UInt16.ofNat out.size⟩
        out := out.push { subtype := sub, name, plural := heuristicPlural name, kind }
  return out

/-- Singular and plural spellings, apostrophes kept. -/
def subtypeByKey : Thunk (Std.HashMap String SubtypeEntry) :=
  Thunk.mk fun _ =>
    subtypeEntries.foldl (fun m e =>
      let m := m.insert (subtypeKey e.name) e
      m.insert (subtypeKey e.plural) e)
      ({} : Std.HashMap String SubtypeEntry)

/-- Apostrophe-free spellings of subtypes whose names contain `'`.
Oracle text drops the apostrophe, so `urzas` means the land type `Urza's`
rather than the plural of the planeswalker type `Urza`. -/
def subtypeByStrippedApostrophe : Thunk (Std.HashMap String SubtypeEntry) :=
  Thunk.mk fun _ =>
    subtypeEntries.foldl (fun m e =>
      if nameHasApostrophe e.name then
        let m := m.insert (subtypeKeyStripped e.name) e
        m.insert (subtypeKeyStripped e.plural) e
      else m)
      ({} : Std.HashMap String SubtypeEntry)

namespace CardSubtype

@[inline] def entry (s : CardSubtype) : SubtypeEntry :=
  subtypeEntries[s.id.toNat]!

@[inline] def englishName (s : CardSubtype) : String :=
  s.entry.name

@[inline] def pluralName (s : CardSubtype) : String :=
  s.entry.plural

@[inline] def kind (s : CardSubtype) : SubtypeCategory :=
  s.entry.kind

@[inline] def isCreatureType (s : CardSubtype) : Bool :=
  s.kind == .creature

@[inline] def isNoncreature (s : CardSubtype) : Bool :=
  s.kind != .creature

instance : ToString CardSubtype where
  toString := englishName

instance : Coe CardSubtype String where
  coe := englishName

instance : Repr CardSubtype where
  reprPrec s prec :=
    Repr.addAppParen (Std.Format.text s!"CardSubtype.ofName! {reprStr s.englishName}") prec

end CardSubtype

deriving instance Repr for SubtypeEntry

namespace CardSubtype

/-- Every subtype in CR 205.3g–q, in that order. -/
def all : List CardSubtype :=
  (subtypeEntries.map (·.subtype)).toList

/-- Every creature subtype in CR 205.3m, in that order. -/
def allCreatureSubtypes : Array CardSubtype :=
  subtypeEntries.filterMap fun e =>
    if e.kind == .creature then some e.subtype else none

/-- Canonical `CardSubtype` for a printed singular or plural subtype, in any
case. A missing apostrophe still finds `C'tan`, `Shi'ar`, and `Urza's`. -/
def ofOracle? (s : String) : Option CardSubtype :=
  let kept := subtypeKey s
  if !kept.toList.any (· == '\'') then
    match (subtypeByStrippedApostrophe.get).get? (subtypeKeyStripped s) with
    | some e => some e.subtype
    | none => (subtypeByKey.get).get? kept |>.map (·.subtype)
  else
    (subtypeByKey.get).get? kept |>.map (·.subtype)

/-- Intern a known subtype by its exact canonical CR 205.3 printed name. -/
def ofName! (name : String) : CardSubtype :=
  match (subtypeByKey.get).get? (subtypeKey name) with
  | some e =>
    if e.name == name then e.subtype
    else panic! s!"CardSubtype.ofName!: non-canonical subtype name '{name}' (expected '{e.name}')"
  | none => panic! s!"CardSubtype.ofName!: unknown subtype '{name}'"

/-- Known `CardSubtype`s in `subtypes`, in order. -/
def ofSubtypes (subtypes : Array String) : Array CardSubtype :=
  subtypes.filterMap ofOracle?

/-! ### Named `CardSubtype` constants referenced directly in Lean code -/

-- Artifact subtypes (CR 205.3g)
def attraction : CardSubtype := ofName! "Attraction"
def blood : CardSubtype := ofName! "Blood"
def clue : CardSubtype := ofName! "Clue"
def communicator : CardSubtype := ofName! "Communicator"
def equipment : CardSubtype := ofName! "Equipment"
def food : CardSubtype := ofName! "Food"
def gold : CardSubtype := ofName! "Gold"
def heartwood : CardSubtype := ofName! "Heartwood"
def incubator : CardSubtype := ofName! "Incubator"
def junk : CardSubtype := ofName! "Junk"
def lander : CardSubtype := ofName! "Lander"
def map : CardSubtype := ofName! "Map"
def mutagen : CardSubtype := ofName! "Mutagen"
def powerstone : CardSubtype := ofName! "Powerstone"
def spacecraft : CardSubtype := ofName! "Spacecraft"
def treasure : CardSubtype := ofName! "Treasure"
def vehicle : CardSubtype := ofName! "Vehicle"
def vibranium : CardSubtype := ofName! "Vibranium"

-- Enchantment subtypes (CR 205.3h)
def aura : CardSubtype := ofName! "Aura"
def «class» : CardSubtype := ofName! "Class"
def curse : CardSubtype := ofName! "Curse"
def plan : CardSubtype := ofName! "Plan"
def role : CardSubtype := ofName! "Role"
def room : CardSubtype := ofName! "Room"
def rune : CardSubtype := ofName! "Rune"
def saga : CardSubtype := ofName! "Saga"
def shrine : CardSubtype := ofName! "Shrine"

-- Land subtypes (CR 205.3i)
def cave : CardSubtype := ofName! "Cave"
def desert : CardSubtype := ofName! "Desert"
def forest : CardSubtype := ofName! "Forest"
def gate : CardSubtype := ofName! "Gate"
def island : CardSubtype := ofName! "Island"
def lair : CardSubtype := ofName! "Lair"
def locus : CardSubtype := ofName! "Locus"
def mine : CardSubtype := ofName! "Mine"
def mountain : CardSubtype := ofName! "Mountain"
def plains : CardSubtype := ofName! "Plains"
def planet : CardSubtype := ofName! "Planet"
def powerPlant : CardSubtype := ofName! "Power-Plant"
def sphere : CardSubtype := ofName! "Sphere"
def swamp : CardSubtype := ofName! "Swamp"
def tower : CardSubtype := ofName! "Tower"
def town : CardSubtype := ofName! "Town"
def urzas : CardSubtype := ofName! "Urza's"

-- Planeswalker subtypes (CR 205.3j)
def ajani : CardSubtype := ofName! "Ajani"
def arzakon : CardSubtype := ofName! "Arzakon"
def bolas : CardSubtype := ofName! "Bolas"
def chandra : CardSubtype := ofName! "Chandra"
def elspeth : CardSubtype := ofName! "Elspeth"
def garruk : CardSubtype := ofName! "Garruk"
def gideon : CardSubtype := ofName! "Gideon"
def greensleeves : CardSubtype := ofName! "Greensleeves"
def jace : CardSubtype := ofName! "Jace"
def karn : CardSubtype := ofName! "Karn"
def liliana : CardSubtype := ofName! "Liliana"
def nissa : CardSubtype := ofName! "Nissa"
def ral : CardSubtype := ofName! "Ral"
def teferi : CardSubtype := ofName! "Teferi"
def ugin : CardSubtype := ofName! "Ugin"
def urza : CardSubtype := ofName! "Urza"

-- Spell subtypes (CR 205.3k)
def adventure : CardSubtype := ofName! "Adventure"
def arcane : CardSubtype := ofName! "Arcane"
def lesson : CardSubtype := ofName! "Lesson"
def omen : CardSubtype := ofName! "Omen"
def trap : CardSubtype := ofName! "Trap"

-- Creature subtypes (CR 205.3m)
def advisor : CardSubtype := ofName! "Advisor"
def alien : CardSubtype := ofName! "Alien"
def ally : CardSubtype := ofName! "Ally"
def andorian : CardSubtype := ofName! "Andorian"
def angel : CardSubtype := ofName! "Angel"
def ape : CardSubtype := ofName! "Ape"
def archer : CardSubtype := ofName! "Archer"
def army : CardSubtype := ofName! "Army"
def artificer : CardSubtype := ofName! "Artificer"
def assassin : CardSubtype := ofName! "Assassin"
def assemblyWorker : CardSubtype := ofName! "Assembly-Worker"
def avatar : CardSubtype := ofName! "Avatar"
def bard : CardSubtype := ofName! "Bard"
def bat : CardSubtype := ofName! "Bat"
def bear : CardSubtype := ofName! "Bear"
def beast : CardSubtype := ofName! "Beast"
def berserker : CardSubtype := ofName! "Berserker"
def bird : CardSubtype := ofName! "Bird"
def boar : CardSubtype := ofName! "Boar"
def borg : CardSubtype := ofName! "Borg"
def cat : CardSubtype := ofName! "Cat"
def centaur : CardSubtype := ofName! "Centaur"
def citizen : CardSubtype := ofName! "Citizen"
def cleric : CardSubtype := ofName! "Cleric"
def construct : CardSubtype := ofName! "Construct"
def ctan : CardSubtype := ofName! "C'tan"
def demon : CardSubtype := ofName! "Demon"
def detective : CardSubtype := ofName! "Detective"
def devil : CardSubtype := ofName! "Devil"
def dinosaur : CardSubtype := ofName! "Dinosaur"
def doctor : CardSubtype := ofName! "Doctor"
def dog : CardSubtype := ofName! "Dog"
def dragon : CardSubtype := ofName! "Dragon"
def drake : CardSubtype := ofName! "Drake"
def drone : CardSubtype := ofName! "Drone"
def druid : CardSubtype := ofName! "Druid"
def dryad : CardSubtype := ofName! "Dryad"
def dwarf : CardSubtype := ofName! "Dwarf"
def elAurian : CardSubtype := ofName! "El-Aurian"
def elder : CardSubtype := ofName! "Elder"
def eldrazi : CardSubtype := ofName! "Eldrazi"
def elemental : CardSubtype := ofName! "Elemental"
def elephant : CardSubtype := ofName! "Elephant"
def elf : CardSubtype := ofName! "Elf"
def faerie : CardSubtype := ofName! "Faerie"
def fish : CardSubtype := ofName! "Fish"
def fox : CardSubtype := ofName! "Fox"
def frog : CardSubtype := ofName! "Frog"
def fungus : CardSubtype := ofName! "Fungus"
def germ : CardSubtype := ofName! "Germ"
def giant : CardSubtype := ofName! "Giant"
def gnome : CardSubtype := ofName! "Gnome"
def goblin : CardSubtype := ofName! "Goblin"
def god : CardSubtype := ofName! "God"
def golem : CardSubtype := ofName! "Golem"
def gorgon : CardSubtype := ofName! "Gorgon"
def griffin : CardSubtype := ofName! "Griffin"
def halfling : CardSubtype := ofName! "Halfling"
def hero : CardSubtype := ofName! "Hero"
def horror : CardSubtype := ofName! "Horror"
def horse : CardSubtype := ofName! "Horse"
def human : CardSubtype := ofName! "Human"
def hydra : CardSubtype := ofName! "Hydra"
def illusion : CardSubtype := ofName! "Illusion"
def imp : CardSubtype := ofName! "Imp"
def insect : CardSubtype := ofName! "Insect"
def jemHadar : CardSubtype := ofName! "Jem'Hadar"
def klingon : CardSubtype := ofName! "Klingon"
def knight : CardSubtype := ofName! "Knight"
def kobold : CardSubtype := ofName! "Kobold"
def kraken : CardSubtype := ofName! "Kraken"
def leviathan : CardSubtype := ofName! "Leviathan"
def lizard : CardSubtype := ofName! "Lizard"
def merfolk : CardSubtype := ofName! "Merfolk"
def minion : CardSubtype := ofName! "Minion"
def minotaur : CardSubtype := ofName! "Minotaur"
def mite : CardSubtype := ofName! "Mite"
def monk : CardSubtype := ofName! "Monk"
def mouse : CardSubtype := ofName! "Mouse"
def mutant : CardSubtype := ofName! "Mutant"
def myr : CardSubtype := ofName! "Myr"
def nakuhl : CardSubtype := ofName! "Na'kuhl"
def ninja : CardSubtype := ofName! "Ninja"
def noble : CardSubtype := ofName! "Noble"
def octopus : CardSubtype := ofName! "Octopus"
def officer : CardSubtype := ofName! "Officer"
def ogre : CardSubtype := ofName! "Ogre"
def ooze : CardSubtype := ofName! "Ooze"
def orc : CardSubtype := ofName! "Orc"
def ox : CardSubtype := ofName! "Ox"
def pegasus : CardSubtype := ofName! "Pegasus"
def phoenix : CardSubtype := ofName! "Phoenix"
def phyrexian : CardSubtype := ofName! "Phyrexian"
def pilot : CardSubtype := ofName! "Pilot"
def pirate : CardSubtype := ofName! "Pirate"
def plant : CardSubtype := ofName! "Plant"
def q : CardSubtype := ofName! "Q"
def rabbit : CardSubtype := ofName! "Rabbit"
def ranger : CardSubtype := ofName! "Ranger"
def rat : CardSubtype := ofName! "Rat"
def rebel : CardSubtype := ofName! "Rebel"
def rhino : CardSubtype := ofName! "Rhino"
def robot : CardSubtype := ofName! "Robot"
def rogue : CardSubtype := ofName! "Rogue"
def romulan : CardSubtype := ofName! "Romulan"
def samurai : CardSubtype := ofName! "Samurai"
def saproling : CardSubtype := ofName! "Saproling"
def satyr : CardSubtype := ofName! "Satyr"
def scientist : CardSubtype := ofName! "Scientist"
def scout : CardSubtype := ofName! "Scout"
def sculpture : CardSubtype := ofName! "Sculpture"
def serpent : CardSubtype := ofName! "Serpent"
def servo : CardSubtype := ofName! "Servo"
def shade : CardSubtype := ofName! "Shade"
def shaman : CardSubtype := ofName! "Shaman"
def shapeshifter : CardSubtype := ofName! "Shapeshifter"
def shark : CardSubtype := ofName! "Shark"
def shiar : CardSubtype := ofName! "Shi'ar"
def skeleton : CardSubtype := ofName! "Skeleton"
def sliver : CardSubtype := ofName! "Sliver"
def snake : CardSubtype := ofName! "Snake"
def soldier : CardSubtype := ofName! "Soldier"
def sorcerer : CardSubtype := ofName! "Sorcerer"
def sphinx : CardSubtype := ofName! "Sphinx"
def spider : CardSubtype := ofName! "Spider"
def spirit : CardSubtype := ofName! "Spirit"
def squirrel : CardSubtype := ofName! "Squirrel"
def survivor : CardSubtype := ofName! "Survivor"
def symbiote : CardSubtype := ofName! "Symbiote"
def tentacle : CardSubtype := ofName! "Tentacle"
def thopter : CardSubtype := ofName! "Thopter"
def timeLord : CardSubtype := ofName! "Time Lord"
def treefolk : CardSubtype := ofName! "Treefolk"
def troll : CardSubtype := ofName! "Troll"
def turtle : CardSubtype := ofName! "Turtle"
def unicorn : CardSubtype := ofName! "Unicorn"
def vampire : CardSubtype := ofName! "Vampire"
def vauNakat : CardSubtype := ofName! "Vau-N'Akat"
def vedalken : CardSubtype := ofName! "Vedalken"
def villain : CardSubtype := ofName! "Villain"
def vulcan : CardSubtype := ofName! "Vulcan"
def wall : CardSubtype := ofName! "Wall"
def warlock : CardSubtype := ofName! "Warlock"
def warrior : CardSubtype := ofName! "Warrior"
def werewolf : CardSubtype := ofName! "Werewolf"
def wizard : CardSubtype := ofName! "Wizard"
def wolf : CardSubtype := ofName! "Wolf"
def wraith : CardSubtype := ofName! "Wraith"
def wurm : CardSubtype := ofName! "Wurm"
def zombie : CardSubtype := ofName! "Zombie"

-- Planar, dungeon, and battle subtypes (CR 205.3n–q)
def bolassMeditationRealm : CardSubtype := ofName! "Bolas's Meditation Realm"
def kamigawa : CardSubtype := ofName! "Kamigawa"
def theAbyss : CardSubtype := ofName! "The Abyss"
def zendikar : CardSubtype := ofName! "Zendikar"
def undercity : CardSubtype := ofName! "Undercity"
def siege : CardSubtype := ofName! "Siege"

/-- Canonical `CardSubtype` for `s`, or `fallback` when `s` is not a subtype. -/
def ofOracleD (s : String) (fallback : CardSubtype := goblin) : CardSubtype :=
  (ofOracle? s).getD fallback

/-- Basic land subtype to the color of mana its CR 305.6 intrinsic mana ability produces. -/
def basicLandManaColor? (sub : CardSubtype) : Option Color :=
  if sub == plains then some .white
  else if sub == island then some .blue
  else if sub == swamp then some .black
  else if sub == mountain then some .red
  else if sub == forest then some .green
  else none

/-- True when `sub` is one of the five basic land types (CR 305.6). -/
def isBasicLandType (sub : CardSubtype) : Bool :=
  sub.basicLandManaColor?.isSome

/-- Whether `sub` is correlated with at least one card type in `ts` (CR 205.3d). -/
def isCorrelatedWith (ts : Array CardType) (sub : CardSubtype) : Bool :=
  match sub.kind with
  | .artifact => ts.contains .artifact
  | .enchantment => ts.contains .enchantment
  | .land | .basicLand => ts.contains .land
  | .planeswalker => ts.contains .planeswalker
  | .spell => ts.contains .instant || ts.contains .sorcery
  | .creature => ts.contains .creature || ts.contains .kindred
  | .planar => ts.contains .plane
  | .dungeon => ts.contains .dungeon
  | .battle => ts.contains .battle
  | .any => false

end CardSubtype

/-- Whether `sub` belongs to `cat` (CR 205.3 / 305.6). -/
def SubtypeCategory.matchesSubtype (cat : SubtypeCategory) (sub : CardSubtype) : Bool :=
  match cat with
  | .any => true
  | .basicLand => sub.isBasicLandType
  | other => sub.kind == other

/-- The five basic land types (CR 305.6), in the order used by mana abilities. -/
def basicLandTypes : List CardSubtype :=
  [.plains, .island, .swamp, .mountain, .forest]

/-- Intrinsic mana produced by a basic land type (CR 305.6). -/
abbrev manaForBasicLandType (s : CardSubtype) : Option Color :=
  s.basicLandManaColor?

/-- Canonical singular name for a printed singular or plural subtype, in any
case. A missing apostrophe still finds `C'tan`, `Shi'ar`, and `Urza's`. -/
def ofOracle? (s : String) : Option String :=
  (CardSubtype.ofOracle? s).map CardSubtype.englishName

/-- Oracle plural of a subtype. Unknown words use the same spelling rules. -/
def pluralizeName (s : String) : String :=
  match CardSubtype.ofOracle? s with
  | some sub => sub.pluralName
  | none => heuristicPlural s

/-- Kept-apostrophe keys that would make two different subtypes the same word. -/
def subtypeClashes : List String :=
  Id.run do
    let mut seen : Std.HashMap String String := {}
    let mut bad : Array String := #[]
    for e in subtypeEntries do
      for key in [subtypeKey e.name, subtypeKey e.plural] do
        match seen.get? key with
        | some prev =>
          if prev != e.name then bad := bad.push s!"{key}: {prev} / {e.name}"
        | none => seen := seen.insert key e.name
    return bad.toList

def isCreatureType (s : String) : Bool :=
  match (subtypeByKey.get).get? (subtypeKey s) with
  | some e => e.kind == .creature
  | none => false

/-- A subtype that is not a creature type (CR 205.3g–k, 205.3n–q).
Changeling grants creature types only (CR 702.73). Unknown words stay
available to changeling, matching objects whose printed subtype is not in
the current rules list. -/
def isNoncreatureSubtype (s : String) : Bool :=
  match (subtypeByKey.get).get? (subtypeKey s) with
  | some e => e.kind != .creature
  | none => false

def formMatches (e : SubtypeEntry) (key : String) (plural : Bool) : Bool :=
  let target := if plural then e.plural else e.name
  subtypeKey target == key || subtypeKeyStripped target == subtypeKeyStripped key

/-- Longest leading singular (`plural = false`) or plural spelling. -/
def matchSubtypeForm (plural : Bool) (toks : List String) : Option (String × Nat) :=
  let rec go : Nat → Option (String × Nat)
    | 0 => none
    | n + 1 =>
      let got := toks.take (n + 1)
      if got.length != n + 1 then go n
      else
        let raw := String.intercalate " " got
        match CardSubtype.ofOracle? raw with
        | some sub =>
          let e := sub.entry
          if formMatches e (subtypeKey raw) plural then some (e.name, n + 1) else go n
        | none => go n
  go (min 4 toks.length)

/-- `non-Time Lord` is tokens `non-time` `lord` after normalization. -/
def matchNonSubtype (toks : List String) : Option (String × Nat) :=
  match toks with
  | t :: rest =>
    if t.startsWith "non-" && t.length > "non-".length then
      let stem := (t.drop "non-".length).toString
      match matchSubtypeForm false (stem :: rest) with
      | some (name, n) => some (name, n)
      | none => none
    else none
  | [] => none

/-- `Forestcycling` or `Time Lordcycling` (cycling glued to the last word). -/
def matchCyclingSubtype (toks : List String) : Option (String × Nat) :=
  let rec go : Nat → Option (String × Nat)
    | 0 => none
    | n + 1 =>
      let got := toks.take (n + 1)
      if got.length != n + 1 then go n
      else
        match got.getLast? with
        | some last =>
          if last.endsWith "cycling" && last.length > "cycling".length then
            let stem := (last.dropEnd "cycling".length).toString
            let words := got.dropLast ++ [stem]
            match matchSubtypeForm false words with
            | some (name, w) =>
              if w == words.length then some (name, n + 1) else go n
            | none => go n
          else go n
        | none => go n
  go (min 4 toks.length)

def normalizeApostrophes (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if c == '\u2019' || c == '\u2018' then '\'' else c)

def wordsMatchIgnoreCase (printed expected : List String) : Bool :=
  printed.length == expected.length &&
    (printed.zip expected).all fun (p, e) =>
      p.map Char.toLower == e.map Char.toLower

/-- Split the words after a type-line dash (CR 205.3b).
Planes keep every word as one subtype. Creatures and kindreds keep the
two-word creature type `Time Lord` together. Every other subtype is one word. -/
def splitPrintedSubtypes (types : Array CardType) (sub : String) : Array String :=
  let sub := (normalizeApostrophes sub).trimAscii.copy
  if sub.isEmpty then #[]
  else if types.any (· == .plane) then #[sub]
  else
    let words := sub.splitOn " " |>.filter (· != "")
    let multis :=
      if types.any fun t => t == .creature || t == .kindred then
        creatureTypes.filter fun s => (s.splitOn " ").length > 1
      else []
    let rec go : Nat → List String → List String
      | 0, _ => []
      | _, [] => []
      | fuel + 1, ws =>
        match multis.find? fun m =>
          let mw := m.splitOn " " |>.filter (· != "")
          wordsMatchIgnoreCase (ws.take mw.length) mw
        with
        | some m =>
          let n := (m.splitOn " " |>.filter (· != "")).length
          let n := if n == 0 then 1 else n
          String.intercalate " " (ws.take n) :: go fuel (ws.drop n)
        | none =>
          match ws with
          | w :: rest => w :: go fuel rest
          | [] => []
    (go words.length words).toArray

/-- Oracle-style type line from supertypes, types, and subtypes (CR 205.1). -/
def formatTypeLine (supertypes : Array Supertype) (types : Array CardType)
    (subtypes : Array CardSubtype) : String :=
  let super := String.intercalate " " (supertypes.toList.map toString)
  let types := String.intercalate " " (types.toList.map toString)
  let sub := String.intercalate " " (subtypes.toList.map CardSubtype.englishName)
  let head :=
    if super.isEmpty then types else s!"{super} {types}"
  if sub.isEmpty then head else s!"{head} — {sub}"

end Mtg.Engine
