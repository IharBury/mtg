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
  | conspiracy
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
  | .conspiracy => "conspiracy types"

end SubtypeCategory

def artifactTypes : List String := [
  "Attraction", "Blood", "Bobblehead", "Book", "Clue", "Communicator",
  "Contraption", "Equipment", "Food", "Fortification", "Gold", "Heartwood",
  "Incubator", "Infinity", "Junk", "Lander", "Map", "Mutagen",
  "Powerstone", "Spacecraft", "Stone",
  -- Gatherer OM1 #69 (*The Terminus of Return*); digital Arena Universes-Within artifact subtype (not listed in CR 205.3g, 2026-11-06).
  "Terminus",
  "Treasure", "Vehicle", "Vibranium"
]

def enchantmentTypes : List String := [
  "Aura", "Background", "Cartouche", "Case", "Class", "Curse",
  "Plan", "Role", "Room", "Rune", "Saga", "Shard",
  "Shrine",
  -- Gatherer MB2 playtest enchantment subtypes (#531 *Map to Lorthos's Temple*, #564 *Immersturm Battlefield*).
  "Quest", "Realm"
]

def landTypes : List String := [
  "Cave", "Desert", "Forest", "Gate", "Island", "Lair",
  "Locus", "Mine", "Mountain", "Plains", "Planet", "Power-Plant",
  "Sphere", "Swamp", "Tower", "Town", "Urza's",
  -- Gatherer MB2 playtest land subtypes (#616 *Omenpath to Naya*, #617 *Processing Plant*).
  "Omenpath", "Ulamog's"
]

private def planeswalkerTypes1 : List String := [
  "Ajani", "Aminatou", "Angrath", "Arlinn", "Arzakon", "Ashiok",
  "Bahamut", "Basri", "Bolas", "Calix", "Chandra", "Comet",
  "Dack", "Dakkon", "Daretti", "Davriel", "Dellian", "Dihada",
  "Domri", "Dovin", "Dyfed", "Ellywick", "Elminster", "Elspeth",
  "Estrid", "Feroz", "Freyalise", "Garruk", "Gideon", "Greensleeves",
  "Grist", "Guff"
]

private def planeswalkerTypes2 : List String := [
  "Huatli", "Jace", "Jared", "Jaya",
  "Jeska", "Kaito", "Karn", "Kasmina", "Kaya", "Kiora",
  "Koth", "Liliana", "Lolth", "Lukka", "Minsc", "Mordenkainen",
  "Nahiri", "Narset", "Niko", "Nissa", "Nixilis", "Oko"
]

private def planeswalkerTypes3 : List String := [
  "Quintorius", "Ral", "Rowan", "Saheeli", "Samut", "Sarkhan",
  "Serra", "Sifa", "Sivitri", "Sorin", "Szat", "Tamiyo",
  "Tasha", "Teferi", "Teyo", "Tezzeret", "Thomil", "Tibalt",
  "Tyvar", "Ugin", "Urza", "Venser", "Vivien", "Vraska",
  "Vronos", "Will", "Windgrace", "Worzel", "Wrenn", "Xenagos",
  "Yanggu", "Yanling", "Zariel",
  -- Gatherer MB2 playtest planeswalker subtypes (#606 *Luxior, Ignited*, #548 *Liliana's Undead Minion*).
  "Luxior", "You"
]

def planeswalkerTypes : List String :=
  planeswalkerTypes1 ++ planeswalkerTypes2 ++ planeswalkerTypes3

def spellTypes : List String := [
  "Adventure", "Arcane", "Lesson", "Omen", "Trap"
]

private def creatureTypes01 : List String := [
  "Time Lord", "Advisor", "Aenar", "Aetherborn", "Alien", "Ally",
  "Andorian", "Android", "Angel", "Antelope", "Ape", "Archer",
  "Archon", "Armadillo", "Army", "Artificer", "Assassin", "Assembly-Worker",
  "Astartes", "Atog", "Aurochs", "Avatar", "Azra"
]

private def creatureTypes02 : List String := [
  "Badger", "Bajoran", "Balloon", "Barbarian", "Bard", "Basilisk", "Bat",
  "Bear", "Beast", "Beaver", "Beeble", "Beholder", "Berserker",
  "Betazoid", "Bird", "Bison", "Blinkmoth", "Boar", "Bolian",
  "Borg", "Brikar", "Bringer", "Brushwagg"
]

private def creatureTypes03 : List String := [
  "Caitian", "Camarid", "Camel", "Capybara", "Cardassian", "Caribou", "Carrier", "Cat",
  "Centaur", "Child", "Chimera", "Citizen", "Cleric", "Clown",
  "Cockatrice", "Construct", "Coward", "Coyote", "Crab", "Crocodile",
  "C'tan", "Custodes", "Cyberman", "Cyclops"
]

private def creatureTypes04 : List String := [
  "Dalek", "Dauthi", "Demigod", "Demon", "Denobulan", "Deserter", "Detective", "Devil",
  "Dinosaur", "Djinn", "Doctor", "Dog", "Dragon", "Drake",
  "Dreadnought", "Drix", "Drone", "Druid", "Dryad", "Dwarf"
]

private def creatureTypes05 : List String := [
  "Echidna", "Edosian", "Efreet", "Egg", "El-Aurian", "Elder",
  "Eldrazi", "Elemental", "Elephant", "Elf", "Elk", "Employee",
  "Eternal", "Excalbian", "Eye", "Faerie", "Ferengi", "Ferret",
  "Fish", "Flagbearer", "Fox", "Fractal", "Frog", "Fungus"
]

private def creatureTypes06 : List String := [
  "Gamer", "Gamma", "Gargoyle", "Germ", "Giant", "Giraffe",
  "Gith", "Glimmer", "Gnoll", "Gnome", "Goat", "Goblin",
  "God", "Golem", "Gorgon", "Gorn", "Graveborn", "Gremlin",
  "Griffin", "Guest", "Hag", "Halfling", "Hamster", "Harpy",
  "Hedgehog", "Hellion", "Hero", "Hippo", "Hippogriff", "Hirogen",
  "Homarid", "Homunculus", "Horror", "Horse", "Human", "Hydra"
]

private def creatureTypes07 : List String := [
  "Hyena", "Illusion", "Illyrian", "Imp", "Incarnation", "Inhuman",
  "Inkling", "Inquisitor", "Insect", "Jackal", "Jellyfish", "Jem'Hadar",
  "Juggernaut", "Kangaroo", "Kavu", "Kelpien", "Kirin", "Kithkin",
  "Klingon", "Knight", "Kobold", "Kor", "Kraken", "Kree",
  "Kwejian", "Llama", "Lamia", "Lammasu", "Lanthanite", "Leech",
  "Lemur", "Leviathan", "Lhurgoyf", "Licid", "Lizard"
]

private def creatureTypes08 : List String := [
  "Lobster", "Manticore", "Masticore", "Medusan", "Melkotian", "Mercenary", "Merfolk",
  "Metathran", "Minion", "Minotaur", "Mite", "Mole", "Monger",
  "Mongoose", "Monk", "Monkey", "Moogle", "Moonfolk", "Mount",
  "Mouse", "Mutant", "Myr", "Mystic"
]

private def creatureTypes09 : List String := [
  "Na'kuhl", "Nautilus", "Necron", "Nephilim", "Nightmare", "Nightstalker", "Ninja", "Noble",
  "Noggle", "Nomad", "Nymph", "Ocampa", "Octopus", "Officer",
  "Ogre", "Ooze", "Orb", "Orc", "Orgg", "Orion",
  "Otter", "Ouphe", "Ox", "Oyster"
]

private def creatureTypes10 : List String := [
  -- Gatherer TRC #144 (*Demanding Disassembler*); not yet listed in CR 205.3m (2026-11-06).
  "Pandronian", "Pangolin", "Peasant",
  "Pegasus", "Pentavite", "Performer", "Pest", "Phelddagrif", "Phoenix",
  "Phyrexian", "Pilot", "Pincher", "Pirate", "Plant", "Platypus",
  "Porcupine", "Possum", "Praetor", "Primarch", "Prism", "Processor",
  "Q", "Qu", "Rabbit", "Raccoon", "Ranger", "Rat",
  "Rebel", "Reflection", "Rhino", "Rigger", "Robot", "Rogue",
  "Romulan"
]

private def creatureTypes11 : List String := [
  "Sable", "Salamander", "Samurai", "Sand", "Saproling",
  "Satyr", "Scarecrow", "Scientist", "Scion", "Scorpion", "Scout",
  "Sculpture", "Seal", "Serf", "Serpent", "Servo", "Shade",
  "Shaman", "Shapeshifter", "Shark", "Sheep", "Shi'ar", "Siren",
  "Skeleton", "Skrull", "Skunk", "Slith", "Sliver", "Sloth",
  "Slug"
]

private def creatureTypes12 : List String := [
  "Snail", "Snake", "Soldier", "Soltari", "Sorcerer",
  "Spawn", "Specter", "Spellshaper", "Sphinx", "Spider", "Spike",
  "Spirit", "Splinter", "Sponge", "Spy", "Squid", "Squirrel",
  "Starfish", "Surrakar", "Survivor", "Symbiote", "Synth"
]

private def creatureTypes13 : List String := [
  "Talaxian", "Talosian", "Tamarian", "Tellarite", "Tentacle", "Tetravite", "Thalakos",
  "Tholian", "Thopter", "Thrull", "Tiefling", "Tosk", "Toy",
  "Treefolk", "Tribble", "Trill", "Trilobite", "Triskelavite", "Troll",
  "Turtle", "Tyranid", "Unicorn", "Utrom", "Vampire", "Varmint",
  "Vau-N'Akat", "Vedalken", "Villain", "Volver", "Vorta", "Vulcan"
]

private def creatureTypes14 : List String := [
  "Wall", "Walrus", "Warlock", "Warrior", "Weasel", "Weird",
  "Werewolf", "Whale", "Wizard", "Wolf", "Wolverine", "Wombat",
  "Worm", "Wraith", "Wurm", "Xindi", "Yeti", "Zombie",
  "Zubera",
  -- Gatherer MB2 playtest creature subtypes (#558, #517/#557/#603, #610, #574, #595, #584).
  "Armored", "Athlete", "Champion", "Cow", "Naga", "Spuzzem"
]

def creatureTypes : List String :=
  creatureTypes01 ++ creatureTypes02 ++ creatureTypes03 ++ creatureTypes04 ++
  creatureTypes05 ++ creatureTypes06 ++ creatureTypes07 ++ creatureTypes08 ++
  creatureTypes09 ++ creatureTypes10 ++ creatureTypes11 ++ creatureTypes12 ++
  creatureTypes13 ++ creatureTypes14

private def planarTypes1 : List String := [
  "The Abyss", "Alara", "Alfava Metraxis", "Amonkhet", "Androzani Minor", "Antausia",
  "Apalapucia", "Arcavios", "Arkhos", "Avishkar", "Azgol", "Belenon",
  "Bolas's Meditation Realm", "Capenna", "Cridhe", "The Dalek Asylum", "Darillium", "Dominaria",
  "Earth", "Echoir", "Eldraine", "Equilor", "Ergamon", "Fabacin",
  "Fiora", "Gallifrey", "Gargantikar", "Gobakhan"
]

private def planarTypes2 : List String := [
  "Horsehead Nebula", "Ikoria",
  "Innistrad", "Iquatana", "Ir", "Ixalan", "Kaldheim", "Kamigawa",
  "Kandoka", "Karsus", "Kephalai", "Kinshala", "Kolbahan", "Kylem",
  "Kyneth", "The Library", "Lorwyn", "Luvion", "Mars", "Mercadia",
  "Mirrodin", "Moag", "Mongseng", "Moon", "Muraganda", "Necros",
  "New Earth", "New Phyrexia"
]

private def planarTypes3 : List String := [
  "Outside Mutter's Spiral", "Phyrexia", "Pyrulea", "Rabiah",
  "Rath", "Ravnica", "Regatha", "Segovia", "Serra's Realm", "Shadowmoor",
  "Shandalar", "Shenmeng", "Skaro", "Spacecraft", "Tarkir", "Theros",
  "Time", "Trenzalore", "Ulgrotha", "Unknown Planet", "Valla", "Vryn",
  "Wildfire", "Xerex", "Zendikar", "Zhalfir"
]

def planarTypes : List String :=
  planarTypes1 ++ planarTypes2 ++ planarTypes3

def dungeonTypes : List String := [
  "Undercity"
]

def battleTypes : List String := [
  "Siege"
]

-- Gatherer MB2 playtest conspiracy subtype (#503 *Marchesa's Surprise Party*).
def conspiracyTypes : List String := [
  "Secret Mission"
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
  | "Pegasus" => "Pegasi"
  | "Cyclops" => "Cyclopes"
  | "Leech" => "Leeches"
  | "Nautilus" => "Nautiluses"
  | "Merfolk" | "Nephilim" => w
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

/-- Category-grouped subtype name lists in CR 205.3g–q order. -/
def subtypeGroups : List (SubtypeCategory × List String) := [
  (.artifact, artifactTypes),
  (.enchantment, enchantmentTypes),
  (.land, landTypes),
  (.planeswalker, planeswalkerTypes),
  (.spell, spellTypes),
  (.creature, creatureTypes),
  (.planar, planarTypes),
  (.dungeon, dungeonTypes),
  (.battle, battleTypes),
  (.conspiracy, conspiracyTypes)
]

/-- Small (≤ 36 element) chunks covering every name in `subtypeGroups`. -/
def subtypeNameChunks : List (List String) := [
  artifactTypes,
  enchantmentTypes,
  landTypes,
  planeswalkerTypes1, planeswalkerTypes2, planeswalkerTypes3,
  spellTypes,
  creatureTypes01, creatureTypes02, creatureTypes03, creatureTypes04,
  creatureTypes05, creatureTypes06, creatureTypes07, creatureTypes08,
  creatureTypes09, creatureTypes10, creatureTypes11, creatureTypes12,
  creatureTypes13, creatureTypes14,
  planarTypes1, planarTypes2, planarTypes3,
  dungeonTypes,
  battleTypes,
  conspiracyTypes
]

/-- Append deduplicated entries for one subtype category onto `(seen, out)`. -/
def pushSubtypeGroup (kind : SubtypeCategory) :
    List String → Std.HashSet String → Array SubtypeEntry →
      Std.HashSet String × Array SubtypeEntry
  | [], seen, out => (seen, out)
  | name :: rest, seen, out =>
    if !seen.contains name then
      let seen := seen.insert name
      let sub : CardSubtype := ⟨UInt16.ofNat out.size⟩
      pushSubtypeGroup kind rest seen
        (out.push { subtype := sub, name, plural := heuristicPlural name, kind })
    else
      pushSubtypeGroup kind rest seen out

/-- Fold category groups into deduplicated `(seen, out)`. -/
def foldSubtypeGroups :
    List (SubtypeCategory × List String) → Std.HashSet String → Array SubtypeEntry →
      Std.HashSet String × Array SubtypeEntry
  | [], seen, out => (seen, out)
  | (kind, names) :: rest, seen, out =>
    let next := pushSubtypeGroup kind names seen out
    foldSubtypeGroups rest next.1 next.2

/-- Single-source-of-truth table of every subtype in CR 205.3g–q. `Spacecraft`
is both an artifact type and a planar type; the artifact entry is kept. -/
def subtypeEntries : Array SubtypeEntry :=
  (foldSubtypeGroups subtypeGroups ({} : Std.HashSet String) #[]).2

/-- Canonical singular spellings, apostrophes kept. Checked ahead of plural and
stripped-apostrophe tables so canonical singular lookups are O(1) and decoupled
from plural heuristics. -/
def subtypeByCanonicalKey : Thunk (Std.HashMap String SubtypeEntry) :=
  Thunk.mk fun _ =>
    subtypeEntries.foldl (fun m e => m.insert (subtypeKey e.name) e)
      ({} : Std.HashMap String SubtypeEntry)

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

/-- Structural invariant maintained while building `subtypeEntries`. -/
private structure SubtypeBuildInv (seen : Std.HashSet String) (out : Array SubtypeEntry) : Prop where
  seen_iff : ∀ s, seen.contains s = true ↔ ∃ e ∈ out, e.name = s
  names_nodup : ∀ i j (hi : i < out.size) (hj : j < out.size), out[i].name = out[j].name → i = j
  id_eq : ∀ i (hi : i < out.size), out[i].subtype.id.toNat = i
  plural_eq : ∀ e ∈ out, e.plural = heuristicPlural e.name
  kind_mem : ∀ e ∈ out, ∃ names, (e.kind, names) ∈ subtypeGroups ∧ e.name ∈ names

private theorem pushSubtypeGroup_size_le (kind : SubtypeCategory) (names : List String)
    (seen : Std.HashSet String) (out : Array SubtypeEntry) :
    (pushSubtypeGroup kind names seen out).2.size ≤ out.size + names.length := by
  induction names generalizing seen out with
  | nil => simp [pushSubtypeGroup]
  | cons name rest ih =>
    simp only [pushSubtypeGroup, List.length_cons]
    by_cases hc : seen.contains name = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h := ih seen out
      omega
    · have hcf : seen.contains name = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.not_false, ↓reduceIte]
      have h := ih (seen.insert name)
        (out.push { subtype := ⟨UInt16.ofNat out.size⟩, name, plural := heuristicPlural name, kind })
      simp only [Array.size_push] at h
      omega

private theorem pushSubtypeGroup_inv (kind : SubtypeCategory) (names : List String)
    (seen : Std.HashSet String) (out : Array SubtypeEntry)
    (hinv : SubtypeBuildInv seen out)
    (hbound : out.size + names.length < UInt16.size)
    (hgrp : ∃ allNames, (kind, allNames) ∈ subtypeGroups ∧ ∀ x ∈ names, x ∈ allNames) :
    SubtypeBuildInv (pushSubtypeGroup kind names seen out).1
      (pushSubtypeGroup kind names seen out).2 ∧
    (∀ s, (∃ e ∈ (pushSubtypeGroup kind names seen out).2, e.name = s) ↔
      (∃ e ∈ out, e.name = s) ∨ s ∈ names) := by
  induction names generalizing seen out with
  | nil =>
    exact ⟨hinv, by simp [pushSubtypeGroup]⟩
  | cons name rest ih =>
    simp only [pushSubtypeGroup, List.length_cons] at hbound ⊢
    have hgrpRest : ∃ allNames, (kind, allNames) ∈ subtypeGroups ∧ ∀ x ∈ rest, x ∈ allNames := by
      rcases hgrp with ⟨allNames, hmem, hsub⟩
      exact ⟨allNames, hmem, fun x hx => hsub x (List.mem_cons_of_mem name hx)⟩
    by_cases hc : seen.contains name = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hinv', hmem'⟩ := ih seen out hinv (by omega) hgrpRest
      refine ⟨hinv', fun s => ?_⟩
      rw [hmem']
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem name h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | hrest
          · exact Or.inl ((hinv.seen_iff s).mp hc)
          · exact Or.inr hrest
    · have hcf : seen.contains name = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.not_false, ↓reduceIte]
      let newE : SubtypeEntry :=
        { subtype := ⟨UInt16.ofNat out.size⟩, name, plural := heuristicPlural name, kind }
      let seen1 := seen.insert name
      let out1 := out.push newE
      have hnotmem : ¬ ∃ e ∈ out, e.name = name := by
        intro hex
        exact hc ((hinv.seen_iff name).mpr hex)
      have hinv1 : SubtypeBuildInv seen1 out1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s
          simp only [seen1, out1, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
          rw [hinv.seen_iff s]
          constructor
          · rintro (rfl | ⟨e, he, rfl⟩)
            · exact ⟨newE, Array.mem_push_self, rfl⟩
            · exact ⟨e, Array.mem_push_of_mem newE he, rfl⟩
          · rintro ⟨e, he, rfl⟩
            rcases Array.mem_push.mp he with he | rfl
            · exact Or.inr ⟨e, he, rfl⟩
            · exact Or.inl rfl
        · intro i j hi hj heq
          simp only [out1, Array.size_push] at hi hj
          by_cases hi' : i < out.size <;> by_cases hj' : j < out.size
          · simp only [out1, Array.getElem_push_lt hi', Array.getElem_push_lt hj'] at heq
            exact hinv.names_nodup i j hi' hj' heq
          · have hjEq : j = out.size := by omega
            subst hjEq
            simp only [out1, Array.getElem_push_lt hi', Array.getElem_push_eq] at heq
            exact False.elim (hnotmem ⟨out[i], Array.getElem_mem hi', heq⟩)
          · have hiEq : i = out.size := by omega
            subst hiEq
            simp only [out1, Array.getElem_push_eq, Array.getElem_push_lt hj'] at heq
            exact False.elim (hnotmem ⟨out[j], Array.getElem_mem hj', heq.symm⟩)
          · omega
        · intro i hi
          simp only [out1, Array.size_push] at hi
          by_cases hi' : i < out.size
          · simp only [out1, Array.getElem_push_lt hi']
            exact hinv.id_eq i hi'
          · have hiEq : i = out.size := by omega
            subst hiEq
            simp only [out1, Array.getElem_push_eq, newE]
            have hlt : out.size < UInt16.size := by omega
            exact Nat.mod_eq_of_lt hlt
        · intro e he
          rcases Array.mem_push.mp he with he | rfl
          · exact hinv.plural_eq e he
          · rfl
        · intro e he
          rcases Array.mem_push.mp he with he | rfl
          · exact hinv.kind_mem e he
          · rcases hgrp with ⟨allNames, hmem, hsub⟩
            exact ⟨allNames, hmem, hsub name List.mem_cons_self⟩
      have hbound1 : out1.size + rest.length < UInt16.size := by
        simp only [out1, Array.size_push]
        omega
      have ⟨hinv', hmem'⟩ := ih seen1 out1 hinv1 hbound1 hgrpRest
      refine ⟨hinv', fun s => ?_⟩
      rw [hmem']
      constructor
      · rintro (⟨e, he, rfl⟩ | hrest)
        · rcases Array.mem_push.mp he with he | rfl
          · exact Or.inl ⟨e, he, rfl⟩
          · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem name hrest)
      · rintro (⟨e, he, rfl⟩ | h)
        · exact Or.inl ⟨e, Array.mem_push_of_mem newE he, rfl⟩
        · rcases List.mem_cons.mp h with rfl | hrest
          · exact Or.inl ⟨newE, Array.mem_push_self, rfl⟩
          · exact Or.inr hrest

private theorem foldSubtypeGroups_size_le (groups : List (SubtypeCategory × List String))
    (seen : Std.HashSet String) (out : Array SubtypeEntry) :
    (foldSubtypeGroups groups seen out).2.size ≤
    out.size + (groups.map (fun g => g.2.length)).sum := by
  induction groups generalizing seen out with
  | nil => simp [foldSubtypeGroups]
  | cons g rest ih =>
    rcases g with ⟨kind, names⟩
    simp only [foldSubtypeGroups, List.map_cons, List.sum_cons]
    have h1 := pushSubtypeGroup_size_le kind names seen out
    have h2 := ih (pushSubtypeGroup kind names seen out).1 (pushSubtypeGroup kind names seen out).2
    omega

private theorem foldSubtypeGroups_inv (groups : List (SubtypeCategory × List String))
    (seen : Std.HashSet String) (out : Array SubtypeEntry)
    (hinv : SubtypeBuildInv seen out)
    (hbound : out.size + (groups.map (fun g => g.2.length)).sum < UInt16.size)
    (hgrps : ∀ g ∈ groups, g ∈ subtypeGroups) :
    SubtypeBuildInv (foldSubtypeGroups groups seen out).1 (foldSubtypeGroups groups seen out).2 ∧
    (∀ s, (∃ e ∈ (foldSubtypeGroups groups seen out).2, e.name = s) ↔
      (∃ e ∈ out, e.name = s) ∨ ∃ g ∈ groups, s ∈ g.2) := by
  induction groups generalizing seen out with
  | nil =>
    exact ⟨hinv, by simp [foldSubtypeGroups]⟩
  | cons g rest ih =>
    rcases g with ⟨kind, names⟩
    simp only [foldSubtypeGroups, List.map_cons, List.sum_cons] at hbound ⊢
    have ⟨hinv1, hmem1⟩ := pushSubtypeGroup_inv kind names seen out hinv (by omega)
      ⟨names, hgrps _ List.mem_cons_self, fun _ hx => hx⟩
    have hsz1 := pushSubtypeGroup_size_le kind names seen out
    have ⟨hinv2, hmem2⟩ := ih _ _ hinv1 (by omega) (fun g' hg' => hgrps g' (List.mem_cons_of_mem _ hg'))
    refine ⟨hinv2, fun s => ?_⟩
    rw [hmem2, hmem1]
    constructor
    · rintro ((h | h) | ⟨g', hg', hs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(kind, names), List.mem_cons_self, h⟩
      · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hs⟩
    · rintro (h | ⟨g', hg', hs⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact Or.inl (Or.inr hs)
        · exact Or.inr ⟨g', hg', hs⟩

private theorem subtypeGroups_total_lt_uint16 :
    (subtypeGroups.map (fun g => g.2.length)).sum < UInt16.size := by
  have ha : artifactTypes.length = 25 := rfl
  have he : enchantmentTypes.length = 15 := rfl
  have hl : landTypes.length = 19 := rfl
  have hp1 : planeswalkerTypes1.length = 32 := rfl
  have hp2 : planeswalkerTypes2.length = 22 := rfl
  have hp3 : planeswalkerTypes3.length = 35 := rfl
  have hpw : planeswalkerTypes.length = 89 := by
    simp only [planeswalkerTypes, List.length_append, hp1, hp2, hp3]
  have hs : spellTypes.length = 5 := rfl
  have hc01 : creatureTypes01.length = 23 := rfl
  have hc02 : creatureTypes02.length = 23 := rfl
  have hc03 : creatureTypes03.length = 24 := rfl
  have hc04 : creatureTypes04.length = 20 := rfl
  have hc05 : creatureTypes05.length = 24 := rfl
  have hc06 : creatureTypes06.length = 36 := rfl
  have hc07 : creatureTypes07.length = 35 := rfl
  have hc08 : creatureTypes08.length = 23 := rfl
  have hc09 : creatureTypes09.length = 24 := rfl
  have hc10 : creatureTypes10.length = 34 := rfl
  have hc11 : creatureTypes11.length = 30 := rfl
  have hc12 : creatureTypes12.length = 22 := rfl
  have hc13 : creatureTypes13.length = 31 := rfl
  have hc14 : creatureTypes14.length = 25 := rfl
  have hcr : creatureTypes.length = 374 := by
    simp only [creatureTypes, List.length_append,
      hc01, hc02, hc03, hc04, hc05, hc06, hc07, hc08, hc09, hc10, hc11, hc12, hc13, hc14]
  have hpl1 : planarTypes1.length = 28 := rfl
  have hpl2 : planarTypes2.length = 28 := rfl
  have hpl3 : planarTypes3.length = 26 := rfl
  have hpl : planarTypes.length = 82 := by
    simp only [planarTypes, List.length_append, hpl1, hpl2, hpl3]
  have hd : dungeonTypes.length = 1 := rfl
  have hb : battleTypes.length = 1 := rfl
  have hcon : conspiracyTypes.length = 1 := rfl
  have hu : UInt16.size = 65536 := rfl
  simp only [subtypeGroups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ha, he, hl, hpw, hs, hcr, hpl, hd, hb, hcon, hu]
  omega

private theorem subtypeEntries_build :
    SubtypeBuildInv (foldSubtypeGroups subtypeGroups ({} : Std.HashSet String) #[]).1
      subtypeEntries ∧
    (∀ s, (∃ e ∈ subtypeEntries, e.name = s) ↔ ∃ g ∈ subtypeGroups, s ∈ g.2) := by
  have hinit : SubtypeBuildInv ({} : Std.HashSet String) #[] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s
      simp
    · intro i _ hi
      simp at hi
    · intro i hi
      simp at hi
    · intro e he
      simp at he
    · intro e he
      simp at he
  have h := foldSubtypeGroups_inv subtypeGroups ({} : Std.HashSet String) #[] hinit
    (by simpa using subtypeGroups_total_lt_uint16) (fun _ hg => hg)
  refine ⟨h.1, fun s => ?_⟩
  simpa [subtypeEntries] using h.2 s

theorem subtypeEntries_size_lt_uint16 : subtypeEntries.size < UInt16.size := by
  have h := foldSubtypeGroups_size_le subtypeGroups ({} : Std.HashSet String) #[]
  have hlt := subtypeGroups_total_lt_uint16
  unfold subtypeEntries
  simp only [Array.size_empty, Nat.zero_add] at h
  omega

theorem subtypeEntries_id_eq (i : Nat) (hi : i < subtypeEntries.size) :
    subtypeEntries[i].subtype.id.toNat = i :=
  subtypeEntries_build.1.id_eq i hi

theorem subtypeEntries_names_nodup (i j : Nat) (hi : i < subtypeEntries.size)
    (hj : j < subtypeEntries.size) (heq : subtypeEntries[i].name = subtypeEntries[j].name) :
    i = j :=
  subtypeEntries_build.1.names_nodup i j hi hj heq

theorem mem_subtypeEntries_plural {e : SubtypeEntry} (he : e ∈ subtypeEntries) :
    e.plural = heuristicPlural e.name :=
  subtypeEntries_build.1.plural_eq e he

theorem mem_subtypeEntries_kind {e : SubtypeEntry} (he : e ∈ subtypeEntries) :
    ∃ names, (e.kind, names) ∈ subtypeGroups ∧ e.name ∈ names :=
  subtypeEntries_build.1.kind_mem e he

attribute [irreducible] subtypeEntries

namespace CardSubtype

/-- Predicate asserting that `s` is a valid index into `subtypeEntries`. -/
abbrev Valid (s : CardSubtype) : Prop :=
  s.id.toNat < subtypeEntries.size

/-- True iff `name` is one of the canonical CR 205.3g–q subtype names. -/
def isCanonicalName (name : String) : Bool :=
  artifactTypes.contains name ||
  enchantmentTypes.contains name ||
  landTypes.contains name ||
  planeswalkerTypes.contains name ||
  spellTypes.contains name ||
  creatureTypes.contains name ||
  planarTypes.contains name ||
  dungeonTypes.contains name ||
  battleTypes.contains name ||
  conspiracyTypes.contains name

theorem mem_subtypeEntries_name_iff (name : String) :
    (∃ e ∈ subtypeEntries, e.name = name) ↔ isCanonicalName name = true := by
  rw [subtypeEntries_build.2 name]
  simp only [isCanonicalName, subtypeGroups, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  simp only [or_assoc]

theorem isCanonicalName_iff_mem_chunks (name : String) :
    isCanonicalName name = true ↔ ∃ ch ∈ subtypeNameChunks, name ∈ ch := by
  simp only [isCanonicalName, subtypeNameChunks, planeswalkerTypes, creatureTypes, planarTypes,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    List.mem_append, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, or_assoc]

theorem mem_subtypeEntries_valid {e : SubtypeEntry} (he : e ∈ subtypeEntries) :
    e.subtype.Valid := by
  rcases Array.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  unfold Valid
  rw [subtypeEntries_id_eq i hi]
  exact hi

/-- Bounds-proven entry lookup into `subtypeEntries`. -/
@[inline] def entry (s : CardSubtype) (h : s.Valid) : SubtypeEntry :=
  subtypeEntries[s.id.toNat]'h

/-- Checked entry lookup into `subtypeEntries`. -/
@[inline] def entry? (s : CardSubtype) : Option SubtypeEntry :=
  subtypeEntries[s.id.toNat]?

@[inline] def englishName (s : CardSubtype) : String :=
  if h : s.Valid then (s.entry h).name else ""

@[inline] def pluralName (s : CardSubtype) : String :=
  if h : s.Valid then (s.entry h).plural else ""

@[inline] def kind (s : CardSubtype) : SubtypeCategory :=
  if h : s.Valid then (s.entry h).kind else .any

@[inline] def isCreatureType (s : CardSubtype) : Bool :=
  s.kind == .creature

@[inline] def isPlaneswalkerType (s : CardSubtype) : Bool :=
  s.kind == .planeswalker

@[inline] def isNoncreature (s : CardSubtype) : Bool :=
  s.kind != .creature

instance : ToString CardSubtype where
  toString := englishName

instance : Coe CardSubtype String where
  coe := englishName

instance : Repr CardSubtype where
  reprPrec s prec :=
    Repr.addAppParen (Std.Format.text s!"CardSubtype.ofName {reprStr s.englishName}") prec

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
  match (subtypeByCanonicalKey.get).get? kept with
  | some e => some e.subtype
  | none =>
    if !kept.toList.any (· == '\'') then
      match (subtypeByStrippedApostrophe.get).get? (subtypeKeyStripped s) with
      | some e => some e.subtype
      | none => (subtypeByKey.get).get? kept |>.map (·.subtype)
    else
      (subtypeByKey.get).get? kept |>.map (·.subtype)

/-- Checked lookup of a subtype by its exact canonical CR 205.3 printed name. -/
def ofName? (name : String) : Option CardSubtype :=
  match (subtypeByCanonicalKey.get).get? (subtypeKey name) with
  | some e => if e.name == name then some e.subtype else none
  | none => none

private theorem find?_subtypeEntries_isSome_of_isCanonicalName (name : String)
    (h : isCanonicalName name = true) :
    (subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name)).isSome = true := by
  have ⟨e, he, hname⟩ := (mem_subtypeEntries_name_iff name).mpr h
  cases hfind : subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name) with
  | some _ => rfl
  | none =>
    have hnone := Array.find?_eq_none.mp hfind e he
    simp [hname] at hnone

/-- Intern a known subtype by its exact canonical CR 205.3 printed name,
discharging membership at compile time without `panic!`. -/
def ofName (name : String) (h : isCanonicalName name = true := by decide) : CardSubtype :=
  ((subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name)).get
    (find?_subtypeEntries_isSome_of_isCanonicalName name h)).subtype

/-- Known `CardSubtype`s in `subtypes`, in order. -/
def ofSubtypes (subtypes : Array String) : Array CardSubtype :=
  subtypes.filterMap ofOracle?

private theorem subtypeByCanonicalKey_mem_subtypeEntries (k : String) (e : SubtypeEntry)
    (h : (subtypeByCanonicalKey.get).get? k = some e) : e ∈ subtypeEntries := by
  have hfold : ∀ (l : List SubtypeEntry) (m : Std.HashMap String SubtypeEntry),
      (∀ (k' : String) (v : SubtypeEntry), m[k']? = some v → v ∈ subtypeEntries) →
      (∀ x ∈ l, x ∈ subtypeEntries) →
      ∀ (k' : String) (v : SubtypeEntry),
        (l.foldl (fun m e => m.insert (subtypeKey e.name) e) m)[k']? = some v →
      v ∈ subtypeEntries := by
    intro l
    induction l with
    | nil =>
      intro m hm _ k' v hv
      exact hm k' v hv
    | cons x xs ih =>
      intro m hm hl k' v hv
      apply ih _ _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) k' v hv
      intro k'' v'' hv''
      have hx : x ∈ subtypeEntries := hl x List.mem_cons_self
      dsimp only at hv''
      rw [Std.HashMap.getElem?_insert] at hv''
      split at hv''
      · cases hv''
        exact hx
      · exact hm k'' v'' hv''
  have h' : (subtypeEntries.toList.foldl (fun m e => m.insert (subtypeKey e.name) e)
      ({} : Std.HashMap String SubtypeEntry))[k]? = some e := by
    simpa [subtypeByCanonicalKey, Thunk.get, Array.foldl_toList, Std.HashMap.get?_eq_getElem?] using h
  exact hfold subtypeEntries.toList {} (by intro _ _ h0; simp at h0)
    (fun x hx => Array.mem_def.mpr hx) k e h'

private theorem subtypeByKey_mem_subtypeEntries (k : String) (e : SubtypeEntry)
    (h : (subtypeByKey.get).get? k = some e) : e ∈ subtypeEntries := by
  have hfold : ∀ (l : List SubtypeEntry) (m : Std.HashMap String SubtypeEntry),
      (∀ (k' : String) (v : SubtypeEntry), m[k']? = some v → v ∈ subtypeEntries) →
      (∀ x ∈ l, x ∈ subtypeEntries) →
      ∀ (k' : String) (v : SubtypeEntry), (l.foldl (fun m e =>
        let m := m.insert (subtypeKey e.name) e
        m.insert (subtypeKey e.plural) e) m)[k']? = some v →
      v ∈ subtypeEntries := by
    intro l
    induction l with
    | nil =>
      intro m hm _ k' v hv
      exact hm k' v hv
    | cons x xs ih =>
      intro m hm hl k' v hv
      apply ih _ _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) k' v hv
      intro k'' v'' hv''
      have hx : x ∈ subtypeEntries := hl x List.mem_cons_self
      dsimp only at hv''
      rw [Std.HashMap.getElem?_insert] at hv''
      split at hv''
      · cases hv''
        exact hx
      · rw [Std.HashMap.getElem?_insert] at hv''
        split at hv''
        · cases hv''
          exact hx
        · exact hm k'' v'' hv''
  have h' : (subtypeEntries.toList.foldl (fun m e =>
      let m := m.insert (subtypeKey e.name) e
      m.insert (subtypeKey e.plural) e) ({} : Std.HashMap String SubtypeEntry))[k]? = some e := by
    simpa [subtypeByKey, Thunk.get, Array.foldl_toList, Std.HashMap.get?_eq_getElem?] using h
  exact hfold subtypeEntries.toList {} (by intro _ _ h0; simp at h0)
    (fun x hx => Array.mem_def.mpr hx) k e h'

private theorem subtypeByStrippedApostrophe_mem_subtypeEntries (k : String) (e : SubtypeEntry)
    (h : (subtypeByStrippedApostrophe.get).get? k = some e) : e ∈ subtypeEntries := by
  have hfold : ∀ (l : List SubtypeEntry) (m : Std.HashMap String SubtypeEntry),
      (∀ (k' : String) (v : SubtypeEntry), m[k']? = some v → v ∈ subtypeEntries) →
      (∀ x ∈ l, x ∈ subtypeEntries) →
      ∀ (k' : String) (v : SubtypeEntry), (l.foldl (fun m e =>
        if nameHasApostrophe e.name then
          let m := m.insert (subtypeKeyStripped e.name) e
          m.insert (subtypeKeyStripped e.plural) e
        else m) m)[k']? = some v →
      v ∈ subtypeEntries := by
    intro l
    induction l with
    | nil =>
      intro m hm _ k' v hv
      exact hm k' v hv
    | cons x xs ih =>
      intro m hm hl k' v hv
      apply ih _ _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) k' v hv
      intro k'' v'' hv''
      have hx : x ∈ subtypeEntries := hl x List.mem_cons_self
      dsimp only at hv''
      split at hv''
      · rw [Std.HashMap.getElem?_insert] at hv''
        split at hv''
        · cases hv''
          exact hx
        · rw [Std.HashMap.getElem?_insert] at hv''
          split at hv''
          · cases hv''
            exact hx
          · exact hm k'' v'' hv''
      · exact hm k'' v'' hv''
  have h' : (subtypeEntries.toList.foldl (fun m e =>
      if nameHasApostrophe e.name then
        let m := m.insert (subtypeKeyStripped e.name) e
        m.insert (subtypeKeyStripped e.plural) e
      else m) ({} : Std.HashMap String SubtypeEntry))[k]? = some e := by
    simpa [subtypeByStrippedApostrophe, Thunk.get, Array.foldl_toList, Std.HashMap.get?_eq_getElem?] using h
  exact hfold subtypeEntries.toList {} (by intro _ _ h0; simp at h0)
    (fun x hx => Array.mem_def.mpr hx) k e h'

theorem ofName_valid (name : String) (h : isCanonicalName name = true) :
    (ofName name h).Valid := by
  unfold ofName
  have hsome : subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name) =
      some ((subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name)).get
        (find?_subtypeEntries_isSome_of_isCanonicalName name h)) :=
    (Option.some_get (find?_subtypeEntries_isSome_of_isCanonicalName name h)).symm
  exact mem_subtypeEntries_valid (Array.mem_of_find?_eq_some hsome)

theorem ofName_englishName (name : String) (h : isCanonicalName name = true) :
    (ofName name h).englishName = name := by
  have hvalid : (ofName name h).Valid := ofName_valid name h
  unfold englishName
  simp only [hvalid, ↓reduceDIte, entry]
  let hsomeIs := find?_subtypeEntries_isSome_of_isCanonicalName name h
  let e : SubtypeEntry :=
    (subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name)).get hsomeIs
  have hsome : subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name) = some e :=
    (Option.some_get hsomeIs).symm
  have hmem : e ∈ subtypeEntries := Array.mem_of_find?_eq_some hsome
  have hname : e.name = name :=
    eq_of_beq (Array.find?_some (p := fun (e : SubtypeEntry) => e.name == name) hsome)
  rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, he⟩
  have hid : (ofName name h).id.toNat = i := by
    change e.subtype.id.toNat = i
    rw [← he]
    exact subtypeEntries_id_eq i hi
  simp only [hid, he, hname]

theorem ofName?_valid (name : String) (sub : CardSubtype)
    (h : ofName? name = some sub) : sub.Valid := by
  unfold ofName? at h
  cases hget : (subtypeByCanonicalKey.get).get? (subtypeKey name) with
  | none => rw [hget] at h; cases h
  | some e =>
    rw [hget] at h
    dsimp only at h
    split at h
    · cases h
      exact mem_subtypeEntries_valid (subtypeByCanonicalKey_mem_subtypeEntries _ e hget)
    · cases h

theorem ofOracle?_valid (s : String) (sub : CardSubtype)
    (h : ofOracle? s = some sub) : sub.Valid := by
  unfold ofOracle? at h
  dsimp only at h
  cases hcanon : (subtypeByCanonicalKey.get).get? (subtypeKey s) with
  | some e =>
    rw [hcanon] at h
    cases h
    exact mem_subtypeEntries_valid (subtypeByCanonicalKey_mem_subtypeEntries _ e hcanon)
  | none =>
    rw [hcanon] at h
    dsimp only at h
    split at h
    · cases hstrip : (subtypeByStrippedApostrophe.get).get? (subtypeKeyStripped s) with
      | some e =>
        rw [hstrip] at h
        cases h
        exact mem_subtypeEntries_valid (subtypeByStrippedApostrophe_mem_subtypeEntries _ e hstrip)
      | none =>
        rw [hstrip] at h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨e, hget, rfl⟩
        exact mem_subtypeEntries_valid (subtypeByKey_mem_subtypeEntries _ e hget)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e, hget, rfl⟩
      exact mem_subtypeEntries_valid (subtypeByKey_mem_subtypeEntries _ e hget)

theorem all_valid (s : CardSubtype) (h : s ∈ all) : s.Valid := by
  unfold all at h
  rw [Array.toList_map, List.mem_map] at h
  rcases h with ⟨e, he, rfl⟩
  exact mem_subtypeEntries_valid (Array.mem_def.mpr he)

theorem allCreatureSubtypes_valid (s : CardSubtype) (h : s ∈ allCreatureSubtypes) : s.Valid := by
  unfold allCreatureSubtypes at h
  rw [Array.mem_filterMap] at h
  rcases h with ⟨e, he, hcond⟩
  split at hcond
  · cases hcond
    exact mem_subtypeEntries_valid he
  · cases hcond

theorem ofSubtypes_valid (subtypes : Array String) (s : CardSubtype)
    (h : s ∈ ofSubtypes subtypes) : s.Valid := by
  unfold ofSubtypes at h
  rw [Array.mem_filterMap] at h
  rcases h with ⟨raw, _, hraw⟩
  exact ofOracle?_valid raw s hraw

/-! ### Fast compile-time `isCanonicalName` witnesses for built-in constants -/

private theorem isCanonicalName_of_chunk_getElem? {ch : List String}
    (hch : ch ∈ subtypeNameChunks) {i : Nat} {s : String} (hs : ch[i]? = some s) :
    isCanonicalName s = true :=
  (isCanonicalName_iff_mem_chunks s).mpr ⟨ch, hch, List.mem_of_getElem? hs⟩

private theorem chunk_mem (i : Nat) {ch : List String}
    (h : subtypeNameChunks[i]? = some ch) : ch ∈ subtypeNameChunks :=
  List.mem_of_getElem? h

private theorem chunk_artifact    : artifactTypes      ∈ subtypeNameChunks := chunk_mem 0 rfl
private theorem chunk_enchantment : enchantmentTypes   ∈ subtypeNameChunks := chunk_mem 1 rfl
private theorem chunk_land        : landTypes          ∈ subtypeNameChunks := chunk_mem 2 rfl
private theorem chunk_pw1         : planeswalkerTypes1 ∈ subtypeNameChunks := chunk_mem 3 rfl
private theorem chunk_pw2         : planeswalkerTypes2 ∈ subtypeNameChunks := chunk_mem 4 rfl
private theorem chunk_pw3         : planeswalkerTypes3 ∈ subtypeNameChunks := chunk_mem 5 rfl
private theorem chunk_spell       : spellTypes         ∈ subtypeNameChunks := chunk_mem 6 rfl
private theorem chunk_cr01        : creatureTypes01    ∈ subtypeNameChunks := chunk_mem 7 rfl
private theorem chunk_cr02        : creatureTypes02    ∈ subtypeNameChunks := chunk_mem 8 rfl
private theorem chunk_cr03        : creatureTypes03    ∈ subtypeNameChunks := chunk_mem 9 rfl
private theorem chunk_cr04        : creatureTypes04    ∈ subtypeNameChunks := chunk_mem 10 rfl
private theorem chunk_cr05        : creatureTypes05    ∈ subtypeNameChunks := chunk_mem 11 rfl
private theorem chunk_cr06        : creatureTypes06    ∈ subtypeNameChunks := chunk_mem 12 rfl
private theorem chunk_cr07        : creatureTypes07    ∈ subtypeNameChunks := chunk_mem 13 rfl
private theorem chunk_cr08        : creatureTypes08    ∈ subtypeNameChunks := chunk_mem 14 rfl
private theorem chunk_cr09        : creatureTypes09    ∈ subtypeNameChunks := chunk_mem 15 rfl
private theorem chunk_cr10        : creatureTypes10    ∈ subtypeNameChunks := chunk_mem 16 rfl
private theorem chunk_cr11        : creatureTypes11    ∈ subtypeNameChunks := chunk_mem 17 rfl
private theorem chunk_cr12        : creatureTypes12    ∈ subtypeNameChunks := chunk_mem 18 rfl
private theorem chunk_cr13        : creatureTypes13    ∈ subtypeNameChunks := chunk_mem 19 rfl
private theorem chunk_cr14        : creatureTypes14    ∈ subtypeNameChunks := chunk_mem 20 rfl
private theorem chunk_pl1         : planarTypes1       ∈ subtypeNameChunks := chunk_mem 21 rfl
private theorem chunk_pl2         : planarTypes2       ∈ subtypeNameChunks := chunk_mem 22 rfl
private theorem chunk_pl3         : planarTypes3       ∈ subtypeNameChunks := chunk_mem 23 rfl
private theorem chunk_dungeon     : dungeonTypes       ∈ subtypeNameChunks := chunk_mem 24 rfl
private theorem chunk_battle      : battleTypes        ∈ subtypeNameChunks := chunk_mem 25 rfl
private theorem chunk_conspiracy  : conspiracyTypes    ∈ subtypeNameChunks := chunk_mem 26 rfl

private def ofChunk {ch : List String} (hch : ch ∈ subtypeNameChunks)
    (i : Nat) (name : String) (hs : ch[i]? = some name) : CardSubtype :=
  ofName name (isCanonicalName_of_chunk_getElem? hch hs)

/-! ### Named `CardSubtype` constants referenced directly in Lean code -/

-- Artifact subtypes (CR 205.3g)
def attraction : CardSubtype := ofChunk chunk_artifact 0 "Attraction" rfl
def blood : CardSubtype := ofChunk chunk_artifact 1 "Blood" rfl
def clue : CardSubtype := ofChunk chunk_artifact 4 "Clue" rfl
def communicator : CardSubtype := ofChunk chunk_artifact 5 "Communicator" rfl
def equipment : CardSubtype := ofChunk chunk_artifact 7 "Equipment" rfl
def food : CardSubtype := ofChunk chunk_artifact 8 "Food" rfl
def fortification : CardSubtype := ofChunk chunk_artifact 9 "Fortification" rfl
def gold : CardSubtype := ofChunk chunk_artifact 10 "Gold" rfl
def heartwood : CardSubtype := ofChunk chunk_artifact 11 "Heartwood" rfl
def incubator : CardSubtype := ofChunk chunk_artifact 12 "Incubator" rfl
def junk : CardSubtype := ofChunk chunk_artifact 14 "Junk" rfl
def lander : CardSubtype := ofChunk chunk_artifact 15 "Lander" rfl
def map : CardSubtype := ofChunk chunk_artifact 16 "Map" rfl
def mutagen : CardSubtype := ofChunk chunk_artifact 17 "Mutagen" rfl
def powerstone : CardSubtype := ofChunk chunk_artifact 18 "Powerstone" rfl
def spacecraft : CardSubtype := ofChunk chunk_artifact 19 "Spacecraft" rfl
def terminus : CardSubtype := ofChunk chunk_artifact 21 "Terminus" rfl
def treasure : CardSubtype := ofChunk chunk_artifact 22 "Treasure" rfl
def vehicle : CardSubtype := ofChunk chunk_artifact 23 "Vehicle" rfl
def vibranium : CardSubtype := ofChunk chunk_artifact 24 "Vibranium" rfl

-- Enchantment subtypes (CR 205.3h)
def aura : CardSubtype := ofChunk chunk_enchantment 0 "Aura" rfl
def «case» : CardSubtype := ofChunk chunk_enchantment 3 "Case" rfl
def «class» : CardSubtype := ofChunk chunk_enchantment 4 "Class" rfl
def curse : CardSubtype := ofChunk chunk_enchantment 5 "Curse" rfl
def plan : CardSubtype := ofChunk chunk_enchantment 6 "Plan" rfl
def role : CardSubtype := ofChunk chunk_enchantment 7 "Role" rfl
def room : CardSubtype := ofChunk chunk_enchantment 8 "Room" rfl
def rune : CardSubtype := ofChunk chunk_enchantment 9 "Rune" rfl
def saga : CardSubtype := ofChunk chunk_enchantment 10 "Saga" rfl
def shard : CardSubtype := ofChunk chunk_enchantment 11 "Shard" rfl
def shrine : CardSubtype := ofChunk chunk_enchantment 12 "Shrine" rfl
def quest : CardSubtype := ofChunk chunk_enchantment 13 "Quest" rfl
def realm : CardSubtype := ofChunk chunk_enchantment 14 "Realm" rfl

-- Land subtypes (CR 205.3i)
def cave : CardSubtype := ofChunk chunk_land 0 "Cave" rfl
def desert : CardSubtype := ofChunk chunk_land 1 "Desert" rfl
def forest : CardSubtype := ofChunk chunk_land 2 "Forest" rfl
def gate : CardSubtype := ofChunk chunk_land 3 "Gate" rfl
def island : CardSubtype := ofChunk chunk_land 4 "Island" rfl
def lair : CardSubtype := ofChunk chunk_land 5 "Lair" rfl
def locus : CardSubtype := ofChunk chunk_land 6 "Locus" rfl
def mine : CardSubtype := ofChunk chunk_land 7 "Mine" rfl
def mountain : CardSubtype := ofChunk chunk_land 8 "Mountain" rfl
def plains : CardSubtype := ofChunk chunk_land 9 "Plains" rfl
def planet : CardSubtype := ofChunk chunk_land 10 "Planet" rfl
def powerPlant : CardSubtype := ofChunk chunk_land 11 "Power-Plant" rfl
def sphere : CardSubtype := ofChunk chunk_land 12 "Sphere" rfl
def swamp : CardSubtype := ofChunk chunk_land 13 "Swamp" rfl
def tower : CardSubtype := ofChunk chunk_land 14 "Tower" rfl
def town : CardSubtype := ofChunk chunk_land 15 "Town" rfl
def urzas : CardSubtype := ofChunk chunk_land 16 "Urza's" rfl
def omenpath : CardSubtype := ofChunk chunk_land 17 "Omenpath" rfl
def ulamogs : CardSubtype := ofChunk chunk_land 18 "Ulamog's" rfl

-- Planeswalker subtypes (CR 205.3j)
def ajani : CardSubtype := ofChunk chunk_pw1 0 "Ajani" rfl
def arzakon : CardSubtype := ofChunk chunk_pw1 4 "Arzakon" rfl
def bolas : CardSubtype := ofChunk chunk_pw1 8 "Bolas" rfl
def chandra : CardSubtype := ofChunk chunk_pw1 10 "Chandra" rfl
def elspeth : CardSubtype := ofChunk chunk_pw1 23 "Elspeth" rfl
def garruk : CardSubtype := ofChunk chunk_pw1 27 "Garruk" rfl
def gideon : CardSubtype := ofChunk chunk_pw1 28 "Gideon" rfl
def greensleeves : CardSubtype := ofChunk chunk_pw1 29 "Greensleeves" rfl
def jace : CardSubtype := ofChunk chunk_pw2 1 "Jace" rfl
def karn : CardSubtype := ofChunk chunk_pw2 6 "Karn" rfl
def liliana : CardSubtype := ofChunk chunk_pw2 11 "Liliana" rfl
def nissa : CardSubtype := ofChunk chunk_pw2 19 "Nissa" rfl
def ral : CardSubtype := ofChunk chunk_pw3 1 "Ral" rfl
def teferi : CardSubtype := ofChunk chunk_pw3 13 "Teferi" rfl
def ugin : CardSubtype := ofChunk chunk_pw3 19 "Ugin" rfl
def urza : CardSubtype := ofChunk chunk_pw3 20 "Urza" rfl
def luxior : CardSubtype := ofChunk chunk_pw3 33 "Luxior" rfl
def pwYou : CardSubtype := ofChunk chunk_pw3 34 "You" rfl

-- Spell subtypes (CR 205.3k)
def adventure : CardSubtype := ofChunk chunk_spell 0 "Adventure" rfl
def arcane : CardSubtype := ofChunk chunk_spell 1 "Arcane" rfl
def lesson : CardSubtype := ofChunk chunk_spell 2 "Lesson" rfl
def omen : CardSubtype := ofChunk chunk_spell 3 "Omen" rfl
def trap : CardSubtype := ofChunk chunk_spell 4 "Trap" rfl

-- Creature subtypes (CR 205.3m)
def advisor : CardSubtype := ofChunk chunk_cr01 1 "Advisor" rfl
def alien : CardSubtype := ofChunk chunk_cr01 4 "Alien" rfl
def ally : CardSubtype := ofChunk chunk_cr01 5 "Ally" rfl
def andorian : CardSubtype := ofChunk chunk_cr01 6 "Andorian" rfl
def angel : CardSubtype := ofChunk chunk_cr01 8 "Angel" rfl
def ape : CardSubtype := ofChunk chunk_cr01 10 "Ape" rfl
def archer : CardSubtype := ofChunk chunk_cr01 11 "Archer" rfl
def army : CardSubtype := ofChunk chunk_cr01 14 "Army" rfl
def artificer : CardSubtype := ofChunk chunk_cr01 15 "Artificer" rfl
def assassin : CardSubtype := ofChunk chunk_cr01 16 "Assassin" rfl
def assemblyWorker : CardSubtype := ofChunk chunk_cr01 17 "Assembly-Worker" rfl
def avatar : CardSubtype := ofChunk chunk_cr01 21 "Avatar" rfl
def badger : CardSubtype := ofChunk chunk_cr02 0 "Badger" rfl
def bard : CardSubtype := ofChunk chunk_cr02 4 "Bard" rfl
def bat : CardSubtype := ofChunk chunk_cr02 6 "Bat" rfl
def bear : CardSubtype := ofChunk chunk_cr02 7 "Bear" rfl
def beast : CardSubtype := ofChunk chunk_cr02 8 "Beast" rfl
def berserker : CardSubtype := ofChunk chunk_cr02 12 "Berserker" rfl
def bird : CardSubtype := ofChunk chunk_cr02 14 "Bird" rfl
def blinkmoth : CardSubtype := ofChunk chunk_cr02 16 "Blinkmoth" rfl
def boar : CardSubtype := ofChunk chunk_cr02 17 "Boar" rfl
def borg : CardSubtype := ofChunk chunk_cr02 19 "Borg" rfl
def cat : CardSubtype := ofChunk chunk_cr03 7 "Cat" rfl
def centaur : CardSubtype := ofChunk chunk_cr03 8 "Centaur" rfl
def citizen : CardSubtype := ofChunk chunk_cr03 11 "Citizen" rfl
def cleric : CardSubtype := ofChunk chunk_cr03 12 "Cleric" rfl
def clown : CardSubtype := ofChunk chunk_cr03 13 "Clown" rfl
def construct : CardSubtype := ofChunk chunk_cr03 15 "Construct" rfl
def crocodile : CardSubtype := ofChunk chunk_cr03 19 "Crocodile" rfl
def ctan : CardSubtype := ofChunk chunk_cr03 20 "C'tan" rfl
def demon : CardSubtype := ofChunk chunk_cr04 3 "Demon" rfl
def detective : CardSubtype := ofChunk chunk_cr04 6 "Detective" rfl
def devil : CardSubtype := ofChunk chunk_cr04 7 "Devil" rfl
def dinosaur : CardSubtype := ofChunk chunk_cr04 8 "Dinosaur" rfl
def doctor : CardSubtype := ofChunk chunk_cr04 10 "Doctor" rfl
def dog : CardSubtype := ofChunk chunk_cr04 11 "Dog" rfl
def dragon : CardSubtype := ofChunk chunk_cr04 12 "Dragon" rfl
def drake : CardSubtype := ofChunk chunk_cr04 13 "Drake" rfl
def drone : CardSubtype := ofChunk chunk_cr04 16 "Drone" rfl
def druid : CardSubtype := ofChunk chunk_cr04 17 "Druid" rfl
def dryad : CardSubtype := ofChunk chunk_cr04 18 "Dryad" rfl
def dwarf : CardSubtype := ofChunk chunk_cr04 19 "Dwarf" rfl
def elAurian : CardSubtype := ofChunk chunk_cr05 4 "El-Aurian" rfl
def elder : CardSubtype := ofChunk chunk_cr05 5 "Elder" rfl
def eldrazi : CardSubtype := ofChunk chunk_cr05 6 "Eldrazi" rfl
def elemental : CardSubtype := ofChunk chunk_cr05 7 "Elemental" rfl
def elephant : CardSubtype := ofChunk chunk_cr05 8 "Elephant" rfl
def elf : CardSubtype := ofChunk chunk_cr05 9 "Elf" rfl
def faerie : CardSubtype := ofChunk chunk_cr05 15 "Faerie" rfl
def fish : CardSubtype := ofChunk chunk_cr05 18 "Fish" rfl
def fox : CardSubtype := ofChunk chunk_cr05 20 "Fox" rfl
def fractal : CardSubtype := ofChunk chunk_cr05 21 "Fractal" rfl
def frog : CardSubtype := ofChunk chunk_cr05 22 "Frog" rfl
def fungus : CardSubtype := ofChunk chunk_cr05 23 "Fungus" rfl
def germ : CardSubtype := ofChunk chunk_cr06 3 "Germ" rfl
def giant : CardSubtype := ofChunk chunk_cr06 4 "Giant" rfl
def gnome : CardSubtype := ofChunk chunk_cr06 9 "Gnome" rfl
def goblin : CardSubtype := ofChunk chunk_cr06 11 "Goblin" rfl
def god : CardSubtype := ofChunk chunk_cr06 12 "God" rfl
def golem : CardSubtype := ofChunk chunk_cr06 13 "Golem" rfl
def gorgon : CardSubtype := ofChunk chunk_cr06 14 "Gorgon" rfl
def griffin : CardSubtype := ofChunk chunk_cr06 18 "Griffin" rfl
def halfling : CardSubtype := ofChunk chunk_cr06 21 "Halfling" rfl
def hero : CardSubtype := ofChunk chunk_cr06 26 "Hero" rfl
def homunculus : CardSubtype := ofChunk chunk_cr06 31 "Homunculus" rfl
def horror : CardSubtype := ofChunk chunk_cr06 32 "Horror" rfl
def horse : CardSubtype := ofChunk chunk_cr06 33 "Horse" rfl
def human : CardSubtype := ofChunk chunk_cr06 34 "Human" rfl
def hydra : CardSubtype := ofChunk chunk_cr06 35 "Hydra" rfl
def illusion : CardSubtype := ofChunk chunk_cr07 1 "Illusion" rfl
def imp : CardSubtype := ofChunk chunk_cr07 3 "Imp" rfl
def insect : CardSubtype := ofChunk chunk_cr07 8 "Insect" rfl
def jemHadar : CardSubtype := ofChunk chunk_cr07 11 "Jem'Hadar" rfl
def klingon : CardSubtype := ofChunk chunk_cr07 18 "Klingon" rfl
def knight : CardSubtype := ofChunk chunk_cr07 19 "Knight" rfl
def kobold : CardSubtype := ofChunk chunk_cr07 20 "Kobold" rfl
def kraken : CardSubtype := ofChunk chunk_cr07 22 "Kraken" rfl
def leviathan : CardSubtype := ofChunk chunk_cr07 31 "Leviathan" rfl
def lizard : CardSubtype := ofChunk chunk_cr07 34 "Lizard" rfl
def mercenary : CardSubtype := ofChunk chunk_cr08 5 "Mercenary" rfl
def merfolk : CardSubtype := ofChunk chunk_cr08 6 "Merfolk" rfl
def minion : CardSubtype := ofChunk chunk_cr08 8 "Minion" rfl
def minotaur : CardSubtype := ofChunk chunk_cr08 9 "Minotaur" rfl
def mite : CardSubtype := ofChunk chunk_cr08 10 "Mite" rfl
def monk : CardSubtype := ofChunk chunk_cr08 14 "Monk" rfl
def moogle : CardSubtype := ofChunk chunk_cr08 16 "Moogle" rfl
def mount : CardSubtype := ofChunk chunk_cr08 18 "Mount" rfl
def mouse : CardSubtype := ofChunk chunk_cr08 19 "Mouse" rfl
def mutant : CardSubtype := ofChunk chunk_cr08 20 "Mutant" rfl
def myr : CardSubtype := ofChunk chunk_cr08 21 "Myr" rfl
def nakuhl : CardSubtype := ofChunk chunk_cr09 0 "Na'kuhl" rfl
def ninja : CardSubtype := ofChunk chunk_cr09 6 "Ninja" rfl
def noble : CardSubtype := ofChunk chunk_cr09 7 "Noble" rfl
def octopus : CardSubtype := ofChunk chunk_cr09 12 "Octopus" rfl
def officer : CardSubtype := ofChunk chunk_cr09 13 "Officer" rfl
def ogre : CardSubtype := ofChunk chunk_cr09 14 "Ogre" rfl
def ooze : CardSubtype := ofChunk chunk_cr09 15 "Ooze" rfl
def orc : CardSubtype := ofChunk chunk_cr09 17 "Orc" rfl
def ox : CardSubtype := ofChunk chunk_cr09 22 "Ox" rfl
def pegasus : CardSubtype := ofChunk chunk_cr10 3 "Pegasus" rfl
def phoenix : CardSubtype := ofChunk chunk_cr10 8 "Phoenix" rfl
def phyrexian : CardSubtype := ofChunk chunk_cr10 9 "Phyrexian" rfl
def pilot : CardSubtype := ofChunk chunk_cr10 10 "Pilot" rfl
def pirate : CardSubtype := ofChunk chunk_cr10 12 "Pirate" rfl
def plant : CardSubtype := ofChunk chunk_cr10 13 "Plant" rfl
def q : CardSubtype := ofChunk chunk_cr10 21 "Q" rfl
def rabbit : CardSubtype := ofChunk chunk_cr10 23 "Rabbit" rfl
def ranger : CardSubtype := ofChunk chunk_cr10 25 "Ranger" rfl
def rat : CardSubtype := ofChunk chunk_cr10 26 "Rat" rfl
def rebel : CardSubtype := ofChunk chunk_cr10 27 "Rebel" rfl
def rhino : CardSubtype := ofChunk chunk_cr10 29 "Rhino" rfl
def robot : CardSubtype := ofChunk chunk_cr10 31 "Robot" rfl
def rogue : CardSubtype := ofChunk chunk_cr10 32 "Rogue" rfl
def romulan : CardSubtype := ofChunk chunk_cr10 33 "Romulan" rfl
def samurai : CardSubtype := ofChunk chunk_cr11 2 "Samurai" rfl
def saproling : CardSubtype := ofChunk chunk_cr11 4 "Saproling" rfl
def satyr : CardSubtype := ofChunk chunk_cr11 5 "Satyr" rfl
def scientist : CardSubtype := ofChunk chunk_cr11 7 "Scientist" rfl
def scion : CardSubtype := ofChunk chunk_cr11 8 "Scion" rfl
def scout : CardSubtype := ofChunk chunk_cr11 10 "Scout" rfl
def sculpture : CardSubtype := ofChunk chunk_cr11 11 "Sculpture" rfl
def serpent : CardSubtype := ofChunk chunk_cr11 14 "Serpent" rfl
def servo : CardSubtype := ofChunk chunk_cr11 15 "Servo" rfl
def shade : CardSubtype := ofChunk chunk_cr11 16 "Shade" rfl
def shaman : CardSubtype := ofChunk chunk_cr11 17 "Shaman" rfl
def shapeshifter : CardSubtype := ofChunk chunk_cr11 18 "Shapeshifter" rfl
def shark : CardSubtype := ofChunk chunk_cr11 19 "Shark" rfl
def shiar : CardSubtype := ofChunk chunk_cr11 21 "Shi'ar" rfl
def skeleton : CardSubtype := ofChunk chunk_cr11 23 "Skeleton" rfl
def sliver : CardSubtype := ofChunk chunk_cr11 27 "Sliver" rfl
def snake : CardSubtype := ofChunk chunk_cr12 1 "Snake" rfl
def soldier : CardSubtype := ofChunk chunk_cr12 2 "Soldier" rfl
def sorcerer : CardSubtype := ofChunk chunk_cr12 4 "Sorcerer" rfl
def spawn : CardSubtype := ofChunk chunk_cr12 5 "Spawn" rfl
def spellshaper : CardSubtype := ofChunk chunk_cr12 7 "Spellshaper" rfl
def sphinx : CardSubtype := ofChunk chunk_cr12 8 "Sphinx" rfl
def spider : CardSubtype := ofChunk chunk_cr12 9 "Spider" rfl
def spirit : CardSubtype := ofChunk chunk_cr12 11 "Spirit" rfl
def squirrel : CardSubtype := ofChunk chunk_cr12 16 "Squirrel" rfl
def survivor : CardSubtype := ofChunk chunk_cr12 19 "Survivor" rfl
def symbiote : CardSubtype := ofChunk chunk_cr12 20 "Symbiote" rfl
def tentacle : CardSubtype := ofChunk chunk_cr13 4 "Tentacle" rfl
def thopter : CardSubtype := ofChunk chunk_cr13 8 "Thopter" rfl
def timeLord : CardSubtype := ofChunk chunk_cr01 0 "Time Lord" rfl
def treefolk : CardSubtype := ofChunk chunk_cr13 13 "Treefolk" rfl
def troll : CardSubtype := ofChunk chunk_cr13 18 "Troll" rfl
def turtle : CardSubtype := ofChunk chunk_cr13 19 "Turtle" rfl
def unicorn : CardSubtype := ofChunk chunk_cr13 21 "Unicorn" rfl
def vampire : CardSubtype := ofChunk chunk_cr13 23 "Vampire" rfl
def vauNakat : CardSubtype := ofChunk chunk_cr13 25 "Vau-N'Akat" rfl
def vedalken : CardSubtype := ofChunk chunk_cr13 26 "Vedalken" rfl
def villain : CardSubtype := ofChunk chunk_cr13 27 "Villain" rfl
def vulcan : CardSubtype := ofChunk chunk_cr13 30 "Vulcan" rfl
def wall : CardSubtype := ofChunk chunk_cr14 0 "Wall" rfl
def warlock : CardSubtype := ofChunk chunk_cr14 2 "Warlock" rfl
def warrior : CardSubtype := ofChunk chunk_cr14 3 "Warrior" rfl
def werewolf : CardSubtype := ofChunk chunk_cr14 6 "Werewolf" rfl
def wizard : CardSubtype := ofChunk chunk_cr14 8 "Wizard" rfl
def wolf : CardSubtype := ofChunk chunk_cr14 9 "Wolf" rfl
def wraith : CardSubtype := ofChunk chunk_cr14 13 "Wraith" rfl
def wurm : CardSubtype := ofChunk chunk_cr14 14 "Wurm" rfl
def zombie : CardSubtype := ofChunk chunk_cr14 17 "Zombie" rfl
def armored : CardSubtype := ofChunk chunk_cr14 19 "Armored" rfl
def athlete : CardSubtype := ofChunk chunk_cr14 20 "Athlete" rfl
def champion : CardSubtype := ofChunk chunk_cr14 21 "Champion" rfl
def cow : CardSubtype := ofChunk chunk_cr14 22 "Cow" rfl
def naga : CardSubtype := ofChunk chunk_cr14 23 "Naga" rfl
def spuzzem : CardSubtype := ofChunk chunk_cr14 24 "Spuzzem" rfl

-- Planar, dungeon, and battle subtypes (CR 205.3n–q)
def bolassMeditationRealm : CardSubtype := ofChunk chunk_pl1 12 "Bolas's Meditation Realm" rfl
def kamigawa : CardSubtype := ofChunk chunk_pl2 7 "Kamigawa" rfl
def theAbyss : CardSubtype := ofChunk chunk_pl1 0 "The Abyss" rfl
def zendikar : CardSubtype := ofChunk chunk_pl3 24 "Zendikar" rfl
def undercity : CardSubtype := ofChunk chunk_dungeon 0 "Undercity" rfl
def siege : CardSubtype := ofChunk chunk_battle 0 "Siege" rfl
def secretMission : CardSubtype := ofChunk chunk_conspiracy 0 "Secret Mission" rfl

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

/-- True when `sub` is a nonbasic land type (CR 205.3i, e.g. Cave, Desert, Gate, Urza's). -/
def isNonbasicLandType (sub : CardSubtype) : Bool :=
  sub.kind == .land && !sub.isBasicLandType

/-- The five basic land types (CR 205.3i / 305.6). -/
def basicLandSubtypes : Array CardSubtype :=
  #[plains, island, swamp, mountain, forest]

/-- Every official CR 205.3i land subtype (the five basic land types plus all official
nonbasic land types; excludes MB2 playtest-only land subtypes). -/
def allLandSubtypes : Array CardSubtype :=
  subtypeEntries.filterMap fun e =>
    if e.kind == .land && e.name != "Omenpath" && e.name != "Ulamog's" then
      some e.subtype
    else none

/-- Every official CR 205.3i nonbasic land subtype (Cave, Desert, Gate, Lair, Locus,
Mine, Planet, Power-Plant, Sphere, Tower, Town, Urza's; CR 205.3i). -/
def allNonbasicLandSubtypes : Array CardSubtype :=
  allLandSubtypes.filter (!·.isBasicLandType)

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
  | .conspiracy => ts.contains .conspiracy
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
      (if types.any fun t => t == .creature || t == .kindred then
        creatureTypes.filter fun s => (s.splitOn " ").length > 1
      else []) ++
      (if types.any (· == .conspiracy) then
        conspiracyTypes.filter fun s => (s.splitOn " ").length > 1
      else [])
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
