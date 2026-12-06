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
  "Yanggu", "Yanling", "Zariel"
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
  "Zubera"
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
  (.battle, battleTypes)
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
  battleTypes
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
    (hbound : out.size + names.length < UInt16.size) :
    SubtypeBuildInv (pushSubtypeGroup kind names seen out).1
      (pushSubtypeGroup kind names seen out).2 ∧
    (∀ s, (∃ e ∈ (pushSubtypeGroup kind names seen out).2, e.name = s) ↔
      (∃ e ∈ out, e.name = s) ∨ s ∈ names) := by
  induction names generalizing seen out with
  | nil =>
    exact ⟨hinv, by simp [pushSubtypeGroup]⟩
  | cons name rest ih =>
    simp only [pushSubtypeGroup, List.length_cons] at hbound ⊢
    by_cases hc : seen.contains name = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hinv', hmem'⟩ := ih seen out hinv (by omega)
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
        refine ⟨?_, ?_, ?_, ?_⟩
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
      have hbound1 : out1.size + rest.length < UInt16.size := by
        simp only [out1, Array.size_push]
        omega
      have ⟨hinv', hmem'⟩ := ih seen1 out1 hinv1 hbound1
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
    (hbound : out.size + (groups.map (fun g => g.2.length)).sum < UInt16.size) :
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
    have hsz1 := pushSubtypeGroup_size_le kind names seen out
    have ⟨hinv2, hmem2⟩ := ih _ _ hinv1 (by omega)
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
  have ha : artifactTypes.length = 24 := rfl
  have he : enchantmentTypes.length = 13 := rfl
  have hl : landTypes.length = 17 := rfl
  have hp1 : planeswalkerTypes1.length = 32 := rfl
  have hp2 : planeswalkerTypes2.length = 22 := rfl
  have hp3 : planeswalkerTypes3.length = 33 := rfl
  have hpw : planeswalkerTypes.length = 87 := by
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
  have hc14 : creatureTypes14.length = 19 := rfl
  have hcr : creatureTypes.length = 368 := by
    simp only [creatureTypes, List.length_append,
      hc01, hc02, hc03, hc04, hc05, hc06, hc07, hc08, hc09, hc10, hc11, hc12, hc13, hc14]
  have hpl1 : planarTypes1.length = 28 := rfl
  have hpl2 : planarTypes2.length = 28 := rfl
  have hpl3 : planarTypes3.length = 26 := rfl
  have hpl : planarTypes.length = 82 := by
    simp only [planarTypes, List.length_append, hpl1, hpl2, hpl3]
  have hd : dungeonTypes.length = 1 := rfl
  have hb : battleTypes.length = 1 := rfl
  have hu : UInt16.size = 65536 := rfl
  simp only [subtypeGroups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ha, he, hl, hpw, hs, hcr, hpl, hd, hb, hu]
  omega

private theorem subtypeEntries_build :
    SubtypeBuildInv (foldSubtypeGroups subtypeGroups ({} : Std.HashSet String) #[]).1
      subtypeEntries ∧
    (∀ s, (∃ e ∈ subtypeEntries, e.name = s) ↔ ∃ g ∈ subtypeGroups, s ∈ g.2) := by
  have hinit : SubtypeBuildInv ({} : Std.HashSet String) #[] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s
      simp
    · intro i _ hi
      simp at hi
    · intro i hi
      simp at hi
    · intro e he
      simp at he
  have h := foldSubtypeGroups_inv subtypeGroups ({} : Std.HashSet String) #[] hinit
    (by simpa using subtypeGroups_total_lt_uint16)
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
  battleTypes.contains name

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
    (subtypeEntries.find? (fun e => e.name == name)).isSome = true := by
  have ⟨e, he, hname⟩ := (mem_subtypeEntries_name_iff name).mpr h
  cases hfind : subtypeEntries.find? (fun e => e.name == name) with
  | some _ => rfl
  | none =>
    have hnone := Array.find?_eq_none.mp hfind e he
    simp [hname] at hnone

/-- Intern a known subtype by its exact canonical CR 205.3 printed name,
discharging membership at compile time without `panic!`. -/
def ofName (name : String) (h : isCanonicalName name = true := by decide) : CardSubtype :=
  ((subtypeEntries.find? (fun e => e.name == name)).get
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
  have hsome : subtypeEntries.find? (fun e => e.name == name) =
      some ((subtypeEntries.find? (fun e => e.name == name)).get
        (find?_subtypeEntries_isSome_of_isCanonicalName name h)) := by
    simp
  exact mem_subtypeEntries_valid (Array.mem_of_find?_eq_some hsome)

theorem ofName_englishName (name : String) (h : isCanonicalName name = true) :
    (ofName name h).englishName = name := by
  have hvalid : (ofName name h).Valid := ofName_valid name h
  unfold englishName
  simp only [hvalid, ↓reduceDIte, entry]
  let e := (subtypeEntries.find? (fun e => e.name == name)).get
    (find?_subtypeEntries_isSome_of_isCanonicalName name h)
  have hsome : subtypeEntries.find? (fun e => e.name == name) = some e := by
    simp [e]
  have hmem : e ∈ subtypeEntries := Array.mem_of_find?_eq_some hsome
  have hname : e.name = name := by
    have hp := Array.find?_some hsome
    simpa using hp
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

local syntax "find_in_subtype_list" : tactic
local macro_rules
  | `(tactic| find_in_subtype_list) =>
    `(tactic| (first | exact List.mem_cons_self | (apply List.mem_cons_of_mem; find_in_subtype_list)))

private theorem isCanon_artifact {s : String} (h : s ∈ artifactTypes) : isCanonicalName s = true := by
  simp [isCanonicalName, List.contains_eq_mem, h]
private theorem isCanon_enchantment {s : String} (h : s ∈ enchantmentTypes) : isCanonicalName s = true := by
  simp [isCanonicalName, List.contains_eq_mem, h]
private theorem isCanon_land {s : String} (h : s ∈ landTypes) : isCanonicalName s = true := by
  simp [isCanonicalName, List.contains_eq_mem, h]
private theorem isCanon_pw1 {s : String} (h : s ∈ planeswalkerTypes1) : isCanonicalName s = true := by
  simp [isCanonicalName, planeswalkerTypes, List.contains_eq_mem, h]
private theorem isCanon_pw2 {s : String} (h : s ∈ planeswalkerTypes2) : isCanonicalName s = true := by
  simp [isCanonicalName, planeswalkerTypes, List.contains_eq_mem, h]
private theorem isCanon_pw3 {s : String} (h : s ∈ planeswalkerTypes3) : isCanonicalName s = true := by
  simp [isCanonicalName, planeswalkerTypes, List.contains_eq_mem, h]
private theorem isCanon_spell {s : String} (h : s ∈ spellTypes) : isCanonicalName s = true := by
  simp [isCanonicalName, List.contains_eq_mem, h]
private theorem isCanon_cr01 {s : String} (h : s ∈ creatureTypes01) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr02 {s : String} (h : s ∈ creatureTypes02) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr03 {s : String} (h : s ∈ creatureTypes03) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr04 {s : String} (h : s ∈ creatureTypes04) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr05 {s : String} (h : s ∈ creatureTypes05) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr06 {s : String} (h : s ∈ creatureTypes06) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr07 {s : String} (h : s ∈ creatureTypes07) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr08 {s : String} (h : s ∈ creatureTypes08) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr09 {s : String} (h : s ∈ creatureTypes09) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr10 {s : String} (h : s ∈ creatureTypes10) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr11 {s : String} (h : s ∈ creatureTypes11) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr12 {s : String} (h : s ∈ creatureTypes12) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr13 {s : String} (h : s ∈ creatureTypes13) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_cr14 {s : String} (h : s ∈ creatureTypes14) : isCanonicalName s = true := by
  simp [isCanonicalName, creatureTypes, List.contains_eq_mem, h]
private theorem isCanon_pl1 {s : String} (h : s ∈ planarTypes1) : isCanonicalName s = true := by
  simp [isCanonicalName, planarTypes, List.contains_eq_mem, h]
private theorem isCanon_pl2 {s : String} (h : s ∈ planarTypes2) : isCanonicalName s = true := by
  simp [isCanonicalName, planarTypes, List.contains_eq_mem, h]
private theorem isCanon_pl3 {s : String} (h : s ∈ planarTypes3) : isCanonicalName s = true := by
  simp [isCanonicalName, planarTypes, List.contains_eq_mem, h]
private theorem isCanon_dungeon {s : String} (h : s ∈ dungeonTypes) : isCanonicalName s = true := by
  simp [isCanonicalName, List.contains_eq_mem, h]
private theorem isCanon_battle {s : String} (h : s ∈ battleTypes) : isCanonicalName s = true := by
  simp [isCanonicalName, List.contains_eq_mem, h]

local macro "ofChunk " lem:ident lst:ident s:str : term =>
  `(ofName $s ($lem (by unfold $lst; find_in_subtype_list)))

/-! ### Named `CardSubtype` constants referenced directly in Lean code -/

-- Artifact subtypes (CR 205.3g)
def attraction : CardSubtype := ofChunk isCanon_artifact artifactTypes "Attraction"
def blood : CardSubtype := ofChunk isCanon_artifact artifactTypes "Blood"
def clue : CardSubtype := ofChunk isCanon_artifact artifactTypes "Clue"
def communicator : CardSubtype := ofChunk isCanon_artifact artifactTypes "Communicator"
def equipment : CardSubtype := ofChunk isCanon_artifact artifactTypes "Equipment"
def food : CardSubtype := ofChunk isCanon_artifact artifactTypes "Food"
def gold : CardSubtype := ofChunk isCanon_artifact artifactTypes "Gold"
def heartwood : CardSubtype := ofChunk isCanon_artifact artifactTypes "Heartwood"
def incubator : CardSubtype := ofChunk isCanon_artifact artifactTypes "Incubator"
def junk : CardSubtype := ofChunk isCanon_artifact artifactTypes "Junk"
def lander : CardSubtype := ofChunk isCanon_artifact artifactTypes "Lander"
def map : CardSubtype := ofChunk isCanon_artifact artifactTypes "Map"
def mutagen : CardSubtype := ofChunk isCanon_artifact artifactTypes "Mutagen"
def powerstone : CardSubtype := ofChunk isCanon_artifact artifactTypes "Powerstone"
def spacecraft : CardSubtype := ofChunk isCanon_artifact artifactTypes "Spacecraft"
def treasure : CardSubtype := ofChunk isCanon_artifact artifactTypes "Treasure"
def vehicle : CardSubtype := ofChunk isCanon_artifact artifactTypes "Vehicle"
def vibranium : CardSubtype := ofChunk isCanon_artifact artifactTypes "Vibranium"

-- Enchantment subtypes (CR 205.3h)
def aura : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Aura"
def «case» : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Case"
def «class» : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Class"
def curse : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Curse"
def plan : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Plan"
def role : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Role"
def room : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Room"
def rune : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Rune"
def saga : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Saga"
def shrine : CardSubtype := ofChunk isCanon_enchantment enchantmentTypes "Shrine"

-- Land subtypes (CR 205.3i)
def cave : CardSubtype := ofChunk isCanon_land landTypes "Cave"
def desert : CardSubtype := ofChunk isCanon_land landTypes "Desert"
def forest : CardSubtype := ofChunk isCanon_land landTypes "Forest"
def gate : CardSubtype := ofChunk isCanon_land landTypes "Gate"
def island : CardSubtype := ofChunk isCanon_land landTypes "Island"
def lair : CardSubtype := ofChunk isCanon_land landTypes "Lair"
def locus : CardSubtype := ofChunk isCanon_land landTypes "Locus"
def mine : CardSubtype := ofChunk isCanon_land landTypes "Mine"
def mountain : CardSubtype := ofChunk isCanon_land landTypes "Mountain"
def plains : CardSubtype := ofChunk isCanon_land landTypes "Plains"
def planet : CardSubtype := ofChunk isCanon_land landTypes "Planet"
def powerPlant : CardSubtype := ofChunk isCanon_land landTypes "Power-Plant"
def sphere : CardSubtype := ofChunk isCanon_land landTypes "Sphere"
def swamp : CardSubtype := ofChunk isCanon_land landTypes "Swamp"
def tower : CardSubtype := ofChunk isCanon_land landTypes "Tower"
def town : CardSubtype := ofChunk isCanon_land landTypes "Town"
def urzas : CardSubtype := ofChunk isCanon_land landTypes "Urza's"

-- Planeswalker subtypes (CR 205.3j)
def ajani : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Ajani"
def arzakon : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Arzakon"
def bolas : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Bolas"
def chandra : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Chandra"
def elspeth : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Elspeth"
def garruk : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Garruk"
def gideon : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Gideon"
def greensleeves : CardSubtype := ofChunk isCanon_pw1 planeswalkerTypes1 "Greensleeves"
def jace : CardSubtype := ofChunk isCanon_pw2 planeswalkerTypes2 "Jace"
def karn : CardSubtype := ofChunk isCanon_pw2 planeswalkerTypes2 "Karn"
def liliana : CardSubtype := ofChunk isCanon_pw2 planeswalkerTypes2 "Liliana"
def nissa : CardSubtype := ofChunk isCanon_pw2 planeswalkerTypes2 "Nissa"
def ral : CardSubtype := ofChunk isCanon_pw3 planeswalkerTypes3 "Ral"
def teferi : CardSubtype := ofChunk isCanon_pw3 planeswalkerTypes3 "Teferi"
def ugin : CardSubtype := ofChunk isCanon_pw3 planeswalkerTypes3 "Ugin"
def urza : CardSubtype := ofChunk isCanon_pw3 planeswalkerTypes3 "Urza"

-- Spell subtypes (CR 205.3k)
def adventure : CardSubtype := ofChunk isCanon_spell spellTypes "Adventure"
def arcane : CardSubtype := ofChunk isCanon_spell spellTypes "Arcane"
def lesson : CardSubtype := ofChunk isCanon_spell spellTypes "Lesson"
def omen : CardSubtype := ofChunk isCanon_spell spellTypes "Omen"
def trap : CardSubtype := ofChunk isCanon_spell spellTypes "Trap"

-- Creature subtypes (CR 205.3m)
def advisor : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Advisor"
def alien : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Alien"
def ally : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Ally"
def andorian : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Andorian"
def angel : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Angel"
def ape : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Ape"
def archer : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Archer"
def army : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Army"
def artificer : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Artificer"
def assassin : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Assassin"
def assemblyWorker : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Assembly-Worker"
def avatar : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Avatar"
def bard : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Bard"
def bat : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Bat"
def bear : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Bear"
def beast : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Beast"
def berserker : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Berserker"
def bird : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Bird"
def boar : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Boar"
def borg : CardSubtype := ofChunk isCanon_cr02 creatureTypes02 "Borg"
def cat : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "Cat"
def centaur : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "Centaur"
def citizen : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "Citizen"
def cleric : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "Cleric"
def construct : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "Construct"
def crocodile : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "Crocodile"
def ctan : CardSubtype := ofChunk isCanon_cr03 creatureTypes03 "C'tan"
def demon : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Demon"
def detective : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Detective"
def devil : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Devil"
def dinosaur : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Dinosaur"
def doctor : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Doctor"
def dog : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Dog"
def dragon : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Dragon"
def drake : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Drake"
def drone : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Drone"
def druid : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Druid"
def dryad : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Dryad"
def dwarf : CardSubtype := ofChunk isCanon_cr04 creatureTypes04 "Dwarf"
def elAurian : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "El-Aurian"
def elder : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Elder"
def eldrazi : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Eldrazi"
def elemental : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Elemental"
def elephant : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Elephant"
def elf : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Elf"
def faerie : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Faerie"
def fish : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Fish"
def fox : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Fox"
def frog : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Frog"
def fungus : CardSubtype := ofChunk isCanon_cr05 creatureTypes05 "Fungus"
def germ : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Germ"
def giant : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Giant"
def gnome : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Gnome"
def goblin : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Goblin"
def god : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "God"
def golem : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Golem"
def gorgon : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Gorgon"
def griffin : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Griffin"
def halfling : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Halfling"
def hero : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Hero"
def homunculus : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Homunculus"
def horror : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Horror"
def horse : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Horse"
def human : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Human"
def hydra : CardSubtype := ofChunk isCanon_cr06 creatureTypes06 "Hydra"
def illusion : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Illusion"
def imp : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Imp"
def insect : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Insect"
def jemHadar : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Jem'Hadar"
def klingon : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Klingon"
def knight : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Knight"
def kobold : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Kobold"
def kraken : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Kraken"
def leviathan : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Leviathan"
def lizard : CardSubtype := ofChunk isCanon_cr07 creatureTypes07 "Lizard"
def mercenary : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Mercenary"
def merfolk : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Merfolk"
def minion : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Minion"
def minotaur : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Minotaur"
def mite : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Mite"
def monk : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Monk"
def mouse : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Mouse"
def mutant : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Mutant"
def myr : CardSubtype := ofChunk isCanon_cr08 creatureTypes08 "Myr"
def nakuhl : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Na'kuhl"
def ninja : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Ninja"
def noble : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Noble"
def octopus : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Octopus"
def officer : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Officer"
def ogre : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Ogre"
def ooze : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Ooze"
def orc : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Orc"
def ox : CardSubtype := ofChunk isCanon_cr09 creatureTypes09 "Ox"
def pegasus : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Pegasus"
def phoenix : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Phoenix"
def phyrexian : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Phyrexian"
def pilot : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Pilot"
def pirate : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Pirate"
def plant : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Plant"
def q : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Q"
def rabbit : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Rabbit"
def ranger : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Ranger"
def rat : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Rat"
def rebel : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Rebel"
def rhino : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Rhino"
def robot : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Robot"
def rogue : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Rogue"
def romulan : CardSubtype := ofChunk isCanon_cr10 creatureTypes10 "Romulan"
def samurai : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Samurai"
def saproling : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Saproling"
def satyr : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Satyr"
def scientist : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Scientist"
def scout : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Scout"
def sculpture : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Sculpture"
def serpent : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Serpent"
def servo : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Servo"
def shade : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Shade"
def shaman : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Shaman"
def shapeshifter : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Shapeshifter"
def shark : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Shark"
def shiar : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Shi'ar"
def skeleton : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Skeleton"
def sliver : CardSubtype := ofChunk isCanon_cr11 creatureTypes11 "Sliver"
def snake : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Snake"
def soldier : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Soldier"
def sorcerer : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Sorcerer"
def sphinx : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Sphinx"
def spider : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Spider"
def spirit : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Spirit"
def squirrel : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Squirrel"
def survivor : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Survivor"
def symbiote : CardSubtype := ofChunk isCanon_cr12 creatureTypes12 "Symbiote"
def tentacle : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Tentacle"
def thopter : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Thopter"
def timeLord : CardSubtype := ofChunk isCanon_cr01 creatureTypes01 "Time Lord"
def treefolk : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Treefolk"
def troll : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Troll"
def turtle : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Turtle"
def unicorn : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Unicorn"
def vampire : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Vampire"
def vauNakat : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Vau-N'Akat"
def vedalken : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Vedalken"
def villain : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Villain"
def vulcan : CardSubtype := ofChunk isCanon_cr13 creatureTypes13 "Vulcan"
def wall : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Wall"
def warlock : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Warlock"
def warrior : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Warrior"
def werewolf : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Werewolf"
def wizard : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Wizard"
def wolf : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Wolf"
def wraith : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Wraith"
def wurm : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Wurm"
def zombie : CardSubtype := ofChunk isCanon_cr14 creatureTypes14 "Zombie"

-- Planar, dungeon, and battle subtypes (CR 205.3n–q)
def bolassMeditationRealm : CardSubtype := ofChunk isCanon_pl1 planarTypes1 "Bolas's Meditation Realm"
def kamigawa : CardSubtype := ofChunk isCanon_pl2 planarTypes2 "Kamigawa"
def theAbyss : CardSubtype := ofChunk isCanon_pl1 planarTypes1 "The Abyss"
def zendikar : CardSubtype := ofChunk isCanon_pl3 planarTypes3 "Zendikar"
def undercity : CardSubtype := ofChunk isCanon_dungeon dungeonTypes "Undercity"
def siege : CardSubtype := ofChunk isCanon_battle battleTypes "Siege"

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
