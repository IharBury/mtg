import Std.Data.HashSet
import Mtg.Engine.Card.CardRepr
import Mtg.Engine.Card.NamedCards
import Mtg.Engine.Catalog.Supported
import Mtg.Engine.OracleData
import Mtg.Demo.DeckList
import Mtg.Demo.WelcomeDecks

/-!
Native full-catalog verification gate:
- Smoke-checks `parseOracleCard` on representative printed cards.
- Verifies per-set sizes, non-empty names, per-set name uniqueness, spot-check
  card names, `modellingError? == none`, FRA prepare-face completeness, and
  structural `parseOracleCard (renderFullOracle c) == .ok c` round-trips across
  all cards in `supportedCatalogCards`.
- Verifies full-catalog `Mtg.Demo.supportedCard?` lookups and
  `Mtg.Demo.parseDeckList` round-trip over `Mtg.Demo.hobbitRed`.
- Verifies catalog-to-ruling card-name coverage across MSH, FRA, FRC, TRK, TRC,
  SDS, MBC, MBA, SPG, SLZ, PRM, MSC, MAR, SOS, SOC, SOA, TMT, TMC, PZA, ECL, ECC, TLA, TLE, SPM, SPE, OM1, OMB, EOE, EOC, EOS, FIN, FIC, FCA, and TDM against `uniqueOracleRulings`.
-/

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Demo

def expect (name : String) (text : String) (ok : CardDef → Bool) : IO Nat := do
  match parseOracleCard text with
  | .error e =>
    IO.println s!"PARSE {name}: {e}"
    return 1
  | .ok c =>
    if ok c then return 0
    else
      IO.println s!"MISMATCH {name}"
      return 1

def checkInvariant (label : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  else
    IO.println s!"INVARIANT FAIL: {label}"
    return 1

def nameSetOf (cards : Array CardDef) : Std.HashSet String × Array String :=
  cards.foldl (init := (Std.HashSet.emptyWithCapacity cards.size, #[])) fun (seen, dups) c =>
    if seen.contains c.name then (seen, dups.push c.name)
    else (seen.insert c.name, dups)

def checkSetRulingCoverage (setCode setLabel catalogLabel : String)
    (rulings : Array OracleRuling) (names : Std.HashSet String)
    (expCards expAssocs : Nat) (splitSlash : Bool := false) : IO Nat := do
  let has (name : String) : Bool :=
    if splitSlash then names.contains ((name.splitOn " // ").headD name)
    else names.contains name
  let mut fails : Nat := 0
  fails := fails + (← checkInvariant s!"{setLabel} ruling cards in {catalogLabel}"
    (rulings.all fun r =>
      r.cards.any has &&
        (if r.sets.all (· == setCode) then r.cards.all has else true)))
  let (ruledCards, assocCount) :=
    rulings.foldl (init := ((Std.HashSet.emptyWithCapacity (expCards + 16) : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if has n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"{setLabel} unique ruled cards == {expCards} (got {ruledCards.size})"
    (ruledCards.size == expCards))
  fails := fails + (← checkInvariant s!"{setLabel} ruling-card associations == {expAssocs} (got {assocCount})"
    (assocCount == expAssocs))
  return fails

def checkSmokeSamples : IO Nat := do
  let mut fails : Nat := 0
  fails := fails + (← expect "Grizzly Bears"
    "Grizzly Bears\n{1}{G}\nCreature — Bear\n2/2"
    (fun c => c.name == "Grizzly Bears" && c.power == some (.fixed 2) && c.toughness == some (.fixed 2) &&
      c.isCreature))
  fails := fails + (← expect "Shock"
    "Shock\n{R}\nInstant\nShock deals 2 damage to any target."
    (fun c => c.spellEffect == some (Effect.dealDamage 2) && c.isInstant))
  fails := fails + (← expect "Mountain"
    "Mountain\nBasic Land — Mountain\n({T}: Add {R}.)"
    (fun c => c.isLand && c.hasSupertype .basic && c.activatedAbilities.isEmpty))
  fails := fails + (← expect "Allure of Power"
    "My Precious\n{3}\nLegendary Artifact — Equipment\nEquipped creature has hexproof and can't be blocked.\nEquip—{2}, Pay 2 life.\n//ADV//\nAllure of Power\n{1}{B}\nInstant — Adventure\nAs an additional cost to cast this spell, sacrifice a creature.\nDraw two cards."
    (fun c =>
      match c.adventure with
      | some a => a.name == "Allure of Power" && a.spellEffect == some (Effect.draw 2) &&
          a.additionalCosts == #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature]
      | none => false))
  fails := fails + (← expect "Treasure"
    "Treasure\nArtifact — Treasure\nToken\n{T}, Sacrifice this token: Add one mana of any color."
    (fun c => c.activatedAbilities == #[ActivatedAbility.manaTapSacrificeAnyColor] && c.isArtifact))
  fails := fails + (← expect "Shock five"
    "Shock\n{R}\nInstant\nShock deals 5 damage to any target."
    (fun c => c.spellEffect == some (Effect.dealDamage 5) && c.isInstant))
  fails := fails + (← expect "Draw seven"
    "Insight\n{U}\nSorcery\nDraw seven cards."
    (fun c => c.spellEffect == some (Effect.draw 7) && c.isSorcery))
  fails := fails + (← expect "Forestcycling"
    "Wander\n{G}\nInstant\nForestcycling {2}"
    (fun c =>
      c.keywords == #[.cycling (some (.hasSubtype (.literal .forest))) (CostSpec.ofMana (ManaCost.ofGeneric 2))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.typecyclingAbility "Forest" (ManaCost.ofGeneric 2))))
  fails := fails + (← expect "Equip five"
    "Sword\n{2}\nArtifact — Equipment\nEquip {5}"
    (fun c =>
      c.keywords == #[.equip (.all #[.hasType .creature, .controlledBy .you]) (CostSpec.ofMana (ManaCost.ofGeneric 5))] &&
      c.allActivatedAbilities[0]? ==
        some (Catalog.equipAbility (ManaCost.ofGeneric 5))))
  fails := fails + (← expect "Goblin lord"
    "Warren Chief\n{1}{R}\nCreature — Goblin\n2/2\nOther Goblin creatures you control get +2/+2."
    (fun c => c.staticAbilities[0]? ==
      some (StaticAbility.otherCreaturesGet #[.goblin] 2 2)))
  fails := fails + (← expect "Thanos"
    "Thanos, the Mad Titan\n{R}{W}{B}\nLegendary Creature — Eternal Villain\n4/4\nDeathtouch, lifelink\nPower-up — {C}{W}{U}{B}{R}{G}: Put two +1/+1 counters on Thanos. Choose odd or even. Destroy each other creature with mana value of the chosen quality."
    (fun c =>
      match c.activatedAbilities.toList with
      | [ab] => ab.isPowerUp &&
        KeywordAbility.hasDeathtouch c.keywords && KeywordAbility.hasLifelink c.keywords
      | _ => false))
  return fails

def checkSetInvariantsAndRulings : IO Nat := do
  let mut fails : Nat := 0
  -- Full-catalog set sizes and per-set name uniqueness
  fails := fails + (← checkInvariant "supportedCatalogCards.size == 6680" (supportedCatalogCards.size == 6680))
  fails := fails + (← checkInvariant "hobbitCards.size == 193" (hobbitCards.size == 193))
  fails := fails + (← checkInvariant "hobbitEternalCards.size == 117" (hobbitEternalCards.size == 117))
  fails := fails + (← checkInvariant "mshCards.size == 286" (mshCards.size == 286))
  fails := fails + (← checkInvariant "realityFractureCards.size == 285" (realityFractureCards.size == 285))
  fails := fails + (← checkInvariant "realityFractureCommanderCards.size == 87" (realityFractureCommanderCards.size == 87))
  fails := fails + (← checkInvariant "starTrekCards.size == 311" (starTrekCards.size == 311))
  fails := fails + (← checkInvariant "starTrekCommanderCards.size == 351" (starTrekCommanderCards.size == 351))
  fails := fails + (← checkInvariant "starTrekStardatesCards.size == 30" (starTrekStardatesCards.size == 30))
  fails := fails + (← checkInvariant "mysteryBoosterCommanderCards.size == 70" (mysteryBoosterCommanderCards.size == 70))
  fails := fails + (← checkInvariant "mysteryBoosterCommanderAcornCards.size == 10" (mysteryBoosterCommanderAcornCards.size == 10))
  fails := fails + (← checkInvariant "specialGuestsCards.size == 148" (specialGuestsCards.size == 148))
  fails := fails + (← checkInvariant "theZetaSetCards.size == 121" (theZetaSetCards.size == 121))
  fails := fails + (← checkInvariant "prmCards.size == 29" (prmCards.size == 29))
  fails := fails + (← checkInvariant "marvelSuperHeroesCommanderCards.size == 616" (marvelSuperHeroesCommanderCards.size == 616))
  fails := fails + (← checkInvariant "marCards.size == 94" (marCards.size == 94))
  fails := fails + (← checkInvariant "secretsOfStrixhavenCards.size == 271" (secretsOfStrixhavenCards.size == 271))
  fails := fails + (← checkInvariant "secretsOfStrixhavenCommanderCards.size == 375" (secretsOfStrixhavenCommanderCards.size == 375))
  fails := fails + (← checkInvariant "secretsOfStrixhavenMysticalArchiveCards.size == 65" (secretsOfStrixhavenMysticalArchiveCards.size == 65))
  fails := fails + (← checkInvariant "teenageMutantNinjaTurtlesCards.size == 195" (teenageMutantNinjaTurtlesCards.size == 195))
  fails := fails + (← checkInvariant "teenageMutantNinjaTurtlesCommanderCards.size == 117" (teenageMutantNinjaTurtlesCommanderCards.size == 117))
  fails := fails + (← checkInvariant "teenageMutantNinjaTurtlesSourceMaterialCards.size == 20" (teenageMutantNinjaTurtlesSourceMaterialCards.size == 20))
  fails := fails + (← checkInvariant "lorwynEclipsedCards.size == 273" (lorwynEclipsedCards.size == 273))
  fails := fails + (← checkInvariant "lorwynEclipsedCommanderCards.size == 150" (lorwynEclipsedCommanderCards.size == 150))
  fails := fails + (← checkInvariant "avatarTheLastAirbenderCards.size == 286" (avatarTheLastAirbenderCards.size == 286))
  fails := fails + (← checkInvariant "avatarTheLastAirbenderExtraCards.size == 238" (avatarTheLastAirbenderExtraCards.size == 238))
  fails := fails + (← checkInvariant "marvelsSpiderManCards.size == 198" (marvelsSpiderManCards.size == 198))
  fails := fails + (← checkInvariant "marvelsSpiderManSpeCards.size == 26" (marvelsSpiderManSpeCards.size == 26))
  fails := fails + (← checkInvariant "throughTheOmenpathsCards.size == 193" (throughTheOmenpathsCards.size == 193))
  fails := fails + (← checkInvariant "omenpathsBonusSheetCards.size == 40" (omenpathsBonusSheetCards.size == 40))
  fails := fails + (← checkInvariant "edgeOfEternitiesCards.size == 266" (edgeOfEternitiesCards.size == 266))
  fails := fails + (← checkInvariant "edgeOfEternitiesCommanderCards.size == 171" (edgeOfEternitiesCommanderCards.size == 171))
  fails := fails + (← checkInvariant "edgeOfEternitiesBonusSheetCards.size == 45" (edgeOfEternitiesBonusSheetCards.size == 45))
  fails := fails + (← checkInvariant "finalFantasyCards.size == 311" (finalFantasyCards.size == 311))
  fails := fails + (← checkInvariant "finalFantasyCommanderCards.size == 339" (finalFantasyCommanderCards.size == 339))
  fails := fails + (← checkInvariant "finalFantasyThroughTheAgesCards.size == 64" (finalFantasyThroughTheAgesCards.size == 64))
  fails := fails + (← checkInvariant "tarkirDragonstormCards.size == 276" (tarkirDragonstormCards.size == 276))

  let (hobNames, hobDups) := nameSetOf hobbitCards
  let (hocNames, hocDups) := nameSetOf hobbitEternalCards
  let (mshNames, mshDups) := nameSetOf mshCards
  let (fraNames, fraDups) := nameSetOf realityFractureCards
  let (frcNames, frcDups) := nameSetOf realityFractureCommanderCards
  let (trkNames, trkDups) := nameSetOf starTrekCards
  let (trcNames, trcDups) := nameSetOf starTrekCommanderCards
  let (sdsNames, sdsDups) := nameSetOf starTrekStardatesCards
  let (mbcNames, mbcDups) := nameSetOf mysteryBoosterCommanderCards
  let (mbaNames, mbaDups) := nameSetOf mysteryBoosterCommanderAcornCards
  let (spgNames, spgDups) := nameSetOf specialGuestsCards
  let (slzNames, slzDups) := nameSetOf theZetaSetCards
  let (prmNames, prmDups) := nameSetOf prmCards
  let (mscNames, mscDups) := nameSetOf marvelSuperHeroesCommanderCards
  let (marNames, marDups) := nameSetOf marCards
  let (sosNames, sosDups) := nameSetOf secretsOfStrixhavenCards
  let (socNames, socDups) := nameSetOf secretsOfStrixhavenCommanderCards
  let (soaNames, soaDups) := nameSetOf secretsOfStrixhavenMysticalArchiveCards
  let (tmtNames, tmtDups) := nameSetOf teenageMutantNinjaTurtlesCards
  let (tmcNames, tmcDups) := nameSetOf teenageMutantNinjaTurtlesCommanderCards
  let (pzaNames, pzaDups) := nameSetOf teenageMutantNinjaTurtlesSourceMaterialCards
  let (eclNames, eclDups) := nameSetOf lorwynEclipsedCards
  let (eccNames, eccDups) := nameSetOf lorwynEclipsedCommanderCards
  let (tlaNames, tlaDups) := nameSetOf avatarTheLastAirbenderCards
  let (tleNames, tleDups) := nameSetOf avatarTheLastAirbenderExtraCards
  let (spmNames, spmDups) := nameSetOf marvelsSpiderManCards
  let (speNames, speDups) := nameSetOf marvelsSpiderManSpeCards
  let (om1Names, om1Dups) := nameSetOf throughTheOmenpathsCards
  let (ombNames, ombDups) := nameSetOf omenpathsBonusSheetCards
  let (eoeNames, eoeDups) := nameSetOf edgeOfEternitiesCards
  let (eocNames, eocDups) := nameSetOf edgeOfEternitiesCommanderCards
  let (eosNames, eosDups) := nameSetOf edgeOfEternitiesBonusSheetCards
  let (finNames, finDups) := nameSetOf finalFantasyCards
  let (ficNames, ficDups) := nameSetOf finalFantasyCommanderCards
  let (fcaNames, fcaDups) := nameSetOf finalFantasyThroughTheAgesCards
  let (tdmNames, tdmDups) := nameSetOf tarkirDragonstormCards
  let _ := (hobNames, hocNames)
  for (setLabel, dups) in [
    ("HOB", hobDups), ("HOC", hocDups), ("MSH", mshDups),
    ("FRA", fraDups), ("FRC", frcDups), ("TRK", trkDups), ("TRC", trcDups),
    ("SDS", sdsDups), ("MBC", mbcDups), ("MBA", mbaDups), ("SPG", spgDups),
    ("SLZ", slzDups), ("PRM", prmDups), ("MSC", mscDups), ("MAR", marDups),
    ("SOS", sosDups), ("SOC", socDups), ("SOA", soaDups), ("TMT", tmtDups),
    ("TMC", tmcDups), ("PZA", pzaDups), ("ECL", eclDups), ("ECC", eccDups), ("TLA", tlaDups), ("TLE", tleDups), ("SPM", spmDups), ("SPE", speDups), ("OM1", om1Dups), ("OMB", ombDups), ("EOE", eoeDups), ("EOC", eocDups), ("EOS", eosDups), ("FIN", finDups), ("FIC", ficDups), ("FCA", fcaDups), ("TDM", tdmDups)
  ] do
    if !dups.isEmpty then
      IO.println s!"DUPLICATE NAMES [{setLabel}]: {dups.toList}"
      fails := fails + 1

  -- Spot-check key catalog card names
  let (allNames, _) := nameSetOf supportedCatalogCards
  let spotChecksA : Array String := #[
    "Brave Brawler", "Jennifer Walters", "The Sensational She-Hulk",
    "Stature, Size Shifter", "Academic Ascent", "Blossom-Blessed Angel",
    "Jace's Machinations", "U.S.S. Enterprise-D, Galaxy-Class",
    "Federation Resupply", "Captain Benjamin Sisko",
    "All Good Things . . .", "Hit It!",
    "Hugh, First of Many", "Võx, Child of the Collective",
    "Sulu, Heroic Helmsman", "World at War", "Own the Day",
    "The Best of Both Worlds",
    "Drivnod, Carnage Dominus", "Flare of Fortitude",
    "Mogis, God of Slaughter", "Riku of Many Paths",
    "Sen Triplets", "Talon Gates of Madara",
    "Ashaya's Enduring Bond", "Dragon's Smile", "Elda, Conjurer of Spectacle",
    "Itazura, Lingering Wick", "Jeweled Amulet", "Miss Highwater",
    "Selenia, the Cursed Heart", "The Unluckiest Planeswalker", "Yume, Chronicler of Valor",
    "Ruby Collector", "Case of the Lost Witness", "Emerald Collector",
    "Oracle of the Alpha", "Pearl Collector", "Perforator Crocodile",
    "Overcooked", "Sapphire Collector", "Jet Collector", "Euru, Acorn Scrounger",
    "Lord of Atlantis", "Mana Crypt", "Show and Tell", "Brazen Borrower",
    "Expressive Iteration", "Solitude", "Underworld Breach", "Expropriate",
    "Maddening Hex", "Sphinx's Tutelage", "Mistbind Clique", "Sylvan Library",
    "Codie, Vociferous Codex", "Library of Leng", "Necrodominance", "Root Maze",
    "Animate Dead", "Doomsday", "Garth One-Eye", "Obeka, Brute Chronologist",
    "Raffine, Scheming Seer", "Clown Car", "Panoptic Mirror", "Vandalblast",
    "Fireball", "Chromatic Orrery", "Darksteel Monolith", "Laboratory Maniac",
    "Life from the Loam", "Wheel of Misfortune", "Imp's Mischief", "Invigorate",
    "Peter Parker", "Amazing Spider-Man", "Gran-Gran", "Super Shredder",
    "Behold the Sinister Six!", "Day of Black Sun", "Iroh, Grand Lotus",
    "J. Jonah Jameson", "Katara, the Fearless", "Spicy Oatmeal Pizza",
    "Unlucky Cabbage Merchant", "Courier of Comestibles", "Sokka, Bold Boomeranger",
    "Molecule Man", "Galactus, Devourer of Worlds", "Council of Reeds",
    "Spark Double", "Heroic Sacrifice", "Reed Richards, Smartest Man",
    "Hyperion, Supreme Hero", "Typhoid Mary, Fractured", "Power Pack",
    "Hulk's Thunderclap", "Damocles Base, Sword of Kang", "Tri-Sentinel, Act of Vengeance",
    "Black Panther, Wakandan King", "Captain America, First Avenger",
    "Iron Man, Titan of Innovation", "Storm, Force of Nature", "Wolverine, Best There Is",
    "Comeuppance", "Dauthi Voidwalker", "Final Showdown", "Nine Lives",
    "Opposition Agent", "Ravenous Tyrannosaurus", "Saw in Half",
    "Skithiryx, the Blight Dragon", "Teferi's Protection", "Three Steps Ahead",
    "The Dawning Archaic", "Lorehold, the Historian", "Prismari, the Inspiration",
    "Quandrix, the Proof", "Silverquill, the Disputant", "Witherbloom, the Balancer",
    "Choreographed Sparks", "Impractical Joke", "Petrified Hamlet",
    "Ral Zarek, Guest Lecturer", "Improvisation Capstone", "Pox Plague",
    "Elite Interceptor", "Great Hall of the Biblioplex",
    "Abstract Performance", "Advanced Reconstruction", "Angel of Indemnity",
    "Ao, the Dawn Sky", "Arcane Lighthouse", "Armored Skyhunter",
    "Breena, the Demagogue", "Dance with Calamity", "Darksteel Mutation",
    "Eidolon of Countless Battles", "Eldrazi Conscription", "Elementalist's Palette",
    "Fateful Tempest", "Flickering Ward", "Forgotten Ancient",
    "Guardian Scalelord", "Hofri Ghostforge", "Inkshield",
    "Mirrorwing Dragon", "Nils, Discipline Enforcer", "Opal Palace",
    "Open the Way", "Plargg and Nassari", "Plumb the Forbidden",
    "Quintorius, Loremaster", "Raffine's Guidance", "Serra Paragon",
    "Shadrix Silverquill", "Study Hall", "Twinflame",
    "Unbound Flourishing", "Veyran, Voice of Duality", "Throes of Chaos",
    "Ad Nauseam", "Akroma's Will", "Angel's Grace", "Berserk",
    "Bring to Light", "Brotherhood's End", "Burst Lightning", "Crackle with Power",
    "Deflecting Palm", "Force of Will", "Glimpse of Nature", "Jeska's Will",
    "Living End", "Return the Favor", "Royal Treatment", "Smallpox",
    "Stargaze", "Veil of Summer", "Winds of Abandon",
    "Brilliance Unleashed", "Cool but Rude", "Does Machines",
    "Karai, Future of the Foot", "Kitsune, Dragon's Daughter", "Koya, Death from Above",
    "Krang & Shredder", "Krang, Master Mind", "Leonardo, Sewer Samurai",
    "Madame Null, Power Broker", "Michelangelo, Improviser", "Mikey & Don, Party Planners",
    "Mondo Gecko", "Ninja Teen", "Old Hob, Alleycat Blues",
    "Raph & Leo, Sibling Rivals", "Raphael, Ninja Destroyer", "Rat King, Verminister",
    "Retro-Mutation", "Shark Shredder, Killer Clone", "The Cloning of Shredder",
    "The Neutrinos", "Turtle Van", "Turtles Forever", "Turtles in Time",
    "April O'Neil, Live on the Scene", "Bebop, Skull & Crossbones",
    "Big Mother Mouser", "Coin of Mastery", "Commander's Plate",
    "Donatello, the Brains", "Double Jump", "Exploding Barrel", "Food Chain",
    "Heroes in a Half Shell", "High Score", "Irma, Part-Time Mutant",
    "Krang, the All-Powerful", "Leonardo, the Balance",
    "Michelangelo, the Heart", "Raphael, the Muscle",
    "Rocksteady, Mutant Marauder", "Shellshock", "Shredder, Shadow Master",
    "Special Move", "Splinter, the Mentor", "Sword of Hearth and Home",
    "Together Forever", "Turtle Tracks", "Vigor",
    "All Will Be One", "Arcbound Ravager", "Ashcoat of the Shadow Swarm",
    "Conqueror's Flail", "Cytoplast Manipulator", "Doubling Season",
    "Plague of Vermin", "Rhythm of the Wild", "Shadowspear",
    "Silverclad Ferocidons", "Sword of Sinew and Steel",
    "Teleportation Circle", "Trouble in Pairs", "Umezawa's Jitte",
    "Undercity Sewers", "Waves of Aggression",
    "Ashling, Rekindled", "Brigid, Clachan's Heart", "Eirdu, Carrier of Dawn",
    "Grub, Storied Matriarch", "Oko, Lorwyn Liege", "Sygg, Wanderwine Wisdom",
    "Trystan, Callous Cultivator", "Celestial Reunion", "Pyrrhic Strike",
    "Dawnhand Dissident", "Goliath Daydreamer", "Maralen, Fae Ascendant",
    "Spinerock Tyrant", "Kindle the Inner Flame", "Raiding Schemes",
    "Mornsong Aria", "Glen Elendra's Answer", "Mutable Explorer",
    "Catharsis", "Deceit", "Emptiness", "Vibrance", "Wistfulness",
    "High Perfect Morcant", "Rhys, the Evermore", "Mirrormind Crown",
    "Sanar, Innovative First-Year", "Spry and Mighty", "Winnowing",
    "Ashling, the Limitless", "Auntie Ool, Cursewretch", "Ferrafor, Young Yew",
    "Mass of Mysteries", "Bane of Progress", "Black Sun's Zenith", "Descendants' Fury",
    "Eventide's Shadow", "Everlasting Torment", "Fertile Ground", "Fire Covenant",
    "Flourishing Defenses", "Haunting Voyage", "Hoarder's Greed",
    "Jegantha, the Wellspring", "Kodama's Reach", "Muldrotha, the Gravetide",
    "Necroskitter", "Nesting Grounds", "Oft-Nabbed Goat", "Primal Beyond",
    "Realmwalker", "Riveteers Overlook", "Selvala, Heart of the Wilds",
    "Slithermuse", "Smokebraider", "The Scorpion God", "Tree of Perdition",
    "Vraska, Betrayal's Sting",
    "Avatar Aang", "Aang, Swift Savior", "Aang, at the Crossroads",
    "Hama, the Bloodbender", "Ozai, the Phoenix King", "The Last Agni Kai",
    "Secret of Bloodbending", "Bumi, Unleashed", "Destined Confrontation",
    "The Legend of Kuruk", "The Legend of Kyoshi", "The Legend of Roku",
    "The Legend of Yangchen", "The Rise of Sozin", "Koh, the Face Stealer",
    "Wan Shi Tong, Librarian", "The Unagi of Kyoshi Island", "Redirect Lightning",
    "Azula, Cunning Usurper", "Zuko, Conflicted", "Honest Work",
    "Trusty Boomerang", "Benevolent River Spirit", "Crashing Wave",
    "Firebender Ascension", "Avatar's Wrath", "Waterbending Lesson",
    "Elemental Teachings", "Aang's Journey", "Combustion Man",
    "Mystic Remora", "Training Grounds", "Diaochan, Artful Beauty",
    "Empty City Ruse", "Taunting Challenge", "Tectonic Split",
    "Sakashima of a Thousand Faces", "Koma, Cosmos Serpent", "Dark Deal",
    "Fire Lord Ozai", "Princess Yue", "Wan Shi Tong, All-Knowing",
    "Animal Attendant", "Bison Whistle", "Descendants' Path",
    "Reckless Blaze", "Dark Depths", "Iroh, Dragon of the West",
    "Sokka, Swordmaster", "Rites of Flourishing", "Scout's Warning"
  ]
  let spotChecksB : Array String := #[
    "Arachne, Psionic Weaver", "Doctor Octopus, Master Planner", "Eddie Brock",
    "Electro, Assaulting Battery", "Ghost-Spider", "Green Goblin", "Gwen Stacy",
    "Gwenom, Remorseless", "Interdimensional Web Watch", "Iron Spider, Stark Upgrade",
    "Kraven the Hunter", "Maximum Carnage", "Miles Morales", "Mister Negative",
    "Multiversal Passage", "Mysterio, Master of Illusion", "Norman Osborn",
    "Oscorp Industries", "Parker Luck", "Peter Parker's Camera",
    "Scarlet Spider, Ben Reilly", "Shadow of the Goblin", "Spider-Man 2099",
    "Spider-Punk", "Spider-Slayer, Hatred Honed", "Spinneret and Spiderling",
    "Superior Spider-Man", "Symbiote Spider-Man", "The Spot, Living Portal",
    "Ultimate Spider-Man", "Venom, Lethal Protector", "With Great Power . . .",
    "Amateur Hero", "Amazing Alliance", "MJ, Rising Star", "Spider-Man, Peter Parker",
    "Alchemax Slayer-Bots", "Future Flight", "Lyla, Holographic Assistant",
    "Spider-Man 2099, Miguel O'Hara", "Grendel, Spawn of Knull", "Lethal Protection",
    "Symbiote Spawn", "Venom, Eddie Brock", "Double Trouble",
    "Ghost-Spider, Gwen Stacy", "The Mary Janes", "Rampaging Classmate",
    "Prowler, Misguided Mentor", "Spider-Man, Miles Morales", "Twisted Spider-Clone",
    "Venom Blast", "Grasping Tentacles", "Venom, Deadly Devourer",
    "Green Goblin, Nemesis", "Doc Ock, Evil Inventor", "Sensational Spider-Man",
    "Pumpkin Bombs",
    "Ademi of the Silkchutes", "Yera and Oski, Weaver and Guide", "Neach, Pinnacle Pariah",
    "Viggo, Enforcer of Ig's Crossing", "Viggo, End of Ig's Crossing", "Bayo, Irritable Instructor",
    "Nia, Skysail Storyteller", "Nia, Fabled Skyclimber", "Goben, Gene-Splice Savant",
    "Fleem, Goben's Creation", "Egrix the Bile Bulwark", "Reality Fulcrum",
    "The Terminus of Return", "Lavabrink Repels the Magmaloth", "Cren, Undercity Dreamer",
    "Cren of the Spider Brood", "Surris, Spidersilk Innovator", "Surris, Silk-Tech Vanguard",
    "The Watcher on the Road", "Exclusive Nightclub", "Phenomena Recorder",
    "Borys, the Spider Rider", "Kraza, the Swarm as One", "Rizna, the Spider-Crowned",
    "Kavaero, Mind-Bitten", "Qoneus, Horizon Splicer", "Darval, Whose Web Protects",
    "Arachnomania", "The Clutter Cluster", "Belion, the Parched",
    "Olx, Mouth to Many Eyes", "The Scouring Stormsoul", "Perfected Pastry",
    "Alibou, Ancient Witness", "Arachnogenesis", "Arasta of the Endless Web",
    "Clever Impersonator", "Goblin Bombardment", "Hex", "Hunter's Insight",
    "Leyline Binding", "Lorthos, the Tidemaker", "Mindbreak Trap",
    "Mystic Confluence", "Najeela, the Blade-Blossom", "Parallel Lives",
    "Reanimate", "Relentless Assault", "Rest in Peace", "Rite of Replication",
    "Savage Beating", "Silkguard", "Tangle", "Traumatize",
    "Unexpected Windfall", "Wedding Ring", "Winds of Change",
    "Adagia, Windswept Bastion", "Dawnsire, Sunstar Dreadnought",
    "Quantum Riddler", "Timeline Culler", "Famished Worldsire",
    "Frenzied Baloth", "Tapestry Warden", "The Dominion Bracelet",
    "Close Encounter", "Lightstall Inquisitor", "Kav Landseeker",
    "Singularity Rupture", "Secluded Starforge", "Possibility Technician",
    "Weftwalking", "Sothera, the Supervoid", "Tannuk, Steadfast Second",
    "Moonlit Meditation", "Xu-Ifit, Osteoharmonist", "Tezzeret, Cruel Captain",
    "Moraug, Fury of Akoum", "Patrolling Peacemaker", "Solar Array",
    "Lux Artillery", "Tekuthal, Inquiry Dominus", "Planetary Annihilation",
    "Eumidian Wastewaker", "Braids, Arisen Nightmare", "Evendo Brushrazer",
    "Exploration Broodship", "Myriad Landscape", "Resourceful Defense",
    "Ripples of Potential", "Loamcrafter Faun", "Moxite Refinery",
    "Inspirit, Flagship Vessel", "Hearthhull, the Worldseed",
    "Szarel, Genesis Shepherd", "Kilo, Apogee Mind", "Wastes",
    "Ancient Tomb", "Blast Zone", "Blinkmoth Nexus", "Bonders' Enclave",
    "Cascading Cataracts", "Cathedral of War", "Celestial Colonnade",
    "Contested War Zone", "Creeping Tar Pit", "Crystal Quarry",
    "Deserted Temple", "Dust Bowl", "Echoing Deeps", "Eldrazi Temple",
    "Endless Sands", "Gemstone Caverns", "Grove of the Burnwillows",
    "Hissing Quagmire", "Inkmoth Nexus", "Inventors' Fair", "Lavaclaw Reaches",
    "Lumbering Falls", "Mana Confluence", "Meteor Crater", "Mirrorpool",
    "Mystifying Maze", "Needle Spires", "Petrified Field", "Power Depot",
    "Shambling Vent", "Stirring Wildwood", "Strip Mine", "Sunken Citadel",
    "Swarmyard", "Terrain Generator", "Thespian's Stage", "Wandering Fumarole",
    "Absolute Virtue", "Ancient Adamantoise", "Balthier and Fran", "Cloud, Midgar Mercenary",
    "Edgar, King of Figaro", "Esper Origins", "Fang, Fearless l'Cie", "Firion, Wild Rose Warrior",
    "Gogo, Master of Mimicry", "Ishgard, the Holy See", "Jidoor, Aristocratic Capital",
    "Kefka, Court Mage", "Lindblum, Industrial Regency", "Memories Returning",
    "Midgar, City of Mako", "Sephiroth, Fabled SOLDIER", "Sidequest: Catch a Fish",
    "Sidequest: Play Blitzball", "Stolen Uniform", "Summoner's Grimoire",
    "Terra, Magical Adept", "The Masamune", "The Wandering Minstrel", "Town Greeter",
    "Triple Triad", "Ultima, Origin of Oblivion", "Unexpected Request",
    "Vanille, Cheerful l'Cie", "Y'shtola Rhul", "Zack Fair", "Zanarkand, Ancient Metropolis",
    "Zenos yae Galvus", "Zodiark, Umbral God",
    "Cloud, Ex-SOLDIER", "Terra, Herald of Hope", "Tidus, Yuna's Guardian", "Y'shtola, Night's Blessed",
    "Blitzball Stadium", "Celes, Rune Knight", "Coin of Fate", "Edgar, Master Machinist",
    "Flash Photography", "Garland, Royal Kidnapper", "Gatta and Luzzu", "Gogo, Mysterious Mime",
    "Hildibrand Manderville", "Judgment of Alexander", "Kefka, Dancing Mad", "Lifestream's Blessing",
    "Locke, Treasure Hunter", "Mog, Moogle Warrior", "Noctis, Heir Apparent", "Professor Hojo",
    "Rejoin the Fight", "Ruin Grinder", "Scholar of New Horizons", "Sin, Unending Cataclysm",
    "Snort", "Squall, Gunblade Duelist", "Strago and Relm", "Summon: Magus Sisters",
    "Tifa, Martial Artist", "Umaro, Raging Yeti", "Urianger Augurelt", "Yuffie, Materia Hunter",
    "Yuna, Grand Summoner",
    "Adeline, Resplendent Cathar", "Atraxa, Grand Unifier", "Bolas's Citadel",
    "Carpet of Flowers", "Gix, Yawgmoth Praetor", "Inalla, Archmage Ritualist",
    "Jodah, the Unifier", "K'rrik, Son of Yawgmoth", "Kinnan, Bonder Prodigy",
    "Light Up the Stage", "Mizzix's Mastery", "Nyxbloom Ancient",
    "Ragavan, Nimble Pilferer", "Ranger-Captain of Eos", "Rhystic Study",
    "Strixhaven Stadium", "Syr Konrad, the Grim", "Teferi, Mage of Zhalfir",
    "Tymna the Weaver", "Urza, Lord High Artificer", "Varragoth, Bloodsky Sire",
    "Venser, Shaper Savant", "Vial Smasher the Fierce", "Winota, Joiner of Forces",
    "Yawgmoth, Thran Physician", "Yuriko, the Tiger's Shadow",
    "Anafenza, Unyielding Lineage", "Bloomvine Regent", "Call the Spirit Dragons",
    "Channeled Dragonfire", "Cori-Steel Cutter", "Elspeth, Storm Slayer",
    "Kotis, the Fangkeeper", "Lotuslight Dancers", "Maelstrom of the Spirit Dragon",
    "Molten Exhale", "Nature's Rhythm", "New Way Forward",
    "Songcrafter Mage", "Stalwart Successor", "Taigam, Master Opportunist",
    "Ugin, Eye of the Storms", "Voice of Victory", "Warden of the Grove",
    "Zurgo, Thunder's Decree"
  ]
  for nm in spotChecksA ++ spotChecksB do
    fails := fails + (← checkInvariant s!"supported catalog contains {nm}" (allNames.contains nm))

  -- Full-catalog `DeckList` lookups & Welcome Deck round-trip (relocated from `Demo/DeckTests` & `Demo/Check9a`)
  fails := fails + (← checkInvariant "supportedCard? full-catalog lookups"
    ((supportedCard? "Lightning Bolt").isSome &&
      (supportedCard? "lightning bolt").isSome &&
      (supportedCard? "Mountain").isSome &&
      (supportedCard? "Bofur, Reliable Guardian").isSome &&
      (supportedCard? "Elvish Archdruid").isSome &&
      (supportedCard? "Double Jump").isSome &&
      (supportedCard? "Double Jump // Flying Kick").isSome &&
      (supportedCard? "Black Lotus").isNone &&
      (supportedCard? "Treasure").isNone))
  fails := fails + (← checkInvariant "parseDeckList hobbitRed round-trip"
    (match parseDeckList (hobbitRed.map (·.name)) with
      | .ok cards => cards.size == 40 && cards.map (·.name) == hobbitRed.map (·.name)
      | .error _ => false))

  -- FRA and SOS prepare faces are fully parsed (no unmodeled prepare-face spellEffect)
  fails := fails + (← checkInvariant "FRA prepare faces have spellEffect"
    (realityFractureCards.all fun c =>
      match c.prepareFace with
      | some face => face.spellEffect.isSome
      | none => true))
  fails := fails + (← checkInvariant "SOS prepare faces have spellEffect"
    (secretsOfStrixhavenCards.all fun c =>
      match c.prepareFace with
      | some face => face.spellEffect.isSome
      | none => true))
  fails := fails + (← checkInvariant "SOC prepare faces have spellEffect"
    (secretsOfStrixhavenCommanderCards.all fun c =>
      match c.prepareFace with
      | some face => face.spellEffect.isSome
      | none => true))

  -- Catalog-to-ruling card-name coverage across MSH, FRA, FRC, TRK, TRC, SDS, MBC, MBA, and SPG
  fails := fails + (← checkInvariant "MSH ruling cards in mshCards"
    (uniqueMshOracleRulings.all fun r =>
      r.cards.any fun n => mshNames.contains n || n == "T'Challa, the Black Panther"))

  let fraHas (name : String) : Bool :=
    fraNames.contains ((name.splitOn " // ").headD name)
  fails := fails + (← checkInvariant "FRA ruling cards in realityFractureCards"
    (uniqueFraOracleRulings.all fun r =>
      if r.sets.all (· == "fra") then r.cards.all fraHas
      else r.cards.any fraHas))

  fails := fails + (← checkInvariant "FRC ruling cards in realityFractureCommanderCards"
    (uniqueFrcOracleRulings.all fun r =>
      r.cards.any frcNames.contains &&
        (if r.sets.all (· == "frc") then r.cards.all frcNames.contains else true)))

  fails := fails + (← checkSetRulingCoverage "trk" "TRK" "starTrekCards" uniqueTrkOracleRulings trkNames 207 738)
  fails := fails + (← checkSetRulingCoverage "trc" "TRC" "starTrekCommanderCards" uniqueTrcOracleRulings trcNames 214 829)
  fails := fails + (← checkSetRulingCoverage "sds" "SDS" "starTrekStardatesCards" uniqueSdsOracleRulings sdsNames 24 102)
  fails := fails + (← checkSetRulingCoverage "mbc" "MBC" "mysteryBoosterCommanderCards" uniqueMbcOracleRulings mbcNames 61 221)
  fails := fails + (← checkSetRulingCoverage "mba" "MBA" "mysteryBoosterCommanderAcornCards" uniqueMbaOracleRulings mbaNames 10 88)
  fails := fails + (← checkSetRulingCoverage "spg" "SPG" "specialGuestsCards" uniqueSpgOracleRulings spgNames 114 462 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "slz" "SLZ" "theZetaSetCards" uniqueSlzOracleRulings slzNames 88 274)
  fails := fails + (← checkSetRulingCoverage "prm" "PRM" "prmCards" uniquePrmOracleRulings prmNames 18 102)
  fails := fails + (← checkSetRulingCoverage "msc" "MSC" "marvelSuperHeroesCommanderCards" uniqueMscOracleRulings mscNames 279 885)
  fails := fails + (← checkSetRulingCoverage "mar" "MAR" "marCards" uniqueMarOracleRulings marNames 74 329)
  fails := fails + (← checkSetRulingCoverage "sos" "SOS" "secretsOfStrixhavenCards" uniqueSosOracleRulings sosNames 178 972 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "soc" "SOC" "secretsOfStrixhavenCommanderCards" uniqueSocOracleRulings socNames 279 1111 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "soa" "SOA" "secretsOfStrixhavenMysticalArchiveCards" uniqueSoaOracleRulings soaNames 42 189 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "tmt" "TMT" "teenageMutantNinjaTurtlesCards" uniqueTmtOracleRulings tmtNames 125 369)
  fails := fails + (← checkSetRulingCoverage "tmc" "TMC" "teenageMutantNinjaTurtlesCommanderCards" uniqueTmcOracleRulings tmcNames 64 239 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "pza" "PZA" "teenageMutantNinjaTurtlesSourceMaterialCards" uniquePzaOracleRulings pzaNames 19 73)
  fails := fails + (← checkSetRulingCoverage "ecl" "ECL" "lorwynEclipsedCards" uniqueEclOracleRulings eclNames 183 804 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "ecc" "ECC" "lorwynEclipsedCommanderCards" uniqueEccOracleRulings eccNames 114 420 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "tla" "TLA" "avatarTheLastAirbenderCards" uniqueTlaOracleRulings tlaNames 179 855 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "tle" "TLE" "avatarTheLastAirbenderExtraCards" uniqueTleOracleRulings tleNames 126 472 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "spm" "SPM" "marvelsSpiderManCards" uniqueSpmOracleRulings spmNames 84 328)
  fails := fails + (← checkSetRulingCoverage "spe" "SPE" "marvelsSpiderManSpeCards" uniqueSpeOracleRulings speNames 7 14)
  fails := fails + (← checkSetRulingCoverage "om1" "OM1" "throughTheOmenpathsCards" uniqueOm1OracleRulings om1Names 83 324)
  fails := fails + (← checkSetRulingCoverage "omb" "OMB" "omenpathsBonusSheetCards" uniqueOmbOracleRulings ombNames 31 118)
  fails := fails + (← checkSetRulingCoverage "eoe" "EOE" "edgeOfEternitiesCards" uniqueEoeOracleRulings eoeNames 187 773)
  fails := fails + (← checkSetRulingCoverage "eoc" "EOC" "edgeOfEternitiesCommanderCards" uniqueEocOracleRulings eocNames 105 406)
  fails := fails + (← checkSetRulingCoverage "eos" "EOS" "edgeOfEternitiesBonusSheetCards" uniqueEosOracleRulings eosNames 32 85)
  fails := fails + (← checkSetRulingCoverage "fin" "FIN" "finalFantasyCards" uniqueFinOracleRulings finNames 221 1153 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "fic" "FIC" "finalFantasyCommanderCards" uniqueFicOracleRulings ficNames 240 922 (splitSlash := true))
  fails := fails + (← checkSetRulingCoverage "fca" "FCA" "finalFantasyThroughTheAgesCards" uniqueFcaOracleRulings fcaNames 56 270)
  fails := fails + (← checkSetRulingCoverage "tdm" "TDM" "tarkirDragonstormCards" uniqueTdmOracleRulings tdmNames 155 506 (splitSlash := true))
  return fails

def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let mut fails : Nat := 0
  fails := fails + (← checkSmokeSamples)
  fails := fails + (← checkSetInvariantsAndRulings)

  -- Single pass over supportedCatalogCards + NamedConjuredCard.all + NamedCopyCard.all + NamedMeldCard.all:
  -- non-empty name, modellingError?, and structural round-trip
  let mut catalogChecked : Nat := 0
  let mut modelFails : Nat := 0
  let mut catalogFails : Nat := 0
  for c in supportedCatalogCards ++ NamedConjuredCard.all.map NamedConjuredCard.toCardDef ++
      NamedCopyCard.all.map NamedCopyCard.toCardDef ++
      NamedMeldCard.all.map NamedMeldCard.toCardDef do
    catalogChecked := catalogChecked + 1
    if c.name.isEmpty then
      modelFails := modelFails + 1
      IO.println "EMPTY CARD NAME in supportedCatalogCards"
    match c.modellingError? with
    | some e =>
      modelFails := modelFails + 1
      if modelFails ≤ 40 then
        IO.println s!"MODELLING ERROR [{c.name}]: {e}"
    | none => pure ()
    let rendered := renderFullOracle c
    match parseOracleCard rendered with
    | .error e =>
      catalogFails := catalogFails + 1
      if catalogFails ≤ 40 then
        IO.println s!"ROUNDTRIP PARSE FAIL [{c.name}]: {e}\n--- rendered ---\n{rendered}\n---"
    | .ok parsed =>
      if !(c == parsed) then
        catalogFails := catalogFails + 1
        if catalogFails ≤ 40 then
          let diff := (oracleRoundtripDiff c parsed).getD "struct mismatch"
          IO.println s!"ROUNDTRIP DIFF [{c.name}]: {diff}\n--- rendered ---\n{rendered}\n---"
  fails := fails + modelFails + catalogFails
  let t1 ← IO.monoMsNow
  IO.println s!"catalog {catalogChecked} model_fails {modelFails} roundtrip_fails {catalogFails} fails {fails} ms {t1 - t0}"
  return if fails == 0 then 0 else 1
