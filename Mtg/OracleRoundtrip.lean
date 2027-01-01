import Std.Data.HashSet
import Mtg.Engine.Card.CardRepr
import Mtg.Engine.Card.NamedCards
import Mtg.Engine.Catalog.Supported
import Mtg.Engine.OracleData
import Mtg.Demo.DeckList
import Mtg.Demo.StandardDecks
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
  SDS, MBC, MBA, SPG, SLZ, PRM, MSC, MAR, SOS, SOC, SOA, TMT, TMC, PZA, ECL, ECC, TLA, TLE, SPM, SPE, OM1, OMB, EOE, EOC, EOS, FIN, FIC, FCA, TDM, TDC, DFT, DRC, INR, J25, FDN, FDC, MB2, EB2, DSK, DSC, BLB, BLC, ACR, M3C, MH3, OTJ, OTP, OTC, BIG, PIP, MKM, CLU, MKC, RVR, LCC, LCI, REX, LTR, LTC, WHO, WOE, WOC, WOT, CMM, MAT, MOC, MUL, MOM, SIS, SIR,   ONE, ONC, DMR, J22, BRO, BRR, BRC, and BOT against `uniqueOracleRulings`.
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

def checkSetCatalogSizes : IO Nat := do
  let mut fails : Nat := 0
  let sizeChecks : Array (String × Nat × Nat) := #[
    ("supportedCatalogCards", supportedCatalogCards.size, 19956),
    ("hobbitCards", hobbitCards.size, 193),
    ("hobbitEternalCards", hobbitEternalCards.size, 117),
    ("mshCards", mshCards.size, 286),
    ("realityFractureCards", realityFractureCards.size, 285),
    ("realityFractureCommanderCards", realityFractureCommanderCards.size, 87),
    ("starTrekCards", starTrekCards.size, 311),
    ("starTrekCommanderCards", starTrekCommanderCards.size, 351),
    ("starTrekStardatesCards", starTrekStardatesCards.size, 30),
    ("mysteryBoosterCommanderCards", mysteryBoosterCommanderCards.size, 70),
    ("mysteryBoosterCommanderAcornCards", mysteryBoosterCommanderAcornCards.size, 10),
    ("specialGuestsCards", specialGuestsCards.size, 148),
    ("theZetaSetCards", theZetaSetCards.size, 121),
    ("prmCards", prmCards.size, 29),
    ("marvelSuperHeroesCommanderCards", marvelSuperHeroesCommanderCards.size, 616),
    ("marCards", marCards.size, 94),
    ("secretsOfStrixhavenCards", secretsOfStrixhavenCards.size, 271),
    ("secretsOfStrixhavenCommanderCards", secretsOfStrixhavenCommanderCards.size, 375),
    ("secretsOfStrixhavenMysticalArchiveCards", secretsOfStrixhavenMysticalArchiveCards.size, 65),
    ("teenageMutantNinjaTurtlesCards", teenageMutantNinjaTurtlesCards.size, 195),
    ("teenageMutantNinjaTurtlesCommanderCards", teenageMutantNinjaTurtlesCommanderCards.size, 117),
    ("teenageMutantNinjaTurtlesSourceMaterialCards", teenageMutantNinjaTurtlesSourceMaterialCards.size, 20),
    ("lorwynEclipsedCards", lorwynEclipsedCards.size, 273),
    ("lorwynEclipsedCommanderCards", lorwynEclipsedCommanderCards.size, 150),
    ("avatarTheLastAirbenderCards", avatarTheLastAirbenderCards.size, 286),
    ("avatarTheLastAirbenderExtraCards", avatarTheLastAirbenderExtraCards.size, 238),
    ("marvelsSpiderManCards", marvelsSpiderManCards.size, 198),
    ("marvelsSpiderManSpeCards", marvelsSpiderManSpeCards.size, 26),
    ("throughTheOmenpathsCards", throughTheOmenpathsCards.size, 193),
    ("omenpathsBonusSheetCards", omenpathsBonusSheetCards.size, 40),
    ("edgeOfEternitiesCards", edgeOfEternitiesCards.size, 266),
    ("edgeOfEternitiesCommanderCards", edgeOfEternitiesCommanderCards.size, 171),
    ("edgeOfEternitiesBonusSheetCards", edgeOfEternitiesBonusSheetCards.size, 45),
    ("finalFantasyCards", finalFantasyCards.size, 311),
    ("finalFantasyCommanderCards", finalFantasyCommanderCards.size, 339),
    ("finalFantasyThroughTheAgesCards", finalFantasyThroughTheAgesCards.size, 64),
    ("tarkirDragonstormCards", tarkirDragonstormCards.size, 276),
    ("tarkirDragonstormCommanderCards", tarkirDragonstormCommanderCards.size, 370),
    ("aetherdriftCards", aetherdriftCards.size, 276),
    ("aetherdriftCommanderCards", aetherdriftCommanderCards.size, 163),
    ("innistradRemasteredCards", innistradRemasteredCards.size, 297),
    ("foundationsJumpstartCards", foundationsJumpstartCards.size, 768),
    ("foundationsCards", foundationsCards.size, 517),
    ("foundationsCommanderCards", foundationsCommanderCards.size, 317),
    ("mysteryBooster2Cards", mysteryBooster2Cards.size, 382),
    ("mysteryBooster2EternalCards", mysteryBooster2EternalCards.size, 3),
    ("duskmournCards", duskmournCards.size, 276),
    ("duskmournCommanderCards", duskmournCommanderCards.size, 346),
    ("bloomburrowCards", bloomburrowCards.size, 279),
    ("bloomburrowCommanderCards", bloomburrowCommanderCards.size, 312),
    ("assassinsCreedCards", assassinsCreedCards.size, 138),
    ("modernHorizons3CommanderCards", modernHorizons3CommanderCards.size, 320),
    ("modernHorizons3Cards", modernHorizons3Cards.size, 309),
    ("outlawsOfThunderJunctionCards", outlawsOfThunderJunctionCards.size, 276),
    ("outlawsOfThunderJunctionBreakingNewsCards", outlawsOfThunderJunctionBreakingNewsCards.size, 65),
    ("outlawsOfThunderJunctionCommanderCards", outlawsOfThunderJunctionCommanderCards.size, 306),
    ("outlawsOfThunderJunctionTheBigScoreCards", outlawsOfThunderJunctionTheBigScoreCards.size, 30),
    ("falloutCards", falloutCards.size, 336),
    ("murdersAtKarlovManorCards", murdersAtKarlovManorCards.size, 279),
    ("ravnicaClueEditionCards", ravnicaClueEditionCards.size, 268),
    ("murdersAtKarlovManorCommanderCards", murdersAtKarlovManorCommanderCards.size, 304),
    ("ravnicaRemasteredCards", ravnicaRemasteredCards.size, 313),
    ("lostCavernsOfIxalanCommanderCards", lostCavernsOfIxalanCommanderCards.size, 313),
    ("lostCavernsOfIxalanCards", lostCavernsOfIxalanCards.size, 291),
    ("jurassicWorldCollectionCards", jurassicWorldCollectionCards.size, 26),
    ("lordOfTheRingsTalesOfMiddleEarthCards", lordOfTheRingsTalesOfMiddleEarthCards.size, 289),
    ("lordOfTheRingsTalesOfMiddleEarthCommanderCards", lordOfTheRingsTalesOfMiddleEarthCommanderCards.size, 341),
    ("doctorWhoCards", doctorWhoCards.size, 357),
    ("wildsOfEldraineCards", wildsOfEldraineCards.size, 281),
    ("wildsOfEldraineCommanderCards", wildsOfEldraineCommanderCards.size, 143),
    ("wildsOfEldraineEnchantingTalesCards", wildsOfEldraineEnchantingTalesCards.size, 63),
    ("commanderMastersCards", commanderMastersCards.size, 737),
    ("marchOfTheMachineTheAftermathCards", marchOfTheMachineTheAftermathCards.size, 50),
    ("marchOfTheMachineCommanderCards", marchOfTheMachineCommanderCards.size, 388),
    ("marchOfTheMachineMultiverseLegendsCards", marchOfTheMachineMultiverseLegendsCards.size, 65),
    ("marchOfTheMachineCards", marchOfTheMachineCards.size, 296),
    ("shadowsOfThePastCards", shadowsOfThePastCards.size, 76),
    ("shadowsOverInnistradRemasteredCards", shadowsOverInnistradRemasteredCards.size, 279),
    ("phyrexiaAllWillBeOneCards", phyrexiaAllWillBeOneCards.size, 271),
    ("phyrexiaAllWillBeOneCommanderCards", phyrexiaAllWillBeOneCommanderCards.size, 144),
    ("dominariaRemasteredCards", dominariaRemasteredCards.size, 266),
    ("jumpstart2022Cards", jumpstart2022Cards.size, 819),
    ("theBrothersWarCards", theBrothersWarCards.size, 277),
    ("theBrothersWarRetroArtifactsCards", theBrothersWarRetroArtifactsCards.size, 63),
    ("theBrothersWarCommanderCards", theBrothersWarCommanderCards.size, 176),
    ("theBrothersWarTransformersCards", theBrothersWarTransformersCards.size, 15)
  ]
  for (label, actual, expected) in sizeChecks do
    fails := fails + (← checkInvariant s!"{label}.size == {expected} (got {actual})" (actual == expected))
  return fails

def checkSpotChecksAndDeckList : IO Nat := do
  let mut fails : Nat := 0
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
    "Zurgo, Thunder's Decree",
    "Betor, Ancestor's Voice", "Elsha, Threefold Master", "Eshki, Temur's Roar",
    "Felothar the Steadfast", "Kotis, Sibsig Champion", "Neriv, Crackling Vanguard",
    "Shiko and Narset, Unified", "Teval, the Balanced Scale",
    "Ureni of the Unwritten", "Zurgo Stormrender",
    "Colossal Grave-Reaver", "Frontier Siege", "Leyline Tyrant",
    "Lier, Disciple of the Drowned", "Myr Battlesphere", "Necromantic Selection",
    "Reunion of the House", "Steward of the Harvest", "Tempt with Vengeance",
    "Territorial Hellkite", "Thalisse, Reverent Medium", "Thundermane Dragon",
    "Timeless Witness", "Transcendent Dragon", "Voracious Bibliophile",
    "Wall of Roots", "Weathered Sentinels", "Will of the Jeskai",
    "The Aetherspark", "Ketramose, the New Dawn", "Mimeoplasm, Revered One",
    "Full Throttle", "Sab-Sunen, Luxa Embodied", "Cursecloth Wrappings",
    "Monument to Endurance", "Loot, the Pathfinder", "Radiant Lotus",
    "Basri, Tomorrow's Champion", "Elvish Refueler", "Pit Automaton",
    "Gonti, Night Minister", "Lifecraft Engine", "Interface Ace",
    "Spikeshell Harrier", "Fearless Swashbuckler", "Coalstoke Gearhulk",
    "Tune Up", "Quag Feast", "Riverchurn Monument", "Guidelight Pathmaker",
    "Transit Mage", "Bleachbone Verge", "Willowrush Verge",
    "Vnwxt, Verbose Host", "Far Fortune, End Boss", "Mendicant Core, Guidelight",
    "Saheeli, Radiant Creator", "Temmet, Naktamun's Will", "Pia Nalaar, Chief Mechanic",
    "Hashaton, Scarab's Fist", "Nissa, Worldsoul Speaker", "Aetherflux Conduit",
    "Aetheric Amplifier", "Aetherworks Marvel", "Confiscation Coup",
    "Druid of Purification", "Duplicant", "Dusk", "Never",
    "God-Pharaoh's Gift", "Maskwood Nexus", "Peema Aether-Seer",
    "Rampaging Aetherhood", "Stridehangar Automaton", "Territorial Aetherkite",
    "The Scarab God", "Triplicate Titan", "Vizier of Many Faces",
    "Wizened Mentor", "Damn", "Forgotten Creation",
    "Archangel Avacyn", "Arlinn Kord", "Bruna, the Fading Light",
    "Collective Brutality", "Cultivator Colossus", "Deadeye Navigator",
    "Delver of Secrets", "Edgar Markov", "Elder Deep-Fiend",
    "Emrakul, the Promised End", "Falkenrath Gorger", "Fiery Temper",
    "Garruk Relentless", "Gisela, the Broken Blade", "Graf Rats",
    "Hanweir Battlements", "Hanweir Garrison", "Hermit Druid",
    "Huntmaster of the Fells", "Invasion of Innistrad", "Killing Wave",
    "Liliana of the Veil", "Lunarch Veteran", "Midnight Scavengers",
    "Overcharged Amalgam", "Sigarda, Host of Herons", "Snapcaster Mage",
    "Soul Separator", "Summary Dismissal", "Tamiyo, Field Researcher",
    "Through the Breach", "Triskaidekaphobia", "Vexing Devil",
    "Wedding Announcement", "Westvale Abbey",
    "Averna, the Chaos Bloom", "Basri's Lieutenant", "Blood Beckoning",
    "Brimaz, King of Oreskos", "Brothers Yamazaki", "Carnelian Orb of Dragonkind",
    "Charmbreaker Devils", "Dragon Whelp", "Dragon's Fire", "Frontline Heroism",
    "Goblin Rabblemaster", "Godsend", "Maraleaf Rider", "Mogg Flunkies",
    "Neerdiv, Devious Diver", "Obstinate Baloth", "Padeem, Consul of Innovation",
    "Plagon, Lord of the Beach", "Play with Fire", "Realm Seekers", "Remand",
    "Sudden Insight", "Time to Feed", "Treasure Keeper", "Undergrowth Champion",
    "Whirlwind Denial", "Zada, Hedron Grinder",
    "Abyssal Harvester", "Banner of Kinship", "Blasphemous Edict", "Bloodthirsty Conqueror",
    "Cat Collector", "Chandra, Flameshaper", "Crystal Barricade", "Curator of Destinies",
    "Demonic Pact", "Desecration Demon", "Drakuseth, Maw of Flames", "Dryad Militant",
    "Elenda, Saint of Dusk", "Etali, Primal Storm", "Fishing Pole", "Fleeting Flight",
    "Fog Bank", "Genesis Wave", "Gratuitous Violence", "Harbinger of the Tides",
    "Herald of Eternal Dawn", "Hidetsugu's Second Rite", "Hoarding Dragon",
    "Joraga Invocation", "Knight of Grace", "Knight of Malice",
    "Liliana, Dreadhorde General", "Maze's End", "Mossborn Hydra", "Nine-Lives Familiar",
    "Omniscience", "Ovika, Enigma Goliath", "Perforating Artist", "Progenitus",
    "Redcap Gutter-Dweller", "Sorcerous Spyglass", "Soul-Shackled Zombie",
    "Soulstone Sanctuary", "Sphinx of Forgotten Lore", "Thousand-Year Storm",
    "Tinybones, Bauble Burglar", "Twinflame Tyrant", "Valkyrie's Call",
    "Vizier of the Menagerie", "Witness Protection",
    "All Is Dust", "Angelic Field Marshal", "Archangel of Tithes",
    "Consumed by Greed", "Dragonhawk, Fate's Tempest", "Emeria Shepherd",
    "Endless Atlas", "Ezuri's Predation", "Fall from Favor",
    "Goddric, Cloaked Reveler", "Goreclaw, Terror of Qal Sisma",
    "Graaz, Unstoppable Juggernaut", "Hit the Mother Lode", "Ichor Wellspring",
    "Kalitas, Traitor of Ghet", "Kenrith's Transformation",
    "Linvala, the Preserver", "Misleading Signpost", "Monstrous Onslaught",
    "Outpost Siege", "Oversold Cemetery", "Pugnacious Hammerskull",
    "Ram Through", "Scrapshooter", "Serra Avenger", "Spinerock Knoll",
    "Surrak and Goreclaw", "Tangleweave Armor", "The Elder Dragon War",
    "Thickest in the Thicket", "Tyrant's Familiar", "Whiptongue Hydra",
    "Wojek Investigator",
    "Karn, the Great Creator", "Giver of Runes", "Spirit of the Labyrinth",
    "Narset, Parter of Veils", "Pact of Negation", "Summoner's Pact",
    "Dryad Arbor", "Urza's Saga", "Final Fortune", "Chain Lightning",
    "Goblin Charbelcher", "Oath of Druids", "Lim-Dûl's Vault",
    "Minsc & Boo, Timeless Heroes", "Rusko, Clockmaker", "Oracle of the Alpha",
    "Indicate", "Kozilek, Compleated", "You Compleat Me", "Plain Walker",
    "Cleaver Blow", "Boulder Jockey", "The Heron Moon", "Wowzer, the Aspirational",
    "Flanking Licid", "Champion of the Hareish", "Essence of Ajani",
    "Mardu Outrider", "Goblin Gang Leader", "Velukan Dragon",
    "Valgavoth, Terror Eater", "Kaito, Bane of Nightmares", "The Mindskinner",
    "Abhorrent Oculus", "Screaming Nemesis", "Overlord of the Hauntwoods",
    "Enduring Innocence", "Marina Vendrell", "Niko, Light of Hope",
    "Doomsday Excruciator", "Nowhere to Run", "Unable to Scream",
    "Hauntwoods Shrieker", "Paranormal Analyst", "Twitching Doll",
    "Unidentified Hovership", "Reluctant Role Model", "Rip, Spawn Hunter",
    "Trial of Agony", "Osseous Sticktwister", "Inquisitive Glimmer",
    "Grievous Wound", "Marvin, Murderous Mimic", "Fear of Missing Out",
    "Dollmaker's Shop", "Central Elevator", "Roaring Furnace",
    "Walk-In Closet", "Mirror Room", "Dazzling Theater",
    "Aminatou, Veil Piercer", "Valgavoth, Harrower of Souls", "The Lord of Pain",
    "Winter, Cynical Opportunist", "Zimone, Mystery Unraveler", "Rendmaw, Creaking Nest",
    "Fear of Sleep Paralysis", "Yedora, Grave Gardener", "Deathmist Raptor",
    "Aminatou's Augury", "Arvinox, the Mind Flail", "Rashmi, Eternities Crafter",
    "Ancient Cellarspawn", "Shriekwood Devourer", "Scroll of Fate",
    "Kheru Spellsnatcher", "Grist, the Hunger Tide", "Sphere of Safety",
    "Demonic Covenant", "Sadistic Shell Game", "Demon of Fate's Design",
    "Rakdos, Lord of Riots", "Beanstalk Giant",
    "Cramped Vents", "Experimental Lab", "Polluted Cistern",
    "Secret Arcade", "Spiked Corridor",
    "A Premonition of Your Demise", "I Am Duskmourn",
    "Alania, Divergent Storm", "Beza, the Bounding Spring", "Camellia, the Seedmiser",
    "Coiling Rebirth", "Eluge, the Shoreless Sea", "Feed the Cycle",
    "Glarb, Calamity's Augur", "Heartfire Hero", "Heirloom Epic",
    "Innkeeper's Talent", "Into the Flood Maw", "Jolly Gerbils",
    "Mabel, Heir to Cragflame", "Maha, Its Feathers Night", "Mockingbird",
    "Osteomancer Adept", "Ral, Crackling Wit", "Rottenmouth Viper",
    "Salvation Swan", "Season of Gathering", "Season of the Burrow",
    "The Infamous Cruelclaw", "Vren, the Relentless", "Ygra, Eater of All",
    "Academy Manufactor", "Arthur, Marigold Knight", "Bello, Bard of the Brambles",
    "Brightcap Badger", "Chatterfang, Squirrel General", "Communal Brewing",
    "Derevi, Empyrial Tactician", "Echoing Assault", "Evercoat Ursine",
    "Fisher's Talent", "Grothama, All-Devouring", "Hazel of the Rootbloom",
    "Hazel's Brewmaster", "Illusionist's Gambit", "Kodama of the East Tree",
    "Kwain, Itinerant Meddler", "Liliana of the Dark Realms", "Ms. Bumbleflower",
    "Perch Protection", "Rain of Riches", "Realm-Cloaked Giant",
    "Rolling Hamsphere", "Selvala, Explorer Returned", "Skyfisher Spider",
    "Tempt with Bunnies", "Tempt with Discovery", "Twenty-Toed Toad",
    "Zinnia, Valley's Voice",
    "Adrestia", "Alexios, Deimos of Kosmos", "Altaïr Ibn-La'Ahad",
    "Apple of Eden, Isu Relic", "Arno Dorian", "Aveline de Grandpré",
    "Bayek of Siwa", "Become Anonymous", "Bleeding Effect",
    "Brotherhood Headquarters", "Bureau Headmaster", "Chain Assassination",
    "Conspiracy", "Crystal Skull, Isu Spyglass", "Edward Kenway",
    "Eivor, Wolf-Kissed", "Evie Frye", "Excalibur, Sword of Eden",
    "Ezio Auditore da Firenze", "Fall of the First Civilization",
    "Havi, the All-Father", "Haytham Kenway", "Jacob Frye",
    "Leonardo da Vinci", "Mjölnir, Storm Hammer", "Ratonhnhaké:ton",
    "Roshan, Hidden Magister", "Senu, Keen-Eyed Protector",
    "Shaun & Rebecca, Agents", "Shay Cormac", "Sigurd, Jarl of Ravensthorpe",
    "Sokrates, Athenian Teacher", "The Aesir Escape Valhalla",
    "The Animus", "The Capitoline Triad", "Viewpoint Synchronization",
    "Aether Refinery", "Azlask, the Swelling Scourge", "Barrowgoyf",
    "Benthic Anomaly", "Blaster Hulk", "Cayth, Famed Mechanist",
    "Coram, the Undertaker", "Corrupted Crossroads", "Desert Warfare",
    "Disa the Restless", "Dryad of the Ilysian Grove", "Exterminator Magmarch",
    "Find", "Jyoti, Moag Ancient", "March from Velis Vel",
    "Morophon, the Boundless", "Mutated Cultist", "Nissa, Steward of Elements",
    "Omo, Queen of Vesuva", "Overclocked Electromancer", "Planar Nexus",
    "Rampant Frogantua", "Razorfield Ripper", "Satya, Aetherflux Genius",
    "Sawhorn Nemesis", "Selective Obliteration", "Sunken Palace",
    "Tempt with Mayhem", "Ugin, the Ineffable", "Ulalek, Fused Atrocity",
    "Wonderscape Sage",
    "Aether Revolt", "Ajani, Nacatl Pariah", "Amped Raptor", "Arena of Glory",
    "Arna Kennerüd, Skycaptain", "Ashling, Flame Dancer", "Basking Broodscale",
    "Birthing Ritual", "Chthonian Nightmare", "Corrupted Shapeshifter",
    "Detective's Phoenix", "Devourer of Destiny", "Disruptor Flute",
    "Echoes of Eternity", "Eladamri, Korvecdal", "Emrakul, the World Anew",
    "Etched Slith", "Flare of Denial", "Frogmyr Enforcer", "Galvanic Discharge",
    "Grist, Voracious Larva", "Guide of Souls", "Herigast, Erupting Nullkite",
    "Hydroelectric Specimen", "Kozilek, the Broken Reality", "Nadu, Winged Wisdom",
    "Nethergoyf", "Ocelot Pride", "Ondu Knotmaster", "Phelia, Exuberant Shepherd",
    "Phlage, Titan of Fire's Fury", "Primal Prayers", "Psychic Frog",
    "Ral, Monsoon Mage", "Shadow of the Second Sun", "Shifting Woodland",
    "Shilgengar, Sire of Famine", "Sink into Stupor", "Six",
    "Sorin of House Markov", "Springheart Nantuko", "Tamiyo, Inquisitive Student",
    "The Creation of Avacyn", "The Necrobloom", "Ugin's Labyrinth",
    "Ulamog, the Defiler", "Voidpouncer", "Wastescape Battlemage",
    "Wheel of Potential", "Witch Enchanter", "Wrath of the Skies",
    "Archive Trap", "Commandeer", "Crime", "Detention Sphere",
    "Fell the Mighty", "Fierce Retribution", "Grindstone",
    "Indomitable Creativity", "Mana Drain", "Mindslaver",
    "Oko, Thief of Crowns", "Outlaws' Merriment", "Primal Command",
    "Siphon Insight", "Surgical Extraction", "Unlicensed Hearse",
    "Arcane Heist", "Baleful Mastery", "Bloodthirsty Adversary",
    "Council's Judgment", "Dune Chanter", "Felix Five-Boots",
    "Finale of Promise", "Forger's Foundry", "Gonti, Canny Acquisitor",
    "Graywater's Fixer", "Heaven", "Marshland Bloodcaster",
    "Olivia, Opulent Outlaw", "Seize the Spotlight", "Stella Lee, Wild Card",
    "The Mimeoplasm", "Thieving Skydiver", "Void Attendant",
    "Winding Way", "Yuma, Proud Protector",
    "Ancient Cornucopia", "Bristlebud Farmer", "Collector's Cage",
    "Esoteric Duplicator", "Fomori Vault", "Generous Plunderer",
    "Grand Abolisher", "Greed's Gambit", "Harvester of Misery",
    "Hostile Investigator", "Legion Extruder", "Loot, the Key to Everything",
    "Lost Jitte", "Lotus Ring", "Memory Vessel", "Molten Duplication",
    "Nexus of Becoming", "Oltec Matterweaver", "Omenpath Journey",
    "Sandstorm Salvager", "Sword of Wealth and Power", "Tarnation Vista",
    "Territory Forge", "Transmutation Font", "Vaultborn Tyrant",
    "Worldwalker Helm",
    "Aradesh, the Founder", "Bloatfly Swarm", "C.A.M.P.",
    "Caesar, Legion's Emperor", "Cait, Cage Brawler", "Cass, Hand of Vengeance",
    "Desdemona, Freedom's Edge", "Dogmeat, Ever Loyal", "Dr. Madison Li",
    "Expert-Level Safe", "Gemrazer", "Harold and Bob, First Numens",
    "James, Wandering Dad", "Lily Bowen, Raging Grandma", "Luck Bobblehead",
    "Mariposa Military Base", "Mr. House, President and CEO",
    "Mutational Advantage", "Mysterious Stranger", "Nuclear Fallout",
    "Overseer of Vault 76", "Screeching Scorchbeast", "Strong Back",
    "Strong, the Brutish Thespian", "Survivor's Med Kit", "The Wise Mothman",
    "Three Dog, Galaxy News DJ", "V.A.T.S.", "Vault 11: Voter's Dilemma",
    "Vault 21: House Gambit", "Wear", "Yes Man, Personal Securitron",
    "Blue, Loyal Raptor", "Compy Swarm", "Cresting Mosasaurus", "Dino DNA",
    "Ellie and Alan, Paleontologists", "Grim Giganotosaurus",
    "Henry Wu, InGen Geneticist", "Hunting Velociraptor",
    "Ian Malcolm, Chaotician", "Indominus Rex, Alpha",
    "Indoraptor, the Perfect Hybrid", "Life Finds a Way",
    "Owen Grady, Raptor Trainer", "Permission Denied",
    "Savage Order", "Spitting Dilophosaurus",
    "Swooping Pteranodon", "Welcome to . . .",
    "Aragorn, Company Leader", "Bewitching Leechcraft",
    "Call of the Ring", "Cast into the Fire",
    "Delighted Halfling", "Éowyn, Fearless Knight",
    "Faramir, Prince of Ithilien", "Fires of Mount Doom",
    "Forge Anew", "Frodo, Determined Hero",
    "Frodo, Sauron's Bane", "Gandalf the White",
    "Goldberry, River-Daughter", "Gollum, Scheming Guide",
    "Grishnákh, Brash Instigator", "Hew the Entwood",
    "Isildur's Fateful Strike", "King of the Oathbreakers",
    "Long List of the Ents", "Merry, Esquire of Rohan",
    "Mount Doom", "Orcish Bowmasters",
    "Phial of Galadriel", "Pippin, Guard of the Citadel",
    "Rise of the Witch-king", "Sauron, the Necromancer",
    "Sharkey, Tyrant of the Shire", "Shelob, Child of Ungoliant",
    "Sméagol, Helpful Guide", "The One Ring",
    "You Cannot Pass!",
    "Ace's Baseball Bat", "Clara Oswald", "Coward",
    "Cybermen Squadron", "Davros, Dalek Creator", "Displaced Dinosaurs",
    "Don't Blink", "Gallifrey Falls", "Human–Time Lord Meta-Crisis",
    "Idris, Soul of the TARDIS", "Karvanista, Loyal Lupari", "Me, the Immortal",
    "Ood Sphere", "Out of Time", "Psychic Paper",
    "River Song", "Singing Towers of Darillium", "TARDIS",
    "Temple of Atropos", "The Doctor's Tomb", "The Eighth Doctor",
    "The Fourth Doctor", "The Master, Multiplied", "The Moment",
    "The Pandorica", "The Seventh Doctor", "The Toymaker's Trap",
    "The Twelfth Doctor", "The Valeyard", "The War Doctor",
    "Twice Upon a Time", "Weeping Angel"
  ]
  let spotChecksC : Array String := #[
    "Alela, Cunning Conqueror", "Archmage of Echoes", "Aura Gnarlid",
    "Blightwing Bandit", "Brenard, Ginger Sculptor", "Careful Cultivation",
    "Court of Ardenvale", "Court of Embereth", "Court of Garenbrig",
    "Court of Locthwain", "Court of Vantress", "Ellivere of the Wild Court",
    "Gylwain, Casting Director", "Halo Forager", "Indomitable Might",
    "Korvold, Gleeful Glutton", "Liberated Livestock", "Retether",
    "Shadow Puppeteers", "Tegwyll, Duke of Splendor", "Tegwyll's Scouring",
    "Throne of Eldraine", "Timber Paladin", "Tithe Taker",
    "Aggravated Assault", "Blood Moon", "Grave Pact", "Ground Seal",
    "Karmic Justice", "Leyline of Abundance", "Leyline of Anticipation",
    "Necropotence", "Phyrexian Unlife", "Prismatic Omen", "Raid Bombardment",
    "Smothering Tithe", "Sneak Attack", "Spreading Seas",
    "Abundant Harvest", "Alms Collector", "Ashling the Pilgrim",
    "Calix, Destiny's Hand", "Commodore Guff", "Custodi Squire",
    "Demonlord Belzenlok", "Entourage of Trest", "Faerie Artisans",
    "Firemind Vessel", "Gideon Jura", "Guff Rewrites History",
    "Harsh Mercy", "Interplanar Beacon", "Jace, Mirror Mage",
    "Leori, Sparktouched Hunter", "Minds Aglow", "Oath of Teferi",
    "Odric, Master Tactician", "Omnath, Locus of Mana", "Semester's End",
    "Sower of Discord", "Teferi, Temporal Archmage", "Teyo, Geometric Tactician",
    "The Chain Veil", "The Wanderer", "Tromokratis",
    "Zhulodok, Void Gorger", "Zilortha, Strength Incarnate",
    "Arni Metalbrow", "Calix, Guided by Fate", "Cosmic Rebirth",
    "Danitha, New Benalia's Light", "Deification", "Feast of the Victorious Dead",
    "Jirina, Dauntless General", "Jolrael, Voice of Zhalfir",
    "Kiora, Sovereign of the Deep", "Nahiri, Forged in Fury", "Nahiri's Resolve",
    "Narset, Enlightened Exile", "Nashi, Moon's Legacy", "Nissa, Resurgent Animist",
    "Niv-Mizzet, Supreme", "Ob Nixilis, Captive Kingpin",
    "Pia Nalaar, Consul of Revival", "Rocco, Street Chef",
    "Samut, Vizier of Naktamun", "Sigarda, Font of Blessings", "Spark Rupture",
    "Tazri, Stalwart Survivor", "The Kenriths' Royal Funeral",
    "Tolarian Contempt", "Tranquil Frillback", "Tyvar the Bellicose",
    "Undercity Upheaval", "Urborg Scavengers", "Vesuvan Drifter",
    "Angel of Salvation", "Brimaz, Blight of Oreskos", "Chant of Vitu-Ghazi",
    "Conclave Sledge-Captain", "Elenda and Azor", "Elspeth's Talent",
    "Fractured Powerstone", "Gimbal, Gremlin Prodigy", "Goro-Goro and Satoru",
    "Haakon, Stromgald Scourge", "Ichor Elixir", "Ion Storm",
    "Kasla, the Broken Halo", "Knights of the Black Rose", "Rashmi and Ragavan",
    "Rowan's Talent", "Saint Traft and Rem Karolus", "Sidar Jabari of Zhalfir",
    "Slimefoot and Squee", "Vulpine Harvester",
    "Chaotic Aether", "Glimmervoid Basin", "Inys Haen", "Naktamun",
    "Norn's Seedcore", "Selesnya Loft Gardens", "Spatial Merging", "Stensia",
    "The Fertile Lands of Saulvinia", "The Great Aerie", "The Pit", "Unyaro",
    "Valor's Reach"
  ]
  for nm in spotChecksA ++ spotChecksB ++ spotChecksC do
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
      (supportedCard? "Dollmaker's Shop // Porcelain Gallery").isSome &&
      (supportedCard? "Central Elevator // Promising Stairs").isSome &&
      (supportedCard? "Secret Arcade // Dusty Parlor").isSome &&
      (supportedCard? "Cramped Vents // Access Maze").isSome &&
      (supportedCard? "Beanstalk Giant").isSome &&
      (supportedCard? "Mabel, Heir to Cragflame").isSome &&
      (supportedCard? "Season of Gathering").isSome &&
      (supportedCard? "Ygra, Eater of All").isSome &&
      (supportedCard? "Bello, Bard of the Brambles").isSome &&
      (supportedCard? "Zinnia, Valley's Voice").isSome &&
      (supportedCard? "Ms. Bumbleflower").isSome &&
      (supportedCard? "Hazel of the Rootbloom").isSome &&
      (supportedCard? "Brightcap Badger").isSome &&
      (supportedCard? "Realm-Cloaked Giant").isSome &&
      (supportedCard? "Ezio Auditore da Firenze").isSome &&
      (supportedCard? "Ratonhnhaké:ton").isSome &&
      (supportedCard? "Alexios, Deimos of Kosmos").isSome &&
      (supportedCard? "Become Anonymous").isSome &&
      (supportedCard? "Ulalek, Fused Atrocity").isSome &&
      (supportedCard? "Coram, the Undertaker").isSome &&
      (supportedCard? "Omo, Queen of Vesuva").isSome &&
      (supportedCard? "Planar Nexus").isSome &&
      (supportedCard? "Satya, Aetherflux Genius").isSome &&
      (supportedCard? "Disa the Restless").isSome &&
      (supportedCard? "Cayth, Famed Mechanist").isSome &&
      (supportedCard? "Jyoti, Moag Ancient").isSome &&
      (supportedCard? "Find // Finality").isSome &&
      (supportedCard? "Ajani, Nacatl Pariah").isSome &&
      (supportedCard? "Sink into Stupor").isSome &&
      (supportedCard? "Ondu Knotmaster").isSome &&
      (supportedCard? "Frogmyr Enforcer").isSome &&
      (supportedCard? "Nadu, Winged Wisdom").isSome &&
      (supportedCard? "Echoes of Eternity").isSome &&
      (supportedCard? "Emrakul, the World Anew").isSome &&
      (supportedCard? "Ulamog, the Defiler").isSome &&
      (supportedCard? "Kozilek, the Broken Reality").isSome &&
      (supportedCard? "Phlage, Titan of Fire's Fury").isSome &&
      (supportedCard? "Aven Interrupter").isSome &&
      (supportedCard? "Doc Aurlock, Grizzled Genius").isSome &&
      (supportedCard? "Fblthp, Lost on the Range").isSome &&
      (supportedCard? "Jace Reawakened").isSome &&
      (supportedCard? "Obeka, Splitter of Seconds").isSome &&
      (supportedCard? "Eriette, the Beguiler").isSome &&
      (supportedCard? "Assimilation Aegis").isSome &&
      (supportedCard? "Vraska, the Silencer").isSome &&
      (supportedCard? "Step Between Worlds").isSome &&
      (supportedCard? "Slickshot Show-Off").isSome &&
      (supportedCard? "Archive Trap").isSome &&
      (supportedCard? "Commandeer").isSome &&
      (supportedCard? "Crime // Punishment").isSome &&
      (supportedCard? "Detention Sphere").isSome &&
      (supportedCard? "Fierce Retribution").isSome &&
      (supportedCard? "Mana Drain").isSome &&
      (supportedCard? "Oko, Thief of Crowns").isSome &&
      (supportedCard? "Surgical Extraction").isSome &&
      (supportedCard? "Arcane Heist").isSome &&
      (supportedCard? "Council's Judgment").isSome &&
      (supportedCard? "The Mimeoplasm").isSome &&
      (supportedCard? "Felix Five-Boots").isSome &&
      (supportedCard? "Forger's Foundry").isSome &&
      (supportedCard? "Heaven // Earth").isSome &&
      (supportedCard? "Gonti, Canny Acquisitor").isSome &&
      (supportedCard? "Yuma, Proud Protector").isSome &&
      (supportedCard? "Ancient Cornucopia").isSome &&
      (supportedCard? "Collector's Cage").isSome &&
      (supportedCard? "Grand Abolisher").isSome &&
      (supportedCard? "Memory Vessel").isSome &&
      (supportedCard? "Nexus of Becoming").isSome &&
      (supportedCard? "Omenpath Journey").isSome &&
      (supportedCard? "Territory Forge").isSome &&
      (supportedCard? "Transmutation Font").isSome &&
      (supportedCard? "Vaultborn Tyrant").isSome &&
      (supportedCard? "Worldwalker Helm").isSome &&
      (supportedCard? "The Wise Mothman").isSome &&
      (supportedCard? "Caesar, Legion's Emperor").isSome &&
      (supportedCard? "Dogmeat, Ever Loyal").isSome &&
      (supportedCard? "Dr. Madison Li").isSome &&
      (supportedCard? "Mr. House, President and CEO").isSome &&
      (supportedCard? "C.A.M.P.").isSome &&
      (supportedCard? "Gemrazer").isSome &&
      (supportedCard? "Aradesh, the Founder").isSome &&
      (supportedCard? "James, Wandering Dad").isSome &&
      (supportedCard? "Wear // Tear").isSome &&
      (supportedCard? "V.A.T.S.").isSome &&
      (supportedCard? "Harold and Bob, First Numens").isSome &&
      (supportedCard? "Aurelia's Vindicator").isSome &&
      (supportedCard? "A Killer Among Us").isSome &&
      (supportedCard? "Case of the Burning Masks").isSome &&
      (supportedCard? "Cryptic Coat").isSome &&
      (supportedCard? "Delney, Streetwise Lookout").isSome &&
      (supportedCard? "Etrata, Deadly Fugitive").isSome &&
      (supportedCard? "Kellan, Inquisitive Prodigy").isSome &&
      (supportedCard? "Cease // Desist").isSome &&
      (supportedCard? "Push // Pull").isSome &&
      (supportedCard? "Urgent Necropsy").isSome &&
      (supportedCard? "Aegis of the Legion").isSome &&
      (supportedCard? "Amzu, Swarm's Hunger").isSome &&
      (supportedCard? "Apothecary White").isSome &&
      (supportedCard? "Boros Strike-Captain").isSome &&
      (supportedCard? "Discovery // Dispersal").isSome &&
      (supportedCard? "Emissary Green").isSome &&
      (supportedCard? "Headliner Scarlett").isSome &&
      (supportedCard? "Master Biomancer").isSome &&
      (supportedCard? "Portal Manipulator").isSome &&
      (supportedCard? "Rakdos, the Showstopper").isSome &&
      (supportedCard? "Rescuer Sphinx").isSome &&
      (supportedCard? "Underrealm Lich").isSome &&
      (supportedCard? "Case of the Shifting Visage").isSome &&
      (supportedCard? "Connive // Concoct").isSome &&
      (supportedCard? "Dusk // Dawn").isSome &&
      (supportedCard? "Duskana, the Rage Mother").isSome &&
      (supportedCard? "Esix, Fractal Bloom").isSome &&
      (supportedCard? "Eye of Duskmantle").isSome &&
      (supportedCard? "Feather, Radiant Arbiter").isSome &&
      (supportedCard? "Foreboding Steamboat").isSome &&
      (supportedCard? "Kaust, Eyes of the Glade").isSome &&
      (supportedCard? "Marvo, Deep Operative").isSome &&
      (supportedCard? "Mirko, Obsessive Theorist").isSome &&
      (supportedCard? "Morska, Undersea Sleuth").isSome &&
      (supportedCard? "Nelly Borca, Impulsive Accuser").isSome &&
      (supportedCard? "Panoptic Projektor").isSome &&
      (supportedCard? "Prisoner's Dilemma").isSome &&
      (supportedCard? "Aetherplasm").isSome &&
      (supportedCard? "Aurelia, Exemplar of Justice").isSome &&
      (supportedCard? "Blind Hunter").isSome &&
      (supportedCard? "Carom").isSome &&
      (supportedCard? "Cloudstone Curio").isSome &&
      (supportedCard? "Demonfire").isSome &&
      (supportedCard? "Gideon Blackblade").isSome &&
      (supportedCard? "Illusionist's Bracers").isSome &&
      (supportedCard? "Kaya, Orzhov Usurper").isSome &&
      (supportedCard? "Master of Cruelties").isSome &&
      (supportedCard? "Nicol Bolas, Dragon-God").isSome &&
      (supportedCard? "Niv-Mizzet Reborn").isSome &&
      (supportedCard? "Phytohydra").isSome &&
      (supportedCard? "Protean Hulk").isSome &&
      (supportedCard? "Ral Zarek").isSome &&
      (supportedCard? "Response // Resurgence").isSome &&
      (supportedCard? "Seal of the Guildpact").isSome &&
      (supportedCard? "Simic Guildmage").isSome &&
      (supportedCard? "Sky Hussar").isSome &&
      (supportedCard? "Tomik, Distinguished Advokist").isSome &&
      (supportedCard? "Admiral Brass, Unsinkable").isSome &&
      (supportedCard? "Clavileño, First of the Blessed").isSome &&
      (supportedCard? "Hakbal of the Surging Soul").isSome &&
      (supportedCard? "Pantlaza, Sun-Favored").isSome &&
      (supportedCard? "Altar of the Wretched").isSome &&
      (supportedCard? "Ore-Rich Stalactite").isSome &&
      (supportedCard? "Tetzin, Gnome Champion").isSome &&
      (supportedCard? "Eye of Ojer Taq").isSome &&
      (supportedCard? "Paleontologist's Pick-Axe").isSome &&
      (supportedCard? "Commit // Memory").isSome &&
      (supportedCard? "Promise of Aclazotz").isSome &&
      (supportedCard? "Coralhelm Commander").isSome &&
      (supportedCard? "King Narfi's Betrayal").isSome &&
      (supportedCard? "Aclazotz, Deepest Betrayal").isSome &&
      (supportedCard? "Ojer Axonil, Deepest Might").isSome &&
      (supportedCard? "Ojer Taq, Deepest Foundation").isSome &&
      (supportedCard? "Ojer Pakpatiq, Deepest Epoch").isSome &&
      (supportedCard? "Ojer Kaslem, Deepest Growth").isSome &&
      (supportedCard? "The Enigma Jewel").isSome &&
      (supportedCard? "Throne of the Grim Captain").isSome &&
      (supportedCard? "Tarrian's Journal").isSome &&
      (supportedCard? "The Millennium Calendar").isSome &&
      (supportedCard? "Tishana's Tidebinder").isSome &&
      (supportedCard? "Twists and Turns").isSome &&
      (supportedCard? "Unstable Glyphbridge").isSome &&
      (supportedCard? "Matzalantli, the Great Door").isSome &&
      (supportedCard? "Market Gnome").isSome &&
      (supportedCard? "Blue, Loyal Raptor").isSome &&
      (supportedCard? "Compy Swarm").isSome &&
      (supportedCard? "Cresting Mosasaurus").isSome &&
      (supportedCard? "Dino DNA").isSome &&
      (supportedCard? "Ellie and Alan, Paleontologists").isSome &&
      (supportedCard? "Grim Giganotosaurus").isSome &&
      (supportedCard? "Henry Wu, InGen Geneticist").isSome &&
      (supportedCard? "Hunting Velociraptor").isSome &&
      (supportedCard? "Ian Malcolm, Chaotician").isSome &&
      (supportedCard? "Indominus Rex, Alpha").isSome &&
      (supportedCard? "Indoraptor, the Perfect Hybrid").isSome &&
      (supportedCard? "Life Finds a Way").isSome &&
      (supportedCard? "Owen Grady, Raptor Trainer").isSome &&
      (supportedCard? "Permission Denied").isSome &&
      (supportedCard? "Savage Order").isSome &&
      (supportedCard? "Spitting Dilophosaurus").isSome &&
      (supportedCard? "Swooping Pteranodon").isSome &&
      (supportedCard? "Welcome to . . .").isSome &&
      (supportedCard? "The One Ring").isSome &&
      (supportedCard? "Orcish Bowmasters").isSome &&
      (supportedCard? "Delighted Halfling").isSome &&
      (supportedCard? "Gandalf the White").isSome &&
      (supportedCard? "Sauron, the Necromancer").isSome &&
      (supportedCard? "Shelob, Child of Ungoliant").isSome &&
      (supportedCard? "Forge Anew").isSome &&
      (supportedCard? "Isildur's Fateful Strike").isSome &&
      (supportedCard? "Gollum, Scheming Guide").isSome &&
      (supportedCard? "Goldberry, River-Daughter").isSome &&
      (supportedCard? "Long List of the Ents").isSome &&
      (supportedCard? "Sharkey, Tyrant of the Shire").isSome &&
      (supportedCard? "You Cannot Pass!").isSome &&
      (supportedCard? "Círdan the Shipwright").isSome &&
      (supportedCard? "Elrond of the White Council").isSome &&
      (supportedCard? "Fealty to the Realm").isSome &&
      (supportedCard? "Gandalf of the Secret Fire").isSome &&
      (supportedCard? "Boseiju, Who Shelters All").isSome &&
      (supportedCard? "Stonehewer Giant").isSome &&
      (supportedCard? "The Ozolith").isSome &&
      (supportedCard? "Olórin's Searing Light").isSome &&
      (supportedCard? "Trap the Trespassers").isSome &&
      (supportedCard? "Feasting Hobbit").isSome &&
      (supportedCard? "Fell Beast's Shriek").isSome &&
      (supportedCard? "The Tenth Doctor").isSome &&
      (supportedCard? "Clara Oswald").isSome &&
      (supportedCard? "Davros, Dalek Creator").isSome &&
      (supportedCard? "River Song").isSome &&
      (supportedCard? "Me, the Immortal").isSome &&
      (supportedCard? "The Master, Multiplied").isSome &&
      (supportedCard? "Weeping Angel").isSome &&
      (supportedCard? "Displaced Dinosaurs").isSome &&
      (supportedCard? "Psychic Paper").isSome &&
      (supportedCard? "Coward // Killer").isSome &&
      (supportedCard? "Gallifrey Falls // No More").isSome &&
      (supportedCard? "TARDIS").isSome &&
      (supportedCard? "Agatha's Soul Cauldron").isSome &&
      (supportedCard? "Ashiok, Wicked Manipulator").isSome &&
      (supportedCard? "Beseech the Mirror").isSome &&
      (supportedCard? "Brave the Wilds").isSome &&
      (supportedCard? "Hylda of the Icy Crown").isSome &&
      (supportedCard? "Imodane, the Pyrohammer").isSome &&
      (supportedCard? "Rowan, Scion of War").isSome &&
      (supportedCard? "Talion, the Kindly Lord").isSome &&
      (supportedCard? "Virtue of Strength").isSome &&
      (supportedCard? "Will, Scion of Peace").isSome &&
      (supportedCard? "Yenna, Redtooth Regent").isSome &&
      (supportedCard? "Black Lotus").isNone &&
      (supportedCard? "Treasure").isNone))
  fails := fails + (← checkInvariant "supportedCard? WOC lookups"
    (#[
      "Alela, Cunning Conqueror", "Blightwing Bandit", "Court of Ardenvale",
      "Court of Vantress", "Ellivere of the Wild Court", "Halo Forager",
      "Korvold, Gleeful Glutton", "Liberated Livestock", "Retether",
      "Tegwyll's Scouring", "Throne of Eldraine", "Timber Paladin",
      "Tithe Taker"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? WOT lookups"
    (#[
      "Aggravated Assault", "Blood Moon", "Grave Pact", "Ground Seal",
      "Karmic Justice", "Leyline of Abundance", "Leyline of Anticipation",
      "Necropotence", "Phyrexian Unlife", "Prismatic Omen", "Raid Bombardment",
      "Smothering Tithe", "Sneak Attack", "Spreading Seas"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? CMM lookups"
    (#[
      "Abundant Harvest", "Alms Collector", "Ashling the Pilgrim",
      "Calix, Destiny's Hand", "Commodore Guff", "Custodi Squire",
      "Demonlord Belzenlok", "Entourage of Trest", "Faerie Artisans",
      "Firemind Vessel", "Gideon Jura", "Guff Rewrites History",
      "Harsh Mercy", "Interplanar Beacon", "Jace, Mirror Mage",
      "Leori, Sparktouched Hunter", "Minds Aglow", "Oath of Teferi",
      "Odric, Master Tactician", "Omnath, Locus of Mana", "Semester's End",
      "Sower of Discord", "Teferi, Temporal Archmage", "Teyo, Geometric Tactician",
      "The Chain Veil", "The Wanderer", "Tromokratis",
      "Zhulodok, Void Gorger", "Zilortha, Strength Incarnate"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? MAT lookups"
    (#[
      "Arni Metalbrow", "Calix, Guided by Fate", "Cosmic Rebirth",
      "Deification", "Feast of the Victorious Dead", "Kiora, Sovereign of the Deep",
      "Nahiri, Forged in Fury", "Nahiri's Resolve", "Narset, Enlightened Exile",
      "Nashi, Moon's Legacy", "Nissa, Resurgent Animist", "Niv-Mizzet, Supreme",
      "Ob Nixilis, Captive Kingpin", "Rocco, Street Chef", "Spark Rupture",
      "Tazri, Stalwart Survivor", "Tolarian Contempt", "Tranquil Frillback",
      "Tyvar the Bellicose", "Undercity Upheaval", "Vesuvan Drifter"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? MOC lookups"
    (#[
      "Angel of Salvation", "Brimaz, Blight of Oreskos", "Chant of Vitu-Ghazi",
      "Conclave Sledge-Captain", "Elenda and Azor", "Fractured Powerstone",
      "Gimbal, Gremlin Prodigy", "Haakon, Stromgald Scourge", "Ichor Elixir",
      "Ion Storm", "Kasla, the Broken Halo", "Knights of the Black Rose",
      "Rashmi and Ragavan", "Rowan's Talent", "Sidar Jabari of Zhalfir",
      "Struggle // Survive", "Vulpine Harvester",
      "Chaotic Aether", "Glimmervoid Basin", "Inys Haen", "Naktamun",
      "Norn's Seedcore", "Selesnya Loft Gardens", "Spatial Merging",
      "The Fertile Lands of Saulvinia", "The Pit", "Unyaro"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? MUL lookups"
    (#[
      "Aegar, the Freezing Flame", "Atraxa, Praetors' Voice", "Atris, Oracle of Half-Truths",
      "Baral, Chief of Compliance", "Elesh Norn, Grand Cenobite", "Firesong and Sunspeaker",
      "Gyruda, Doom of Depths", "Horobi, Death's Wail", "Imoti, Celebrant of Bounty",
      "Jin-Gitaxias, Core Augur", "Kaheera, the Orphanguard", "Kroxa, Titan of Death's Hunger",
      "Kwende, Pride of Femeref", "Lathiel, the Bounteous Dawn", "Lurrus of the Dream-Den",
      "Lutri, the Spellchaser", "Obosh, the Preypiercer", "Shanna, Sisay's Legacy",
      "Squee, the Immortal", "Taigam, Ojutai Master", "Umori, the Collector",
      "Urabrask the Hidden", "Vorinclex, Voice of Hunger", "Zirda, the Dawnwaker"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? MOM lookups"
    (#[
      "Ancient Imperiosaur", "Borborygmos and Fblthp", "Botanical Brawler",
      "Breach the Multiverse", "Corruption of Towashi", "Drana and Linvala",
      "Elesh Norn", "Faerie Mastermind", "Ghalta and Mavren",
      "Heliod, the Radiant Dawn", "Hoarding Broodlord", "Inga and Esika",
      "Invasion of Alara", "Invasion of Amonkhet", "Invasion of Ikoria",
      "Invasion of New Phyrexia", "Invasion of Segovia", "Invasion of Tarkir",
      "Jin-Gitaxias", "Knight-Errant of Eos", "Mirror-Shield Hoplite",
      "Omnath, Locus of All", "Rankle and Torbran", "Realmbreaker, the Invasion Tree",
      "Rona, Herald of Invasion", "See Double", "Sheoldred",
      "Surge of Salvation", "Urabrask", "Vorinclex",
      "Wrenn and Realmbreaker", "Zimone and Dina", "Zurgo and Ojutai"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? SIS lookups"
    (#[
      "Angel of Flight Alabaster", "Avacyn's Collar", "Avacyn's Pilgrim",
      "Barter in Blood", "Bloodflow Connoisseur", "Bonds of Faith",
      "Brimstone Volley", "Bump in the Night", "Devil's Play",
      "Diregraf Captain", "Divine Reckoning", "Drogskol Captain",
      "Elder Cathar", "Falkenrath Aristocrat", "Feeling of Dread",
      "Forge Devil", "Geist of Saint Traft", "Ghoulraiser",
      "Gnaw to the Bone", "Gutter Grime", "Haunted Fengraf",
      "Havengul Lich", "Havengul Runebinder", "Hollowhenge Scavenger",
      "Immerwolf", "Increasing Ambition", "Invisible Stalker",
      "Moonmist", "Past in Flames", "Requiem Angel",
      "Séance", "Selhoff Occultist", "Skirsdag Cultist",
      "Stitcher's Apprentice", "Stromkirk Captain", "Traitorous Blood",
      "Unburial Rites", "Vessel of Endless Rest"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? SIR lookups"
    (#[
      "Accursed Witch", "Assembled Alphas", "Avacyn's Judgment",
      "Brain in a Jar", "Briarbridge Patrol", "Burn from Within",
      "Curious Homunculus", "Dark Salvation", "Declaration in Stone",
      "Epiphany at the Drownyard", "Eternal Scourge", "Ever After",
      "Flameblade Angel", "Galvanic Bombardment", "Geralf's Masterpiece",
      "Goldnight Castigator", "Invasive Surgery", "Liliana, the Last Hope",
      "Lone Rider", "Mindwrack Demon", "Nahiri's Wrath",
      "Noosegraf Mob", "Olivia, Mobilized for War", "Permeating Mass",
      "Pick the Brain", "Pore Over the Pages", "Prized Amalgam",
      "Relentless Dead", "Ruthless Disposal", "Sage of Ancient Lore",
      "Shreds of Sanity", "Sin Prodder", "Sorin, Grim Nemesis",
      "Startled Awake", "Take Inventory", "Terrarion",
      "Ulrich of the Krallenhorde", "Voldaren Pariah", "Wharf Infiltrator"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? ONE lookups"
    (#[
      "Anoint with Affliction", "Archfiend of the Dross", "Argentum Masticore",
      "Atraxa, Grand Unifier", "Blade of Shared Souls", "Bladehold War-Whip",
      "Blue Sun's Twilight", "Capricious Hellraiser", "Churning Reservoir",
      "Elesh Norn, Mother of Machines", "Encroaching Mycosynth", "Evolving Adaptive",
      "Expand the Sphere", "Goliath Hatchery", "Green Sun's Twilight",
      "Ichormoon Gauntlet", "Jace, the Perfected Mind", "Kaito, Dancing Shadow",
      "Kaya, Intangible Slayer", "Kinzu of the Bleak Coven", "Lukka, Bound to Ruin",
      "Melira, the Living Cure", "Mercurial Spelldancer", "Mirran Safehouse",
      "Mite Overseer", "Mondrak, Glory Dominus", "Monument to Perfection",
      "Nahiri, the Unforgiving", "Nissa, Ascended Animist", "Phyrexian Obliterator",
      "Phyrexian Vindicator", "Red Sun's Twilight", "Rhuk, Hexgold Nabber",
      "Ria Ivor, Bane of Bladehold", "Serum Sovereign", "Skrelv, Defector Mite",
      "Soulless Jailer", "The Eternal Wanderer", "The Filigree Sylex",
      "Tyvar, Jubilant Brawler", "Viral Spawning", "Vraska's Fall"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? ONC lookups"
    (#[
      "Adriana, Captain of the Guard", "Blight Mamba", "Call the Coppercoats",
      "Caress of Phyrexia", "Carrion Call", "Chiss-Goria, Forge Tyrant",
      "Contaminant Grafter", "Elspeth Tirel", "Geth's Summons",
      "Glimmer Lens", "Glissa's Retriever", "Glistening Sphere",
      "Goldwardens' Gambit", "Grafted Exoskeleton", "Harmonious Archon",
      "Hate Mirage", "Hexplate Wallbreaker", "Ichor Rats",
      "Ichorclaw Myr", "Ixhel, Scion of Atraxa", "Jor Kadeen, the Prevailer",
      "Kemba's Banner", "Loxodon Warhammer", "Merciless Eviction",
      "Mirage Mockery", "Monumental Corruption", "Mycosynth Fiend",
      "Neyali, Suns' Vanguard", "Norn's Decree", "Otharri, Suns' Glory",
      "Phyresis Outbreak", "Phyrexian Swarmlord", "Prava of the Steel Legion",
      "Roar of Resistance", "Skyhunter Strike Force", "Synthesis Pod",
      "Urtet, Remnant of Memnarch", "Viridian Corrupter", "Vishgraz, the Doomhive",
      "Vulshok Factory", "Wurmquake"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? DMR lookups"
    (#[
      "Arboria", "Arcades Sabboth", "Arcanis the Omnipotent",
      "Assault // Battery", "Battlefield Scrounger", "Body Snatcher",
      "Chainer, Dementia Master", "Circular Logic", "Coal Stoker",
      "Congregate", "Crawlspace", "Cryptic Gateway",
      "Damping Sphere", "Deadwood Treefolk", "Dodecapod",
      "Dralnu's Crusade", "Elvish Spirit Guide", "Fa'adiyah Seer",
      "Faceless Butcher", "Fire // Ice", "Flesh Reaver",
      "Floodgate", "Gamekeeper", "Gauntlet of Power",
      "Gemstone Mine", "Helm of Awakening", "Icatian Javelineers",
      "Ichor Slick", "Illusion // Reality", "Legacy Weapon",
      "Life // Death", "Lotus Blossom", "Maze of Ith",
      "Night // Day", "Nightscape Familiar", "Order // Chaos",
      "Orim's Thunder", "Ovinomancer", "Pain // Suffering",
      "Phantom Flock", "Phantom Nishoba", "Recoil",
      "Remedy", "Rith, the Awakener", "Seton's Desire",
      "Spinal Embrace", "Spiritmonger", "Spite // Malice",
      "Stand // Deliver", "Storm Entity", "Sulfuric Vortex",
      "Tiana, Ship's Caretaker", "Time Stretch", "Veiled Serpent",
      "Vexing Sphinx", "Wall of Junk", "Wax // Wane",
      "Wild Dogs", "Worldgorger Dragon", "Wormfang Drake"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? J22 lookups"
    (#[
      "Agrus Kos, Eternal Soldier", "Barrin, Tolarian Archmage", "Berg Strider",
      "Brazen Cannonade", "Cellar Door", "Cone of Flame",
      "Crypt Rats", "Emiel the Blessed", "Giant Ox",
      "Gideon, Champion of Justice", "Goblin Psychopath", "Hold for Questioning",
      "Iridescent Hornbeetle", "Isu the Abominable", "Karn Liberated",
      "Kenessos, Priest of Thassa", "Magnanimous Magistrate", "Master of the Wild Hunt",
      "Mizzix, Replica Rider", "Multiple Choice", "Muxus, Goblin Grandee",
      "Not Forgotten", "Ogre Battlecaster", "Pirated Copy",
      "So Tiny", "Trove of Temptation", "Vendilion Clique",
      "Weight of Conscience", "Yidaro, Wandering Monster", "Zask, Skittering Swarmlord"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? BRO lookups"
    (#[
      "Arcane Proxy", "Argoth, Sanctum of Nature", "Bladecoil Serpent",
      "Clay Champion", "Draconic Destiny", "Dreams of Steel and Oil",
      "Fateful Handoff", "Feldon, Ronom Excavator", "Hostile Negotiations",
      "Hulking Metamorph", "Hurkyl's Final Meditation", "Hurkyl, Master Wizard",
      "In the Trenches", "Liberator, Urza's Battlethopter", "Mechanized Warfare",
      "Meticulous Excavation", "Mishra, Claimed by Gix", "Mishra's Command",
      "Mishra's Domination", "Over the Top", "Phyrexian Dragon Engine",
      "Phyrexian Fleshgorger", "Queen Kayla bin-Kroog", "Recommission",
      "Rootwire Amalgam", "Slagstone Refinery", "Soul Partition",
      "Steel Exemplar", "Surge Engine", "Symmetry Matrix",
      "Tawnos, the Toymaker", "Teferi, Temporal Pilgrim", "The Fall of Kroog",
      "The Mightstone and Weakstone", "The Stone Brain", "The Temporal Anchor",
      "Titania, Voice of Gaea", "Urza, Lord Protector", "Urza's Sylex",
      "Visions of Phyrexia", "Woodcaller Automaton"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? BRR lookups"
    (#[
      "Aetherflux Reservoir", "Altar of Dementia", "Blackblade Reforged",
      "Bone Saw", "Caged Sun", "Chromatic Star",
      "Defense Grid", "Door to Nothingness", "Elsewhere Flask",
      "Ivory Tower", "Journeyer's Kite", "Keening Stone",
      "Liquimetal Coating", "Lodestone Golem", "Mesmeric Orb",
      "Millstone", "Phyrexian Processor", "Phyrexian Revoker",
      "Platinum Angel", "Precursor Golem", "Quicksilver Amulet",
      "Quietus Spike", "Runechanter's Pike", "Semblance Anvil",
      "Sigil of Valor", "Staff of Domination", "Sundering Titan",
      "Wurmcoil Engine"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? BRC lookups"
    (#[
      "Alela, Artful Provocateur", "Armix, Filigree Thrasher", "Ashnod the Uncaring",
      "Audacious Reshapers", "Blast-Furnace Hellkite", "Chrome Courier",
      "Cranial Plating", "Digsite Engineer", "Disciple of Caelus Nin",
      "Farid, Enterprising Salvager", "Geth, Lord of the Vault", "Glint Raker",
      "Herald of Anguish", "Hexavus", "Kayla's Music Box",
      "Liquimetal Torque", "Lithoform Engine", "Machine God's Effigy",
      "March of Progress", "Marionette Master", "Mirrorworks",
      "Mishra, Eminent One", "Muzzio, Visionary Architect", "Rootpath Purifier",
      "Sanwell, Avenger Ace", "Sardian Avenger", "Scavenged Brawler",
      "Smelting Vat", "Staff of Titania", "Tawnos, Solemn Survivor",
      "Terisiare's Devastation", "The Archimandrite", "The Brothers' War",
      "Thopter Shop", "Urza's Workshop", "Urza, Chief Artificer",
      "Wire Surgeons", "Wondrous Crucible", "Wreck Hunter"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "supportedCard? BOT lookups"
    (#[
      "Arcee, Sharpshooter", "Blaster, Combat DJ", "Blitzwing, Cruel Tormentor",
      "Cyclonus, the Saboteur", "Flamewar, Brash Veteran", "Goldbug, Humanity's Ally",
      "Jetfire, Ingenious Scientist", "Megatron, Tyrant", "Optimus Prime, Hero",
      "Prowl, Stoic Strategist", "Ratchet, Field Medic", "Slicer, Hired Muscle",
      "Soundwave, Sonic Spy", "Starscream, Power Hungry", "Ultra Magnus, Tactician"
    ].all fun nm => (supportedCard? nm).isSome))
  fails := fails + (← checkInvariant "parseDeckList hobbitRed round-trip"
    (match parseDeckList (hobbitRed.map (·.name)) with
      | .ok cards => cards.size == 40 && cards.map (·.name) == hobbitRed.map (·.name)
      | .error _ => false))
  for sd in StandardDeck.all do
    let lines := sd.deck.map (·.name) ++ #["Sideboard"] ++ sd.sideboard.map (·.name)
    fails := fails + (← checkInvariant s!"parseDeckListWithSideboard {sd.id} round-trip"
      (match parseDeckListWithSideboard lines with
        | .ok (cards, side) =>
          cards.size == 60 && side.size == 15 &&
            cards.map (·.name) == sd.deck.map (·.name) &&
            side.map (·.name) == sd.sideboard.map (·.name)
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

  return fails

def checkSetNameUniqueness : IO Nat := do
  let mut fails : Nat := 0
  let sets : Array (String × Array CardDef) := #[
    ("HOB", hobbitCards), ("HOC", hobbitEternalCards), ("MSH", mshCards),
    ("FRA", realityFractureCards), ("FRC", realityFractureCommanderCards),
    ("TRK", starTrekCards), ("TRC", starTrekCommanderCards), ("SDS", starTrekStardatesCards),
    ("MBC", mysteryBoosterCommanderCards), ("MBA", mysteryBoosterCommanderAcornCards),
    ("SPG", specialGuestsCards), ("SLZ", theZetaSetCards), ("PRM", prmCards),
    ("MSC", marvelSuperHeroesCommanderCards), ("MAR", marCards),
    ("SOS", secretsOfStrixhavenCards), ("SOC", secretsOfStrixhavenCommanderCards),
    ("SOA", secretsOfStrixhavenMysticalArchiveCards),
    ("TMT", teenageMutantNinjaTurtlesCards), ("TMC", teenageMutantNinjaTurtlesCommanderCards),
    ("PZA", teenageMutantNinjaTurtlesSourceMaterialCards),
    ("ECL", lorwynEclipsedCards), ("ECC", lorwynEclipsedCommanderCards),
    ("TLA", avatarTheLastAirbenderCards), ("TLE", avatarTheLastAirbenderExtraCards),
    ("SPM", marvelsSpiderManCards), ("SPE", marvelsSpiderManSpeCards),
    ("OM1", throughTheOmenpathsCards), ("OMB", omenpathsBonusSheetCards),
    ("EOE", edgeOfEternitiesCards), ("EOC", edgeOfEternitiesCommanderCards),
    ("EOS", edgeOfEternitiesBonusSheetCards),
    ("FIN", finalFantasyCards), ("FIC", finalFantasyCommanderCards),
    ("FCA", finalFantasyThroughTheAgesCards),
    ("TDM", tarkirDragonstormCards), ("TDC", tarkirDragonstormCommanderCards),
    ("DFT", aetherdriftCards), ("DRC", aetherdriftCommanderCards),
    ("INR", innistradRemasteredCards),
    ("J25", foundationsJumpstartCards),
    ("FDN", foundationsCards),
    ("FDC", foundationsCommanderCards),
    ("MB2", mysteryBooster2Cards),
    ("EB2", mysteryBooster2EternalCards),
    ("DSK", duskmournCards),
    ("DSC", duskmournCommanderCards),
    ("BLB", bloomburrowCards),
    ("BLC", bloomburrowCommanderCards),
    ("ACR", assassinsCreedCards),
    ("M3C", modernHorizons3CommanderCards),
    ("MH3", modernHorizons3Cards),
    ("OTJ", outlawsOfThunderJunctionCards),
    ("OTP", outlawsOfThunderJunctionBreakingNewsCards),
    ("OTC", outlawsOfThunderJunctionCommanderCards),
    ("BIG", outlawsOfThunderJunctionTheBigScoreCards),
    ("PIP", falloutCards),
    ("MKM", murdersAtKarlovManorCards),
    ("CLU", ravnicaClueEditionCards),
    ("MKC", murdersAtKarlovManorCommanderCards),
    ("RVR", ravnicaRemasteredCards),
    ("LCC", lostCavernsOfIxalanCommanderCards),
    ("LCI", lostCavernsOfIxalanCards),
    ("REX", jurassicWorldCollectionCards),
    ("LTR", lordOfTheRingsTalesOfMiddleEarthCards),
    ("LTC", lordOfTheRingsTalesOfMiddleEarthCommanderCards),
    ("WHO", doctorWhoCards),
    ("WOE", wildsOfEldraineCards),
    ("WOC", wildsOfEldraineCommanderCards),
    ("WOT", wildsOfEldraineEnchantingTalesCards),
    ("CMM", commanderMastersCards),
    ("MAT", marchOfTheMachineTheAftermathCards),
    ("MOC", marchOfTheMachineCommanderCards),
    ("MUL", marchOfTheMachineMultiverseLegendsCards),
    ("MOM", marchOfTheMachineCards),
    ("SIS", shadowsOfThePastCards),
    ("SIR", shadowsOverInnistradRemasteredCards),
    ("ONE", phyrexiaAllWillBeOneCards),
    ("ONC", phyrexiaAllWillBeOneCommanderCards),
    ("DMR", dominariaRemasteredCards),
    ("J22", jumpstart2022Cards),
    ("BRO", theBrothersWarCards),
    ("BRR", theBrothersWarRetroArtifactsCards),
    ("BRC", theBrothersWarCommanderCards),
    ("BOT", theBrothersWarTransformersCards)
  ]
  for (setLabel, cards) in sets do
    let (_, dups) := nameSetOf cards
    if !dups.isEmpty then
      IO.println s!"DUPLICATE NAMES [{setLabel}]: {dups.toList}"
      fails := fails + 1
  return fails

structure SetRulingCheckSpec where
  setCode : String
  setLabel : String
  catalogLabel : String
  rulings : Array OracleRuling
  cards : Array CardDef
  expCards : Nat
  expAssocs : Nat
  splitSlash : Bool := false

def checkSetRulingsCoverage : IO Nat := do
  let mut fails : Nat := 0
  let (mshNames, _) := nameSetOf mshCards
  let (fraNames, _) := nameSetOf realityFractureCards
  let (frcNames, _) := nameSetOf realityFractureCommanderCards

  -- Catalog-to-ruling card-name coverage across MSH, FRA, FRC, and all standard sets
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

  let specs : Array SetRulingCheckSpec := #[
    { setCode := "trk", setLabel := "TRK", catalogLabel := "starTrekCards", rulings := uniqueTrkOracleRulings, cards := starTrekCards, expCards := 207, expAssocs := 738 },
    { setCode := "trc", setLabel := "TRC", catalogLabel := "starTrekCommanderCards", rulings := uniqueTrcOracleRulings, cards := starTrekCommanderCards, expCards := 214, expAssocs := 829 },
    { setCode := "sds", setLabel := "SDS", catalogLabel := "starTrekStardatesCards", rulings := uniqueSdsOracleRulings, cards := starTrekStardatesCards, expCards := 24, expAssocs := 102 },
    { setCode := "mbc", setLabel := "MBC", catalogLabel := "mysteryBoosterCommanderCards", rulings := uniqueMbcOracleRulings, cards := mysteryBoosterCommanderCards, expCards := 61, expAssocs := 221 },
    { setCode := "mba", setLabel := "MBA", catalogLabel := "mysteryBoosterCommanderAcornCards", rulings := uniqueMbaOracleRulings, cards := mysteryBoosterCommanderAcornCards, expCards := 10, expAssocs := 88 },
    { setCode := "spg", setLabel := "SPG", catalogLabel := "specialGuestsCards", rulings := uniqueSpgOracleRulings, cards := specialGuestsCards, expCards := 114, expAssocs := 462, splitSlash := true },
    { setCode := "slz", setLabel := "SLZ", catalogLabel := "theZetaSetCards", rulings := uniqueSlzOracleRulings, cards := theZetaSetCards, expCards := 88, expAssocs := 274 },
    { setCode := "prm", setLabel := "PRM", catalogLabel := "prmCards", rulings := uniquePrmOracleRulings, cards := prmCards, expCards := 18, expAssocs := 102 },
    { setCode := "msc", setLabel := "MSC", catalogLabel := "marvelSuperHeroesCommanderCards", rulings := uniqueMscOracleRulings, cards := marvelSuperHeroesCommanderCards, expCards := 279, expAssocs := 885 },
    { setCode := "mar", setLabel := "MAR", catalogLabel := "marCards", rulings := uniqueMarOracleRulings, cards := marCards, expCards := 74, expAssocs := 329 },
    { setCode := "sos", setLabel := "SOS", catalogLabel := "secretsOfStrixhavenCards", rulings := uniqueSosOracleRulings, cards := secretsOfStrixhavenCards, expCards := 178, expAssocs := 972, splitSlash := true },
    { setCode := "soc", setLabel := "SOC", catalogLabel := "secretsOfStrixhavenCommanderCards", rulings := uniqueSocOracleRulings, cards := secretsOfStrixhavenCommanderCards, expCards := 279, expAssocs := 1111, splitSlash := true },
    { setCode := "soa", setLabel := "SOA", catalogLabel := "secretsOfStrixhavenMysticalArchiveCards", rulings := uniqueSoaOracleRulings, cards := secretsOfStrixhavenMysticalArchiveCards, expCards := 42, expAssocs := 189, splitSlash := true },
    { setCode := "tmt", setLabel := "TMT", catalogLabel := "teenageMutantNinjaTurtlesCards", rulings := uniqueTmtOracleRulings, cards := teenageMutantNinjaTurtlesCards, expCards := 125, expAssocs := 369 },
    { setCode := "tmc", setLabel := "TMC", catalogLabel := "teenageMutantNinjaTurtlesCommanderCards", rulings := uniqueTmcOracleRulings, cards := teenageMutantNinjaTurtlesCommanderCards, expCards := 64, expAssocs := 239, splitSlash := true },
    { setCode := "pza", setLabel := "PZA", catalogLabel := "teenageMutantNinjaTurtlesSourceMaterialCards", rulings := uniquePzaOracleRulings, cards := teenageMutantNinjaTurtlesSourceMaterialCards, expCards := 19, expAssocs := 73 },
    { setCode := "ecl", setLabel := "ECL", catalogLabel := "lorwynEclipsedCards", rulings := uniqueEclOracleRulings, cards := lorwynEclipsedCards, expCards := 183, expAssocs := 804, splitSlash := true },
    { setCode := "ecc", setLabel := "ECC", catalogLabel := "lorwynEclipsedCommanderCards", rulings := uniqueEccOracleRulings, cards := lorwynEclipsedCommanderCards, expCards := 114, expAssocs := 420, splitSlash := true },
    { setCode := "tla", setLabel := "TLA", catalogLabel := "avatarTheLastAirbenderCards", rulings := uniqueTlaOracleRulings, cards := avatarTheLastAirbenderCards, expCards := 179, expAssocs := 855, splitSlash := true },
    { setCode := "tle", setLabel := "TLE", catalogLabel := "avatarTheLastAirbenderExtraCards", rulings := uniqueTleOracleRulings, cards := avatarTheLastAirbenderExtraCards, expCards := 126, expAssocs := 472, splitSlash := true },
    { setCode := "spm", setLabel := "SPM", catalogLabel := "marvelsSpiderManCards", rulings := uniqueSpmOracleRulings, cards := marvelsSpiderManCards, expCards := 84, expAssocs := 328 },
    { setCode := "spe", setLabel := "SPE", catalogLabel := "marvelsSpiderManSpeCards", rulings := uniqueSpeOracleRulings, cards := marvelsSpiderManSpeCards, expCards := 7, expAssocs := 14 },
    { setCode := "om1", setLabel := "OM1", catalogLabel := "throughTheOmenpathsCards", rulings := uniqueOm1OracleRulings, cards := throughTheOmenpathsCards, expCards := 83, expAssocs := 324 },
    { setCode := "omb", setLabel := "OMB", catalogLabel := "omenpathsBonusSheetCards", rulings := uniqueOmbOracleRulings, cards := omenpathsBonusSheetCards, expCards := 31, expAssocs := 118 },
    { setCode := "eoe", setLabel := "EOE", catalogLabel := "edgeOfEternitiesCards", rulings := uniqueEoeOracleRulings, cards := edgeOfEternitiesCards, expCards := 187, expAssocs := 773 },
    { setCode := "eoc", setLabel := "EOC", catalogLabel := "edgeOfEternitiesCommanderCards", rulings := uniqueEocOracleRulings, cards := edgeOfEternitiesCommanderCards, expCards := 105, expAssocs := 406 },
    { setCode := "eos", setLabel := "EOS", catalogLabel := "edgeOfEternitiesBonusSheetCards", rulings := uniqueEosOracleRulings, cards := edgeOfEternitiesBonusSheetCards, expCards := 32, expAssocs := 85 },
    { setCode := "fin", setLabel := "FIN", catalogLabel := "finalFantasyCards", rulings := uniqueFinOracleRulings, cards := finalFantasyCards, expCards := 221, expAssocs := 1153, splitSlash := true },
    { setCode := "fic", setLabel := "FIC", catalogLabel := "finalFantasyCommanderCards", rulings := uniqueFicOracleRulings, cards := finalFantasyCommanderCards, expCards := 240, expAssocs := 922, splitSlash := true },
    { setCode := "fca", setLabel := "FCA", catalogLabel := "finalFantasyThroughTheAgesCards", rulings := uniqueFcaOracleRulings, cards := finalFantasyThroughTheAgesCards, expCards := 56, expAssocs := 270 },
    { setCode := "tdm", setLabel := "TDM", catalogLabel := "tarkirDragonstormCards", rulings := uniqueTdmOracleRulings, cards := tarkirDragonstormCards, expCards := 155, expAssocs := 506, splitSlash := true },
    { setCode := "tdc", setLabel := "TDC", catalogLabel := "tarkirDragonstormCommanderCards", rulings := uniqueTdcOracleRulings, cards := tarkirDragonstormCommanderCards, expCards := 245, expAssocs := 842, splitSlash := true },
    { setCode := "dft", setLabel := "DFT", catalogLabel := "aetherdriftCards", rulings := uniqueDftOracleRulings, cards := aetherdriftCards, expCards := 125, expAssocs := 506 },
    { setCode := "drc", setLabel := "DRC", catalogLabel := "aetherdriftCommanderCards", rulings := uniqueDrcOracleRulings, cards := aetherdriftCommanderCards, expCards := 107, expAssocs := 556, splitSlash := true },
    { setCode := "inr", setLabel := "INR", catalogLabel := "innistradRemasteredCards", rulings := uniqueInrOracleRulings, cards := innistradRemasteredCards, expCards := 206, expAssocs := 823, splitSlash := true },
    { setCode := "j25", setLabel := "J25", catalogLabel := "foundationsJumpstartCards", rulings := uniqueJ25OracleRulings, cards := foundationsJumpstartCards, expCards := 467, expAssocs := 1324 },
    { setCode := "fdn", setLabel := "FDN", catalogLabel := "foundationsCards", rulings := uniqueFdnOracleRulings, cards := foundationsCards, expCards := 305, expAssocs := 785 },
    { setCode := "fdc", setLabel := "FDC", catalogLabel := "foundationsCommanderCards", rulings := uniqueFdcOracleRulings, cards := foundationsCommanderCards, expCards := 200, expAssocs := 611 },
    { setCode := "mb2", setLabel := "MB2", catalogLabel := "mysteryBooster2Cards", rulings := uniqueMb2OracleRulings, cards := mysteryBooster2Cards, expCards := 194, expAssocs := 669 },
    { setCode := "eb2", setLabel := "EB2", catalogLabel := "mysteryBooster2EternalCards", rulings := uniqueEb2OracleRulings, cards := mysteryBooster2EternalCards, expCards := 0, expAssocs := 0 },
    { setCode := "dsk", setLabel := "DSK", catalogLabel := "duskmournCards", rulings := uniqueDskOracleRulings, cards := duskmournCards, expCards := 165, expAssocs := 771 },
    { setCode := "dsc", setLabel := "DSC", catalogLabel := "duskmournCommanderCards", rulings := uniqueDscOracleRulings, cards := duskmournCommanderCards, expCards := 230, expAssocs := 927, splitSlash := true },
    { setCode := "blb", setLabel := "BLB", catalogLabel := "bloomburrowCards", rulings := uniqueBlbOracleRulings, cards := bloomburrowCards, expCards := 197, expAssocs := 913 },
    { setCode := "blc", setLabel := "BLC", catalogLabel := "bloomburrowCommanderCards", rulings := uniqueBlcOracleRulings, cards := bloomburrowCommanderCards, expCards := 196, expAssocs := 733, splitSlash := true },
    { setCode := "acr", setLabel := "ACR", catalogLabel := "assassinsCreedCards", rulings := uniqueAcrOracleRulings, cards := assassinsCreedCards, expCards := 89, expAssocs := 300 },
    { setCode := "m3c", setLabel := "M3C", catalogLabel := "modernHorizons3CommanderCards", rulings := uniqueM3cOracleRulings, cards := modernHorizons3CommanderCards, expCards := 233, expAssocs := 1117, splitSlash := true },
    { setCode := "mh3", setLabel := "MH3", catalogLabel := "modernHorizons3Cards", rulings := uniqueMh3OracleRulings, cards := modernHorizons3Cards, expCards := 241, expAssocs := 1486, splitSlash := true },
    { setCode := "otj", setLabel := "OTJ", catalogLabel := "outlawsOfThunderJunctionCards", rulings := uniqueOtjOracleRulings, cards := outlawsOfThunderJunctionCards, expCards := 217, expAssocs := 1118 },
    { setCode := "otp", setLabel := "OTP", catalogLabel := "outlawsOfThunderJunctionBreakingNewsCards", rulings := uniqueOtpOracleRulings, cards := outlawsOfThunderJunctionBreakingNewsCards, expCards := 57, expAssocs := 230 },
    { setCode := "otc", setLabel := "OTC", catalogLabel := "outlawsOfThunderJunctionCommanderCards", rulings := uniqueOtcOracleRulings, cards := outlawsOfThunderJunctionCommanderCards, expCards := 219, expAssocs := 885, splitSlash := true },
    { setCode := "big", setLabel := "BIG", catalogLabel := "outlawsOfThunderJunctionTheBigScoreCards", rulings := uniqueBigOracleRulings, cards := outlawsOfThunderJunctionTheBigScoreCards, expCards := 25, expAssocs := 92 },
    { setCode := "pip", setLabel := "PIP", catalogLabel := "falloutCards", rulings := uniquePipOracleRulings, cards := falloutCards, expCards := 234, expAssocs := 1002, splitSlash := true },
    { setCode := "mkm", setLabel := "MKM", catalogLabel := "murdersAtKarlovManorCards", rulings := uniqueMkmOracleRulings, cards := murdersAtKarlovManorCards, expCards := 206, expAssocs := 1241, splitSlash := true },
    { setCode := "clu", setLabel := "CLU", catalogLabel := "ravnicaClueEditionCards", rulings := uniqueCluOracleRulings, cards := ravnicaClueEditionCards, expCards := 185, expAssocs := 654, splitSlash := true },
    { setCode := "mkc", setLabel := "MKC", catalogLabel := "murdersAtKarlovManorCommanderCards", rulings := uniqueMkcOracleRulings, cards := murdersAtKarlovManorCommanderCards, expCards := 217, expAssocs := 1005, splitSlash := true },
    { setCode := "rvr", setLabel := "RVR", catalogLabel := "ravnicaRemasteredCards", rulings := uniqueRvrOracleRulings, cards := ravnicaRemasteredCards, expCards := 227, expAssocs := 821, splitSlash := true },
    { setCode := "lcc", setLabel := "LCC", catalogLabel := "lostCavernsOfIxalanCommanderCards", rulings := uniqueLccOracleRulings, cards := lostCavernsOfIxalanCommanderCards, expCards := 252, expAssocs := 991, splitSlash := true },
    { setCode := "lci", setLabel := "LCI", catalogLabel := "lostCavernsOfIxalanCards", rulings := uniqueLciOracleRulings, cards := lostCavernsOfIxalanCards, expCards := 201, expAssocs := 916, splitSlash := true },
    { setCode := "rex", setLabel := "REX", catalogLabel := "jurassicWorldCollectionCards", rulings := uniqueRexOracleRulings, cards := jurassicWorldCollectionCards, expCards := 19, expAssocs := 94, splitSlash := true },
    { setCode := "ltr", setLabel := "LTR", catalogLabel := "lordOfTheRingsTalesOfMiddleEarthCards", rulings := uniqueLtrOracleRulings, cards := lordOfTheRingsTalesOfMiddleEarthCards, expCards := 207, expAssocs := 933 },
    { setCode := "ltc", setLabel := "LTC", catalogLabel := "lordOfTheRingsTalesOfMiddleEarthCommanderCards", rulings := uniqueLtcOracleRulings, cards := lordOfTheRingsTalesOfMiddleEarthCommanderCards, expCards := 259, expAssocs := 1074, splitSlash := true },
    { setCode := "who", setLabel := "WHO", catalogLabel := "doctorWhoCards", rulings := uniqueWhoOracleRulings, cards := doctorWhoCards, expCards := 240, expAssocs := 1272, splitSlash := true },
    { setCode := "woe", setLabel := "WOE", catalogLabel := "wildsOfEldraineCards", rulings := uniqueWoeOracleRulings, cards := wildsOfEldraineCards, expCards := 213, expAssocs := 1380, splitSlash := true },
    { setCode := "woc", setLabel := "WOC", catalogLabel := "wildsOfEldraineCommanderCards", rulings := uniqueWocOracleRulings, cards := wildsOfEldraineCommanderCards, expCards := 104, expAssocs := 418, splitSlash := true },
    { setCode := "wot", setLabel := "WOT", catalogLabel := "wildsOfEldraineEnchantingTalesCards", rulings := uniqueWotOracleRulings, cards := wildsOfEldraineEnchantingTalesCards, expCards := 52, expAssocs := 155 },
    { setCode := "cmm", setLabel := "CMM", catalogLabel := "commanderMastersCards", rulings := uniqueCmmOracleRulings, cards := commanderMastersCards, expCards := 549, expAssocs := 2065, splitSlash := true },
    { setCode := "mat", setLabel := "MAT", catalogLabel := "marchOfTheMachineTheAftermathCards", rulings := uniqueMatOracleRulings, cards := marchOfTheMachineTheAftermathCards, expCards := 42, expAssocs := 161 },
    { setCode := "moc", setLabel := "MOC", catalogLabel := "marchOfTheMachineCommanderCards", rulings := uniqueMocOracleRulings, cards := marchOfTheMachineCommanderCards, expCards := 286, expAssocs := 1116, splitSlash := true },
    { setCode := "mul", setLabel := "MUL", catalogLabel := "marchOfTheMachineMultiverseLegendsCards", rulings := uniqueMulOracleRulings, cards := marchOfTheMachineMultiverseLegendsCards, expCards := 63, expAssocs := 369 },
    { setCode := "mom", setLabel := "MOM", catalogLabel := "marchOfTheMachineCards", rulings := uniqueMomOracleRulings, cards := marchOfTheMachineCards, expCards := 187, expAssocs := 1205, splitSlash := true },
    { setCode := "sis", setLabel := "SIS", catalogLabel := "shadowsOfThePastCards", rulings := uniqueSisOracleRulings, cards := shadowsOfThePastCards, expCards := 54, expAssocs := 224, splitSlash := true },
    { setCode := "sir", setLabel := "SIR", catalogLabel := "shadowsOverInnistradRemasteredCards", rulings := uniqueSirOracleRulings, cards := shadowsOverInnistradRemasteredCards, expCards := 196, expAssocs := 792, splitSlash := true },
    { setCode := "one", setLabel := "ONE", catalogLabel := "phyrexiaAllWillBeOneCards", rulings := uniqueOneOracleRulings, cards := phyrexiaAllWillBeOneCards, expCards := 158, expAssocs := 755, splitSlash := true },
    { setCode := "onc", setLabel := "ONC", catalogLabel := "phyrexiaAllWillBeOneCommanderCards", rulings := uniqueOncOracleRulings, cards := phyrexiaAllWillBeOneCommanderCards, expCards := 100, expAssocs := 389, splitSlash := true },
    { setCode := "dmr", setLabel := "DMR", catalogLabel := "dominariaRemasteredCards", rulings := uniqueDmrOracleRulings, cards := dominariaRemasteredCards, expCards := 172, expAssocs := 486, splitSlash := true },
    { setCode := "j22", setLabel := "J22", catalogLabel := "jumpstart2022Cards", rulings := uniqueJ22OracleRulings, cards := jumpstart2022Cards, expCards := 474, expAssocs := 1247, splitSlash := true },
    { setCode := "bro", setLabel := "BRO", catalogLabel := "theBrothersWarCards", rulings := uniqueBroOracleRulings, cards := theBrothersWarCards, expCards := 151, expAssocs := 598, splitSlash := true },
    { setCode := "brr", setLabel := "BRR", catalogLabel := "theBrothersWarRetroArtifactsCards", rulings := uniqueBrrOracleRulings, cards := theBrothersWarRetroArtifactsCards, expCards := 48, expAssocs := 137 },
    { setCode := "brc", setLabel := "BRC", catalogLabel := "theBrothersWarCommanderCards", rulings := uniqueBrcOracleRulings, cards := theBrothersWarCommanderCards, expCards := 109, expAssocs := 351 },
    { setCode := "bot", setLabel := "BOT", catalogLabel := "theBrothersWarTransformersCards", rulings := uniqueBotOracleRulings, cards := theBrothersWarTransformersCards, expCards := 15, expAssocs := 239, splitSlash := true }
  ]
  for s in specs do
    let (names, _) := nameSetOf s.cards
    fails := fails + (← checkSetRulingCoverage s.setCode s.setLabel s.catalogLabel s.rulings names s.expCards s.expAssocs (splitSlash := s.splitSlash))
  return fails

def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let mut fails : Nat := 0
  fails := fails + (← checkSmokeSamples)
  fails := fails + (← checkSetCatalogSizes)
  fails := fails + (← checkSpotChecksAndDeckList)
  fails := fails + (← checkSetNameUniqueness)
  fails := fails + (← checkSetRulingsCoverage)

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
