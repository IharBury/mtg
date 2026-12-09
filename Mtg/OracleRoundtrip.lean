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
  SDS, MBC, MBA, SPG, SLZ, PRM, MSC, MAR, SOS, and SOC against `uniqueOracleRulings`.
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

def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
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

  -- Full-catalog set sizes and per-set name uniqueness
  fails := fails + (← checkInvariant "supportedCatalogCards.size == 3407" (supportedCatalogCards.size == 3407))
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
  let _ := (hobNames, hocNames)
  for (setLabel, dups) in [
    ("HOB", hobDups), ("HOC", hocDups), ("MSH", mshDups),
    ("FRA", fraDups), ("FRC", frcDups), ("TRK", trkDups), ("TRC", trcDups),
    ("SDS", sdsDups), ("MBC", mbcDups), ("MBA", mbaDups), ("SPG", spgDups),
    ("SLZ", slzDups), ("PRM", prmDups), ("MSC", mscDups), ("MAR", marDups),
    ("SOS", sosDups), ("SOC", socDups)
  ] do
    if !dups.isEmpty then
      IO.println s!"DUPLICATE NAMES [{setLabel}]: {dups.toList}"
      fails := fails + 1

  -- Spot-check key catalog card names
  let (allNames, _) := nameSetOf supportedCatalogCards
  for nm in [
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
    "Unbound Flourishing", "Veyran, Voice of Duality", "Throes of Chaos"
  ] do
    fails := fails + (← checkInvariant s!"supported catalog contains {nm}" (allNames.contains nm))

  -- Full-catalog `DeckList` lookups & Welcome Deck round-trip (relocated from `Demo/DeckTests` & `Demo/Check9a`)
  fails := fails + (← checkInvariant "supportedCard? full-catalog lookups"
    ((supportedCard? "Lightning Bolt").isSome &&
      (supportedCard? "lightning bolt").isSome &&
      (supportedCard? "Mountain").isSome &&
      (supportedCard? "Bofur, Reliable Guardian").isSome &&
      (supportedCard? "Elvish Archdruid").isSome &&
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

  fails := fails + (← checkInvariant "TRK ruling cards in starTrekCards"
    (uniqueTrkOracleRulings.all fun r =>
      r.cards.any trkNames.contains &&
        (if r.sets.all (· == "trk") then r.cards.all trkNames.contains else true)))
  let (trkRuledCards, trkAssocCount) :=
    uniqueTrkOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 256 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if trkNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"TRK unique ruled cards == 207 (got {trkRuledCards.size})"
    (trkRuledCards.size == 207))
  fails := fails + (← checkInvariant s!"TRK ruling-card associations == 738 (got {trkAssocCount})"
    (trkAssocCount == 738))

  fails := fails + (← checkInvariant "TRC ruling cards in starTrekCommanderCards"
    (uniqueTrcOracleRulings.all fun r =>
      r.cards.any trcNames.contains &&
        (if r.sets.all (· == "trc") then r.cards.all trcNames.contains else true)))
  let (trcRuledCards, trcAssocCount) :=
    uniqueTrcOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 256 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if trcNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"TRC unique ruled cards == 214 (got {trcRuledCards.size})"
    (trcRuledCards.size == 214))
  fails := fails + (← checkInvariant s!"TRC ruling-card associations == 829 (got {trcAssocCount})"
    (trcAssocCount == 829))

  fails := fails + (← checkInvariant "SDS ruling cards in starTrekStardatesCards"
    (uniqueSdsOracleRulings.all fun r =>
      r.cards.any sdsNames.contains &&
        (if r.sets.all (· == "sds") then r.cards.all sdsNames.contains else true)))
  let (sdsRuledCards, sdsAssocCount) :=
    uniqueSdsOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 64 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if sdsNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"SDS unique ruled cards == 24 (got {sdsRuledCards.size})"
    (sdsRuledCards.size == 24))
  fails := fails + (← checkInvariant s!"SDS ruling-card associations == 102 (got {sdsAssocCount})"
    (sdsAssocCount == 102))

  fails := fails + (← checkInvariant "MBC ruling cards in mysteryBoosterCommanderCards"
    (uniqueMbcOracleRulings.all fun r =>
      r.cards.any mbcNames.contains &&
        (if r.sets.all (· == "mbc") then r.cards.all mbcNames.contains else true)))
  let (mbcRuledCards, mbcAssocCount) :=
    uniqueMbcOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 128 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if mbcNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"MBC unique ruled cards == 61 (got {mbcRuledCards.size})"
    (mbcRuledCards.size == 61))
  fails := fails + (← checkInvariant s!"MBC ruling-card associations == 221 (got {mbcAssocCount})"
    (mbcAssocCount == 221))

  fails := fails + (← checkInvariant "MBA ruling cards in mysteryBoosterCommanderAcornCards"
    (uniqueMbaOracleRulings.all fun r =>
      r.cards.any mbaNames.contains &&
        (if r.sets.all (· == "mba") then r.cards.all mbaNames.contains else true)))
  let (mbaRuledCards, mbaAssocCount) :=
    uniqueMbaOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 32 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if mbaNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"MBA unique ruled cards == 10 (got {mbaRuledCards.size})"
    (mbaRuledCards.size == 10))
  fails := fails + (← checkInvariant s!"MBA ruling-card associations == 88 (got {mbaAssocCount})"
    (mbaAssocCount == 88))

  let spgHas (name : String) : Bool :=
    spgNames.contains ((name.splitOn " // ").headD name)
  fails := fails + (← checkInvariant "SPG ruling cards in specialGuestsCards"
    (uniqueSpgOracleRulings.all fun r =>
      r.cards.any spgHas &&
        (if r.sets.all (· == "spg") then r.cards.all spgHas else true)))
  let (spgRuledCards, spgAssocCount) :=
    uniqueSpgOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 128 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if spgHas n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"SPG unique ruled cards == 114 (got {spgRuledCards.size})"
    (spgRuledCards.size == 114))
  fails := fails + (← checkInvariant s!"SPG ruling-card associations == 462 (got {spgAssocCount})"
    (spgAssocCount == 462))

  fails := fails + (← checkInvariant "SLZ ruling cards in theZetaSetCards"
    (uniqueSlzOracleRulings.all fun r =>
      r.cards.any slzNames.contains &&
        (if r.sets.all (· == "slz") then r.cards.all slzNames.contains else true)))
  let (slzRuledCards, slzAssocCount) :=
    uniqueSlzOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 128 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if slzNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"SLZ unique ruled cards == 88 (got {slzRuledCards.size})"
    (slzRuledCards.size == 88))
  fails := fails + (← checkInvariant s!"SLZ ruling-card associations == 274 (got {slzAssocCount})"
    (slzAssocCount == 274))

  fails := fails + (← checkInvariant "PRM ruling cards in prmCards"
    (uniquePrmOracleRulings.all fun r =>
      r.cards.any prmNames.contains &&
        (if r.sets.all (· == "prm") then r.cards.all prmNames.contains else true)))
  let (prmRuledCards, prmAssocCount) :=
    uniquePrmOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 32 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if prmNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"PRM unique ruled cards == 18 (got {prmRuledCards.size})"
    (prmRuledCards.size == 18))
  fails := fails + (← checkInvariant s!"PRM ruling-card associations == 102 (got {prmAssocCount})"
    (prmAssocCount == 102))

  fails := fails + (← checkInvariant "MSC ruling cards in marvelSuperHeroesCommanderCards"
    (uniqueMscOracleRulings.all fun r =>
      r.cards.any mscNames.contains &&
        (if r.sets.all (· == "msc") then r.cards.all mscNames.contains else true)))
  let (mscRuledCards, mscAssocCount) :=
    uniqueMscOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 512 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if mscNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"MSC unique ruled cards == 279 (got {mscRuledCards.size})"
    (mscRuledCards.size == 279))
  fails := fails + (← checkInvariant s!"MSC ruling-card associations == 885 (got {mscAssocCount})"
    (mscAssocCount == 885))

  fails := fails + (← checkInvariant "MAR ruling cards in marCards"
    (uniqueMarOracleRulings.all fun r =>
      r.cards.any marNames.contains &&
        (if r.sets.all (· == "mar") then r.cards.all marNames.contains else true)))
  let (marRuledCards, marAssocCount) :=
    uniqueMarOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 128 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if marNames.contains n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"MAR unique ruled cards == 74 (got {marRuledCards.size})"
    (marRuledCards.size == 74))
  fails := fails + (← checkInvariant s!"MAR ruling-card associations == 329 (got {marAssocCount})"
    (marAssocCount == 329))

  let sosHas (name : String) : Bool :=
    sosNames.contains ((name.splitOn " // ").headD name)
  fails := fails + (← checkInvariant "SOS ruling cards in secretsOfStrixhavenCards"
    (uniqueSosOracleRulings.all fun r =>
      r.cards.any sosHas &&
        (if r.sets.all (· == "sos") then r.cards.all sosHas else true)))
  let (sosRuledCards, sosAssocCount) :=
    uniqueSosOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 256 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if sosHas n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"SOS unique ruled cards == 178 (got {sosRuledCards.size})"
    (sosRuledCards.size == 178))
  fails := fails + (← checkInvariant s!"SOS ruling-card associations == 972 (got {sosAssocCount})"
    (sosAssocCount == 972))

  let socHas (name : String) : Bool :=
    socNames.contains ((name.splitOn " // ").headD name)
  fails := fails + (← checkInvariant "SOC ruling cards in secretsOfStrixhavenCommanderCards"
    (uniqueSocOracleRulings.all fun r =>
      r.cards.any socHas &&
        (if r.sets.all (· == "soc") then r.cards.all socHas else true)))
  let (socRuledCards, socAssocCount) :=
    uniqueSocOracleRulings.foldl (init := ((Std.HashSet.emptyWithCapacity 512 : Std.HashSet String), 0))
      fun (seen, cnt) r =>
        r.cards.foldl (init := (seen, cnt)) fun (s, k) n =>
          if socHas n then (s.insert n, k + 1) else (s, k)
  fails := fails + (← checkInvariant s!"SOC unique ruled cards == 279 (got {socRuledCards.size})"
    (socRuledCards.size == 279))
  fails := fails + (← checkInvariant s!"SOC ruling-card associations == 1111 (got {socAssocCount})"
    (socAssocCount == 1111))

  -- Single pass over supportedCatalogCards + NamedConjuredCard.all + NamedCopyCard.all:
  -- non-empty name, modellingError?, and structural round-trip
  let mut catalogChecked : Nat := 0
  let mut modelFails : Nat := 0
  let mut catalogFails : Nat := 0
  for c in supportedCatalogCards ++ NamedConjuredCard.all.map NamedConjuredCard.toCardDef ++
      NamedCopyCard.all.map NamedCopyCard.toCardDef do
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
