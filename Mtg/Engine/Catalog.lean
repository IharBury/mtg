import Mtg.Engine.Card

/-!
# Sample cards

A small Oracle-faithful catalog used by engine tests. The engine itself is
card-agnostic; these definitions just exercise the rules we model.

Cards from Magic: The Gathering | The Hobbit (HOB) live in
`Mtg.Engine.Catalog.Hobbit`. Cards from The Hobbit Eternal (HOC) live in
`Mtg.Engine.Catalog.HobbitEternal`. Cards from Marvel Super Heroes (MSH) live
in `Mtg.Engine.Catalog.MarvelSuperHeroes`. Cards from Reality Fracture (FRA)
live in `Mtg.Engine.Catalog.RealityFracture`. Cards from Reality Fracture
Commander (FRC) live in `Mtg.Engine.Catalog.RealityFractureCommander`.
Cards from Magic: The Gathering | Star Trek (TRK) live in
`Mtg.Engine.Catalog.StarTrek`. Cards from Magic: The Gathering | Star Trek
Commander (TRC) live in `Mtg.Engine.Catalog.StarTrekCommander`. Cards from
Magic: The Gathering | Star Trek Stardates (SDS) live in
`Mtg.Engine.Catalog.StarTrekStardates`. Cards from Mystery Booster Commander
Edition (MBC) live in `Mtg.Engine.Catalog.MysteryBoosterCommander`. Cards from
Mystery Booster Commander Edition (Acorn) (MBA) live in
`Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn`. Cards from Special Guests
(SPG) live in `Mtg.Engine.Catalog.SpecialGuests`. Cards from Secret Lair Drop:
The Zeta Set (SLZ) live in `Mtg.Engine.Catalog.TheZetaSet`. Cards from Secrets
of Strixhaven (SOS) live in `Mtg.Engine.Catalog.SecretsOfStrixhaven`. Cards
from Secrets of Strixhaven Commander (SOC) live in
`Mtg.Engine.Catalog.SecretsOfStrixhavenCommander`. Cards from Secrets of
Strixhaven Mystical Archive (SOA) live in
`Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive`. Cards from Magic: The Gathering | Teenage Mutant Ninja Turtles (TMT) live in
`Mtg.Engine.Catalog.TeenageMutantNinjaTurtles`. Cards from Magic: The
Gathering | Teenage Mutant Ninja Turtles Commander (TMC) live in
`Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander`. Cards from Magic: The
Gathering | Teenage Mutant Ninja Turtles Source Material / Borderless Source
Material Cards (PZA) live in
`Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial`. Cards from
Lorwyn Eclipsed (ECL) live in `Mtg.Engine.Catalog.LorwynEclipsed`. Cards from
Lorwyn Eclipsed Commander (ECC) live in `Mtg.Engine.Catalog.LorwynEclipsedCommander`.
Cards from Magic: The Gathering | Avatar: The Last Airbender (TLA) live in
`Mtg.Engine.Catalog.AvatarTheLastAirbender`. Cards from Magic: The Gathering |
Avatar: The Last Airbender Extra (TLE) live in
`Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra`. Cards from Magic: The
Gathering | Marvel's Spider-Man (SPM) live in
`Mtg.Engine.Catalog.MarvelsSpiderMan`. Cards from Magic: The Gathering |
Marvel's Spider-Man (SPE) live in
`Mtg.Engine.Catalog.MarvelsSpiderManSpe`. Cards from Through the Omenpaths
(OM1) live in `Mtg.Engine.Catalog.ThroughTheOmenpaths`. Cards from Omenpaths
Bonus Sheet (OMB) live in `Mtg.Engine.Catalog.OmenpathsBonusSheet`. Cards from
Edge of Eternities (EOE) live in `Mtg.Engine.Catalog.EdgeOfEternities`. Cards
from Edge of Eternities Commander (EOC) live in
`Mtg.Engine.Catalog.EdgeOfEternitiesCommander`. Cards from Edge of Eternities
Bonus Sheet (EOS) live in `Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet`. Cards
from Magic: The Gathering—FINAL FANTASY (FIN) live in
`Mtg.Engine.Catalog.FinalFantasy`. Cards from Magic: The Gathering—FINAL FANTASY
Commander (FIC) live in `Mtg.Engine.Catalog.FinalFantasyCommander`. Cards from
FINAL FANTASY: Through the Ages (FCA) live in
`Mtg.Engine.Catalog.FinalFantasyThroughTheAges`. Cards from Tarkir: Dragonstorm
(TDM) live in `Mtg.Engine.Catalog.TarkirDragonstorm`. Cards from Tarkir:
Dragonstorm Commander (TDC) live in
`Mtg.Engine.Catalog.TarkirDragonstormCommander`. Cards from Aetherdrift (DFT)
live in `Mtg.Engine.Catalog.Aetherdrift`. Cards from Aetherdrift Commander
(DRC) live in `Mtg.Engine.Catalog.AetherdriftCommander`. Cards from Innistrad
Remastered (INR) live in `Mtg.Engine.Catalog.InnistradRemastered`. Cards from
Foundations Jumpstart (J25) live in `Mtg.Engine.Catalog.FoundationsJumpstart`.
Cards from Magic: The Gathering Foundations (FDN) live in
`Mtg.Engine.Catalog.Foundations`. Cards from Magic: The Gathering Foundations
Commander (FDC) live in `Mtg.Engine.Catalog.FoundationsCommander`. Cards from
Mystery Booster 2 (MB2) live in `Mtg.Engine.Catalog.MysteryBooster2`. Cards from
Mystery Booster 2: Convention Edition Eternal (EB2) live in
`Mtg.Engine.Catalog.MysteryBooster2Eternal`. Cards from Duskmourn: House of
Horror (DSK) live in `Mtg.Engine.Catalog.Duskmourn`. Cards from Duskmourn: House
of Horror Commander (DSC) live in `Mtg.Engine.Catalog.DuskmournCommander`. Cards
from Bloomburrow (BLB) live in `Mtg.Engine.Catalog.Bloomburrow`. Cards from
Bloomburrow Commander (BLC) live in `Mtg.Engine.Catalog.BloomburrowCommander`.
Cards from Magic: The Gathering—Assassin's Creed (ACR) live in
`Mtg.Engine.Catalog.AssassinsCreed`. Cards from Modern Horizons 3 Commander (M3C)
live in `Mtg.Engine.Catalog.ModernHorizons3Commander`. Cards from Modern Horizons
3 (MH3) live in `Mtg.Engine.Catalog.ModernHorizons3`. Cards from Outlaws of
Thunder Junction (OTJ) live in `Mtg.Engine.Catalog.OutlawsOfThunderJunction`.
Cards from Outlaws of Thunder Junction Breaking News (OTP) live in
`Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews`. Cards from Outlaws
of Thunder Junction Commander (OTC) live in
`Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander`. Cards from Outlaws of
Thunder Junction: The Big Score (BIG) live in
`Mtg.Engine.Catalog.OutlawsOfThunderJunctionTheBigScore`. Cards from Magic: The
Gathering—Fallout (PIP) live in `Mtg.Engine.Catalog.Fallout`. Cards from Murders
at Karlov Manor (MKM) live in `Mtg.Engine.Catalog.MurdersAtKarlovManor`. Cards
from Ravnica: Clue Edition (CLU) live in `Mtg.Engine.Catalog.RavnicaClueEdition`.
Cards from Murders at Karlov Manor Commander (MKC) live in
`Mtg.Engine.Catalog.MurdersAtKarlovManorCommander`. Cards from Ravnica
Remastered (RVR) live in `Mtg.Engine.Catalog.RavnicaRemastered`. Cards from
The Lost Caverns of Ixalan Commander (LCC) live in
`Mtg.Engine.Catalog.LostCavernsOfIxalanCommander`. Cards from The Lost Caverns
of Ixalan (LCI) live in `Mtg.Engine.Catalog.LostCavernsOfIxalan`. Cards from
Jurassic World Collection (REX) live in
`Mtg.Engine.Catalog.JurassicWorldCollection`. Cards from The Lord of the Rings:
Tales of Middle-earth (LTR) live in
`Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarth`. Cards from The Lord of
the Rings: Tales of Middle-earth Commander (LTC) live in
`Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander`. Cards from
Magic: The Gathering—Doctor Who (WHO) live in `Mtg.Engine.Catalog.DoctorWho`.
Cards from Wilds of Eldraine (WOE) live in `Mtg.Engine.Catalog.WildsOfEldraine`.
Cards from Wilds of Eldraine Commander (WOC) live in `Mtg.Engine.Catalog.WildsOfEldraineCommander`.
Cards from Wilds of Eldraine: Enchanting Tales (WOT) live in
`Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales`. Cards from Commander
Masters (CMM) live in `Mtg.Engine.Catalog.CommanderMasters`. Cards from March of
the Machine: The Aftermath (MAT) live in
`Mtg.Engine.Catalog.MarchOfTheMachineTheAftermath`. Cards from March of the
Machine Commander (MOC) live in
`Mtg.Engine.Catalog.MarchOfTheMachineCommander`. Cards from March of the
Machine Multiverse Legends (MUL) live in
`Mtg.Engine.Catalog.MarchOfTheMachineMultiverseLegends`. Cards from March of the
Machine (MOM) live in `Mtg.Engine.Catalog.MarchOfTheMachine`. Cards from Shadows
of the Past (SIS) live in `Mtg.Engine.Catalog.ShadowsOfThePast`. Cards from
Shadows over Innistrad Remastered (SIR) live in
`Mtg.Engine.Catalog.ShadowsOverInnistradRemastered`. Cards from Phyrexia: All
Will Be One (ONE) live in `Mtg.Engine.Catalog.PhyrexiaAllWillBeOne`. Cards from
Phyrexia: All Will Be One Commander (ONC) live in
`Mtg.Engine.Catalog.PhyrexiaAllWillBeOneCommander`. Cards from Dominaria Remastered (DMR) live in `Mtg.Engine.Catalog.DominariaRemastered`.
Cards from Jumpstart 2022 (J22) live in `Mtg.Engine.Catalog.Jumpstart2022`.
Cards from The Brothers' War (BRO) live in `Mtg.Engine.Catalog.TheBrothersWar`.
Cards from The Brothers' War Retro Artifacts (BRR) live in `Mtg.Engine.Catalog.TheBrothersWarRetroArtifacts`.
Cards from The Brothers' War Commander (BRC) live in `Mtg.Engine.Catalog.TheBrothersWarCommander`.
Cards from The Brothers' War Transformers Cards (BOT) live in `Mtg.Engine.Catalog.TheBrothersWarTransformers`.
Catalog Oracle text follows official Gatherer Oracle text; when Scryfall does
not match Gatherer, Gatherer is authoritative.
Decklists that use them live in `Mtg.Demo`.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

/-- Build a `CardDef` by parsing the full printed card. `oracleText` is the
rules text and is not stored. When that text is empty, the modeled fields
passed with the header are kept so test fixtures without rules text still
work. A back face is attached from `otherFace`; it is not part of the front's
rules text. -/
-- `irreducible` stops `#guard` from unfolding this into the parser. The
-- compiled body is unchanged: nonempty rules text is still `parseOracleCard!`.
@[irreducible, noinline] def card (name : String) (types : Array CardType)
    (manaCost : ManaCost := ManaCost.empty) (subtypes : Array CardSubtype := #[])
    (oracleText : String := "") (power : Option Int := none)
    (toughness : Option Int := none) (keywords : Array KeywordAbility := #[])
    (supertypes : Array Supertype := #[])
    (spellEffect : Option Effect := none)
    (additionalCosts : Array AdditionalCostSpec := #[])
    (isToken : Bool := false)
    (colorIndicator : Option ColorSet := none)
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (adventure : Option SubFace := none)
    (otherFace : Option CardDef := none) : CardDef :=
  let text :=
    formatPrintedCard name manaCost supertypes types subtypes
      (power.map .fixed) (toughness.map .fixed)
      colorIndicator isToken oracleText
  let parsed := { parseOracleCard! text with otherFace := otherFace }
  if (oracleText.trimAscii.copy).isEmpty then
    let spellAbility : Option SpellAbility :=
      match spellEffect with
      | some eff => some { effect := eff, additionalCosts }
      | none =>
        if additionalCosts.isEmpty then none
        else some { effect := {}, additionalCosts }
    let subFaces : Array SubFace :=
      match adventure with
      | some adv => #[adv]
      | none => #[]
    { parsed with
      keywords
      spellAbility
      staticAbilities
      triggeredAbilities
      activatedAbilities
      subFaces }
  else
    parsed

/-- Parse a card from its full printed text, one string per line.
The lines are the definition: name, mana cost, type line, power and
toughness, and rules. A line that is exactly `//` starts the back face. -/
@[irreducible, noinline] def fromOracle (lines : List String) : CardDef :=
  parseOracleCard! (String.intercalate "\n" lines)

def plains : CardDef :=
  fromOracle [
    "Plains",
    "Basic Land — Plains",
    "({T}: Add {W}.)",
  ]
def island : CardDef :=
  fromOracle [
    "Island",
    "Basic Land — Island",
    "({T}: Add {U}.)",
  ]
def swamp : CardDef :=
  fromOracle [
    "Swamp",
    "Basic Land — Swamp",
    "({T}: Add {B}.)",
  ]
def mountain : CardDef :=
  fromOracle [
    "Mountain",
    "Basic Land — Mountain",
    "({T}: Add {R}.)",
  ]
def forest : CardDef :=
  fromOracle [
    "Forest",
    "Basic Land — Forest",
    "({T}: Add {G}.)",
  ]

/-- A creature used by engine tests and the Hobbit catalog. -/
@[irreducible, noinline] def creature (name : String) (manaCost : ManaCost) (subtypes : Array CardSubtype)
    (power toughness : Int) (oracleText : String := "")
    (keywords : Array KeywordAbility := #[])
    (supertypes : Array Supertype := #[])
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (adventure : Option SubFace := none)
    (colorIndicator : Option ColorSet := none)
    (isToken : Bool := false)
    (otherFace : Option CardDef := none) : CardDef :=
  card name #[.creature] manaCost subtypes oracleText (some power) (some toughness)
    keywords supertypes
    (staticAbilities := staticAbilities) (triggeredAbilities := triggeredAbilities)
    (activatedAbilities := activatedAbilities) (adventure := adventure)
    (colorIndicator := colorIndicator) (isToken := isToken)
    (otherFace := otherFace)

/-- A legendary creature (CR 205.4 / 704.5j). -/
@[irreducible, noinline] def legendaryCreature (name : String) (manaCost : ManaCost) (subtypes : Array CardSubtype)
    (power toughness : Int) (oracleText : String := "")
    (keywords : Array KeywordAbility := #[])
    (supertypes : Array Supertype := #[])
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (adventure : Option SubFace := none)
    (otherFace : Option CardDef := none) : CardDef :=
  creature name manaCost subtypes power toughness oracleText
    (keywords := keywords)
    (supertypes := #[.legendary] ++ supertypes)
    (staticAbilities := staticAbilities) (triggeredAbilities := triggeredAbilities)
    (activatedAbilities := activatedAbilities) (adventure := adventure)
    (otherFace := otherFace)

/-- Instant or sorcery with an optional one-shot effect. -/
@[irreducible, noinline] def spellCard (cardType : CardType) (name : String) (manaCost : ManaCost)
    (oracleText : String) (spellEffect : Option Effect := none)
    (additionalCosts : Array AdditionalCostSpec := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (staticAbilities : Array StaticAbility := #[]) : CardDef :=
  card name #[cardType] manaCost (oracleText := oracleText)
    (spellEffect := spellEffect)
    (additionalCosts := additionalCosts)
    (activatedAbilities := activatedAbilities)
    (staticAbilities := staticAbilities)

/-- An instant, optionally with a one-shot effect. -/
@[irreducible, noinline] def instant (name : String) (manaCost : ManaCost) (oracleText : String)
    (spellEffect : Option Effect := none)
    (additionalCosts : Array AdditionalCostSpec := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (staticAbilities : Array StaticAbility := #[]) : CardDef :=
  spellCard .instant name manaCost oracleText spellEffect
    (additionalCosts := additionalCosts)
    (activatedAbilities := activatedAbilities)
    (staticAbilities := staticAbilities)

/-- A sorcery, optionally with a one-shot effect. -/
@[irreducible, noinline] def sorcery (name : String) (manaCost : ManaCost) (oracleText : String)
    (spellEffect : Option Effect := none)
    (additionalCosts : Array AdditionalCostSpec := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (staticAbilities : Array StaticAbility := #[]) : CardDef :=
  spellCard .sorcery name manaCost oracleText spellEffect
    (additionalCosts := additionalCosts)
    (activatedAbilities := activatedAbilities)
    (staticAbilities := staticAbilities)

/-- A non-Aura enchantment. -/
@[irreducible, noinline] def enchantment (name : String) (manaCost : ManaCost) (oracleText : String)
    (keywords : Array KeywordAbility := #[])
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (subtypes : Array CardSubtype := #[])
    (supertypes : Array Supertype := #[])
    (adventure : Option SubFace := none) : CardDef :=
  card name #[.enchantment] manaCost subtypes oracleText (keywords := keywords)
    (supertypes := supertypes)
    (staticAbilities := staticAbilities) (triggeredAbilities := triggeredAbilities)
    (activatedAbilities := activatedAbilities)
    (adventure := adventure)

/-- A catalog Saga chapter `TriggeredAbility` with parsed Roman numerals (CR 715.2). -/
def chapter (roman _effect : String) (e : Effect) : TriggeredAbility :=
  TriggeredAbility.sagaChapters (parseChapterNumbers roman) e

/-- A Saga enchantment (CR 715). Final chapter is the greatest chapter number
across `chapters` (CR 715.2d). -/
@[irreducible, noinline] def saga (name : String) (manaCost : ManaCost) (oracleText : String)
    (_sacrificeAfter : String) (chapters : Array TriggeredAbility) : CardDef :=
  enchantment name manaCost oracleText
    (subtypes := #[.saga])
    (triggeredAbilities := chapters)

/-- An Aura enchantment (CR 303.4). -/
@[irreducible, noinline] def aura (name : String) (manaCost : ManaCost) (oracleText : String)
    (keywords : Array KeywordAbility := #[])
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[]) : CardDef :=
  enchantment name manaCost oracleText keywords staticAbilities triggeredAbilities
    (subtypes := #[.aura])

/-- An artifact, including Equipment. -/
@[irreducible, noinline] def artifact (name : String) (manaCost : ManaCost) (oracleText : String)
    (subtypes : Array CardSubtype := #[])
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (isToken : Bool := false)
    (keywords : Array KeywordAbility := #[])
    (supertypes : Array Supertype := #[])
    (power : Option Int := none)
    (toughness : Option Int := none)
    (adventure : Option SubFace := none) : CardDef :=
  card name #[.artifact] manaCost subtypes oracleText
    (power := power) (toughness := toughness)
    (keywords := keywords)
    (supertypes := supertypes)
    (staticAbilities := staticAbilities) (triggeredAbilities := triggeredAbilities)
    (activatedAbilities := activatedAbilities)
    (isToken := isToken)
    (adventure := adventure)

/-- An artifact creature, optionally legendary. -/
@[irreducible, noinline] def artifactCreature (name : String) (manaCost : ManaCost) (subtypes : Array CardSubtype)
    (power toughness : Int) (oracleText : String := "")
    (keywords : Array KeywordAbility := #[])
    (supertypes : Array Supertype := #[])
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (activatedAbilities : Array ActivatedAbility := #[])
    (otherFace : Option CardDef := none) : CardDef :=
  card name #[.artifact, .creature] manaCost subtypes oracleText
    (some power) (some toughness) keywords
    supertypes
    (staticAbilities := staticAbilities)
    (triggeredAbilities := triggeredAbilities)
    (activatedAbilities := activatedAbilities)
    (otherFace := otherFace)

/-- A nonbasic land. -/
@[irreducible, noinline] def land (name : String) (oracleText : String)
    (activatedAbilities : Array ActivatedAbility := #[])
    (subtypes : Array CardSubtype := #[])
    (supertypes : Array Supertype := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (staticAbilities : Array StaticAbility := #[]) : CardDef :=
  card name #[.land] (subtypes := subtypes) (oracleText := oracleText)
    (supertypes := supertypes)
    (activatedAbilities := activatedAbilities)
    (triggeredAbilities := triggeredAbilities)
    (staticAbilities := staticAbilities)

/-- A Treasure token (CR 111 / 111.10a). -/
def treasureToken : CardDef :=
  fromOracle [
    "Treasure",
    "Artifact — Treasure",
    "Token",
    "{T}, Sacrifice this token: Add one mana of any color.",
  ]

/-- A 1/1 white Human Soldier creature token. -/
def humanSoldierToken : CardDef :=
  fromOracle [
    "Human Soldier",
    "Creature — Human Soldier",
    "1/1",
    "Color indicator: White",
    "Token",
  ]

/-- A Food token. -/
def foodToken : CardDef :=
  fromOracle [
    "Food",
    "Artifact — Food",
    "Token",
    "{2}, {T}, Sacrifice this token: You gain 3 life.",
  ]

def wolfToken : CardDef :=
  fromOracle [
    "Wolf",
    "Creature — Wolf",
    "2/2",
    "Color indicator: Green",
    "Token",
  ]

def dwarfToken : CardDef :=
  fromOracle [
    "Dwarf",
    "Creature — Dwarf",
    "2/2",
    "Color indicator: Red",
    "Token",
  ]

def bearToken : CardDef :=
  fromOracle [
    "Bear",
    "Creature — Bear",
    "2/2",
    "Color indicator: Green",
    "Token",
  ]

def elfToken : CardDef :=
  fromOracle [
    "Elf",
    "Creature — Elf",
    "1/1",
    "Color indicator: Green",
    "Token",
  ]

/-- An activated ability (CR 602.1). -/
def activated (effect : Effect) (mana : ManaCost := ManaCost.empty)
    (tap : Bool := false) (sacrificeSource : Bool := false)
    (sacrificeAnotherCreatureOrArtifact : Bool := false)
    (timing : ActivationTiming := .instant)
    (activeZones : Array ZoneKind := #[.battlefield])
    (turnLimit? : Option Nat := none)
    (lifetimeLimit? : Option Nat := none)
    (condition? : Option Condition := none)
    (costReductions : Array ActivationCostReduction := #[])
    (tag? : Option ActivationMechanicTag := none)
    (extraModes : Array Effect := #[]) (payLife : Nat := 0)
    (discardSource : Bool := false)
    (sacrificeAnotherSubtype : Option CardSubtype := none)
    (sacrificeAnotherCreature : Bool := false)
    (discardACard : Bool := false)
    (tapAnUntappedCreatureYouControl : Bool := false)
    (removeIndestructibleCounter : Bool := false)
    (sacrificeLegendaryArtifact : Bool := false)
    (discardLegendarySameName : Bool := false)
    (sacrificeArtifact : Bool := false)
    (sacrificeArtifactOrCreature : Bool := false)
    (sacrificeArtifactOrDiscardNonland : Bool := false)
    (removeAnyNumberPlusOne : Bool := false)
    (putStunCounterOnSource : Bool := false)
    (sacrificeEquipmentAttachedToSource : Bool := false) :
    ActivatedAbility :=
  let items : Array CostItem := Id.run do
    let mut out : Array CostItem := #[]
    if !mana.symbols.isEmpty then out := out.push (.mana mana)
    if tap then out := out.push .tapSelf
    if payLife != 0 then out := out.push (.payLife (.const payLife))
    if discardSource then out := out.push (.discard (.exact 1) .self)
    if sacrificeSource then out := out.push (.sacrifice (.exact 1) .self)
    if sacrificeAnotherCreatureOrArtifact then
      out := out ++ CostSpec.sacrificeAnotherCreatureOrArtifactSpec.items
    if sacrificeArtifact && !(sacrificeSource && sacrificeLegendaryArtifact) then
      out := out ++ CostSpec.sacrificeArtifact.items
    if let some t := sacrificeAnotherSubtype then
      out := out ++ (CostSpec.sacrificeAnotherSubtype t).items
    if sacrificeAnotherCreature then
      out := out ++ CostSpec.sacrificeAnotherCreature.items
    if discardACard then out := out ++ CostSpec.discardCard.items
    if sacrificeArtifactOrCreature then
      out := out ++ CostSpec.sacrificeArtifactOrCreature.items
    if sacrificeArtifactOrDiscardNonland then
      out := out ++ CostSpec.sacrificeArtifactOrDiscardNonland.items
    if removeAnyNumberPlusOne then
      out := out.push (.removeCounters .anyNumber (some .plusOnePlusOne) .self)
    if putStunCounterOnSource then
      out := out.push (.putCounters (.const 1) .stun .self)
    if sacrificeEquipmentAttachedToSource then
      out := out ++ CostSpec.sacrificeEquipmentAttached.items
    if tapAnUntappedCreatureYouControl then
      out := out ++ CostSpec.tapUntappedCreature.items
    if removeIndestructibleCounter then
      out := out.push (.removeCounters (.exact 1) (some .indestructible) .self)
    if sacrificeLegendaryArtifact then
      out := out ++ CostSpec.sacrificeLegendaryArtifactSpec.items
    if discardLegendarySameName then
      out := out ++ CostSpec.discardLegendarySameName.items
    return out
  let equipSub? : Option CardSubtype :=
    match tag? with
    | some (.equip (some (.hasSubtype (.literal sub)))) => some sub
    | _ => none
  let isWorthyEquip : Bool :=
    match tag? with
    | some (.equip (some pred)) => pred == ObjectPred.worthy
    | _ => false
  let effLifetime :=
    match lifetimeLimit?, tag? with
    | some n, _ => some n
    | none, some .powerUp | none, some .exhaust => some 1
    | none, _ => none
  let effTurnLimit :=
    match turnLimit?, tag? with
    | some n, _ => some n
    | none, some .boast => some 1
    | none, _ => none
  let effCond :=
    if tag? == some .boast then
      Condition.andOpt condition? (some ActivatedAbility.condSourceAttackedThisTurn)
    else condition?
  let baseEff : Effect :=
    if effect == Effect.attachToTargetCreatureYouControl && (equipSub?.isSome || isWorthyEquip) then
      Effect.equipEffect equipSub? isWorthyEquip
    else effect
  let finalEff : Effect :=
    if extraModes.isEmpty then baseEff
    else { body := .chooseModes { modes := #[baseEff] ++ extraModes } }
  { cost := { items }
    effect := finalEff
    timing
    activeZones
    turnLimit? := effTurnLimit
    lifetimeLimit? := effLifetime
    condition? := effCond
    costReductions
    tag? }

/-- Equip `mana`: attach to target creature you control, only as a sorcery.
`subtype` restricts Equip to that creature type (e.g. Equip Human). -/
def equipAbility (mana : ManaCost) (subtype : Option CardSubtype := none) : ActivatedAbility :=
  activated (Effect.equipEffect subtype false) mana
    (timing := .sorcery)
    (tag? := some (.equip (subtype.map fun s => .hasSubtype (.literal s))))

/-- Equip worthy `mana` (MSH): attach only to a worthy creature. -/
def equipWorthyAbility (mana : ManaCost) : ActivatedAbility :=
  activated (Effect.equipEffect none true) mana
    (timing := .sorcery)
    (tag? := some (.equip (some ObjectPred.worthy)))

/-- Equipment with a standard Equip cost (CR 301.5 / 702.6). -/
@[irreducible, noinline] def equipment (name : String) (manaCost : ManaCost) (oracleText : String)
    (equip : ManaCost)
    (staticAbilities : Array StaticAbility := #[])
    (triggeredAbilities : Array TriggeredAbility := #[])
    (keywords : Array KeywordAbility := #[])
    (supertypes : Array Supertype := #[])
    (subtype : Option CardSubtype := none)
    (moreEquips : Array ActivatedAbility := #[])
    (adventure : Option SubFace := none) : CardDef :=
  artifact name manaCost oracleText
    (subtypes := #[.equipment])
    (keywords := keywords)
    (supertypes := supertypes)
    (staticAbilities := staticAbilities)
    (triggeredAbilities := triggeredAbilities)
    (activatedAbilities :=
      #[equipAbility equip (subtype := subtype)] ++ moreEquips)
    (adventure := adventure)

/-- Typecycling `{cost}`: discard this card from hand, search for a `landType`
card, put it into your hand, then shuffle (CR 702.29). -/
def typecyclingAbility (landType : String) (mana : ManaCost := ManaCost.ofGeneric 1) :
    ActivatedAbility :=
  activated (Effect.searchLandTypeToHand landType) mana
    (activeZones := #[.hand])
    (tag? := some (.cycling (some landType)))
    (discardSource := true)

/-- Adventure characteristics used while the card is a spell (CR 716.2). -/
def adventure (name : String) (manaCost : ManaCost) (_oracleText : String)
    (spellEffect : Effect) (cardType : CardType := .sorcery)
    (additionalCosts : Array AdditionalCostSpec := #[]) : SubFace := {
  kind := .adventure
  name, manaCost, types := #[cardType], subtypes := #[.adventure],
  spellAbility := some { effect := spellEffect, additionalCosts }
}

def grizzlyBears : CardDef :=
  fromOracle [
    "Grizzly Bears",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
  ]

def grayOgre : CardDef :=
  fromOracle [
    "Gray Ogre",
    "{2}{R}",
    "Creature — Ogre",
    "2/2",
  ]

def hillGiant : CardDef :=
  fromOracle [
    "Hill Giant",
    "{3}{R}",
    "Creature — Giant",
    "3/3",
  ]

def canyonMinotaur : CardDef :=
  fromOracle [
    "Canyon Minotaur",
    "{3}{R}",
    "Creature — Minotaur Warrior",
    "3/3",
  ]

def ragingGoblin : CardDef :=
  fromOracle [
    "Raging Goblin",
    "{R}",
    "Creature — Goblin Berserker",
    "1/1",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
  ]

def llanowarElves : CardDef :=
  fromOracle [
    "Llanowar Elves",
    "{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {G}.",
  ]

def crawWurm : CardDef :=
  fromOracle [
    "Craw Wurm",
    "{4}{G}{G}",
    "Creature — Wurm",
    "6/4",
  ]

def centaurCourser : CardDef :=
  fromOracle [
    "Centaur Courser",
    "{2}{G}",
    "Creature — Centaur Warrior",
    "3/3",
  ]

def rumblingBaloth : CardDef :=
  fromOracle [
    "Rumbling Baloth",
    "{2}{G}{G}",
    "Creature — Beast",
    "4/4",
  ]

def giantSpider : CardDef :=
  fromOracle [
    "Giant Spider",
    "{3}{G}",
    "Creature — Spider",
    "2/4",
    "Reach (This creature can block creatures with flying.)",
  ]

def lightningBolt : CardDef :=
  fromOracle [
    "Lightning Bolt",
    "{R}",
    "Instant",
    "Lightning Bolt deals 3 damage to any target.",
  ]

def shock : CardDef :=
  fromOracle [
    "Shock",
    "{R}",
    "Instant",
    "Shock deals 2 damage to any target.",
  ]

def giantGrowth : CardDef :=
  fromOracle [
    "Giant Growth",
    "{G}",
    "Instant",
    "Target creature gets +3/+3 until end of turn.",
  ]

/-- Repeat a card `n` times. -/
def copies (n : Nat) (c : CardDef) : Array CardDef :=
  Array.replicate n c

end Mtg.Engine.Catalog
