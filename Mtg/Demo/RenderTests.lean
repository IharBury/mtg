import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.DemoFixtures
import Mtg.Demo.Render
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.Jumpstart2022
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheBrothersWar
import Mtg.Engine.Catalog.TheBrothersWarCommander
import Mtg.Engine.Catalog.TheBrothersWarTransformers
import Mtg.Engine.Catalog.WildsOfEldraine
import Mtg.Engine.Tests.RealityFractureFixtures
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Demo.Shortcuts

/-! ## Consolidated from `RenderTestsA.lean` -/

section
/-!
# Compile-time tests for console rendering (Part A).
-/

namespace Mtg.Demo.RenderTestsA

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game hiding snapshot
open Mtg.Engine.Tests
open Mtg.Demo.Render

#guard (changedZones started started).isEmpty
#guard (zoneObjectIds started (.hand ⟨0⟩)).size == 7
#guard (zoneObjectIds started (.library ⟨0⟩)).size == 53
#guard (zoneObjectIds started .stack).isEmpty
#guard zoneBlock started .stack == "zone stack (0): (empty)"
#guard zoneBlock started (.library ⟨0⟩) == "zone Chandra's library (53)"

#guard canSeeZoneFaces none (.hand ⟨1⟩)
#guard canSeeZoneFaces (some ⟨0⟩) (.hand ⟨0⟩)
#guard !canSeeZoneFaces (some ⟨0⟩) (.hand ⟨1⟩)
#guard !canSeeZoneFaces none (.library ⟨0⟩)
#guard !canSeeZoneFaces (some ⟨0⟩) (.library ⟨0⟩)
#guard canSeeZoneFaces (some ⟨0⟩) .battlefield
#guard canSeeZoneFaces (some ⟨0⟩) (.graveyard ⟨1⟩)

#guard zoneBlock started (.library ⟨0⟩) (some ⟨0⟩) == "zone Chandra's library (53)"
#guard zoneBlock started (.hand ⟨1⟩) (some ⟨0⟩) == "zone Nissa's hand (7)"
#guard mentions (zoneBlock started (.hand ⟨0⟩) (some ⟨0⟩)) (firstHandCard started ⟨0⟩).name
#guard !mentions (zoneBlock started (.hand ⟨1⟩) (some ⟨0⟩)) (firstHandCard started ⟨1⟩).name
#guard mentions (zoneBlock started (.hand ⟨1⟩)) (firstHandCard started ⟨1⟩).name

#guard mentions (playerBlock started (started.player ⟨1⟩) (some ⟨0⟩)) "Hand (7):"
#guard mentions (playerBlock started (started.player ⟨1⟩) (some ⟨0⟩)) "(hidden)"
#guard !mentions (playerBlock started (started.player ⟨1⟩) (some ⟨0⟩))
  (firstHandCard started ⟨1⟩).name
#guard mentions (playerBlock started (started.player ⟨0⟩) (some ⟨0⟩))
  (firstHandCard started ⟨0⟩).name
#guard mentions (playerBlock started (started.player ⟨0⟩)) "Graveyard (0):"
#guard mentions (playerBlock started (started.player ⟨0⟩)) "  (empty)"
#guard !mentions (playerBlock started (started.player ⟨0⟩)) "Battlefield"
#guard !mentions (playerBlock started (started.player ⟨1⟩)) "Battlefield"
#guard battlefieldBlock started == "Battlefield (0): (empty)"
#guard mentions (snapshot started) (battlefieldBlock started)
#guard ((snapshot started).splitOn "Battlefield").length == 2

#guard mentions (snapshot started (some ⟨0⟩)) "Chandra's view"
#guard !mentions (snapshot started) "view"
#guard mentions (snapshot started (some ⟨0⟩)) (firstHandCard started ⟨0⟩).name
#guard !mentions (snapshot started (some ⟨0⟩)) (firstHandCard started ⟨1⟩).name
#guard mentions (snapshot started) (firstHandCard started ⟨1⟩).name

#guard redactLogLine started ⟨0⟩ "Nissa draws Forest" == "Nissa draws a card"
#guard redactLogLine started ⟨0⟩ "Chandra draws Mountain" == "Chandra draws Mountain"
#guard redactLogLine started ⟨0⟩ "Nissa puts Forest on the bottom of their library" ==
  "Nissa puts a card on the bottom of their library"
#guard redactLogLine started ⟨0⟩ "Nissa puts Forest on top of their library" ==
  "Nissa puts a card on top of their library"
#guard redactLogLine started ⟨0⟩ "Chandra puts Forest on top of their library" ==
  "Chandra puts Forest on top of their library"
-- CR 701.29a / 401.2: Fateseal resolution logs keep card names for the acting player
-- (and their CR 724.4 controller) while redacting them for every other viewer, including
-- the owner of the fatesealed library.
#guard redactLogLine started ⟨0⟩ "Chandra puts Grizzly Bears on top of Nissa's library" ==
  "Chandra puts Grizzly Bears on top of Nissa's library"
#guard redactLogLine started ⟨0⟩ "Chandra puts Grizzly Bears on the bottom of Nissa's library" ==
  "Chandra puts Grizzly Bears on the bottom of Nissa's library"
#guard redactLogLine started ⟨1⟩ "Chandra puts Grizzly Bears on top of Nissa's library" ==
  "Chandra puts a card on top of Nissa's library"
#guard redactLogLine started ⟨1⟩ "Chandra puts Grizzly Bears on the bottom of Nissa's library" ==
  "Chandra puts a card on the bottom of Nissa's library"
#guard
  let gCtrl3 := threeOgreAttacksLiliana.createEffect (.playerControl ⟨0⟩ ⟨1⟩)
  redactLogLine gCtrl3 ⟨0⟩ "Nissa puts Grizzly Bears on top of Liliana's library" ==
    "Nissa puts Grizzly Bears on top of Liliana's library" &&
  redactLogLine gCtrl3 ⟨0⟩ "Nissa puts Grizzly Bears on the bottom of Liliana's library" ==
    "Nissa puts Grizzly Bears on the bottom of Liliana's library" &&
  redactLogLine gCtrl3 ⟨1⟩ "Nissa puts Grizzly Bears on top of Liliana's library" ==
    "Nissa puts Grizzly Bears on top of Liliana's library" &&
  redactLogLine gCtrl3 ⟨2⟩ "Nissa puts Grizzly Bears on top of Liliana's library" ==
    "Nissa puts a card on top of Liliana's library" &&
  redactLogLine gCtrl3 ⟨2⟩ "Nissa puts Grizzly Bears on the bottom of Liliana's library" ==
    "Nissa puts a card on the bottom of Liliana's library" &&
  redactLogLine gCtrl3 ⟨0⟩ "Nissa puts Forest on top of their library" ==
    "Nissa puts Forest on top of their library" &&
  redactLogLine gCtrl3 ⟨0⟩ "Nissa puts Forest on the bottom of their library" ==
    "Nissa puts Forest on the bottom of their library" &&
  redactLogLine gCtrl3 ⟨2⟩ "Nissa puts Forest on top of their library" ==
    "Nissa puts a card on top of their library"
#guard redactLogLine started ⟨0⟩ "Nissa puts Forest onto the battlefield tapped" ==
  "Nissa puts Forest onto the battlefield tapped"
#guard (newLog started 0 (some ⟨0⟩)).any (· == "Nissa draws a card")
#guard !(newLog started 0 (some ⟨0⟩)).any (fun s =>
  s.startsWith "Nissa draws " && s != "Nissa draws a card")
#guard (newLog started 0).any (fun s =>
  s.startsWith "Nissa draws " && s != "Nissa draws a card")

#guard (zoneObjectIds drawnOnce (.hand ⟨0⟩)).size == 8
#guard (zoneObjectIds drawnOnce (.library ⟨0⟩)).size == 52
#guard (changedZones started drawnOnce).contains (.hand ⟨0⟩)
#guard (changedZones started drawnOnce).contains (.library ⟨0⟩)
#guard !(changedZones started drawnOnce).contains .battlefield
#guard !(changedZones started drawnOnce).contains .stack
#guard zoneBlock drawnOnce (.hand ⟨1⟩) (some ⟨0⟩) == "zone Nissa's hand (7)"
#guard mentions (zoneBlock drawnOnce (.hand ⟨0⟩) (some ⟨0⟩)) (firstHandCard drawnOnce ⟨0⟩).name
#guard (zoneBlock drawnOnce (.hand ⟨0⟩) (some ⟨0⟩)).startsWith "zone Chandra's hand (8):"

-- Occupants are unchanged, but the land is now tapped, so the battlefield
-- must reprint (the demo shows the land as tapped).
#guard (zoneObjectIds withMountain .battlefield) == (zoneObjectIds tappedMountain .battlefield)
#guard battlefieldView withMountain != battlefieldView tappedMountain
#guard (zoneBlock withMountain .battlefield) != (zoneBlock tappedMountain .battlefield)
#guard (changedZones withMountain tappedMountain).contains .battlefield
#guard (changedZones withMountain withMountain).isEmpty
#guard (changedManaPools withMountain tappedMountain).size == 1
#guard (changedManaPools withMountain tappedMountain).any (fun pl =>
  pl.id == ⟨0⟩ && !pl.manaPool.isEmpty)
#guard manaLine (tappedMountain.player ⟨0⟩) == "Chandra — mana {R}×1"

def mountainLine (g : Game) : String :=
  objectLine g (lastPermanent g)

#guard mountainLine withMountain ==
  s!"{(lastPermanent withMountain).id} Mountain {withMountain.typeLine (lastPermanent withMountain)} (\{T}: Add \{R}.) (owned by Chandra, controlled by Chandra)"
#guard mentions (mountainLine withMountain) "Land"
#guard mentions (mountainLine withMountain) "{T}: Add {R}"
-- Tokens are marked so a token copy is not mistaken for the card it copies.
#guard
  let g := doriTreasure
  let treasure := namedPermanent g "Treasure"
  let line := objectLine g treasure
  treasure.printed.isToken &&
    treasure.nameWithToken == "Treasure (token)" &&
    line.startsWith s!"{treasure.id} Treasure (token) " &&
    mentions line "Artifact — Treasure" &&
    objectRef g treasure.id == s!"{treasure.id} Treasure (token)" &&
    zoneLine g .battlefield treasure.id == line &&
    mentions (printedCardLine treasure) "Treasure (token)" &&
    mentions (battlefieldBlock g) "Treasure (token)" &&
    mentions (snapshot g) "Treasure (token)" &&
    g.log.any (fun s => mentions s "creates Treasure (token)") &&
    !mentions (mountainLine withMountain) "(token)"
#guard
  let host := namedPermanent bearsBlockOgre "Grizzly Bears"
  let (g, tok) := bearsBlockOgre.createToken ⟨1⟩ host.printed
  let face := printedCardLine tok
  tok.printed.isToken &&
    tok.name == "Grizzly Bears" &&
    tok.nameWithToken == "Grizzly Bears (token)" &&
    mentions (objectLine g tok) "Grizzly Bears (token)" &&
    mentions (objectLine g tok) (bearsBlockOgre.typeLine host) &&
    !mentions (objectLine bearsBlockOgre host) "(token)" &&
    face.startsWith s!"{tok.id} Grizzly Bears (token) " &&
    mentions face "{1}{G}" &&
    mentions face "Creature — Bear" &&
    mentions face "2/2" &&
    !mentions (printedCardLine host) "(token)" &&
    mentions (waitingTriggerLine g {
      controller := ⟨1⟩, source := tok,
      ability := .onEnterCreateTokens .treasure 1 }) "Grizzly Bears (token)" &&
    g.log.any (fun s => mentions s "creates Grizzly Bears (token)")
-- Hands print the card summary; lands have no mana cost, so not `{0}`.
#guard
  match (started.handObjects ⟨0⟩).find? (·.printed.isLand) with
  | some o =>
    let line := handLine started o.id
    mentions line o.name &&
      mentions line "Basic Land" &&
      !mentions line "{0}"
  | none => false
#guard mentions (handLine boltSetup boltInHand.id) "{R}"
#guard mentions (handLine boltSetup boltInHand.id) "Lightning Bolt"
-- Graveyard and exile print the same Oracle face as hand: mana cost, type
-- line, and creature P/T (not only name and abilities).
#guard
  let g := addToGraveyard started llanowarElves ⟨0⟩
  let elf := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  let line := printedCardLine elf
  mentions line "{G}" &&
    mentions line "Creature — Elf Druid" &&
    mentions line "1/1" &&
    zoneLine g (.graveyard ⟨0⟩) elf.id == line &&
    mentions (playerBlock g (g.player ⟨0⟩)) line &&
    mentions (zoneBlock g (.graveyard ⟨0⟩)) line
#guard
  let g := addToGraveyard started lightningBolt ⟨0⟩
  let bolt := namedGraveyardCard g ⟨0⟩ "Lightning Bolt"
  let line := zoneLine g (.graveyard ⟨0⟩) bolt.id
  mentions line "{R}" && mentions line "Instant" &&
    mentions (playerBlock g (g.player ⟨0⟩)) line
#guard
  let g := addToGraveyard started mountain ⟨0⟩
  let land := namedGraveyardCard g ⟨0⟩ "Mountain"
  let line := zoneLine g (.graveyard ⟨0⟩) land.id
  mentions line "Basic Land — Mountain" && !mentions line "{0}"
-- A token that has ceased to exist leaves no graveyard line, including no
-- leftover id rendered as "(missing)" (CR 111.7 / 704.5d).
#guard
  let g := tokenInGraveyardCeases
  let block := zoneBlock g (.graveyard ⟨0⟩)
  let player := playerBlock g (g.player ⟨0⟩)
  mentions block "Lightning Bolt" &&
    !mentions block "Human Soldier" &&
    !mentions block "(missing)" &&
    !mentions player "(missing)" &&
    !mentions (snapshot g) "(missing)" &&
    (g.player ⟨0⟩).graveyard.size == 1
#guard
  let g := insertObject started grizzlyBears ⟨0⟩ .exile
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears") with
  | none => false
  | some bears =>
    let line := exileLine g bears
    mentions line "{1}{G}" &&
      mentions line "Creature — Bear" &&
      mentions line "2/2" &&
      zoneLine g .exile bears.id == line &&
      mentions (zoneBlock g .exile) line &&
      mentions (snapshot g) line
-- Ungrouped lines still name owner and controller. Grouped battlefield
-- listings omit them when they match the controller heading.
#guard !mentions (zoneBlock withMountain .battlefield) "owned by"
#guard !mentions (zoneBlock withMountain .battlefield) "controlled by"
#guard !mentions (snapshot withMountain) "owned by"
#guard !mentions (snapshot withMountain) "controlled by"
#guard mentions (mountainLine tappedMountain) "(tapped)"
#guard mentions (mountainLine tappedMountain)
  "(owned by Chandra, controlled by Chandra)"

#guard (zoneObjectIds tappedMountain .battlefield) == (zoneObjectIds afterUntapStep .battlefield)
#guard battlefieldView tappedMountain != battlefieldView afterUntapStep
#guard (zoneBlock tappedMountain .battlefield) != (zoneBlock afterUntapStep .battlefield)
#guard (changedZones tappedMountain afterUntapStep).contains .battlefield
#guard !mentions (mountainLine afterUntapStep) "(tapped)"

/- Summoning sickness (CR 302.6) prints on battlefield creatures, like tapped. -/
#guard
  let g := insertObject started llanowarElves ⟨0⟩ .battlefield (some ⟨0⟩)
  let o := lastPermanent g
  g.hasSummoningSickness o &&
    mentions (objectLine g o) "(summoning sickness)" &&
    mentions (zoneBlock g .battlefield) "(summoning sickness)" &&
    mentions (battlefieldBlock g) "(summoning sickness)" &&
    mentions (snapshot g) "(summoning sickness)"

-- A creature that has been under control since the turn began does not print it.
#guard !mentions (objectLine withElves (lastPermanent withElves)) "(summoning sickness)"
#guard !mentions (playerBlock withElves (withElves.player ⟨0⟩)) "(summoning sickness)"

-- Haste overrides the restriction, so a newly entered Goblin does not print it.
#guard
  let g := insertObject started ragingGoblin ⟨0⟩ .battlefield (some ⟨0⟩)
  let o := lastPermanent g
  o.status.summoningSick &&
    !g.hasSummoningSickness o &&
    mentions (objectLine g o) "haste" &&
    !mentions (objectLine g o) "(summoning sickness)"

-- Non-creatures never print it, even if the status flag is set.
#guard
  let g := insertObject started mountain ⟨0⟩ .battlefield (some ⟨0⟩)
  let o := lastPermanent g
  o.status.summoningSick &&
    !g.isCreature o &&
    !mentions (objectLine g o) "(summoning sickness)"

-- Tapped and summoning-sick print as adjacent status markers.
#guard
  let g := insertObject started llanowarElves ⟨0⟩ .battlefield (some ⟨0⟩)
    { tapped := true, summoningSick := true }
  let line := objectLine g (lastPermanent g)
  mentions line "(tapped)" && mentions line "(summoning sickness)" &&
    mentions line "(tapped) (summoning sickness)"

-- Starting the controller's next turn clears sickness; occupants stay put, but the battlefield reprints.
#guard
  let before := insertObject started llanowarElves ⟨0⟩ .battlefield (some ⟨0⟩)
  let after := before.startNextTurn.startNextTurn
  let o := lastPermanent after
  (zoneObjectIds before .battlefield) == (zoneObjectIds after .battlefield) &&
    battlefieldView before != battlefieldView after &&
    (changedZones before after).contains .battlefield &&
    !after.hasSummoningSickness o &&
    !mentions (objectLine after o) "(summoning sickness)"

-- A creature that entered this turn via the stack prints the marker.
#guard
  let g := pathmakerEntered
  let o := namedPermanent g "Mirkwood Pathmaker"
  g.hasSummoningSickness o &&
    mentions (objectLine g o) "(summoning sickness)" &&
    mentions (zoneBlock g .battlefield) "(summoning sickness)"

-- An enchantment that became a creature the turn it entered is also sick.
#guard
  let g := hospitalityEnteredThisTurn
  let o := namedPermanent g "Beorn's Hospitality"
  g.isCreature o && o.status.summoningSick &&
    mentions (objectLine g o) "(summoning sickness)"

-- The same animation after the permanent has already been in play is not sick.
#guard
  let g := animatedHospitality
  let o := namedPermanent g "Beorn's Hospitality"
  g.isCreature o && !o.status.summoningSick &&
    !mentions (objectLine g o) "(summoning sickness)"

-- Stack objects are not battlefield creatures; they do not print the marker.
#guard mentions
  (objectLine guideEntered (namedPermanent guideEntered "Galadhrim Guide"))
  "(summoning sickness)"
#guard !mentions (stackBlock guideEntered) "(summoning sickness)"

#guard mountainLine stolenMountain ==
  s!"{(lastPermanent stolenMountain).id} Mountain {stolenMountain.typeLine (lastPermanent stolenMountain)} (\{T}: Add \{R}.) (owned by Chandra, controlled by Nissa)"
-- Grouped under Nissa: owner differs, so it is printed; controller matches.
-- The shared battlefield is not listed under either player block.
#guard !mentions (playerBlock stolenMountain (stolenMountain.player ⟨0⟩)) "Battlefield"
#guard !mentions (playerBlock stolenMountain (stolenMountain.player ⟨1⟩)) "Battlefield"
#guard mentions (zoneBlock stolenMountain .battlefield)
  "(owned by Chandra)"
#guard !mentions (zoneBlock stolenMountain .battlefield) "controlled by"
#guard mentions (battlefieldBlock stolenMountain) "(owned by Chandra)"
#guard !mentions (battlefieldBlock stolenMountain) "controlled by"
#guard mentions (snapshot stolenMountain)
  "(owned by Chandra)"
#guard !mentions (snapshot stolenMountain) "controlled by"

#guard (zoneObjectIds withMountain .battlefield) == (zoneObjectIds afterControlChange .battlefield)
#guard battlefieldView withMountain != battlefieldView afterControlChange
#guard (changedZones withMountain afterControlChange).contains .battlefield
#guard mentions (objectLine afterControlChange (lastPermanent afterControlChange))
  "(owned by Chandra, controlled by Nissa)"
#guard mentions (objectLine afterControlChange (lastPermanent afterControlChange)
  (some (some ⟨1⟩))) "(owned by Chandra)"
#guard !mentions (objectLine afterControlChange (lastPermanent afterControlChange)
  (some (some ⟨1⟩))) "controlled by"

/- The shared battlefield listing is grouped by controller (CR 110.2). -/
#guard zoneBlock started .battlefield == "zone battlefield (0): (empty)"
#guard battlefieldBlock started == "Battlefield (0): (empty)"

#guard
  let m := lastPermanent withMountain
  let grouped :=
    s!"Chandra:\n    {objectLine withMountain m (some (some ⟨0⟩))}"
  zoneBlock withMountain .battlefield == s!"zone battlefield (1):\n  {grouped}" &&
    battlefieldBlock withMountain == s!"Battlefield (1):\n  {grouped}" &&
    mentions (snapshot withMountain) (battlefieldBlock withMountain) &&
    ((snapshot withMountain).splitOn "Battlefield").length == 2 &&
    !mentions (playerBlock withMountain (withMountain.player ⟨0⟩)) "Battlefield"

#guard
  let m := lastPermanent stolenMountain
  let grouped :=
    s!"Nissa:\n    {objectLine stolenMountain m (some (some ⟨1⟩))}"
  zoneBlock stolenMountain .battlefield == s!"zone battlefield (1):\n  {grouped}" &&
    battlefieldBlock stolenMountain == s!"Battlefield (1):\n  {grouped}"

#guard
  let forestP := (mixedControllers.permanentsOf ⟨0⟩)[0]!
  let mountainP := (mixedControllers.permanentsOf ⟨1⟩)[0]!
  let grouped :=
    s!"Chandra:\n    {objectLine mixedControllers forestP (some (some ⟨0⟩))}\n  Nissa:\n    {objectLine mixedControllers mountainP (some (some ⟨1⟩))}"
  forestP.name == "Forest" && mountainP.name == "Mountain" &&
    zoneBlock mixedControllers .battlefield == s!"zone battlefield (2):\n  {grouped}" &&
    battlefieldBlock mixedControllers == s!"Battlefield (2):\n  {grouped}" &&
    mentions (snapshot mixedControllers) (battlefieldBlock mixedControllers) &&
    ((snapshot mixedControllers).splitOn "Battlefield").length == 2

#guard
  let m := lastPermanent uncontrolledPermanent
  let grouped :=
    s!"(no controller):\n    {objectLine uncontrolledPermanent m (some none)}"
  zoneBlock uncontrolledPermanent .battlefield == s!"zone battlefield (1):\n  {grouped}" &&
    battlefieldBlock uncontrolledPermanent == s!"Battlefield (1):\n  {grouped}"

-- Owner still prints under the no-controller heading; "no controller" does not
-- repeat on the permanent line.
#guard mentions (zoneBlock uncontrolledPermanent .battlefield) "(owned by Chandra)"
#guard !mentions (objectLine uncontrolledPermanent (lastPermanent uncontrolledPermanent)
  (some none)) "no controller"
#guard !mentions (objectLine withMountain (lastPermanent withMountain) (some (some ⟨0⟩)))
  "owned by"
#guard !mentions (objectLine mixedControllers
  ((mixedControllers.permanentsOf ⟨0⟩)[0]!) (some (some ⟨0⟩))) "owned by"
#guard mentions (objectLine mixedControllers
  ((mixedControllers.permanentsOf ⟨1⟩)[0]!) (some (some ⟨1⟩))) "(owned by Chandra)"

#guard mentions (objectLine withGoblin (lastPermanent withGoblin)) "haste"
#guard mentions (battlefieldBlock withGoblin) "haste"
#guard mentions (snapshot withGoblin) "haste"
#guard mentions (objectLine withElves (lastPermanent withElves)) "{T}: Add {G}"
#guard mentions (objectLine withSpider (lastPermanent withSpider)) "reach"
#guard mentions (objectLine withAttercop (lastPermanent withAttercop)) "deathtouch"
#guard mentions (objectLine withAttercop (lastPermanent withAttercop)) "a land you control enters"
#guard mentions (zoneLine withAttercop .battlefield (lastPermanent withAttercop).id)
  "a land you control enters"
#guard mentions (objectLine withWarg (lastPermanent withWarg)) "deathtouch"
#guard mentions (objectLine withWarg (lastPermanent withWarg)) "power 4 or greater"
#guard mentions (objectLine withWarg (lastPermanent withWarg)) "gain 2 life"
#guard mentions (objectLine withGollum (lastPermanent withGollum)) "menace"
#guard !mentions (objectLine withGollum (lastPermanent withGollum)) "can't be blocked except"
#guard mentions (objectLine withCrusher (lastPermanent withCrusher)) "trample"
#guard mentions (objectLine withCrusher (lastPermanent withCrusher)) "can't block unless"

#guard (zoneObjectIds nissaEnd .battlefield) == (zoneObjectIds chandraTurn3 .battlefield)
#guard battlefieldView nissaEnd != battlefieldView chandraTurn3
#guard (changedZones nissaEnd chandraTurn3).contains .battlefield
#guard mentions (zoneBlock nissaEnd .battlefield) "(tapped)"
#guard !mentions (zoneBlock chandraTurn3 .battlefield) "(tapped)"

#guard (changedLifeTotals started started).isEmpty
#guard (changedLifeTotals started afterDraw).isEmpty
#guard lifeLine (started.player ⟨0⟩) == "Chandra — life 20"
#guard lifeLine (started.player ⟨1⟩) == "Nissa — life 20"
#guard (changedLifeTotals started afterBolt).size == 1
#guard (changedLifeTotals started afterBolt).any (fun pl => pl.id == ⟨1⟩ && pl.life == 17)
#guard lifeLine (afterBolt.player ⟨1⟩) == "Nissa — life 17"
#guard mentions (playerBlock afterBolt (afterBolt.player ⟨1⟩)) "life 17"

#guard (changedLifeTotals attackingGoblin afterCombatDamage).size == 1
#guard (changedLifeTotals attackingGoblin afterCombatDamage).any (fun pl =>
  pl.id == ⟨1⟩ && pl.life == 19)
#guard lifeLine (afterCombatDamage.player ⟨1⟩) == "Nissa — life 19"
#guard (changedZones attackingGoblin afterCombatDamage).isEmpty

#guard mentions (header proposedBolt) "choose targets (CR 601.2c"
#guard mentions (header targetedBolt) "activate mana abilities (CR 601.2g)"
#guard pendingCostLine proposedBolt == none
#guard pendingCostNotation targetedBolt == some "{R}"
#guard pendingCostLine targetedBolt == some "Cost: {R}"
#guard mentions (header targetedBolt) "cost {R}"
#guard mentions (snapshot targetedBolt) "Cost: {R}"
#guard pendingCostLine tappedForBolt == some "Cost: {R}"
#guard (changedZones boltSetup proposedBolt).contains (.hand ⟨0⟩)
#guard (changedZones boltSetup proposedBolt).contains .stack
#guard mentions (stackBlock proposedBolt) "deals 3 damage"
#guard mentions (stackBlock proposedBolt) (toString proposedBolt.stack.back!.objectId)
#guard mentions (snapshot proposedBolt) (toString proposedBolt.stack.back!.objectId)
#guard !mentions (stackBlock proposedBolt) "*targeting"
#guard !mentions (stackBlock proposedBolt) "*no target"
#guard mentions (stackBlock targetedBolt) "*targeting Nissa*"
#guard mentions (zoneBlock targetedBolt .stack) "*targeting Nissa*"
#guard mentions (snapshot targetedBolt) "*targeting Nissa*"
#guard mentions (stackBlock paidBolt) "*targeting Nissa*"
#guard (zoneObjectIds proposedBolt .stack) == (zoneObjectIds targetedBolt .stack)
#guard stackView proposedBolt != stackView targetedBolt
#guard (changedZones proposedBolt targetedBolt).contains .stack
#guard !(changedZones targetedBolt targetedBolt).contains .stack
#guard !mentions (header paidBolt) "activate mana abilities"
#guard pendingCostLine paidBolt == none
#guard !mentions (snapshot paidBolt) "Cost: {R}"

-- The demo names the attacker a blocker is assigned to (CR 509.1a).
#guard
  let g := bearsBlockOgre
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  objectLine g bears ==
    s!"{bears.id} Grizzly Bears {g.typeLine bears} {g.power bears}/{g.toughness bears} (owned by Nissa, controlled by Nissa) *blocking {ogre.id} Gray Ogre*" &&
  mentions (zoneBlock g .battlefield) s!"*blocking {ogre.id} Gray Ogre*" &&
  mentions (battlefieldBlock g) s!"*blocking {ogre.id} Gray Ogre*" &&
  mentions (snapshot g) s!"*blocking {ogre.id} Gray Ogre*" &&
  mentions (objectLine g ogre) "*attacking Nissa, blocked*"
#guard !mentions
  (objectLine readyToDeclareBlockers (namedPermanent readyToDeclareBlockers "Grizzly Bears"))
  "*blocking"

#guard mentions (header giantReadyToAssign) "assign combat damage (CR 510.1c"
#guard mentions (header bearsBlockingTwoOgresReady) "assign combat damage (CR 510.1d"
#guard mentions (header twoBofursSBA) "legend rule"
#guard mentions (header twoBofursSBA) "704.5j"
#guard mentions (header twoBofursSBA) "Bofur, Reliable Guardian"
#guard
  match legendRuleBlock twoBofursSBA with
  | some s => mentions s "Bofur, Reliable Guardian" && mentions s "704.5j"
  | none => false
#guard mentions (snapshot twoBofursSBA) "chooses which Bofur, Reliable Guardian to keep"
#guard mentions (header twoAttercopsLandPending) "choose trigger order (CR 603.3b"
#guard mentions (header twoAttercopsLandPending) "Chandra"
#guard
  let wts := twoAttercopsLandPending.waitingTriggersOf ⟨0⟩
  wts.size == 2 &&
    waitingTriggerLine twoAttercopsLandPending wts[0]! ==
      s!"{wts[0]!.source.id} Attercop Whenever a land you control enters, this permanent gets +1/+1 until end of turn."
#guard
  match triggerOrderBlock twoAttercopsLandPending with
  | some s =>
    let ids := twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩
    mentions s "Attercop" && mentions s "CR 603.3b" && mentions s "Whenever a land you control enters" &&
      mentions s "Whenever a land you control enters" &&
      mentions s "+1/+1 until end of turn" &&
      mentions s (toString ids[0]!) && mentions s (toString ids[1]!)
  | none => false
#guard mentions (snapshot twoAttercopsLandPending)
  "chooses the order of triggered abilities (CR 603.3b)"
#guard
  let ids := twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩
  mentions (snapshot twoAttercopsLandPending) (toString ids[0]!) &&
    mentions (snapshot twoAttercopsLandPending) "Whenever a land you control enters"
#guard (triggerOrderBlock attercopLandPlayed).isNone
#guard
  let g := addPermanent afterDraw attercop ⟨0⟩ ⟨0⟩
  let g := addPermanent g beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  match triggerOrderBlock g with
  | some s =>
    mentions s "Attercop" && mentions s "Beorn's Hospitality" &&
      mentions s "this permanent gets +1/+1 until end of turn" &&
      mentions s "put a +1/+1 counter on target creature you control"
  | none => false
#guard
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  let line := combatDamageSourceLine g giant true
  let block := combatDamageAssignmentBlock g
  line ==
    s!"{giant.id} Hill Giant assigns 3; legal: {elves[0]!.id} Llanowar Elves, {elves[1]!.id} Llanowar Elves" &&
    block == some (s!"Assign combat damage:\n  {line}") &&
    mentions (snapshot g) "Assign combat damage:" &&
    mentions (snapshot g) "Hill Giant assigns 3" &&
    mentions (snapshot g) (toString elves[0]!.id) &&
    mentions (snapshot g) (toString elves[1]!.id)
#guard
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  let g := g.createEffect (.keywordsUntilEot giant.id #[Keyword.trample])
  let giant := namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  combatDamageSourceLine g giant true ==
    s!"{giant.id} Hill Giant assigns 3; legal: {elves[0]!.id} Llanowar Elves, {elves[1]!.id} Llanowar Elves, Nissa"
#guard
  let g := bearsBlockingTwoOgresReady
  let bears := namedPermanent g "Grizzly Bears"
  let ogres := g.battlefield.filter (fun o => o.name == "Gray Ogre")
  let line := combatDamageSourceLine g bears false
  line ==
    s!"{bears.id} Grizzly Bears assigns 2; legal: {ogres[0]!.id} Gray Ogre, {ogres[1]!.id} Gray Ogre" &&
    combatDamageAssignmentBlock g == some (s!"Assign combat damage:\n  {line}") &&
    mentions (snapshot g) "Grizzly Bears assigns 2"
#guard (combatDamageAssignmentBlock readyToDeclareBlockers).isNone
#guard !mentions (snapshot readyToDeclareBlockers) "Assign combat damage:"
#guard
  let g := giantReadyToAssign
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  let (g, _) := g.move elves[0]!.id (.graveyard ⟨1⟩) none
  let (g, _) := g.move elves[1]!.id (.graveyard ⟨1⟩) none
  let giant := namedPermanent g "Hill Giant"
  combatDamageToAssign g giant true == 0 &&
    combatDamageSourceLine g giant true ==
      s!"{giant.id} Hill Giant assigns no combat damage (no remaining blockers)"
#guard
  let g := bearsBlockingTwoOgresReady
  let ogres := g.battlefield.filter (fun o => o.name == "Gray Ogre")
  let (g, _) := g.move ogres[0]!.id (.graveyard ⟨0⟩) none
  let (g, _) := g.move ogres[1]!.id (.graveyard ⟨0⟩) none
  let bears := namedPermanent g "Grizzly Bears"
  combatDamageSourceLine g bears false ==
    s!"{bears.id} Grizzly Bears assigns no combat damage (not blocking any creatures)"

#guard
  let g := goblinBlockedByBears
  let goblin := namedPermanent g "Battle-Scarred Goblin"
  mentions (objectLine g goblin) "*attacking Nissa, blocked*" &&
    !mentions (objectLine goblinDeclaredAttacker (namedPermanent goblinDeclaredAttacker
      "Battle-Scarred Goblin")) "*blocked"

-- The demo names who an attacker is attacking (CR 508.1).
#guard
  mentions (objectLine onlyBearsAttack (namedPermanent onlyBearsAttack "Grizzly Bears"))
    "*attacking Nissa*" &&
    !mentions (objectLine onlyBearsAttack (namedPermanent onlyBearsAttack "Grizzly Bears"))
      "blocked"
#guard
  mentions (objectLine threeOgreAttacksLiliana
      (namedPermanent threeOgreAttacksLiliana "Gray Ogre"))
    "*attacking Liliana*"
#guard
  let ogres := threeSplitAttack.battlefield.filter (·.name == "Gray Ogre")
  mentions (objectLine threeSplitAttack ogres[0]!) "*attacking Nissa*" &&
    mentions (objectLine threeSplitAttack ogres[1]!) "*attacking Liliana*"

#guard (changedManaPools started started).isEmpty
#guard (changedManaPools started afterDraw).isEmpty
#guard manaLine (started.player ⟨0⟩) == "Chandra — mana {}"
#guard manaLine (started.player ⟨1⟩) == "Nissa — mana {}"
#guard mentions (playerBlock tappedMountain (tappedMountain.player ⟨0⟩)) "mana {R}×1"

-- Paying a mana cost (CR 601.2h) spends the pool; the demo reprints the new
-- contents.
#guard (changedManaPools proposedBolt tappedForBolt).size == 1
#guard manaLine (tappedForBolt.player ⟨0⟩) == "Chandra — mana {R}×1"
#guard (changedManaPools tappedForBolt paidBolt).size == 1
#guard (changedManaPools tappedForBolt paidBolt).any (fun pl =>
  pl.id == ⟨0⟩ && pl.manaPool.isEmpty)
#guard manaLine (paidBolt.player ⟨0⟩) == "Chandra — mana {}"

#guard (changedManaPools tappedMountain emptiedPool).size == 1
#guard (changedManaPools tappedMountain emptiedPool).any (fun pl =>
  pl.id == ⟨0⟩ && pl.manaPool.isEmpty)
#guard manaLine (emptiedPool.player ⟨0⟩) == "Chandra — mana {}"

#guard mentions (header afterChandraMulligan) "on the bottom"
#guard (changedZones afterChandraMulligan afterChandraBottoms).contains (.hand ⟨0⟩)
#guard (changedZones afterChandraMulligan afterChandraBottoms).contains (.library ⟨0⟩)
#guard mentions (header drawnHands) "CR 103.5"

#guard (changedZones baubleReady proposedBauble).contains .stack
#guard mentions (stackBlock proposedBauble) "Search your library"
#guard mentions (zoneBlock proposedBauble .stack) "Search your library"
#guard pendingCostNotation proposedBauble == some "{2}, {T}, Sacrifice"
#guard pendingCostLine proposedBauble == some "Cost: {2}, {T}, Sacrifice"
#guard mentions (header proposedBauble) "cost {2}, {T}, Sacrifice"
#guard mentions (snapshot proposedBauble) "Cost: {2}, {T}, Sacrifice"
#guard pendingCostLine tappedTwiceForBauble == some "Cost: {2}, {T}, Sacrifice"
#guard pendingCostLine paidBauble == none

/- Stacked abilities from a multi-ability card omit sibling Oracle lines. -/
#guard
  let c := card "Silent Siege" #[.creature]
    (oracleText := "Trample\nOther Orcs and Goblins you control have trample.\nWhenever this creature attacks, it gets +X/+0 until end of turn, where X is the greatest power among creatures you control.")
    (keywords := #[Keyword.trample])
    (staticAbilities := #[.otherCreaturesHaveTrample #[.orc, .goblin]])
    (triggeredAbilities := #[.onAttackPumpByGreatestPower])
  let t := TriggeredAbility.toNotation .onAttackPumpByGreatestPower
  textForStackedAbility c t == t &&
    !mentions (textForStackedAbility c t) "Other Orcs and Goblins"

/- A card with a single leftover Oracle ability keeps that printed wording. -/
#guard
  let c := artifact "Silent Bauble" ManaCost.empty
    "{2}, {T}, Sacrifice this artifact: Search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  mentions (textForStackedAbility c (Effect.toNotation (Effect.searchBasicLandTapped)))
    "Search your library"

#guard (changedZones tappedTwiceForBauble paidBauble).contains .battlefield
#guard (changedZones tappedTwiceForBauble paidBauble).contains (.graveyard ⟨0⟩)
#guard (paidBauble.player ⟨0⟩).graveyard.any (fun id =>
  let line := zoneLine paidBauble (.graveyard ⟨0⟩) id
  mentions line "Search your library" &&
    mentions line "{1}" &&
    mentions line "Artifact")

#guard (changedZones paidBauble resolvedBauble).contains .battlefield
#guard (changedZones paidBauble resolvedBauble).contains (.library ⟨0⟩)

#guard mentions (header paidHunter) "sacrifice a creature or artifact"
#guard pendingCostNotation proposedHunter == some "Sacrifice another creature or artifact"
#guard pendingCostLine proposedHunter == some "Cost: Sacrifice another creature or artifact"
#guard mentions (header proposedHunter) "cost Sacrifice another creature or artifact"
#guard pendingCostLine paidHunter == none
#guard (changedZones hunterReady activatedHunter).contains .stack
#guard (changedZones hunterReady activatedHunter).contains .battlefield
#guard (changedZones hunterReady activatedHunter).contains (.graveyard ⟨0⟩)

#guard mentions (header paidClub) "sacrifice a creature or artifact"
#guard mentions (header bladeMustSac) "sacrifice a creature (Nissa)"
#guard !mentions (header bladeMustSac) "artifact"
#guard pendingCostNotation targetedClub == some "{1}{R}, Sacrifice an artifact or creature"
#guard pendingCostLine targetedClub == some "Cost: {1}{R}, Sacrifice an artifact or creature"
#guard mentions (header targetedClub) "cost {1}{R}, Sacrifice an artifact or creature"
#guard pendingCostLine paidClub == none
#guard (changedZones clubReady castClub).contains .stack
#guard (changedZones clubReady castClub).contains .battlefield
#guard (changedZones clubReady castClub).contains (.graveyard ⟨0⟩)

#guard (changedZones activatedHunter resolvedHunter).contains .exile
#guard (changedZones activatedHunter resolvedHunter).contains (.library ⟨0⟩)
#guard mentions (snapshot resolvedHunter) "may be played by Chandra"
#guard mentions (zoneBlock resolvedHunter .exile) "may be played by Chandra"
#guard mentions (zoneBlock resolvedHunter .exile) "{R}"
#guard mentions (zoneBlock resolvedHunter .exile) "Instant"
-- Exile listings print the Oracle face (mana cost, type line, P/T) whether or
-- not someone may play the card. `exilePlayManaCost` is still empty without a
-- play permission.
#guard exilePlayManaCost resolvedHunter (exiledBolt resolvedHunter) == "{R}"
#guard exilePlayManaCost resolvedHunterLand (exiledMountain resolvedHunterLand) == ""
#guard exilePlayManaCost resolvedSpewFlame (exiledSmaug resolvedSpewFlame) == "{5}{R}{R}"
#guard exilePlayManaCost resolvedTillAndTend (exiledBeorn resolvedTillAndTend) == "{4}{G}"
#guard
  let o := exiledBolt resolvedHunter
  zoneLine resolvedHunter .exile o.id ==
    s!"{o.id} Lightning Bolt \{R} Instant This permanent deals 3 damage to any target. (may be played by Chandra)"
#guard !mentions (zoneLine resolvedHunter .exile (exiledBolt resolvedHunter).id)
  "without paying its mana cost"
#guard
  let o := exiledMountain resolvedHunterLand
  let line := zoneLine resolvedHunterLand .exile o.id
  mentions line "may be played by Chandra" &&
    mentions line "Basic Land — Mountain" &&
    !mentions line "{0}"
#guard
  let line := zoneLine resolvedSpewFlame .exile (exiledSmaug resolvedSpewFlame).id
  mentions line "{5}{R}{R}" &&
    mentions line "Legendary Creature — Dragon" &&
    mentions line "5/5"
#guard
  let line := zoneLine resolvedTillAndTend .exile (exiledBeorn resolvedTillAndTend).id
  mentions line "{4}{G}" &&
    mentions line "Legendary Creature — Human Bear Shapeshifter" &&
    mentions line "5/5"
#guard
  match resolvedSmiteOnBears.objects.find? (fun o =>
    o.zone == .exile && o.name == "Grizzly Bears") with
  | some o =>
    exilePlayManaCost resolvedSmiteOnBears o == "" &&
      mentions (zoneLine resolvedSmiteOnBears .exile o.id) "Grizzly Bears" &&
      mentions (zoneLine resolvedSmiteOnBears .exile o.id) "{1}{G}" &&
      mentions (zoneLine resolvedSmiteOnBears .exile o.id) "Creature — Bear" &&
      mentions (zoneLine resolvedSmiteOnBears .exile o.id) "2/2" &&
      !mentions (zoneLine resolvedSmiteOnBears .exile o.id) "may be played" &&
      !mentions (zoneLine resolvedSmiteOnBears .exile o.id) "exiled until"
  | none => false

-- Linked exile until a source leaves (CR 610.3) prints on the exiled card and
-- on the source permanent. Ordinary exile (above) does not.
#guard
  let g := fiendHunterLinked
  let hunter := namedPermanent g "Fiend Hunter"
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears") with
  | none => false
  | some bears =>
    let untilClause :=
      s!"*exiled until {hunter.id} Fiend Hunter leaves the battlefield*"
    let exilingClause := s!"*exiling {bears.id} Grizzly Bears*"
    (match linkedExileSource? g bears with
      | some src => src.id == hunter.id
      | none => false) &&
      (linkedExiledCards g hunter).size == 1 &&
      exileUntilLeavesClause g bears == s!" {untilClause}" &&
      linkedExileClause g hunter == s!" {exilingClause}" &&
      mentions (exileLine g bears) untilClause &&
      mentions (zoneLine g .exile bears.id) untilClause &&
      mentions (zoneBlock g .exile) untilClause &&
      mentions (snapshot g) untilClause &&
      mentions (objectLine g hunter) exilingClause &&
      mentions (zoneBlock g .battlefield) exilingClause &&
      mentions (battlefieldBlock g) exilingClause &&
      mentions (snapshot g) exilingClause

-- After the source leaves, the card is back and neither marker remains.
#guard
  let g := fiendHunterReturned
  let bears := namedPermanent g "Grizzly Bears"
  !mentions (objectLine g bears) "exiled until" &&
    !mentions (objectLine g bears) "*exiling" &&
    !mentions (snapshot g) "exiled until" &&
    !mentions (snapshot g) "*exiling" &&
    !(g.objects.any (fun o => o.zone == .exile && o.name == "Grizzly Bears"))

-- Several cards linked to one source are listed together.
#guard
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g llanowarElves ⟨1⟩ ⟨1⟩
  let hunter := namedPermanent g "Fiend Hunter"
  let g := g.exileUntilSourceLeaves (some hunter.id) (namedPermanent g "Grizzly Bears")
  let g := g.exileUntilSourceLeaves (some hunter.id) (namedPermanent g "Llanowar Elves")
  let hunter := namedPermanent g "Fiend Hunter"
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears"),
        g.objects.find? (fun o => o.zone == .exile && o.name == "Llanowar Elves") with
  | some bears, some elves =>
    let clause :=
      s!"*exiling {bears.id} Grizzly Bears, {elves.id} Llanowar Elves*"
    mentions (objectLine g hunter) clause &&
      mentions (exileLine g bears)
        s!"*exiled until {hunter.id} Fiend Hunter leaves the battlefield*" &&
      mentions (exileLine g elves)
        s!"*exiled until {hunter.id} Fiend Hunter leaves the battlefield*"
  | _, _ => false

-- Granted trample shows on other Orcs and Goblins you control, not on others.
#guard mentions
  (objectLine siegeAndGoblin (namedPermanent siegeAndGoblin "Raging Goblin")) "trample"
#guard !mentions (objectLine withGoblin (lastPermanent withGoblin)) "trample"
#guard !mentions
  (objectLine siegeAndOgre (namedPermanent siegeAndOgre "Gray Ogre")) "trample"
#guard !mentions
  (objectLine siegeAndOppGoblin (namedPermanent siegeAndOppGoblin "Raging Goblin"))
  "trample"
#guard mentions (stackBlock siegeAttackDeclared) "Orcish Siegemaster's ability"
#guard mentions (stackBlock siegeAttackDeclared) "Whenever this creature attacks"
#guard mentions (zoneBlock siegeAttackDeclared .stack) "Whenever this creature attacks"
#guard !mentions (stackBlock siegeAttackDeclared) "Other Orcs and Goblins"
#guard !mentions (zoneBlock siegeAttackDeclared .stack) "Other Orcs and Goblins"
#guard !mentions (stackBlock siegeAttackDeclared) "trample"
#guard !mentions (stackBlock siegeAttackDeclared) "Trample"
#guard
  let g := siegeAttackDeclared
  let siege := namedPermanent g "Orcish Siegemaster"
  mentions (stackBlock g) s!"*source {siege.id} Orcish Siegemaster*" &&
    mentions (zoneBlock g .stack) s!"*source {siege.id} Orcish Siegemaster*" &&
    mentions (snapshot g) s!"*source {siege.id} Orcish Siegemaster*"
#guard mentions (objectLine siegePumpResolved
  (namedPermanent siegePumpResolved "Orcish Siegemaster")) "3/5"

#guard
  let g := proposedBauble
  let bauble := baubleSource g
  mentions (stackBlock g) s!"*source {bauble.id} Wayfarer's Bauble*" &&
    mentions (zoneBlock g .stack) s!"*source {bauble.id} Wayfarer's Bauble*"
#guard
  let g := activatedHunter
  let hunter := hunterSource g
  mentions (stackBlock g) s!"*source {hunter.id} Snowslope Hunter*" &&
    mentions (zoneBlock g .stack) s!"*source {hunter.id} Snowslope Hunter*"
#guard
  let g := goblinBlockedByBears
  let goblin := namedPermanent g "Battle-Scarred Goblin"
  mentions (stackBlock g) s!"*source {goblin.id} Battle-Scarred Goblin*"
#guard
  let g := twoGoblinsOneBlocked
  let blocked :=
    (g.battlefield.filter (fun o => o.name == "Battle-Scarred Goblin" && o.status.blocked))[0]!
  let unblocked :=
    (g.battlefield.filter (fun o =>
      o.name == "Battle-Scarred Goblin" && o.status.attacking && !o.status.blocked))[0]!
  mentions (stackBlock g) s!"*source {blocked.id} Battle-Scarred Goblin*" &&
    !mentions (stackBlock g) s!"*source {unblocked.id} Battle-Scarred Goblin*"
-- Spells on the stack have no ability source.
#guard !mentions (stackBlock proposedBolt) "*source"
#guard !mentions (stackBlock targetedBolt) "*source"
#guard !mentions (zoneBlock targetedBolt .stack) "*source"
#guard mentions (stackBlock targetedBolt) "*targeting Nissa*"
#guard mentions (zoneBlock targetedBolt .stack) "*targeting Nissa*"
-- If the source has left play, print the last-known id (CR 113.7a / 400.7).
#guard
  let g0 := siegeAttackDeclared
  let id := (namedPermanent g0 "Orcish Siegemaster").id
  let (g, _) := g0.move id (.graveyard (g0.object! id).owner) none
  mentions (stackBlock g) s!"*source {id}*" &&
    !mentions (stackBlock g) s!"*source {id} Orcish Siegemaster*"

#guard
  let g := giftEntered
  let bears := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Gift of Strands"
  objectLine g bears ==
    s!"{bears.id} Grizzly Bears {g.typeLine bears} 5/5 (owned by Chandra, controlled by Chandra)" &&
  mentions (objectLine g aura) s!"*enchanting {bears.id} Grizzly Bears*" &&
  mentions (header giftScrying) "scry 2" &&
  mentions (snapshot giftScrying) "Looking at (scry 2, top last):"

#guard
  let g := spearEquipped
  let bears := namedPermanent g "Grizzly Bears"
  let spear := namedPermanent g "Ragged Short Spear"
  objectLine g bears ==
    s!"{bears.id} Grizzly Bears {g.typeLine bears} 4/2 (owned by Chandra, controlled by Chandra)" &&
  mentions (objectLine g spear) s!"*equipping {bears.id} Grizzly Bears*" &&
  mentions (header spearMayDiscard) "may discard a card, then draw 2"

#guard mentions (header struckerMayConnive) "may have Red Guardian, Super-Soldier connive"

#guard
  let g := spearEquipped
  let bears := namedPermanent g "Grizzly Bears"
  let spear := namedPermanent g "Ragged Short Spear"
  let hostLine := objectLine g bears (some (some ⟨0⟩))
  let spearLine := objectLine g spear (some (some ⟨0⟩))
  mentions spearLine "*equipping" &&
    mentions (battlefieldBlock g) s!"    {hostLine}\n      {spearLine}" &&
    mentions (snapshot g) (battlefieldBlock g)

-- Attached permanents print next to their host, with two extra spaces.
#guard
  let g := giftEntered
  let bears := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Gift of Strands"
  let hostLine := objectLine g bears (some (some ⟨0⟩))
  let auraLine := objectLine g aura (some (some ⟨0⟩))
  zoneBlock g .battlefield ==
    s!"zone battlefield (2):\n  Chandra:\n    {hostLine}\n      {auraLine}" &&
  battlefieldBlock g ==
    s!"Battlefield (2):\n  Chandra:\n    {hostLine}\n      {auraLine}" &&
  mentions (snapshot g) (battlefieldBlock g)

-- A later unattached permanent does not sit between a host and its Aura.
#guard
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g giftOfStrands (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Mountain"
  let aura := namedPermanent g "Gift of Strands"
  let hostLine := objectLine g bears (some (some ⟨0⟩))
  let landLine := objectLine g land (some (some ⟨0⟩))
  let auraLine := objectLine g aura (some (some ⟨0⟩))
  zoneBlock g .battlefield ==
    s!"zone battlefield (3):\n  Chandra:\n    {hostLine}\n      {auraLine}\n    {landLine}" &&
  battlefieldBlock g ==
    s!"Battlefield (3):\n  Chandra:\n    {hostLine}\n      {auraLine}\n    {landLine}"

-- An Aura you control on an opponent's creature lists with that host.
#guard
  let g := giftOnNissa
  let bears := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Gift of Strands"
  let hostLine := objectLine g bears (some (some ⟨1⟩))
  let auraLine := objectLine g aura (some (some ⟨1⟩))
  bears.controller == some ⟨1⟩ && aura.controller == some ⟨0⟩ &&
    mentions auraLine "(owned by Chandra, controlled by Chandra)" &&
    zoneBlock g .battlefield ==
      s!"zone battlefield (2):\n  Nissa:\n    {hostLine}\n      {auraLine}" &&
    battlefieldBlock g ==
      s!"Battlefield (2):\n  Nissa:\n    {hostLine}\n      {auraLine}" &&
    !mentions (playerBlock g (g.player ⟨0⟩)) "Battlefield" &&
    !mentions (playerBlock g (g.player ⟨1⟩)) "Battlefield"

-- Other permanents stay in their controller's group when an Aura is elsewhere.
#guard
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addAttachedAura g giftOfStrands (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let land := namedPermanent g "Mountain"
  let bears := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Gift of Strands"
  zoneBlock g .battlefield ==
    s!"zone battlefield (3):\n  Chandra:\n    {objectLine g land (some (some ⟨0⟩))}\n  Nissa:\n    {objectLine g bears (some (some ⟨1⟩))}\n      {objectLine g aura (some (some ⟨1⟩))}"

-- Several permanents attached to the same host all indent under it.
#guard
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g giftOfStrands (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g giftOfStrands (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let auras := g.battlefield.filter (fun o => o.name == "Gift of Strands")
  auras.size == 2 &&
    zoneBlock g .battlefield ==
      s!"zone battlefield (3):\n  Chandra:\n    {objectLine g bears (some (some ⟨0⟩))}\n      {objectLine g auras[0]! (some (some ⟨0⟩))}\n      {objectLine g auras[1]! (some (some ⟨0⟩))}"

-- Unattached permanents under a controller are creatures, then other non-lands,
-- then non-creature lands, regardless of the order they entered.
#guard
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g wayfarersBauble ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let land := namedPermanent g "Mountain"
  let bauble := namedPermanent g "Wayfarer's Bauble"
  let bears := namedPermanent g "Grizzly Bears"
  let landLine := objectLine g land (some (some ⟨0⟩))
  let baubleLine := objectLine g bauble (some (some ⟨0⟩))
  let hostLine := objectLine g bears (some (some ⟨0⟩))
  zoneBlock g .battlefield ==
    s!"zone battlefield (3):\n  Chandra:\n    {hostLine}\n    {baubleLine}\n    {landLine}" &&
  battlefieldBlock g ==
    s!"Battlefield (3):\n  Chandra:\n    {hostLine}\n    {baubleLine}\n    {landLine}"

-- Each battlefield permanent prints its current types (CR 205.1a).
#guard
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g wayfarersBauble ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g beornsHospitality ⟨0⟩ ⟨0⟩
  let land := namedPermanent g "Mountain"
  let bauble := namedPermanent g "Wayfarer's Bauble"
  let bears := namedPermanent g "Grizzly Bears"
  let hosp := namedPermanent g "Beorn's Hospitality"
  g.typeLine land == "Basic Land — Mountain" &&
    g.typeLine bauble == "Artifact" &&
    g.typeLine bears == "Creature — Bear" &&
    g.typeLine hosp == "Enchantment" &&
    mentions (objectLine g land) (g.typeLine land) &&
    mentions (objectLine g bauble) (g.typeLine bauble) &&
    mentions (objectLine g bears) (g.typeLine bears) &&
    mentions (objectLine g hosp) (g.typeLine hosp) &&
    mentions (zoneBlock g .battlefield) "Creature — Bear" &&
    mentions (zoneBlock g .battlefield) "Artifact" &&
    mentions (zoneBlock g .battlefield) "Enchantment" &&
    mentions (zoneBlock g .battlefield) "Basic Land — Mountain" &&
    mentions (battlefieldBlock g) "Creature — Bear"

#guard
  let g := giftEntered
  let aura := namedPermanent g "Gift of Strands"
  mentions (objectLine g aura) "Enchantment — Aura"

#guard
  let g := spearEquipped
  let spear := namedPermanent g "Ragged Short Spear"
  mentions (objectLine g spear) "Artifact — Equipment"

#guard
  let g := bladeEquipped
  let blade := namedPermanent g "Crude Bent Blade"
  mentions (objectLine g blade) "Artifact — Equipment"

-- An Aura stays with its creature host; unattached Equipment sits with other
-- non-lands, even if it entered before the creature.
#guard
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g giftOfStrands (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let land := namedPermanent g "Mountain"
  let spear := namedPermanent g "Ragged Short Spear"
  let bears := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Gift of Strands"
  spear.attachedTo.isNone &&
    zoneBlock g .battlefield ==
      s!"zone battlefield (4):\n  Chandra:\n    {objectLine g bears (some (some ⟨0⟩))}\n      {objectLine g aura (some (some ⟨0⟩))}\n    {objectLine g spear (some (some ⟨0⟩))}\n    {objectLine g land (some (some ⟨0⟩))}"

-- A non-creature enchantment sits with other non-lands. After it becomes a
-- creature, it joins the creature subgroup (ahead of a later creature).
#guard
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let hosp := namedPermanent g "Beorn's Hospitality"
  let bears := namedPermanent g "Grizzly Bears"
  let land := namedPermanent g "Mountain"
  let g' := g.createEffects #[.additionalCreature hosp.id false, .additionalSubtype hosp.id .bear]
  let hosp' := namedPermanent g' "Beorn's Hospitality"
  !g.isCreature hosp && g'.isCreature hosp' &&
    zoneBlock g .battlefield ==
      s!"zone battlefield (3):\n  Chandra:\n    {objectLine g bears (some (some ⟨0⟩))}\n    {objectLine g hosp (some (some ⟨0⟩))}\n    {objectLine g land (some (some ⟨0⟩))}" &&
    zoneBlock g' .battlefield ==
      s!"zone battlefield (3):\n  Chandra:\n    {objectLine g' hosp' (some (some ⟨0⟩))}\n    {objectLine g' bears (some (some ⟨0⟩))}\n    {objectLine g' land (some (some ⟨0⟩))}"

-- Each controller's subgroups are independent.
#guard
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let land0 := namedPermanent g "Mountain"
  let bears := namedPermanent g "Grizzly Bears"
  let land1 := namedPermanent g "Forest"
  let ogre := namedPermanent g "Gray Ogre"
  zoneBlock g .battlefield ==
    s!"zone battlefield (4):\n  Chandra:\n    {objectLine g bears (some (some ⟨0⟩))}\n    {objectLine g land0 (some (some ⟨0⟩))}\n  Nissa:\n    {objectLine g ogre (some (some ⟨1⟩))}\n    {objectLine g land1 (some (some ⟨1⟩))}"

-- Starting a scry does not move library cards, but the demo reprints that
-- library so the scrying player sees the looked-at faces (CR 701.22).
#guard (zoneObjectIds giftKnownLib (.library ⟨0⟩)) ==
  (zoneObjectIds giftKnownScrying (.library ⟨0⟩))
#guard (changedZones giftKnownLib giftKnownScrying).contains (.library ⟨0⟩)
#guard !(changedZones giftKnownScrying giftKnownScrying).contains (.library ⟨0⟩)
#guard
  let g := giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forestId, some elvesId =>
    let forest := (g.object! forestId).name
    let elves := (g.object! elvesId).name
    forest == "Forest" && elves == "Llanowar Elves" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "looking at (top last)" &&
      mentions (zoneBlock g (.library ⟨0⟩)) forest &&
      mentions (zoneBlock g (.library ⟨0⟩)) elves &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString forestId) &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString elvesId) &&
      mentions (playerBlock g (g.player ⟨0⟩)) s!"Looking at (scry 2, top last)" &&
      mentions (playerBlock g (g.player ⟨0⟩)) forest &&
      mentions (playerBlock g (g.player ⟨0⟩)) elves &&
      mentions (snapshot g) forest &&
      mentions (snapshot g) elves &&
      match scryLookBlock g with
      | some s => mentions s forest && mentions s elves
      | none => false
  | _, _ => false

-- Other players do not see the scried faces.
#guard
  let g := giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forestId, some elvesId =>
    let forest := (g.object! forestId).name
    let elves := (g.object! elvesId).name
    !mentions (zoneBlock g (.library ⟨0⟩) (some ⟨1⟩)) forest &&
      !mentions (zoneBlock g (.library ⟨0⟩) (some ⟨1⟩)) elves &&
      zoneBlock g (.library ⟨0⟩) (some ⟨1⟩) ==
        s!"zone Chandra's library ({(g.player ⟨0⟩).library.size})" &&
      mentions (playerBlock g (g.player ⟨0⟩) (some ⟨1⟩)) "Looking at (scry 2): (hidden)" &&
      !mentions (playerBlock g (g.player ⟨0⟩) (some ⟨1⟩)) forest &&
      mentions (snapshot g (some ⟨1⟩)) "(hidden)" &&
      match scryLookBlock g (some ⟨1⟩) with
      | some s => s == "Chandra is scrying 2"
      | none => false
  | _, _ => false

-- The scrying player in hidden-information view still sees their own look.
#guard
  let g := giftKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]? with
  | some forestId =>
    mentions (zoneBlock g (.library ⟨0⟩) (some ⟨0⟩)) (g.object! forestId).name &&
      mentions (snapshot g (some ⟨0⟩)) (g.object! forestId).name &&
      mentions (playerBlock g (g.player ⟨0⟩) (some ⟨0⟩)) (g.object! forestId).name
  | none => false

-- Finishing a scry that leaves library order unchanged still reprints the
-- library so the look is no longer shown.
#guard
  let before := giftScrying
  let after := giftScried
  scryLook before ⟨0⟩ != scryLook after ⟨0⟩ &&
    (changedZones before after).contains (.library ⟨0⟩) &&
    !mentions (zoneBlock after (.library ⟨0⟩)) "looking at"


end Mtg.Demo.RenderTestsA
end

/-! ## Consolidated from `RenderTestsB.lean` -/

section
/-!
# Compile-time tests for console rendering (Part B).
-/

namespace Mtg.Demo.RenderTestsB

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game hiding snapshot
open Mtg.Engine.Tests
open Mtg.Demo.Render

-- Creature spells on the stack print types and P/T (CR 205.1a / 208.2).
#guard
  let g := paidGuide
  let o := g.object! g.stack.back!.objectId
  g.isCreature o &&
    g.typeLine o == "Creature — Elf Scout" &&
    g.power o == 3 && g.toughness o == 4 &&
    mentions (stackBlock g) "Creature — Elf Scout" &&
    mentions (stackBlock g) "3/4" &&
    mentions (zoneBlock g .stack) "Creature — Elf Scout" &&
    mentions (zoneBlock g .stack) "3/4" &&
    mentions (snapshot g) "Creature — Elf Scout" &&
    mentions (stackObjectLine g g.stack.back!) "Creature — Elf Scout 3/4"
#guard
  let g := proposedOgre
  let o := g.object! g.stack.back!.objectId
  g.typeLine o == "Creature — Ogre" &&
    g.power o == 2 && g.toughness o == 2 &&
    mentions (stackBlock g) "Creature — Ogre" &&
    mentions (stackBlock g) "2/2"
#guard
  let g := paidGandalf
  let o := g.object! g.stack.back!.objectId
  g.typeLine o == "Legendary Creature — Avatar Wizard" &&
    g.power o == 4 && g.toughness o == 3 &&
    mentions (stackBlock g) "Legendary Creature — Avatar Wizard" &&
    mentions (stackBlock g) "4/3" &&
    mentions (stackBlock g) "reach"
-- CDA power/toughness still apply on the stack (CR 604.3).
#guard
  let g := paidPathmaker
  let o := g.object! g.stack.back!.objectId
  g.typeLine o == "Creature — Elf Ranger" &&
    g.power o == 2 && g.toughness o == 2 &&
    mentions (stackBlock g) "Creature — Elf Ranger" &&
    mentions (stackBlock g) "2/2"
-- Noncreature spells and stacked abilities omit creature types and P/T.
#guard !mentions (stackBlock proposedBolt) "Creature"
#guard !mentions (stackBlock proposedBauble) "Creature"
#guard
  let g := guideEntered
  !mentions (stackBlock g) "Creature — Elf Scout" &&
    !mentions (stackBlock g) "3/4"

#guard mentions (stackBlock guideEntered) "Galadhrim Guide's ability"
#guard mentions (stackBlock guideEntered) "When this permanent enters, scry 2"
#guard
  let g := guideEntered
  let guide := namedPermanent g "Galadhrim Guide"
  mentions (stackBlock g) s!"*source {guide.id} Galadhrim Guide*" &&
    mentions (zoneBlock g .stack) s!"*source {guide.id} Galadhrim Guide*" &&
    mentions (objectLine g guide) "3/4"
#guard mentions (header guideScrying) "scry 2"
#guard mentions (snapshot guideScrying) "Looking at (scry 2, top last):"
#guard
  let g := guideKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forestId, some elvesId =>
    mentions (zoneBlock g (.library ⟨0⟩)) "looking at (top last)" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "Forest" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "Llanowar Elves" &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString forestId) &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString elvesId)
  | _, _ => false

#guard mentions (stackBlock lookoutAttackDeclared) "Lothlórien Lookout's ability"
#guard mentions (stackBlock lookoutAttackDeclared) "Whenever this creature attacks, scry 1"
#guard !mentions (stackBlock lookoutAttackDeclared) "When this permanent enters"
#guard
  let g := lookoutAttackDeclared
  let src := namedPermanent g "Lothlórien Lookout"
  mentions (stackBlock g) s!"*source {src.id} Lothlórien Lookout*" &&
    mentions (objectLine g src) "1/3"
#guard mentions (header lookoutScrying) "scry 1"
#guard mentions (snapshot lookoutScrying) "Looking at (scry 1, top last):"
#guard
  let g := lookoutKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 1
  match looked[0]? with
  | some forestId =>
    mentions (zoneBlock g (.library ⟨0⟩)) "looking at (top last)" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "Forest" &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString forestId)
  | none => false

#guard mentions (stackBlock visionaryEntered) "Elvish Visionary's ability"
#guard mentions (stackBlock visionaryEntered) "When this permanent enters, draw a card"
#guard
  let g := visionaryEntered
  let visionary := namedPermanent g "Elvish Visionary"
  mentions (stackBlock g) s!"*source {visionary.id} Elvish Visionary*" &&
    mentions (zoneBlock g .stack) s!"*source {visionary.id} Elvish Visionary*" &&
    mentions (objectLine g visionary) "1/1"
#guard
  let g := visionaryDrew
  mentions (zoneBlock g (.hand ⟨0⟩)) "Forest" &&
    (changedZones visionaryKnownLib g).contains (.hand ⟨0⟩) &&
    (changedZones visionaryKnownLib g).contains (.library ⟨0⟩)

#guard mentions (stackBlock woodElvesEntered) "Wood Elves's ability"
#guard mentions (stackBlock woodElvesEntered) "When this permanent enters, search your library for a Forest card"
#guard
  let g := woodElvesEntered
  let elves := namedPermanent g "Wood Elves"
  mentions (stackBlock g) s!"*source {elves.id} Wood Elves*" &&
    mentions (zoneBlock g .stack) s!"*source {elves.id} Wood Elves*" &&
    mentions (objectLine g elves) "1/1"
#guard
  let g := woodElvesResolved
  mentions (zoneBlock g .battlefield) "Forest" &&
    (changedZones woodElvesKnownLib g).contains .battlefield &&
    (changedZones woodElvesKnownLib g).contains (.library ⟨0⟩)

#guard
  let g := archAndElves
  mentions (objectLine g (namedPermanent g "Llanowar Elves")) "2/2" &&
    mentions (objectLine g (namedPermanent g "Elvish Archdruid")) "2/2" &&
    mentions (objectFaceExtras g (namedPermanent g "Elvish Archdruid"))
      "Other Elf creatures you control get +1/+1" &&
    mentions (objectFaceExtras g (namedPermanent g "Elvish Archdruid"))
      "{T}: Add {G} for each Elf you control"
#guard
  let g := tappedArchAndElves
  mentions (objectLine g (namedPermanent g "Elvish Archdruid")) "(tapped)" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "{G}×2"

#guard mentions (header proposedCratermaker) "choose a mode (CR 601.2b"
#guard mentions (header proposedStature) "choose a value for X (CR 107.3a / 601.2b"
#guard mentions (header cratermakerModeChosen) "choose targets (CR 601.2c"
#guard pendingCostNotation cratermakerTargeted == some "{1}, Sacrifice"
#guard pendingCostLine cratermakerTargeted == some "Cost: {1}, Sacrifice"
#guard mentions (header cratermakerTargeted) "cost {1}, Sacrifice"
#guard (changedZones cratermakerTargeted paidCratermaker).contains .battlefield
#guard (changedZones cratermakerTargeted paidCratermaker).contains (.graveyard ⟨0⟩)
#guard (changedZones paidCratermaker resolvedCratermaker).contains (.graveyard ⟨1⟩)
#guard
  let g := paidCratermaker
  let srcId := (g.object! g.stack.back!.objectId).sourceId
  match srcId with
  | some id => mentions (stackBlock g) s!"*source {id}*"
  | none => false

#guard mentions (header proposedWarg) "choose a mode (CR 601.2b"
#guard mentions (header wargModeDestroy) "choose targets (CR 601.2c"
#guard
  let g := resolvedWargPump
  let bears := namedPermanent g "Grizzly Bears"
  mentions (objectLine g bears) "3/3" &&
    mentions (objectLine g bears) "+1/+1×1" &&
    mentions (objectLine g bears) "trample" &&
    mentions (objectLine g bears) "hexproof"
#guard
  let g := afterWargPumpCleanup
  let bears := namedPermanent g "Grizzly Bears"
  mentions (objectLine g bears) "3/3" &&
    mentions (objectLine g bears) "+1/+1×1" &&
    !mentions (objectLine g bears) "hexproof" &&
    !mentions (objectLine g bears) "trample"

#guard pendingCostNotation proposedHospitalityAnimate == some "{5}{G}{G}"
#guard pendingCostLine proposedHospitalityAnimate == some "Cost: {5}{G}{G}"
#guard mentions (header proposedHospitalityAnimate) "cost {5}{G}{G}"
#guard pendingCostNotation targetedEquip == some "{3}"
#guard pendingCostLine targetedEquip == some "Cost: {3}"

#guard mentions (header hospitalityLandPlayed) "choose targets (CR 601.2c"
#guard mentions (stackBlock hospitalityLandPlayed) "Beorn's Hospitality's ability"
#guard mentions (stackBlock hospitalityLandPlayed) "Whenever a land you control enters"
#guard !mentions (stackBlock hospitalityLandPlayed) "{5}{G}{G}"
#guard
  let g := hospitalityLandPlayed
  let src := namedPermanent g "Beorn's Hospitality"
  mentions (stackBlock g) s!"*source {src.id} Beorn's Hospitality*" &&
    !mentions (stackBlock g) "*targeting"
#guard
  let g := hospitalityLandfallTargeted
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears*" &&
    mentions (zoneBlock g .stack) s!"*targeting {bears.id} Grizzly Bears*" &&
    (changedZones hospitalityLandPlayed g).contains .stack
#guard
  let g := animatedHospitality
  let o := namedPermanent g "Beorn's Hospitality"
  mentions (objectLine g o) "Enchantment Creature" &&
    mentions (objectLine g o) "Bear" &&
    mentions (objectLine g o) "3/3"
#guard
  let g := hospitalityLandfallResolved
  let bears := namedPermanent g "Grizzly Bears"
  mentions (objectLine g bears) "3/3" &&
    mentions (objectLine g bears) "+1/+1×1"
#guard
  let g := pathmakerWithLands
  let o := namedPermanent g "Mirkwood Pathmaker"
  mentions (objectLine g o) "2/2"
#guard
  let g := pathmakerGrowsWithLand
  let o := namedPermanent g "Mirkwood Pathmaker"
  mentions (objectLine g o) "3/3"
#guard
  let g := pathmakerEntered
  let o := namedPermanent g "Mirkwood Pathmaker"
  mentions (objectLine g o) "2/2" &&
    mentions (objectLine g o) "(summoning sickness)"
#guard mentions (handLine pathmakerInHand
  (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker").id) "*/*"
#guard mentions mirkwoodPathmaker.summary "*/*"

#guard mentions (header gandalfEntered) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (stackBlock gandalfEntered) "Gandalf, Spark Starter's ability"
#guard mentions (stackBlock gandalfEntered) "divided as you choose"
#guard mentions (stackBlock gandalfEntered) "When this permanent enters, this permanent deals 3 damage"
#guard
  let g := gandalfEntered
  let src := namedPermanent g "Gandalf, Spark Starter"
  mentions (stackBlock g) s!"*source {src.id} Gandalf, Spark Starter*" &&
    mentions (objectLine g src) "reach" &&
    mentions (objectLine g src) "4/3"
#guard mentions (objectLine flyerVsGandalf
  (namedPermanent flyerVsGandalf "Gandalf, Spark Starter")) "reach"
#guard !mentions (stackBlock gandalfEntered) "*targeting"
#guard mentions (stackBlock gandalfTargetedOpponent) "*targeting Nissa for 3*"
#guard mentions (zoneBlock gandalfTargetedOpponent .stack) "*targeting Nissa for 3*"
#guard (changedZones gandalfEntered gandalfTargetedOpponent).contains .stack
#guard
  let g := gandalfSplitAnnounced
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting Nissa for 2 and {bears.id} Grizzly Bears for 1*" &&
    !mentions (stackBlock g) "; then" &&
    (changedZones gandalfSplitSetup g).contains .stack

#guard mentions (header galionAttackDeclared) "choose targets (CR 601.2c"
#guard mentions (stackBlock galionAttackDeclared) "Galion, Elvenking's Butler's ability"
#guard mentions (stackBlock galionAttackDeclared) "base power and toughness"
#guard
  let g := galionAttackDeclared
  let src := namedPermanent g "Galion, Elvenking's Butler"
  mentions (stackBlock g) s!"*source {src.id} Galion, Elvenking's Butler*" &&
    mentions (objectLine g src) "4/4" &&
    !mentions (stackBlock g) "*targeting" &&
    !mentions (stackBlock g) "*no target"
#guard
  let g := galionTargeted
  let elves := namedPermanent g "Llanowar Elves"
  mentions (stackBlock g) s!"*targeting {elves.id} Llanowar Elves*" &&
    (changedZones galionAttackDeclared g).contains .stack
#guard
  let g := mustApply galionAttackDeclared ⟨0⟩ .decline
  mentions (stackBlock g) "*no target*" &&
    mentions (zoneBlock g .stack) "*no target*" &&
    (changedZones galionAttackDeclared g).contains .stack
#guard
  let g := galionResolved
  let elves := namedPermanent g "Llanowar Elves"
  mentions (objectLine g elves) "4/4"

#guard mentions (header oliphauntAttackDeclared) "choose targets (CR 601.2c"
#guard mentions (stackBlock oliphauntAttackDeclared) "Oliphaunt's ability"
#guard mentions (stackBlock oliphauntAttackDeclared) "+2/+0"
#guard mentions (stackBlock oliphauntAttackDeclared) "trample"
#guard !mentions (stackBlock oliphauntAttackDeclared) "Mountaincycling"
#guard
  let g := oliphauntAttackDeclared
  let src := namedPermanent g "Oliphaunt"
  mentions (stackBlock g) s!"*source {src.id} Oliphaunt*" &&
    mentions (objectLine g src) "6/4" &&
    mentions (objectLine g src) "trample"
#guard
  let g := oliphauntResolved
  let ogre := namedPermanent g "Gray Ogre"
  mentions (objectLine g ogre) "4/2" &&
    mentions (objectLine g ogre) "trample"
#guard
  let g := afterOliphauntCleanup
  let ogre := namedPermanent g "Gray Ogre"
  mentions (objectLine g ogre) "2/2" &&
    !mentions (objectLine g ogre) "trample"

#guard mentions (header titanEntered) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (stackBlock titanEntered) "Inferno Titan's ability"
#guard mentions (stackBlock titanEntered) "divided as you choose"
#guard mentions (stackBlock titanEntered) "Whenever this creature enters or attacks"
#guard !mentions (stackBlock titanEntered) "When this permanent enters"
#guard !mentions (stackBlock titanEntered) "+1/+0"
#guard
  let g := titanEntered
  let src := namedPermanent g "Inferno Titan"
  mentions (stackBlock g) s!"*source {src.id} Inferno Titan*" &&
    mentions (objectLine g src) "6/6"
#guard mentions (header titanAttackDeclared) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (stackBlock titanAttackDeclared) "Inferno Titan's ability"
#guard mentions (stackBlock titanAttackDeclared) "divided as you choose"
#guard mentions (stackBlock titanAttackDeclared) "Whenever this creature enters or attacks"
#guard
  let g := pumpedTitan
  let o := namedPermanent g "Inferno Titan"
  mentions (objectLine g o) "7/6"

#guard mentions (stackBlock paidGuttersnipeBolt) "Guttersnipe's ability"
#guard mentions (stackBlock paidGuttersnipeBolt) "instant or sorcery"
#guard mentions (stackBlock paidGuttersnipeBolt) "Lightning Bolt"
#guard
  let g := paidGuttersnipeBolt
  let src := namedPermanent g "Guttersnipe"
  mentions (stackBlock g) s!"*source {src.id} Guttersnipe*" &&
    mentions (objectLine g src) "2/2"
#guard
  let g := guttersnipeTriggerResolved
  mentions (playerBlock g (g.player ⟨1⟩)) "life 18"

#guard mentions (header elkEntered) "choose targets (CR 601.2c"
#guard mentions (stackBlock elkEntered) "Mirkwood Elk's ability"
#guard mentions (stackBlock elkEntered) "Elf card"
#guard mentions (stackBlock elkEntered) "Whenever this creature enters or attacks"
#guard !mentions (stackBlock elkEntered) "When this permanent enters"
#guard
  let g := elkEntered
  let src := namedPermanent g "Mirkwood Elk"
  let elf := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  mentions (stackBlock g) s!"*source {src.id} Mirkwood Elk*" &&
    mentions (objectLine g src) "6/6" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "Graveyard (1):" &&
    mentions (playerBlock g (g.player ⟨0⟩)) elf.name &&
    mentions (playerBlock g (g.player ⟨0⟩)) "{G}" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "Creature — Elf Druid" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "1/1" &&
    !mentions (stackBlock g) "*targeting"
#guard
  let g := elkTargeted
  let elf := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  mentions (stackBlock g) s!"*targeting {elf.id} Llanowar Elves*" &&
    (changedZones elkEntered g).contains .stack
#guard mentions (header elkAttackDeclared) "choose targets (CR 601.2c"
#guard mentions (stackBlock elkAttackDeclared) "Mirkwood Elk's ability"
#guard mentions (stackBlock elkAttackDeclared) "Whenever this creature enters or attacks"
#guard
  let g := elkResolved
  mentions (playerBlock g (g.player ⟨0⟩)) "life 21" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "Graveyard (0):"

#guard mentions (stackBlock paidTillAndTend) "Till and Tend"
#guard mentions (stackBlock paidTillAndTend) "additional land"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "Beorn, Reluctant Host"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "{4}{G}"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "Legendary Creature"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "5/5"
#guard resolvedTillAndTend.log.any (fun s => mentions s "may play an additional land this turn")
#guard mentions (objectLine resolvedExiledBeorn
  (namedPermanent resolvedExiledBeorn "Beorn, Reluctant Host")) "trample"

#guard mentions (stackBlock paidFireOfOrthanc) "Fire of Orthanc"
#guard mentions (stackBlock paidFireOfOrthanc) "artifact or land"
#guard mentions (stackBlock paidFireOfOrthanc) "can't block this turn"
#guard resolvedFireOfOrthanc.log.any (fun s => mentions s "Forest is destroyed")
#guard resolvedFireOfOrthanc.log.any (fun s =>
  mentions s "Creatures without flying can't block this turn")
#guard mentions (stackBlock attercopLandPlayed) "Attercop's ability"
#guard mentions (stackBlock attercopLandPlayed) "Whenever a land you control enters"
#guard mentions (stackBlock attercopLandPlayed) "+1/+1 until end of turn"
#guard
  let g := attercopLandPlayed
  let src := namedPermanent g "Attercop"
  mentions (stackBlock g) s!"*source {src.id} Attercop*" &&
    mentions (objectLine g src) "2/1" &&
    mentions (objectLine g src) "reach" &&
    mentions (objectLine g src) "deathtouch"
#guard
  let g := attercopLandfallResolved
  let o := namedPermanent g "Attercop"
  mentions (objectLine g o) "3/2"
#guard
  let g := afterAttercopCleanup
  let o := namedPermanent g "Attercop"
  mentions (objectLine g o) "2/1"
#guard mentions (objectLine flyerVsAttercop
  (namedPermanent flyerVsAttercop "Attercop")) "reach"

#guard pendingCostNotation targetedPassage == some "{4}, {T}"
#guard pendingCostLine targetedPassage == some "Cost: {4}, {T}"
#guard mentions (header proposedPassage) "choose targets (CR 601.2c"
#guard mentions (stackBlock paidPassage) "can't be blocked"
#guard mentions (stackBlock paidPassage) "Rogue's Passage's ability"
#guard
  let g := paidPassage
  let ogre := namedPermanent g "Gray Ogre"
  mentions (stackBlock g) s!"*targeting {ogre.id} Gray Ogre*" &&
    mentions (zoneBlock g .stack) s!"*targeting {ogre.id} Gray Ogre*"
#guard !mentions (stackBlock proposedQuarrel) "*targeting"
#guard mentions (header proposedQuarrel) "first \"target\" word"
#guard
  let g := quarrelSourceChosen
  let elves := namedPermanent g "Llanowar Elves"
  mentions (stackBlock g) s!"*targeting {elves.id} Llanowar Elves*" &&
    mentions (header g) "next \"target\" word" &&
    (changedZones proposedQuarrel g).contains .stack
#guard
  let g := targetedQuarrel
  let elves := namedPermanent g "Llanowar Elves"
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {elves.id} Llanowar Elves; then {bears.id} Grizzly Bears*" &&
    mentions (zoneBlock g .stack) s!"*targeting {elves.id} Llanowar Elves; then {bears.id} Grizzly Bears*" &&
    !mentions (stackBlock g)
      s!"*targeting {elves.id} Llanowar Elves and {bears.id} Grizzly Bears*" &&
    (changedZones quarrelSourceChosen g).contains .stack
#guard mentions (header gazeProposed) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (header proposedMeagerMeal) "first \"target\" word"
#guard mentions (header proposedMeagerMeal) "up to one target creature"
#guard mentions (header meagerMealCreatureChosen) "next \"target\" word"
#guard mentions (header meagerMealCreatureChosen) "target player"
#guard mentions (header meagerMealDeclinedCreature) "next \"target\" word"
#guard mentions (header meagerMealDeclinedCreature) "target player"
#guard
  let g := gazeOneTarget
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears*" &&
    !mentions (stackBlock g) "; then"
#guard
  let g := gazeTwoTargets
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears and {ogre.id} Gray Ogre*" &&
    !mentions (stackBlock g) "; then"
#guard
  let g := passageResolved
  mentions (objectLine g (namedPermanent g "Gray Ogre")) "can't be blocked"
#guard
  let g := afterPassageCleanup
  !mentions (objectLine g (namedPermanent g "Gray Ogre")) "can't be blocked"

#guard mentions smiteTheDeathless.summary "loses indestructible"
#guard mentions smiteTheDeathless.summary "exile it instead"
#guard
  let g := addPermanent started indestructibleBeast ⟨0⟩ ⟨0⟩
  mentions (objectLine g (lastPermanent g)) "indestructible"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "Grizzly Bears"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "{1}{G}"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "Creature — Bear"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "2/2"
#guard
  let g := resolvedSmiteOnWurm
  let w := namedPermanent g "Craw Wurm"
  mentions (objectLine g w) "dmg:3" &&
    mentions (objectLine g w) "exile if dies"
#guard
  let g := resolvedSmiteOnIndestructibleFlyer
  let o := namedPermanent g "Indestructible Flyer"
  mentions (objectLine g o) "flying" &&
    !mentions (objectLine g o) "indestructible" &&
    mentions (objectLine g o) "exile if dies" &&
    mentions (objectLine g o) "dmg:3"

#guard mentions (stackBlock wargFerociousDeclared) "Ravening Warg's ability"
#guard mentions (stackBlock wargFerociousDeclared) "power 4 or greater"
#guard mentions (stackBlock wargFerociousDeclared) "you gain 2 life"
#guard
  let g := wargFerociousDeclared
  let src := namedPermanent g "Ravening Warg"
  mentions (stackBlock g) s!"*source {src.id} Ravening Warg*" &&
    mentions (objectLine g src) "deathtouch" &&
    mentions (objectLine g src) "2/2"
#guard mentions (lifeLine (wargFerociousResolved.player ⟨0⟩)) "life 22"
#guard mentions (objectLine twoBearsBlockGollum
  (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker")) "menace"
#guard mentions (objectLine twoBearsBlockGollum
  (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker")) "blocked"

#guard mentions (stackBlock paidBilbosDeadlySlice) "Bilbo's Deadly Slice"
#guard mentions (stackBlock paidBilbosDeadlySlice) "Destroy target creature."
#guard
  let g := paidBilbosDeadlySlice
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears*"
#guard resolvedBilbosDeadlySlice.log.any (fun s =>
  mentions s "Grizzly Bears is destroyed")
#guard mentions (zoneBlock resolvedBilbosDeadlySlice (.graveyard ⟨1⟩)) "Grizzly Bears"

#guard mentions (stackBlock paidNightsWhisper) "Night's Whisper"
#guard mentions (stackBlock paidNightsWhisper) "draw 2 cards"
#guard mentions (stackBlock paidNightsWhisper) "lose 2 life"
#guard mentions (zoneBlock resolvedNightsWhisper (.hand ⟨0⟩)) "Swamp"
#guard mentions (zoneBlock resolvedNightsWhisper (.hand ⟨0⟩)) "Forest"
#guard mentions (lifeLine (resolvedNightsWhisper.player ⟨0⟩)) "life 18"
#guard resolvedNightsWhisper.log.any (fun s => mentions s "draws Swamp")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "draws Forest")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "loses 2 life (18 life)")

#guard mentions (header stirChooseAdditional) "choose an additional cost (CR 601.2b"
#guard mentions (header proposedTitania) "choose an additional cost (CR 601.2b"
#guard mentions (header titaniaPaidDiscard) "discard a card as an additional cost"
#guard mentions (header bladeMustSac) "sacrifice a creature"
#guard mentions (header stonyDiscarding) "discard a card"
#guard mentions (header gollumDeclareBlockers) "declare blockers"
#guard mentions (objectLine howlLifelink (namedPermanent howlLifelink "Raging Goblin"))
  "lifelink"

/-- Grant a “cast without paying its mana cost” exile permission (Thranduil's Decree). -/
def withFreeExileCast (g : Game) (name : String) (p : PlayerId) : Game :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == name) with
  | none => g
  | some o =>
    g.createEffect (.playPermission o.id {
      player := p
      whileExiled := true
      withoutManaCost := true } 0)

def freeExileOgre : Game :=
  withFreeExileCast (insertObject started grayOgre ⟨1⟩ .exile) "Gray Ogre" ⟨0⟩

#guard
  match freeExileOgre.objects.find? (fun o => o.zone == .exile && o.name == "Gray Ogre") with
  | none => false
  | some o =>
    let line := exileLine freeExileOgre o
    mentions line "may be played by Chandra without paying its mana cost" &&
      mentions line "{2}{R}" &&
      exilePlayManaCost freeExileOgre o == "{0}" &&
      zoneLine freeExileOgre .exile o.id == line &&
      mentions (zoneBlock freeExileOgre .exile) "without paying its mana cost" &&
      mentions (snapshot freeExileOgre) "without paying its mana cost" &&
      freeExileOgre.playsWithoutPayingManaCost o

/-- A creature whose only ability costs `{2}` less (to `{0}`) if you control a
legendary creature. -/
def freeKnight : CardDef :=
  creature "Free Knight" (ManaCost.ofColor .white) #[.human, .knight] 1 1
    (oracleText :=
      "{2}: This creature gets +1/+1 until end of turn. This ability costs {2} less to activate if you control a legendary creature.")
    (activatedAbilities := #[
      activated (Effect.sourceGets 1 1) (ManaCost.ofGeneric 2)
        (costReductions := #[ActivationCostReduction.ifControlLegendary 2])])

def testLegend : CardDef :=
  legendaryCreature "Test Legend" (ManaCost.ofColor .white) #[.human] 1 1

def freeKnightAlone : Game :=
  addPermanent afterDraw freeKnight ⟨0⟩ ⟨0⟩

def freeKnightWithLegend : Game :=
  addPermanent freeKnightAlone testLegend ⟨0⟩ ⟨0⟩

#guard
  let o := namedPermanent freeKnightAlone "Free Knight"
  !freeKnightAlone.activatesWithoutPayingManaCost ⟨0⟩ o.printed.activatedAbilities[0]! &&
    !mentions (objectLine freeKnightAlone o) "without paying its mana cost"

#guard
  let o := namedPermanent freeKnightWithLegend "Free Knight"
  freeKnightWithLegend.activatesWithoutPayingManaCost ⟨0⟩ o.printed.activatedAbilities[0]! &&
    mentions (objectLine freeKnightWithLegend o) "may be activated without paying its mana cost" &&
    mentions (battlefieldBlock freeKnightWithLegend) "without paying its mana cost" &&
    mentions (snapshot freeKnightWithLegend) "without paying its mana cost"

#guard !mentions (objectLine prowlerReady (namedPermanent prowlerReady "Desolation Prowler"))
  "without paying its mana cost"

def freeKnightActivating : Game :=
  mustApply (readyMain freeKnightWithLegend) ⟨0⟩
    (.activate (namedPermanent freeKnightWithLegend "Free Knight").id 0)

#guard freeKnightActivating.pending == .none
#guard freeKnightActivating.stack.size == 1
#guard pendingCostNotation freeKnightActivating == none

def freeSacKnight : CardDef :=
  { freeKnight with
    name := "Free Sac Knight"
    activatedAbilities := #[
      activated (Effect.sourceGets 1 1) (ManaCost.ofGeneric 2)
        (sacrificeAnotherCreatureOrArtifact := true)
        (costReductions := #[ActivationCostReduction.ifControlLegendary 2])] }

def freeSacKnightWithLegend : Game :=
  addPermanent (addPermanent afterDraw freeSacKnight ⟨0⟩ ⟨0⟩) testLegend ⟨0⟩ ⟨0⟩

def freeSacKnightActivating : Game :=
  mustApply (readyMain freeSacKnightWithLegend) ⟨0⟩
    (.activate (namedPermanent freeSacKnightWithLegend "Free Sac Knight").id 0)

#guard pendingCostNotation freeSacKnightActivating == some "{0}, Sacrifice another creature or artifact"
#guard pendingCostLine freeSacKnightActivating == some "Cost: {0}, Sacrifice another creature or artifact"
#guard mentions (header freeSacKnightActivating) "cost {0}"
#guard mentions (snapshot freeSacKnightActivating) "Cost: {0}"

/-- A spell whose entire generic mana cost is waived if a creature died. -/
def freeCloud : CardDef :=
  creature "Free Cloud" (ManaCost.ofGeneric 3) #[.bat] 1 1
    (staticAbilities := #[.costReductionIfCreatureDied 3])

def freeCloudInHand : Game :=
  addToHand (readyMain (emptyHand afterDraw ⟨0⟩)) freeCloud ⟨0⟩

def freeCloudAfterDeath : Game :=
  freeCloudInHand.record (GameEvent.moved freeCloudInHand.turnNumber
    { id := some ⟨73⟩, controller := some ⟨1⟩, owner := ⟨1⟩, types := #[.creature] }
    .battlefield (.graveyard ⟨1⟩) (cause := .stateBased .lethalDamage))

#guard
  let o := handCardNamed freeCloudInHand ⟨0⟩ "Free Cloud"
  !freeCloudInHand.playsWithoutPayingManaCost o &&
    !mentions (handLine freeCloudInHand o.id) "without paying its mana cost"

#guard
  let o := handCardNamed freeCloudAfterDeath ⟨0⟩ "Free Cloud"
  freeCloudAfterDeath.playsWithoutPayingManaCost o &&
    mentions (handLine freeCloudAfterDeath o.id) "may be cast without paying its mana cost" &&
    mentions (playerBlock freeCloudAfterDeath (freeCloudAfterDeath.player ⟨0⟩))
      "without paying its mana cost" &&
    mentions (snapshot freeCloudAfterDeath) "without paying its mana cost"

-- Cosmic Cube's look is a controller choice: the header and looked-at
-- faces are shown to that player, not auto-cast.
#guard
  let g := cosmicCubePending
  mentions (header g) "may cast a looked-at spell" &&
    mentions (header g) "mana value ≤ 2" &&
    mentions (snapshot g) "Looking at (may cast, mana value ≤ 2, top last):" &&
    mentions (snapshot g) "Lightning Bolt" &&
    mentions (snapshot g (some ⟨1⟩)) "Looking at (may cast): (hidden)" &&
    !mentions (snapshot g (some ⟨1⟩)) "Lightning Bolt" &&
    (match scryLookBlock g (some ⟨1⟩) with
     | some s => mentions s "looking at cards"
     | none => false) &&
    !g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack)

-- Phase 3 (`TargetSpec`): `chooseTargetsPending` renders canonical `announcedPosNoun`
-- for multi-slot specs (Meager Meal: slot 0 -> slot 1) and the together-prompt for
-- single-slot multi-target specs (`twoNonlandsSharingType`).
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := readyMain (emptyHand afterDraw p0)
  let mealDef : CardDef := {
    name := "Render Meal"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := Effect.plusOneUpToOneAndPlayerGainsLife 2 }
  }
  let g1 := addToHand (addPermanent g0 grizzlyBears p0 p0) mealDef p0
  let mealId := (handCardNamed g1 p0 "Render Meal").id
  let bearId := (namedPermanent g1 "Grizzly Bears").id
  let gSlot0 := mustApply g1 p0 (.cast mealId)
  let gSlot1 := mustApply gSlot0 p0 (.target (.permanent bearId))
  let shareDef : CardDef := {
    name := "Render Twin Share"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := .twoNonlandsSharingType
        body := .installEffect (.applyContinuous .indefinite (.target 0) (.exchangeControl (.target 1))) } }
  }
  let gSh0 := addToHand (addPermanent (addPermanent g0 grizzlyBears p0 p0) grayOgre ⟨1⟩ ⟨1⟩) shareDef p0
  let gShProp := mustApply gSh0 p0 (.cast (handCardNamed gSh0 p0 "Render Twin Share").id)
  mentions (chooseTargetsPending gSlot0 p0) "choose the first \"target\" word (up to one target creature" &&
    mentions (chooseTargetsPending gSlot1 p0) "choose the next \"target\" word (target player" &&
    mentions (chooseTargetsPending gShProp p0) "choose targets of this \"target\" word together"

-- Library search rendering (CR 701.23a / 400.2 / 724.5):
-- 1. Mandatory search displays the entire library (both eligible cards marked `*`
--    and non-matching cards) to the searching player and omniscient view, while
--    hiding library cards and eligible counts from opponents.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0
  let gSearch := g0.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  let forestId := (gSearch.player p0).library[1]!
  let goblinId := (gSearch.player p0).library[0]!
  let selfBlock := (librarySearchBlock gSearch (some p0)).getD ""
  let oppBlock := (librarySearchBlock gSearch (some p1)).getD ""
  let selfSnap := snapshot gSearch (some p0)
  let oppSnap := snapshot gSearch (some p1)
  mentions selfBlock "CR 701.23a" &&
    mentions selfBlock "library will be shuffled" &&
    mentions selfBlock s!"* {forestId} Forest" &&
    mentions selfBlock s!"  {goblinId} Raging Goblin" &&
    !mentions selfBlock s!"* {goblinId}" &&
    mentions selfSnap s!"* {forestId} Forest" &&
    mentions selfSnap s!"  {goblinId} Raging Goblin" &&
    mentions oppBlock "(hidden)" &&
    !mentions oppBlock (toString forestId) &&
    !mentions oppBlock "Basic Land" &&
    !mentions oppBlock "Raging Goblin" &&
    !mentions oppSnap "Raging Goblin" &&
    mentions (header gSearch (some p1)) "searching library for a Forest card" &&
    !mentions (header gSearch (some p1)) "1 card(s)"

-- 2. A 0-match mandatory search on a non-empty library still displays every
--    card in the library and instructs `decline` to finish and shuffle.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) mountain p0) ragingGoblin p0
  let gSearch := g0.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  let block := (librarySearchBlock gSearch (some p0)).getD ""
  mentions block "no matching cards" &&
    mentions block "decline  finish searching" &&
    mentions block "Mountain" &&
    mentions block "Raging Goblin" &&
    mentions (header gSearch (some p0)) "no matching cards"

-- 3. Optional search prompts `accept` / `decline` WITHOUT revealing any library
--    cards; declining does not shuffle; accepting reveals the entire library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0
  let gOffer := g0.offerMaySearchBasics p0 1
  let offerBlock := (librarySearchBlock gOffer (some p0)).getD ""
  let offerSnap := snapshot gOffer (some p0)
  let gAccept := mustApply gOffer p0 .accept
  let acceptBlock := (librarySearchBlock gAccept (some p0)).getD ""
  mentions offerBlock "accept" &&
    mentions offerBlock "decline" &&
    mentions offerBlock "library is not shuffled" &&
    !mentions offerBlock "Forest" &&
    !mentions offerBlock "Raging Goblin" &&
    !mentions offerSnap "Raging Goblin" &&
    mentions acceptBlock "Forest" &&
    mentions acceptBlock "Raging Goblin" &&
    mentions acceptBlock "library will be shuffled"

-- 4. Multi-zone hand-and/or-library search hides the library until accepted;
--    declining shows only hand matches without the library; accepting shows both.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToHand (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) grizzlyBears p0
  let gOffer := g0.beginLibrarySearch p0 (·.isCreature) "a creature card"
    (.battlefield false) (alsoHand := true)
  let offerBlock := (librarySearchBlock gOffer (some p0)).getD ""
  let gHandOnly := mustApply gOffer p0 .decline
  let handBlock := (librarySearchBlock gHandOnly (some p0)).getD ""
  let gBoth := mustApply gOffer p0 .accept
  let bothBlock := (librarySearchBlock gBoth (some p0)).getD ""
  mentions offerBlock "search only your hand (library is not shuffled)" &&
    !mentions offerBlock "Raging Goblin" &&
    mentions handBlock "Grizzly Bears" &&
    mentions handBlock "library is not shuffled" &&
    !mentions handBlock "Raging Goblin" &&
    mentions bothBlock "Eligible in hand:" &&
    mentions bothBlock "Grizzly Bears" &&
    mentions bothBlock "Raging Goblin" &&
    mentions bothBlock "library will be shuffled"

-- 5. CR 724.5: a player controlling the searching player can see their library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addToLibraryTop (emptyLibrary afterDraw p0) forest p0
  let gCtrl := g0.setPlayerControl p1 p0
  let gSearch := gCtrl.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  canSeeSearch gSearch (some p1) p0 &&
    mentions ((librarySearchBlock gSearch (some p1)).getD "") "Forest"

-- 6. Graveyard-or-library search with 0 matching cards still prompts
--    `maySearchLibrary` without revealing the library; accepting shows the full unstarred library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0
  let gOffer := g0.beginLibrarySearch p0
    (fun c => c.isArtifact && c.isCreature && c.manaValue ≤ 2)
    "an artifact creature card" (.battlefield false #[(.plusOnePlusOne, 2)])
    (alsoGraveyard := true)
  let offerBlock := (librarySearchBlock gOffer (some p0)).getD ""
  let gAccept := mustApply gOffer p0 .accept
  let acceptBlock := (librarySearchBlock gAccept (some p0)).getD ""
  mentions offerBlock "search only your graveyard (library is not shuffled)" &&
    !mentions offerBlock "Raging Goblin" &&
    mentions acceptBlock "no matching cards" &&
    mentions acceptBlock "Raging Goblin" &&
    !mentions acceptBlock "* " &&
    mentions (header gAccept (some p0)) "no matching cards"

-- 7. Warp Core ("you may search your library for a basic land card, reveal it,
--    put it into your hand, then shuffle") prompts accept/decline before
--    showing any library cards, whereas Loyal Tutor ("Search your library for a
--    planeswalker card, reveal it, then shuffle and put that card on top") is
--    mandatory and immediately displays the full library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0
  let gWarp := g0.applyTriggeredAbility p0 warpCore.triggeredAbilities[0]! none #[]
  let warpOffer := (librarySearchBlock gWarp (some p0)).getD ""
  let gWarpAcc := mustApply gWarp p0 .accept
  let warpSearch := (librarySearchBlock gWarpAcc (some p0)).getD ""
  let gTutor := g0.applyAbilityEffect p0 loyalTutor.spellEffect.get! #[]
  let tutorSearch := (librarySearchBlock gTutor (some p0)).getD ""
  (match gWarp.pending with | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch { action := .finishSearch .hand .., .. } ..) ..) => true | _ => false) &&
    mentions warpOffer "do not search (library is not shuffled)" &&
    !mentions warpOffer "Forest" &&
    !mentions warpOffer "Raging Goblin" &&
    mentions warpSearch "Forest" &&
    mentions warpSearch "Raging Goblin" &&
    (match gTutor.pending with | .resolutionChoice _ (.chooseObjects { policy := .range _ 1 _ _, action := .finishSearch .topAfterShuffle .., .. }) => true | _ => false) &&
    mentions tutorSearch "Raging Goblin" &&
    mentions tutorSearch "Forest"

-- 8. Fblthp, Knows the Way uses the full-library choice with distinct-name
--    hinting instead of auto-resolving.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0) island p0
  let g0 := addPermanent g0 fblthpKnowsTheWay p0 p0
  let srcId := (namedPermanent g0 "Fblthp, Knows the Way").id
  let g0 := g0.record (GameEvent.announced g0.turnNumber srcId (x := some 2))
  let gSearch := g0.applyAbilityEffect p0 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some srcId)
  let block := (librarySearchBlock gSearch (some p0)).getD ""
  (match gSearch.pending with | .resolutionChoice _ (.chooseObjects { policy := .range _ 2 _ true, action := .finishSearch .hand .., .. }) => true | _ => false) &&
    mentions block "with different names" &&
    mentions block "Forest" &&
    mentions block "Island" &&
    mentions block "Raging Goblin" &&
    mentions (header gSearch (some p0)) "with different names"

-- Permanent counter rendering (CR 122.1):
-- 1. `countersClause` omits zero-count entries, sums duplicates in canonical
--    `CounterKind.all` order, and every `CounterKind` renders on a permanent.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addPermanent started grizzlyBears p0 p0
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let onlyZero : GameObject :=
    { bears0 with status := { counters := #[(.stun, 0), (.charge, 0)] } }
  let dupes : GameObject :=
    { bears0 with status := { counters := #[(.stun, 1), (.plusOnePlusOne, 2), (.stun, 2), (.shield, 0)] } }
  countersClause bears0 == "" &&
    countersClause onlyZero == "" &&
    countersClause dupes == " +1/+1×2, stun×3" &&
    CounterKind.all.all fun k =>
      let g := g0.recordPutCounters bears0.id k 2 (byPlayer := some p0)
      let o := namedPermanent g "Grizzly Bears"
      let expected := s!"{k.oracleName}×2"
      countersClause o == s!" {expected}" &&
        mentions (objectLine g o) expected

-- 2. A permanent with several counter kinds (including multi-word names like
--    `first strike` and `double strike`) shows every counter in canonical order
--    across `objectLine`, `zoneLine`, `zoneBlock`, `battlefieldBlock`, and `snapshot`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g := addPermanent started grizzlyBears p0 p0
  let bid := (namedPermanent g "Grizzly Bears").id
  let g := g.recordPutCounters bid .doubleStrike 1 (byPlayer := some p0)
  let g := g.recordPutCounters bid .stun 2 (byPlayer := some p0)
  let g := g.recordPutCounters bid .plusOnePlusOne 3 (byPlayer := some p0)
  let g := g.recordPutCounters bid .firstStrike 1 (byPlayer := some p0)
  let g := g.recordPutCounters bid .shield 1 (byPlayer := some p0)
  let bears := namedPermanent g "Grizzly Bears"
  let expected := "+1/+1×3, stun×2, shield×1, first strike×1, double strike×1"
  countersClause bears == s!" {expected}" &&
    mentions (objectLine g bears) expected &&
    mentions (objectLine g bears) "5/5" &&
    mentions (objectLine g bears) "first strike, double strike" &&
    mentions (zoneLine g .battlefield bears.id) expected &&
    mentions (zoneBlock g .battlefield) expected &&
    mentions (battlefieldBlock g) expected &&
    mentions (snapshot g) expected

-- 3. Planeswalkers show loyalty counters; adding or removing loyalty counters
--    without changing battlefield occupants updates `battlefieldView` and marks
--    `.battlefield` in `changedZones`.
#guard
  let jace2 := namedPermanent empoweredJace "Jace"
  let jace5 := namedPermanent empoweredJaceAgain "Jace"
  let g4 := empoweredJaceAgain.recordRemoveCounters jace5.id .loyalty 1 (byPlayer := some ⟨0⟩)
  let jace4 := namedPermanent g4 "Jace"
  mentions (objectLine empoweredJace jace2) "loyalty×2" &&
    mentions (battlefieldBlock empoweredJace) "loyalty×2" &&
    mentions (snapshot empoweredJace) "loyalty×2" &&
    mentions (objectLine empoweredJaceAgain jace5) "loyalty×5" &&
    mentions (zoneBlock empoweredJaceAgain .battlefield) "loyalty×5" &&
    (zoneObjectIds empoweredJace .battlefield) == (zoneObjectIds empoweredJaceAgain .battlefield) &&
    battlefieldView empoweredJace != battlefieldView empoweredJaceAgain &&
    (changedZones empoweredJace empoweredJaceAgain).contains .battlefield &&
    mentions (objectLine g4 jace4) "loyalty×4" &&
    (changedZones empoweredJaceAgain g4).contains .battlefield

-- 4. Sagas show lore counters on entry and as chapters advance, and non-creature
--    artifacts/enchantments show all counters on them.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g1 := enterSaga (readyMain afterDraw) burnBurnTreeAndFern
  let saga1 := namedPermanent g1 "Burn, Burn, Tree and Fern"
  let g2 := g1.recordPutCounters saga1.id .lore 1 (byPlayer := some p0)
  let saga2 := namedPermanent g2 "Burn, Burn, Tree and Fern"
  let gArt := addPermanent started wayfarersBauble p0 p0
  let artId := (namedPermanent gArt "Wayfarer's Bauble").id
  let gArt := gArt.recordPutCounters artId .charge 3 (byPlayer := some p0)
  let gArt := gArt.recordPutCounters artId .time 2 (byPlayer := some p0)
  let art := namedPermanent gArt "Wayfarer's Bauble"
  mentions (objectLine g1 saga1) "lore×1" &&
    mentions (battlefieldBlock g1) "lore×1" &&
    mentions (objectLine g2 saga2) "lore×2" &&
    (changedZones g1 g2).contains .battlefield &&
    mentions (objectLine gArt art) "charge×3, time×2" &&
    mentions (battlefieldBlock gArt) "charge×3, time×2" &&
    mentions (snapshot gArt) "charge×3, time×2"

-- 5. Attached permanents (Equipment/Auras) show their counters when listed
--    under their host, and changing counters on them marks `.battlefield` changed.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := spearEquipped
  let spearId := (namedPermanent g0 "Ragged Short Spear").id
  let g1 := g0.recordPutCounters spearId .charge 2 (byPlayer := some p0)
  let g1 := g1.recordPutCounters spearId .hope 1 (byPlayer := some p0)
  let spear1 := namedPermanent g1 "Ragged Short Spear"
  mentions (objectLine g1 spear1) "hope×1, charge×2" &&
    mentions (zoneBlock g1 .battlefield) "hope×1, charge×2" &&
    mentions (battlefieldBlock g1) "hope×1, charge×2" &&
    mentions (snapshot g1) "hope×1, charge×2" &&
    (changedZones g0 g1).contains .battlefield

-- 6. Reducing a keyword counter from 2 to 1 (while the creature keeps the
--    keyword) still marks `.battlefield` changed, removing the last counter
--    clears the clause, and losing an ability in Layer 6 still displays the
--    counter physically on the permanent (CR 122.1b / 613.1f).
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addPermanent started grizzlyBears p0 p0
  let bid := (namedPermanent g0 "Grizzly Bears").id
  let g2 := g0.recordPutCounters bid .flying 2 (byPlayer := some p0)
  let g1 := g2.recordRemoveCounters bid .flying 1 (byPlayer := some p0)
  let g0' := g1.recordRemoveCounters bid .flying 1 (byPlayer := some p0)
  let gInd := g0.recordPutCounters bid .indestructible 1 (byPlayer := some p0)
  let gLost := gInd.createEffect (.loseIndestructibleUntilEot bid)
  let lostBears := namedPermanent gLost "Grizzly Bears"
  mentions (objectLine g2 (namedPermanent g2 "Grizzly Bears")) "flying×2" &&
    mentions (objectLine g1 (namedPermanent g1 "Grizzly Bears")) "flying×1" &&
    (changedZones g2 g1).contains .battlefield &&
    !mentions (objectLine g0' (namedPermanent g0' "Grizzly Bears")) "flying×" &&
    (changedZones g1 g0').contains .battlefield &&
    mentions (objectLine gInd (namedPermanent gInd "Grizzly Bears")) "indestructible×1 indestructible" &&
    mentions (objectLine gLost lostBears) "indestructible×1" &&
    !mentions (objectLine gLost lostBears) "indestructible×1 indestructible"

-- Library top-or-bottom placement rendering (`Pending.chooseLibraryPlacement`):
-- 1. Standard top-or-bottom choice shows `mode 1` / `mode 2` in `header`,
--    `libraryPlacementBlock`, and `snapshot`.
#guard
  let bear := namedPermanent ownerLibraryChoice "Grizzly Bears"
  let hdr := header ownerLibraryChoice
  let block := (libraryPlacementBlock ownerLibraryChoice).getD ""
  let snap := snapshot ownerLibraryChoice
  libraryPlacementTopLabel? ownerLibraryChoice == some "top" &&
    mentions hdr "[choose top (mode 1) or bottom (mode 2) (Nissa)]" &&
    mentions block s!"Nissa puts {bear.id} Grizzly Bears on top or bottom of their library:" &&
    mentions block "mode 1  put on top of your library" &&
    mentions block "mode 2  put on the bottom of your library" &&
    mentions snap "[choose top (mode 1) or bottom (mode 2) (Nissa)]" &&
    mentions snap "mode 1  put on top of your library" &&
    mentions snap "mode 2  put on the bottom of your library"

-- 2. A `chooseBranch` with `.fromTop (.const 1)` describes `mode 1` as
--    "second from the top", while a direct non-branch placement still prompts
--    `mode 1` (top) / `mode 2` (bottom), and a non-library branch omits the
--    library placement block and keeps `[choose one ...]`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addPermanent afterDraw grizzlyBears p0 p0
  let bear := namedPermanent g0 "Grizzly Bears"
  let gSecond := g0.applyEffect p0
    (Effect.mkSpell .anyTarget
      (.moveZone (.target 0) (.library .owner (.fromTop (.const 1)) true) .put {}))
    #[Target.permanent bear.id]
  let gDirect := g0.change (.pending (.resolutionChoice p0 (.chooseOption (.mode (.interp true "top" (some bear.id)) #[0, 1] "put on top or bottom of library"))))
  let gGeneric := g0.changes #[
    .pushTask (.interp {
      ctx := { controller := p0 }, queue := #[],
      stack := #[.chooseBranch #[Instruction.drawFixed 1, Instruction.noop] false] }),
    .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none) #[0, 1] "choose one")))]
  let secondBlock := (libraryPlacementBlock gSecond).getD ""
  libraryPlacementTopLabel? gSecond == some "second from the top" &&
    mentions (header gSecond) "[choose second from the top (mode 1) or bottom (mode 2) (Chandra)]" &&
    mentions secondBlock s!"Chandra puts {bear.id} Grizzly Bears second from the top or on the bottom of their library:" &&
    mentions secondBlock "mode 1  put second from the top of your library" &&
    mentions secondBlock "mode 2  put on the bottom of your library" &&
    libraryPlacementTopLabel? gDirect == some "top" &&
    mentions (header gDirect) "[choose top (mode 1) or bottom (mode 2) (Chandra)]" &&
    (libraryPlacementBlock gDirect).isSome &&
    (libraryPlacementTopLabel? gGeneric).isNone &&
    (libraryPlacementBlock gGeneric).isNone &&
    mentions (header gGeneric) "[choose one (Chandra)]" &&
    !mentions (header gGeneric) "mode 1"

-- Phase 8: `changedZones` short-circuits cleanly across inert priority passes
-- (no battlefield/stack diff) while still detecting permanent tap changes.
#guard
  let g0 := addPermanent afterDraw mountain ⟨0⟩ ⟨0⟩
  let land := namedPermanent g0 "Mountain"
  let gPass := mustApply g0 ⟨0⟩ .pass
  let gTap := mustApply g0 ⟨0⟩ (.tapForMana land.id (.colored .red))
  changedZones g0 gPass == #[] &&
    changedZones g0 gTap == #[.battlefield]

-- Phase 22 (1): `soleLegalTarget?` respects optional target slots (CR 115.1c).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addPermanent afterDraw grizzlyBears p1 p1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- 1a. Optional single-slot `"up to one target creature"` with 1 legal target -> `soleLegalTarget? == none`.
  let optSpell : CardDef := {
    name := "P22 OptTarget"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .creature, count := .upTo 1 }] }
        body := Instruction.destroy (.target 0)
      }
    }
  }
  let gOpt0 := insertObject g0 optSpell p0 (.hand p0)
  let gOptPrompt := mustApply gOpt0 p0 (.cast (gOpt0.player p0).hand.back!)
  -- 1b. Mandatory single-target spell with 1 legal target -> `soleLegalTarget? == some (.permanent bearId)`.
  let mandSpell : CardDef := {
    name := "P22 MandTarget"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .creature }] }
        body := Instruction.destroy (.target 0)
      }
    }
  }
  let gMand0 := insertObject g0 mandSpell p0 (.hand p0)
  let gMandPrompt := mustApply gMand0 p0 (.cast (gMand0.player p0).hand.back!)
  -- 1c. Live `cloakAndDaggerEntwined` slot 1 (`"up to one target creature they control"`)
  --     with 1 creature controlled by `p1` -> `soleLegalTarget? == none`.
  let gCd0 := insertObject g0 cloakAndDaggerEntwined p0 (.hand p0)
  let (gCdEnt, _) := gCd0.putOntoBattlefield (gCd0.player p0).hand.back! p0
  let gCdSlot0 := gCdEnt.receivePriority p0
  let gCdSlot1 := mustApply gCdSlot0 p0 (.target (.player p1))
  soleLegalTarget? gOptPrompt == none &&
    soleLegalTarget? gMandPrompt == some (.permanent bearId) &&
    soleLegalTarget? gCdSlot1 == none

-- Phase 22 (2): Multiplayer `hasLegalBlock` filters attackers by `currentBlockersPlayer`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let atkDef : CardDef := creature "P22 Attacker" ManaCost.empty #[.soldier] 2 2
  let blkDef : CardDef := creature "P22 Blocker" ManaCost.empty #[.soldier] 2 2
  let gMpBase :=
    addPermanent
      (addPermanent
        (afterDraw.change (.addPlayer { id := p2, name := "Liliana" }))
        atkDef p0 p0)
      blkDef p2 p2
  let atkId := (namedPermanent gMpBase "P22 Attacker").id
  let gAtkP1 :=
    let gComb := gMpBase.beginStep .declareAttackers
    let gDec := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    mustApply (mustApply (mustApply gDec p0 .pass) p1 .pass) p2 .pass
  let gAtkP2 :=
    let gComb := gMpBase.beginStep .declareAttackers
    let gDec := mustApply gComb p0 (.declareAttackers #[atkId] (some p2))
    mustApply (mustApply (mustApply gDec p0 .pass) p1 .pass) p2 .pass
  gAtkP1.step == .declareBlockers &&
    gAtkP1.currentBlockersPlayer == p1 &&
    !hasLegalBlock gAtkP1 &&
    gAtkP2.step == .declareBlockers &&
    gAtkP2.currentBlockersPlayer == p2 &&
    hasLegalBlock gAtkP2

-- Phase 22 (3): `ProposalCostKind.beholdQuality` header rendering.
#guard
  let p0 : PlayerId := ⟨0⟩
  let gBeholdHdr :=
    afterDraw.change (.pending (.resolutionChoice p0
      (.payProposalCost ⟨1⟩ (.beholdQuality .jace true))))
  mentions (header gBeholdHdr) "behold a Jace"

-- CR 702.143a: Face-down foretold exile visibility keys off `foretoldBy`, not `owner`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let ftDef : CardDef :=
    { name := "Secret Foretold Spell"
      manaCost := ManaCost.ofGeneric 4
      types := #[.sorcery]
      keywords := #[.foretell (CostSpec.ofGeneric 2)] }
  let g0 := addToHand afterDraw ftDef p0
  let card := handCardNamed g0 p0 "Secret Foretold Spell"
  let g1 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == card.id then { o with owner := p1 } else o }
  let g1 := g1.record (GameEvent.manaAdded g1.turnNumber p0 (Array.replicate 2 { mana := .colorless }))
  let g2 := mustApply g1 p0 (.foretell card.id)
  let snapP0 := snapshot g2 (viewer := some p0)
  let snapP1 := snapshot g2 (viewer := some p1)
  let zoneP0 := zoneBlock g2 .exile (viewer := some p0)
  let zoneP1 := zoneBlock g2 .exile (viewer := some p1)
  mentions snapP0 "Secret Foretold Spell" &&
    !mentions snapP1 "Secret Foretold Spell" &&
    mentions snapP1 "face-down exiled card" &&
    mentions zoneP0 "Secret Foretold Spell" &&
    !mentions zoneP1 "Secret Foretold Spell" &&
    mentions zoneP1 "face-down exiled card"

-- CR 702.155a: Read ahead prompt labels each 1-based `mode <n>` with its actual starting chapter number.
#guard
  let gReadAhead : Game := afterDraw.change (.pending (.chooseReplacement ⟨0⟩ #[
    { kind := .entersWithSagaLoreChoice 1, object := some ⟨99⟩ },
    { kind := .entersWithSagaLoreChoice 2, object := some ⟨99⟩ },
    { kind := .entersWithSagaLoreChoice 3, object := some ⟨99⟩ }]))
  let raBlock := (replacementChoiceBlock gReadAhead).getD ""
  mentions (header gReadAhead) "read ahead: choose starting chapter: chapter 1 (mode 1), chapter 2 (mode 2), chapter 3 (mode 3)" &&
    mentions raBlock "mode 1  chapter 1" &&
    mentions raBlock "mode 2  chapter 2" &&
    mentions raBlock "mode 3  chapter 3"

-- CR 702.38a: Amplify prompt header shows reveal-from-hand instructions.
#guard
  let gAmplify : Game := afterDraw.change (.pending (.chooseReplacement ⟨0⟩ #[
    { kind := .amplifyReveal 0 ⟨42⟩, object := some ⟨99⟩, player := some ⟨0⟩ },
    { kind := .amplifyDone 0, object := some ⟨99⟩, player := some ⟨0⟩ }]))
  mentions (header gAmplify) "reveal a matching card from hand for amplify (choose <id>), or decline to finish (Chandra)"

-- CR 702.27a: Buyback prompt renders cost and accept/decline instructions.
#guard
  let gBuyback : Game := afterDraw.change (.pending (.resolutionChoice ⟨0⟩
    (.chooseOption (.buyback (CostSpec.ofGeneric 3)))))
  mentions (header gBuyback) "pay buyback {3} to return this spell to its owner's hand as it resolves (CR 702.27a, accept/mode 0, or decline/mode 1)"

-- CR 118.9 / Forge Anew + Skyseer's Chariot: equip alternative-cost prompt includes
-- adjusted mana surcharges alongside nonmana items (both pure-nonmana and mixed printed costs).
#guard
  let energyOnly : CostSpec := { items := #[.payPlayerCounters (.count (.const 2)) .energy] }
  let mixedCost : CostSpec := { items := #[.mana (ManaCost.ofGeneric 1), .payPlayerCounters (.count (.const 2)) .energy] }
  let gSurOnly : Game := afterDraw.change (.pending (.resolutionChoice ⟨0⟩
    (.chooseOption (.equipFreeAlt (ManaCost.ofGeneric 2) (ManaCost.ofGeneric 2) energyOnly))))
  let gSurMixed : Game := afterDraw.change (.pending (.resolutionChoice ⟨0⟩
    (.chooseOption (.equipFreeAlt (ManaCost.ofGeneric 3) (ManaCost.ofGeneric 2) mixedCost))))
  mentions (header gSurOnly) "choose equip cost: 0 {2} (alternative cost), 1 {2}, Pay {E}{E} (printed cost)" &&
    mentions (header gSurMixed) "choose equip cost: 0 {2} (alternative cost), 1 {3}, Pay {E}{E} (printed cost)"

-- CR 702.170a / Fblthp ruling 10618: demo `plot <id>` handles both auto-selected library plot and dual-cost prompt,
-- plus explicit `plot <id> library` / `plot <id> printed` selection.
#guard
  let fblthpDef : CardDef :=
    fromOracle [
      "Fblthp Demo Test",
      "{1}{U}{U}",
      "Legendary Creature — Homunculus",
      "1/1",
      "You may look at the top card of your library any time.",
      "The top card of your library has plot. The plot cost is equal to its mana cost.",
      "You may plot nonland cards from the top of your library."
    ]
  let sharpshooterDef : CardDef :=
    fromOracle [
      "Longhorn Demo Test",
      "{2}{R}",
      "Creature — Minotaur Rogue",
      "3/3",
      "Reach",
      "Plot {3}{R}"
    ]
  let g0 := addToLibraryTop (addPermanent (skipTo started .precombatMain 40) fblthpDef ⟨0⟩ ⟨0⟩) sharpshooterDef ⟨0⟩
  let topId := (g0.player ⟨0⟩).library.back!
  let idStr := toString topId.raw
  -- Pool {2}{R}: `plot <id>` automatically uses Fblthp's {2}{R} cost!
  let g2R := (g0.addMana ⟨0⟩ .colorless 2).addMana ⟨0⟩ (.colored .red) 1
  let ok2R := match applyInteractiveAction g2R ⟨0⟩ "plot" [idStr] with
    | .ok g' => (g'.player ⟨0⟩).manaPool.isEmpty &&
        g'.objects.any (fun o => o.zone == .exile && g'.name o == "Longhorn Demo Test" && o.status.plottedTurn.isSome)
    | .error _ => false
  -- Pool {3}{R}: `plot <id>` opens `.plotCost` prompt showing both {3}{R} and {2}{R}; `mode 1` picks Fblthp's {2}{R}!
  let g3R := (g0.addMana ⟨0⟩ .colorless 3).addMana ⟨0⟩ (.colored .red) 1
  let okPrompt := match applyInteractiveAction g3R ⟨0⟩ "plot" [idStr] with
    | .ok gP =>
      mentions (header gP) "choose a plot cost for Longhorn Demo Test (CR 702.170a): 0 {3}{R}, 1 {2}{R}" &&
      (match applyInteractiveAction gP ⟨0⟩ "mode" ["2"] with
        | .ok gDone => (gDone.player ⟨0⟩).manaPool.total == 1 &&
            gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Longhorn Demo Test" && o.status.plottedTurn.isSome)
        | .error _ => false)
    | .error _ => false
  -- Pool {3}{R}: explicit `plot <id> library` and `plot <id> printed` work directly!
  let okExplicitLib := match applyInteractiveAction g3R ⟨0⟩ "plot" [idStr, "library"] with
    | .ok gDone => (gDone.player ⟨0⟩).manaPool.total == 1 &&
        gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Longhorn Demo Test" && o.status.plottedTurn.isSome)
    | .error _ => false
  let okExplicitPrinted := match applyInteractiveAction g3R ⟨0⟩ "plot" [idStr, "printed"] with
    | .ok gDone => (gDone.player ⟨0⟩).manaPool.isEmpty &&
        gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Longhorn Demo Test" && o.status.plottedTurn.isSome)
    | .error _ => false
  ok2R && okPrompt && okExplicitLib && okExplicitPrinted

-- CR 406.3 / MKM Connecting the Dots: face-down exiled card is hidden from ALL players, including its owner,
-- across snapshots, zone blocks, public `g.log`, player-facing `newLog`, and return-to-hand logs.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addPermanent (addPermanent (emptyHand (emptyHand (skipTo started .precombatMain 40) p0) p1) connectingTheDots p0 p0) grizzlyBears p0 p0
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let g0 := addToLibraryTop g0 forest p0
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let logStart := gAtk.log.size
  let g1 := Idle.settle (mustApply gAtk p0 (.declareAttackers #[bear.id])) 40
  match (g1.zoneObjects .exile).find? (fun o => o.status.faceDown && o.printed.name == "Forest") with
  | none => false
  | some exForest =>
    let snapP0 := snapshot g1 (viewer := some p0)
    let snapP1 := snapshot g1 (viewer := some p1)
    let zoneP0 := zoneBlock g1 .exile (viewer := some p0)
    let zoneP1 := zoneBlock g1 .exile (viewer := some p1)
    let rawLogs := newLog g1 logStart none
    let logsP0 := newLog g1 logStart (some p0)
    let logsP1 := newLog g1 logStart (some p1)
    -- Also activate Connecting the Dots' sacrifice ability in postcombat main: Forest returns to p0's hand
    -- without leaking its name in the public return log.
    let gMain2 := (skipTo g1 .postcombatMain 40)
      |>.addMana p0 (.colored .red) 1
      |>.addMana p0 .colorless 1
    let ctd := namedPermanent gMain2 "Connecting the Dots"
    let retLogStart := gMain2.log.size
    let gRet := Idle.settle (mustApply (mustApply gMain2 p0 (.activate ctd.id 0)) p0 .pay) 40
    let retLogs := newLog gRet retLogStart (some p1)
    let retOk :=
      (gRet.handObjects p0).any (fun o => o.printed.name == "Forest") &&
      !retLogs.any (fun s => mentions s "Forest") &&
      retLogs.any (fun s => mentions s "A face-down exiled card is returned to")
    !canSeeExiledObject g1 exForest (some p0) &&
    !canSeeExiledObject g1 exForest (some p1) &&
    !mentions snapP0 "Forest" &&
    !mentions snapP1 "Forest" &&
    !mentions zoneP0 "Forest" &&
    !mentions zoneP1 "Forest" &&
    mentions snapP0 "face-down exiled card" &&
    mentions zoneP0 "face-down exiled card" &&
    rawLogs.any (· == "A card is exiled face down") &&
    !rawLogs.any (fun s => mentions s "Forest") &&
    !logsP0.any (fun s => mentions s "Forest") &&
    !logsP1.any (fun s => mentions s "Forest") &&
    redactLogLine g1 p0 "Forest is exiled face down" == "A card is exiled face down" &&
    redactLogLine g1 p1 "Forest is exiled face down" == "A card is exiled face down" &&
    retOk

-- CR 406.3 / MKM Outrageous Robbery (Ruling 11549): caster may look at face-down exiled cards,
-- owner may NOT, public/unauthorized logs never leak the hidden card name, and once the caster
-- leaves the game no player may look at them.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := (addToHand (emptyHand (emptyHand (skipTo started .precombatMain 40) p0) p1) outrageousRobbery p0)
    |>.addMana p0 (.colored .black) 2
    |>.addMana p0 .colorless 1
  let g0 := addToLibraryTop g0 grizzlyBears p1
  let rob := handCardNamed g0 p0 "Outrageous Robbery"
  let logStart := g0.log.size
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 p0 (.cast rob.id)) p0 (.chooseX 1)) p0 (.target (.player p1))) p0 .pay) 40
  let twoPlayerOk :=
    match (g1.zoneObjects .exile).find? (fun o => o.status.faceDown && o.printed.name == "Grizzly Bears") with
    | none => false
    | some exBear =>
      let snapP0 := snapshot g1 (viewer := some p0)
      let snapP1 := snapshot g1 (viewer := some p1)
      let rawLogs := newLog g1 logStart none
      let logsP1 := newLog g1 logStart (some p1)
      canSeeExiledObject g1 exBear (some p0) &&
      !canSeeExiledObject g1 exBear (some p1) &&
      mentions snapP0 "Grizzly Bears" &&
      !mentions snapP1 "Grizzly Bears" &&
      mentions snapP1 "face-down exiled card" &&
      rawLogs.any (· == "A card is exiled face down") &&
      !rawLogs.any (fun s => mentions s "Grizzly Bears") &&
      !logsP1.any (fun s => mentions s "Grizzly Bears") &&
      redactLogLine g1 p0 "Grizzly Bears is exiled face down" == "Grizzly Bears is exiled face down" &&
      redactLogLine g1 p1 "Grizzly Bears is exiled face down" == "A card is exiled face down"
  -- 3-player game: after caster p0 leaves the game (concedes), NO player may look at the exiled card (Ruling 11549).
  let g3 := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) p0) p1) p2
  let g3 := (addToHand g3 outrageousRobbery p0)
    |>.addMana p0 (.colored .black) 2
    |>.addMana p0 .colorless 1
  let g3 := addToLibraryTop g3 grizzlyBears p1
  let rob3 := handCardNamed g3 p0 "Outrageous Robbery"
  let logStart3 := g3.log.size
  let g3Ex := Idle.settle (mustApply (mustApply (mustApply (mustApply g3 p0 (.cast rob3.id)) p0 (.chooseX 1)) p0 (.target (.player p1))) p0 .pay) 60
  let g3Left := g3Ex.concede p0
  let afterLeaveOk :=
    match (g3Left.zoneObjects .exile).find? (fun o => o.status.faceDown && o.printed.name == "Grizzly Bears") with
    | none => false
    | some exBear =>
      !canSeeExiledObject g3Left exBear (some p0) &&
      !canSeeExiledObject g3Left exBear (some p1) &&
      !canSeeExiledObject g3Left exBear (some p2) &&
      !mentions (snapshot g3Left (viewer := some p1)) "Grizzly Bears" &&
      !mentions (snapshot g3Left (viewer := some p2)) "Grizzly Bears" &&
      !(newLog g3Left logStart3 (some p1)).any (fun s => mentions s "Grizzly Bears") &&
      !(newLog g3Left logStart3 (some p2)).any (fun s => mentions s "Grizzly Bears") &&
      redactLogLine g3Left p0 "Grizzly Bears is exiled face down" == "A card is exiled face down" &&
      redactLogLine g3Left p1 "Grizzly Bears is exiled face down" == "A card is exiled face down" &&
      redactLogLine g3Left p2 "Grizzly Bears is exiled face down" == "A card is exiled face down"
  twoPlayerOk && afterLeaveOk

-- Mob Verdict (MKC): prompt lists numbered living nominees excluding the current voter in APNAP order,
-- without leaking prior secret votes.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) p0) p1) p2
  let g0 := (addToHand g0 mobVerdict p0)
    |>.addMana p0 (.colored .red) 2
    |>.addMana p0 .colorless 2
  let mv := handCardNamed g0 p0 "Mob Verdict"
  let gCast := mustApply (mustApply g0 p0 (.cast mv.id)) p0 .pay
  let gV0 := mustApply (mustApply (mustApply gCast p0 .pass) p1 .pass) p2 .pass
  let h0 := header gV0
  -- Alice votes for Bob (mode 0); Bob's prompt must show 0=Alice, 1=Charlie and not reveal Alice's vote.
  let gV1 := mustApply gV0 p0 (.chooseMode 0)
  let h1 := header gV1
  mentions h0 "0=Bob, 1=Charlie" &&
    !mentions h0 "0=Alice" &&
    mentions h1 "0=Alice, 1=Charlie" &&
    !mentions h1 "0=Bob" &&
    !mentions h1 "1=Bob" &&
    !mentions h1 "voted for"

-- Extrapolate the Impossible (2-player + 3-player + visibility + decline):
-- 1. When resolving, `objectChoiceBlock` and `snapshot` display the revealer's
--    outside-the-game options (with object IDs, full printed faces, and the
--    `choose <id> <id> (2 with different names)  or  decline` hint) to the
--    revealer and omniscient views, while hiding them from opponents and
--    controlling players (CR 400.2 / 724.5b).
-- 2. Once two cards are revealed, `objectChoiceBlock` and `snapshot` display
--    both revealed cards (with IDs and faces, and NOT unrevealed sideboard
--    cards) to the choosing opponent and all other viewers (CR 701.16a).
-- 3. In 3-player games, `playerChoiceBlock` and `snapshot` display 1-based
--    `mode <n>` opponent options matching `applyInteractiveAsActor "mode"`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let setupExtrap (gBase : Game) : Game :=
    let g1 := gBase.changePlayer p0 (.sideboard #[hillGiant, crawWurm, grizzlyBears])
    let g2 := (addToHand (emptyHand g1 p0) extrapolateTheImpossible p0)
      |>.addMana p0 (.colored .black) 1
      |>.addMana p0 .colorless 1
    let card := handCardNamed g2 p0 "Extrapolate the Impossible"
    let gCast := mustApply (mustApply g2 p0 (.cast card.id)) p0 .pay
    let gRes := mustApply (mustApply gCast p0 .pass) p1 .pass
    if gRes.pending == .none && gRes.priority == p2 then mustApply gRes p2 .pass else gRes
  let gPrompt := setupExtrap (skipTo started .precombatMain 40)
  let outIds := (gPrompt.outsideCards p0).map (·.id)
  let hillId := (gPrompt.outsideCards p0).find? (·.name == "Hill Giant") |>.map (·.id) |>.getD ⟨0⟩
  let wurmId := (gPrompt.outsideCards p0).find? (·.name == "Craw Wurm") |>.map (·.id) |>.getD ⟨0⟩
  let bearId := (gPrompt.outsideCards p0).find? (·.name == "Grizzly Bears") |>.map (·.id) |>.getD ⟨0⟩
  let selfBlock := (objectChoiceBlock gPrompt (some p0)).getD ""
  let omniBlock := (objectChoiceBlock gPrompt none).getD ""
  let oppBlock := (objectChoiceBlock gPrompt (some p1)).getD ""
  let selfSnap := snapshot gPrompt (some p0)
  let oppSnap := snapshot gPrompt (some p1)
  let gCtrl := gPrompt.createEffect (.playerControl p1 p0)
  let ctrlBlock := (objectChoiceBlock gCtrl (some p1)).getD ""
  let ctrlChooseRejected :=
    match applyInteractiveAction gCtrl p1 "choose" [toString hillId, toString wurmId] with
    | .error msg => mentions msg "CR 724.5b"
    | .ok _ => false
  let ctrlDeclineOk :=
    match applyInteractiveAction gCtrl p1 "decline" [] with
    | .ok gDone => gDone.pending == .none
    | .error _ => false
  let ctrlLiveRes :=
    let gBaseCtrl := (skipTo started .precombatMain 40).createEffect (.playerControl p1 p0)
    let g1 := gBaseCtrl.changePlayer p0 (.sideboard #[hillGiant, crawWurm, grizzlyBears])
    let g2 := (addToHand (emptyHand g1 p0) extrapolateTheImpossible p0)
      |>.addMana p0 (.colored .black) 1
      |>.addMana p0 .colorless 1
    let card := handCardNamed g2 p0 "Extrapolate the Impossible"
    let gCast := mustApply (mustApply g2 p1 (.cast card.id)) p1 .pay
    mustApply (mustApply gCast p1 .pass) p1 .pass
  let ctrlLiveOk :=
    ctrlLiveRes.pending == .none &&
    (ctrlLiveRes.outsideCards p0).isEmpty &&
    ctrlLiveRes.log.any (fun s => mentions s "CR 724.5b") &&
    ctrlChooseRejected &&
    ctrlDeclineOk &&
    (match Agent.choose gCtrl p1 with | some .decline => true | _ => false)
  let step1Ok :=
    outIds.size == 3 &&
    mentions selfBlock "Chandra: may reveal two cards with different names from outside the game, or decline" &&
    mentions selfBlock "choose <id> <id> (2 with different names)  or  decline" &&
    mentions selfBlock s!"{hillId} Hill Giant" &&
    mentions selfBlock s!"{wurmId} Craw Wurm" &&
    mentions selfBlock s!"{bearId} Grizzly Bears" &&
    omniBlock == selfBlock &&
    mentions selfSnap s!"{hillId} Hill Giant" &&
    mentions selfSnap s!"{wurmId} Craw Wurm" &&
    mentions oppBlock "(hidden)" &&
    !mentions oppBlock "Hill Giant" &&
    !mentions oppBlock "Craw Wurm" &&
    !mentions oppBlock (toString hillId) &&
    !mentions oppSnap "Hill Giant" &&
    mentions ctrlBlock "(hidden)" &&
    mentions ctrlBlock "decline (cannot choose cards from outside the game under CR 724.5b)" &&
    !mentions ctrlBlock "Hill Giant" &&
    ctrlLiveOk
  -- Declining finishes cleanly with no pending object-choice block.
  let declineOk :=
    match applyInteractiveAsActor gPrompt "decline" [] with
    | .ok gDecl =>
      gDecl.pending == .none &&
      (objectChoiceBlock gDecl).isNone &&
      !(gDecl.handObjects p0).any (·.name == "Hill Giant")
    | .error _ => false
  -- Revealing Hill Giant and Craw Wurm prompts Nissa with both revealed options.
  let step2Ok :=
    match applyInteractiveAsActor gPrompt "choose" [toString hillId, toString wurmId] with
    | .error _ => false
    | .ok gOpp =>
      let nissaBlock := (objectChoiceBlock gOpp (some p1)).getD ""
      let chandraBlock := (objectChoiceBlock gOpp (some p0)).getD ""
      let nissaSnap := snapshot gOpp (some p1)
      let doneOk :=
        match applyInteractiveAsActor gOpp "choose" [toString hillId] with
        | .ok gDone =>
          gDone.pending == .none &&
          (objectChoiceBlock gDone).isNone &&
          (gDone.handObjects p0).any (·.name == "Hill Giant") &&
          (gDone.outsideCards p0).any (·.name == "Craw Wurm")
        | .error _ => false
      mentions nissaBlock "Nissa: choose one of the revealed cards" &&
        mentions nissaBlock "  choose <id>" &&
        !mentions nissaBlock "decline" &&
        mentions nissaBlock s!"{hillId} Hill Giant" &&
        mentions nissaBlock s!"{wurmId} Craw Wurm" &&
        !mentions nissaBlock "Grizzly Bears" &&
        chandraBlock == nissaBlock &&
        mentions nissaSnap s!"{hillId} Hill Giant" &&
        mentions nissaSnap s!"{wurmId} Craw Wurm" &&
        doneOk
  -- 3-player game: Alice chooses between Bob (mode 1) and Charlie (mode 2), then Charlie picks.
  let gPrompt3 := setupExtrap (skipTo miniThreePlayer .precombatMain 60)
  let hillId3 := (gPrompt3.outsideCards p0).find? (·.name == "Hill Giant") |>.map (·.id) |>.getD ⟨0⟩
  let wurmId3 := (gPrompt3.outsideCards p0).find? (·.name == "Craw Wurm") |>.map (·.id) |>.getD ⟨0⟩
  let mp3Ok :=
    match applyInteractiveAsActor gPrompt3 "choose" [toString hillId3, toString wurmId3] with
    | .error _ => false
    | .ok gPickOpp =>
      let pHdr := header gPickOpp
      let pBlock := (playerChoiceBlock gPickOpp).getD ""
      let pSnap := snapshot gPickOpp (some p0)
      mentions pHdr "choose an opponent to choose one of the revealed cards: mode 1 Bob, mode 2 Charlie" &&
        !mentions pHdr "0 Bob" &&
        mentions pBlock "Alice: choose an opponent to choose one of the revealed cards" &&
        mentions pBlock "mode 1  Bob" &&
        mentions pBlock "mode 2  Charlie" &&
        mentions pSnap "mode 1  Bob" &&
        mentions pSnap "mode 2  Charlie" &&
        match applyInteractiveAsActor gPickOpp "mode" ["2"] with
        | .error _ => false
        | .ok gP2 =>
          let p2Block := (objectChoiceBlock gP2 (some p2)).getD ""
          let p1Block := (objectChoiceBlock gP2 (some p1)).getD ""
          mentions p2Block "Charlie: choose one of the revealed cards" &&
            mentions p2Block s!"{hillId3} Hill Giant" &&
            mentions p2Block s!"{wurmId3} Craw Wurm" &&
            p1Block == p2Block &&
            match applyInteractiveAsActor gP2 "choose" [toString wurmId3] with
            | .ok gDone3 =>
              gDone3.pending == .none &&
              (gDone3.handObjects p0).any (·.name == "Craw Wurm")
            | .error _ => false
  step1Ok && declineOk && step2Ok && mp3Ok

-- `librarySearchBlock` also displays eligible cards outside the game (e.g.
-- `alsoOutside := true` searches) to the owner / omniscient view while hiding
-- them from opponents, excludes `.outside` under CR 724.5b when another player
-- controls the searcher, and `objectChoiceBlock` renders `.orderObjects` cards.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) forest p0
  let g0 := insertObject g0 hillGiant p0 (.outside p0)
  let hillOutId := (g0.outsideCards p0)[0]!.id
  let gSearch := g0.beginLibrarySearchObj p0 (fun o => o.name == "Hill Giant" || o.name == "Forest")
    "a card" .hand (count := 2) (alsoOutside := true) (distinctNames := true)
  let selfSearch := (librarySearchBlock gSearch (some p0)).getD ""
  let oppSearch := (librarySearchBlock gSearch (some p1)).getD ""
  let gCtrlSearch := (g0.createEffect (.playerControl p1 p0)).beginLibrarySearchObj p0
    (fun o => o.name == "Hill Giant" || o.name == "Forest")
    "a card" .hand (count := 2) (alsoOutside := true) (distinctNames := true)
  let ctrlSearchBlock := (librarySearchBlock gCtrlSearch (some p1)).getD ""
  -- Mid-search control (already-open `alsoOutside` search when Nissa takes control):
  -- header count reflects only the 1 legal library Forest (not 2), sideboard Hill Giant
  -- is hidden and rejected by `choose` under CR 724.5b, library Forest can still be chosen,
  -- and `Agent.choose` picks only the library Forest.
  let gMidCtrlSearch := gSearch.createEffect (.playerControl p1 p0)
  let midCtrlBlock := (librarySearchBlock gMidCtrlSearch (some p1)).getD ""
  let midCtrlHdr := header gMidCtrlSearch (some p1)
  let libId := (g0.player p0).library[0]!
  let midCtrlOutsideRejected :=
    match applyInteractiveAction gMidCtrlSearch p1 "choose" [toString hillOutId] with
    | .error msg => mentions msg "CR 724.5b"
    | .ok _ => false
  let midCtrlLibOk :=
    match applyInteractiveAction gMidCtrlSearch p1 "choose" [toString libId] with
    | .ok gDone => (gDone.handObjects p0).any (·.name == "Forest")
    | .error _ => false
  let midCtrlAgentOk :=
    match Agent.choose gMidCtrlSearch p1 with
    | some (.choosePermanents ids) => ids == #[libId]
    | _ => false
  let gOrder := g0.change (.pending (.resolutionChoice p0
    (.orderObjects #[libId] (.library p0) "order the cards on top of your library" true)))
  let selfOrder := (objectChoiceBlock gOrder (some p0)).getD ""
  let oppOrder := (objectChoiceBlock gOrder (some p1)).getD ""
  mentions selfSearch "Eligible outside the game:" &&
    mentions selfSearch s!"* {hillOutId} Hill Giant" &&
    mentions selfSearch "library and outside the game" &&
    mentions oppSearch "(hidden)" &&
    !mentions oppSearch "Hill Giant" &&
    mentions ctrlSearchBlock "Forest" &&
    !mentions ctrlSearchBlock "Hill Giant" &&
    !mentions ctrlSearchBlock "Eligible outside the game:" &&
    mentions midCtrlBlock "Forest" &&
    !mentions midCtrlBlock "Hill Giant" &&
    !mentions midCtrlBlock "Eligible outside the game:" &&
    mentions midCtrlHdr "of 1 card(s)" &&
    !mentions midCtrlHdr "of 2 card(s)" &&
    midCtrlOutsideRejected &&
    midCtrlLibOk &&
    midCtrlAgentOk &&
    mentions selfOrder "Chandra: order the cards on top of your library" &&
    mentions selfOrder "choose <id>... (last card on top)" &&
    mentions selfOrder s!"{libId} Forest" &&
    mentions oppOrder "(hidden)" &&
    !mentions oppOrder "Forest"

-- Hallowed Fountain (shock land): playing it pauses in `.chooseReplacement` and
-- renders `replacementChoiceBlock` (used by `printPendingPrompt` and `snapshot`)
-- showing `accept` to pay 2 life and `decline` to enter tapped without falsely
-- promising untapped entry; with Root Maze on the battlefield it notes that the
-- land still enters tapped; low life skips the prompt; synthetic fallback uses
-- `"it"`; empty choices return `none`; and 1-based `mode` numbering is aligned
-- across both `header` and `replacementChoiceBlock`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToHand (skipTo started .precombatMain 40) hallowedFountain p0
  let hf := handCardNamed g0 p0 "Hallowed Fountain"
  let gPlayed := mustApply g0 p0 (.playLand hf.id)
  let block := (replacementChoiceBlock gPlayed).getD ""
  let snap := snapshot gPlayed
  let hdr := header gPlayed
  let gRoot0 := addPermanent g0 rootMaze p0 p0
  let hfRoot := handCardNamed gRoot0 p0 "Hallowed Fountain"
  let gRootPlayed := mustApply gRoot0 p0 (.playLand hfRoot.id)
  let rootBlock := (replacementChoiceBlock gRootPlayed).getD ""
  let rootHdr := header gRootPlayed
  let rootAcceptTapped :=
    match applyInteractiveAsActor gRootPlayed "accept" [] with
    | .ok gAcc =>
      (gAcc.player p0).life == (gRoot0.player p0).life - 2 &&
        gAcc.battlefield.any (fun o => o.name == "Hallowed Fountain" && o.status.tapped)
    | .error _ => false
  let gLow0 := g0.loseLife p0 19
  let hfLow := handCardNamed gLow0 p0 "Hallowed Fountain"
  let gLowPlayed := mustApply gLow0 p0 (.playLand hfLow.id)
  let gSynthetic : Game := afterDraw.change (.pending (.chooseReplacement p0 #[
    { kind := .entersUntappedPayLife 2, object := some ⟨999⟩, player := some p0 },
    { kind := .entersTappedDeclinePayLife, object := some ⟨999⟩, player := some p0 }]))
  let gEmpty : Game := afterDraw.change (.pending (.chooseReplacement p0 #[]))
  let gColor : Game := afterDraw.change (.pending (.chooseReplacement p0 #[
    { kind := .asEntersChooseColor .white, object := some ⟨999⟩, player := some p0 },
    { kind := .asEntersChooseColor .blue, object := some ⟨999⟩, player := some p0 }]))
  let colorBlock := (replacementChoiceBlock gColor).getD ""
  let colorHdr := header gColor
  let gOdd : Game := afterDraw.change (.pending (.chooseReplacement p0 #[
    { kind := .asEntersChooseOdd true, object := some ⟨999⟩, player := some p0 },
    { kind := .asEntersChooseOdd false, object := some ⟨999⟩, player := some p0 }]))
  let gAnchor : Game := afterDraw.change (.pending (.chooseReplacement p0 #[
    { kind := .asEntersChooseAnchor "Mardu", object := some ⟨999⟩, player := some p0 },
    { kind := .asEntersChooseAnchor "Jeskai", object := some ⟨999⟩, player := some p0 }]))
  let gTwoColor : Game := afterDraw.change (.pending (.chooseReplacement p0 #[
    { kind := .asEntersChooseTwoColors .white .blue, object := some ⟨999⟩, player := some p0 },
    { kind := .asEntersChooseTwoColors .red .green, object := some ⟨999⟩, player := some p0 }]))
  let gBuddy : Game := afterDraw.change (.pending (.chooseReplacement p0 #[
    { kind := .asEntersBuddyList .elf, object := some ⟨999⟩, player := some p0 },
    { kind := .asEntersBuddyList .goblin, object := some ⟨999⟩, player := some p0 }]))
  mentions hdr "[pay 2 life (accept), or it enters tapped (decline) (Chandra)]" &&
    mentions block "Chandra may pay 2 life as Hallowed Fountain enters (if you don't, it enters tapped):" &&
    mentions block "accept   pay 2 life" &&
    !mentions block "so it enters untapped" &&
    mentions block "decline  let it enter tapped" &&
    mentions snap "Chandra may pay 2 life as Hallowed Fountain enters (if you don't, it enters tapped):" &&
    mentions rootBlock "Chandra may pay 2 life as Hallowed Fountain enters (it will enter tapped either way):" &&
    mentions rootBlock "accept   pay 2 life (still enters tapped)" &&
    !mentions rootBlock "enters untapped" &&
    mentions rootHdr "[pay 2 life (accept; still enters tapped), or decline (Chandra)]" &&
    rootAcceptTapped &&
    gLowPlayed.pending == .none &&
    (replacementChoiceBlock gLowPlayed).isNone &&
    mentions ((replacementChoiceBlock gSynthetic).getD "") "Chandra may pay 2 life as it enters (if you don't, it enters tapped):" &&
    (replacementChoiceBlock gEmpty).isNone &&
    mentions colorBlock "mode 1  white" &&
    mentions colorBlock "mode 2  blue" &&
    mentions colorHdr "[choose a color as it enters: mode 1 white, mode 2 blue (Chandra)]" &&
    !mentions colorHdr "0 white" &&
    mentions (header gOdd) "[choose even (mode 1) or odd (mode 2) as it enters (Chandra)]" &&
    mentions (header gAnchor) "[choose Mardu (mode 1) or Jeskai (mode 2) as it enters (Chandra)]" &&
    mentions (header gTwoColor) "[choose two colors as it enters (mode 1–2, Chandra)]" &&
    mentions (header gBuddy) "[choose a creature type to write on your buddy list as it enters: mode 1 Elf, mode 2 Goblin (Chandra)]"

-- Number and P/T+keyword as-enters replacements (Talion, Nyota Uhura, Corrupted Shapeshifter)
-- and generic CR 616.1 fallback include the entering permanent's name and distinct labels.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let base := skipTo started .precombatMain 40
  -- 1. Talion, the Kindly Lord (`choose a number between 1 and 10`):
  let gTal0 := ((addToHand base talionTheKindlyLord p0)
    |>.addMana p0 .colorless 2 |>.addMana p0 (.colored .blue) 1 |>.addMana p0 (.colored .black) 1)
  let tal := handCardNamed gTal0 p0 "Talion, the Kindly Lord"
  let gTalCast := mustApply (mustApply gTal0 p0 (.cast tal.id)) p0 .pay
  let gTalPrompt := mustApply (mustApply gTalCast p0 .pass) p1 .pass
  let talBlock := (replacementChoiceBlock gTalPrompt).getD ""
  let talPickOk :=
    match applyInteractiveAsActor gTalPrompt "mode" ["2"] with
    | .ok gDone =>
      (namedPermanent gDone "Talion, the Kindly Lord").status.chosenNumber == some 2
    | .error _ => false
  -- 2. Nyota Uhura, Communications (`choose a number between 0 and 10`):
  let gUh0 := ((addToHand base nyotaUhuraCommunications p0)
    |>.addMana p0 .colorless 1 |>.addMana p0 (.colored .white) 1 |>.addMana p0 (.colored .blue) 1)
  let uh := handCardNamed gUh0 p0 "Nyota Uhura, Communications"
  let gUhCast := mustApply (mustApply gUh0 p0 (.cast uh.id)) p0 .pay
  let gUhPrompt := mustApply (mustApply gUhCast p0 .pass) p1 .pass
  let uhBlock := (replacementChoiceBlock gUhPrompt).getD ""
  let uhPickOk :=
    match applyInteractiveAsActor gUhPrompt "mode" ["1"] with
    | .ok gDone =>
      (namedPermanent gDone "Nyota Uhura, Communications").status.chosenNumber == some 0
    | .error _ => false
  -- 3. Corrupted Shapeshifter (`3/3 flying`, `2/5 vigilance`, `0/12 defender`):
  let gCs0 := ((addToHand base corruptedShapeshifter p0)
    |>.addMana p0 .colorless 3 |>.addMana p0 (.colored .blue) 1)
  let cs := handCardNamed gCs0 p0 "Corrupted Shapeshifter"
  let gCsCast := mustApply (mustApply gCs0 p0 (.cast cs.id)) p0 .pay
  let gCsPrompt := mustApply (mustApply gCsCast p0 .pass) p1 .pass
  let csBlock := (replacementChoiceBlock gCsPrompt).getD ""
  let csHdr := header gCsPrompt
  let csPickOk :=
    match applyInteractiveAsActor gCsPrompt "mode" ["0"] with
    | .ok _ => false
    | .error _ =>
      match applyInteractiveAsActor gCsPrompt "mode" ["2"] with
      | .ok gDone =>
        let perm := namedPermanent gDone "Corrupted Shapeshifter"
        gDone.snapshotPT perm == (2, 5) && (gDone.effectiveKeywords perm).contains (.simple .vigilance)
      | .error _ => false
  -- 4. Generic CR 616.1 fallback with an entering move task includes the entering permanent's name:
  let gGen0 := addToHand base hallowedFountain p0
  let hfGen := handCardNamed gGen0 p0 "Hallowed Fountain"
  let gGenPlay := mustApply gGen0 p0 (.playLand hfGen.id)
  let gGen := gGenPlay.change (.pending (.chooseReplacement p0 #[
    { kind := .entersWithPlusOneCounters, object := some ⟨999⟩, player := some p0 },
    { kind := .entersWithShield, object := some ⟨999⟩, player := some p0 }]))
  let genBlock := (replacementChoiceBlock gGen).getD ""
  mentions talBlock "Chandra chooses a number as Talion, the Kindly Lord enters:" &&
    mentions talBlock "mode 1  1" &&
    mentions talBlock "mode 10  10" &&
    !mentions talBlock "apply this replacement effect" &&
    mentions (header gTalPrompt) "[choose a number as it enters (mode 1–10, Chandra)]" &&
    talPickOk &&
    mentions uhBlock "Chandra chooses a number as Nyota Uhura, Communications enters:" &&
    mentions uhBlock "mode 1  0" &&
    mentions uhBlock "mode 11  10" &&
    uhPickOk &&
    mentions csBlock "Chandra chooses base power/toughness and keyword as Corrupted Shapeshifter enters:" &&
    mentions csBlock "mode 1  3/3 flying" &&
    mentions csBlock "mode 2  2/5 vigilance" &&
    mentions csBlock "mode 3  0/12 defender" &&
    !mentions csBlock "apply this replacement effect" &&
    mentions csHdr "mode 1 3/3 flying, mode 2 2/5 vigilance, mode 3 0/12 defender" &&
    csPickOk &&
    mentions genBlock "Chandra chooses which replacement effect applies next as Hallowed Fountain enters (CR 616.1):"

-- Gift announcements (CR 702.174): `header`, `giftChoiceBlock`, `snapshot`, and
-- `stackObjectLine` (`*gift promised to <name>*`) across 2-player, 3-player,
-- teammate, departed-opponent, adversarial player names (`None` / `Opponent`),
-- all six official `GiftKind`s, and synthetic fallbacks.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  -- 1. 2-player Bilbo's Gambit (Gift a Treasure): prompt, stack marker, changedZones, decline.
  let (g0, bolt) := afterDraw.allocObject lightningBolt p1 .stack (some p1)
  let g0 := g0.putStackEntry p1 bolt.id
  let g0 := withWhiteMana (addToHand g0 bilboSGambit p0) p0 2
  let gambit := handCardNamed g0 p0 "Bilbo's Gambit"
  let gPrompt := mustApply g0 p0 (.cast gambit.id)
  let hdr2 := header gPrompt
  let blk2 := (giftChoiceBlock gPrompt).getD ""
  let snap2 := snapshot gPrompt
  let gPromised := mustApply gPrompt p0 (.announceGift (some p1))
  let gDeclined := mustApply gPrompt p0 (.announceGift none)
  let twoPlayerOk :=
    mentions hdr2 "[announce gift (gift Nissa, or decline, CR 702.174, Chandra)]" &&
    mentions blk2 "Chandra may promise an opponent a Treasure as a gift for Bilbo's Gambit (CR 702.174):" &&
    mentions blk2 "gift Nissa" &&
    mentions blk2 "promise a Treasure to Nissa (or gift / gift opponent)" &&
    mentions blk2 "decline" &&
    mentions blk2 "do not promise a gift (or gift none)" &&
    mentions snap2 "Chandra may promise an opponent a Treasure as a gift for Bilbo's Gambit (CR 702.174):" &&
    (giftChoiceBlock gPromised).isNone &&
    (giftChoiceBlock gDeclined).isNone &&
    mentions (stackBlock gPromised) "*gift promised to Nissa*" &&
    mentions (zoneBlock gPromised .stack) "*gift promised to Nissa*" &&
    (changedZones gPrompt gPromised).contains .stack &&
    !mentions (stackBlock gDeclined) "*gift promised"
  -- 2. Other five official GiftKinds (Food, card, tapped Fish, extra turn, Octopus).
  let gFood0 := addPermanent (withWhiteMana (addToHand afterDraw crumbAndGetIt p0) p0 1) grizzlyBears p0 p0
  let gFood := mustApply gFood0 p0 (.cast (handCardNamed gFood0 p0 "Crumb and Get It").id)
  let gCard0 := addPermanent (withBlueMana (addToHand afterDraw kitnap p0) p0 4) grizzlyBears p1 p1
  let gCard := mustApply gCard0 p0 (.cast (handCardNamed gCard0 p0 "Kitnap").id)
  let gFish0 := addPermanent (withBlueMana (addToHand afterDraw intoTheFloodMaw p0) p0 1) grizzlyBears p1 p1
  let gFish := mustApply gFish0 p0 (.cast (handCardNamed gFish0 p0 "Into the Flood Maw").id)
  let gTurn0 := withWhiteMana (addToHand afterDraw perchProtection p0) p0 6
  let gTurn := mustApply gTurn0 p0 (.cast (handCardNamed gTurn0 p0 "Perch Protection").id)
  let gOct0 := withGreenMana (withBlueMana (addToHand afterDraw octomancer p0) p0 3) p0 3
  let gOct := mustApply gOct0 p0 (.cast (handCardNamed gOct0 p0 "Octomancer").id)
  let kindsOk :=
    mentions ((giftChoiceBlock gFood).getD "") "a Food as a gift for Crumb and Get It" &&
    mentions ((giftChoiceBlock gCard).getD "") "a card as a gift for Kitnap" &&
    mentions ((giftChoiceBlock gFish).getD "") "a tapped Fish as a gift for Into the Flood Maw" &&
    mentions ((giftChoiceBlock gTurn).getD "") "an extra turn as a gift for Perch Protection" &&
    mentions ((giftChoiceBlock gOct).getD "") "an Octopus as a gift for Octomancer"
  -- 3. 3-player game (Alice, Bob, Charlie): lists both opponents without single-opponent alias,
  --    then narrows to Charlie (with alias) once Bob leaves the game.
  let g3Base := emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) p0) p1) p2
  let g3 := addPermanent (withBlueMana (addToHand g3Base intoTheFloodMaw p0) p0 1) grizzlyBears p2 p2
  let g3Prompt := mustApply g3 p0 (.cast (handCardNamed g3 p0 "Into the Flood Maw").id)
  let hdr3 := header g3Prompt
  let blk3 := (giftChoiceBlock g3Prompt).getD ""
  let g3BobLeft := g3Prompt.concede p1
  let hdr3Left := header g3BobLeft
  let blk3Left := (giftChoiceBlock g3BobLeft).getD ""
  let threePlayerOk :=
    mentions hdr3 "[announce gift (gift Bob, gift Charlie, or decline, CR 702.174, Alice)]" &&
    mentions blk3 "gift Bob" &&
    mentions blk3 "promise a tapped Fish to Bob" &&
    mentions blk3 "gift Charlie" &&
    mentions blk3 "promise a tapped Fish to Charlie" &&
    !mentions blk3 "gift opponent" &&
    mentions hdr3Left "[announce gift (gift Charlie, or decline, CR 702.174, Alice)]" &&
    !mentions blk3Left "gift Bob" &&
    mentions blk3Left "promise a tapped Fish to Charlie (or gift / gift opponent)"
  -- 4. Teammates excluded from gift header and block (CR 810, Two-Headed Giant).
  let g2hgBase := emptyHand (emptyHand (emptyHand (emptyHand (skipTo miniTwoHeadedGiant .precombatMain 80) p0) p1) p2) ⟨3⟩
  let g2hg := addPermanent (withBlueMana (addToHand g2hgBase intoTheFloodMaw p0) p0 1) grizzlyBears p2 p2
  let gTeam := mustApply g2hg p0 (.cast (handCardNamed g2hg p0 "Into the Flood Maw").id)
  let teamHdr := header gTeam
  let teamBlk := (giftChoiceBlock gTeam).getD ""
  let teamOk :=
    !mentions teamHdr "gift Nissa" &&
    mentions teamHdr "gift Liliana" &&
    mentions teamHdr "gift Jace" &&
    !mentions teamBlk "gift Nissa" &&
    mentions teamBlk "gift Liliana" &&
    mentions teamBlk "gift Jace"
  -- 5. Synthetic fallbacks (no proposedSpell; no living opponents) and player names "None"/"Opponent".
  let renamePlayer (g : Game) (pid : PlayerId) (nm : String) : Game :=
    { g with players := g.players.map fun pl => if pl.id == pid then { pl with name := nm } else pl }
  let gSynth := afterDraw.change (.pending (.chooseGift p0))
  let synthBlk := (giftChoiceBlock gSynth).getD ""
  let gNoOpp := { gSynth with players := gSynth.players.map fun pl => if pl.id == p1 then { pl with lost := true } else pl }
  let noOppHdr := header gNoOpp
  let noOppBlk := (giftChoiceBlock gNoOpp).getD ""
  let gNamedNone := renamePlayer gPrompt p1 "None"
  let noneBlk := (giftChoiceBlock gNamedNone).getD ""
  let gNamedOpp := renamePlayer gPrompt p0 "Opponent"
  let oppNameBlk := (giftChoiceBlock gNamedOpp).getD ""
  let fallbacksOk :=
    mentions synthBlk "Chandra may promise an opponent a gift (CR 702.174):" &&
    !mentions synthBlk "a gift as a gift" &&
    mentions noOppHdr "[announce gift (decline, CR 702.174, Chandra)]" &&
    !mentions noOppBlk "gift Nissa" &&
    mentions noOppBlk "decline" &&
    mentions noneBlk "gift None" &&
    !mentions noneBlk "(or gift none)" &&
    mentions oppNameBlk "(or gift)" &&
    !mentions oppNameBlk "gift opponent"
  twoPlayerOk && kindsOk && threePlayerOk && teamOk && fallbacksOk

-- Pending kicker and multikicker prompt rendering (CR 702.33a–c): header hints,
-- `kickerChoiceBlock`, `snapshot`, `stackObjectLine` (`*kicked*` / `*kicked N times*`),
-- `changedZones` on kicking, non-mana kickers, `{X}. X can't be 0` kickers, dual
-- kickers (CR 702.33b), multikicker (CR 702.33c), and synthetic fallbacks.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let addColorless (g : Game) (p : PlayerId) (n : Nat) : Game :=
    g.record (GameEvent.manaAdded g.turnNumber p (Array.replicate n { mana := .colorless }))
  -- 1. Single mana kicker: Sun-Blessed Healer (Kicker {1}{W}).
  let gHealer0 := withWhiteMana (addToHand afterDraw sunBlessedHealer p0) p0 4
  let gHealerPrompt := mustApply gHealer0 p0 (.cast (handCardNamed gHealer0 p0 "Sun-Blessed Healer").id)
  let healerHdr := header gHealerPrompt
  let healerBlk := (kickerChoiceBlock gHealerPrompt).getD ""
  let healerSnap := snapshot gHealerPrompt
  let gHealerKicked := mustApply gHealerPrompt p0 (.announceKicker true)
  let gHealerDeclined := mustApply gHealerPrompt p0 (.announceKicker false)
  let singleManaOk :=
    mentions healerHdr "[announce kicker (kick or decline, CR 702.33, Chandra)]" &&
    mentions healerBlk "Chandra may pay the kicker cost ({1}{W}) for Sun-Blessed Healer (CR 702.33):" &&
    mentions healerBlk "kick     pay {1}{W} to kick" &&
    mentions healerBlk "decline  do not kick (or kick none)" &&
    mentions healerSnap healerBlk &&
    !mentions (stackBlock gHealerPrompt) "*kicked" &&
    mentions (stackBlock gHealerKicked) "*kicked*" &&
    !mentions (stackBlock gHealerKicked) "*kicked 1" &&
    (changedZones gHealerPrompt gHealerKicked).contains .stack &&
    mentions ((pendingCostLine gHealerKicked).getD "") "{1}{W}{1}{W}" &&
    !mentions (stackBlock gHealerDeclined) "*kicked" &&
    !(changedZones gHealerPrompt gHealerDeclined).contains .stack &&
    mentions ((pendingCostLine gHealerDeclined).getD "") "{1}{W}"
  -- 2. Non-mana kickers (Chocobo Kick, Vayne's Treachery) and `{X}. X can't be 0` (Thieving Skydiver).
  let gChoc0 := addPermanent (addPermanent (addPermanent (withGreenMana (addToHand afterDraw chocoboKick p0) p0 2) forest p0 p0) grizzlyBears p0 p0) grizzlyBears p1 p1
  let gChoc := mustApply gChoc0 p0 (.cast (handCardNamed gChoc0 p0 "Chocobo Kick").id)
  let chocBlk := (kickerChoiceBlock gChoc).getD ""
  let gVayne0 := addPermanent (addPermanent (withBlackMana (addToHand afterDraw vaynesTreachery p0) p0 2) grizzlyBears p0 p0) grizzlyBears p1 p1
  let gVayne := mustApply gVayne0 p0 (.cast (handCardNamed gVayne0 p0 "Vayne's Treachery").id)
  let vayneBlk := (kickerChoiceBlock gVayne).getD ""
  let gSky0 := withBlueMana (addToHand afterDraw thievingSkydiver p0) p0 4
  let gSky := mustApply gSky0 p0 (.cast (handCardNamed gSky0 p0 "Thieving Skydiver").id)
  let skyBlk := (kickerChoiceBlock gSky).getD ""
  let specialKickersOk :=
    mentions chocBlk "return a land you control to its owner's hand" &&
    mentions chocBlk "for Chocobo Kick (CR 702.33):" &&
    mentions vayneBlk "sacrifice an artifact or creature" &&
    mentions vayneBlk "for Vayne's Treachery (CR 702.33):" &&
    mentions skyBlk "({X} (X can't be 0)) for Thieving Skydiver (CR 702.33):" &&
    mentions skyBlk "pay {X} (X can't be 0) to kick"
  -- 3. Dual kicker (CR 702.33b): Wastescape Battlemage (Kicker {G} and/or {1}{U}).
  let gWaste0 := withBlueMana (withGreenMana (addColorless (addToHand afterDraw wastescapeBattlemage p0) p0 2) p0 2) p0 2
  let gWaste1 := mustApply gWaste0 p0 (.cast (handCardNamed gWaste0 p0 "Wastescape Battlemage").id)
  let wasteHdr1 := header gWaste1
  let wasteBlk1 := (kickerChoiceBlock gWaste1).getD ""
  let gWaste2 := mustApply gWaste1 p0 (.announceKicker true)
  let wasteHdr2 := header gWaste2
  let wasteBlk2 := (kickerChoiceBlock gWaste2).getD ""
  let gWasteBoth := mustApply gWaste2 p0 (.announceKicker true)
  let dualKickerOk :=
    mentions wasteHdr1 "[announce kicker 1 of 2 (kick or decline, CR 702.33b, Chandra)]" &&
    mentions wasteBlk1 "({G}) for Wastescape Battlemage (kicker 1 of 2, CR 702.33b):" &&
    mentions wasteBlk1 "pay {G} to kick" &&
    mentions wasteBlk1 "do not pay this kicker cost (or kick none)" &&
    mentions (stackBlock gWaste2) "*kicked*" &&
    (changedZones gWaste1 gWaste2).contains .stack &&
    mentions wasteHdr2 "[announce kicker 2 of 2 (kick or decline, CR 702.33b, Chandra)]" &&
    mentions wasteBlk2 "({1}{U}) for Wastescape Battlemage (kicker 2 of 2, CR 702.33b):" &&
    mentions wasteBlk2 "pay {1}{U} to kick" &&
    mentions (stackBlock gWasteBoth) "*kicked 2 times*" &&
    (changedZones gWaste2 gWasteBoth).contains .stack
  -- 4. Multikicker (CR 702.33c): Everflowing Chalice (Multikicker {2}).
  let gChal0 := withWhiteMana (addToHand afterDraw everflowingChalice p0) p0 4
  let gChalPrompt := mustApply gChal0 p0 (.cast (handCardNamed gChal0 p0 "Everflowing Chalice").id)
  let chalHdr := header gChalPrompt
  let chalBlk := (kickerChoiceBlock gChalPrompt).getD ""
  let chalSnap := snapshot gChalPrompt
  let gChal2 := mustApply gChalPrompt p0 (.announceRepeatableCost 2)
  let gChal1 := mustApply gChalPrompt p0 (.announceRepeatableCost 1)
  let gChal0Paid := mustApply gChalPrompt p0 (.announceRepeatableCost 0)
  let multikickerOk :=
    mentions chalHdr "[announce multikicker (kick <n> or decline, CR 702.33c, Chandra)]" &&
    mentions chalBlk "Chandra may pay the multikicker cost ({2}) any number of times for Everflowing Chalice (CR 702.33c):" &&
    mentions chalBlk "kick <n>  pay {2} <n> times (bare kick pays once)" &&
    mentions chalBlk "decline   do not kick (or kick 0 / kick none)" &&
    mentions chalSnap chalBlk &&
    mentions (stackBlock gChal2) "*kicked 2 times*" &&
    (changedZones gChalPrompt gChal2).contains .stack &&
    mentions ((pendingCostLine gChal2).getD "") "{0}{2}{2}" &&
    mentions (stackBlock gChal1) "*kicked*" &&
    mentions ((pendingCostLine gChal1).getD "") "{0}{2}" &&
    !mentions (stackBlock gChal0Paid) "*kicked"
  -- 5. Synthetic fallbacks (no proposedSpell; squad repeatable cost is not kicker).
  let gSynthK := afterDraw.change (.pending (.chooseKicker p0))
  let synthKBlk := (kickerChoiceBlock gSynthK).getD ""
  let gSynthMk := afterDraw.change (.pending (.chooseRepeatableCost p0 .multikicker))
  let synthMkBlk := (kickerChoiceBlock gSynthMk).getD ""
  let gSynthSq := afterDraw.change (.pending (.chooseRepeatableCost p0 .squad))
  let fallbacksOk :=
    mentions (header gSynthK) "[announce kicker (kick or decline, CR 702.33, Chandra)]" &&
    mentions synthKBlk "Chandra may kick the spell (CR 702.33):" &&
    mentions synthKBlk "kick     pay the kicker cost" &&
    mentions synthMkBlk "Chandra may pay multikicker any number of times (CR 702.33c):" &&
    mentions synthMkBlk "pay multikicker <n> times (bare kick pays once)" &&
    (kickerChoiceBlock gSynthSq).isNone
  singleManaOk && specialKickersOk && dualKickerOk && multikickerOk && fallbacksOk

/-! ### Additional-cost, alternative-cast, repeatable-cost, teamwork, and battle-combat prompts -/

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let addColorless (g : Game) (p : PlayerId) (n : Nat) : Game :=
    g.record (GameEvent.manaAdded g.turnNumber p (Array.replicate n { mana := .colorless }))
  let mkAddSpell (nm : String) (altItem : CostItem) : CardDef := {
    name := nm
    manaCost := ManaCost.ofColor .black
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := { items := #[.or #[CostSpec.ofGeneric 2, { items := #[altItem] }]] }
      }]
    }
  }
  let makeChooseAdd (card : CardDef) : Game :=
    let g0 := insertObject (emptyHand afterDraw p0) card p0 (.hand p0)
    let hid := (g0.player p0).hand.back!
    let (g1, sid) := g0.move hid .stack (some p0)
    let obj := g1.object! sid
    let prop : ProposedSpell := {
      caster := p0
      cost := card.manaCost
      spellId := sid
      original := obj
      originalSnapshot := g1.snapshot obj
    }
    g1.changes #[
      .pushStack { objectId := sid, controller := p0, targets := #[] },
      .proposedSpell (some prop),
      .pending (.chooseAdditionalCost p0) ]
  -- 1. Additional-cost choice block across non-mana branches.
  let gForage := makeChooseAdd (mkAddSpell "Forage Test" .forage)
  let forageBlk := (additionalCostChoiceBlock gForage).getD ""
  let gBehold := makeChooseAdd (mkAddSpell "Behold Test" (.behold .dragon 1 false))
  let beholdBlk := (additionalCostChoiceBlock gBehold).getD ""
  let gBlight := makeChooseAdd (mkAddSpell "Blight Test" (.blight (.const 1)))
  let blightBlk := (additionalCostChoiceBlock gBlight).getD ""
  let gPayLife := makeChooseAdd (mkAddSpell "PayLife Test" (.payLife (.const 3)))
  let payLifeBlk := (additionalCostChoiceBlock gPayLife).getD ""
  -- Non-mana multi-branch additional cost (Dusk Mangler): lists all three branches and omits `pay-extra`.
  let duskManglerDef : CardDef :=
    fromOracle [
      "Dusk Mangler",
      "{5}{B}{B}",
      "Creature — Horror",
      "5/4",
      "As an additional cost to cast this spell, sacrifice a creature, discard a card, or pay 4 life.",
      "When this creature enters, each opponent sacrifices a creature of their choice, discards a card, and loses 4 life."
    ]
  let gDusk := makeChooseAdd duskManglerDef
  let duskBlk := (additionalCostChoiceBlock gDusk).getD ""
  -- Titania-style discard-or-{2} choice still shows both `discard` and `pay-extra`.
  let gDiscOrMana := makeChooseAdd (mkAddSpell "Discard Or Mana" (.discard (.exact 1) .hand))
  let discOrManaBlk := (additionalCostChoiceBlock gDiscOrMana).getD ""
  -- Exile / reveal / choose-object / dual-sacrifice additional-cost prompts list every supported branch.
  let soaringDef : CardDef :=
    fromOracle [
      "Soaring Stoneglider",
      "{2}{W}",
      "Creature — Elephant Cleric",
      "4/3",
      "As an additional cost to cast this spell, exile two cards from your graveyard or pay {1}{W}.",
      "Flying, vigilance"
    ]
  let soaringBlk := (additionalCostChoiceBlock (makeChooseAdd soaringDef)).getD ""
  let thunderherdDef : CardDef :=
    fromOracle [
      "Thunderherd Migration",
      "{1}{G}",
      "Sorcery",
      "As an additional cost to cast this spell, reveal a Dinosaur card from your hand or pay {1}.",
      "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
    ]
  let thunderherdBlk := (additionalCostChoiceBlock (makeChooseAdd thunderherdDef)).getD ""
  let monstrousDef : CardDef :=
    fromOracle [
      "Monstrous Emergence",
      "{1}{G}",
      "Sorcery",
      "As an additional cost to cast this spell, choose a creature you control or reveal a creature card from your hand.",
      "Monstrous Emergence deals damage equal to the power of the creature you chose or the card you revealed to target creature."
    ]
  let monstrousBlk := (additionalCostChoiceBlock (makeChooseAdd monstrousDef)).getD ""
  let lethalDef : CardDef :=
    fromOracle [
      "Lethal Throwdown",
      "{B}",
      "Sorcery",
      "As an additional cost to cast this spell, sacrifice a creature or sacrifice a modified creature.",
      "Destroy target creature or planeswalker. If the modified creature was sacrificed, draw a card."
    ]
  let lethalBlk := (additionalCostChoiceBlock (makeChooseAdd lethalDef)).getD ""
  let addBlocksOk :=
    mentions forageBlk "pay-extra" && mentions forageBlk "forage" &&
    mentions (snapshot gForage) forageBlk &&
    mentions beholdBlk "behold" && mentions beholdBlk "pay-extra" &&
    mentions blightBlk "blight" && mentions blightBlk "pay-extra" &&
    mentions payLifeBlk "pay-life" && mentions payLifeBlk "pay 3 life" &&
    mentions duskBlk "  sacrifice  sacrifice a creature" &&
    mentions duskBlk "  discard    discard a card" &&
    mentions duskBlk "  pay-life   pay 4 life" &&
    !mentions duskBlk "pay-extra" &&
    mentions (snapshot gDusk) duskBlk &&
    mentions discOrManaBlk "discard" && mentions discOrManaBlk "pay-extra" &&
    mentions soaringBlk "mode 1" && mentions soaringBlk "exile two cards from your graveyard" &&
    mentions soaringBlk "pay-extra" && mentions soaringBlk "{1}{W}" &&
    mentions thunderherdBlk "mode 1" && mentions thunderherdBlk "reveal a Dinosaur card from your hand" &&
    mentions thunderherdBlk "pay-extra" && mentions thunderherdBlk "{1}" &&
    mentions monstrousBlk "mode 1" && mentions monstrousBlk "choose a creature you control" &&
    mentions monstrousBlk "mode 2" && mentions monstrousBlk "reveal a creature card from your hand" &&
    !mentions monstrousBlk "pay-extra" &&
    mentions lethalBlk "sacrifice" && mentions lethalBlk "sacrifice a creature" &&
    mentions lethalBlk "mode 2" && mentions lethalBlk "sacrifice a modified creature" &&
    !mentions lethalBlk "pay-extra"
  -- 2. Alternative-cast choice block (Morph, Evoke, freeColorless, fallback).
  let morphDef : CardDef := {
    grizzlyBears with
    name := "Morphling Test"
    manaCost := ManaCost.ofGenericAndColor 3 .green
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gMorph0 := withGreenMana (addColorless (addToHand afterDraw morphDef p0) p0 4) p0 2
  let gMorph := mustApply gMorph0 p0 (.cast (handCardNamed gMorph0 p0 "Morphling Test").id)
  let morphBlk := (alternativeCastChoiceBlock gMorph).getD ""
  let gEvokeSynth := afterDraw.change (.pending (.chooseAlternativeCast p0 .evoke))
  let evokeBlk := (alternativeCastChoiceBlock gEvokeSynth).getD ""
  let gFreeSynth := afterDraw.change (.pending (.chooseAlternativeCast p0 .freeColorless))
  let freeBlk := (alternativeCastChoiceBlock gFreeSynth).getD ""
  let altBlocksOk :=
    mentions (header gMorph) "(alt or decline, Chandra)" &&
    mentions morphBlk "Chandra may cast Morphling Test using morph (CR 702.37):" &&
    mentions morphBlk "cast face down for {3} (or accept)" &&
    mentions morphBlk "alt" && mentions morphBlk "decline" &&
    mentions (snapshot gMorph) morphBlk &&
    mentions evokeBlk "evoke (CR 702.74)" &&
    mentions freeBlk "cast for {0} (or accept)"
  -- 3. Repeatable-cost choice block (squad, replicate, fallback; none for multikicker).
  let squadDef : CardDef := {
    grizzlyBears with
    name := "Squad Test"
    manaCost := ManaCost.ofColor .white
    keywords := #[.squad (CostSpec.ofGeneric 2)]
  }
  let gSq0 := withWhiteMana (addColorless (addToHand afterDraw squadDef p0) p0 4) p0 2
  let gSq := mustApply gSq0 p0 (.cast (handCardNamed gSq0 p0 "Squad Test").id)
  let sqBlk := (repeatableCostChoiceBlock gSq).getD ""
  let repDef : CardDef := {
    name := "Replicate Test"
    manaCost := ManaCost.ofColor .red
    types := #[.sorcery]
    keywords := #[.replicate (CostSpec.ofGeneric 1)]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gRep0 := withRedMana (addColorless (addToHand afterDraw repDef p0) p0 3) p0 2
  let gRep := mustApply gRep0 p0 (.cast (handCardNamed gRep0 p0 "Replicate Test").id)
  let repBlk := (repeatableCostChoiceBlock gRep).getD ""
  let gMkSynth := afterDraw.change (.pending (.chooseRepeatableCost p0 .multikicker))
  let repBlocksOk :=
    mentions (header gSq) "[announce squad (squad <n> or decline, CR 702.157, Chandra)]" &&
    mentions sqBlk "squad <n>" && mentions sqBlk "({2}) any number of times for Squad Test (CR 702.157a)" &&
    mentions (snapshot gSq) sqBlk &&
    mentions (header gRep) "[announce replicate (replicate <n> or decline, CR 702.56, Chandra)]" &&
    mentions repBlk "replicate <n>" && mentions repBlk "({1}) any number of times for Replicate Test (CR 702.56a)" &&
    mentions (snapshot gRep) repBlk &&
    (repeatableCostChoiceBlock gMkSynth).isNone
  -- 4. Teamwork choice block (real spell + synthetic fallback).
  let twDef : CardDef := {
    name := "Teamwork Test"
    manaCost := ManaCost.ofColor .white
    types := #[.sorcery]
    keywords := #[.teamwork 2]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gTw0 := addPermanent (withWhiteMana (addToHand afterDraw twDef p0) p0 2) grizzlyBears p0 p0
  let gTw := mustApply gTw0 p0 (.cast (handCardNamed gTw0 p0 "Teamwork Test").id)
  let twBlk := (teamworkChoiceBlock gTw).getD ""
  let gTwSynth := afterDraw.change (.pending (.chooseTeamwork p0))
  let twSynthBlk := (teamworkChoiceBlock gTwSynth).getD ""
  let twBlocksOk :=
    mentions (header gTw) "[announce teamwork (teamwork or decline, CR 702.194, Chandra)]" &&
    mentions twBlk "Chandra may pay teamwork 2 for Teamwork Test (CR 702.194):" &&
    mentions twBlk "teamwork" && mentions twBlk "decline" &&
    mentions (snapshot gTw) twBlk &&
    mentions twSynthBlk "Chandra may pay the teamwork cost (CR 702.194):"
  -- 5. Attacking a Battle renders Battle ref in `objectLine` and `combatDamageTargetRefs`.
  let trampleDef : CardDef := {
    grizzlyBears with
    name := "Trampli Bear"
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[.simple .trample]
  }
  let battleDef : CardDef := {
    name := "Render Siege"
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 5
  }
  let gBatPre := addPermanent (addPermanent readyToDeclareAttackers trampleDef p0 p0) battleDef p1 p1
  let trId := (gBatPre.permanentsOf p0).find? (·.name == "Trampli Bear") |>.get!.id
  let batId := (gBatPre.permanentsOf p1).find? (·.name == "Render Siege") |>.get!.id
  let gBat0 := gBatPre.record (GameEvent.counters gBatPre.turnNumber (some p1)
    (gBatPre.snapshot (gBatPre.object! batId)) .defense 5 false (.gameRule .staticAbility))
  let gBatAtk := mustApply gBat0 p0 (.declareAttackers #[trId] none #[some p1] #[some batId])
  let trObj := gBatAtk.object! trId
  let batRef := objectRef gBatAtk batId
  let battleRenderOk :=
    mentions (objectLine gBatAtk trObj) s!"*attacking {batRef}*" &&
    (combatDamageTargetRefs gBatAtk trObj true).contains batRef
  addBlocksOk && altBlocksOk && repBlocksOk && twBlocksOk && battleRenderOk

-- The Echoverse Fulcrum displays its activated ability with "Destroy all creatures."
-- (never singular "Destroy creature") across card summary, hand, battlefield, and stack.
#guard
  let p0 : PlayerId := ⟨0⟩
  let gHand := addToHand afterDraw theEchoverseFulcrum p0
  let handCard := handCardNamed gHand p0 "The Echoverse Fulcrum"
  let handStr := handLine gHand handCard.id
  let gBf := (addPermanent afterDraw theEchoverseFulcrum p0 p0).addMana p0 .colorless 5
  let fulcrum := namedPermanent gBf "The Echoverse Fulcrum"
  let bfStr := objectLine gBf fulcrum
  let gStack := mustApply (mustApply gBf p0 (.activate fulcrum.id 0)) p0 .pay
  let stackStr := stackBlock gStack
  let expected := "{5}, {T}, Exile this permanent: Destroy all creatures. Activate only as a sorcery."
  mentions theEchoverseFulcrum.summary expected &&
    mentions theEchoverseFulcrum.renderFullOracle expected &&
    !mentions (theEchoverseFulcrum.summary.toLower) "destroy creature" &&
    mentions handStr expected &&
    !mentions handStr.toLower "destroy creature" &&
    mentions bfStr expected &&
    !mentions bfStr.toLower "destroy creature" &&
    mentions stackStr "The Echoverse Fulcrum's ability Destroy all creatures" &&
    !mentions stackStr.toLower "destroy creature"

-- Regression 11 (Kenessos looked-at card privacy):
-- Looking at the top card of library with Kenessos must keep the non-sea-monster's name
-- hidden from opponents across the prompt, accept (bottom), and decline (leave on top),
-- while still showing the card name to the choosing player in their private prompt!
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := withBlueMana (addToLibraryTop (addPermanent afterDraw kenessosPriestOfThassa p0 p0) grizzlyBears p0) p0 4
  let baseLog := g0.log.size
  let ken := namedPermanent g0 "Kenessos, Priest of Thassa"
  let gAct := mustApply (mustApply g0 p0 (.activate ken.id 0)) p0 .pay
  let rec stepPrompt (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice _ _ => g
      | _ => stepPrompt (applyIdle g) n
  let gPrompt := stepPrompt gAct 20
  let promptSelf := snapshot gPrompt (some p0)
  let promptOpp := snapshot gPrompt (some p1)
  let promptOppLog := newLog gPrompt baseLog (some p1)
  let promptRawLog := gPrompt.log.extract baseLog gPrompt.log.size
  let gAccept := Idle.settle (mustApply gPrompt p0 .accept) 20
  let acceptOppLog := newLog gAccept baseLog (some p1)
  let acceptRawLog := gAccept.log.extract baseLog gAccept.log.size
  let gDecline := Idle.settle (mustApply gPrompt p0 .decline) 20
  let declineOppLog := newLog gDecline baseLog (some p1)
  let declineRawLog := gDecline.log.extract baseLog gDecline.log.size
  mentions promptSelf "Grizzly Bears" &&
    !mentions promptOpp "Grizzly Bears" &&
    !promptOppLog.any (fun s => mentions s "Grizzly Bears") &&
    !promptRawLog.any (fun s => mentions s "Grizzly Bears") &&
    !acceptOppLog.any (fun s => mentions s "Grizzly Bears") &&
    !acceptRawLog.any (fun s => mentions s "Grizzly Bears") &&
    !declineOppLog.any (fun s => mentions s "Grizzly Bears") &&
    !declineRawLog.any (fun s => mentions s "Grizzly Bears")

-- Regression 12 (BRO Hostile Negotiations face-down pile privacy, CR 406.3):
-- Before turning a pile face up, the controller sees both face-down piles in their
-- snapshot, while opponents see NEITHER pile in their snapshot or newLog. After turning
-- Pile 1 face up, opponents see Pile 1's cards and STILL see none of Pile 2's cards,
-- while the controller continues to see both piles.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mkTestCard (nm : String) : CardDef := fromOracle [nm, "{1}", "Artifact"]
  let cA1 := mkTestCard "PileOneAlpha"
  let cA2 := mkTestCard "PileOneBeta"
  let cA3 := mkTestCard "PileOneGamma"
  let cB1 := mkTestCard "PileTwoDelta"
  let cB2 := mkTestCard "PileTwoEpsilon"
  let cB3 := mkTestCard "PileTwoZeta"
  -- Top of library is last pushed: Pile 1 takes top 3 (Alpha, Beta, Gamma), Pile 2 takes next 3 (Delta, Epsilon, Zeta)
  let g0 := withBlackMana (addToHand afterDraw hostileNegotiations p0) p0 4
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 cB3 p0) cB2 p0) cB1 p0) cA3 p0) cA2 p0) cA1 p0
  let log0 := g0.log.size
  let hn := handCardNamed g0 p0 "Hostile Negotiations"
  let rec stepChoice (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice _ _ => g
      | _ => stepChoice (applyIdle g) n
  let gBefore := stepChoice (mustApply (mustApply g0 p0 (.cast hn.id)) p0 .pay) 20
  let snapCtrlBefore := snapshot gBefore (some p0)
  let snapOppBefore := snapshot gBefore (some p1)
  let oppLogBefore := newLog gBefore log0 (some p1)
  let pile1Names := #["PileOneAlpha", "PileOneBeta", "PileOneGamma"]
  let pile2Names := #["PileTwoDelta", "PileTwoEpsilon", "PileTwoZeta"]
  let allNames := pile1Names ++ pile2Names
  let beforeOk :=
    allNames.all (mentions snapCtrlBefore ·) &&
    allNames.all (fun nm => !mentions snapOppBefore nm) &&
    allNames.all (fun nm => !oppLogBefore.any (mentions · nm))
  -- Controller turns Pile 1 face up (accept)
  let gAfter := stepChoice (mustApply gBefore p0 .accept) 20
  let snapCtrlAfter := snapshot gAfter (some p0)
  let snapOppAfter := snapshot gAfter (some p1)
  let oppLogAfter := newLog gAfter log0 (some p1)
  let afterOk :=
    allNames.all (mentions snapCtrlAfter ·) &&
    pile1Names.all (mentions snapOppAfter ·) &&
    pile2Names.all (fun nm => !mentions snapOppAfter nm) &&
    pile1Names.all (fun nm => oppLogAfter.any (mentions · nm)) &&
    pile2Names.all (fun nm => !oppLogAfter.any (mentions · nm))
  beforeOk && afterOk

-- Regression 13 (BRO melded Mishra library order privacy, CR 401.4 / 713.8):
-- Both order choices (Mishra on top vs Phyrexian Dragon Engine on top) must produce
-- identical opponent logs (`newLog`) and identical opponent snapshots (`snapshot`),
-- without naming which half was placed above the other.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let putOnTopSp : CardDef :=
    fromOracle ["Top Tuck Privacy", "{U}", "Instant", "Put target creature on top of its owner's library."]
  let g0 := addPermanent (addPermanent afterDraw mishraClaimedByGix p0 p0) phyrexianDragonEngine p0 p0
  let mishra := namedPermanent g0 "Mishra, Claimed by Gix"
  let engine := namedPermanent g0 "Phyrexian Dragon Engine"
  let gComb := passBoth (skipTo g0 .beginningOfCombat 60)
  let rec stepChoice (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice _ _ => g
      | _ => stepChoice (applyIdle g) n
  let gMid := stepChoice (mustApply gComb p0 (.declareAttackers #[mishra.id, engine.id])) 60
  let gMelded := Idle.settle (mustApply (mustApply (mustApply (mustApply gMid p0 (.chooseMode 1)) p0 (.chooseMode 3)) p0 (.chooseMode 5)) p0 (.target (.player p1))) 60
  let mlp := namedPermanent gMelded "Mishra, Lost to Phyrexia"
  let gTop0 := withBlueMana (addToHand gMelded putOnTopSp p0) p0 2
  let sp := handCardNamed gTop0 p0 "Top Tuck Privacy"
  let gAsk := stepChoice (mustApply (proposeTargeted gTop0 p0 sp.id (.permanent mlp.id)) p0 .pay) 30
  let logStart := gAsk.log.size
  let gOrd0 := Idle.settle (mustApply gAsk p0 (.chooseMode 0)) 40
  let gOrd1 := Idle.settle (mustApply gAsk p0 (.chooseMode 1)) 40
  let oppLog0 := newLog gOrd0 logStart (some p1)
  let oppLog1 := newLog gOrd1 logStart (some p1)
  let oppSnap0 := snapshot gOrd0 (some p1)
  let oppSnap1 := snapshot gOrd1 (some p1)
  let rawOrd0 := gOrd0.log.extract logStart gOrd0.log.size
  oppLog0 == oppLog1 &&
    oppSnap0 == oppSnap1 &&
    !rawOrd0.any (fun s => mentions s "Mishra, Claimed by Gix" || mentions s "Phyrexian Dragon Engine")

-- Regression 14 (BRC Kayla's Music Box face-down exile privacy, CR 406.3 / ruling 16366):
-- After activating Kayla's Music Box's first ability, the exiled card's name is visible
-- to the player who exiled it in their `snapshot` and `zoneBlock`, hidden from opponents
-- across `snapshot`, `zoneBlock`, `newLog`, and raw `g.log`, and REMAINS hidden from an
-- opponent even if that opponent later takes control of Kayla's Music Box.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let secretCard : CardDef := fromOracle ["MusicBoxSecret", "{1}", "Artifact"]
  let g0 := withWhiteMana (addToLibraryTop (addPermanent afterDraw kaylasMusicBox p0 p0) secretCard p0) p0 2
  let baseLog := g0.log.size
  let kmb := namedPermanent g0 "Kayla's Music Box"
  let g1 := Idle.settle (mustApply (mustApply g0 p0 (.activate kmb.id 0)) p0 .pay) 20
  let snapSelf1 := snapshot g1 (some p0)
  let snapOpp1 := snapshot g1 (some p1)
  let exSelf1 := zoneBlock g1 .exile (some p0)
  let exOpp1 := zoneBlock g1 .exile (some p1)
  let oppLog1 := newLog g1 baseLog (some p1)
  let rawLog1 := g1.log.extract baseLog g1.log.size
  -- Opponent takes control of Kayla's Music Box (ruling 16366)
  let kmb1 := namedPermanent g1 "Kayla's Music Box"
  let gCtrl := g1.createEffect (.layered (.objects #[kmb1.id]) (.control p1) .untilEndOfTurn)
  let snapSelf2 := snapshot gCtrl (some p0)
  let snapOpp2 := snapshot gCtrl (some p1)
  let exOpp2 := zoneBlock gCtrl .exile (some p1)
  mentions snapSelf1 "MusicBoxSecret" &&
    mentions exSelf1 "MusicBoxSecret" &&
    !mentions snapOpp1 "MusicBoxSecret" &&
    !mentions exOpp1 "MusicBoxSecret" &&
    !oppLog1.any (mentions · "MusicBoxSecret") &&
    !rawLog1.any (mentions · "MusicBoxSecret") &&
    gCtrl.controlledBy (namedPermanent gCtrl "Kayla's Music Box") p1 &&
    mentions snapSelf2 "MusicBoxSecret" &&
    !mentions snapOpp2 "MusicBoxSecret" &&
    !mentions exOpp2 "MusicBoxSecret"

-- Regression 15 (BOT Flamewar face-down exile privacy, ruling 16437, & More Than Meets the Eye prompt rendering):
-- Flamewar, Streetwise Operative's face-down exiled cards with intel counters are hidden from
-- BOTH the owner and opponents across `snapshot`, `zoneBlock`, `newLog`, and raw `g.log`;
-- and casting a BOT card renders the More Than Meets the Eye prompt clearly.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let intelSecret : CardDef := fromOracle ["IntelTopSecret", "{2}", "Artifact"]
  let g0 := addToLibraryTop (addPermanent afterDraw flamewarBrashVeteran p0 p0) intelSecret p0
  let fw0 := namedPermanent g0 "Flamewar, Brash Veteran"
  let g1 := g0.transformPermanent p0 (some fw0.id)
  let baseLog := g1.log.size
  let gAtk := skipToPending g1 .declareAttackers 40
  let fwB := namedPermanent gAtk "Flamewar, Streetwise Operative"
  let gPost := skipTo (mustApply gAtk p0 (.declareAttackers #[fwB.id])) .postcombatMain 60
  let snapSelf := snapshot gPost (some p0)
  let snapOpp := snapshot gPost (some p1)
  let exSelf := zoneBlock gPost .exile (some p0)
  let exOpp := zoneBlock gPost .exile (some p1)
  let rawLog := gPost.log.extract baseLog gPost.log.size
  let gCastMtmte := mustApply (withWhiteMana (addToHand afterDraw prowlStoicStrategist p0) p0 3) p0
    (.cast (handCardNamed (withWhiteMana (addToHand afterDraw prowlStoicStrategist p0) p0 3) p0 "Prowl, Stoic Strategist").id)
  let mtmteSnap := snapshot gCastMtmte (some p0)
  !mentions snapSelf "IntelTopSecret" &&
    !mentions snapOpp "IntelTopSecret" &&
    !mentions exSelf "IntelTopSecret" &&
    !mentions exOpp "IntelTopSecret" &&
    !rawLog.any (mentions · "IntelTopSecret") &&
    mentions mtmteSnap "More Than Meets the Eye"

-- Regression 16 (CR 702.57b Forecast persistent revealed-in-hand rendering & diffing):
-- Activating Forecast during upkeep shows ONLY the forecasted card with `(revealed)` to
-- opponents in `playerBlock`, `zoneBlock`, and `snapshot` while keeping other hand cards
-- hidden (CR 400.2), triggers `changedZones` for `.hand`, survives consecutive upkeep steps,
-- and hides the hand again as soon as a non-upkeep step (`.draw`) begins.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let shCard : CardDef := fromOracle [
    "Sky Hussar RT",
    "{3}{W}{U}",
    "Creature — Human Knight",
    "4/3",
    "Forecast — {W}, Reveal this card from your hand: Draw a card. (Activate only during your upkeep and only once each turn.)"
  ]
  let secretCard : CardDef := fromOracle ["ForecastSecretCard", "{2}", "Artifact"]
  let gUp0 := skipTo (skipTo (skipTo miniAfterDraw .end 40) .precombatMain 40) .upkeep 80
  let g0 := withWhiteMana (addToHand (addToHand (emptyHand gUp0 p0) shCard p0) secretCard p0) p0 2
  let sh := handCardNamed g0 p0 "Sky Hussar RT"
  let sec := handCardNamed g0 p0 "ForecastSecretCard"
  -- Pre-forecast: opponent sees hidden hand
  let preOppZone := zoneBlock g0 (.hand p0) (some p1)
  let preOppPlayer := playerBlock g0 (g0.player p0) (some p1)
  let preOk :=
    preOppZone == "zone Chandra's hand (2)" &&
    mentions preOppPlayer "(hidden)" &&
    !mentions preOppPlayer "Sky Hussar RT" &&
    !mentions preOppPlayer "ForecastSecretCard"
  -- Activate Forecast: opponent now sees Sky Hussar RT (revealed) and (1 hidden), NEVER ForecastSecretCard!
  let g1 := Idle.settle (mustApply (mustApply g0 p0 (.activate sh.id 0)) p0 .pay) 40
  let actOppZone := zoneBlock g1 (.hand p0) (some p1)
  let actOppPlayer := playerBlock g1 (g1.player p0) (some p1)
  let actSelfPlayer := playerBlock g1 (g1.player p0) (some p0)
  let actOk :=
    (changedZones g0 g1).contains (.hand p0) &&
    !canSeeZoneFaces (some p1) (.hand p0) &&
    mentions actOppZone "Sky Hussar RT" &&
    mentions actOppZone "(revealed)" &&
    mentions actOppZone "(2 hidden)" &&
    !mentions actOppZone "ForecastSecretCard" &&
    mentions actOppPlayer "Sky Hussar RT" &&
    mentions actOppPlayer "(revealed)" &&
    !mentions actOppPlayer "ForecastSecretCard" &&
    mentions actSelfPlayer "Sky Hussar RT" &&
    mentions actSelfPlayer "(revealed)" &&
    mentions actSelfPlayer "ForecastSecretCard" &&
    canSeeObjectChoice g1 (some p1) p0 { prompt := "Discard", policy := .range 1 1 false } #[sh.id] &&
    !canSeeObjectChoice g1 (some p1) p0 { prompt := "Discard", policy := .range 1 1 false } #[sec.id]
  -- Advance to draw step: reveal expires, changedZones detects `.hand p0`, opponent sees hidden again!
  let gDraw := skipTo g1 .draw 20
  let drawOppZone := zoneBlock gDraw (.hand p0) (some p1)
  let drawOppPlayer := playerBlock gDraw (gDraw.player p0) (some p1)
  let drawOk :=
    (changedZones g1 gDraw).contains (.hand p0) &&
    !mentions drawOppZone "Sky Hussar RT" &&
    !mentions drawOppPlayer "Sky Hussar RT" &&
    mentions drawOppPlayer "(hidden)"
  preOk && actOk && drawOk

end Mtg.Demo.RenderTestsB
end
