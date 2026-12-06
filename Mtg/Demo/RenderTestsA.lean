import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.DemoFixtures
import Mtg.Demo.Render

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
