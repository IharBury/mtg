import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFractureCommander

/-! ## Consolidated from `StaticAbilities.lean` -/

section
/-!
# Stratified `StaticAbility` Runtime Tests (CR 604 / 613 / 614–616)

Comprehensive gameplay `#guard` regression suite for stratified static abilities
(see `docs/card-and-ability-model.md` and `docs/game-evaluation.md`, anchored
to the 6 November 2026 CR):
1. Layer 3 text changes (`TextChange.replaceCreatureType`) on previously-bypassed
   static abilities: `costReductionIfYouControl`, `flashIfYouControlSubtype`,
   `entersTappedUnlessBehold`, `extraLandIfOtherSubtype`, command-zone
   `eminenceSubtypeSpellsCostLess`, and `armiesYouControlHaveTrample`.
2. Layer 6 ability removal (`losesAbilitiesUntilEot` / Humility) on previously-
   bypassed static abilities (`firstCreatureHasFlash`, `firstCreatureCostsLess`,
   `noncreatureSpellsHaveImprovise`, `tokenDoubling`, `opponentsCantGainLife`,
   `corruptedToxicLifelink`, `protectionFromChosenCardType`) plus CR 613.8
   dependency ordering (a later-timestamp toxic grant still enables lifelink).
3. CR 707.9d P/T CDA stripping on token copies with `CopyModification.setBasePT`.
4. Layer 7a printed CDA vs. Layer 7b `setBasePTUntilEot` vs. Layer 7b granted CDA
   timestamp ordering (CR 613.4a–b / 613.7).
5. Command-zone static abilities (CR 113.6 / 114.4): Eminence cost reduction in
   `.command` (other matching spells only, not self), stacking Elspeth emblems,
   and a command-zone Platinum Angel emblem (`cantLoseAndOpponentsCantWin`).
6. CR 303.4a Aura `enchantRestriction`: `enchantArtifactOrNonAuraEnchantment`,
   `enchantCreatureYouControl`, and novel `"Enchant nonland permanent"` (legality
   and CR 704.5m SBA fall-off).
7. Migrated keywords (`Improvise`, `Extort`, `Sneak`), Baron Helmut Zemo's `Boast`
   on `activatedAbilities`, and `instantSorcerySplitSecond` (stack keyword grant
   + Layer 6 removal).
8. Novel compositional static abilities parsed via `parseOracleCard` and executed
   end-to-end in `Game` (Wizard lord, Goblin cost reducer, opponent spell tax,
   conditional Dragon buff, 3x token multiplier, and player protection from red).
-/

namespace Mtg.Engine.Tests.StaticAbilitiesSuite

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

private def testCause : EventCause := .oneShotEffect none none

private def mustParse (raw : String) : CardDef :=
  match parseOracleCard raw with
  | .ok c => c
  | .error e => panic! s!"parseOracleCard failed: {e}"

private def namedPerm (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing permanent {name}"

private def mkCreature (name : String) (subs : Array CardSubtype)
    (mana : ManaCost := ManaCost.ofGeneric 2) (p t : Int := 2)
    (statics : Array StaticAbility := #[]) (kws : Array KeywordAbility := #[]) : CardDef :=
  { name := name
    manaCost := mana
    types := #[.creature]
    subtypes := subs
    power := some (.fixed p)
    toughness := some (.fixed t)
    staticAbilities := statics
    keywords := kws }

private def mkEmblem (name : String) (statics : Array StaticAbility) : CardDef :=
  { name := name
    types := #[]
    subtypes := #[]
    staticAbilities := statics }

private def addToZone (g : Game) (card : CardDef) (owner : PlayerId) (z : Zone)
    (ctrl : Option PlayerId := some owner) (status : Status := {}) : Game × GameObject :=
  g.allocObject card owner z ctrl status

/-! ### 1. Layer 3 Text Changes on Previously-Bypassed Static Abilities -/

-- `costReductionIfYouControl`: Layer 3 `.dragon` → `.elf` rewrites the self-cost-reduction
-- condition so controlling an Elf reduces the spell's cost by `{2}` while controlling
-- a Dragon does not.
#guard
  let spellCard := mkCreature "P6 Dragon-Scaled Spell" #[.spellshaper]
    (ManaCost.ofGenericAndColor 3 .red) 3 3
    (statics := #[.costReductionIfYouControl 2 .dragon])
  let dragonCard := mkCreature "P6 Test Dragon" #[.dragon]
  let elfCard := mkCreature "P6 Test Elf" #[.elf]
  let (g0, spellObj) := addToZone afterDraw spellCard p0 (.hand p0) (some p0)
  -- Base: Dragon reduces {3}{R} → {1}{R}; Elf does not.
  let gWithDragon := addPermanent g0 dragonCard p0 p0
  let gWithElf := addPermanent g0 elfCard p0 p0
  let baseDragonCost := gWithDragon.playManaCost (gWithDragon.object! spellObj.id) spellCard
  let baseElfCost := gWithElf.playManaCost (gWithElf.object! spellObj.id) spellCard
  -- Apply Layer 3 text change `.dragon` → `.elf` to the spell in hand.
  let tcEff : ContinuousEffectSpec := .layered (.objects #[spellObj.id])
    (.text (.replaceCreatureType .dragon .elf)) .indefinite
  let gTcDragon := gWithDragon.createEffect tcEff (cause := some testCause)
  let gTcElf := gWithElf.createEffect tcEff (cause := some testCause)
  let tcDragonCost := gTcDragon.playManaCost (gTcDragon.object! spellObj.id) spellCard
  let tcElfCost := gTcElf.playManaCost (gTcElf.object! spellObj.id) spellCard
  baseDragonCost == ManaCost.ofGenericAndColor 1 .red &&
    baseElfCost == ManaCost.ofGenericAndColor 3 .red &&
    tcDragonCost == ManaCost.ofGenericAndColor 3 .red &&
    tcElfCost == ManaCost.ofGenericAndColor 1 .red

-- `flashIfYouControlSubtype`: Layer 3 `.dragon` → `.elf` allows casting a sorcery-speed
-- creature spell during the opponent's step (or upkeep) when controlling an Elf.
#guard
  let flashCard := mkCreature "P6 Dragon Ambush" #[.warrior]
    (ManaCost.ofGenericAndColor 2 .red) 3 2
    (statics := #[.flashIfYouControlSubtype .dragon])
  let dragonCard := mkCreature "P6 Flash Dragon" #[.dragon]
  let elfCard := mkCreature "P6 Flash Elf" #[.elf]
  -- `started` is in `.upkeep` where sorcery-speed casting is disallowed for p0.
  let (g0, cardObj) := addToZone started flashCard p0 (.hand p0) (some p0)
  let gDragon := addPermanent g0 dragonCard p0 p0
  let gElf := addPermanent g0 elfCard p0 p0
  let tcEff : ContinuousEffectSpec := .layered (.objects #[cardObj.id])
    (.text (.replaceCreatureType .dragon .elf)) .indefinite
  let gTcDragon := gDragon.createEffect tcEff (cause := some testCause)
  let gTcElf := gElf.createEffect tcEff (cause := some testCause)
  gDragon.timingAllowsCast p0 flashCard (card? := some (gDragon.object! cardObj.id)) &&
    !(gElf.timingAllowsCast p0 flashCard (card? := some (gElf.object! cardObj.id))) &&
    !(gTcDragon.timingAllowsCast p0 flashCard (card? := some (gTcDragon.object! cardObj.id))) &&
    gTcElf.timingAllowsCast p0 flashCard (card? := some (gTcElf.object! cardObj.id))

-- `entersTappedUnlessBehold`: Layer 3 `.dragon` → `.elf` transforms the land's
-- behold replacement subtype on `g.staticAbilities`.
#guard
  let beholdLand : CardDef := {
    name := "P6 Behold Haven"
    types := #[.land]
    staticAbilities := #[.entersTappedUnlessBehold .dragon]
  }
  let g0 := addPermanent afterDraw beholdLand p0 p0
  let lid := (namedPerm g0 beholdLand.name).id
  let g1 := g0.createEffect
    (.layered (.objects #[lid]) (.text (.replaceCreatureType .dragon .elf)) .indefinite)
    (cause := some testCause)
  g0.staticAbilities (g0.object! lid) == #[.entersTappedUnlessBehold .dragon] &&
    g1.staticAbilities (g1.object! lid) == #[.entersTappedUnlessBehold .elf]

-- `extraLandIfOtherSubtype`: Layer 3 `.elf` → `.goblin` updates `landPlaysAllowed`.
#guard
  let scout := mkCreature "P6 Extra Land Scout" #[.scout]
    (statics := #[.extraLandIfOtherSubtype .elf])
  let elfCard := mkCreature "P6 Peer Elf" #[.elf]
  let goblinCard := mkCreature "P6 Peer Goblin" #[.goblin]
  let gBase := addPermanent afterDraw scout p0 p0
  let sid := (namedPerm gBase scout.name).id
  let gElf := addPermanent gBase elfCard p0 p0
  let gGob := addPermanent gBase goblinCard p0 p0
  let tcEff : ContinuousEffectSpec := .layered (.objects #[sid])
    (.text (.replaceCreatureType .elf .goblin)) .indefinite
  let gTcElf := gElf.createEffect tcEff (cause := some testCause)
  let gTcGob := gGob.createEffect tcEff (cause := some testCause)
  gElf.landPlaysAllowed p0 == 2 &&
    gGob.landPlaysAllowed p0 == 1 &&
    gTcElf.landPlaysAllowed p0 == 1 &&
    gTcGob.landPlaysAllowed p0 == 2

-- `eminenceSubtypeSpellsCostLess` in `.command` zone: Layer 3 `.sphinx` → `.goblin`
-- switches which tribal spells receive the `{1}` cost reduction from the command zone!
#guard
  let cmdr := mkCreature "P6 Eminence Commander" #[.sphinx]
    (ManaCost.ofGenericAndColor 4 .blue) 5 5
    (statics := #[.eminenceSubtypeSpellsCostLess .sphinx 1])
  let sphinxSpell := mkCreature "P6 Other Sphinx" #[.sphinx] (ManaCost.ofGenericAndColor 3 .blue)
  let goblinSpell := mkCreature "P6 Other Goblin" #[.goblin] (ManaCost.ofGenericAndColor 3 .red)
  let (g0, cmdrObj) := addToZone afterDraw cmdr p0 .command (some p0)
  let (g1, sphinxObj) := addToZone g0 sphinxSpell p0 (.hand p0) (some p0)
  let (g2, goblinObj) := addToZone g1 goblinSpell p0 (.hand p0) (some p0)
  let gTc := g2.createEffect
    (.layered (.objects #[cmdrObj.id]) (.text (.replaceCreatureType .sphinx .goblin)) .indefinite)
    (cause := some testCause)
  g2.playManaCost (g2.object! sphinxObj.id) sphinxSpell == ManaCost.ofGenericAndColor 2 .blue &&
    g2.playManaCost (g2.object! goblinObj.id) goblinSpell == ManaCost.ofGenericAndColor 3 .red &&
    gTc.playManaCost (gTc.object! sphinxObj.id) sphinxSpell == ManaCost.ofGenericAndColor 3 .blue &&
    gTc.playManaCost (gTc.object! goblinObj.id) goblinSpell == ManaCost.ofGenericAndColor 2 .red

-- `armiesYouControlHaveTrample`: Layer 3 `.army` → `.elf` moves the trample grant
-- from Armies to Elves.
#guard
  let lord := mkCreature "P6 Army Banner" #[.orc] (statics := #[.armiesYouControlHaveTrample])
  let armyC := mkCreature "P6 Test Army" #[.orc, .army]
  let elfC := mkCreature "P6 Test Elf" #[.elf]
  let g0 := addPermanent (addPermanent (addPermanent afterDraw lord p0 p0) armyC p0 p0) elfC p0 p0
  let lid := (namedPerm g0 lord.name).id
  let aid := (namedPerm g0 armyC.name).id
  let eid := (namedPerm g0 elfC.name).id
  let gTc := g0.createEffect
    (.layered (.objects #[lid]) (.text (.replaceCreatureType .army .elf)) .indefinite)
    (cause := some testCause)
  g0.hasSimpleKeyword (g0.object! aid) .trample &&
    !(g0.hasSimpleKeyword (g0.object! eid) .trample) &&
    !(gTc.hasSimpleKeyword (gTc.object! aid) .trample) &&
    gTc.hasSimpleKeyword (gTc.object! eid) .trample

/-! ### 2. Layer 6 Ability Removal (Humility) & CR 613.8 Dependency Ordering -/

-- `firstCreatureHasFlash` + `firstCreatureCostsLess`: active before Humility,
-- both stripped when the source loses all abilities in Layer 6.
#guard
  let guide := mkCreature "P6 First-Creature Guide" #[.elf]
    (statics := #[.firstCreatureCostsLess 1, .firstCreatureHasFlash])
  let bear := mkCreature "P6 Grizzly" #[.bear] (ManaCost.ofGenericAndColor 2 .green)
  let g0 := addPermanent started guide p0 p0
  let gid := (namedPerm g0 guide.name).id
  let (g1, bearObj) := addToZone g0 bear p0 (.hand p0) (some p0)
  let gHum := g1.createEffect (.losesAbilitiesUntilEot gid) (cause := some testCause)
  g1.playManaCost (g1.object! bearObj.id) bear == ManaCost.ofGenericAndColor 1 .green &&
    g1.timingAllowsCast p0 bear (card? := some (g1.object! bearObj.id)) &&
    gHum.playManaCost (gHum.object! bearObj.id) bear == ManaCost.ofGenericAndColor 2 .green &&
    !(gHum.timingAllowsCast p0 bear (card? := some (gHum.object! bearObj.id)))

-- `noncreatureSpellsHaveImprovise`: grants Improvise to noncreature spells before
-- Humility, stripped after `losesAbilitiesUntilEot`.
#guard
  let artificer := mkCreature "P6 Gearsmith" #[.artificer]
    (statics := #[.noncreatureSpellsHaveImprovise])
  let g0 := addPermanent afterDraw artificer p0 p0
  let aid := (namedPerm g0 artificer.name).id
  let gHum := g0.createEffect (.losesAbilitiesUntilEot aid) (cause := some testCause)
  g0.spellHasImprovise lightningBolt p0 && !(gHum.spellHasImprovise lightningBolt p0)

-- `tokenDoubling`: doubles created tokens before Humility, creates 1 token after
-- `losesAbilitiesUntilEot`.
#guard
  let doubler := mkCreature "P6 Token Doubler" #[.spirit] (statics := #[.tokenDoubling])
  let g0 := addPermanent afterDraw doubler p0 p0
  let did := (namedPerm g0 doubler.name).id
  let (gDoubled, _) := g0.createToken p0 bearToken
  let gHum := g0.createEffect (.losesAbilitiesUntilEot did) (cause := some testCause)
  let (gSingle, _) := gHum.createToken p0 bearToken
  let countBears (g : Game) := (g.battlefield.filter (·.name == bearToken.name)).size
  countBears gDoubled == 2 && countBears gSingle == 1

-- `opponentsCantGainLife`: blocks opponent life gain before Humility, allows life
-- gain after `losesAbilitiesUntilEot`.
#guard
  let blocker := mkCreature "P6 Life Blocker" #[.knight] (statics := #[.opponentsCantGainLife])
  let g0 := addPermanent afterDraw blocker p0 p0
  let bid := (namedPerm g0 blocker.name).id
  let gBlocked := g0.gainLife p1 3
  let gHum := g0.createEffect (.losesAbilitiesUntilEot bid) (cause := some testCause)
  let gAllowed := gHum.gainLife p1 3
  (gBlocked.player p1).life == 20 && (gAllowed.player p1).life == 23

-- `corruptedToxicLifelink` + CR 613.8 dependency ordering:
-- 1. With p1 at 3 poison counters, a creature with printed `toxic 1` gains `lifelink`.
-- 2. Even when the Corrupted source entered EARLIER and another creature receives
--    `toxic 1` LATER via `.keywordsUntilEot`, CR 613.8 dependency still grants `lifelink`!
-- 3. `losesAbilitiesUntilEot` on the Corrupted source strips the lifelink grant.
#guard
  let priest := mkCreature "P6 Corrupted Priest" #[.cleric]
    (statics := #[.corruptedToxicLifelink])
  let plainBear := mkCreature "P6 Plain Bear" #[.bear]
  let g0 := (addPermanent (addPermanent afterDraw priest p0 p0) plainBear p0 p0).addPlayerCounters p1 .poison 3
  let pid := (namedPerm g0 priest.name).id
  let bid := (namedPerm g0 plainBear.name).id
  -- Before toxic grant: plainBear has no lifelink.
  let noLifelinkBefore := !(g0.hasSimpleKeyword (g0.object! bid) .lifelink)
  -- Grant `toxic 1` at a LATER timestamp than `priest`!
  let gToxic := g0.createEffect (.keywordsUntilEot bid #[.toxic 1]) (cause := some testCause)
  let hasLifelinkByDep := gToxic.hasSimpleKeyword (gToxic.object! bid) .lifelink
  -- Humility on `priest` strips the lifelink grant while keeping `toxic 1`.
  let gHum := gToxic.createEffect (.losesAbilitiesUntilEot pid) (cause := some testCause)
  let lostLifelinkAfterHum := !(gHum.hasSimpleKeyword (gHum.object! bid) .lifelink) &&
    gHum.hasKeyword (gHum.object! bid) (fun | .toxic _ => true | _ => false)
  noLifelinkBefore && hasLifelinkByDep && lostLifelinkAfterHum

-- `protectionFromChosenCardType`: protects player and creatures you control (NOT
-- noncreature artifacts) from the chosen card type, and `losesAbilitiesUntilEot`
-- strips both player and creature protection cleanly.
#guard
  let emissary := mkCreature "P6 Chosen Prot Angel" #[.angel]
    (statics := #[.asEntersChooseCardType, .protectionFromChosenCardType])
  let bear := mkCreature "P6 Protected Bear" #[.bear]
  let relic : CardDef := { name := "P6 Unprotected Relic", types := #[.artifact] }
  let (g0, emObj) := addToZone afterDraw emissary p0 .battlefield (some p0)
    (status := { chosenCardType := some .instant })
  let g1 := addPermanent (addPermanent g0 bear p0 p0) relic p0 p0
  let (g2, boltObj) := addToZone g1 lightningBolt p1 .stack (some p1)
  let bid := (namedPerm g2 bear.name).id
  let rid := (namedPerm g2 relic.name).id
  let bolt := g2.object! boltObj.id
  let gHum := g2.createEffect (.losesAbilitiesUntilEot emObj.id) (cause := some testCause)
  -- Before Humility: player p0 and Bear are protected from Instant, Relic is NOT.
  !(g2.playerCanBeTargetedBy p1 p0 (some boltObj.id)) &&
    g2.protectedFrom (g2.object! bid) bolt &&
    !(g2.protectedFrom (g2.object! rid) bolt) &&
    -- After Humility on emissary: neither player nor Bear is protected.
    gHum.playerCanBeTargetedBy p1 p0 (some boltObj.id) &&
    !(gHum.protectedFrom (gHum.object! bid) bolt)

/-! ### 3. CR 707.9d P/T CDA Stripping on Token Copy with `setBasePT` -/

-- Copying a `*/*` CDA creature with `CopyModification.setBasePT 4 4` strips the P/T-
-- defining CDA (CR 707.9d) while keeping non-PT statics (`cantBeBlocked`), so the
-- resulting token is a 4/4 regardless of land count.
#guard
  let cdaCreature : CardDef := {
    name := "P6 Land-Bound Stalker"
    types := #[.creature]
    subtypes := #[.elemental]
    power := some (.star 0)
    toughness := some (.star 0)
    staticAbilities := #[.powerToughnessEqualLandsYouControl, .cantBeBlocked]
  }
  let g0 := addPermanent (addPermanent afterDraw cdaCreature p0 p0) forest p0 p0
  let srcId := (namedPerm g0 cdaCreature.name).id
  match g0.resolveCopyTokenForObject? srcId #[.setBasePT 4 4] with
  | none => false
  | some copiedDef =>
    let (g1, tok) := g0.createToken p0 copiedDef
    copiedDef.power == some (.fixed 4) &&
      copiedDef.toughness == some (.fixed 4) &&
      !(copiedDef.staticAbilities.any StaticAbility.isPTDefiningCDA) &&
      copiedDef.staticAbilities.contains .cantBeBlocked &&
      g1.power (g1.object! tok.id) == 4 &&
      g1.toughness (g1.object! tok.id) == 4

/-! ### 4. Layer 7a Printed CDA vs. Layer 7b `setBasePTUntilEot` vs. Granted CDA -/

-- A creature with printed Layer 7a `powerToughnessEqualLandsYouControl` and 3 Forests:
-- * Base: 3/3 (Layer 7a).
-- * After `setBasePTUntilEot (1, 1)` (Layer 7b): overridden to 1/1.
-- * After granting a second P/T CDA via `.grantedStatic` at a LATER timestamp (Layer 7b):
--   the later-timestamp Layer 7b granted CDA wins over `setBasePTUntilEot (1, 1)` → 3/3!
#guard
  let landElem : CardDef := {
    name := "P6 Layer7 Elemental"
    types := #[.creature]
    subtypes := #[.elemental]
    power := some (.star 0)
    toughness := some (.star 0)
    staticAbilities := #[.powerToughnessEqualLandsYouControl]
  }
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent afterDraw landElem p0 p0)
    forest p0 p0) forest p0 p0) forest p0 p0
  let eid := (namedPerm g0 landElem.name).id
  let gSet11 := g0.createEffect (.setBasePTUntilEot eid (1, 1)) (cause := some testCause)
  let gGrantLater := gSet11.createEffect
    (.grantedStatic eid .powerToughnessEqualLandsYouControl) (cause := some testCause)
  g0.power (g0.object! eid) == 3 && g0.toughness (g0.object! eid) == 3 &&
    gSet11.power (gSet11.object! eid) == 1 && gSet11.toughness (gSet11.object! eid) == 1 &&
    gGrantLater.power (gGrantLater.object! eid) == 3 &&
    gGrantLater.toughness (gGrantLater.object! eid) == 3

/-! ### 5. Command-Zone Statics (CR 113.6 / 114.4) -/

-- Eminence in `.command` reduces OTHER Sphinx spells by `{1}`, does NOT reduce its own
-- cost when cast from the command zone, and does NOT reduce non-Sphinx spells.
#guard
  let cmdr := mkCreature "P6 Sphinx Sovereign" #[.sphinx]
    (ManaCost.ofGenericAndColor 4 .blue) 5 5
    (statics := #[.eminenceSubtypeSpellsCostLess .sphinx 1])
  let otherSphinx := mkCreature "P6 Peer Sphinx" #[.sphinx] (ManaCost.ofGenericAndColor 3 .blue)
  let bear := mkCreature "P6 Plain Bear" #[.bear] (ManaCost.ofGenericAndColor 3 .green)
  let (g0, cmdrObj) := addToZone afterDraw cmdr p0 .command (some p0)
  let (g1, otherObj) := addToZone g0 otherSphinx p0 (.hand p0) (some p0)
  let (g2, bearObj) := addToZone g1 bear p0 (.hand p0) (some p0)
  g2.playManaCost (g2.object! cmdrObj.id) cmdr == ManaCost.ofGenericAndColor 4 .blue &&
    g2.playManaCost (g2.object! otherObj.id) otherSphinx == ManaCost.ofGenericAndColor 2 .blue &&
    g2.playManaCost (g2.object! bearObj.id) bear == ManaCost.ofGenericAndColor 3 .green

-- Two Elspeth emblems in `.command` stack to give a 2/2 Bear +4/+4 (6/6) and flying.
#guard
  let elspethEmblem := mkEmblem "Elspeth Emblem"
    #[.creaturesYouControlGetAndHave 2 2 #[Keyword.flying]]
  let bear := mkCreature "P6 Emblem Bear" #[.bear] (p := 2) (t := 2)
  let g0 := addPermanent afterDraw bear p0 p0
  let (g1, _) := addToZone g0 elspethEmblem p0 .command (some p0)
  let (g2, _) := addToZone g1 elspethEmblem p0 .command (some p0)
  let b := namedPerm g2 bear.name
  g2.power b == 6 && g2.toughness b == 6 && g2.hasSimpleKeyword b .flying

-- Platinum Angel emblem (`cantLoseAndOpponentsCantWin`) in `.command`:
-- p0 survives 0 life across `checkSBA`, and `playerCantWin p1` is true.
#guard
  let angelEmblem := mkEmblem "Platinum Emblem" #[.cantLoseAndOpponentsCantWin]
  let (g0, _) := addToZone afterDraw angelEmblem p0 .command (some p0)
  let gZero := g0.setLifeTotal p0 0
  let gAfterSba := gZero.checkSBA
  !gAfterSba.over && gAfterSba.playerCantWin p1

/-! ### 6. CR 303.4a Aura `enchantRestriction` & CR 704.5m SBA Fall-Off -/

-- `enchantArtifactOrNonAuraEnchantment` and `enchantCreatureYouControl` enforce
-- exact CR 303.4a host legality.
#guard
  let relicAura : CardDef := {
    name := "P6 Relic Aura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantArtifactOrNonAuraEnchantment]
  }
  let loyalAura : CardDef := {
    name := "P6 Loyal Aura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantCreatureYouControl]
  }
  let plainArtifact : CardDef := { name := "P6 Artifact", types := #[.artifact] }
  let plainEnch : CardDef := { name := "P6 Enchantment", types := #[.enchantment] }
  let otherAura : CardDef := { name := "P6 Other Aura", types := #[.enchantment], subtypes := #[.aura] }
  let myBear := mkCreature "P6 My Bear" #[.bear]
  let oppBear := mkCreature "P6 Opp Bear" #[.bear]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (addPermanent (addPermanent afterDraw relicAura p0 p0) loyalAura p0 p0)
    plainArtifact p0 p0) plainEnch p0 p0) otherAura p0 p0) myBear p0 p0) oppBear p1 p1
  let rA := namedPerm g0 relicAura.name
  let lA := namedPerm g0 loyalAura.name
  g0.auraObjCanEnchant (namedPerm g0 plainArtifact.name) rA &&
    g0.auraObjCanEnchant (namedPerm g0 plainEnch.name) rA &&
    !(g0.auraObjCanEnchant (namedPerm g0 otherAura.name) rA) &&
    !(g0.auraObjCanEnchant (namedPerm g0 myBear.name) rA) &&
    g0.auraObjCanEnchant (namedPerm g0 myBear.name) lA &&
    !(g0.auraObjCanEnchant (namedPerm g0 oppBear.name) lA)

-- Novel `"Enchant nonland permanent"` parsed via `parseOracleCard`: legal on a Bear
-- or Artifact, illegal on a Mountain, and CR 704.5m SBA sends it to the graveyard
-- when attached to a Mountain.
#guard
  let wardAura := mustParse
    "Ward of Permanence\n{1}{W}\nEnchantment — Aura\nEnchant nonland permanent\nEnchanted permanent has hexproof."
  let myBear := mkCreature "P6 Hex Bear" #[.bear]
  let g0 := addPermanent (addPermanent afterDraw myBear p0 p0) mountain p0 p0
  let bearId := (namedPerm g0 myBear.name).id
  let mtnId := (namedPerm g0 "Mountain").id
  let (gOnBear, a1) := g0.allocObject wardAura p0 .battlefield (some p0)
    (attachedTo := some bearId)
  let (gOnMtn, a2) := g0.allocObject wardAura p0 .battlefield (some p0)
    (attachedTo := some mtnId)
  let gAfterSba := gOnMtn.checkSBA
  gOnBear.auraObjCanEnchant (gOnBear.object! bearId) (gOnBear.object! a1.id) &&
    gOnBear.hasKeyword (gOnBear.object! bearId) (· == Keyword.hexproof) &&
    !(gOnMtn.auraObjCanEnchant (gOnMtn.object! mtnId) (gOnMtn.object! a2.id)) &&
    !(gAfterSba.battlefield.any (·.id == a2.id)) &&
    (gAfterSba.player p0).graveyard.any (fun id => (gAfterSba.object! id).name == wardAura.name)

/-! ### 7. Migrated Keywords (`Improvise`, `Extort`, `Sneak`), Zemo `Boast`, & Split Second -/

-- `Improvise`, `Extort`, and `Sneak` live on `keywords` (not `staticAbilities`) and
-- expand via `KeywordAbility.expand`; `spellHasImprovise` honors `KeywordAbility.simple .improvise`.
#guard
  let impCard := mustParse "P6 Imp Spell\n{4}{U}\nArtifact\nImprovise"
  let extCard := mustParse "P6 Extort Cleric\n{1}{W}\nCreature — Cleric\n2/2\nExtort"
  let snkCard := mustParse "P6 Sneak Ninja\n{3}{U}\nCreature — Ninja\n3/2\nSneak {1}{U}"
  impCard.staticAbilities.isEmpty &&
    afterDraw.spellHasImprovise impCard p0 &&
    extCard.staticAbilities.isEmpty &&
    !(KeywordAbility.expand (.simple .extort)).triggeredAbilities.isEmpty &&
    snkCard.staticAbilities.isEmpty &&
    !(KeywordAbility.expand (.sneak (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .blue)))).alternativeCosts.isEmpty

-- Baron Helmut Zemo's Boast lives on `activatedAbilities` (`isBoast`), not
-- `staticAbilities`; `canActivateBoast` is false before attacking and true after.
#guard
  let zemo := mustParse
    "Baron Helmut Zemo\n{2}{B}\nLegendary Creature — Human Villain\n3/3\nBoast — Exile any number of black cards from your graveyard with fifteen or more black mana symbols among their mana costs: Copy those exiled cards. You may cast up to three of the copies without paying their mana costs."
  let g0 := addPermanent afterDraw zemo p0 p0
  let zid := (namedPerm g0 zemo.name).id
  let gAttacked := g0.record
    (GameEvent.attackersDeclared g0.turnNumber p0 #[(g0.snapshot (g0.object! zid), AttackTarget.player p1)])
  zemo.staticAbilities.isEmpty &&
    zemo.activatedAbilities.any ActivatedAbility.isBoast &&
    !(g0.canActivateBoast (g0.object! zid)) &&
    gAttacked.canActivateBoast (gAttacked.object! zid)

-- `instantSorcerySplitSecond` grants `Keyword.splitSecond` to instant/sorcery spells
-- you control on the stack (`g.splitSecondOnStack`), and `losesAbilitiesUntilEot` removes it.
#guard
  let weaver := mkCreature "P6 Split-Second Weaver" #[.wizard]
    (statics := #[.instantSorcerySplitSecond])
  let g0 := addPermanent afterDraw weaver p0 p0
  let wid := (namedPerm g0 weaver.name).id
  let (g1, boltObj) := addToZone g0 lightningBolt p0 .stack (some p0)
  let g1 := { g1 with stack := g1.stack.push { objectId := boltObj.id, controller := p0, targets := #[] } }
  let gHum := g1.createEffect (.losesAbilitiesUntilEot wid) (cause := some testCause)
  g1.hasSimpleKeyword (g1.object! boltObj.id) .splitSecond &&
    g1.splitSecondOnStack &&
    !(gHum.hasSimpleKeyword (gHum.object! boltObj.id) .splitSecond) &&
    !(gHum.splitSecondOnStack)

/-! ### 8. Novel Compositional Static Abilities Parsed & Executed End-to-End -/

-- Novel Wizard lord: `"Other Wizard creatures you control get +2/+1 and have vigilance and lifelink."`
#guard
  let lord := mustParse
    "Archmage Tutor\n{2}{U}\nCreature — Human Wizard\n2/2\nOther Wizard creatures you control get +2/+1 and have vigilance and lifelink."
  let peerWiz := mkCreature "P6 Peer Wizard" #[.wizard] (p := 1) (t := 1)
  let peerBear := mkCreature "P6 Peer Bear" #[.bear] (p := 2) (t := 2)
  let g0 := addPermanent (addPermanent (addPermanent afterDraw lord p0 p0) peerWiz p0 p0) peerBear p0 p0
  let lObj := namedPerm g0 lord.name
  let wObj := namedPerm g0 peerWiz.name
  let bObj := namedPerm g0 peerBear.name
  -- Self is NOT buffed; peer Wizard IS 3/2 with vigilance & lifelink; peer Bear is untouched.
  g0.power lObj == 2 && g0.toughness lObj == 2 && !(g0.hasSimpleKeyword lObj .vigilance) &&
    g0.power wObj == 3 && g0.toughness wObj == 2 &&
    g0.hasSimpleKeyword wObj .vigilance && g0.hasSimpleKeyword wObj .lifelink &&
    g0.power bObj == 2 && g0.toughness bObj == 2 && !(g0.hasSimpleKeyword bObj .lifelink)

-- Novel Goblin cost reducer + Opponent noncreature spell tax parsed via `parseOracleCard`.
#guard
  let reducer := mustParse
    "Goblin Costcutter\n{1}{R}\nCreature — Goblin Shaman\n1/1\nGoblin spells you cast cost {2} less to cast."
  let taxer := mustParse
    "Dampening Arbiter\n{2}{W}\nCreature — Human Advisor\n2/3\nNoncreature spells your opponents cast cost {2} more to cast."
  let goblinSpell := mkCreature "P6 Big Goblin" #[.goblin] (ManaCost.ofGenericAndColor 3 .red)
  let bearSpell := mkCreature "P6 Plain Bear" #[.bear] (ManaCost.ofGenericAndColor 3 .green)
  let g0 := addPermanent (addPermanent afterDraw reducer p0 p0) taxer p0 p0
  let (g1, gObj) := addToZone g0 goblinSpell p0 (.hand p0) (some p0)
  let (g2, bObj) := addToZone g1 bearSpell p0 (.hand p0) (some p0)
  let (g3, myBolt) := addToZone g2 lightningBolt p0 (.hand p0) (some p0)
  let (g4, oppBolt) := addToZone g3 lightningBolt p1 (.hand p1) (some p1)
  let (g5, oppBear) := addToZone g4 bearSpell p1 (.hand p1) (some p1)
  g5.playManaCost (g5.object! gObj.id) goblinSpell == ManaCost.ofGenericAndColor 1 .red &&
    g5.playManaCost (g5.object! bObj.id) bearSpell == ManaCost.ofGenericAndColor 3 .green &&
    g5.playManaCost (g5.object! myBolt.id) lightningBolt == ManaCost.ofColor .red &&
    g5.playManaCost (g5.object! oppBolt.id) lightningBolt ==
      lightningBolt.manaCost.addCost (ManaCost.ofGeneric 2) &&
    g5.playManaCost (g5.object! oppBear.id) bearSpell == ManaCost.ofGenericAndColor 3 .green

-- Novel conditional Dragon buff: `"As long as you control a Dragon, this creature gets +3/+3 and has flying and trample."`
#guard
  let warden := mustParse
    "Dragonkin Warden\n{2}{R}\nCreature — Human Warrior\n2/2\nAs long as you control a Dragon, this creature gets +3/+3 and has flying and trample."
  let dragon := mkCreature "P6 Ally Dragon" #[.dragon]
  let gNo := addPermanent afterDraw warden p0 p0
  let gYes := addPermanent gNo dragon p0 p0
  let wNo := namedPerm gNo warden.name
  let wYes := namedPerm gYes warden.name
  gNo.power wNo == 2 && gNo.toughness wNo == 2 && !(gNo.hasSimpleKeyword wNo .flying) &&
    gYes.power wYes == 5 && gYes.toughness wYes == 5 &&
    gYes.hasSimpleKeyword wYes .flying && gYes.hasSimpleKeyword wYes .trample

-- Novel 3x token multiplier: `"If one or more tokens would be created under your control, three times that many of those tokens are created instead."`
#guard
  let tripler := mustParse
    "Tripling Procession\n{4}{W}\nEnchantment\nIf one or more tokens would be created under your control, three times that many of those tokens are created instead."
  let g0 := addPermanent afterDraw tripler p0 p0
  let (g1, _) := g0.createToken p0 bearToken
  (g1.battlefield.filter (·.name == bearToken.name)).size == 3

-- Novel player protection parsed via `parseOracleCard`: `"You have protection from red."`
#guard
  let ward := mustParse
    "Circle of Ember Ward\n{1}{W}\nEnchantment\nYou have protection from red."
  let greenSpell : CardDef := {
    name := "P6 Green Instant"
    manaCost := ManaCost.ofColor .green
    types := #[.instant]
  }
  let g0 := addPermanent afterDraw ward p0 p0
  let (g1, redSrc) := addToZone g0 lightningBolt p1 .stack (some p1)
  let (g2, greenSrc) := addToZone g1 greenSpell p1 .stack (some p1)
  !(g2.playerCanBeTargetedBy p1 p0 (some redSrc.id)) &&
    g2.playerCanBeTargetedBy p1 p0 (some greenSrc.id)

-- Catalog Null Summoner `renderFullOracle` round-trip preserves `castExiledWithSevenInGraveyard`.
#guard
  match parseOracleCard (renderFullOracle nullSummoner) with
  | .ok d => d.staticAbilities == nullSummoner.staticAbilities &&
      d.staticAbilities.contains .castExiledWithSevenInGraveyard
  | .error _ => false

-- Novel Layer 7a CDAs with `.aggregate .sum (.stat .power)` and `.aggregate .max (.stat .power)`
-- evaluate cycle-safely (including counters on other creatures!) instead of returning 0 or count.
#guard
  let sumAvatar := mustParse
    "Total Power Avatar\n{3}{G}\nCreature — Avatar\n*/2\nTotal Power Avatar's power is equal to the total power of creatures you control."
  let maxAvatar := mustParse
    "Greatest Power Avatar\n{3}{G}\nCreature — Avatar\n*/2\nGreatest Power Avatar's power is equal to the greatest power among creatures you control."
  let bear := mkCreature "P6 Stat Bear" #[.bear] (p := 2) (t := 2)
  let giant := mkCreature "P6 Stat Giant" #[.giant] (p := 3) (t := 3)
  let g0 := addPermanent (addPermanent afterDraw bear p0 p0) giant p0 p0
  let giantId := (namedPerm g0 giant.name).id
  -- Put a +1/+1 counter on Giant so its power is 4 (Bear = 2, Giant = 4).
  let g1 := g0.record (GameEvent.rules g0.turnNumber
    (.permanent (.counters (.object (g0.snapshot (g0.object! giantId))) .plusOnePlusOne (.put 1) none))
    (.gameRule .staticAbility))
  let gSum := addPermanent g1 sumAvatar p0 p0
  let gMax := addPermanent g1 maxAvatar p0 p0
  let sumObj := namedPerm gSum sumAvatar.name
  let maxObj := namedPerm gMax maxAvatar.name
  -- Bear (2) + Giant (4) + self (0 while undetermined) = 6; max(2, 4, 0) = 4.
  gSum.power sumObj == 6 && gSum.toughness sumObj == 2 &&
    gMax.power maxObj == 4 && gMax.toughness maxObj == 2

-- Layer 7c `.objectStat`, `.aggregate .min`, and `.aggregate .countDistinct` over `.stat .power`.
#guard
  let creaturesYouCtrl : ObjectExpr :=
    .inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])
  let minPump : StaticAbility :=
    .continuous none StaticAbility.scopeSelf
      (.modifyPT (.aggregate .min (.stat .power) creaturesYouCtrl) (.const 0))
  let distinctPump : StaticAbility :=
    .continuous none StaticAbility.scopeSelf
      (.modifyPT (.aggregate .countDistinct (.stat .power) creaturesYouCtrl) (.const 0))
  let equipHostPower : StaticAbility :=
    .continuous none StaticAbility.scopeEquippedCreature
      (.modifyPT (.objectStat .power .attachedHost) (.const 0))
  let minCreature := mkCreature "P6 Min Pump" #[.elf] (p := 1) (t := 1) (statics := #[minPump])
  let distCreature := mkCreature "P6 Distinct Pump" #[.elf] (p := 1) (t := 1) (statics := #[distinctPump])
  let powerSword : CardDef := {
    name := "P6 Power Doubler Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
    staticAbilities := #[equipHostPower]
  }
  let bear1 := mkCreature "P6 Bear A" #[.bear] (p := 2) (t := 2)
  let bear2 := mkCreature "P6 Bear B" #[.bear] (p := 2) (t := 2)
  let giant := mkCreature "P6 Giant C" #[.giant] (p := 5) (t := 5)
  let g0 := addPermanent (addPermanent (addPermanent afterDraw bear1 p0 p0) bear2 p0 p0) giant p0 p0
  let gMin := addPermanent g0 minCreature p0 p0
  let gDist := addPermanent g0 distCreature p0 p0
  -- For gMin: powers among creatures are 2, 2, 5, and self base 1 -> min = 1, so 1 + 1 = 2.
  -- For gDist: distinct powers are {2, 5, 1} -> countDistinct = 3, so 1 + 3 = 4.
  let bear1Id := (namedPerm g0 bear1.name).id
  let (gEq, _) := g0.allocObject powerSword p0 .battlefield (some p0) (attachedTo := some bear1Id)
  -- Attached to 2/2 Bear A: `.objectStat .power .attachedHost` sees Bear A's base 2 -> 2 + 2 = 4.
  gMin.power (namedPerm gMin minCreature.name) == 2 &&
    gDist.power (namedPerm gDist distCreature.name) == 4 &&
    gEq.power (gEq.object! bear1Id) == 4

-- Layer 6/7c conditions: `.eventOccurredLastTurn`, this-turn `.gainedLife`, and `.castPred (.wasKicked .this)`.
#guard
  let mourning := mustParse
    "Mourning Banner\n{2}{B}\nEnchantment\nAs long as a creature died last turn, creatures you control get +1/+1."
  let chorus := mustParse
    "Soul Chorus\n{2}{W}\nEnchantment\nAs long as you gained life this turn, creatures you control get +1/+1."
  let kickedLord := mkCreature "P6 Kicked Champion" #[.knight] (p := 2) (t := 2)
    (statics := #[
      .continuous (some (.castPred (.wasKicked .this))) StaticAbility.scopeSelf
        (.all #[.modifyPT (.const 2) (.const 2), .grantKeywords #[Keyword.vigilance]])
    ])
  let bear := mkCreature "P6 Cond Bear" #[.bear] (p := 2) (t := 2)
  let fodder := mkCreature "P6 Dying Fodder" #[.goblin] (p := 1) (t := 1)
  -- 1. Last-turn creature death: off on turn 1 when fodder dies, ON on turn 2, OFF on turn 3.
  let g0 := addPermanent (addPermanent (addPermanent afterDraw mourning p0 p0) bear p0 p0) fodder p0 p0
  let fodderId := (namedPerm g0 fodder.name).id
  let (gDiedT1, _) := g0.move fodderId (.graveyard p0) none (verb := some .destroy) (cause := some testCause)
  let gTurn2 := gDiedT1.record (GameEvent.turnBegan (gDiedT1.turnNumber + 1) p1 false)
  let gTurn3 := gTurn2.record (GameEvent.turnBegan (gTurn2.turnNumber + 1) p0 false)
  let b1 := namedPerm gDiedT1 bear.name
  let b2 := namedPerm gTurn2 bear.name
  let b3 := namedPerm gTurn3 bear.name
  -- 2. This-turn life gain: off before `gainLife`, ON after `gainLife`.
  let gLife0 := addPermanent (addPermanent afterDraw chorus p0 p0) bear p0 p0
  let gLife1 := gLife0.gainLife p0 2
  -- 3. `.castPred (.wasKicked .this)`: off when un-kicked, ON when cast kicked.
  let gKick0 := addPermanent afterDraw kickedLord p0 p0
  let kickId := (namedPerm gKick0 kickedLord.name).id
  let gKick1 := gKick0.record (GameEvent.rules gKick0.turnNumber
    (.cast (.announced kickId #[] none #[.kicker])) testCause)
  gDiedT1.power b1 == 2 &&
    gTurn2.power b2 == 3 && gTurn2.toughness b2 == 3 &&
    gTurn3.power b3 == 2 &&
    gLife0.power (namedPerm gLife0 bear.name) == 2 &&
    gLife1.power (namedPerm gLife1 bear.name) == 3 &&
    gKick0.power (gKick0.object! kickId) == 2 && !(gKick0.hasSimpleKeyword (gKick0.object! kickId) .vigilance) &&
    gKick1.power (gKick1.object! kickId) == 4 && gKick1.hasSimpleKeyword (gKick1.object! kickId) .vigilance

-- Keyword predicates (`.hasKeyword`, `.not (.hasKeyword ...)`) in CDAs, Layer 6/7c scopes,
-- and static conditions, including CR 613.8 dependency on flying counters and Equipment.
#guard
  let skyAvatar := mustParse
    "Sky Power Avatar\n{3}{U}\nCreature — Avatar\n*/2\nSky Power Avatar's power is equal to the total power of creatures you control with flying."
  let grounded := mustParse
    "Grounded Sanctuary\n{2}{G}\nEnchantment\nCreatures you control without flying get +1/+1 and have hexproof."
  let skywatch := mustParse
    "Skywatch Banner\n{2}{W}\nEnchantment\nAs long as you control a creature with flying, creatures you control get +1/+1 and have vigilance."
  let flyBoots : CardDef := {
    name := "P6 Winged Boots"
    types := #[.artifact]
    subtypes := #[.equipment]
    staticAbilities := #[.continuous none StaticAbility.scopeEquippedCreature (.grantKeywords #[Keyword.flying])]
  }
  let bear := mkCreature "P6 Ground Bear" #[.bear] (p := 2) (t := 2)
  let hawk := mkCreature "P6 Sky Hawk" #[.bird] (p := 3) (t := 2) (kws := #[Keyword.flying])
  -- 1. CDA "total power of creatures you control with flying": Bear (2, no flying) excluded, Hawk (3, flying) included -> 3.
  let gAv0 := addPermanent (addPermanent (addPermanent afterDraw bear p0 p0) hawk p0 p0) skyAvatar p0 p0
  let bearAvId := (namedPerm gAv0 bear.name).id
  let (gAvEq, _) := gAv0.allocObject flyBoots p0 .battlefield (some p0) (attachedTo := some bearAvId)
  -- After equipping Bear with Winged Boots, Bear has flying -> total flying power = 3 + 2 = 5.
  -- 2. "Creatures you control without flying get +1/+1 and have hexproof":
  let gGr0 := addPermanent (addPermanent (addPermanent afterDraw grounded p0 p0) bear p0 p0) hawk p0 p0
  let grBearId := (namedPerm gGr0 bear.name).id
  let grHawkId := (namedPerm gGr0 hawk.name).id
  -- Put a flying counter on Bear -> CR 613.8 dependency removes both hexproof and +1/+1.
  let gGrFly := gGr0.record (GameEvent.rules gGr0.turnNumber
    (.permanent (.counters (.object (gGr0.snapshot (gGr0.object! grBearId))) .flying (.put 1) none))
    (.gameRule .staticAbility))
  -- 3. "As long as you control a creature with flying, creatures you control get +1/+1 and have vigilance":
  let gSw0 := addPermanent (addPermanent afterDraw skywatch p0 p0) bear p0 p0
  let swBearId := (namedPerm gSw0 bear.name).id
  let gSwFly := gSw0.record (GameEvent.rules gSw0.turnNumber
    (.permanent (.counters (.object (gSw0.snapshot (gSw0.object! swBearId))) .flying (.put 1) none))
    (.gameRule .staticAbility))
  let gSwHawk := addPermanent gSw0 hawk p0 p0
  gAv0.power (namedPerm gAv0 skyAvatar.name) == 3 &&
    gAvEq.power (namedPerm gAvEq skyAvatar.name) == 5 &&
    gGr0.power (gGr0.object! grBearId) == 3 && gGr0.hasKeyword (gGr0.object! grBearId) (· == Keyword.hexproof) &&
    gGr0.power (gGr0.object! grHawkId) == 3 && !(gGr0.hasKeyword (gGr0.object! grHawkId) (· == Keyword.hexproof)) &&
    gGrFly.power (gGrFly.object! grBearId) == 2 && !(gGrFly.hasKeyword (gGrFly.object! grBearId) (· == Keyword.hexproof)) &&
    gSw0.power (gSw0.object! swBearId) == 2 && !(gSw0.hasSimpleKeyword (gSw0.object! swBearId) .vigilance) &&
    gSwFly.power (gSwFly.object! swBearId) == 3 && gSwFly.hasSimpleKeyword (gSwFly.object! swBearId) .vigilance &&
    gSwHawk.power (gSwHawk.object! swBearId) == 3 && gSwHawk.hasSimpleKeyword (gSwHawk.object! swBearId) .vigilance

-- Layer 7c cycle breaking preserves +1/+1 counters and non-dependent static pumps (CR 613.7 / 613.8).
#guard
  let equipHostPower : StaticAbility :=
    .continuous none StaticAbility.scopeEquippedCreature
      (.modifyPT (.objectStat .power .attachedHost) (.const 0))
  let powerSword : CardDef := {
    name := "P6 Counter-Aware Power Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
    staticAbilities := #[equipHostPower]
  }
  let anthem := mustParse
    "P6 Honor Banner\n{1}{W}\nEnchantment\nCreatures you control get +1/+1."
  let bear := mkCreature "P6 Counter Bear" #[.bear] (p := 2) (t := 2)
  let g0 := addPermanent afterDraw bear p0 p0
  let bearId := (namedPerm g0 bear.name).id
  -- Put a +1/+1 counter on Bear (power 3 before Equipment).
  let g1 := g0.record (GameEvent.rules g0.turnNumber
    (.permanent (.counters (.object (g0.snapshot (g0.object! bearId))) .plusOnePlusOne (.put 1) none))
    (.gameRule .staticAbility))
  let (gEq, _) := g1.allocObject powerSword p0 .battlefield (some p0) (attachedTo := some bearId)
  -- 2/2 + 1/1 counter = 3/3 -> Sword adds +3/+0 -> 6/3 (not 5/3!).
  let gEqAnthem := addPermanent gEq anthem p0 p0
  -- With Anthem (+1/+1) applying first: 2/2 + 1/1 counter + 1/1 anthem = 4/4 -> Sword adds +4/+0 -> 8/4!
  -- Also test `min` self-pump with a +1/+1 counter on `minCreature` (1/1 + counter = 2/2).
  let creaturesYouCtrl : ObjectExpr :=
    .inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])
  let minCreature := mkCreature "P6 Counter Min Pump" #[.elf] (p := 1) (t := 1)
    (statics := #[.continuous none StaticAbility.scopeSelf
      (.modifyPT (.aggregate .min (.stat .power) creaturesYouCtrl) (.const 0))])
  let giant := mkCreature "P6 Giant D" #[.giant] (p := 5) (t := 5)
  let gMin0 := addPermanent (addPermanent (addPermanent afterDraw bear p0 p0) giant p0 p0) minCreature p0 p0
  let minId := (namedPerm gMin0 minCreature.name).id
  let gMin1 := gMin0.record (GameEvent.rules gMin0.turnNumber
    (.permanent (.counters (.object (gMin0.snapshot (gMin0.object! minId))) .plusOnePlusOne (.put 1) none))
    (.gameRule .staticAbility))
  -- Pre-static powers: Bear=2, Giant=5, minCreature=2 -> min=2 -> 2 + 2 = 4.
  gEq.power (gEq.object! bearId) == 6 && gEq.toughness (gEq.object! bearId) == 3 &&
    gEqAnthem.power (gEqAnthem.object! bearId) == 8 && gEqAnthem.toughness (gEqAnthem.object! bearId) == 4 &&
    gMin1.power (gMin1.object! minId) == 4

-- Post-Layer-7 callers (`entersWithCounters` and combat-rule conditions) evaluate full P/T
-- including counters, pumps, and CDAs rather than printed box values.
#guard
  let creaturesYouCtrl : ObjectExpr :=
    .inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])
  let powerHydra := mkCreature "P6 Power Hydra" #[.hydra] (p := 0) (t := 0)
    (statics := #[
      StaticAbility.entersWithCounters .plusOnePlusOne
        (.aggregate .sum (.stat .power) creaturesYouCtrl)
    ])
  let landCda := mkCreature "P6 Land Avatar" #[.elemental] (p := 0) (t := 2)
    (statics := #[StaticAbility.powerToughnessEqualLandsYouControl])
  let bear := mkCreature "P6 Buffed Bear" #[.bear] (p := 2) (t := 2)
  let forest : CardDef := { name := "P6 Forest", types := #[.land], subtypes := #[.forest] }
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent afterDraw bear p0 p0)
    landCda p0 p0) forest p0 p0) forest p0 p0) forest p0 p0
  let bearId := (namedPerm g0 bear.name).id
  -- Put two +1/+1 counters on Bear -> Bear power = 4; Land Avatar power = 3 -> total = 7.
  let g1 := g0.record (GameEvent.rules g0.turnNumber
    (.permanent (.counters (.object (g0.snapshot (g0.object! bearId))) .plusOnePlusOne (.put 2) none))
    (.gameRule .staticAbility))
  let (g2, hydraObj) := g1.allocObject powerHydra p0 (.hand p0)
  let etb := g2.applyEtbReplacements { hydraObj with controller := some p0 }
  -- Combat-rule condition checking evaluated power >= 4 on another creature:
  let stalker := mkCreature "P6 Ferocious Stalker" #[.rogue] (p := 1) (t := 1)
    (statics := #[
      .ruleModifying
        (some (.exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .stat .power .ge (.const 4)]))))
        (.combat (.cantBeBlocked .self))
    ])
  let gSt0 := addPermanent (addPermanent afterDraw bear p0 p0) stalker p0 p0
  let stBearId := (namedPerm gSt0 bear.name).id
  let gSt1 := gSt0.record (GameEvent.rules gSt0.turnNumber
    (.permanent (.counters (.object (gSt0.snapshot (gSt0.object! stBearId))) .plusOnePlusOne (.put 2) none))
    (.gameRule .staticAbility))
  etb.entersWith.count .plusOnePlusOne == 7 &&
    !(gSt0.hasCantBeBlocked (namedPerm gSt0 stalker.name)) &&
    gSt1.hasCantBeBlocked (namedPerm gSt1 stalker.name)

-- Defending player predicates (`PlayerPred.isDefendingPlayer` and `PlayerExpr.defendingPlayer`).
#guard
  let defAnthem := mustParse
    "Defender's Anthem\n{2}{W}\nEnchantment\nCreatures the defending player controls get +1/+1."
  let defAvatar := mustParse
    "Defending Life Avatar\n{4}{B}\nCreature — Avatar\n*/2\nDefending Life Avatar's power is equal to the defending player's life total."
  let myBear := mkCreature "P6 Active Bear" #[.bear] (p := 2) (t := 2)
  let oppBear := mkCreature "P6 Defending Bear" #[.bear] (p := 2) (t := 2)
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent afterDraw defAnthem p0 p0)
    defAvatar p0 p0) myBear p0 p0) oppBear p1 p1
  -- Set defending player (p1) life to 17 while active player (p0) has 20.
  let g1 := g0.loseLife p1 3
  -- Active player's bear is 2/2, defending player's bear gets +1/+1 (3/3), avatar power = 17.
  g1.power (namedPerm g1 myBear.name) == 2 &&
    g1.power (namedPerm g1 oppBear.name) == 3 &&
    g1.power (namedPerm g1 defAvatar.name) == 17

-- Exhaustive `ObjectPred` atoms: `.statParity` (with counter-aware Layer 7c `predReadsPT`),
-- `.attackedThisTurn`, and `.combatRole` (`attackingAlone`/`attackingPlayer`/`blockingObject`).
#guard
  let evenPump : CardDef := {
    name := "P6 Even Power Anthem"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you, .statParity .power .even]))
        (.modifyPT (.const 2) (.const 0))
    ]
  }
  let bear := mkCreature "P6 Parity Bear" #[.bear] (p := 2) (t := 2)
  let gPar0 := addPermanent (addPermanent afterDraw evenPump p0 p0) bear p0 p0
  let parBearId := (namedPerm gPar0 bear.name).id
  -- 2/2 Bear has even power (2) -> gets +2/+0 -> 4/2.
  -- With a +1/+1 counter, pre-static power is 3 (odd!) -> loses +2/+0 -> 3/3!
  let gPar1 := gPar0.record (GameEvent.rules gPar0.turnNumber
    (.permanent (.counters (.object (gPar0.snapshot (gPar0.object! parBearId))) .plusOnePlusOne (.put 1) none))
    (.gameRule .staticAbility))
  let atkBuff : CardDef := {
    name := "P6 Attack Tracker"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you, .history .attackedThisTurn]))
        (.modifyPT (.const 1) (.const 0)),
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you, .combatRole .attackingAlone]))
        (.modifyPT (.const 2) (.const 0)),
      .continuous none (.onBattlefield (.all #[.hasType .creature, .combatRole (.attackingPlayer .defendingPlayer)]))
        (.modifyPT (.const 1) (.const 0))
    ]
  }
  let bear2 := mkCreature "P6 Second Attacker" #[.bear] (p := 2) (t := 2)
  let gAtk0 := addPermanent (addPermanent (addPermanent afterDraw atkBuff p0 p0) bear p0 p0) bear2 p0 p0
  let a1Id := (namedPerm gAtk0 bear.name).id
  let a2Id := (namedPerm gAtk0 bear2.name).id
  let a1Snap := gAtk0.snapshot (gAtk0.object! a1Id)
  let gAtk1 := { gAtk0.record (GameEvent.rules gAtk0.turnNumber
    (.combat (.attackersDeclared p0 #[(a1Snap, .player p1)])) testCause) with
    objects := gAtk0.objects.map fun (o : GameObject) =>
      if o.id == a1Id then { o with status := { o.status with attackingTarget := some (.player p1) } }
      else o }
  let gAtk2 : Game := { gAtk1 with
    objects := gAtk1.objects.map fun (o : GameObject) =>
      if o.id == a2Id then { o with status := { o.status with attackingTarget := some (.player p1) } }
      else o }
  let blkBuff : CardDef := {
    name := "P6 Blocker Tracker"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .combatRole (.blockingObject (.inZones .battlefield (.hasType .creature)))]))
        (.modifyPT (.const 3) (.const 0))
    ]
  }
  let oppBlk := mkCreature "P6 Opp Blocker" #[.soldier] (p := 1) (t := 3)
  let gBlk0 := addPermanent (addPermanent gAtk1 blkBuff p0 p0) oppBlk p1 p1
  let blkId := (namedPerm gBlk0 oppBlk.name).id
  let gBlk1 : Game := { gBlk0 with
    objects := gBlk0.objects.map fun (o : GameObject) =>
      if o.id == blkId then { o with status := { o.status with blocking := #[a1Id] } }
      else o }
  gPar0.power (gPar0.object! parBearId) == 4 &&
    gPar1.power (gPar1.object! parBearId) == 3 &&
    gAtk0.power (gAtk0.object! a1Id) == 2 &&
    gAtk1.power (gAtk1.object! a1Id) == 6 &&
    gAtk2.power (gAtk2.object! a1Id) == 4 &&
    gBlk0.power (gBlk0.object! blkId) == 1 &&
    gBlk1.power (gBlk1.object! blkId) == 4

-- Exhaustive `ObjectPred` atoms: `.shares`, `.wasCast`/`.castFrom`, general `.attachedTo`,
-- and `.hasColor .commanderIdentity`.
#guard
  let bear := mkCreature "P6 Parity Bear" #[.bear] (p := 2) (t := 2)
  let tribalElf := mkCreature "P6 Tribal Elf" #[.elf] (p := 1) (t := 1)
    (statics := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you, .otherThan .this, .shares .creatureType .this]))
        (.modifyPT (.const 1) (.const 1))
    ])
  let peerElf := mkCreature "P6 Peer Elf" #[.elf] (p := 2) (t := 2)
  let gTri := addPermanent (addPermanent (addPermanent afterDraw tribalElf p0 p0) peerElf p0 p0) bear p0 p0
  let castExileAnthem : CardDef := {
    name := "P6 Exile Cast Anthem"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you, .wasCast, .castFrom .exile]))
        (.modifyPT (.const 2) (.const 2))
    ]
  }
  let gEx0 := addPermanent (addPermanent afterDraw castExileAnthem p0 p0) bear p0 p0
  let exBear := namedPerm gEx0 bear.name
  let exSnap := gEx0.snapshot exBear
  let gEx1 := gEx0.record (GameEvent.rules gEx0.turnNumber
    (.cast (.spellCast exSnap p0 .exile)) testCause)
  let attCheck : CardDef := {
    name := "P6 Attached Aura Watcher"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous (some (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .aura),
          .attachedTo (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))]))))
        (.onBattlefield (.all #[.hasType .creature, .controlledBy .you]))
        (.modifyPT (.const 1) (.const 1))
    ]
  }
  let dummyAura : CardDef := { name := "P6 Dummy Aura", types := #[.enchantment], subtypes := #[.aura] }
  let gAtt0 := addPermanent (addPermanent afterDraw attCheck p0 p0) bear p0 p0
  let attBearId := (namedPerm gAtt0 bear.name).id
  let (gAtt1, _) := gAtt0.allocObject dummyAura p0 .battlefield (some p0) (attachedTo := some attBearId)
  let cmdAnthem : CardDef := {
    name := "P6 Identity Anthem"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you, .hasColor .commanderIdentity]))
        (.modifyPT (.const 2) (.const 0))
    ]
  }
  let redGob : CardDef := { name := "P6 Red Gob", manaCost := ManaCost.ofColor .red, types := #[.creature], subtypes := #[.goblin], power := some (.fixed 1), toughness := some (.fixed 1) }
  let blueFish : CardDef := { name := "P6 Blue Fish", manaCost := ManaCost.ofColor .blue, types := #[.creature], subtypes := #[.fish], power := some (.fixed 1), toughness := some (.fixed 1) }
  let gCmd0 := addPermanent (addPermanent (addPermanent afterDraw cmdAnthem p0 p0) redGob p0 p0) blueFish p0 p0
  let gCmd1 : Game := { gCmd0 with
    players := gCmd0.players.map fun (pl : Player) =>
      if pl.id == p0 then { pl with hasCommander := true, commanderColorIdentity := ColorSet.singleton .red } else pl }
  gTri.power (namedPerm gTri peerElf.name) == 3 &&
    gTri.power (namedPerm gTri bear.name) == 2 &&
    gEx0.power exBear == 2 &&
    gEx1.power (gEx1.object! exBear.id) == 4 &&
    gAtt0.power (gAtt0.object! attBearId) == 2 &&
    gAtt1.power (gAtt1.object! attBearId) == 3 &&
    gCmd1.power (namedPerm gCmd1 redGob.name) == 3 &&
    gCmd1.power (namedPerm gCmd1 blueFish.name) == 1

-- `.dealtDamageThisTurn` recipient filtering (opponent vs. creature vs. self) and
-- non-combat across-turns tracking (`thisTurnOnly = false`).
#guard
  let oppDmgBuff : CardDef := {
    name := "P6 Opp Combat Damage Anthem"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you,
          .history (.dealtDamageThisTurn true (some (.player .opponent)) true)]))
        (.modifyPT (.const 2) (.const 2))
    ]
  }
  let anyEverDmgBuff : CardDef := {
    name := "P6 Ever Dealt Damage Anthem"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none (.onBattlefield (.all #[.hasType .creature, .controlledBy .you,
          .history (.dealtDamageThisTurn false none false)]))
        (.modifyPT (.const 1) (.const 1))
    ]
  }
  let bear := mkCreature "P6 Damage Bear" #[.bear] (p := 2) (t := 2)
  let targetCreature := mkCreature "P6 Dummy Target" #[.wall] (p := 0) (t := 5)
  let g0 := addPermanent (addPermanent (addPermanent afterDraw oppDmgBuff p0 p0) bear p0 p0) targetCreature p1 p1
  let bearObj := namedPerm g0 bear.name
  let bearSnap := g0.snapshot bearObj
  let wallSnap := g0.snapshot (namedPerm g0 targetCreature.name)
  -- Combat damage dealt to a creature (not an opponent) -> must NOT match!
  let gToWall := g0.record (GameEvent.rules g0.turnNumber
    (.damage (.dealt #[{ source := bearSnap, recipient := .permanent wallSnap, amount := 2, combat := true }]))
    testCause)
  -- Combat damage dealt to yourself (not an opponent) -> must NOT match!
  let gToYou := g0.record (GameEvent.rules g0.turnNumber
    (.damage (.dealt #[{ source := bearSnap, recipient := .player p0, amount := 2, combat := true }]))
    testCause)
  -- Combat damage dealt to opponent p1 -> MUST match!
  let gToOpp := g0.record (GameEvent.rules g0.turnNumber
    (.damage (.dealt #[{ source := bearSnap, recipient := .player p1, amount := 2, combat := true }]))
    testCause)
  -- Non-combat damage dealt on turn 1 stays matched on turn 2 when `thisTurnOnly = false`:
  let gEver0 := addPermanent (addPermanent afterDraw anyEverDmgBuff p0 p0) bear p0 p0
  let everBear := namedPerm gEver0 bear.name
  let gEver1 := gEver0.record (GameEvent.rules gEver0.turnNumber
    (.damage (.dealt #[{ source := gEver0.snapshot everBear, recipient := .player p1, amount := 1, combat := false }]))
    testCause)
  let gEverT2 := gEver1.record (GameEvent.turnBegan (gEver1.turnNumber + 1) p1 false)
  gToWall.power (gToWall.object! bearObj.id) == 2 &&
    gToYou.power (gToYou.object! bearObj.id) == 2 &&
    gToOpp.power (gToOpp.object! bearObj.id) == 4 &&
    gEver0.power everBear == 2 &&
    gEverT2.power (gEverT2.object! everBear.id) == 3

end Mtg.Engine.Tests.StaticAbilitiesSuite
end

/-! ## Consolidated from `TriggeredAbilities.lean` -/

section
/-!
# Unified `TriggerPattern` & Pattern-Driven `matchTriggers` Runtime Tests

Comprehensive gameplay `#guard` regression suite for `TriggerPattern` and
pattern-driven trigger matching (see `docs/card-and-ability-model.md` and
`docs/game-evaluation.md`, anchored to the 6 November 2026 CR):
1. Pattern-driven `Core.matchTriggers` across zone changes, combat, damage/life,
   casts, counters, steps, player actions, and novel parsed triggered abilities.
2. Exact CR 603.10a–f look-back (`pre`) vs. non-look-back (`post`), including
   `.or .thisEnters .thisDies` (each disjunct independently consulting `pre` or
   `post`, single-event deduplication per CR 603.2c) and CR 603.2e `becomesTapped`.
3. CR 603.4 `interveningIf?` (checked on trigger AND rechecked on resolution) vs.
   CR 603.2 `.whenCond` (checked on trigger ONLY, not rechecked on resolution).
4. CR 605.1b triggered mana ability classification (`TriggeredAbility.isManaAbility`).
5. CR 700.1 `BatchGrouping` (`perOccurrence`, `oncePerBatch`, `perPlayerInBatch`,
   `perSourceInBatch`).
6. CR 715.2b/d/4 & 704.5s dynamic Layer-6 Saga chapter grants and removals
   updating `Game.finalChapterNumber`, `addLoreAfterDrawStep`, chapter triggers,
   and SBA sacrifice.
7. Two distinct modal triggers on one card with independent `ModalSpec` modes.
8. Path of Ancestry via `triggeredAbilities` (`isManaSpentCastCommanderTypeScry`):
   live, LKI departed, phased-out (CR 702.26d), Layer-6 ability removal, and copy.
9. `CardDef.modellingError?` trigger validation (empty `activeZones`, no-op
   resolutions, empty or unmodelled modal `modes`).
-/

namespace Mtg.Engine.Tests.TriggeredAbilitiesSuite

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

private def testCause : EventCause := .oneShotEffect none none

private def mustParse (raw : String) : CardDef :=
  match parseOracleCard raw with
  | .ok c => c
  | .error e => panic! s!"parseOracleCard failed: {e}"

private def namedPerm (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing permanent {name}"

private def mkCreature (name : String) (subs : Array CardSubtype := #[])
    (mana : ManaCost := ManaCost.ofGeneric 2) (p t : Int := 2)
    (triggers : Array TriggeredAbility := #[])
    (statics : Array StaticAbility := #[])
    (kws : Array KeywordAbility := #[]) : CardDef :=
  { name := name
    manaCost := mana
    types := #[.creature]
    subtypes := subs
    power := some (.fixed p)
    toughness := some (.fixed t)
    triggeredAbilities := triggers
    staticAbilities := statics
    keywords := kws }

private def mkEnchantment (name : String) (triggers : Array TriggeredAbility) : CardDef :=
  { name := name
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    triggeredAbilities := triggers }

private def quietGame (g : Game) : Game :=
  g.change (.waitingTriggers #[])

private def lifeOf (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def addToZone (g : Game) (card : CardDef) (owner : PlayerId) (z : Zone)
    (ctrl : Option PlayerId := some owner) (status : Status := {}) : Game × GameObject :=
  g.allocObject card owner z ctrl status

/-! ### 1. Pattern-Driven `Core.matchTriggers` Across Event Families & Novel Parsed Triggers -/

-- Novel triggered abilities parsed via `parseOracleCard` / `AbilityGrammar`
-- execute end-to-end in `Game`:
-- (a) "Whenever a Wizard creature you control becomes tapped, you gain 2 life."
-- (b) "Whenever a spell you control is countered, draw a card." (CR 603.10e)
#guard
  let tapWatcher := mustParse
    "Tap Scribe\n{1}{U}\nEnchantment\nWhenever a Wizard creature you control becomes tapped, you gain 2 life."
  let counterWatcher := mustParse
    "Arcane Rebuke\n{2}{U}\nEnchantment\nWhenever a spell you control is countered, draw a card."
  let wizard := mkCreature "Test Wizard" #[.wizard]
  let g0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw tapWatcher p0 p0) counterWatcher p0 p0) wizard p0 p0)
  let wizObj := namedPerm g0 "Test Wizard"
  let gTapped := g0.becomeTapped wizObj (cause := some testCause)
  let tapMatched :=
    gTapped.waitingTriggers.size == 1 &&
    gTapped.waitingTriggers[0]!.source.name == "Tap Scribe"
  let gTapRes := (gTapped.receivePriority p0).resolveTop
  let tapGainedLife := lifeOf gTapRes p0 == lifeOf g0 p0 + 2
  -- Countered spell trigger (CR 603.10e):
  let (gSp0, spObj) := addToZone g0 { name := "Test Bolt", types := #[.instant], manaCost := ManaCost.ofColor .red } p0 .stack (some p0)
  let gSp1 := gSp0.putStackEntry p0 spObj.id
  let (gCountered, _) := gSp1.move spObj.id (.graveyard p0) none (verb := some .counter) (actor := some p1) (cause := some testCause)
  let counterMatched :=
    gCountered.waitingTriggers.size == 1 &&
    gCountered.waitingTriggers[0]!.source.name == "Arcane Rebuke"
  tapMatched && tapGainedLife && counterMatched

-- Player-action triggers: scry, surveil, proliferate, and CR 603.10f player loses the game.
#guard
  let actionsWatcher := mkEnchantment "Action Watcher" #[
    TriggeredAbility.ofPattern (.playerAction .you .scry) (Instruction.gainLifeFixed 1),
    TriggeredAbility.ofPattern (.playerAction .you .surveil) (Instruction.gainLifeFixed 2),
    TriggeredAbility.ofPattern (.playerAction .you .proliferate) (Instruction.gainLifeFixed 3),
    TriggeredAbility.ofPattern (.playerAction .opponent .losesGame) (Instruction.gainLifeFixed 4)
  ]
  let g0 := quietGame (addPermanent afterDraw actionsWatcher p0 p0)
  let gScry := g0.record (GameEvent.looked g0.turnNumber p0 1 (cause := some testCause))
  let gSurv := g0.record (GameEvent.looked g0.turnNumber p0 1 (surveil := true) (cause := some testCause))
  let gProl := g0.record (GameEvent.proliferated g0.turnNumber p0 (cause := some testCause))
  let gLose := g0.record (GameEvent.playerLost g0.turnNumber p1 .lifeZeroOrLess (cause := some testCause))
  gScry.waitingTriggers.any (·.pattern == .playerAction .you .scry) &&
    gSurv.waitingTriggers.any (·.pattern == .playerAction .you .surveil) &&
    gProl.waitingTriggers.any (·.pattern == .playerAction .you .proliferate) &&
    gLose.waitingTriggers.any (·.pattern == .playerAction .opponent .losesGame)

-- Combat triggers: blocks and becomes blocked.
#guard
  let combatWatcher := mkEnchantment "Combat Watcher" #[
    TriggeredAbility.mkTrigger (.blocks (.all #[.hasType .creature, .controlledBy .opponent])) (Effect.gainLife 1),
    TriggeredAbility.mkTrigger (.becomesBlocked (.all #[.hasType .creature, .controlledBy .you])) (Effect.gainLife 2)
  ]
  let atkDef := mkCreature "Attacker" #[.warrior]
  let blkDef := mkCreature "Blocker" #[.soldier]
  let g0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw combatWatcher p0 p0) atkDef p0 p0) blkDef p1 p1)
  let atkObj := namedPerm g0 "Attacker"
  let blkObj := namedPerm g0 "Blocker"
  let g1 := g0.markAttacking atkObj.id
  let gBlk := g1.withBatch (some testCause) fun g =>
    let g := g.record (GameEvent.blockersDeclared g.turnNumber p1 #[(g.snapshot blkObj, atkObj.id)] (cause := testCause))
    g.record (GameEvent.becameBlocked g.turnNumber (g.snapshot atkObj) #[blkObj.id] (cause := testCause))
  gBlk.waitingTriggers.size == 2 &&
    gBlk.waitingTriggers.any (·.pattern == .blocks (.all #[.hasType .creature, .controlledBy .opponent])) &&
    gBlk.waitingTriggers.any (·.pattern == .becomesBlocked (.all #[.hasType .creature, .controlledBy .you]))

/-! ### 2. Exact CR 603.10a–f Look-Back (`pre`) vs. Non-Look-Back (`post`) -/

-- `.or .thisEnters .thisDies` disjunction:
-- (a) Entering alone fires once (consulting `post`);
-- (b) Dying alone fires once (consulting `pre`);
-- (c) Entering AND dying in the SAME simultaneous batch fires TWICE (once via
--     `post` for entering, once via `pre` for dying);
-- (d) Casting an Equipment spell targeting your creature with
--     `youCastEquipmentOrTargetingCreatureYouControl` (`.or` where BOTH sides
--     match the SAME event) fires ONLY ONCE per CR 603.2c!
#guard
  let enterOrDiesAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.or .thisEnters .thisDies) (Effect.gainLife 1)
  let phoenix := mkCreature "Enter-Or-Dies Phoenix" #[.phoenix] (triggers := #[enterOrDiesAb])
  let (g0, hObj) := addToZone (quietGame afterDraw) phoenix p0 (.hand p0) (some p0)
  -- (a) Enter alone:
  let (gEnt, bfId) := g0.putOntoBattlefield hObj.id p0
  let enterOnceOk := gEnt.waitingTriggers.size == 1 && gEnt.waitingTriggers[0]!.pattern == .thisEnters
  -- (b) Die alone:
  let gDie := (quietGame gEnt).moveToOwnerGraveyard (gEnt.object! bfId) "dies" (verb := some .destroy) (cause := some testCause)
  let dieOnceOk := gDie.waitingTriggers.size == 1 && gDie.waitingTriggers[0]!.pattern == .thisDies
  -- (c) Enter AND die in the same batch:
  let gBoth := g0.withBatch (some testCause) fun g =>
    let (g, newId) := g.putOntoBattlefield hObj.id p0
    g.moveToOwnerGraveyard (g.object! newId) "dies immediately" (verb := some .destroy) (cause := some testCause)
  let bothTwiceOk :=
    gBoth.waitingTriggers.size == 2 &&
    gBoth.waitingTriggers.any (·.pattern == .thisEnters) &&
    gBoth.waitingTriggers.any (·.pattern == .thisDies)
  -- (d) Single event matching BOTH sides of `.or` fires only ONCE (CR 603.2c):
  let orWatcher := mkEnchantment "Equipment Or Target Watcher" #[
    TriggeredAbility.mkTrigger .youCastEquipmentOrTargetingCreatureYouControl (Effect.gainLife 1)
  ]
  let bear := mkCreature "Friendly Bear" #[.bear]
  let gOr0 := quietGame (addPermanent (addPermanent afterDraw orWatcher p0 p0) bear p0 p0)
  let bearObj := namedPerm gOr0 "Friendly Bear"
  let eqSpell : CardDef := {
    name := "Targeted Blade", manaCost := ManaCost.ofGeneric 1
    types := #[.artifact], subtypes := #[.equipment]
  }
  let (gOr1, spObj) := addToZone gOr0 eqSpell p0 .stack (some p0)
  let gOr2 := gOr1.putStackEntry p0 spObj.id
  let gOr3 := gOr2.setStackEntryTargets spObj.id #[Target.permanent bearObj.id]
  let gOrCast := (quietGame gOr3).record (GameEvent.spellCast gOr3.turnNumber p0 (gOr3.snapshot (gOr3.object! spObj.id)) (.hand p0) (cause := testCause))
  let orDedupOk := gOrCast.waitingTriggers.size == 1
  enterOnceOk && dieOnceOk && bothTwiceOk && orDedupOk

-- CR 603.10c (`becomesUnattached`) and CR 603.10d (`controlLost`) look back to `pre`:
-- even if the watcher leaves the battlefield in the same batch as the unattach/control-loss,
-- it still triggers via Pass A (`pre`).
#guard
  let unattachAb := TriggeredAbility.mkTrigger (.becomesUnattached (.hasSubtype (.literal .equipment))) (Effect.gainLife 1)
  let ctrlLostAb := TriggeredAbility.mkTrigger (.controlLost (.hasType .creature) .you) (Effect.gainLife 2)
  let watcher := mkEnchantment "Lookback Watcher" #[unattachAb, ctrlLostAb]
  let host := mkCreature "Host Bear" #[.bear]
  let blade : CardDef := { name := "Test Blade", manaCost := ManaCost.ofGeneric 1, types := #[.artifact], subtypes := #[.equipment] }
  let g0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw watcher p0 p0) host p0 p0) blade p0 p0)
  let wObj := namedPerm g0 "Lookback Watcher"
  let hObj := namedPerm g0 "Host Bear"
  let bObj := namedPerm g0 "Test Blade"
  let gAtt := quietGame (g0.attachSourceTo bObj hObj (cause := some testCause))
  let gBatch := gAtt.withBatch (some testCause) fun g =>
    let g := g.record (GameEvent.unattached g.turnNumber (g.snapshot (g.object! bObj.id)) hObj.id (cause := testCause))
    let g := g.createEffect (.layered (.objects #[hObj.id]) (.control p1) .indefinite) (cause := some testCause)
    g.moveToOwnerGraveyard (g.object! wObj.id) "watcher destroyed" (verb := some .destroy) (cause := some testCause)
  gBatch.waitingTriggers.size == 2 &&
    gBatch.waitingTriggers.any (·.ability == unattachAb) &&
    gBatch.waitingTriggers.any (·.ability == ctrlLostAb)

-- CR 603.2e (`becomesTapped`) is NOT a look-back trigger and evaluates `post`:
-- if a creature becomes tapped AND leaves the battlefield in the same batch,
-- its `thisBecomesTapped` trigger is absent on `post` and does NOT trigger.
#guard
  let tapAb := TriggeredAbility.mkTrigger .thisBecomesTapped (Effect.gainLife 1)
  let tapper := mkCreature "Ephemeral Tapper" #[.elf] (triggers := #[tapAb])
  let g0 := quietGame (addPermanent afterDraw tapper p0 p0)
  let tObj := namedPerm g0 "Ephemeral Tapper"
  -- Control check: tapping alone DOES trigger on `post`.
  let gTapOnly := g0.becomeTapped tObj (cause := some testCause)
  -- Tapping + leaving in the same batch: absent on `post`, so does NOT trigger.
  let gTapAndLeave := g0.withBatch (some testCause) fun g =>
    let g := g.becomeTapped (g.object! tObj.id) (cause := some testCause)
    g.moveToOwnerGraveyard (g.object! tObj.id) "destroyed in same batch" (verb := some .destroy) (cause := some testCause)
  gTapOnly.waitingTriggers.size == 1 && gTapAndLeave.waitingTriggers.isEmpty

/-! ### 3. CR 603.4 `interveningIf?` vs. CR 603.2 `.whenCond` -/

-- Compare two upkeep triggers with the SAME condition (`condYouAreMonarch`):
-- (a) `interveningIf?`: doesn't trigger when not monarch; triggers when monarch,
--     and if you lose the monarchy before resolution it DOES NOTHING on resolution!
-- (b) `.whenCond`: doesn't trigger when not monarch; triggers when monarch,
--     and even if you lose the monarchy before resolution it STILL RESOLVES!
#guard
  let setMonarch (g : Game) (who : PlayerId) (prev : Option PlayerId := none) : Game :=
    g.record (GameEvent.becameMonarch g.turnNumber who prev)
  let ifAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .stepYourUpkeep
      (Instruction.gainLifeFixed 3) (interveningIf? := some TriggeredAbility.condYouAreMonarch)
  let whenCondAb : TriggeredAbility :=
    TriggeredAbility.ofPattern (.whenCond .stepYourUpkeep TriggeredAbility.condYouAreMonarch)
      (Instruction.gainLifeFixed 5)
  let ifCard := mkEnchantment "Intervening-If Crown" #[ifAb]
  let wcCard := mkEnchantment "WhenCond Crown" #[whenCondAb]
  let g0 := quietGame (addPermanent (addPermanent afterDraw ifCard p0 p0) wcCard p0 p0)
  -- Neither triggers when not the monarch:
  let gNoMonarch := g0.record (GameEvent.stepped g0.turnNumber .upkeep p0)
  let neitherWhenFalse := gNoMonarch.waitingTriggers.isEmpty
  -- Both trigger when `p0` is the monarch:
  let gMonIf := setMonarch (quietGame (addPermanent afterDraw ifCard p0 p0)) p0
  let gMonIfStack := (gMonIf.record (GameEvent.stepped gMonIf.turnNumber .upkeep p0)).receivePriority p0
  -- Lose monarchy before resolution -> intervening-if fizzles!
  let gMonIfLost := (setMonarch gMonIfStack p1 (some p0)).resolveTop
  -- Keep monarchy -> intervening-if resolves!
  let gMonIfKept := gMonIfStack.resolveTop
  let gMonWc := setMonarch (quietGame (addPermanent afterDraw wcCard p0 p0)) p0
  let gMonWcStack := (gMonWc.record (GameEvent.stepped gMonWc.turnNumber .upkeep p0)).receivePriority p0
  -- Lose monarchy before resolution -> `.whenCond` STILL resolves!
  let gMonWcLost := (setMonarch gMonWcStack p1 (some p0)).resolveTop
  neitherWhenFalse &&
    gMonIfStack.stack.size == 1 &&
    lifeOf gMonIfLost p0 == lifeOf gMonIf p0 &&
    lifeOf gMonIfKept p0 == lifeOf gMonIf p0 + 3 &&
    gMonWcStack.stack.size == 1 &&
    lifeOf gMonWcLost p0 == lifeOf gMonWc p0 + 5

/-! ### 4. CR 605.1b Triggered Mana Ability Classification -/

#guard
  let onManaAddMana : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.activateAbility .any .anyObject .manaAbility)
      { body := Instruction.addSimpleMana #[.colored .green] }
  let onManaAddedPool : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.playerAction .you .manaAdded)
      { body := Instruction.addSimpleMana #[.colored .red] }
  -- CR 605.1b has NO library-movement exclusion (unlike CR 605.1a):
  let onManaAddAndDraw : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.playerAction .you .manaAdded)
      { body := .seq #[Instruction.addSimpleMana #[.colored .blue], Instruction.drawFixed 1] }
  -- Fails criterion 1 (requires target):
  let targetedManaTrigger : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.playerAction .you .manaAdded)
      { targets := .creature, body := Instruction.addSimpleMana #[.colored .green] }
  -- Fails criterion 2 (does not trigger from mana ability or mana added):
  let etbAddMana : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters
      { body := Instruction.addSimpleMana #[.colored .green] }
  -- Fails criterion 3 (cannot add mana):
  let onManaGainLife : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.playerAction .you .manaAdded) (Effect.gainLife 1)
  -- Modal where one mode targets fails criterion 1:
  let modalTargetedMana : TriggeredAbility :=
    TriggeredAbility.mkModal (.playerAction .you .manaAdded) #[
      { body := Instruction.addSimpleMana #[.colored .green] },
      { targets := .creature, body := Instruction.tap (.target 0) }
    ]
  -- Modal where no mode targets and at least one adds mana succeeds:
  let modalUntargetedMana : TriggeredAbility :=
    TriggeredAbility.mkModal (.playerAction .you .manaAdded) #[
      { body := Instruction.addSimpleMana #[.colored .green] },
      Effect.gainLife 1
    ]
  onManaAddMana.isManaAbility &&
    onManaAddedPool.isManaAbility &&
    onManaAddAndDraw.isManaAbility &&
    !targetedManaTrigger.isManaAbility &&
    !etbAddMana.isManaAbility &&
    !onManaGainLife.isManaAbility &&
    !modalTargetedMana.isManaAbility &&
    modalUntargetedMana.isManaAbility

/-! ### 5. CR 700.1 `BatchGrouping` Semantics -/

-- `perOccurrence` vs. `oncePerBatch` on simultaneous vs. sequential deaths;
-- `perPlayerInBatch` on multi-player multi-card discard;
-- `perSourceInBatch` on multi-source multi-packet damage (summing damage per source).
#guard
  let perOccAb := TriggeredAbility.mkTrigger .otherCreaturesDie (Effect.gainLife 1) (grouping := .perOccurrence)
  let onceBatchAb := TriggeredAbility.mkTrigger .otherCreaturesDie (Effect.gainLife 2) (grouping := .oncePerBatch)
  let perPlayerAb := TriggeredAbility.mkTrigger (.discard .any) (Effect.gainLife 3) (grouping := .perPlayerInBatch)
  let perSourceAb := TriggeredAbility.mkTrigger
    (.damageDealt (.hasType .creature) (.player .any))
    (Effect.gainLife 4) (grouping := .perSourceInBatch)
  let watcher := mkEnchantment "Grouping Watcher" #[perOccAb, onceBatchAb, perPlayerAb, perSourceAb]
  let cA := mkCreature "Creature A" #[.bear]
  let cB := mkCreature "Creature B" #[.wolf]
  let g0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw watcher p0 p0) cA p0 p0) cB p0 p0)
  let idA := (namedPerm g0 "Creature A").id
  let idB := (namedPerm g0 "Creature B").id
  -- Simultaneous death: perOccurrence = 2, oncePerBatch = 1
  let gSimDie := g0.withBatch (some testCause) fun g =>
    let g := g.moveToOwnerGraveyard (g.object! idA) "A dies" (verb := some .destroy) (cause := some testCause)
    g.moveToOwnerGraveyard (g.object! idB) "B dies" (verb := some .destroy) (cause := some testCause)
  let dieGroupingOk :=
    (gSimDie.waitingTriggers.filter (·.ability == perOccAb)).size == 2 &&
    (gSimDie.waitingTriggers.filter (·.ability == onceBatchAb)).size == 1
  -- Multi-player multi-card discard in one batch: 2 cards from p0 + 2 cards from p1 -> 2 triggers (1 per player)
  let gDisc := g0.withBatch (some testCause) fun g =>
    let h0 := (g.player p0).hand
    let h1 := (g.player p1).hand
    let g := if h0.size >= 2 then
        let (g, _) := g.move h0[0]! (.graveyard p0) none (verb := some .discard) (actor := some p0) (cause := some testCause)
        (g.move h0[1]! (.graveyard p0) none (verb := some .discard) (actor := some p0) (cause := some testCause)).1
      else g
    if h1.size >= 2 then
      let (g, _) := g.move h1[0]! (.graveyard p1) none (verb := some .discard) (actor := some p1) (cause := some testCause)
      (g.move h1[1]! (.graveyard p1) none (verb := some .discard) (actor := some p1) (cause := some testCause)).1
    else g
  let discGroupingOk :=
    (gDisc.waitingTriggers.filter (·.ability == perPlayerAb)).size == 2
  -- Multi-source multi-packet damage in one batch: cA deals 1+2, cB deals 3+4 -> 2 triggers with summed damage 3 and 7
  let gDmg := g0.withBatch (some testCause) fun g =>
    let snapA := g.snapshotDamageSource (g.object! idA)
    let snapB := g.snapshotDamageSource (g.object! idB)
    let g := g.record (GameEvent.damagedPlayer g.turnNumber snapA p1 1 false (cause := testCause))
    let g := g.record (GameEvent.damagedPlayer g.turnNumber snapA p1 2 false (cause := testCause))
    let g := g.record (GameEvent.damagedPlayer g.turnNumber snapB p1 3 false (cause := testCause))
    g.record (GameEvent.damagedPlayer g.turnNumber snapB p1 4 false (cause := testCause))
  let dmgTrigs := gDmg.waitingTriggers.filter (·.ability == perSourceAb)
  let dmgGroupingOk :=
    dmgTrigs.size == 2 &&
    dmgTrigs.any (fun wt => wt.causeId == some idA && wt.lastKnownPower == some 3) &&
    dmgTrigs.any (fun wt => wt.causeId == some idB && wt.lastKnownPower == some 7)
  dieGroupingOk && discGroupingOk && dmgGroupingOk

/-! ### 6. CR 715.2b/d/4 & 704.5s Dynamic Layer-6 Saga chapters -/

-- Granting a Chapter III ability in Layer 6 dynamically raises `Game.finalChapterNumber`
-- from 2 → 3, prevents CR 704.5s SBA sacrifice at 2 lore counters, allows
-- `addLoreAfterDrawStep` to add the 3rd lore counter, fires Chapter III when crossing 2 → 3,
-- and sacrifices on SBA once lore ≥ 3 and no chapter ability is on the stack.
-- Removing all abilities in Layer 6 drops `Game.finalChapterNumber` to 0 and halts
-- both `addLoreAfterDrawStep` and CR 704.5s sacrifice.
#guard
  let twoChSaga : CardDef := {
    name := "Dynamic Tale"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    subtypes := #[.saga]
    triggeredAbilities := #[
      TriggeredAbility.sagaChapter 1 (Effect.gainLife 1),
      TriggeredAbility.sagaChapter 2 (Effect.gainLife 2)
    ]
  }
  let g0 := quietGame (addPermanent afterDraw twoChSaga p0 p0)
  let sagaId := (namedPerm g0 "Dynamic Tale").id
  let baseFinalOk := g0.finalChapterNumber (g0.object! sagaId) == 2
  -- Put 2 lore counters (without chapter on stack): normally sacrificed by 704.5s.
  let gAt2 := quietGame (g0.recordPutCounters sagaId .lore 2 (byPlayer := some p0) (cause := some testCause))
  let sacAt2Ok := !(gAt2.checkSBA).battlefield.any (·.id == sagaId)
  -- Grant Chapter III in Layer 6 BEFORE checking SBA:
  let ch3Ab := TriggeredAbility.sagaChapter 3 (Effect.gainLife 5)
  let gGranted := gAt2.createEffect (.grantedTriggered sagaId ch3Ab false) (cause := some testCause)
  let grantedFinalOk := gGranted.finalChapterNumber (gGranted.object! sagaId) == 3
  -- Survives SBA at 2 lore counters because finalChapterNumber is now 3!
  let gSurvivesAt2 := gGranted.checkSBA
  let survivesAt2Ok := gSurvivesAt2.battlefield.any (·.id == sagaId)
  -- `addLoreAfterDrawStep` advances 2 → 3 and queues Chapter III!
  let gStep3 := gSurvivesAt2.addLoreAfterDrawStep
  let chapter3TriggeredOk :=
    (gStep3.object! sagaId).status.lore == 3 &&
    gStep3.waitingTriggers.any (fun wt => wt.source.id == sagaId && wt.ability.chapterNumbers? == some #[3])
  -- Once Chapter III resolves and leaves the stack, SBA 704.5s sacrifices the Saga:
  let gAfterCh3 := ((gStep3.receivePriority p0).resolveTop).checkSBA
  let sacAfterCh3Ok :=
    lifeOf gAfterCh3 p0 == lifeOf g0 p0 + 5 &&
    !gAfterCh3.battlefield.any (·.id == sagaId)
  -- Layer-6 ability removal sets `finalChapterNumber == 0`, preventing lore addition and SBA sac:
  let gHum := gAt2.createEffect (.losesAbilitiesUntilEot sagaId) (cause := some testCause)
  let humFinalOk :=
    gHum.finalChapterNumber (gHum.object! sagaId) == 0 &&
    (gHum.checkSBA).battlefield.any (·.id == sagaId) &&
    ((gHum.addLoreAfterDrawStep).object! sagaId).status.lore == 2
  baseFinalOk && sacAt2Ok && grantedFinalOk && survivesAt2Ok &&
    chapter3TriggeredOk && sacAfterCh3Ok && humFinalOk

/-! ### 7. Two Distinct Modal Triggers on One Card (`Instruction.chooseModes`) -/

-- A single card with an enters modal trigger (`[gain 3 life, draw 1]`) and a dies
-- modal trigger (`[gain 5 life, scry 2]`) preserves independent modes for each.
#guard
  let etbModal : TriggeredAbility :=
    TriggeredAbility.mkModal .thisEnters #[
      { body := Instruction.gainLifeFixed 3 },
      { body := Instruction.drawFixed 1 }
    ]
  let diesModal : TriggeredAbility :=
    TriggeredAbility.mkModal .thisDies #[
      { body := Instruction.gainLifeFixed 5 },
      { body := Instruction.scryFixed 2 }
    ]
  let dualModalCard := mkCreature "Dual Modal Oracle" #[.sphinx] (triggers := #[etbModal, diesModal])
  let (g0, hObj) := addToZone (quietGame afterDraw) dualModalCard p0 (.hand p0) (some p0)
  let (gEnt, bfId) := g0.putOntoBattlefield hObj.id p0
  let gEntPrompt := gEnt.receivePriority p0
  let etbModesSeen :=
    match gEntPrompt.stack.back? with
    | some se => gEntPrompt.triggerModesOf (gEntPrompt.object! se.objectId)
    | none => #[]
  let gEntDone := (mustApply gEntPrompt p0 (.chooseMode 0)).resolveTop
  let etbOk :=
    etbModesSeen == etbModal.modeEffects &&
    lifeOf gEntDone p0 == lifeOf g0 p0 + 3
  -- Now destroy it; dies modal trigger must offer `diesModal.modeEffects` (gain 5 life / scry 2)!
  let gDied := (quietGame gEntDone).moveToOwnerGraveyard (gEntDone.object! bfId) "dies" (verb := some .destroy) (cause := some testCause)
  let gDiePrompt := gDied.receivePriority p0
  let dieModesSeen :=
    match gDiePrompt.stack.back? with
    | some se => gDiePrompt.triggerModesOf (gDiePrompt.object! se.objectId)
    | none => #[]
  let gDieDone := (mustApply gDiePrompt p0 (.chooseMode 0)).resolveTop
  let dieOk :=
    dieModesSeen == diesModal.modeEffects &&
    lifeOf gDieDone p0 == lifeOf gEntDone p0 + 5
  etbOk && dieOk

/-! ### 8. Path of Ancestry via `triggeredAbilities` (`isManaSpentCastCommanderTypeScry`) -/

-- Tests live, LKI departed, phased-out (CR 702.26d), Layer-6 ability removal,
-- and copied Path of Ancestry.
#guard
  let cmdrDef : CardDef := {
    name := "Elf Commander", manaCost := ManaCost.ofColor .green
    supertypes := #[.legendary], types := #[.creature], subtypes := #[.elf, .noble]
    power := some (.fixed 2), toughness := some (.fixed 2)
  }
  let elfSpell := mkCreature "Llanowar Test" #[.elf] (mana := ManaCost.ofGeneric 1)
  let ancestryLand : CardDef := {
    name := "Test Path of Ancestry"
    types := #[.land]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])]
  }
  let blankLand : CardDef := {
    name := "Blank Land", types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])]
  }
  let baseGame : Game :=
    match Start.start {
      seats := #[
        { name := "P0", deck := Array.replicate 60 forest, commanders := #[cmdrDef] },
        { name := "P1", deck := Array.replicate 60 mountain }
      ]
      format := .constructed
      seed := 1
      startingPlayer := some 0
    } with
    | .ok g => passBoth (keepOpeningHands g 8)
    | .error e => panic! e
  let setupBase : Game × ObjectId × ObjectId :=
    let g := addPermanent baseGame ancestryLand p0 p0
    let landId := (namedPerm g "Test Path of Ancestry").id
    let (g, spObj) := addToZone g elfSpell p0 (.hand p0) (some p0)
    (g, landId, spObj.id)
  let (gBase, landId, spId) := setupBase
  let didScry (g : Game) : Bool :=
    (g.stack.back?.any fun se => g.ancestryManaSpentOn se.objectId) &&
      match g.pending with
      | .scry p' 1 _ => p' == p0
      | _ => false
  -- Helper: produce 1 mana from `srcId`, optionally mutate `g`, then cast & pay `spId`.
  let castWithManaFrom (g : Game) (srcId : ObjectId) (beforeCast : Game → Game := id) : Game :=
    let g := g.addMana p0 .colorless 1 (source := some srcId)
    let g := beforeCast g
    let g := mustApply g p0 (.cast spId)
    mustApply g p0 .pay
  -- (a) Live Path of Ancestry triggers scry 1:
  let gLive := castWithManaFrom gBase landId
  let liveOk := didScry gLive
  -- (b) Departed before spell cast (LKI) still triggers scry 1:
  let gLki := castWithManaFrom gBase landId fun g =>
    (g.move landId (.graveyard p0) none (cause := some testCause)).1
  let lkiOk := didScry gLki
  -- (c) Phased out before spell cast (CR 702.26d) still triggers scry 1:
  let gPhased := castWithManaFrom gBase landId fun g =>
    g.phaseOut (g.object! landId) (cause := some testCause)
  let phasedOk := didScry gPhased
  -- (d) Layer-6 ability removal suppresses Path of Ancestry scry trigger:
  let gLostAb := castWithManaFrom
    (gBase.createEffect (.losesAbilitiesUntilEot landId) (cause := some testCause))
    landId
  let lostAbOk :=
    !(gLostAb.stack.back?.any fun se => gLostAb.ancestryManaSpentOn se.objectId) &&
    gLostAb.pending == .none
  -- (e) Layer-1 copy of Path of Ancestry onto `blankLand` inherits the trigger:
  let gCopy0 := addPermanent gBase blankLand p0 p0
  let blankId := (namedPerm gCopy0 "Blank Land").id
  let gCopy1 := gCopy0.createEffect
    (.layered (.objects #[blankId]) (.copy ancestryLand) .untilEndOfTurn) (cause := some testCause)
  let gCopied := castWithManaFrom gCopy1 blankId
  let copyOk := didScry gCopied
  liveOk && lkiOk && phasedOk && lostAbOk && copyOk

/-! ### 9. `CardDef.modellingError?` Trigger Validation -/

#guard
  let emptyZonesCard := mkEnchantment "Empty Zones" #[
    { TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1) with activeZones := #[] }
  ]
  let noopTriggerCard := mkEnchantment "Noop Trigger" #[
    TriggeredAbility.mkTrigger .thisEnters { body := .noop }
  ]
  let emptyModesCard := mkEnchantment "Empty Modes" #[
    TriggeredAbility.mkModal .thisEnters #[]
  ]
  let badModeCard := mkEnchantment "Bad Mode" #[
    TriggeredAbility.mkModal .thisEnters #[Effect.gainLife 1, { body := .noop }]
  ]
  let validCard := mkEnchantment "Valid Trigger" #[
    TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1),
    TriggeredAbility.mkModal .thisDies #[Effect.gainLife 2, Effect.scry 1],
    TriggeredAbility.onManaSpentCastCommanderTypeScry
  ]
  let validSaga : CardDef := {
    name := "Valid Saga", types := #[.enchantment], subtypes := #[.saga]
    triggeredAbilities := #[
      TriggeredAbility.sagaChapter 1 (Effect.gainLife 1),
      TriggeredAbility.sagaChapters #[2, 3] (Effect.scry 2)
    ]
  }
  emptyZonesCard.modellingError?.isSome &&
    noopTriggerCard.modellingError?.isSome &&
    emptyModesCard.modellingError?.isSome &&
    badModeCard.modellingError?.isSome &&
    validCard.modellingError?.isNone &&
    validSaga.modellingError?.isNone

/-! ### 10. Distributed `.whenCond` over `.or`, Cross-Pass `BatchGrouping`, Self-Countered Stack Triggers, `.controlLost` Dedup, & `matchesTriggerPattern` Constraints -/

-- (a) `.whenCond (.or .thisEnters .thisAttacks) cond` parsed from Oracle triggers on
-- both enters and attacks when `cond` holds, and does not trigger when `cond` fails;
-- mixed-lookback `.whenCond (.or .thisEnters .thisDies) cond` evaluates `cond` on `pre`
-- for the dies disjunct even if the Wizard dies in the same batch.
#guard
  let raider := mustParse
    "Arcane Raider\n{2}{U}\nCreature — Human\n2/2\nWhenever this creature enters or attacks while you control a Wizard, draw a card."
  let wizard := mkCreature "Partner Wizard" #[.wizard]
  -- Enters WITHOUT a Wizard: 0 triggers.
  let (g0, hNoWiz) := addToZone (quietGame afterDraw) raider p0 (.hand p0) (some p0)
  let (gNoWiz, _) := g0.putOntoBattlefield hNoWiz.id p0
  let noWizOk := gNoWiz.waitingTriggers.isEmpty
  -- Enters WITH a Wizard: 1 trigger.
  let gWiz0 := addPermanent (quietGame afterDraw) wizard p0 p0
  let (gWiz1, hWithWiz) := addToZone gWiz0 raider p0 (.hand p0) (some p0)
  let (gEntWiz, raiderBfId) := gWiz1.putOntoBattlefield hWithWiz.id p0
  let entWizOk := gEntWiz.waitingTriggers.size == 1
  -- Attacks WITH a Wizard: 1 trigger.
  let preAtk := quietGame gEntWiz
  let atkSnap := preAtk.snapshot (preAtk.object! raiderBfId)
  let gAtk := preAtk.record (GameEvent.attackersDeclared preAtk.turnNumber p0 #[(atkSnap, .player p1)])
  let atkWizOk := gAtk.waitingTriggers.size == 1 && gAtk.waitingTriggers[0]!.source.name == "Arcane Raider"
  -- Mixed-lookback `.whenCond (.or .thisEnters .thisDies) (youControlWizard)`:
  -- Both the creature and the Wizard die in the same batch -> dies branch consults `pre`!
  let wizCond : Condition := .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .wizard), .controlledBy .you]))
  let mixedCard := mkCreature "Mixed Raider" #[.human] (triggers := #[
    TriggeredAbility.mkTrigger (.whenCond (.or .thisEnters .thisDies) wizCond) (Effect.gainLife 1)
  ])
  let gMix0 := quietGame (addPermanent (addPermanent afterDraw wizard p0 p0) mixedCard p0 p0)
  let mixObj := namedPerm gMix0 "Mixed Raider"
  let wizObj := namedPerm gMix0 "Partner Wizard"
  let gMixBatch := gMix0.withBatch (some testCause) fun g =>
    let g := g.moveToOwnerGraveyard (g.object! mixObj.id) "dies" (verb := some .destroy) (cause := some testCause)
    g.moveToOwnerGraveyard (g.object! wizObj.id) "dies" (verb := some .destroy) (cause := some testCause)
  let mixedLookBackOk :=
    gMixBatch.waitingTriggers.size == 1 &&
    gMixBatch.waitingTriggers[0]!.source.name == "Mixed Raider"
  noWizOk && entWizOk && atkWizOk && mixedLookBackOk

-- (b) Mixed-lookback `.or` with `oncePerBatch`, `perPlayerInBatch`, and `perSourceInBatch`
-- shares batch-grouping dedup across Pass A (`pre`) and Pass B (`post`).
#guard
  let onceWatcher := mustParse
    "Cycle Watcher\n{2}{G}\nEnchantment\nWhenever one or more creatures enter or die, you gain 1 life."
  let bearA := mkCreature "Dying Bear" #[.bear]
  let bearB := mkCreature "Entering Bear" #[.bear]
  let g0 := quietGame (addPermanent (addPermanent afterDraw onceWatcher p0 p0) bearA p0 p0)
  let (g1, handB) := addToZone g0 bearB p0 (.hand p0) (some p0)
  let bearAObj := namedPerm g1 "Dying Bear"
  let gOnce := g1.withBatch (some testCause) fun g =>
    let g := g.moveToOwnerGraveyard (g.object! bearAObj.id) "dies" (verb := some .destroy) (cause := some testCause)
    (g.putOntoBattlefield handB.id p0).1
  let onceOk := gOnce.waitingTriggers.size == 1 && gOnce.waitingTriggers[0]!.source.name == "Cycle Watcher"
  -- `perPlayerInBatch` across mixed-lookback `.or`: p0 has both a death and an enter,
  -- p1 has an enter -> fires once for p0 and once for p1 (total 2, not 3).
  let perPlayerWatcher := mkEnchantment "Per Player Mixed" #[
    TriggeredAbility.mkTrigger
      (.or (.permanentDies (.hasType .creature)) (.permanentEnters (.hasType .creature)))
      (Effect.gainLife 1)
      (grouping := .perPlayerInBatch)
  ]
  let bearC := mkCreature "P1 Entering Bear" #[.bear]
  let gp0 := quietGame (addPermanent (addPermanent afterDraw perPlayerWatcher p0 p0) bearA p0 p0)
  let (gp1, handB2) := addToZone gp0 bearB p0 (.hand p0) (some p0)
  let (gp2, handC) := addToZone gp1 bearC p1 (.hand p1) (some p1)
  let bearA2 := namedPerm gp2 "Dying Bear"
  let gPerPlayer := gp2.withBatch (some testCause) fun g =>
    let g := g.moveToOwnerGraveyard (g.object! bearA2.id) "dies" (verb := some .destroy) (cause := some testCause)
    let g := (g.putOntoBattlefield handB2.id p0).1
    (g.putOntoBattlefield handC.id p1).1
  let perPlayerOk := gPerPlayer.waitingTriggers.size == 2
  -- `perSourceInBatch` across mixed-lookback `.or`: same creature loses control (`pre`)
  -- and becomes tapped (`post`) in one batch -> fires once (not twice).
  let perSrcWatcher := mkEnchantment "Per Source Mixed" #[
    TriggeredAbility.mkTrigger
      (.or (.controlLost (.hasType .creature) .you) (.becomesTapped (.hasType .creature)))
      (Effect.gainLife 1)
      (grouping := .perSourceInBatch)
  ]
  let gs0 := quietGame (addPermanent (addPermanent afterDraw perSrcWatcher p0 p0) bearA p0 p0)
  let sBear := namedPerm gs0 "Dying Bear"
  let gPerSrc := gs0.withBatch (some testCause) fun g =>
    let g := g.createEffect (.layered (.objects #[sBear.id]) (.control p1) .indefinite) (cause := some testCause)
    g.becomeTapped (g.object! sBear.id) (cause := some testCause)
  let perSrcOk := gPerSrc.waitingTriggers.size == 1
  onceOk && perPlayerOk && perSrcOk

-- (c) Self-spell `"When this spell is countered, draw a card."` parses with
-- `activeZones := #[.stack]` and fires on the CR 603.10e look-back pass when countered.
#guard
  let selfCounterSpell := mustParse
    "Unstoppable Insight\n{2}{U}\nSorcery\nDraw two cards.\nWhen this spell is countered, draw a card."
  let (g0, spObj) := addToZone (quietGame afterDraw) selfCounterSpell p0 .stack (some p0)
  let g1 := g0.putStackEntry p0 spObj.id
  let (gCountered, _) := g1.move spObj.id (.graveyard p0) none (verb := some .counter) (actor := some p1) (cause := some testCause)
  gCountered.waitingTriggers.size == 1 &&
    gCountered.waitingTriggers[0]!.source.name == "Unstoppable Insight" &&
    gCountered.waitingTriggers[0]!.pattern == .spellCountered (.sameAs .this)

-- (d) `.controlLost` uses a non-colliding per-object synthetic `eventIdx`, so a death
-- at batch index 0 never suppresses a simultaneous control loss (and vice versa), while
-- two `.controlLost` disjuncts matching the same permanent still deduplicate (CR 603.2c).
#guard
  let dieOrStealWatcher := mkEnchantment "Die Or Steal" #[
    TriggeredAbility.mkTrigger
      (.or (.permanentDies (.hasType .creature)) (.controlLost (.hasType .creature) .you))
      (Effect.gainLife 1)
  ]
  let victimA := mkCreature "Victim A" #[.bear]
  let stolenB := mkCreature "Stolen B" #[.bear]
  let g0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw dieOrStealWatcher p0 p0) victimA p0 p0) stolenB p0 p0)
  let objA := namedPerm g0 "Victim A"
  let objB := namedPerm g0 "Stolen B"
  let gBoth := g0.withBatch (some testCause) fun g =>
    let g := g.moveToOwnerGraveyard (g.object! objA.id) "dies" (verb := some .destroy) (cause := some testCause)
    g.createEffect (.layered (.objects #[objB.id]) (.control p1) .indefinite) (cause := some testCause)
  let noCollisionOk := gBoth.waitingTriggers.size == 2
  -- Two `.controlLost` disjuncts matching one artifact creature -> 1 trigger (CR 603.2c);
  -- two separate creatures stolen -> 2 triggers.
  let artOrCreaSteal := mkEnchantment "Steal Watcher" #[
    TriggeredAbility.mkTrigger
      (.or (.controlLost (.hasType .creature) .you) (.controlLost (.hasType .artifact) .you))
      (Effect.gainLife 1)
  ]
  let artCrea : CardDef := {
    name := "Clockwork Bear", types := #[.artifact, .creature], power := some (.fixed 2), toughness := some (.fixed 2)
  }
  let gs0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw artOrCreaSteal p0 p0) artCrea p0 p0) stolenB p0 p0)
  let objArt := namedPerm gs0 "Clockwork Bear"
  let objB2 := namedPerm gs0 "Stolen B"
  let gOne := gs0.createEffect (.layered (.objects #[objArt.id]) (.control p1) .indefinite) (cause := some testCause)
  let oneDedupOk := gOne.waitingTriggers.size == 1
  let gTwo := gs0.withBatch (some testCause) fun g =>
    let g := g.createEffect (.layered (.objects #[objArt.id]) (.control p1) .indefinite) (cause := some testCause)
    g.createEffect (.layered (.objects #[objB2.id]) (.control p1) .indefinite) (cause := some testCause)
  let twoDistinctOk := gTwo.waitingTriggers.size == 2
  noCollisionOk && oneDedupOk && twoDistinctOk

-- (e) `Game.matchTriggers` enforces `castSpell` stateful constraints and
-- `.activateAbility` loyalty `minRemoved` instead of silently ignoring them.
#guard
  let matchesOn (g : Game) (ev : GameEvent) (pat : TriggerPattern) : Bool :=
    let ab : TriggeredAbility := { word := .whenever, pattern := pat, effect := Effect.gainLife 1 }
    let wDef : CardDef := {
      name := "__TestWatcher", types := #[.enchantment], triggeredAbilities := #[ab]
    }
    let gW := addPermanent g wDef p0 p0
    let sid := (gW.permanentsOf p0).find? (·.name == wDef.name) |>.get!.id
    (Game.matchTriggers gW gW #[ev]).any fun wt => wt.source.id == some sid && wt.pattern == pat
  let boltDef : CardDef := { name := "Test Bolt", types := #[.instant] }
  let gBase := quietGame afterDraw
  let (gSp, spObj) := gBase.allocObject boltDef p0 .stack (some p0)
  let spSnap := gSp.snapshot spObj
  let castEv := GameEvent.spellCast gSp.turnNumber p0 spSnap (.hand p0) (cause := testCause)
  let gOneCast := gSp.record castEv
  let gTwoCasts := gOneCast.record castEv
  let secondSpellOk :=
    !matchesOn gSp castEv .youCastSecondSpell &&
    !matchesOn gOneCast castEv .youCastSecondSpell &&
    matchesOn gTwoCasts castEv .youCastSecondSpell
  let treasurePat := TriggerPattern.castSpell .you .anyObject (manaSpent? := some .fromTreasure)
  let gTreasureSpent :=
    gSp.record (GameEvent.manaSpent gSp.turnNumber p0 #[{ mana := .colored .red, fromTreasure := true }]
      (forObject := some spObj.id) (cause := some testCause))
  let manaSpentOk :=
    !matchesOn gSp castEv treasurePat &&
    matchesOn gTreasureSpent castEv treasurePat
  let targetPat := TriggerPattern.castSpell .you .anyObject (targets? := some (.player .opponent))
  let gWithOppTgt :=
    gSp.change (.pushStack { objectId := spObj.id, controller := p0, targets := #[.player p1] })
  let targetsOk :=
    !matchesOn gSp castEv targetPat &&
    matchesOn gWithOppTgt castEv targetPat
  let pwSnap : EventObject := {
    id := some ⟨99⟩, owner := p0, controller := some p0, zone := .battlefield
    name := "Test Walker", types := #[.planeswalker]
  }
  let plusOneEv := GameEvent.abilityActivated gBase.turnNumber ⟨100⟩ pwSnap p0 (.nonMana (some 1) false false false) (cause := testCause)
  let minusTwoEv := GameEvent.abilityActivated gBase.turnNumber ⟨101⟩ pwSnap p0 (.nonMana (some (-2)) false false false) (cause := testCause)
  let minusThreeEv := GameEvent.abilityActivated gBase.turnNumber ⟨102⟩ pwSnap p0 (.nonMana (some (-3)) false false false) (cause := testCause)
  let rem3Pat := TriggerPattern.activateAbility .you .anyObject (.loyalty 3)
  let rem0Pat := TriggerPattern.activateAbility .you .anyObject (.loyalty 0)
  let loyaltyOk :=
    !matchesOn gBase plusOneEv rem3Pat &&
    !matchesOn gBase minusTwoEv rem3Pat &&
    matchesOn gBase minusThreeEv rem3Pat &&
    matchesOn gBase plusOneEv rem0Pat
  secondSpellOk && manaSpentOk && targetsOk && loyaltyOk

-- (f) Shared-event `.perPlayerInBatch` and `.perSourceInBatch` `.or` dedup:
-- one `DamageEvent.dealt` with packets for two different players (or two different sources)
-- across two `.or` disjuncts queues BOTH groups, while a duplicate packet for the same
-- player/source across disjuncts still deduplicates.
#guard
  let combatMirror := mustParse
    "Combat Mirror\n{2}{R}\nEnchantment\nWhenever one or more creatures you control deal combat damage to a player and whenever one or more creatures an opponent controls deal combat damage to a player, you gain 1 life."
  let myAtt := mkCreature "My Attacker" #[.human]
  let oppAtt := mkCreature "Opp Attacker" #[.goblin]
  let g0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw combatMirror p0 p0) myAtt p0 p0) oppAtt p1 p1)
  let myObj := namedPerm g0 "My Attacker"
  let oppObj := namedPerm g0 "Opp Attacker"
  -- Single `.dealt` event: my creature hits p1, opp creature hits p0 (2 distinct players)
  -- AND opp creature also hits p1 (same player p1 across second disjunct -> deduped):
  let pkts : Array DamagePacket := #[
    { source := g0.snapshot myObj, recipient := .player p1, amount := 2, combat := true },
    { source := g0.snapshot oppObj, recipient := .player p0, amount := 2, combat := true },
    { source := g0.snapshot oppObj, recipient := .player p1, amount := 1, combat := true }
  ]
  let gDmg := g0.record (GameEvent.rules g0.turnNumber (.damage (.dealt pkts)) testCause)
  let perPlayerSharedEvOk := gDmg.waitingTriggers.size == 2
  -- `.perSourceInBatch` on one `.dealt` event hitting a Goblin and an Elf (2 distinct
  -- recipients across two disjuncts) vs. a Goblin Elf matching both disjuncts (1 trigger):
  let srcOrWatcher := mkEnchantment "Goblin Or Elf Hurt" #[
    TriggeredAbility.mkTrigger
      (.or
        (.damageDealt .anyObject (.object { zones := .battlefield, pred := .hasSubtype (.literal .goblin) }))
        (.damageDealt .anyObject (.object { zones := .battlefield, pred := .hasSubtype (.literal .elf) })))
      (Effect.gainLife 1)
      (grouping := .perSourceInBatch)
  ]
  let gob := mkCreature "Test Gob" #[.goblin]
  let elf := mkCreature "Test Elf" #[.elf]
  let gobElf := mkCreature "Hybrid GobElf" #[.goblin, .elf]
  let gs0 := quietGame (addPermanent (addPermanent (addPermanent (addPermanent afterDraw srcOrWatcher p0 p0) gob p0 p0) elf p0 p0) gobElf p0 p0)
  let gobObj := namedPerm gs0 "Test Gob"
  let elfObj := namedPerm gs0 "Test Elf"
  let hybObj := namedPerm gs0 "Hybrid GobElf"
  let pktsTwo : Array DamagePacket := #[
    { source := gs0.snapshot gobObj, recipient := .permanent (gs0.snapshot gobObj), amount := 1, combat := false },
    { source := gs0.snapshot gobObj, recipient := .permanent (gs0.snapshot elfObj), amount := 1, combat := false }
  ]
  let gTwoRecip := gs0.record (GameEvent.rules gs0.turnNumber (.damage (.dealt pktsTwo)) testCause)
  let pktsHyb : Array DamagePacket := #[
    { source := gs0.snapshot gobObj, recipient := .permanent (gs0.snapshot hybObj), amount := 1, combat := false }
  ]
  let gHyb := gs0.record (GameEvent.rules gs0.turnNumber (.damage (.dealt pktsHyb)) testCause)
  perPlayerSharedEvOk && gTwoRecip.waitingTriggers.size == 2 && gHyb.waitingTriggers.size == 1

-- (g) Runtime behavior of split heterogeneous `"and whenever"` triggers and uniform `.stack`
-- candidate collection for stack-active triggers.
#guard
  let hetGroup := mustParse
    "Split Group\n{2}{G}\nEnchantment\nWhenever a creature enters and whenever one or more creatures die, you gain 1 life."
  let bear1 := mkCreature "Bear One" #[.bear]
  let bear2 := mkCreature "Bear Two" #[.bear]
  let g0 := quietGame (addPermanent afterDraw hetGroup p0 p0)
  let (g1, h1) := addToZone g0 bear1 p0 (.hand p0) (some p0)
  let (g2, h2) := addToZone g1 bear2 p0 (.hand p0) (some p0)
  -- Two creatures enter in one batch -> `perOccurrence` triggers TWICE:
  let gTwoEnter := g2.withBatch (some testCause) fun g =>
    let (g, _) := g.putOntoBattlefield h1.id p0
    (g.putOntoBattlefield h2.id p0).1
  let twoEnterOk := gTwoEnter.waitingTriggers.size == 2
  -- Two creatures die in one batch -> `oncePerBatch` triggers ONCE:
  let gTwoDie := (quietGame gTwoEnter).withBatch (some testCause) fun g =>
    let o1 := namedPerm g "Bear One"
    let o2 := namedPerm g "Bear Two"
    let g := g.moveToOwnerGraveyard o1 "dies" (verb := some .destroy) (cause := some testCause)
    g.moveToOwnerGraveyard o2 "dies" (verb := some .destroy) (cause := some testCause)
  let twoDieOk := gTwoDie.waitingTriggers.size == 1
  -- Heterogeneous limit: `"Whenever a creature dies and whenever you draw your second card each turn, ..."`
  let hetLimit := mustParse
    "Split Limit\n{2}{U}\nEnchantment\nWhenever a creature dies and whenever you draw your second card each turn, you gain 1 life."
  let gl0 := quietGame (addPermanent afterDraw hetLimit p0 p0)
  let cardSnap : EventObject := { owner := p0, zone := .hand p0, name := "Drawn" }
  let draw1Ev := GameEvent.moved gl0.turnNumber cardSnap (.library p0) (.hand p0)
    (verb := some (.draw 1 true)) (actor := some p0) (cause := testCause)
  let draw2Ev := GameEvent.moved gl0.turnNumber cardSnap (.library p0) (.hand p0)
    (verb := some (.draw 2 false)) (actor := some p0) (cause := testCause)
  let draw1Ok := (gl0.record draw1Ev).waitingTriggers.isEmpty
  let draw2Ok := (gl0.record draw2Ev).waitingTriggers.size == 1
  -- Stack-active trigger (not cast/countered) on a spell on the stack fires on draw:
  let stackWatcher : CardDef := {
    name := "Stack Draw Watcher", types := #[.instant], manaCost := ManaCost.ofColor .blue
    triggeredAbilities := #[
      { TriggeredAbility.mkTrigger (.drawCard .you) (Effect.gainLife 1) with activeZones := #[.stack] }
    ]
  }
  let (gs0, spObj) := addToZone (quietGame afterDraw) stackWatcher p0 .stack (some p0)
  let gs1 := gs0.putStackEntry p0 spObj.id
  let stackDrawOk := (gs1.record draw1Ev).waitingTriggers.size == 1
  twoEnterOk && twoDieOk && draw1Ok && draw2Ok && stackDrawOk

-- (h) Batched `.attacks` triggers only store attacker count in `lastKnownPower` when the
-- trigger itself reads `ValueExpr.eventAmount` (excluding nested triggered abilities), so
-- non-`eventAmount` batched attack triggers preserve a departed source's true LKI power.
#guard
  let sphinxMill := mustParse
    "Sphinx Mill\n{4}{U}{U}\nCreature — Sphinx\n5/5\nWhenever one or more creatures you control attack, each player mills that many cards."
  let bear := mkCreature "Partner Bear" #[.bear]
  let gSph0 := quietGame (addPermanent (addPermanent afterDraw sphinxMill p0 p0) bear p0 p0)
  let sphSnap := gSph0.snapshot (namedPerm gSph0 "Sphinx Mill")
  let bearSnap := gSph0.snapshot (namedPerm gSph0 "Partner Bear")
  let gSphAtk := gSph0.record (GameEvent.attackersDeclared gSph0.turnNumber p0
    #[(sphSnap, .player p1), (bearSnap, .player p1)])
  let onceEventAmtOk :=
    gSphAtk.waitingTriggers.size == 1 &&
    gSphAtk.waitingTriggers[0]!.lastKnownPower == some 2
  let perPlayerEventAmt := mkEnchantment "Per-Player EventAmt" #[
    TriggeredAbility.mkTrigger
      (.attacks (.all #[.hasType .creature, .controlledBy .you]) (.player .any))
      { body := Instruction.mill .eventAmount .defendingPlayer }
      (grouping := .perPlayerInBatch)
  ]
  let gPp0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw perPlayerEventAmt p0 p0) bear p0 p0) (mkCreature "Bear Two" #[.bear]) p0 p0)
  let b1Snap := gPp0.snapshot (namedPerm gPp0 "Partner Bear")
  let b2Snap := gPp0.snapshot (namedPerm gPp0 "Bear Two")
  let gPpAtk := gPp0.record (GameEvent.attackersDeclared gPp0.turnNumber p0
    #[(b1Snap, .player p1), (b2Snap, .player p1)])
  let perPlayerEventAmtOk :=
    gPpAtk.waitingTriggers.size == 1 &&
    gPpAtk.waitingTriggers[0]!.lastKnownPower == some 2
  -- Non-`eventAmount` `.oncePerBatch` attack trigger on a 5/5 creature that leaves before resolution:
  -- `lastKnownPower` stays `none` so LKI resolves to power 5 (not attacker count 2).
  let warlord := mkCreature "LKI Warlord" #[.warrior] (p := 5) (t := 5) (triggers := #[
    TriggeredAbility.mkTrigger
      (.attacks (.all #[.hasType .creature, .controlledBy .you]))
      { body := Instruction.dealDamage (.players (.matching .opponent .any)) (.objectStat .power .this) }
      (grouping := .oncePerBatch)
  ])
  let gWar0 := quietGame (addPermanent (addPermanent afterDraw warlord p0 p0) bear p0 p0)
  let warObj := namedPerm gWar0 "LKI Warlord"
  let warSnap := gWar0.snapshot warObj
  let wBearSnap := gWar0.snapshot (namedPerm gWar0 "Partner Bear")
  let lifeBefore := lifeOf gWar0 p1
  let gWarAtk := gWar0.record (GameEvent.attackersDeclared gWar0.turnNumber p0
    #[(warSnap, .player p1), (wBearSnap, .player p1)])
  let warNoOverwriteOk :=
    gWarAtk.waitingTriggers.size == 1 &&
    gWarAtk.waitingTriggers[0]!.lastKnownPower.isNone
  let gWarStack := gWarAtk.receivePriority p0
  let gWarDead := gWarStack.moveToOwnerGraveyard (gWarStack.object! warObj.id) "dies"
    (verb := some .destroy) (cause := some testCause)
  let gWarRes := gWarDead.resolveTop
  let warLkiPowerOk := lifeOf gWarRes p1 == lifeBefore - 5
  -- `.perPlayerInBatch` attack trigger granting a nested trigger that uses `.eventAmount` must
  -- NOT treat the outer batched attack trigger as reading `.eventAmount`.
  let innerDmgTrig := TriggeredAbility.mkTrigger
    (.damageDealt (.sameAs .this) (.player .any) true)
    { body := Instruction.draw .eventAmount .you }
  let nestedWatcher := mkEnchantment "Nested Grant Watcher" #[
    TriggeredAbility.mkTrigger
      (.attacks (.all #[.hasType .creature, .controlledBy .you]) (.player .any))
      { body := .installEffect (.applyContinuous .untilEndOfTurn .this
          (.grantTriggered #[innerDmgTrig])) }
      (grouping := .perPlayerInBatch)
  ]
  let gNest0 := quietGame (addPermanent (addPermanent (addPermanent afterDraw nestedWatcher p0 p0) bear p0 p0) (mkCreature "Bear Two" #[.bear]) p0 p0)
  let nb1 := gNest0.snapshot (namedPerm gNest0 "Partner Bear")
  let nb2 := gNest0.snapshot (namedPerm gNest0 "Bear Two")
  let gNestAtk := gNest0.record (GameEvent.attackersDeclared gNest0.turnNumber p0
    #[(nb1, .player p1), (nb2, .player p1)])
  let nestedSkipOk :=
    gNestAtk.waitingTriggers.size == 1 &&
    gNestAtk.waitingTriggers[0]!.lastKnownPower.isNone
  -- Phase 11: batched `.attacks` trigger creating a delayed trigger whose effect reads `.eventAmount`
  -- must NOT leak into `triggerUsesEventAmount` (`skipDelayed := fun _ => true`), preserving
  -- `lastKnownPower == none` and a departed source's true LKI power.
  let delSpec : DelayedTriggerSpec := {
    pattern := .damageDealt (.hasType .creature) (.player .any) true
    duration := .untilEndOfTurn
    effect := { body := Instruction.draw .eventAmount .you }
  }
  let delayedAtkWarlord := mkCreature "Delayed EventAmt Warlord" #[.warrior] (p := 5) (t := 5) (triggers := #[
    TriggeredAbility.mkTrigger
      (.attacks (.all #[.hasType .creature, .controlledBy .you]) (.player .any))
      { body := .seq #[
          .installEffect (.createDelayedTrigger delSpec),
          Instruction.dealDamage (.players (.matching .opponent .any)) (.objectStat .power .this)
        ] }
      (grouping := .perPlayerInBatch)
  ])
  let gDel0 := quietGame (addPermanent (addPermanent afterDraw delayedAtkWarlord p0 p0) bear p0 p0)
  let delObj := namedPerm gDel0 "Delayed EventAmt Warlord"
  let delSnap := gDel0.snapshot delObj
  let dBearSnap := gDel0.snapshot (namedPerm gDel0 "Partner Bear")
  let delLifeBefore := lifeOf gDel0 p1
  let gDelAtk := gDel0.record (GameEvent.attackersDeclared gDel0.turnNumber p0
    #[(delSnap, .player p1), (dBearSnap, .player p1)])
  let delayedSkipOk :=
    gDelAtk.waitingTriggers.size == 1 &&
    gDelAtk.waitingTriggers[0]!.lastKnownPower.isNone
  let gDelStack := gDelAtk.receivePriority p0
  let gDelDead := gDelStack.moveToOwnerGraveyard (gDelStack.object! delObj.id) "dies"
    (verb := some .destroy) (cause := some testCause)
  let gDelRes := gDelDead.resolveTop
  let delayedLkiPowerOk := lifeOf gDelRes p1 == delLifeBefore - 5
  onceEventAmtOk && perPlayerEventAmtOk && warNoOverwriteOk && warLkiPowerOk &&
    nestedSkipOk && delayedSkipOk && delayedLkiPowerOk

end Mtg.Engine.Tests.TriggeredAbilitiesSuite
end

/-! ## Consolidated from `Interpreter.lean` -/

section
/-!
# Unified `Instruction` AST, `stepEnv`, & `Interpreter` Runtime Tests

Comprehensive gameplay `#guard` regression suite for the unified `Instruction`
AST and resumable interpreter (see `docs/card-and-ability-model.md` and
`docs/game-evaluation.md`, anchored to the 6 November 2026 CR):
1. `ContinuationFrame.stepEnv` across `Instruction.bind`, including CR 614.6
   prevented/replaced/doubled events and CR 616.1 `Pending.chooseReplacement`
   pause & resume.
2. Dynamic excess damage via `Instruction.bind` (`DamageFlags.trackExcess` +
   `ValueExpr.stepMetric .excessDamage`), including pre-marked damage lethal
   thresholds (CR 120.4a).
3. Compositional Recruit (`Instruction.recruit`: draw → bind discard → conditional
   1/1 Human Soldier token on nonland discard).
4. CR 701.44a/c & CR 400.3 Explore via unified `Interpreter` (land to hand,
   nonland +1/+1 counter + `.exploreMayGraveyard` accept/decline, departed
   explorer LKI without counter, and empty library).
5. Empower Jace folded into `spellEffect.body`: token creation, loyalty
   addition, modal mode-scoped empowering, and novel parsed spell execution.
6. Unified `Instruction.chooseModes` (`ModalSpec`) across spells (`Choose one or
   both`, teamwork `altCountIf?`, subtype `altCountIf?`), modal activated
   abilities (`ActivatedAbility.mkModal`), and modal triggered abilities
   (`TriggeredAbility.mkModal`), plus CR 613.1c Layer-3 `HasTextChange`
   propagation into `Instruction` and `GrantedAbility`.
7. Unified Saga chapters, FRA/FRC effects, and `GrantedAbility` tokens
   resolved through `Game/Interpreter.lean`.
8. Novel compositional `Parser.parseEffectComp` spells parsed and executed
   end-to-end through `Interpreter` with full event-log replay fidelity.
9. `Instruction.forEach` pause/resume with non-zero `VarId` across players and
   objects, plus `Effect.worldsWithinWorlds` APNAP interactive choice execution.
10. Phase 9 unified trigger families (watch, step, casting, resource,
    enterOrAttack, attack, death, modal, reflexive), `CostSpec.bindVar?`
    cost-to-`stepEnv` binding, and `EvalEnv` copy-token tie prompting
    (`ResolutionChoice.chooseTokenCopyObject`).
-/

namespace Mtg.Engine.Tests.InterpreterSuite

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

private def testCause : EventCause := .oneShotEffect none none

private def mustParse (raw : String) : CardDef :=
  match parseOracleCard raw with
  | .ok c => c
  | .error e => panic! s!"parseOracleCard failed: {e}"

private def mustApply (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"apply failed: {e}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

private def resolveReplacements (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:16] do
    match cur.pending with
    | .chooseReplacement q cs =>
      match cs[0]? with
      | some cid => cur := mustApply cur q (.chooseReplacement cid)
      | none => break
    | _ => break
  return cur

private def emptyHand (g : Game) (p : PlayerId) : Game :=
  (g.player p).hand.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g

private def emptyLib (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g

private def passBoth (g : Game) : Game :=
  let g := if g.hasPriority p0 then mustApply g p0 .pass else g
  if g.hasPriority p1 then mustApply g p1 .pass else g

private def bearDef : CardDef :=
  { name := "Phase8 Bear", manaCost := ManaCost.ofGeneric 2
    types := #[.creature], subtypes := #[.bear], power := some (.fixed 2), toughness := some (.fixed 2) }

private def elfDef : CardDef :=
  { name := "Phase8 Elf", manaCost := ManaCost.ofGeneric 1
    types := #[.creature], subtypes := #[.elf], power := some (.fixed 1), toughness := some (.fixed 1) }

private def relicDef : CardDef :=
  { name := "Phase8 Relic", manaCost := ManaCost.ofGeneric 1, types := #[.artifact] }

private def basicForest : CardDef :=
  { name := "Forest", types := #[.land], supertypes := #[.basic], subtypes := #[.forest] }

private def basicIsland : CardDef :=
  { name := "Island", types := #[.land], supertypes := #[.basic], subtypes := #[.island] }

/-! ## 1. `stepEnv` across `.bind`, CR 614.6 post-replacement outcomes, & CR 616.1 pause/resume -/

-- 1a. Exiling creatures bound to `VarId ⟨0⟩` feeds actual exiled object count into token creation;
--     and creating Food inside `.bind` under competing non-commuting CR 616.1 replacements
--     (`foodAlsoCreatesTreasure` + `artifactTokensBecomeDragons`) genuinely pauses on
--     `Pending.chooseReplacement` and preserves `stepEnv` across resume so step 2 draws cards
--     equal to the actual post-replacement `createdCount` (CR 614.6: 2 cards vs 1 card!).
#guard
  let exileAndMake : Effect := {
    body := .bind ⟨0⟩
      (.moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile {})
      (.create (.tokens .you (.stepMetric .movedCount ⟨0⟩) .humanSoldier {}))
  }
  let g0 := addPermanent (addPermanent (emptyHand afterDraw p0) bearDef p0 p0) bearDef p1 p1
  let gNorm := g0.applyEffect p0 exileAndMake #[]
  let normSoldiers := (gNorm.permanentsOf p0).filter (·.name == "Human Soldier")
  let normOk :=
    gNorm.battlefield.all (·.name != bearDef.name) &&
    normSoldiers.size == 2 &&
    replayOk #[gNorm]

  let createFoodThenDraw : Effect := {
    body := .bind ⟨0⟩
      (.create (.tokens .you (.const 1) .food {}))
      (.player (.drawCards .you (.stepMetric .createdCount ⟨0⟩)))
  }
  let extraTreasure : ReplacementSpec := {
    id := { kind := .foodAlsoCreatesTreasure, object := some ⟨7001⟩ }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .createExtraTokenWithFood p0 Game.treasureToken
  }
  let toDragon : ReplacementSpec := {
    id := { kind := .artifactTokensBecomeDragons, object := some ⟨7002⟩ }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .artifactTokensBecome p0 Game.dragonToken
  }
  let gRep0 :=
    ((emptyHand afterDraw p0).createEffect (.replacement extraTreasure) (cause := some testCause)).createEffect
      (.replacement toDragon) (cause := some testCause)
  let gRepPaused := gRep0.applyEffect p0 createFoodThenDraw #[]
  let repPausedOk := match gRepPaused.pending with | .chooseReplacement .. => true | _ => false
  -- Path A: choose `foodAlsoCreatesTreasure` first → Food + Treasure → both become Dragons (2 tokens → draw 2)
  let gPathA := resolveReplacements (mustApply gRepPaused p0 (.chooseReplacement extraTreasure.id))
  -- Path B: choose `artifactTokensBecomeDragons` first → Food becomes Dragon (no longer Food → 1 token → draw 1)
  let gPathB := resolveReplacements (mustApply gRepPaused p0 (.chooseReplacement toDragon.id))
  let repOk :=
    repPausedOk &&
    gPathA.pending == .none && (gPathA.player p0).hand.size == 2 &&
    gPathB.pending == .none && (gPathB.player p0).hand.size == 1 &&
    replayOk #[gRepPaused, gPathA, gPathB]

  normOk && repOk

-- 1b. CR 614.6 prevented/replaced counter placement paused across CR 616.1:
--     Two competing counter replacements (add +1 vs multiply ×2) pause during step 1 of `.bind`;
--     choosing a replacement finishes step 1 and resumes step 2 cleanly with `stepEnv` intact.
#guard
  let g0 := addPermanent (emptyHand afterDraw p0) bearDef p0 p0
  let bid := (g0.permanentsOf p0)[0]!.id
  let cntAdd : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some bid, counterKind := some .plusOnePlusOne }
    source := some bid, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1
  }
  let cntMul : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .plusOnePlusOne }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2
  }
  let gRep :=
    (g0.createEffect (.replacement cntAdd) (cause := some testCause)).createEffect
      (.replacement cntMul) (cause := some testCause)
  let eff : Effect := {
    targets := .creature
    body := .bind ⟨0⟩
      (Instruction.putPlusOne (.target 0) 1)
      (Instruction.gainLifeFixed 3)
  }
  let gPaused := gRep.applyEffect p0 eff #[.permanent bid]
  let pausedOk := match gPaused.pending with | .chooseReplacement .. => true | _ => false
  let gDone := resolveReplacements gPaused
  pausedOk &&
    gDone.pending == .none &&
    (gDone.object! bid).status.plusOnePlusOne >= 3 &&
    (gDone.player p0).life == 23 &&
    replayOk #[gPaused, gDone]

/-! ## 2. Dynamic excess damage via `.bind` (`trackExcess` + `.stepMetric .excessDamage`) -/

#guard
  let burnExcess : Effect := {
    targets := .creature
    body := .bind ⟨0⟩
      (.damage (.deal .this (.targetSlot 0) (.const 5) { trackExcess := true }))
      (Instruction.gainLife (.stepMetric .excessDamage ⟨0⟩))
  }
  -- Undamaged 2/2: lethal threshold = 2, 5 dealt → 3 excess life gained.
  let g0 := addPermanent (emptyHand afterDraw p0) bearDef p1 p1
  let bid := (g0.permanentsOf p1)[0]!.id
  let g1 := g0.applyEffect p0 burnExcess #[.permanent bid]
  -- Pre-damaged 2/2 (1 damage already marked): lethal threshold = 1, 5 dealt → 4 excess life gained.
  let gDamaged := g0.dealDamageFrom "Pre" (g0.object! bid) 1 (cause := some testCause)
  let g2 := gDamaged.applyEffect p0 burnExcess #[.permanent bid]
  (g1.player p0).life == 23 &&
    (g2.player p0).life == 24 &&
    replayOk #[g1, g2]

/-! ## 3. Compositional Recruit (`Instruction.recruit`) -/

#guard
  -- Nonland discard creates a 1/1 white Human Soldier token; land discard creates 0 tokens.
  let gBase := emptyLib (emptyHand afterDraw p0) p0
  let gNonland0 := insertObject (insertObject gBase bearDef p0 (.library p0)) bearDef p0 (.hand p0)
  let gNonlandAsk := gNonland0.applyEffect p0 Effect.recruit #[]
  let nonlandCard := (gNonlandAsk.player p0).hand[0]!
  let gNonlandDone := mustApply gNonlandAsk p0 (.discard nonlandCard)
  let nonlandSoldiers := (gNonlandDone.permanentsOf p0).filter (·.name == "Human Soldier")

  let gLand0 := insertObject (insertObject gBase basicForest p0 (.library p0)) basicForest p0 (.hand p0)
  let gLandAsk := gLand0.applyEffect p0 Effect.recruit #[]
  let landCard := (gLandAsk.player p0).hand[0]!
  let gLandDone := mustApply gLandAsk p0 (.discard landCard)
  let landSoldiers := (gLandDone.permanentsOf p0).filter (·.name == "Human Soldier")

  nonlandSoldiers.size == 1 &&
    landSoldiers.isEmpty &&
    replayOk #[gNonlandDone, gLandDone]

/-! ## 4. CR 701.44a/c & CR 400.3 Explore via unified `Interpreter` -/

#guard
  let exploreEff : Effect := { body := .player (.explore .this) }
  let gBase := addPermanent (emptyLib (emptyHand afterDraw p0) p0) bearDef p0 p0
  let bid := (gBase.permanentsOf p0)[0]!.id

  -- (a) Top card is a land → moved to hand, no +1/+1 counter.
  let gLand0 := insertObject gBase basicForest p0 (.library p0)
  let gLand1 := gLand0.applyAbilityEffect p0 exploreEff #[] (some bid)
  let landOk :=
    (gLand1.player p0).hand.any (fun id => (gLand1.object! id).name == "Forest") &&
    (gLand1.object! bid).status.plusOnePlusOne == 0 &&
    gLand1.pending == .none

  -- (b) Top card is a nonland → +1/+1 counter + `.exploreMayGraveyard` (accept mills, decline keeps on top).
  let gNonland0 := insertObject gBase bearDef p0 (.library p0)
  let gNonlandAsk := gNonland0.applyAbilityEffect p0 exploreEff #[] (some bid)
  let gNonlandAccept := mustApply gNonlandAsk p0 .accept
  let gNonlandDecline := mustApply gNonlandAsk p0 .decline
  let nonlandOk :=
    (match gNonlandAsk.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard _ _) ..) => q == p0 | _ => false) &&
    (gNonlandAsk.object! bid).status.plusOnePlusOne == 1 &&
    (gNonlandAccept.player p0).graveyard.any (fun id => (gNonlandAccept.object! id).name == bearDef.name) &&
    (gNonlandDecline.player p0).library.any (fun id => (gNonlandDecline.object! id).name == bearDef.name)

  -- (c) CR 701.44c: explorer left battlefield before resolution → still reveals land to hand without crashing.
  let (gDeparted, _) := gLand0.move bid (.graveyard p0) none (cause := some testCause)
  let gDepRes := gDeparted.applyAbilityEffect p0 exploreEff #[] (some bid)
  let departedOk :=
    (gDepRes.player p0).hand.any (fun id => (gDepRes.object! id).name == "Forest") &&
    gDepRes.pending == .none

  -- (d) Empty library → puts a +1/+1 counter on live explorer.
  let gEmptyRes := gBase.applyAbilityEffect p0 exploreEff #[] (some bid)
  let emptyOk := (gEmptyRes.object! bid).status.plusOnePlusOne == 1

  landOk && nonlandOk && departedOk && emptyOk &&
    replayOk #[gLand1, gNonlandAccept, gNonlandDecline, gDepRes, gEmptyRes]

/-! ## 5. Empower Jace folded into `spellEffect.body` -/

#guard
  let empowerSpell := mustParse
    "Jace's Bolt\n{1}{R}\nSorcery\nJace's Bolt deals 2 damage to target creature. Empower Jace 3."
  let g0 := insertObject (addPermanent (emptyHand afterDraw p0) bearDef p1 p1) empowerSpell p0 (.hand p0)
  let bid := (g0.permanentsOf p1)[0]!.id
  let sid := (g0.player p0).hand.back!
  let g1 := g0.addMana p0 (.colored .red) 2
  let gCast := mustApply (mustApply (mustApply g1 p0 (.cast sid)) p0 (.target (.permanent bid))) p0 .pay
  let gRes1 := passBoth gCast
  let jace1 := (gRes1.jacePlaneswalkerTokens p0)[0]!
  -- Second empower adds loyalty counters to the existing Jace token instead of creating a second one.
  let gRes2 := gRes1.applyEffect p0 { body := Instruction.empowerJace 2 } #[]
  let jace2 := (gRes2.jacePlaneswalkerTokens p0)[0]!
  empowerSpell.spellEffect.isSome &&
    (gRes1.jacePlaneswalkerTokens p0).size == 1 &&
    jace1.status.loyaltyCounters == 3 &&
    (gRes2.jacePlaneswalkerTokens p0).size == 1 &&
    jace2.status.loyaltyCounters == 5 &&
    !gRes1.battlefield.any (·.id == bid) &&
    replayOk #[gRes1, gRes2]

/-! ## 6. Unified `Instruction.chooseModes` (`ModalSpec`) & Layer-3 `HasTextChange` -/

#guard
  -- 6a. Modal spell (`Choose one or both`), modal activated (`ActivatedAbility.mkModal`),
  --     and modal triggered (`TriggeredAbility.mkModal`) all live inside `Instruction.chooseModes`.
  let bothSpell := mustParse
    "Twin Boon\n{1}{W}\nSorcery\nChoose one or both —\n• Draw a card.\n• You gain 3 life."
  let modalSpecOk :=
    bothSpell.modalSpec?.any (fun ms =>
      ms.minModes == .const 1 && ms.maxModes == .const 2 && ms.modes.size == 2)
  let g0 := insertObject (emptyHand afterDraw p0) bothSpell p0 (.hand p0)
  let sid := (g0.player p0).hand.back!
  let g1 := g0.addMana p0 (.colored .white) 2
  let gCast := mustApply (mustApply (mustApply (mustApply g1 p0 (.cast sid)) p0 (.chooseMode 0)) p0 (.chooseMode 1)) p0 .pay
  let gRes := passBoth gCast
  let bothResolvedOk :=
    (gRes.player p0).hand.size == 1 &&
    (gRes.player p0).life == 23

  -- 6b. Modal activated ability (`ActivatedAbility.mkModal`) chooses mode 1 cleanly:
  let rodDef : CardDef := {
    name := "Phase8 Modal Rod", types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal CostSpec.empty #[
      { body := Instruction.gainLifeFixed 1 },
      { body := Instruction.gainLifeFixed 4 }
    ]]
  }
  let gAct0 := addPermanent (emptyHand afterDraw p0) rodDef p0 p0
  let rodId := (gAct0.permanentsOf p0)[0]!.id
  let gAct1 := mustApply (mustApply gAct0 p0 (.activate rodId 0)) p0 (.chooseMode 1)
  let gActRes := passBoth gAct1
  let modalActOk := (gActRes.player p0).life == 24

  -- 6c. Layer-3 `HasTextChange` propagates through `Instruction.chooseModes` and `GrantedAbility`:
  let tc : Array TextChange := #[.replaceCreatureType .elf .goblin]
  let elfTokenInstr : Instruction := Instruction.createTokensFixed (.custom {
    types := #[.creature], subtypes := #[.elf], power? := some (.const 1), toughness? := some (.const 1)
    colors := ColorSet.singleton .green
    abilities := #[GrantedAbility.onGainLifePutPlusOne 1]
  }) 1
  let changed := HasTextChange.applyTextChanges tc elfTokenInstr
  let tcOk :=
    match changed with
    | .create (.tokens _ _ (.custom cs) _) => cs.subtypes == #[.goblin] && cs.abilities.size == 1
    | _ => false

  modalSpecOk && bothResolvedOk && modalActOk && tcOk && replayOk #[gRes, gActRes]

/-! ## 7. Saga chapters, FRA/FRC effects, and `GrantedAbility` tokens via `Interpreter` -/

#guard
  -- 7a. `GrantedAbility` on a custom token grants a live Layer-6 trigger:
  let lifeTokenSpec : TokenSpec := .custom {
    name? := some "Phase8 Soul Token"
    types := #[.creature], subtypes := #[.spirit]
    power? := some (.const 1), toughness? := some (.const 1)
    colors := ColorSet.singleton .white
    abilities := #[GrantedAbility.onGainLifePutPlusOne 1]
  }
  let gTok0 := (emptyHand afterDraw p0).applyEffect p0
    { body := .create (.tokens .you (.const 1) lifeTokenSpec {}) } #[]
  let tok := (gTok0.permanentsOf p0).find? (·.name == "Phase8 Soul Token") |>.get!
  let gGain := gTok0.gainLife p0 2 (cause := some testCause)
  let gTrigRes := passBoth (gGain.receivePriority p0)
  let grantedTokenOk :=
    (gTok0.triggeredAbilities tok).size == 1 &&
    (gTrigRes.object! tok.id).status.plusOnePlusOne == 1

  -- 7b. Saga chapter via unified `Interpreter` (`Effect.chapterAddMana` + lifelink damage forwarding):
  let gMana := afterDraw.applyAbilityEffect p0 (Effect.chapterAddMana (.colored .green)) #[] none
  let llSaga : CardDef := {
    name := "Phase8 Lifelink Saga", types := #[.enchantment], subtypes := #[.saga]
    keywords := #[Keyword.lifelink]
  }
  let gSaga0 := addPermanent afterDraw llSaga p0 p0
  let sagaId := (gSaga0.permanentsOf p0).find? (·.name == llSaga.name) |>.get!.id
  let gSaga1 := gSaga0.applyAbilityEffect p0 (Effect.dealDamage 2) #[.player p1] (some sagaId)
  let sagaOk :=
    (gMana.player p0).manaPool.green == 1 &&
    (gSaga1.player p1).life == 18 &&
    (gSaga1.player p0).life == 22

  -- 7c. FRC `elspethSunsChampion` emblem via `Interpreter`:
  let gElsp0 := addPermanent afterDraw bearDef p0 p0
  let bid := (gElsp0.permanentsOf p0)[0]!.id
  let gElsp1 := gElsp0.applyAbilityEffect p0 elspethSunsChampion.activatedAbilities[2]!.effect #[] none
  let elspethOk :=
    gElsp1.power (gElsp1.object! bid) == 4 &&
    gElsp1.toughness (gElsp1.object! bid) == 4 &&
    gElsp1.hasFlying (gElsp1.object! bid)

  grantedTokenOk && sagaOk && elspethOk && replayOk #[gTrigRes, gMana, gSaga1, gElsp1]

/-! ## 8. Novel Stage-4 `Parser.parseEffectComp` spells executed end-to-end -/

#guard
  -- 8a. Novel two-sentence draw + life gain spell:
  let novelDrawLife :=
    match Parser.parseEffectComp "Draw two cards. You gain 3 life." with
    | some e => e
    | none => panic! "parseEffectComp failed on draw + gain life"
  let g0 := emptyHand afterDraw p0
  let g1 := g0.applyEffect p0 novelDrawLife #[]
  let drawLifeOk := (g1.player p0).hand.size == 2 && (g1.player p0).life == 23

  -- 8b. Novel targeted artifact removal + scry 2 spell:
  let novelShatterScry :=
    match Parser.parseEffectComp "Destroy target artifact. Scry 2." with
    | some e => e
    | none => panic! "parseEffectComp failed on destroy artifact + scry"
  let gArt0 := addPermanent g0 relicDef p1 p1
  let aid := (gArt0.permanentsOf p1)[0]!.id
  let gArt1 := gArt0.applyEffect p0 novelShatterScry #[.permanent aid]
  let artScryOk :=
    !gArt1.battlefield.any (·.id == aid) &&
    gArt1.pending == .scry p0 2

  -- 8c. Novel `"You may pay {2}. If you do, draw two cards."` parsed & resolved:
  let novelPayDraw :=
    match Parser.parseEffectComp "You may pay {2}. If you do, draw two cards." with
    | some e => e
    | none => panic! "parseEffectComp failed on optional pay draw"
  let payAstOk :=
    match novelPayDraw.body with
    | .optional .you (some _) (.player (.drawCards .you (.const 2))) .noop => true
    | _ => false

  drawLifeOk && artScryOk && payAstOk && replayOk #[g1, gArt1]

/-! ## 9. `Instruction.forEach` pause/resume with non-zero `VarId` & `Effect.worldsWithinWorlds` -/

#guard
  -- 9a. `.forEach (.eachPlayer .any) ⟨2⟩` pausing on interactive `Pending.chooseDiscard`
  --     for each player in APNAP order, then resuming the trailing instruction after the loop.
  let eachDiscardThenGain : Effect := {
    body := .seq #[
      .forEach (.eachPlayer .any) ⟨2⟩ (Instruction.discardFixed 1 (.stepPlayers ⟨2⟩)),
      Instruction.gainLifeFixed 4
    ]
  }
  let g0 :=
    insertObject (insertObject (insertObject (insertObject (emptyHand (emptyHand afterDraw p0) p1)
      bearDef p0 (.hand p0)) elfDef p0 (.hand p0))
      bearDef p1 (.hand p1)) elfDef p1 (.hand p1)
  let gAsk0 := g0.applyEffect p0 eachDiscardThenGain #[]
  let ask0Ok := match gAsk0.pending with | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p0 | _ => false
  let gAsk1 := mustApply gAsk0 p0 (.discard (gAsk0.player p0).hand[0]!)
  let ask1Ok := match gAsk1.pending with | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p1 | _ => false
  let gDone := mustApply gAsk1 p1 (.discard (gAsk1.player p1).hand[0]!)
  let forEachPlayerOk :=
    ask0Ok && ask1Ok &&
    gDone.pending == .none &&
    (gDone.player p0).hand.size == 1 &&
    (gDone.player p1).hand.size == 1 &&
    (gDone.player p0).life == 24

  -- 9b. `.forEach (.eachObject ...) ⟨2⟩` with non-zero `VarId` across multiple objects.
  let eachCreatureCounter : Effect := {
    body := .forEach (.eachObject (.inZones .battlefield (.hasType .creature))) ⟨2⟩
      (Instruction.putPlusOne (.stepObjects ⟨2⟩) 1)
  }
  let gObj0 := addPermanent (addPermanent afterDraw bearDef p0 p0) elfDef p1 p1
  let gObj1 := gObj0.applyEffect p0 eachCreatureCounter #[]
  let forEachObjOk :=
    (gObj1.permanentsOf p0).all (fun o => !gObj1.isCreature o || o.status.plusOnePlusOne == 1) &&
    (gObj1.permanentsOf p1).all (fun o => !gObj1.isCreature o || o.status.plusOnePlusOne == 1)

  -- 9c. `Effect.worldsWithinWorlds` resolved directly via `applyEffect` opens APNAP
  --     `chooseObjects` prompts, enters chosen creatures simultaneously,
  --     and returns the initially exiled battlefield creature to its owner's hand.
  let gW0 :=
    insertObject (insertObject
      (addPermanent (emptyHand (emptyHand afterDraw p0) p1) bearDef p0 p0)
      elfDef p0 (.hand p0))
      elfDef p1 (.hand p1)
  let gWAsk0 := gW0.applyEffect p0 Effect.worldsWithinWorlds #[]
  let wAsk0Ok := match gWAsk0.pending with
    | .resolutionChoice q (.chooseObjects ..) => q == p0
    | _ => false
  let p0Elf := (gWAsk0.player p0).hand[0]!
  let gWAsk1 := mustApply gWAsk0 p0 (.choosePermanents #[p0Elf])
  let wAsk1Ok := match gWAsk1.pending with
    | .resolutionChoice q (.chooseObjects ..) => q == p1
    | _ => false
  let p1Elf := (gWAsk1.player p1).hand[0]!
  let gWDone := mustApply gWAsk1 p1 (.choosePermanents #[p1Elf])
  let worldsOk :=
    wAsk0Ok && wAsk1Ok &&
    gWDone.pending == .none &&
    (gWDone.permanentsOf p0).any (·.name == elfDef.name) &&
    (gWDone.permanentsOf p1).any (·.name == elfDef.name) &&
    (gWDone.player p0).hand.any (fun id => (gWDone.object! id).name == bearDef.name)

  forEachPlayerOk && forEachObjOk && worldsOk && replayOk #[gAsk0, gAsk1, gDone, gObj1, gWDone]

/-! ## 10. Phase 9: Unified Trigger Families, `CostSpec.bindVar?`, & `EvalEnv` Copy-Token Tie Prompting -/

#guard
  -- 10a. Migrated trigger families (watch, step, death, attack, casting, resource, enterOrAttack,
  --      modal, reflexive) execute directly via unified `Instruction` in `Game/Interpreter.lean`.
  let g0 := addPermanent (addPermanent (emptyHand afterDraw p0) bearDef p0 p0) elfDef p1 p1
  let bearId := (g0.permanentsOf p0)[0]!.id
  let elfId := (g0.permanentsOf p1)[0]!.id
  -- Watch trigger: `watchTokensEnterMayDraw` pauses on `.chooseBool`, accept draws 1.
  let gWatchAsk := g0.applyTriggeredAbility p0 (.onWatch Effect.watchTokensEnterMayDraw) (some bearId)
  let gWatchYes := mustApply gWatchAsk p0 .accept
  let watchOk :=
    (match gWatchAsk.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    (gWatchYes.player p0).hand.size == 1
  -- Step trigger: `stepDrawToTen` draws up to 10 cards via `ValueExpr.binary .max`.
  let gStep := g0.applyTriggeredAbility p0 (.onStep Effect.stepDrawToTen) (some bearId)
  let stepOk := (gStep.player p0).hand.size == 10
  -- Casting trigger: `castingPlusOneEachOther` puts +1/+1 on each other creature you control.
  let gCast0 := addPermanent g0 elfDef p0 p0
  let p0ElfId := (gCast0.permanentsOf p0).find? (·.name == elfDef.name) |>.get!.id
  let gCast1 := gCast0.applyTriggeredAbility p0 (.onCasting Effect.castingPlusOneEachOther) (some bearId)
  let castingOk :=
    (gCast1.object! p0ElfId).status.plusOnePlusOne == 1 &&
    (gCast1.object! bearId).status.plusOnePlusOne == 0
  -- Resource trigger: `resourceSecondDrawDrain` drains opponent 1 and gains 1.
  let gRes := g0.applyTriggeredAbility p0 (.onResource Effect.resourceSecondDrawDrain) (some bearId)
  let resourceOk := (gRes.player p1).life == 19 && (gRes.player p0).life == 21
  -- Enter-or-attack trigger: `enterOrAttackCreateSquirrel` creates a 1/1 green Squirrel token.
  let gEoa := g0.applyTriggeredAbility p0 (.onEnterOrAttack Effect.enterOrAttackCreateSquirrel) (some bearId)
  let eoaOk := (gEoa.permanentsOf p0).any (·.name == "Squirrel")
  -- Attack trigger: `thisAttackDrawIfPower4` draws when source power >= 4 (not at 2).
  let gAtkSmall := g0.applyTriggeredAbility p0 (.onThisAttack Effect.thisAttackDrawIfPower4) (some bearId)
  let gAtkBig := (g0.recordPutCounters bearId .plusOnePlusOne 2).applyTriggeredAbility p0
    (.onThisAttack Effect.thisAttackDrawIfPower4) (some bearId)
  let attackOk := (gAtkSmall.player p0).hand.isEmpty && (gAtkBig.player p0).hand.size == 1
  -- Death trigger: `deathDeathtouchOppSac` opens nontoken sacrifice choice for opponent.
  let gDeath := g0.applyTriggeredAbility p0 (.onDeath Effect.deathDeathtouchOppSac) (some bearId)
  let deathOk := match gDeath.pending with | .resolutionChoice q (.chooseObjects { acceptSacrificeAlias := true, .. }) => q == p1 | _ => false
  -- Modal trigger: `triggerWolfPlusOneOrTreasure` resolves mode 1 (create Treasure token).
  let gMod0 := g0.change (.pushContinuationFrame { resolvingModes := some #[1] })
  let gMod1 := gMod0.applyTriggeredAbility p0 .onCombatDamageWolfPlusOneOrTreasure (some bearId)
  let modalOk := (gMod1.permanentsOf p0).any (·.name == "Treasure")
  -- Reflexive trigger: `triggerCreateAxe true` creates Axe and queues attach reflexive trigger.
  let gRef := g0.applyTriggeredAbility p0 .onEnterCreateAxeAttach (some bearId)
  let reflexiveOk :=
    (gRef.permanentsOf p0).any (·.name == "Axe") &&
    match gRef.pending with | .chooseTargets q => q == p0 | _ => false
  -- Prevent unused binding warning on `elfId` by checking opponent creature untouched.
  let oppOk := (gCast1.object! elfId).status.plusOnePlusOne == 0
  watchOk && stepOk && castingOk && resourceOk && eoaOk && attackOk && deathOk &&
    modalOk && reflexiveOk && oppOk &&
    replayOk #[gWatchAsk, gWatchYes, gStep, gCast1, gRes, gEoa, gAtkSmall, gAtkBig, gDeath, gMod1, gRef]

#guard
  -- 10b. `CostSpec.bindVar?` binds cost-paid power into `stepEnv` for an activated ability
  --      that sacrifices a creature and gains life equal to the sacrificed creature's power.
  let sacGainCard : CardDef := {
    name := "Phase9 Sac Altar"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { CostSpec.sacrificeCreature with bindVar? := some ⟨0⟩ }
      effect := { body := Instruction.gainLife (.stepMetric .sumPower ⟨0⟩) }
    }]
  }
  let bigBear : CardDef := { bearDef with name := "Phase9 Big Bear", power := some (.fixed 5), toughness := some (.fixed 5) }
  let g0 := addPermanent (addPermanent (emptyHand afterDraw p0) sacGainCard p0 p0) bigBear p0 p0
  let altarId := (g0.permanentsOf p0).find? (·.name == "Phase9 Sac Altar") |>.get!.id
  let bigId := (g0.permanentsOf p0).find? (·.name == "Phase9 Big Bear") |>.get!.id
  let gAct := mustApply g0 p0 (.activate altarId 0)
  let gPaid := mustApply gAct p0 (.choosePermanents #[bigId])
  let gRes := passBoth gPaid
  let bindCostOk :=
    !gRes.battlefield.any (·.id == bigId) &&
    (gRes.player p0).life == 25 &&
    replayOk #[gAct, gPaid, gRes]

  -- 10c. `EvalEnv` copy-token tie prompting (`chooseObjects` `.createTokenCopy`):
  --      Copying the creature you control with the greatest power when two 2/2 creatures tie
  --      pauses on `chooseObjects` and creates a copy of the player's chosen creature.
  let bearA : CardDef := { bearDef with name := "Tied Bear Alpha" }
  let bearB : CardDef := { bearDef with name := "Tied Bear Beta" }
  let copyGreatest : Effect := {
    body := Instruction.createTokens
      (.copyOf (.extremum .max .power
        (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))) #[])
      (.const 1)
  }
  let gTie0 := addPermanent (addPermanent (emptyHand afterDraw p0) bearA p0 p0) bearB p0 p0
  let idB := (gTie0.permanentsOf p0).find? (·.name == "Tied Bear Beta") |>.get!.id
  let gTieAsk := gTie0.applyEffect p0 copyGreatest #[]
  let tieAskOk := match gTieAsk.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .createTokenCopy .., .. }) => q == p0 && ids.size == 2
    | _ => false
  let gTieDone := mustApply gTieAsk p0 (.choosePermanents #[idB])
  let betaCount := ((gTieDone.permanentsOf p0).filter (·.name == "Tied Bear Beta")).size
  let alphaCount := ((gTieDone.permanentsOf p0).filter (·.name == "Tied Bear Alpha")).size
  let copyTieOk :=
    tieAskOk && gTieDone.pending == .none &&
    betaCount == 2 && alphaCount == 1 &&
    replayOk #[gTieAsk, gTieDone]

  bindCostOk && copyTieOk

end Mtg.Engine.Tests.InterpreterSuite
end
