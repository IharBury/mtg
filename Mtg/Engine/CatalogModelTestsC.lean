import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common

/-!
# Catalog cards: abilities that used to have no effect (Part C)

Game-state checks for triggered ability resolutions (part 2), life loss,
damage sources, copies, flashback, and kicker.
-/

namespace Mtg.Engine.CatalogModelTestsC

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def treasures (g : Game) (p : PlayerId) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.hasSubtype o .treasure)).size

private def pick (g : Game) (ids : Array ObjectId) : Game := mustApply g me (.choosePermanents ids)

private def idOf (g : Game) (name : String) : ObjectId := (namedPermanent g name).id

private def tapFor (g : Game) (name : String) (m : ManaType) : Game :=
  mustApply g me (.tapForMana (idOf g name) m)

private def onlyLib (g : Game) (cards : Array CardDef) : Game :=
  let g := emptyLibrary g me
  cards.foldl (fun g c => addToLibraryTop g c me) g

private def fireTrigger (g : Game) (name : String) (idx : Nat := 0) : Game :=
  let o := namedPermanent g name
  (g.putTriggeredAbilityOnStack me o o.printed.triggeredAbilities[idx]! "test trigger").promptTriggerTargetsIfNeeded

/-- Saruman's second-spell ability after the opponent's library is only
Banishing Light under Lightning Bolt. The spell's mana value is 1. -/
def sarumanMilled : Game :=
  let g := addPermanent afterDraw sarumanOfManyColors me me
  let g := addToGraveyard g lightningBolt me
  let causeBoltId := (g.player me).graveyard.back!
  let g := emptyLibrary g opp
  let g := addToLibraryTop (addToLibraryTop g banishingLight opp) lightningBolt opp
  let sar := namedPermanent g "Saruman of Many Colors"
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot sar) me
    (spec := {
      triggeredAbility := some .onCastSecondSpellMillThenCopy
      sourceId := some sar.id
      triggerCauseId := some causeBoltId }))
  passBoth g

def gyNamed? (g : Game) (p : PlayerId) (name : String) : Option ObjectId :=
  (g.player p).graveyard.find? (fun id => (g.object! id).name == name)

/- Saruman mills, then a reflexive ability targets an opponent's
enchantment, instant, or sorcery of equal or lesser mana value. The copy
is optional. -/
#guard
  match sarumanMilled.stack.back?, gyNamed? sarumanMilled opp "Lightning Bolt",
      gyNamed? sarumanMilled opp "Banishing Light" with
  | some entry, some boltId, some lightId =>
    match sarumanMilled.findObject? entry.objectId with
    | some obj =>
      match obj.abilityEffect with
      | some eff =>
        let legal := sarumanMilled.legalTargetsForSpec me eff.targetSpec
        legal.contains (Target.card boltId) && !legal.contains (Target.card lightId) &&
          (match sarumanMilled.pending with | .chooseTargets _ => true | _ => false)
      | none => false
    | none => false
  | _, _, _ => false
#guard
  match gyNamed? sarumanMilled opp "Lightning Bolt" with
  | some boltId =>
    let g := mustApply sarumanMilled me (.target (Target.card boltId))
    let g := passBoth g
    let offered :=
      match g.pending with
      | .resolutionChoice _ (.castDuringResolution { cleanup := .ceaseCopy, .. }) => true
      | _ => false
    let g := mustApply g me .decline
    offered && inExile g "Lightning Bolt" &&
      !g.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt") &&
      g.log.any (fun s => mentions s "ceases to exist")
  | none => false
#guard
  match gyNamed? sarumanMilled opp "Lightning Bolt" with
  | some boltId =>
    let g := mustApply sarumanMilled me (.target (Target.card boltId))
    let g := passBoth g
    let g := mustApply g me .accept
    g.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt" && o.zone == .stack) &&
      inExile g "Lightning Bolt" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)
  | none => false
#guard
  let g := addPermanent afterDraw sarumanOfManyColors me me
  let g := emptyLibrary g opp
  let g := g.applyTriggeredAbility me .onCastSecondSpellMillThenCopy
    (some (idOf g "Saruman of Many Colors"))
  g.stack.isEmpty && g.pending == .none

/- Sauron may discard a hand, including an empty one, to draw four cards. -/
#guard
  let g := addPermanent afterDraw sauronTheDarkLord me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me (.onRingTemptsMayDiscardDraw 4)
    (some (idOf g "Sauron, the Dark Lord"))
  let g := mustApply g me .decline
  handSize g me == before &&
    g.log.any (fun s => mentions s "does not discard")
#guard
  let g := addPermanent afterDraw sauronTheDarkLord me me
  let g := emptyHand g me
  let g := g.applyTriggeredAbility me (.onRingTemptsMayDiscardDraw 4)
    (some (idOf g "Sauron, the Dark Lord"))
  let g := mustApply g me .accept
  handSize g me == 4 && g.log.any (fun s => mentions s "discards 0")

/- Balin may discard the hand and draw that many. An enduring story makes
him deal that much damage to each opponent. -/
#guard
  let g := addPermanent afterDraw balinLoremaster me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf")
    (some (idOf g "Balin, Loremaster"))
  let g := mustApply g me .decline
  handSize g me == before && life g opp == 20
#guard
  let g := addPermanent afterDraw balinLoremaster me me
  let n := handSize g me
  let g := g.record (GameEvent.gainedDesignation g.turnNumber me .enduringStory
    (cause := some (.gameRule .staticAbility)))
  let g := g.applyTriggeredAbility me (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf")
    (some (idOf g "Balin, Loremaster"))
  let g := mustApply g me .accept
  handSize g me == n && life g opp + (n : Int) == 20

/- Witch-king of Angmar sacrifices only a creature that dealt combat damage
to you, then the Ring tempts you. -/
#guard
  let g := addPermanent afterDraw witchKingOfAngmar me me
  let g := addPermanent (addPermanent g grizzlyBears opp opp) grayOgre opp opp
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot bears) me 2 true
    (cause := .turnBased (.dealCombatDamage false)))
  let g := g.applyTriggeredAbility me .onCombatDamageToYouSacRingTempts
    (some (idOf g "Witch-king of Angmar"))
  !onBattlefield g "Grizzly Bears" && onBattlefield g "Gray Ogre" &&
    (g.player me).theRingAbilities == 1 && g.pending == .none
#guard
  let g := addPermanent afterDraw witchKingOfAngmar me me
  let g := addPermanent (addPermanent g grizzlyBears opp opp) grayOgre opp opp
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot bears) me 2 true
    (cause := .turnBased (.dealCombatDamage false)))
  let g := g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot ogre) me 2 true
    (cause := .turnBased (.dealCombatDamage false)))
  let g := g.applyTriggeredAbility me .onCombatDamageToYouSacRingTempts
    (some (idOf g "Witch-king of Angmar"))
  let choosing :=
    match g.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, acceptSacrificeAlias := true, autoResolveOnSingle := true, .. }) =>
      p == opp && g.topInterp?.any (·.ctx.controller == me) &&
        ids.contains (idOf g "Grizzly Bears") &&
        ids.contains (idOf g "Gray Ogre")
    | _ => false
  let waiting := (g.player me).theRingAbilities == 0
  let g := mustApply g opp (.choosePermanents #[idOf g "Gray Ogre"])
  choosing && waiting &&
    !onBattlefield g "Gray Ogre" && onBattlefield g "Grizzly Bears" &&
    (g.player me).theRingAbilities == 1

/- Gandalf, Party Guest may cast an instant or sorcery from hand whose mana
value is at most twice the legendary Wizards you control. -/
#guard
  let g := addToHand (addToHand (addPermanent afterDraw gandalfPartyGuest me me) shock me)
    confusticateAndBebother me
  let g := g.applyTriggeredAbility me .onYourBeginCombatCastInstantSorceryFromHand
    (some (idOf g "Gandalf, Party Guest"))
  let offered :=
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
      eligible.contains (handObj g me "Shock").id &&
        !eligible.any (fun id => (g.object! id).name == "Confusticate and Bebother")
    | _ => false
  let g := mustApply g me .decline
  offered && inHand g me "Shock" && inHand g me "Confusticate and Bebother"
#guard
  let g := addToHand (addToHand (addPermanent afterDraw gandalfPartyGuest me me) shock me)
    confusticateAndBebother me
  let g := g.applyTriggeredAbility me .onYourBeginCombatCastInstantSorceryFromHand
    (some (idOf g "Gandalf, Party Guest"))
  let g := mustApply g me (.choosePermanents #[(handObj g me "Shock").id])
  g.objects.any (fun o => o.name == "Shock" && o.zone == .stack) &&
    inHand g me "Confusticate and Bebother" &&
    (match g.pending with | .chooseTargets _ => true | _ => false)

/- Glamdring may cast an instant or sorcery whose mana value is at most the
combat damage. -/
#guard
  let g := addToHand (addToHand (addPermanent afterDraw glamdring me me) shock me)
    hithlainKnots me
  let g := g.applyTriggeredAbility me .onEquippedCombatDamageCastInstantSorcery
    (some (idOf g "Glamdring")) (lastKnownPower := some 1)
  match g.pending with
  | .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
    eligible.contains (handObj g me "Shock").id &&
      !eligible.any (fun id => (g.object! id).name == "Hithlain Knots")
  | _ => false

/-- Aragorn's red-spell trigger aimed at a third player. -/
def aragornDamagesLiliana : Game :=
  let liliana : Player := { id := ⟨2⟩, name := "Liliana" }
  let g := afterDraw.change (.addPlayer liliana)
  let g := addPermanent g aragornTheUniter ⟨0⟩ ⟨0⟩
  g.applyTriggeredAbility ⟨0⟩ (.onCastColorDamageOpponent .red 3)
    (some (idOf g "Aragorn, the Uniter")) #[Target.player ⟨2⟩]

/- Aragorn deals 3 damage to the targeted opponent, not to every opponent. -/
#guard
  life aragornDamagesLiliana ⟨2⟩ == 17 && life aragornDamagesLiliana ⟨1⟩ == 20

/- Gandalf, Shadow's Foe exiles lands you control, not creatures. -/
#guard
  let g := addPermanent (addPermanent afterDraw gandalfShadowSFoe me me) forest me me
  let g := addPermanent g grizzlyBears me me
  let legal := g.legalTargetsForSpec me
    TriggeredAbility.onEnterExileLandsThenReturnTapped.effect.targetSpec
  let forestOk := legal.contains (Target.permanent (idOf g "Forest"))
  let bearOk := legal.contains (Target.permanent (idOf g "Grizzly Bears"))
  let g := g.applyTriggeredAbility me .onEnterExileLandsThenReturnTapped
    (some (idOf g "Gandalf, Shadow's Foe")) #[Target.permanent (idOf g "Forest")]
  forestOk && !bearOk && onBattlefield g "Forest" &&
    (namedPermanent g "Forest").status.tapped && onBattlefield g "Grizzly Bears"

/- Dáin creates an Axe, then a reflexive ability attaches it to a creature
you choose. -/
#guard
  let g := addPermanent (addPermanent afterDraw dainIronfoot me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onEnterCreateAxeAttach
    (some (idOf g "Dáin Ironfoot"))
  let waiting :=
    match g.pending with
    | .chooseTargets _ => (namedPermanent g "Axe").attachedTo.isNone
    | _ => false
  let g := mustApply g me (.target (Target.permanent (idOf g "Grizzly Bears")))
  let g := passBoth g
  waiting && (namedPermanent g "Axe").attachedTo == some (idOf g "Grizzly Bears")

/- Goblin Plate Mail attaches to the Army that was just amassed. -/
#guard
  let g := addPermanent afterDraw goblinPlateMail me me
  let (g, old) := g.createToken me Game.goblinArmyToken
  let (g, newer) := g.createToken me Game.goblinArmyToken
  let g := g.applyTriggeredAbility me (.onEnterAmassThenAttach 1)
    (some (idOf g "Goblin Plate Mail"))
  let g := g.addPlusOnePlusOneTo old 1
  let g := mustApply g me (.choosePermanents #[newer.id])
  (namedPermanent g "Goblin Plate Mail").attachedTo == some newer.id &&
    (g.object! newer.id).status.plusOnePlusOne == 1 &&
    (g.object! old.id).status.plusOnePlusOne == 1

/- Agent Maria Hill's teamwork trigger puts a +1/+1 counter through the
counter action and draws. -/
#guard
  let g := addPermanent afterDraw agentMariaHill me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me .onTappedForTeamworkPlusOneAndDraw
    (some (idOf g "Agent Maria Hill"))
  (namedPermanent g "Agent Maria Hill").status.plusOnePlusOne == 1 &&
    g.gotPlusOneThisTurn (namedPermanent g "Agent Maria Hill").id &&
    handSize g me == before + 1

/- Claim the Kingdom's landfall puts a +1/+1 counter through the counter
action and a plan counter on the enchantment. -/
#guard
  let g := addPermanent (addPermanent afterDraw claimTheKingdom me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onLandYouControlEntersPlusOneAndPlan
    (some (idOf g "Claim the Kingdom")) #[Target.permanent (idOf g "Grizzly Bears")]
  g.gotPlusOneThisTurn (namedPermanent g "Grizzly Bears").id &&
    (namedPermanent g "Claim the Kingdom").status.plan == 1

/- Political Triumph's completed Plan puts +1/+1 counters through the
counter action. -/
#guard
  let g := addPermanent (addPermanent afterDraw politicalTriumph me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onFourthPlanDrawPlusOneEach
    (some (idOf g "Political Triumph"))
  !onBattlefield g "Political Triumph" &&
    g.gotPlusOneThisTurn (namedPermanent g "Grizzly Bears").id

/- Doom Reigns Supreme drains with the life actions, and its reflexive
ability may cast up to two of the exiled cards. -/
#guard
  let g := addPermanent (addPermanent afterDraw doomReignsSupreme me me) hYDRATroopers me me
  let g := g.applyTriggeredAbility me (.onVillainYouControlEntersDrainAndPlan 1)
    (some (idOf g "Doom Reigns Supreme"))
  life g opp == 19 && life g me == 21 &&
    g.loggedLifeGained me == 1 &&
    (namedPermanent g "Doom Reigns Supreme").status.plan == 1 &&
    g.log.any (fun s => mentions s "gains 1 life")
#guard
  let g := addPermanent afterDraw doomReignsSupreme me me
  let g := emptyLibrary g opp
  let g := addToLibraryTop g grizzlyBears opp
  let g := addToLibraryTop g mountain opp
  let g := addToLibraryTop g forest opp
  let g := addToLibraryTop g lightningBolt opp
  let g := addToLibraryTop g shock opp
  let g := g.applyTriggeredAbility me .onFifthPlanExileTopCast
    (some (idOf g "Doom Reigns Supreme"))
  let g := passBoth (mustApply g me (.target (Target.player opp)))
  let shock := g.objects.find? (fun o => o.zone == .exile && o.name == "Shock")
  let offered :=
    match shock, g.pending with
    | some s, .resolutionChoice _ (.castDuringResolution { eligible, cleanup := .multiExile left, .. }) =>
      left == 2 && eligible.contains s.id &&
        !eligible.any (fun id => (g.object! id).name == "Mountain")
    | _, _ => false
  let g := mustApply g me .decline
  offered && inExile g "Shock" &&
    !g.objects.any (fun o => o.name == "Shock" && o.zone == .stack) &&
    !(g.objects.any (fun o => o.zone == .exile && (g.playPermission o).isSome))

/- Absorbing Man copies an artifact, non-Aura enchantment, or land, and may
copy nothing. -/
#guard
  let g := addPermanent (addPermanent afterDraw absorbingMan me me) forest me me
  let g := addPermanent g grizzlyBears me me
  let legal := g.legalTargetsForSpec me
    Effect.stepCopyAbsorbingMan.targets (some (idOf g "Absorbing Man"))
  let forestOk := legal.contains (Target.permanent (idOf g "Forest"))
  let bearOk := legal.contains (Target.permanent (idOf g "Grizzly Bears"))
  let g := g.applyTriggeredAbility me (.onStep Effect.stepCopyAbsorbingMan)
    (some (idOf g "Absorbing Man")) #[Target.permanent (idOf g "Forest")]
  let copied := namedPermanent g "Absorbing Man"
  forestOk && !bearOk && g.isLand copied && !copied.printed.isLand &&
    g.name copied == "Absorbing Man" &&
    g.power copied == 4 && g.hasVigilance copied
#guard
  let g := addPermanent afterDraw absorbingMan me me
  let g := g.applyTriggeredAbility me (.onStep Effect.stepCopyAbsorbingMan)
    (some (idOf g "Absorbing Man"))
  !g.isLand (namedPermanent g "Absorbing Man") &&
    g.log.any (fun s => mentions s "doesn't become a copy")

/- Taskmaster can copy a creature card in a graveyard, and that copy's type
line is Human Mercenary Villain. -/
#guard
  let g := addPermanent afterDraw taskmasterMercenaryMimic me me
  let g := addToGraveyard g grizzlyBears opp
  let bear :=
    (g.player opp).graveyard.find? (fun id => (g.object! id).name == "Grizzly Bears")
  match bear with
  | some bearId =>
    let g := g.applyTriggeredAbility me (.onStep Effect.stepCopyTaskmaster)
      (some (idOf g "Taskmaster, Mercenary Mimic")) #[Target.card bearId]
    let tm := namedPermanent g "Taskmaster, Mercenary Mimic"
    tm.name == "Taskmaster, Mercenary Mimic" &&
      g.subtypes tm == #[.human, CardSubtype.ofName "Mercenary", .villain] &&
      !(g.subtypes tm).contains .bear && g.power tm == 2
  | none => false

/- Mister Hyde's upkeep ability asks which mode to use. -/
#guard
  let g := addPermanent afterDraw misterHydeMonsterWithin me me
  let g := g.applyTriggeredAbility me (.onStep Effect.stepHydeChoose)
    (some (idOf g "Mister Hyde, Monster Within"))
  let choosing :=
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.mode (.interp ..) #[0, 1] _)) => true
    | _ => false
  let g := mustApply g me (.chooseMode 0)
  choosing && (namedPermanent g "Mister Hyde, Monster Within").status.plusOnePlusOne == 1

/- The Mind Stone, once harnessed, blinks another nonland you control. -/
#guard
  let g := addPermanent afterDraw theMindStone me me
  let stone := namedPermanent g "The Mind Stone"
  let g := g.record (GameEvent.designation g.turnNumber (g.snapshot stone) .harnessed true
    (cause := .oneShotEffect none (some stone.id) (some me)))
  let g := addPermanent (addPermanent g forest me me) grizzlyBears me me
  let legal := g.legalTargetsForSpec me
    Effect.stepHarnessedFlicker.targets
    (some (idOf g "The Mind Stone"))
  let bearOk := legal.contains (Target.permanent (idOf g "Grizzly Bears"))
  let landOk := legal.contains (Target.permanent (idOf g "Forest"))
  let selfOk := legal.contains (Target.permanent (idOf g "The Mind Stone"))
  let bear := idOf g "Grizzly Bears"
  let g := g.applyTriggeredAbility me (.onStep Effect.stepHarnessedFlicker)
    (some (idOf g "The Mind Stone")) #[Target.permanent bear]
  bearOk && !landOk && !selfOk && onBattlefield g "Grizzly Bears" &&
    (namedPermanent g "The Mind Stone").linkedExile.isEmpty &&
    g.log.any (fun s => mentions s "exiled, then returned")

/- Hellcat's dies ability finds her after the zone change. -/
#guard
  let g := addPermanent afterDraw hellcatUndyingVigilante me me
  let old := idOf g "Hellcat, Undying Vigilante"
  let g := g.destroyPermanent (namedPermanent g "Hellcat, Undying Vigilante")
  let g := g.applyTriggeredAbility me (.onDeath Effect.deathHellcatReturn) (some old)
  onBattlefield g "Hellcat, Undying Vigilante" &&
    (namedPermanent g "Hellcat, Undying Vigilante").status.plusOnePlusOne == 1 &&
    g.hasHaste (namedPermanent g "Hellcat, Undying Vigilante")

/- Enchanted River's Grasp taps the enchanted creature and removes every counter. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) enchantedRiverSGrasp me me
  let g := equip g "Enchanted River's Grasp" "Grizzly Bears"
  let host := namedPermanent g "Grizzly Bears"
  let g := ((g.recordPutCounters host.id .plusOnePlusOne 2).recordPutCounters host.id .stun 1).recordPutCounters host.id .minusOneMinusOne 1
  let g := passBoth (fireTrigger g "Enchanted River's Grasp")
  let h := namedPermanent g "Grizzly Bears"
  h.status.tapped && h.status.plusOnePlusOne == 0 && h.status.stun == 0 &&
    h.status.minusOneMinusOne == 0

/- Desert Were-Worm untaps attackers and schedules another combat phase. -/
#guard
  let g := addPermanent afterDraw desertWereWorm me me
  let w := namedPermanent g "Desert Were-Worm"
  let g := setTapped (g.markAttacking w.id) w.id true
  let g := passBoth (fireTrigger g "Desert Were-Worm")
  !(namedPermanent g "Desert Were-Worm").status.tapped && g.additionalCombatPhases == 1

/- Celebrate the Mountain-king exiles up to one nonland each opponent controls. -/
#guard
  let g := addPermanent (addPermanent afterDraw mountain opp opp) grizzlyBears opp opp
  let g := addPermanent g celebrateTheMountainKing me me
  let g := fireTrigger g "Celebrate the Mountain-king"
  let g := passBoth (mustApply g me (.target (.permanent (idOf g "Grizzly Bears"))))
  inExile g "Grizzly Bears" && onBattlefield g "Mountain"

/- Bejeweled Warg's combat-damage trigger is a real mode choice. -/
#guard
  let g := addPermanent afterDraw bejeweledWarg me me
  let g := fireTrigger g "Bejeweled Warg"
  let g := mustApply g me (.chooseMode 0)
  let g := passBoth (mustApply g me (.target (.permanent (idOf g "Bejeweled Warg"))))
  counters g "Bejeweled Warg" == 1 && treasures g me == 0
#guard
  let g := addPermanent afterDraw bejeweledWarg me me
  let g := fireTrigger g "Bejeweled Warg"
  let g := passBoth (mustApply g me (.chooseMode 1))
  counters g "Bejeweled Warg" == 0 && treasures g me == 1

/- Bilbo, Thief in the Night may cast an artifact, instant, or sorcery from
the graveyard, paying its cost. Instants and sorceries are exiled instead
of going to the graveyard. Creatures are not offered. -/
#guard
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard g shock me
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let g := mustApply g me .decline
  inGraveyard g me "Shock" && g.stack.isEmpty
#guard
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard (addToGraveyard g shock me) grizzlyBears me
  let g := withMana g me .red 1
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let shockId := (graveyardObj g me "Shock").id
  let offered :=
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible := ids, filter := .fromGraveyardArtifactInstantOrSorcery, .. }) =>
      ids.contains shockId && !ids.any (fun id => (g.object! id).name == "Grizzly Bears")
    | _ => false
  let g := mustApply g me (.cast shockId)
  let g := mustApply g me (.target (.player opp))
  let g := passBoth (mustApply g me .pay)
  offered && inExile g "Shock" && !inGraveyard g me "Shock" && life g opp == 18
#guard
  let before := handSize afterDraw me
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard g nightsWhisper me
  let g := withMana g me .black 1
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let g := mustApply g me (.cast (graveyardObj g me "Night's Whisper").id)
  let g := passBoth (mustApply g me .pay)
  inExile g "Night's Whisper" && handSize g me == before + 2 && life g me == 18
#guard
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard g wayfarersBauble me
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let g := passBoth (mustApply g me (.cast (graveyardObj g me "Wayfarer's Bauble").id))
  onBattlefield g "Wayfarer's Bauble" && !inExile g "Wayfarer's Bauble"

/- Elven Raft-Steerer's landfall is modal: tap an opponent's creature or untap
yours. -/
#guard
  let g := addPermanent (addPermanent afterDraw elvenRaftSteerer me me) grizzlyBears opp opp
  let g := fireTrigger g "Elven Raft-Steerer"
  let g := mustApply g me (.chooseMode 0)
  let g := passBoth (mustApply g me (.target (.permanent (theirs g "Grizzly Bears").id)))
  (theirs g "Grizzly Bears").status.tapped

/- Bilbo, Unexpected Adventurer returns a nonland permanent card with mana
value 3 or less from any graveyard under its owner's control. -/
#guard
  let g := addPermanent afterDraw bilboUnexpectedAdventurer me me
  let g := addToGraveyard g grizzlyBears opp
  let g := fireTrigger g "Bilbo, Unexpected Adventurer"
  let card := graveyardObj g opp "Grizzly Bears"
  let g := passBoth (mustApply g me (.target (.card card.id)))
  (theirs g "Grizzly Bears").isOnBattlefield

/- Mirkwood Meditator's landfall is optional. -/
#guard
  let g := fireTrigger (addPermanent afterDraw mirkwoodMeditator me me) "Mirkwood Meditator"
  let g := passBoth g
  let g := mustApply g me .decline
  (g.setBasePT (namedPermanent g "Mirkwood Meditator")).isNone

/- Mirkwood Nurturer may return any other permanent you control. Choosing
nothing returns nothing and adds no counter. -/
#guard
  let g := addPermanent (addPermanent afterDraw mirkwoodNurturer me me) murmuringVolume me me
  let g := fireTrigger g "Mirkwood Nurturer"
  let g := passBoth (mustApply g me (tgt g "Murmuring Volume"))
  inHand g me "Murmuring Volume" && counters g "Mirkwood Nurturer" == 1
#guard
  let g := addPermanent (addPermanent afterDraw mirkwoodNurturer me me) murmuringVolume me me
  let g := fireTrigger g "Mirkwood Nurturer"
  let n := g.log.size
  let g := passBoth (mustApply g me .decline)
  onBattlefield g "Murmuring Volume" && counters g "Mirkwood Nurturer" == 0 &&
    !(g.log.extract n g.log.size).any (fun s => mentions s "is returned") &&
    !(g.log.extract n g.log.size).any (fun s => mentions s "The target is no longer legal")

/- Boughside Wanderers: the player chooses a permanent card among the top
four; the rest go to the bottom. -/
#guard
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop afterDraw shock me) grizzlyBears me) hillGiant me
  let g := addPermanent g boughsideWanderers me me
  let g := passBoth (fireTrigger g "Boughside Wanderers")
  let bears := (g.player me).library.find? (fun id => (g.object! id).name == "Grizzly Bears")
  let shockId := (g.player me).library.find? (fun id => (g.object! id).name == "Shock")
  let rejected := match shockId with
    | some id => (match g.apply me (.choosePermanents #[id]) with | .error _ => true | .ok _ => false)
    | none => false
  let g := mustApply g me (.choosePermanents #[bears.getD ⟨0⟩])
  rejected && inHand g me "Grizzly Bears" &&
    ((g.player me).library[0]?.any (fun id => ["Shock", "Hill Giant"].contains (g.object! id).name) ||
     (g.player me).library[1]?.any (fun id => ["Shock", "Hill Giant"].contains (g.object! id).name))

/- Gandalf, Goblins' Bane deals damage (not life loss) to each opponent. -/
#guard
  let g := fireTrigger (addPermanent afterDraw gandalfGoblinsBane me me) "Gandalf, Goblins' Bane"
  let g := passBoth g
  life g opp == 19 && g.loggedNoncombatDamage opp

/- The Black Arrow destroys a Dragon it damaged, but not another creature. -/
#guard
  let g := addPermanent (addPermanent afterDraw theBlackArrow me me) smaugWickedWorm opp opp
  let g := fireTrigger g "The Black Arrow"
  let g := passBoth (mustApply g me (.target (.permanent (theirs g "Smaug, Wicked Worm").id)))
  !g.objects.any (fun o => o.name == "Smaug, Wicked Worm" && o.isOnBattlefield)
#guard
  let g := addPermanent (addPermanent afterDraw theBlackArrow me me) hillGiant opp opp
  let g := fireTrigger g "The Black Arrow"
  let g := passBoth (mustApply g me (.target (.permanent (theirs g "Hill Giant").id)))
  (theirs g "Hill Giant").isOnBattlefield

/-! ## Life loss -/

/- The Master of Lake-town: damage and paying life are losses of life; that
player mills that many. -/
#guard
  let g := addPermanent afterDraw theMasterOfLakeTown me me
  let lib := (g.player opp).library.size
  let g := settle (castFra g lightningBolt [.target (.player opp)])
  (g.player opp).library.size == lib - 3
#guard
  let g := addPermanent (addPermanent afterDraw theMasterOfLakeTown me me) mountDoom me me
  let lib := (g.player me).library.size
  let g := settle (tapFor g "Mount Doom" (.colored .black))
  (g.player me).library.size == lib - 1

/-! ## Damage sources -/

/- Hawkeye, Young Avenger adds his power to noncombat damage a source you
control deals to an opponent, here from Stone-Giant's activated ability. -/
#guard
  let g := addPermanent (addPermanent afterDraw hawkeyeYoungAvenger me me) stoneGiantOfHighPass me me
  let g := addPermanent g murmuringVolume me me
  let g := activateNamed g "Stone-Giant of High Pass" "4 damage" [.target (.player opp)]
  let g := resolved (pick g #[idOf g "Murmuring Volume"])
  life g opp == 20 - 4 - power g "Hawkeye, Young Avenger"
/- It doesn't add to damage dealt to your own permanents. -/
#guard
  let g := addPermanent (addPermanent afterDraw hawkeyeYoungAvenger me me) crawWurm me me
  let g := resolved (castFra g shock [tgt g "Craw Wurm"])
  (namedPermanent g "Craw Wurm").status.damage == 2

/-! ## Copies -/

/- Photon Blast Barrage copies itself X times when cast; each copy may get a
new target. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears opp opp) hillGiant opp opp
  let g := castFra g photonBlastBarrage [.chooseX 2, tgt g "Grizzly Bears"]
  let g := passBoth g
  let offered := match g.pending with
    | .resolutionChoice _ (.retargetStackObjects cs ..) => cs.size == 2
    | _ => false
  let g := mustApply g me (.choosePermanents #[(theirs g "Hill Giant").id])
  let g := settle (mustApply g me .decline)
  offered && !onBattlefield g "Grizzly Bears" && (theirs g "Hill Giant").status.damage == 1

/-! ## Flashback -/

/- A countered flashback spell is exiled instead of going to the graveyard
(CR 702.34a). -/
#guard
  let g := everyColor (addToGraveyard afterDraw tidingsOfWar me) me
  let g := mustApply g me (.cast (graveyardObj g me "Tidings of War").id)
  let g := mustApply g me .pay
  let spell := (g.stack.back?.map (·.objectId)).getD ⟨0⟩
  let g := g.counterStackSpell spell
  inExile g "Tidings of War" && !inGraveyard g me "Tidings of War"

/-! ## Kicker changes targets -/

/- The Eagles Are Coming! targets a creature you own, even one an opponent
controls; kicked, it targets any number of them. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me opp) hillGiant opp me
  let g := resolved (castFra g theEaglesAreComing [.announceKicker false, tgt g "Grizzly Bears"])
  inHand g me "Grizzly Bears" &&
    g.delayedTriggers.any (fun dt => dt.controller == me &&
      dt.kind == .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 1 })
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me opp) hillGiant opp me
  castRejected g theEaglesAreComing [.announceKicker false, tgt g "Hill Giant"]
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) hillGiant me me
  let g := resolved (castFra g theEaglesAreComing
    [.announceKicker true, .targets #[perm g "Grizzly Bears", perm g "Hill Giant"]])
  inHand g me "Grizzly Bears" && inHand g me "Hill Giant" &&
    g.delayedTriggers.any (fun dt => dt.controller == me &&
      dt.kind == .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 2 })

/- Galadriel's Dismissal kicked targets a player, and each creature that
player controls phases out. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears opp opp) hillGiant opp opp
  let g := resolved (castFra g galadrielSDismissal [.announceKicker true, .target (.player opp)])
  let phased (n : String) := g.objects.any (fun o => o.name == n && o.zone == .battlefield && o.status.phasedOut)
  phased "Grizzly Bears" && phased "Hill Giant"

def shuffledSince (before : Nat) (g : Game) : Bool :=
  (g.log.extract before g.log.size).any (fun s => mentions s "shuffles")

/- A library search is the player's choice. Declining finds nothing and still
shuffles; Old Thrush's optional search does not shuffle when declined. -/
#guard
  let g0 := addToLibraryTop afterDraw forest me
  let n := g0.log.size
  let g := g0.beginLibrarySearch me isBasicLandCard "a basic land card" .topAfterShuffle
    (optional := true)
  let g := mustApply g me .decline
  !shuffledSince n g &&
    (g.player me).library.any (fun id => (g.object! id).name == "Forest") &&
    g.log.any (fun s => mentions s "doesn't search")
#guard
  let g := addToLibraryTop afterDraw forest me
  let fid := (g.player me).library.back!
  let g := g.beginLibrarySearch me isBasicLandCard "a basic land card" .topAfterShuffle
    (optional := true)
  let g := mustApply g me .accept
  let g := mustApply g me (.choosePermanents #[fid])
  (g.player me).library.back? == some fid &&
    g.log.any (fun s => mentions s "on top of their library")

/- Troop of Ponies: the first chosen basic enters tapped, the second goes to hand. -/
#guard
  let g := onlyLib afterDraw #[plains, forest]
  let g := applyIdle (g.applyAbilityEffect me Effect.searchTwoBasicsSplit #[])
  let plainsBf := g.battlefield.any (fun o => o.name == "Plains" && o.status.tapped)
  plainsBf && inHand g me "Forest"

/- Elven Passage untaps the found land only when an Elf is beheld. -/
#guard
  let g := onlyLib afterDraw #[forest]
  let g := applyIdle (g.applyAbilityEffect me Effect.searchBasicBeholdElfUntap #[])
  (namedPermanent g "Forest").status.tapped &&
    g.log.any (fun s => mentions s "does not behold")
#guard
  let g := addPermanent afterDraw llanowarElves me me
  let g := onlyLib g #[forest]
  let g := applyIdle (applyIdle (g.applyAbilityEffect me Effect.searchBasicBeholdElfUntap #[]))
  !(namedPermanent g "Forest").status.tapped &&
    g.log.any (fun s => mentions s "beholds a Elf")

/- Last Light shuffles only when the library is searched. -/
#guard
  let g0 := addToHand afterDraw smaugWickedWorm me
  let n := g0.log.size
  let g := g0.beginLibrarySearch me (fun c => c.hasSubtype .dragon) "a Dragon card"
    (.battlefield false) (alsoHand := true)
  let g := mustApply g me .decline
  let g := mustApply g me (.choosePermanents #[(handObj g me "Smaug, Wicked Worm").id])
  onBattlefield g "Smaug, Wicked Worm" && !shuffledSince n g
#guard
  let g0 := onlyLib afterDraw #[smaugWickedWorm]
  let n := g0.log.size
  let g := applyIdle (applyIdle (g0.beginLibrarySearch me (fun c => c.hasSubtype .dragon) "a Dragon card"
    (.battlefield false) (alsoHand := true)))
  onBattlefield g "Smaug, Wicked Worm" && shuffledSince n g

/- Outside the declare blockers step, sneak can't be used. -/
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := withMana (addToHand g elektraDaughterOfTheHand me) me .black 3
  match g.apply me (.castWithSneak (handObj g me "Elektra, Daughter of the Hand").id
      (idOf g "Grizzly Bears")) with
  | .error _ => true
  | .ok _ => false

end Mtg.Engine.CatalogModelTestsC
