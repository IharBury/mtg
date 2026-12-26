import Mtg.Engine.Tests.Builders
import Mtg.Engine.Catalog
import Mtg.Engine.Fixture
import Mtg.Engine.Game
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.MarvelSuperHeroes

/-! ## Consolidated from `EffectZoneOps.lean` -/

section
/-! ## Consolidated from `Destroy.lean` -/

/-!
# Unified destroy instructions (`Instruction.destroy`)

Opponents' artifacts and enchantments, a permanent dealt damage by an earlier
step, and an announced creature whose power feeds amass. Indestructible,
shield counters, and replacement exile are all respected via `Instruction.bind`.
-/

namespace Mtg.Engine.DestroyTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def step (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (lastKnownPower : Option Int := none) : Game :=
  g.applyTriggeredAbility caster ab sourceId targets (lastKnownPower := lastKnownPower)

def stepBody (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none) (lastKnownPower : Option Int := none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets (lastKnownPower := lastKnownPower)

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def buried (g : Game) (name : String) : Bool :=
  g.objects.any (fun o =>
    o.name == name &&
      match o.zone with
      | .graveyard _ => true
      | _ => false)

def exiled (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def pid (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

/- Opponents' artifacts and enchantments are destroyed and counted for life gain.
Yours stay. Indestructible permanents and shield counters stay and do not count.
A permanent exiled instead of dying still counts. -/
#guard
  let g0 := addPermanent afterDraw (artifact "Opp Sword" ManaCost.empty "") opp opp
  let g0 := addPermanent g0 (enchantment "Opp Aura" ManaCost.empty "") opp opp
  let g0 := addPermanent g0 (artifactCreature "Opp Construct" ManaCost.empty #[] 1 1) opp opp
  let g0 := addPermanent g0 (artifact "My Sword" ManaCost.empty "") caster caster
  let g0 := addPermanent g0
    (artifact "Hardy Relic" ManaCost.empty "" (keywords := #[Keyword.indestructible])) opp opp
  let g0 := addPermanent g0 (artifact "Shielded Relic" ManaCost.empty "") opp opp
  let shielded := obj g0 "Shielded Relic"
  let g0 := g0.recordPutCounters shielded.id .shield 1
  let g0 := addPermanent g0 (artifact "Fleeting Relic" ManaCost.empty "") opp opp
  let fleeting := obj g0 "Fleeting Relic"
  let g0 := g0.createEffect (.exileIfDiesUntilEot fleeting.id)
  let g0 := addPermanent g0 (creature "Opp Bear" ManaCost.empty #[] 2 2) opp opp
  let life0 := (g0.player caster).life
  let g := step g0 .onEnterDestroyOppArtifactsEnchantmentsGainLife
  !onBoard g "Opp Sword" && buried g "Opp Sword" &&
    !onBoard g "Opp Aura" && buried g "Opp Aura" &&
    !onBoard g "Opp Construct" && buried g "Opp Construct" &&
    !onBoard g "Fleeting Relic" && exiled g "Fleeting Relic" &&
    onBoard g "My Sword" && onBoard g "Hardy Relic" && onBoard g "Shielded Relic" &&
    onBoard g "Opp Bear" &&
    (obj g "Shielded Relic").status.shield == 0 &&
    (g.player caster).life == life0 + 4 &&
    logContains g "is indestructible and isn't destroyed" &&
    logContains g "shield counter is removed"

/- Nothing destroyed gains 0 life. -/
#guard
  let g := step afterDraw .onEnterDestroyOppArtifactsEnchantmentsGainLife
  (g.player caster).life == (afterDraw.player caster).life

/- Damage, then destroy only when that damage hit a Dragon. -/
#guard
  let g0 := addPermanent afterDraw (creature "Wyrm" ManaCost.empty #[.dragon] 4 4) opp opp
  let id := pid g0 "Wyrm"
  let g := g0.applyTriggeredAbility caster
    (.onEnterDealDamageDestroyIfSubtype 1 "Dragon") none #[Target.permanent id]
  !onBoard g "Wyrm" && buried g "Wyrm"

#guard
  let g0 := addPermanent afterDraw (creature "Hill" ManaCost.empty #[.giant] 3 3) opp opp
  let id := pid g0 "Hill"
  let g := g0.applyTriggeredAbility caster
    (.onEnterDealDamageDestroyIfSubtype 1 "Dragon") none #[Target.permanent id]
  onBoard g "Hill" && (obj g "Hill").status.damage == 1 && !(logContains g "is destroyed")

#guard
  let g0 := addPermanent afterDraw
    (creature "Adamant Wyrm" ManaCost.empty #[.dragon] 4 4
      (keywords := #[Keyword.indestructible])) opp opp
  let id := pid g0 "Adamant Wyrm"
  let g := g0.applyTriggeredAbility caster
    (.onEnterDealDamageDestroyIfSubtype 1 "Dragon") none #[Target.permanent id]
  onBoard g "Adamant Wyrm" && logContains g "is indestructible and isn't destroyed"

#guard
  let g0 := addPermanent afterDraw (creature "Wyrm" ManaCost.empty #[.dragon] 4 4) opp opp
  let g0 := g0.recordPutCounters (pid g0 "Wyrm") .shield 1
  let id := pid g0 "Wyrm"
  let g := g0.applyTriggeredAbility caster
    (.onEnterDealDamageDestroyIfSubtype 1 "Dragon") none #[Target.permanent id]
  onBoard g "Wyrm" && (obj g "Wyrm").status.shield == 0 &&
    logContains g "shield counter is removed"

/- Azog: destroy another target creature, its controller amasses Goblins X
equal to its power, and if you controlled that creature, draw a card.
Indestructible still causes its controller to amass. -/
#guard
  let g0 := addPermanent afterDraw (creature "Mine" ManaCost.empty #[] 3 3) caster caster
  let id := pid g0 "Mine"
  let before := (g0.player caster).hand.size
  let g := step g0 .onEnterDestroyOtherAmassControllerPower none #[Target.permanent id]
  !onBoard g "Mine" &&
    onBoard g "Goblin Army" && g.controlledBy (obj g "Goblin Army") caster &&
    (obj g "Goblin Army").status.plusOnePlusOne == 3 &&
    (g.player caster).hand.size == before + 1

#guard
  let g0 := addPermanent afterDraw (creature "Ogre" ManaCost.empty #[] 5 5) opp opp
  let id := pid g0 "Ogre"
  let before := (g0.player caster).hand.size
  let g := step g0 .onEnterDestroyOtherAmassControllerPower none #[Target.permanent id]
  !onBoard g "Ogre" &&
    g.battlefield.any (fun o => o.name == "Goblin Army" && g.controlledBy o opp) &&
    (g.battlefield.find? (·.name == "Goblin Army")).any (·.status.plusOnePlusOne == 5) &&
    (g.player caster).hand.size == before

#guard
  let g0 := addPermanent afterDraw
    (creature "Hardy" ManaCost.empty #[] 2 2 (keywords := #[Keyword.indestructible])) caster caster
  let id := pid g0 "Hardy"
  let before := (g0.player caster).hand.size
  let g := step g0 .onEnterDestroyOtherAmassControllerPower none #[Target.permanent id]
  onBoard g "Hardy" && onBoard g "Goblin Army" &&
    (obj g "Goblin Army").status.plusOnePlusOne == 2 &&
    (g.player caster).hand.size == before + 1 &&
    logContains g "is indestructible and isn't destroyed"

#guard
  let g := step afterDraw .onEnterDestroyOtherAmassControllerPower
  !(g.battlefield.any (fun o => g.hasSubtype o .army))

/- A selector that names no permanent on this board destroys nothing. -/
#guard
  let g0 := addPermanent afterDraw (creature "Ogre" ManaCost.empty #[] 2 2) opp opp
  let g := stepBody g0 (Instruction.destroy (.inZones .battlefield (.all #[.hasSubtype (.literal .human), .controlledBy .you])))
  onBoard g "Ogre" && g.log == g0.log

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation .onEnterDestroyOppArtifactsEnchantmentsGainLife ==
  "When this permanent enters, destroy all artifacts or enchantments an opponent controls. You gain life equal to the number of cards moved this way."

#guard TriggeredAbility.toNotation (.onEnterDealDamageDestroyIfSubtype 1 "Dragon") ==
  "When this permanent enters, this permanent deals 1 damage to any target. If the amount of damage dealt this way is greater than 0, destroy those cards matching Dragon."

#guard TriggeredAbility.toNotation .onEnterDestroyOtherAmassControllerPower ==
  "When this permanent enters, if there is target, destroy up to one other target creature; its controller amasses Goblins target's power; if target's controller is you, draw a card."

/- Amass reads dynamic counts; zero other creatures still amasses Goblins 0. -/
#guard
  let otherCreatures := ValueExpr.count (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you]))
  let g := stepBody afterDraw (.player (.amass .you .goblin otherCreatures))
  onBoard g "Goblin Army" &&
    (g.battlefield.find? (·.name == "Goblin Army")).any
      (fun o => o.status.plusOnePlusOne == 0 && g.controlledBy o caster) &&
    logContains g "amasses Goblins 0"

end Mtg.Engine.DestroyTests

/-! ## Consolidated from `Exile.lean` -/

/-!
# Unified exile instructions (`Instruction.exile`)

Which cards are exiled is an `ObjectExpr`. The announced permanent, the source,
the enchanted creature, the target while the source remains, each opponent's
permanent until source leaves, the top card with play permission, lands you
control, library search to linked exile, and an opponent's top cards all
execute through unified `Instruction`.
-/

namespace Mtg.Engine.ExileTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .creature) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def exiled (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def topName (g : Game) (p : PlayerId) : String :=
  match (g.player p).library.back? with
  | some id => (g.object! id).name
  | none => ""

def titan : CardDef := creature "Titan" ManaCost.empty #[] 4 4
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def land : CardDef := { name := "Field", types := #[.land] }
def marsh : CardDef := { name := "Marsh", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

/- The announced permanent is exiled. A missing target, a land, a player,
and a creature that has left stay where they are. -/
#guard
  let g := step board (Instruction.exile (.target 0))
    (targets := #[Target.permanent (pid board "Titan")])
  exiled g "Titan" && !onBoard g "Titan" && onBoard g "Bear"

#guard
  let g := step board (Instruction.exile (.target 0))
    (targets := #[Target.permanent (pid board "Bear")])
  exiled g "Bear" && !onBoard g "Bear" && onBoard g "Titan"

#guard
  let g := step board (Instruction.exile (.target 0))
  onBoard g "Titan"

#guard
  let g0 := addPermanent board land caster caster
  let g := step g0 (Instruction.exile (.target 0))
    (targets := #[Target.permanent (pid g0 "Field")])
  onBoard g "Field" && onBoard g "Titan"

#guard
  let g := step board (Instruction.exile (.target 0))
    (targets := #[Target.player opp])
  onBoard g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 (Instruction.exile (.target 0)) (targets := #[Target.permanent newId])
  !exiled g "Titan"

/- The source is exiled. A missing source, and a source that has left, exile nothing. -/
#guard
  let g := step board (Instruction.exile .this) (some (pid board "Titan")) (spec := .none)
  exiled g "Titan" && !onBoard g "Titan" && onBoard g "Bear"

#guard
  let g := step board (Instruction.exile .this) (spec := .none)
  onBoard g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 (Instruction.exile .this) (some newId) (spec := .none)
  !exiled g "Titan"

/- The enchanted creature is exiled. Nothing enchanted is silent. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := step g0 (Instruction.exile .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  exiled g "Titan" && !onBoard g "Titan" && onBoard g "Grasp"

#guard
  let g0 := addPermanent board grasp caster caster
  let g := step g0 (Instruction.exile .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  onBoard g "Titan" && g.log == g0.log

#guard
  let g0 := addPermanent board grasp caster caster
  let id := pid g0 "Grasp"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := step g1 (Instruction.exile .attachedHost) (some newId) (spec := .none)
  onBoard g "Titan"

/- The target is exiled only while the source remains. A source that has left is silent. -/
#guard
  let g := step board (Instruction.ifThen (.exists .this) (Instruction.exile (.target 0)))
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  exiled g "Titan" && !onBoard g "Titan" && onBoard g "Bear"

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 (Instruction.ifThen (.exists .this) (Instruction.exile (.target 0)))
    (some newId) #[Target.permanent (pid g0 "Titan")]
  onBoard g "Titan" && g.log == g0.log

/- Each announced permanent is exiled until the source leaves.
A missing source exiles nothing. -/
#guard
  let g0 := addPermanent board grasp caster caster
  let g := g0.applyTriggeredAbility caster .onEnterExileOppNonlandEachUntilLeaves
    (some (pid g0 "Grasp")) #[Target.permanent (pid g0 "Bear")]
  exiled g "Bear" && onBoard g "Grasp" &&
    !(obj g "Grasp").linkedExile.isEmpty

#guard
  let g :=
    board.applyTriggeredAbility caster .onEnterExileOppNonlandEachUntilLeaves
      none #[Target.permanent (pid board "Bear")]
  onBoard g "Bear"

/- The top card of the controller's library is exiled and may be played.
An empty library exiles nothing. -/
#guard
  let before := (board.player caster).library
  let name := topName board caster
  let g := step board Effect.triggerExileTop.body (spec := .none)
  let after := (g.player caster).library
  after.size == before.size - 1 && exiled g name

#guard
  let g0 := emptyLibrary board caster
  let g := step g0 Effect.triggerExileTop.body (spec := .none)
  onBoard g "Titan" && onBoard g "Bear"

/- Exile up to three lands you control, then return them tapped. -/
#guard
  let g0 := addPermanent (addPermanent board land caster caster) marsh opp opp
  let g := g0.applyTriggeredAbility caster .onEnterExileLandsThenReturnTapped none
    #[Target.permanent (pid g0 "Field")]
  onBoard g "Field" && (obj g "Field").status.tapped && onBoard g "Marsh"

/- Search for basic Plains to linked exile opens a library search. -/
#guard
  let g0 := insertObject board plains caster (.library caster)
  let g := g0.applyTriggeredAbility caster
    (TriggeredAbility.sagaChapter 1 (Effect.chapterSearchBasicPlainsExileGainLife 2 2))
    (some (pid g0 "Titan"))
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { action := .finishSearch (.exileLinked _) .., .. }) => true
  | _ => false

/- Creatures you control are exiled until source leaves; source exiled with play permission. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let sid := some (pid g0 "Bear")
  let yours := step g0
    (Instruction.exile (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) { exileUntilSourceLeaves := true })
    sid (spec := .none)
  let source := step g0
    (Instruction.exile .this { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } })
    sid (spec := .none)
  exiled yours "Titan" && onBoard yours "Bear" &&
    exiled source "Bear" && onBoard source "Titan" &&
    match source.objects.find? (·.name == "Bear") with
    | some o => (source.playPermission o).isSome
    | none => false

/- Printed phrases stay with the combination that produces them. -/
#guard TriggeredAbility.resolutionPhrase
    { targets := .creature, body := Instruction.exile (.target 0) } ==
  "exile target creature"
#guard TriggeredAbility.resolutionPhrase
    { body := Instruction.exile .this } ==
  "exile this permanent"
#guard TriggeredAbility.resolutionPhrase
    { body := Instruction.exile .attachedHost } ==
  "exile enchanted creature"
#guard TriggeredAbility.resolutionPhrase Effect.triggerExileTop ==
  "exile the top card of your library. You may play those cards until the end of your next turn"
#guard TriggeredAbility.resolutionPhrase Effect.triggerExileOppNonlandEachUntilLeaves ==
  "for each opponent, exile up to one target nonland permanent that player controls until this permanent leaves the battlefield"

end Mtg.Engine.ExileTests

/-! ## Consolidated from `Sacrifice.lean` -/

/-!
# Unified sacrifice instructions (`Instruction.sacrifice` / `Instruction.moveZone ... .sacrifice`)

Source sacrifice, target opponent sacrifices a creature, each player sacrifices
a creature, defending player sacrifices least power, each opponent sacrifices
a nontoken creature, Plan sacrifice, and Bolg's optional sacrifice all execute
through `Game/Interpreter.lean`.
-/

namespace Mtg.Engine.SacrificeTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def relic : CardDef := { name := "Sacrifice Relic", types := #[.artifact] }

def attacker : CardDef := {
  name := "Sacrifice Attacker"
  types := #[.creature]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
}

def fodder : CardDef := {
  name := "Sacrifice Fodder"
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def planCard : CardDef := { name := "The Plan", types := #[.enchantment] }

def stepBody (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def inGraveyard (g : Game) (owner : PlayerId) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .graveyard owner)

def pid (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def withRelic : Game := addPermanent afterDraw relic caster caster

/- The source is sacrificed. A missing source leaves permanents untouched. -/
#guard
  let g0 := withRelic
  let sid := pid g0 "Sacrifice Relic"
  let g := stepBody g0 (Instruction.sacrifice .this) (some sid)
  !onBoard g "Sacrifice Relic" && inGraveyard g caster "Sacrifice Relic"

#guard
  let g := stepBody withRelic (Instruction.sacrifice .this)
  onBoard g "Sacrifice Relic"

/- Target opponent chooses a creature to sacrifice. Missing target does nothing. -/
#guard
  let g0 := addPermanent afterDraw fodder opp opp
  let g := g0.applyTriggeredAbility caster .onEnterTargetOpponentSacrificesCreature
    none #[Target.player opp]
  match g.pending with
  | .resolutionChoice p (.chooseObjects { action := .sacrificeOne _, .. }) => p == opp && onBoard g "Sacrifice Fodder"
  | _ => false

#guard
  let g := afterDraw.applyTriggeredAbility caster .onEnterTargetOpponentSacrificesCreature
    none #[]
  g.pending == afterDraw.pending

/- Each player sacrifices a creature when someone controls one. -/
#guard
  let g0 := addPermanent afterDraw fodder opp opp
  let g := g0.applyTriggeredAbility caster .onEnterEachPlayerSacrificesCreature none
  match g.pending with
  | .resolutionChoice p (.chooseObjects { acceptSacrificeAlias := true, .. }) => p == opp && onBoard g "Sacrifice Fodder"
  | _ => false

#guard
  let g := afterDraw.applyTriggeredAbility caster .onEnterEachPlayerSacrificesCreature none
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { acceptSacrificeAlias := true, .. }) => false
  | _ => true

/- Defending player sacrifices a least-power creature. Ties prompt a choice. -/
#guard
  let g0 := addPermanent afterDraw fodder opp opp
  let g := g0.applyTriggeredAbility caster .onAttackDefenderSacsLeastPower none
  !onBoard g "Sacrifice Fodder" && inGraveyard g opp "Sacrifice Fodder"

#guard
  let g0 := addPermanent (addPermanent afterDraw attacker caster caster) fodder caster caster
  let sid := pid g0 "Sacrifice Attacker"
  let g0 := g0.markAttacking sid (some (.player caster))
  let g := g0.applyTriggeredAbility caster .onAttackDefenderSacsLeastPower (some sid)
  onBoard g "Sacrifice Attacker" && !onBoard g "Sacrifice Fodder" &&
    inGraveyard g caster "Sacrifice Fodder"

#guard
  let g := afterDraw.applyTriggeredAbility caster .onAttackDefenderSacsLeastPower none
  g.pending == afterDraw.pending

#guard
  let tied : CardDef := { fodder with name := "Tied Fodder" }
  let g0 := addPermanent (addPermanent afterDraw fodder opp opp) tied opp opp
  let g := g0.applyTriggeredAbility caster .onAttackDefenderSacsLeastPower none
  onBoard g "Sacrifice Fodder" && onBoard g "Tied Fodder" &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .sacrificeOne _, .. }) => p == opp
    | _ => false

/- Each opponent chooses a nontoken creature (`deathDeathtouchOppSac`). -/
#guard
  let g := (addPermanent afterDraw fodder opp opp).applyTriggeredAbility caster
    (.onDeath Effect.deathDeathtouchOppSac) none
  onBoard g "Sacrifice Fodder" &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { acceptSacrificeAlias := true, .. }) => p == opp
    | _ => false

#guard
  let g := afterDraw.applyTriggeredAbility caster (.onDeath Effect.deathDeathtouchOppSac) none
  g.pending == afterDraw.pending

/- Bolg's optional sacrifice of another creature offers the choice when source is present. -/
#guard
  let g0 := addPermanent withRelic fodder caster caster
  let sid := pid g0 "Sacrifice Relic"
  let g := g0.applyTriggeredAbility caster .onEnterBolgMaySacrifice (some sid)
  onBoard g "Sacrifice Relic" && g.pending != .none

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation .onEnterTargetOpponentSacrificesCreature ==
  "When this permanent enters, target opponent sacrifices a creature target player controls."
#guard TriggeredAbility.toNotation .onEnterEachPlayerSacrificesCreature ==
  "When this permanent enters, for each a player, that player sacrifices a creature that player controls."
#guard TriggeredAbility.toNotation .onAttackDefenderSacsLeastPower ==
  "Whenever this creature attacks, defending player sacrifices a creature defending player controls with the least power."
#guard TriggeredAbility.toNotation .onEnterBolgMaySacrifice ==
  "When this permanent enters, you may sacrifice another creature. When you do, this permanent deals damage equal to that permanent's power to another target creature; if the excess damage dealt this way is greater than 0, amass Goblins the excess damage dealt this way."

end Mtg.Engine.SacrificeTests

/-! ## Consolidated from `ReturnToHand.lean` -/

/-!
# Unified return-to-hand instructions (`Instruction.moveZone ... (.hand ...)`)

A graveyard creature card, a permanent to its owner's hand, a graveyard
permanent card put there this turn, milled cards of a subtype, and the source
from its owner's graveyard all execute through `Game/Interpreter.lean`.
-/

namespace Mtg.Engine.ReturnToHandTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def owner : PlayerId := ⟨1⟩

def bear : CardDef := {
  name := "Grave Bear"
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def relic : CardDef := {
  name := "Grave Relic"
  types := #[.artifact]
}

def spark : CardDef := {
  name := "Grave Spark"
  types := #[.instant]
}

def plot : CardDef := {
  name := "Grave Plot"
  types := #[.land]
}

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

def namedIn (g : Game) (ids : Array ObjectId) (name : String) : ObjectId :=
  match ids.find? (fun id => (g.findObject? id).any (·.name == name)) with
  | some id => id
  | none => panic! s!"missing {name}"

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any (fun id => (g.findObject? id).any (·.name == name))

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def permanentId (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def step (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster ab sourceId targets

/- A graveyard creature card returns to the controller's hand. A card that
has left the graveyard is not returned. -/
#guard
  let g0 := putInGraveyard afterDraw bear caster
  let id := namedIn g0 (g0.player caster).graveyard "Grave Bear"
  let g := step g0 .onEnterReturnCreatureFromGyToHand none #[Target.card id]
  inHand g caster "Grave Bear" && !inGraveyard g caster "Grave Bear"

#guard
  let g0 := putInHand afterDraw bear caster
  let id := namedIn g0 (g0.player caster).hand "Grave Bear"
  let g := step g0 .onEnterReturnCreatureFromGyToHand none #[Target.card id]
  inHand g caster "Grave Bear" && !(logContains g "is returned")

/- The announced permanent returns to its owner's hand and puts a +1/+1 counter
on the source when `onEnterReturnOtherPlusOne` resolves. -/
#guard
  let g0 := addPermanent afterDraw relic owner caster
  let id := permanentId g0 "Grave Relic"
  let src := addPermanent g0 bear caster caster
  let sid := permanentId src "Grave Bear"
  let g := step src .onEnterReturnOtherPlusOne (some sid) #[Target.permanent id]
  !onBattlefield g "Grave Relic" && inHand g owner "Grave Relic" &&
    !inHand g caster "Grave Relic" &&
    (g.object! sid).status.plusOnePlusOne == 1

#guard
  let g0 := addPermanent afterDraw relic caster caster
  let g := step g0 (.onEnter Effect.enterReturnNonlandNontoken)
  onBattlefield g "Grave Relic"

#guard
  let g0 := addPermanent afterDraw plot caster caster
  let id := permanentId g0 "Grave Plot"
  let g := step g0 (.onEnter Effect.enterReturnNonlandNontoken) none #[Target.permanent id]
  onBattlefield g "Grave Plot"

/- A graveyard permanent card returns to the controller. An instant in the
graveyard, or no target, is not returned. -/
#guard
  let g0 := putInGraveyard afterDraw relic caster
  let id := namedIn g0 (g0.player caster).graveyard "Grave Relic"
  let g := step g0 (.onEnter Effect.enterReturnGyPermanentThisTurn) none #[Target.card id]
  inHand g caster "Grave Relic" && !inGraveyard g caster "Grave Relic"

#guard
  let g0 := putInGraveyard afterDraw spark caster
  let id := namedIn g0 (g0.player caster).graveyard "Grave Spark"
  let g := step g0 (.onEnter Effect.enterReturnGyPermanentThisTurn) none #[Target.card id]
  inGraveyard g caster "Grave Spark" && !inHand g caster "Grave Spark"

#guard
  let g := step afterDraw (.onEnter Effect.enterReturnGyPermanentThisTurn)
  g.pending == .none

/- Milled cards of the subtype are put into the controller's hand. Other
milled cards stay in the graveyard. -/
#guard
  let g0 := putOnLibrary (putOnLibrary afterDraw relic caster) bear caster
  let g := step g0 (.onEnterMillThenSubtypeToHand 2 "Elf")
  inHand g caster "Grave Bear" && inGraveyard g caster "Grave Relic" &&
    !inHand g caster "Grave Relic"

/- The source returns from its owner's graveyard to that player's hand after paying. -/
#guard
  let g0 := putInGraveyard afterDraw relic owner
  let id := namedIn g0 (g0.player owner).graveyard "Grave Relic"
  let g0 := ((g0.addMana caster (.colored .green) 2).addMana caster (.colored .blue) 1)
  let offered := step g0 .onLandYouControlEntersPayReturnFromGy (some id)
  let g := mustApply offered caster .accept
  inHand g owner "Grave Relic" && !inGraveyard g owner "Grave Relic" &&
    !inHand g caster "Grave Relic"

#guard
  let g0 := addPermanent afterDraw relic caster caster
  let id := permanentId g0 "Grave Relic"
  let g0 := ((g0.addMana caster (.colored .green) 2).addMana caster (.colored .blue) 1)
  let g := step g0 .onLandYouControlEntersPayReturnFromGy (some id)
  onBattlefield g "Grave Relic"

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation (.onEnter Effect.enterReturnGyPermanentThisTurn) ==
  "When this permanent enters, return target permanent card from your graveyard to its owner's hand."

#guard TriggeredAbility.toNotation (.onEnter Effect.enterReturnNonlandNontoken) ==
  "When this permanent enters, return up to one target nonland, nontoken permanent to its owner's hand."

#guard TriggeredAbility.toNotation (.onEnterMillThenSubtypeToHand 4 "Elf") ==
  "When this permanent enters, mill 4 cards. Put any number of Elf card(s) from among them into your hand."

#guard TriggeredAbility.toNotation .onLandYouControlEntersPayReturnFromGy ==
  "Whenever a land you control enters, you may pay {1}{G}{U}. If you do, return this card from your graveyard to its owner's hand."

end Mtg.Engine.ReturnToHandTests

/-! ## Consolidated from `Put.lean` -/

/-!
# Unified put-onto-battlefield instructions (`Instruction.moveZone ... (.battlefield ...)`)

Cards exiled by the source, a graveyard nonland, the source returning as an
artifact, lands exiled and returned tapped, a discarded land entering tapped,
a land from hand, an artifact from hand with Equipment attach, and top of
library all execute through unified `Instruction`.
-/

namespace Mtg.Engine.PutTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def owner : PlayerId := ⟨1⟩

def isle : CardDef :=
  land "Test Isle" "({T}: Add {C}.)"
    (activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])])

def bear : CardDef :=
  creature "Test Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

def beast : CardDef :=
  creature "Costly Beast" (ManaCost.ofGeneric 4) #[.beast] 4 4

def hunter : CardDef :=
  creature "Test Hunter" (ManaCost.ofGeneric 1) #[.human] 1 1

def bauble : CardDef := artifact "Test Bauble" (ManaCost.ofGeneric 1) ""

def sword : CardDef :=
  equipment "Test Sword" (ManaCost.ofGeneric 1) "" (ManaCost.ofGeneric 2)

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putInExile (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p .exile

def idNamed (g : Game) (ids : Array ObjectId) (name : String) : Option ObjectId :=
  ids.find? (fun id => (g.findObject? id).any (·.name == name))

def exileId (g : Game) (name : String) : Option ObjectId :=
  (g.objects.find? (fun o => o.name == name && o.zone == .exile)).map GameObject.id

def onBoard (g : Game) (name : String) : Option GameObject :=
  g.battlefield.find? (·.name == name)

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def stepBody (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters { body }) sourceId targets

/- Cards exiled by the source return under their owners. A missing source returns nothing. -/
#guard
  let g := addPermanent afterDraw hunter caster caster
  let g := putInExile (putInExile g bear owner) beast caster
  let bearId := exileId g "Test Bear"
  let beastId := exileId g "Costly Beast"
  let src := onBoard g "Test Hunter"
  match bearId, beastId, src with
  | some bearId, some beastId, some src =>
    let g := (g.changeObject src.id (.pushLeaveTriggerExile bearId)).changeObject src.id
      (.linkedExile #[beastId])
    let g := g.applyTriggeredAbility caster .onLeaveReturnExiled (some src.id)
    match onBoard g "Test Bear", onBoard g "Costly Beast", onBoard g "Test Hunter" with
    | some bear, some beast, some _ =>
      bear.controller == some owner && !bear.status.tapped &&
        beast.controller == some caster && !beast.status.tapped &&
        logContains g "returns to the battlefield"
    | _, _, _ => false
  | _, _, _ => false

#guard
  let g := putInExile afterDraw bear owner
  let g := g.applyTriggeredAbility caster .onLeaveReturnExiled none
  inExile g "Test Bear" && (onBoard g "Test Bear").isNone

/- A graveyard nonland of mana value 3 or less enters under its owner.
No target, a land, and a mana value 4 creature do not enter. -/
#guard
  let g := putInGraveyard afterDraw bear owner
  match idNamed g (g.player owner).graveyard "Test Bear" with
  | none => false
  | some id =>
    let g := g.applyTriggeredAbility caster (.onCombatDamagePutNonlandMvAtMost 3)
      none #[Target.card id]
    match onBoard g "Test Bear" with
    | some o =>
      o.controller == some owner && !o.status.tapped &&
        !(g.player owner).graveyard.contains id &&
        logContains g "under its owner's control"
    | none => false

#guard
  let g := putInGraveyard afterDraw bear owner
  let g := g.applyTriggeredAbility caster (.onCombatDamagePutNonlandMvAtMost 3) none
  (onBoard g "Test Bear").isNone

#guard
  let g := putInGraveyard (putInGraveyard afterDraw isle caster) beast caster
  let land := idNamed g (g.player caster).graveyard "Test Isle"
  let costly := idNamed g (g.player caster).graveyard "Costly Beast"
  match land, costly with
  | some land, some costly =>
    let g := g.applyTriggeredAbility caster (.onCombatDamagePutNonlandMvAtMost 3)
      none #[Target.card land]
    let g := g.applyTriggeredAbility caster (.onCombatDamagePutNonlandMvAtMost 3)
      none #[Target.card costly]
    (onBoard g "Test Isle").isNone && (onBoard g "Costly Beast").isNone
  | _, _ => false

/- The source returns from its owner's graveyard as an artifact. Still on
the battlefield, it stays a creature. -/
#guard
  let g := addPermanent afterDraw bear caster caster
  match onBoard g "Test Bear" with
  | none => false
  | some src =>
    let (g, gid) := g.move src.id (.graveyard caster) none
    let g := g.applyTriggeredAbility caster .onDiesReturnAsArtifact (some gid)
    match onBoard g "Test Bear" with
    | some o =>
      !g.isCreature o && (g.types o).contains .artifact && g.returnedAsArtifact o
    | none => false

#guard
  let g := addPermanent afterDraw bear caster caster
  match onBoard g "Test Bear" with
  | none => false
  | some src =>
    let g := g.applyTriggeredAbility caster .onDiesReturnAsArtifact (some src.id)
    match onBoard g "Test Bear" with
    | some o => g.isCreature o && !g.returnedAsArtifact o
    | none => false

/- Lands exiled and returned tapped via unified `onEnterExileLandsThenReturnTapped`. -/
#guard
  let g := addPermanent afterDraw isle caster caster
  match onBoard g "Test Isle" with
  | none => false
  | some land =>
    let g := g.applyTriggeredAbility caster .onEnterExileLandsThenReturnTapped none
      #[Target.permanent land.id]
    match onBoard g "Test Isle" with
    | some o => o.status.tapped && o.controller == some caster
    | none => false

/- Loot-then-put-discarded-land-tapped (`onEnterLootLandEntersTapped`): a discarded land
enters tapped while a discarded creature stays in the graveyard. -/
#guard
  let g := putInHand (emptyHand afterDraw caster) isle caster
  let g := g.applyTriggeredAbility caster .onEnterLootLandEntersTapped none
  match idNamed g (g.player caster).hand "Test Isle" with
  | none => false
  | some id =>
    let g := mustApply g caster (.discard id)
    match onBoard g "Test Isle" with
    | some o => o.status.tapped
    | none => false

#guard
  let g := putInHand (emptyHand afterDraw caster) bear caster
  let g := g.applyTriggeredAbility caster .onEnterLootLandEntersTapped none
  match idNamed g (g.player caster).hand "Test Bear" with
  | none => false
  | some id =>
    let g := mustApply g caster (.discard id)
    (onBoard g "Test Bear").isNone &&
      (g.player caster).graveyard.any (fun gid => (g.findObject? gid).any (·.name == "Test Bear"))

/- You may put a land from hand tapped. Declining leaves it in hand; choosing puts it tapped. -/
#guard
  let g := putInHand afterDraw isle caster
  match idNamed g (g.player caster).hand "Test Isle" with
  | none => false
  | some id =>
    let putLandEff : Effect := {
      body := Instruction.may .you none
        (.moveZone (.inZones (.handOf .you) (.hasType .land)) (.battlefield .controller) .put {
          tapped := true
          choice? := some { chooser := .controller, count := .exact (.const 1) }
        })
    }
    let offered := g.applyTriggeredAbility caster (.onEnter putLandEff) none
    let declined := mustApply offered caster .decline
    let put := mustApply offered caster (.cast id)
    offered.pending != .none && declined.pending == .none &&
      (declined.player caster).hand.contains id && (onBoard declined "Test Isle").isNone &&
      (onBoard put "Test Isle").any (·.status.tapped)

/- You may put an artifact from hand; if it's an Equipment, attach it to the source. -/
#guard
  let g := addPermanent afterDraw hunter caster caster
  match onBoard g "Test Hunter" with
  | none => false
  | some host =>
    let g := putInHand g sword caster
    match idNamed g (g.player caster).hand "Test Sword" with
    | none => false
    | some id =>
      let offered := g.applyTriggeredAbility caster .onCombatMayPutArtifactAttachEquipment (some host.id)
      let done := mustApply offered caster (.cast id)
      match onBoard done "Test Sword" with
      | some sw => sw.attachedTo == some host.id
      | none => false

#guard
  let g := addPermanent afterDraw hunter caster caster
  match onBoard g "Test Hunter" with
  | none => false
  | some host =>
    let g := putInHand g bauble caster
    match idNamed g (g.player caster).hand "Test Bauble" with
    | none => false
    | some id =>
      let offered := g.applyTriggeredAbility caster .onCombatMayPutArtifactAttachEquipment (some host.id)
      let declined := mustApply offered caster .decline
      let put := mustApply offered caster (.cast id)
      declined.pending == .none && (declined.player caster).hand.contains id &&
        (onBoard put "Test Bauble").any (·.attachedTo.isNone)

/- The top card of the library enters via unified `moveZone (.topOfLibrary .you (.const 1))`. -/
#guard
  let g0 := addPermanent afterDraw bear caster caster
  let before := (g0.player caster).library.size
  let g := stepBody g0 (.moveZone (.topOfLibrary .you (.const 1)) (.battlefield .controller) .put)
  (g.player caster).library.size == before - 1

/- Printed phrases stay intact. -/
#guard TriggeredAbility.resolutionPhrase Effect.triggerReturnLinkedExile ==
  "return a card exiled with this permanent onto the battlefield under its owner's control"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerPutNonlandMvAtMostFromGy 3) ==
  "return up to one target nonland permanent card with mana value 3 or less from a graveyard onto the battlefield under its owner's control"
#guard TriggeredAbility.toNotation .onDiesReturnAsArtifact ==
  "When a creature that is this permanent dies, return card in a graveyard that is this permanent onto the battlefield under its owner's control as artifact."

end Mtg.Engine.PutTests

/-! ## Consolidated from `PutOnLibrary.lean` -/

/-!
# Unified put-on-library instructions (`Instruction.moveZone ... (.library ...)`)

The announced permanent, the source, the enchanted creature, and the target
while the source remains go on top or on the bottom of their owner's library.
A card from the controller's hand goes on the bottom.
-/

namespace Mtg.Engine.PutOnLibraryTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def putTopInstr (obj : ObjectExpr) : Instruction :=
  .moveZone obj (.library .owner .top) .put {}

def putBottomInstr (obj : ObjectExpr) : Instruction :=
  .moveZone obj (.library .owner .bottom) .put {}

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters { targets := .creature, body := putTopInstr (.target 0) }

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .creature) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def topName (g : Game) (p : PlayerId) : String :=
  match (g.player p).library.back? with
  | some id => (g.object! id).name
  | none => ""

def bottomName (g : Game) (p : PlayerId) : String :=
  match (g.player p).library[0]? with
  | some id => (g.object! id).name
  | none => ""

def titan : CardDef := creature "Titan" ManaCost.empty #[] 4 4
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""
def legend : CardDef :=
  legendaryCreature "Unyielding Legend" ManaCost.empty #[] 2 2

def onTop : Instruction := putTopInstr (.target 0)
def onBottom : Instruction := putBottomInstr (.target 0)
def fromHand : Instruction :=
  .moveZone (.inZones (.handOf .you) .anyObject) (.library .owner .bottom) .put
    { choice? := some { chooser := .controller, count := .exact (.const 1) } }

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

def noHand : Game :=
  emptyHand board caster

/- The announced permanent's owner puts it on top. An opponent's creature
goes on that player's library. A missing target, a land, a player, and a
creature that has left stay where they are. -/
#guard
  let oldTop := (board.player caster).library.back!
  let g := step board onTop (targets := #[Target.permanent (pid board "Titan")])
  let lib := (g.player caster).library
  topName g caster == "Titan" && !onBoard g "Titan" && onBoard g "Bear" &&
    lib[lib.size - 2]? == some oldTop &&
    (g.player opp).library.back? == (board.player opp).library.back?

#guard
  let oldTop := (board.player opp).library.back!
  let g := step board onTop (targets := #[Target.permanent (pid board "Bear")])
  let lib := (g.player opp).library
  topName g opp == "Bear" && !onBoard g "Bear" && onBoard g "Titan" &&
    lib[lib.size - 2]? == some oldTop &&
    (g.player caster).library.back? == (board.player caster).library.back?

#guard
  let g := step board onTop
  onBoard g "Titan"

#guard
  let g0 := addPermanent board land caster caster
  let g := step g0 onTop (targets := #[Target.permanent (pid g0 "Field")])
  onBoard g "Titan" && onBoard g "Field"

#guard
  let g := step board onTop (targets := #[Target.player opp])
  onBoard g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 onTop (targets := #[Target.permanent newId])
  (g.player caster).library.back? == (g0.player caster).library.back?

/- The announced permanent's owner puts it on the bottom. -/
#guard
  let oldBottom := (board.player opp).library[0]!
  let g := step board onBottom (targets := #[Target.permanent (pid board "Bear")])
  let lib := (g.player opp).library
  bottomName g opp == "Bear" && !onBoard g "Bear" && onBoard g "Titan" &&
    lib[1]? == some oldBottom &&
    (g.player caster).library[0]? == (board.player caster).library[0]?

/- The source goes on top or on the bottom of its owner's library. -/
#guard
  let g := step board (putTopInstr .this) (some (pid board "Titan")) (spec := .none)
  topName g caster == "Titan" && !onBoard g "Titan"

#guard
  let oldBottom := (board.player caster).library[0]!
  let g := step board (putBottomInstr .this) (some (pid board "Titan")) (spec := .none)
  bottomName g caster == "Titan" && !onBoard g "Titan" &&
    (g.player caster).library[1]? == some oldBottom

#guard
  let g := step board (putTopInstr .this) (spec := .none)
  onBoard g "Titan"

/- The enchanted creature goes on its owner's library. Nothing enchanted is silent. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := step g0 (putTopInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  topName g caster == "Titan" && !onBoard g "Titan" && onBoard g "Grasp"

#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Bear"
  let oldBottom := (g0.player opp).library[0]!
  let g := step g0 (putBottomInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  bottomName g opp == "Bear" && !onBoard g "Bear" &&
    (g.player opp).library[1]? == some oldBottom

#guard
  let g0 := addPermanent board grasp caster caster
  let g := step g0 (putTopInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  onBoard g "Titan" && g.log == g0.log

/- The target moves only while the source remains. -/
#guard
  let g := step board (Instruction.ifThen (.exists .this) onBottom)
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  bottomName g caster == "Titan" && !onBoard g "Titan" && onBoard g "Bear"

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 (Instruction.ifThen (.exists .this) onTop)
    (some newId) #[Target.permanent (pid g0 "Titan")]
  onBoard g "Titan" && g.log == g0.log

/- A card from hand goes on the bottom of the controller's library. -/
#guard
  let card := (board.handObjects caster).back!
  let before := (board.player caster).library[0]!
  let g0 := step board fromHand (spec := .none)
  let g := mustApply g0 caster (.putOnBottom #[card.id])
  g0.pending == .putOnBottom caster 1 &&
    bottomName g caster == card.name &&
    (g.player caster).library[1]? == some before &&
    (g.player caster).hand.size == (board.player caster).hand.size - 1 &&
    g.pending == .none

#guard
  let g := step noHand fromHand (spec := .none)
  g.pending == .none &&
    (g.player caster).library[0]? == (noHand.player caster).library[0]?

/- Draw, then bottom a card when you control no legendary creature. -/
#guard
  let card := firstHandCard board caster
  let g0 := board.applyTriggeredAbility caster .onEnterDrawThenBottomIfNoLegendary none
  let g := mustApply g0 caster (.putOnBottom #[card.id])
  (g0.player caster).hand.size == (board.player caster).hand.size + 1 &&
    g0.pending == .putOnBottom caster 1 &&
    bottomName g caster == card.name &&
    (g.player caster).hand.size == (board.player caster).hand.size &&
    g.pending == .none

#guard
  let g0 := addPermanent board legend caster caster
  let g := g0.applyTriggeredAbility caster .onEnterDrawThenBottomIfNoLegendary none
  (g.player caster).hand.size == (g0.player caster).hand.size + 1 &&
    g.pending == .none

/- Creatures you control go on the bottom via `ObjectExpr.inZones`. -/
#guard
  let g := step board
    (putBottomInstr (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))
    (spec := .none)
  !onBoard g "Titan" && onBoard g "Bear"

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, put target creature on top of its owner's library."
#guard TriggeredAbility.toNotation
    (TriggeredAbility.mkTrigger .thisEnters { targets := .creature, body := onBottom }) ==
  "When this permanent enters, put target creature on the bottom of its owner's library."
#guard TriggeredAbility.toNotation
    (TriggeredAbility.mkTrigger .thisEnters { body := putTopInstr .this }) ==
  "When this permanent enters, put this permanent on top of its owner's library."
#guard TriggeredAbility.toNotation (.onEnterEnchanted (fun o => .moveZone o (.library .owner .bottom) .put {})) ==
  "When this permanent enters, put enchanted creature on the bottom of its owner's library."
#guard TriggeredAbility.toNotation (.onEnterAttachThen (fun o => .moveZone o (.library .owner .top) .put {})) ==
  "When this permanent enters, attach this permanent to target creature you control. If there is this permanent, put it on top of its owner's library."
#guard TriggeredAbility.toNotation .onEnterDrawThenBottomIfNoLegendary ==
  "When this permanent enters, draw a card. If not (there is a legendary creature you control), put a card from your hand on the bottom of its owner's library."

end Mtg.Engine.PutOnLibraryTests

/-! ## Consolidated from `Leaving.lean` -/

/-!
# A player leaving a multiplayer game (CR 800.4).
-/

namespace Mtg.Engine.Tests.LeavingTests
open Mtg.Engine
open Mtg.Engine.Catalog

/-- Chandra concedes; Nissa and Liliana remain (CR 800.4). -/
def threeChandraConcedes : Game :=
  mustApply threeStarted ⟨0⟩ .concede

#guard (threeChandraConcedes.player ⟨0⟩).lost
#guard (threeChandraConcedes.player ⟨0⟩).leftTheGame
#guard !threeChandraConcedes.over
#guard threeChandraConcedes.livingPlayers.size == 2
#guard threeChandraConcedes.priority == ⟨1⟩
#guard threeChandraConcedes.activePlayer == ⟨0⟩
#guard threeChandraConcedes.log.any (fun s => mentions s "leaves the game")
#guard threeChandraConcedes.log.any (fun s => mentions s "concedes (CR 104.3a)")
#guard (threeChandraConcedes.player ⟨0⟩).hand.isEmpty
#guard (threeChandraConcedes.player ⟨0⟩).library.isEmpty
#guard (threeChandraConcedes.player ⟨1⟩).hand.size == 7
#guard threeChandraConcedes.actor == some ⟨1⟩

/-- Owned permanents leave; a teammate's permanent stays (CR 800.4a). -/
def threeOwnerLeavesPermanents : Game :=
  let g := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  g.playerLeavesGame ⟨0⟩

#guard !threeOwnerLeavesPermanents.battlefield.any (fun o => o.name == "Gray Ogre")
#guard threeOwnerLeavesPermanents.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (threeOwnerLeavesPermanents.player ⟨0⟩).leftTheGame

/-- A permanent that entered under the leaving player is exiled (CR 800.4a,
Bribery). -/
def threeBriberyExile : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨0⟩
  g.playerLeavesGame ⟨0⟩

#guard threeBriberyExile.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard !threeBriberyExile.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard threeBriberyExile.log.any (fun s => mentions s "exiled (CR 800.4a)")

/-- An until-EOT control effect ends and the creature reverts (CR 800.4a,
Act of Treason). -/
def threeTreasonReverts : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.changeControl (namedPermanent g "Grizzly Bears") ⟨0⟩ (untilEot := true)
  g.playerLeavesGame ⟨0⟩

#guard threeTreasonReverts.controlledBy (namedPermanent threeTreasonReverts "Grizzly Bears") ⟨1⟩
#guard threeTreasonReverts.log.any (fun s => mentions s "reverts to Nissa's control")

/-- When a control effect ends and the default controller has left, exile
(CR 800.4c). -/
def threeControlEndsDefaultLeft : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨0⟩
  let g := g.changeControl (namedPermanent g "Grizzly Bears") ⟨2⟩
  let g := g.playerLeavesGame ⟨0⟩
  let bid := (namedPermanent g "Grizzly Bears").id
  g.expireMatching (fun | .layered (.objects oids) (.control _) _ => oids.contains bid | _ => false)

#guard threeControlEndsDefaultLeft.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard threeControlEndsDefaultLeft.log.any (fun s => mentions s "exiled (CR 800.4c)")

/-- Tokens are not created under a player who has left (CR 800.4b). -/
def threeNoTokenForLeftPlayer : Game :=
  let g := threeStarted.playerLeavesGame ⟨0⟩
  (g.createToken ⟨0⟩ treasureToken).1

#guard !threeNoTokenForLeftPlayer.battlefield.any (fun o => o.name == "Treasure")
#guard threeNoTokenForLeftPlayer.log.any (fun s => mentions s "CR 800.4b")

/-- An object does not change control to a player who has left (CR 800.4b). -/
def threeNoControlToLeftPlayer : Game :=
  let g := addPermanent threeStarted grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.playerLeavesGame ⟨0⟩
  g.changeControl (namedPermanent g "Grizzly Bears") ⟨0⟩

#guard threeNoControlToLeftPlayer.controlledBy (namedPermanent threeNoControlToLeftPlayer "Grizzly Bears") ⟨1⟩
#guard threeNoControlToLeftPlayer.log.any (fun s => mentions s "CR 800.4b")

/-- Ante objects owned by the leaving player stay (CR 800.4n). -/
def threeAnteStays : Game :=
  let g := insertObject threeStarted mountain ⟨0⟩ .ante
  g.playerLeavesGame ⟨0⟩

#guard threeAnteStays.objects.any (fun o => o.name == "Mountain" && o.zone == .ante)

/-- A trigger controlled by a player who has left is not put on the stack
(CR 800.4d). -/
def threeLeftPlayerTriggerSkipped : Game :=
  let g := addPermanent threeStarted elvishVisionary ⟨1⟩ ⟨1⟩
  let g := g.playerLeavesGame ⟨0⟩
  let vis := namedPermanent g "Elvish Visionary"
  g.putTriggeredAbilityOnStack ⟨0⟩ vis (.onEnterDraw 1) "enters"

#guard threeLeftPlayerTriggerSkipped.stack.isEmpty

/-- Combat damage is not assigned to a player who has left (CR 800.4e). -/
def threeNoCombatToLeftPlayer : Bool :=
  let g := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.markAttacking ogre.id (some (.player ⟨1⟩))
  let g := (g.record (GameEvent.playerLost g.turnNumber ⟨1⟩ .conceded)).record
    (GameEvent.playerLeftGame g.turnNumber ⟨1⟩)
  let asgn := g.defaultCombatAssignment (namedPermanent g "Gray Ogre") true #[]
  asgn.toPlayer == 0

#guard threeNoCombatToLeftPlayer

/-- A cost the leaving player would pay is not paid (CR 800.4f). -/
def threeUnpaidCostCounters : Game :=
  let g := addToHand threeStarted lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, newId) := g.move bolt.id .stack (some ⟨1⟩)
  let g := g.change (.pending (.resolutionChoice ⟨0⟩ (.chooseBool "pay {3} or counter" (some (CostSpec.ofGeneric 3)) 1 .decline (.interp true (some newId)))))
  g.playerLeavesGame ⟨0⟩

#guard !threeUnpaidCostCounters.stack.any (fun e =>
  (threeUnpaidCostCounters.findObject? e.objectId).any (fun o =>
    o.name == "Lightning Bolt"))
#guard threeUnpaidCostCounters.log.any (fun s => mentions s "CR 800.4f")

/-- After Chandra leaves during her turn, Nissa takes the next turn and the
until-next-turn effect still lasts (CR 800.4j / 800.4m). -/
def threeAfterLeftPlayerCurrentTurn : Game :=
  let g := threeStarted.createEffect (.protectionFromEverything ⟨0⟩)
  let g := mustApply g ⟨0⟩ .concede
  passBoth (skipTo g .end 200)

#guard threeAfterLeftPlayerCurrentTurn.activePlayer == ⟨1⟩
#guard threeAfterLeftPlayerCurrentTurn.step == .upkeep
#guard threeAfterLeftPlayerCurrentTurn.protectionFromEverything ⟨0⟩

/-- Chandra's next turn does not begin (CR 800.4k). Effects that last until
that turn expire when it would have begun (CR 800.4m). -/
def threeSkipLeftPlayerTurn : Game :=
  let g := passBoth (skipTo threeAfterLeftPlayerCurrentTurn .end 200)
  passBoth (skipTo g .end 200)

#guard threeSkipLeftPlayerTurn.activePlayer == ⟨1⟩
#guard threeSkipLeftPlayerTurn.step == .upkeep
#guard !(threeSkipLeftPlayerTurn.protectionFromEverything ⟨0⟩)
#guard threeSkipLeftPlayerTurn.log.any (fun s => mentions s "CR 800.4m")
#guard threeSkipLeftPlayerTurn.log.any (fun s => mentions s "Liliana's turn")

/-- Leaving without paying still resolves the inner `unlessPays` effect (CR 800.4f). -/
def unlessPaysLeaveAsked : Game :=
  let g := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Gray Ogre").id
  g.applyEffect ⟨1⟩ (Effect.mkSpell .creature
      (.unlessPays (.controllerOf (.target 0)) (CostSpec.ofGeneric 3) (Instruction.loseLifeFixed 5 .you))
     )
    #[Target.permanent id]

#guard
  match unlessPaysLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool _ (some cs) _ _ (.interp true _) ..) =>
    p == ⟨0⟩ && cs.mana == ManaCost.ofGeneric 3 && unlessPaysLeaveAsked.topInterp?.isSome
  | _ => false

def unlessPaysLeftUnpaid : Game :=
  match unlessPaysLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply unlessPaysLeaveAsked p .concede
  | _ => unlessPaysLeaveAsked

#guard (unlessPaysLeftUnpaid.player ⟨1⟩).life == 15
#guard (unlessPaysLeftUnpaid.player ⟨0⟩).leftTheGame
#guard !unlessPaysLeftUnpaid.over
#guard
  match unlessPaysLeftUnpaid.actor with
  | some p => !(unlessPaysLeftUnpaid.player p).leftTheGame
  | none => false
#guard unlessPaysLeftUnpaid.log.any (fun s => mentions s "CR 800.4f")

/-- Leaving while `may` is pending skips the optional effect. -/
def mayLeaveAsked : Game :=
  threeStarted.applyEffect ⟨0⟩
    (Effect.mkSpell .none (Instruction.may .you none (Instruction.gainLifeFixed 3))) #[]

#guard
  match mayLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ && mayLeaveAsked.topInterp?.isSome
  | _ => false

def mayLeft : Game :=
  match mayLeaveAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply mayLeaveAsked p .concede
  | _ => mayLeaveAsked

#guard
  (mayLeft.player ⟨0⟩).leftTheGame &&
    (mayLeft.player ⟨0⟩).life == 20 &&
    mayLeft.pending == .none &&
    mayLeft.topInterp?.isNone &&
    !mayLeft.over

-- Final discarder leaving during `chooseDiscardCard` clears `conniveSource`
-- (CR 701.50 / 800.4a).
#guard
  let g0 := addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩
  let ogreId := (namedPermanent g0 "Gray Ogre").id
  let gAsk :=
    ((g0.change (.pushContinuationFrame {})).changes #[
      .conniveSource (some ogreId),
      .pending (.resolutionChoice ⟨1⟩ (.chooseObjects {
        prompt := "discard a card", policy := .range 1 1 false,
        action := .discardChain #[], acceptDiscardAlias := true
      }))])
  let gLeft := mustApply gAsk ⟨1⟩ .concede
  gLeft.pending == .none &&
    gLeft.conniveSource.isNone &&
    gLeft.log.any (fun s => mentions s "does not receive a +1/+1 counter")

end Mtg.Engine.Tests.LeavingTests
end

/-! ## Consolidated from `EffectLibraryHand.lean` -/

section
/-! ## Consolidated from `Draw.lean` -/

/-!
# Unified `PlayerOp.drawCards`

A fixed count, one card per tapped Human, one card per fat graveyard, the
discarded hand, mana spent to cast the triggering spell, and the opponent's
offer to have you draw.
-/

namespace Mtg.Engine.DrawTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opponent : PlayerId := ⟨1⟩

def pebble : CardDef := { name := "Pebble", types := #[.artifact] }
def humanDef : CardDef :=
  { name := "Town Human", types := #[.creature], subtypes := #[.human], power := some (.fixed 1), toughness := some (.fixed 1) }

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def pebbleOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Pebble") with
  | some o => o
  | none => panic! "missing Pebble"

/-- A resolving ability whose cause recorded `spent` mana. -/
def withSpent (spent : Nat) : Game :=
  let g := addPermanent afterDraw pebble caster caster
  let src := pebbleOf g
  let causeId : ObjectId := ⟨911⟩
  let g := g.record (GameEvent.manaSpent g.turnNumber caster (Array.replicate spent { mana := .colorless }) (forObject := some causeId))
  let g := g.record (GameEvent.spellCast g.turnNumber caster
    { id := some causeId, controller := some caster, owner := caster } (.hand caster))
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot src) caster
    (spec := { sourceId := some src.id, triggerCauseId := some causeId, triggerCauseStatus := some {} }))
  g.change (.resolvingAbility (some abId))

def drawStep (g : Game) (i : Instruction) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.ofPattern .thisEnters i) none

/- The controller draws the printed count. -/
#guard
  let before := handSize afterDraw caster
  let g := afterDraw.applyTriggeredAbility caster (.onEnterDraw 2) none
  handSize g caster == before + 2

/- Each Human tapped by the previous step is one card. Zero taps draw nothing. -/
#guard
  let g0 := addPermanent (addPermanent afterDraw humanDef caster caster) humanDef caster caster
  let humans := (g0.permanentsOf caster).filter (fun o => g0.hasSubtype o .human) |>.map (·.id)
  let before := handSize g0 caster
  let g1 := g0.applyTriggeredAbility caster .onAttackTapHumansDraw none
  let g2 := mustApply g1 caster (.choosePermanents humans)
  (match g1.pending with | .resolutionChoice p (.chooseObjects ..) => p == caster | _ => false) &&
    handSize g2 caster == before + 2

#guard
  let g0 := addPermanent afterDraw humanDef caster caster
  let before := handSize g0 caster
  let g1 := g0.applyTriggeredAbility caster .onAttackTapHumansDraw none
  let g2 := mustApply g1 caster .decline
  (match g1.pending with | .resolutionChoice p (.chooseObjects ..) => p == caster | _ => false) &&
    handSize g2 caster == before

/- One card for each graveyard with seven or more cards. -/
#guard
  let before := handSize afterDraw caster
  let g := (afterDraw.mill caster 7).applyTriggeredAbility caster
    .onDiesDrawPerFatGraveyard none
  handSize g caster == before + 1

#guard
  let before := handSize afterDraw caster
  let g := afterDraw.applyTriggeredAbility caster .onDiesDrawPerFatGraveyard none
  handSize g caster == before && logContains g "draws no cards"

/- Balin's discarded-hand count is the draw count. A declined discard draws nothing. -/
#guard
  let before := handSize afterDraw caster
  let g1 := afterDraw.applyTriggeredAbility caster (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf") none
  let g2 := mustApply g1 caster .accept
  handSize g2 caster == before

#guard
  let before := handSize afterDraw caster
  let g1 := afterDraw.applyTriggeredAbility caster (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf") none
  let g2 := mustApply g1 caster .decline
  handSize g2 caster == before

/- Mana spent to cast the triggering spell is the draw count. -/
#guard
  let g0 := withSpent 4
  let before := handSize g0 caster
  let g := drawStep g0 (Instruction.draw (.manaSpent .triggerSubject))
  handSize g caster == before + 4

#guard
  let g0 := withSpent 0
  let g := drawStep g0 (Instruction.draw (.manaSpent .triggerSubject))
  handSize g caster == handSize g0 caster

/- Palantír offers the targeted opponent to let you draw (after scrying 2). -/
#guard
  let g0 := addPermanent afterDraw pebble caster caster
  let sid := (pebbleOf g0).id
  let g1 := g0.applyTriggeredAbility caster .onYourEndStepPalantir (some sid) #[.player opponent]
  let lib := (g1.player caster).library
  let top2 := #[lib[lib.size - 1]!, lib[lib.size - 2]!]
  let g2 := mustApply g1 caster (.scry top2 #[])
  match g2.pending with
  | .resolutionChoice p (.chooseBool ..) => p == opponent
  | _ => false

/- You may draw X and discard two when mana was spent. -/
#guard
  let g := (withSpent 4).applyTriggeredAbility caster
    .onCastNoncreatureMayDrawXDiscard2 none
  match g.pending with
  | .resolutionChoice p (.chooseBool ..) => p == caster
  | _ => false

#guard
  let g := (withSpent 0).applyTriggeredAbility caster
    .onCastNoncreatureMayDrawXDiscard2 none
  g.pending == .none && logContains g "No mana was spent to cast that spell"

/- CR 101.4 / 121.2 / 121.2c: triggered multi-opponent draws are unbatched
per card, share one `.oneShotEffect` cause, and draw in APNAP order. -/
#guard
  let g3 :=
    match Start.start {
      seats := #[{ name := "P0", deck := testRedDeck },
                 { name := "P1", deck := testRedDeck },
                 { name := "P2", deck := testRedDeck }]
      startingPlayer := some 2
      seed := 11 } with
    | .ok g => keepOpeningHands g 16
    | .error e => panic! e
  let startIdx := g3.events.size
  let gAfter := g3.applyAbilityEffect ⟨0⟩ { body := Instruction.drawFixed 1 .opponents } #[] none
  let drawEvs := (gAfter.events.extract startIdx gAfter.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  let drawers := drawEvs.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) p _ _)) => p
    | _ => none
  drawEvs.size == 2 &&
    drawers == #[⟨2⟩, ⟨1⟩] &&
    drawEvs[0]!.batch.isSome &&
    drawEvs[0]!.batch != drawEvs[1]!.batch &&
    drawEvs[0]!.cause?.isSome &&
    drawEvs[0]!.cause? == drawEvs[1]!.cause?

end Mtg.Engine.DrawTests

/-! ## Consolidated from `Discard.lean` -/

/-!
# Unified discard instructions (`Instruction.discard*`)

The controller's cards, each opponent, the announced opponent, and the
controller's hand. Optional discard-to-draw and discard-after-mana-spent
execute through unified `Instruction.optional` and `Instruction.ifCond`.
-/

namespace Mtg.Engine.DiscardTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def pebble : CardDef := { name := "Pebble", types := #[.artifact] }

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def pebbleOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Pebble") with
  | some o => o
  | none => panic! "missing Pebble"

/-- A resolving ability whose cause recorded `spent` mana. -/
def withSpent (spent : Nat) : Game :=
  let g := addPermanent afterDraw pebble caster caster
  let src := pebbleOf g
  let causeId : ObjectId := ⟨910⟩
  let g := g.record (GameEvent.manaSpent g.turnNumber caster (Array.replicate spent { mana := .colorless }) (forObject := some causeId))
  let g := g.record (GameEvent.spellCast g.turnNumber caster
    { id := some causeId, controller := some caster, owner := caster } (.hand caster))
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot src) caster
    (spec := { sourceId := some src.id, triggerCauseId := some causeId, triggerCauseStatus := some {} }))
  g.change (.resolvingAbility (some abId))

/- The controller discards the printed count. One card leaves the hand.
An empty hand skips the choice. -/
#guard
  let g0 := step afterDraw (Instruction.discardFixed 1)
  match g0.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) =>
    p == caster && handSize g0 caster == handSize afterDraw caster
  | _ => false

#guard
  let g0 := step afterDraw (Instruction.discardFixed 1)
  let id := (g0.player caster).hand.back!
  let g := mustApply g0 caster (.discard id)
  handSize g caster == handSize g0 caster - 1 &&
    (g.player caster).graveyard.size == (g0.player caster).graveyard.size + 1 &&
    g.pending == .none

#guard
  let g := step afterDraw (Instruction.discardFixed 2)
  g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g := step (emptyHand afterDraw caster) (Instruction.discardFixed 1)
  g.pending == .none && handSize g caster == 0

/- Optional discard to draw 2 cards; empty hand skips cleanly. -/
#guard
  let g := step afterDraw (Effect.triggerMayDiscardDraw 2).body
  match g.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain _ false n _, .. }) => p == caster && n == 2
  | .resolutionChoice p _ => p == caster
  | _ => false

#guard
  let g := step (emptyHand afterDraw caster) (Effect.triggerMayDiscardDraw 2).body
  g.pending == .none && handSize g caster == 0

/- Each opponent discards. An empty hand skips that opponent. -/
#guard
  let g := step afterDraw Effect.triggerEachOpponentDiscards.body
  match g.pending with
  | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) =>
    p == opp && handSize g opp == handSize afterDraw opp
  | _ => false

#guard
  let g := step (emptyHand afterDraw opp) Effect.triggerEachOpponentDiscards.body
  g.pending == .none && handSize g opp == 0

/- The announced opponent discards. No target, or an illegal one, discards nothing. -/
#guard
  let g := step afterDraw (Effect.triggerTargetOpponentDiscards 2).body none #[Target.player opp] .opponent
  g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == opp
    | _ => false

#guard
  let g := step afterDraw (Effect.triggerTargetOpponentDiscards 2).body none #[] .opponent
  g.pending == afterDraw.pending && handSize g opp == handSize afterDraw opp

#guard
  let g := step afterDraw (Effect.triggerTargetOpponentDiscards 1).body none #[Target.player caster] .opponent
  handSize g caster == handSize afterDraw caster &&
    match g.pending with
    | .resolutionChoice _ (.chooseObjects { action := .discardChain .., .. }) => false
    | _ => true

/- Optional discard hand to draw a fixed number offers a choice; accepting discards hand and draws 4. -/
#guard
  let g := step afterDraw (Effect.triggerMayDiscardHandDraw 4).body
  let accepted := mustApply g caster .accept
  let declined := mustApply g caster .decline
  handSize declined caster == handSize afterDraw caster &&
    handSize accepted caster == 4

/- Balin: optional discard hand, draw that many, damage if storied. -/
#guard
  let g0 := addPermanent afterDraw pebble caster caster
  let sid := (pebbleOf g0).id
  let g := step g0 Effect.triggerDiscardHandDrawDamageIfStory.body (some sid)
  handSize g caster == handSize g0 caster && g.pending != .none

/- Conditional discard when mana was spent to cast the causing spell. -/
def discardIfManaSpent : Instruction :=
  Instruction.ifThen (.cmp .gt (.manaSpent .triggerSubject) (.const 0)) (Instruction.discardFixed 2)

#guard
  let g0 := withSpent 3
  let g := step g0 discardIfManaSpent
  g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g0 := withSpent 0
  let g := step g0 discardIfManaSpent
  g.pending == g0.pending && handSize g caster == handSize g0 caster

/- Draw X equal to mana spent, then if mana was spent, discard 2. -/
def drawXThenDiscardTwo : Instruction :=
  .seq #[
    Instruction.draw (.manaSpent .triggerSubject),
    discardIfManaSpent
  ]

#guard
  let g0 := withSpent 4
  let before := handSize g0 caster
  let g := step g0 drawXThenDiscardTwo
  handSize g caster == before + 4 && g.pendingDiscardsLeft == 2 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g0 := withSpent 0
  let g := step g0 drawXThenDiscardTwo
  g.pending == .none && handSize g caster == handSize g0 caster

/- Printed phrases stay intact. -/
#guard TriggeredAbility.resolutionPhrase Effect.triggerEachOpponentDiscards ==
  "for each an opponent, that player discards a card"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerTargetOpponentDiscards 2) ==
  "target opponent discards 2 cards"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerMayDiscardDraw 2) ==
  "you may discard a card. If you do, draw 2 cards"
#guard TriggeredAbility.resolutionPhrase (Effect.triggerMayDiscardHandDraw 4) ==
  "you may discard your hand. If you do, draw 4 cards"

/- CR 118.12a / 701.9b: Thirst for Knowledge's two-card discard shares a single
batch whether paid one card at a time after declining or chosen simultaneously. -/
#guard
  let g0 := insertObject (insertObject Mtg.Engine.Tests.afterDraw pebble caster (.hand caster)) pebble caster (.hand caster)
  let g1 := g0.applyEffect caster Effect.drawThreeDiscardUnlessArtifact #[]
  let pebbles := ((g1.player caster).hand.filter (fun id => (g1.object! id).name == pebble.name)).extract 0 2
  let gSim := mustApply g1 caster (.choosePermanents pebbles)
  let moves := (gSim.events.extract g0.events.size gSim.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  gSim.pending == .none && gSim.discardBatch.isNone &&
    moves.size == 2 && moves[0]!.batch.isSome && moves[0]!.batch == moves[1]!.batch

end Mtg.Engine.DiscardTests

/-! ## Consolidated from `Mill.lean` -/

/-!
# Unified mill instructions (`Instruction.mill` / `PlayerInstr.inspectLibrary`)

The controller, the announced player, the player who lost life, and each
opponent mill cards. Mill-then-put-subtype-into-hand and mill-then-copy-reflexive
execute via unified `Instruction.bind` and `PlayerInstr.inspectLibrary`.
-/

namespace Mtg.Engine.MillTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def elf : CardDef := {
  name := "Mill Elf"
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def relic : CardDef := {
  name := "Mill Relic"
  types := #[.artifact]
}

def bolt : CardDef := {
  name := "Mill Bolt"
  types := #[.instant]
}

def plot : CardDef := {
  name := "Mill Plot"
  types := #[.land]
}

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Replace `p`'s library. The last card is on top. -/
def onlyLibrary (g : Game) (p : PlayerId) (cards : List CardDef) : Game :=
  cards.foldl (fun g c => putOnLibrary g c p)
    (emptyLibrary g p)

def libSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).library.size

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any (fun id => (g.findObject? id).any (·.name == name))

def permanentId (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def step (g : Game) (ab : TriggeredAbility)
    (targets : Array Target := #[])
    (lastKnownPower : Option Int := none)
    (causeController : Option PlayerId := none) : Game :=
  let g :=
    match causeController with
    | none => g
    | some pid =>
      let abId : ObjectId := ⟨g.nextObjectId⟩
      let srcSnap : EventObject := {
        owner := caster, controller := some caster, name := "Mill Source", zone := .battlefield }
      let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId srcSnap caster
        (spec := { triggeredAbility := some ab, triggerCauseController := some pid }))
      let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
      g.changes #[.popStack, .resolvingAbility (some abId)]
  g.applyTriggeredAbility caster ab none targets (lastKnownPower := lastKnownPower)

def stepBody (g : Game) (body : Instruction) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    none targets

def playerMill : TriggeredAbility := .onDrawSecondMillPlayer 1

/- The controller mills the top cards. -/
#guard
  let g0 := putOnLibrary (putOnLibrary afterDraw elf caster) bolt caster
  let g := stepBody g0 (Instruction.mill (.const 2) .you)
  inGraveyard g caster "Mill Bolt" && inGraveyard g caster "Mill Elf" &&
    libSize g caster == libSize g0 caster - 2 &&
    libSize g opp == libSize g0 opp &&
    logContains g "Chandra mills Mill Bolt" &&
    logContains g "Chandra mills Mill Elf"

/- Milling zero cards changes nothing. A short library mills what it has. -/
#guard
  let g0 := putOnLibrary afterDraw elf caster
  let g := stepBody g0 (Instruction.mill (.const 0) .you)
  libSize g caster == libSize g0 caster && g.log.size == g0.log.size

#guard
  let g0 := onlyLibrary afterDraw caster [elf]
  let g := stepBody g0 (Instruction.mill (.const 3) .you)
  inGraveyard g caster "Mill Elf" && libSize g caster == 0 &&
    logContains g "Chandra mills Mill Elf" &&
    logContains g "Chandra mills nothing (empty library)"

#guard
  let g0 := onlyLibrary afterDraw caster []
  let g := stepBody g0 (Instruction.mill (.const 2) .you)
  libSize g caster == 0 &&
    logContains g "Chandra mills nothing (empty library)"

/- The announced player mills, including the controller. Illegal targets are skipped. -/
#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g := step g0 playerMill #[Target.player opp]
  inGraveyard g opp "Mill Bolt" && libSize g caster == libSize g0 caster &&
    logContains g "Nissa mills Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw elf caster
  let g := step g0 playerMill #[Target.player caster]
  inGraveyard g caster "Mill Elf" && logContains g "Chandra mills Mill Elf"

#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g := step g0 playerMill
  !inGraveyard g opp "Mill Bolt" && libSize g opp == libSize g0 opp

#guard
  let g0 := addPermanent (putOnLibrary afterDraw bolt opp) relic caster caster
  let g := step g0 playerMill #[Target.permanent (permanentId g0 "Mill Relic")]
  !inGraveyard g opp "Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g0 := g0.record (GameEvent.playerLost g0.turnNumber opp .conceded)
  let g := step g0 playerMill #[Target.player opp]
  !inGraveyard g opp "Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw bolt opp
  let g0 := g0.createEffect (.protectionFromEverything opp)
  let g := step g0 playerMill #[Target.player opp]
  !inGraveyard g opp "Mill Bolt"

/- The player who lost life mills that many. -/
#guard
  let g0 := putOnLibrary (putOnLibrary afterDraw elf opp) bolt opp
  let g := step g0 .onPlayerLosesLifeMillThatMany
    (lastKnownPower := some 2) (causeController := some opp)
  inGraveyard g opp "Mill Bolt" && inGraveyard g opp "Mill Elf" &&
    libSize g opp == libSize g0 opp - 2 &&
    libSize g caster == libSize g0 caster &&
    logContains g "Nissa mills Mill Bolt"

#guard
  let g0 := putOnLibrary afterDraw elf caster
  let g := step g0 .onPlayerLosesLifeMillThatMany
    (lastKnownPower := some 1) (causeController := some caster)
  inGraveyard g caster "Mill Elf" && logContains g "Chandra mills Mill Elf"

#guard
  let g0 := putOnLibrary afterDraw elf opp
  let missingPower := step g0 .onPlayerLosesLifeMillThatMany (causeController := some opp)
  let zero := step g0 .onPlayerLosesLifeMillThatMany (lastKnownPower := some 0) (causeController := some opp)
  let negative := step g0 .onPlayerLosesLifeMillThatMany (lastKnownPower := some (-1)) (causeController := some opp)
  !inGraveyard missingPower opp "Mill Elf" &&
    !inGraveyard zero opp "Mill Elf" &&
    !inGraveyard negative opp "Mill Elf"

/- Mill then put matching subtype cards into hand: already-in-graveyard cards stay there. -/
#guard
  let g0 := putInGraveyard (onlyLibrary afterDraw caster [relic, elf]) elf caster
  let g := step g0 (.onEnterMillThenSubtypeToHand 2 "Elf")
  inHand g caster "Mill Elf" &&
    inGraveyard g caster "Mill Relic" &&
    inGraveyard g caster "Mill Elf"

#guard
  let g0 := onlyLibrary afterDraw caster [relic]
  let g := step g0 (.onEnterMillThenSubtypeToHand 1 "Elf")
  !inHand g caster "Mill Relic" && inGraveyard g caster "Mill Relic"

/- Each opponent mills; reflexive trigger fires only if at least one card was milled. -/
#guard
  let g0 := onlyLibrary afterDraw opp [plot]
  let g := step g0 .onCastSecondSpellMillThenCopy
  inGraveyard g opp "Mill Plot"

#guard
  let g0 := onlyLibrary afterDraw opp []
  let g := step g0 .onCastSecondSpellMillThenCopy
  g.stack.isEmpty

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation (.onDrawSecondMillPlayer 3) ==
  "Whenever you draw your second card each turn, target player mills 3 cards."
#guard TriggeredAbility.toNotation .onPlayerLosesLifeMillThatMany ==
  "Whenever a player loses life, that player mills that much cards."
#guard TriggeredAbility.toNotation (.onEnterMillThenSubtypeToHand 4 "Elf") ==
  "When this permanent enters, mill 4 cards. Put any number of Elf card(s) from among them into your hand."
#guard TriggeredAbility.toNotation .onCastSecondSpellMillThenCopy ==
  "Whenever you cast your second spell each turn, each opponent mills 2 cards. If the number of cards moved this way is 1 or greater, when you do, exile target enchantment, instant, or sorcery card with mana value that object's mana value or less from an opponent's graveyard; copy the objects from step 1. you may cast up to 1 of the objects from step 1 now without paying their mana costs."

end Mtg.Engine.MillTests

/-! ## Consolidated from `RevealFromHand.lean` -/

/-!
# Unified reveal-from-hand instructions (`PlayerInstr.reveal`)

Cloak and Dagger reveals an opponent's hand and exiles a nonland card from
it or the chosen creature until the source leaves. Klaw reveals 1 + creature
cards in your graveyard from target player's hand and discards one.
-/

namespace Mtg.Engine.RevealFromHandTests

open Mtg.Engine
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def sourceCard : CardDef := {
  name := "Cloak Source"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def bear : CardDef := {
  name := "Reveal Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def spell : CardDef := {
  name := "Reveal Bolt"
  types := #[.instant]
}

def plot : CardDef := {
  name := "Reveal Plot"
  types := #[.land]
}

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def clearHand (g : Game) (p : PlayerId) : Game :=
  (g.player p).hand.foldl (fun g id => (g.move id (.library p) none).1) g

def withSource (g : Game) : Game :=
  addPermanent g sourceCard caster caster

def cloakAbility : TriggeredAbility :=
  Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]!

def klawAbility : TriggeredAbility :=
  .onEnter Effect.enterRevealDiscardFromHand

/- The chosen creature an opponent controls is exiled until the source
leaves, and returns when the source leaves. Declining only reveals. -/
#guard
  let g0 := addPermanent (withSource afterDraw) bear opp opp
  let src := obj g0 "Cloak Source"
  let victim := obj g0 "Reveal Bear"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp, Target.permanent victim.id]
  let g := mustApply gPrompt caster (.choosePermanents #[victim.id])
  inExile g "Reveal Bear" && !onBattlefield g "Reveal Bear" &&
    (obj g "Cloak Source").linkedExile.size == 1 &&
    logContains g "reveals their hand" &&
    (let (g, _) := g.move (obj g "Cloak Source").id (.graveyard caster) none
     onBattlefield g "Reveal Bear" && logContains g "returns to the battlefield")

#guard
  let g0 := addPermanent (withSource afterDraw) bear opp opp
  let src := obj g0 "Cloak Source"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id) #[Target.player opp]
  let g := if gPrompt.pending == .none then gPrompt else mustApply gPrompt caster .decline
  onBattlefield g "Reveal Bear" && !inExile g "Reveal Bear" &&
    (obj g "Cloak Source").linkedExile.isEmpty &&
    logContains g "reveals their hand"

/- A source that has already left still reveals; nothing is exiled. -/
#guard
  let g0 := addPermanent (withSource afterDraw) bear opp opp
  let src := obj g0 "Cloak Source"
  let victim := obj g0 "Reveal Bear"
  let (g1, _) := g0.move src.id (.graveyard caster) none
  let g := g1.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp, Target.permanent victim.id]
  onBattlefield g "Reveal Bear" && !inExile g "Reveal Bear" &&
    logContains g "reveals their hand"

/- A creature the announced opponent does not control is not exiled. -/
#guard
  let g0 := addPermanent (withSource afterDraw) bear caster caster
  let src := obj g0 "Cloak Source"
  let victim := obj g0 "Reveal Bear"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp, Target.permanent victim.id]
  let bearOffered :=
    match gPrompt.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.contains victim.id
    | _ => false
  let g := if gPrompt.pending == .none then gPrompt else mustApply gPrompt caster .decline
  !bearOffered && onBattlefield g "Reveal Bear" && !inExile g "Reveal Bear" &&
    logContains g "reveals their hand"

/- A nonland card from the announced player's hand is exiled until the
source leaves, then returns to that hand. A land stays put. -/
#guard
  let g0 := putInHand (withSource afterDraw) spell opp
  let src := obj g0 "Cloak Source"
  let card := anyObj g0 "Reveal Bolt"
  let gPrompt := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp]
  let g := mustApply gPrompt caster (.choosePermanents #[card.id])
  inExile g "Reveal Bolt" && !inHand g opp "Reveal Bolt" &&
    (obj g "Cloak Source").linkedExile.size == 1 &&
    (let (g, _) := g.move (obj g "Cloak Source").id (.graveyard caster) none
     inHand g opp "Reveal Bolt")

#guard
  let g0 := clearHand (withSource afterDraw) opp
  let g0 := putInHand g0 plot opp
  let src := obj g0 "Cloak Source"
  let g := g0.applyTriggeredAbility caster cloakAbility (some src.id)
    #[Target.player opp]
  g.pending == .none && inHand g opp "Reveal Plot" && !inExile g "Reveal Plot" &&
    (obj g "Cloak Source").linkedExile.isEmpty

/- The announced player interactively chooses 1 + creature cards in the controller's graveyard
to reveal from hand, then the controller chooses one of the revealed cards to discard. -/
#guard
  let g0 := afterDraw
  let n := handSize g0 opp
  let g := g0.applyTriggeredAbility caster klawAbility none #[Target.player opp]
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == opp && n > 1 && spec.candidates.size == n && spec.policy == .range 1 1 false &&
      let pick := spec.candidates[0]!
      let g1 := mustApply g opp (.choosePermanents #[pick])
      g1.pending == .none && handSize g1 opp == n - 1 &&
        (g1.followMovedToZone? pick (· == .graveyard opp)).isSome
  | _ => false

#guard
  let g0 := putInGraveyard (putInGraveyard afterDraw bear caster) bear caster
  let g0 := putInGraveyard g0 spell caster
  let n := handSize g0 opp
  let g := g0.applyTriggeredAbility caster klawAbility none #[Target.player opp]
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == opp && n > 3 && spec.candidates.size == n && spec.policy == .range 3 3 false &&
      let rev := spec.candidates.extract 0 3
      let g1 := mustApply g opp (.choosePermanents rev)
      match g1.pending with
      | .resolutionChoice q (.chooseObjects spec2) =>
        q == caster && spec2.candidates == rev && spec2.policy == .range 1 1 false &&
          let disc := rev[1]!
          let g2 := mustApply g1 caster (.choosePermanents #[disc])
          g2.pending == .none && handSize g2 opp == n - 1 &&
            (g2.followMovedToZone? disc (· == .graveyard opp)).isSome &&
            (g2.player opp).hand.contains rev[0]! &&
            (g2.player opp).hand.contains rev[2]!
      | _ => false
  | _ => false

#guard
  let g0 := clearHand afterDraw opp
  let g0 := putInHand g0 spell opp
  let g0 := putInGraveyard (putInGraveyard g0 bear caster) bear caster
  let g := g0.applyTriggeredAbility caster klawAbility none #[Target.player opp]
  g.pending == .none && handSize g opp == 0 && !inHand g opp "Reveal Bolt" &&
    (g.player opp).graveyard.any (fun id => (g.findObject? id).any (·.name == "Reveal Bolt")) &&
    logContains g "reveals 1 card(s) (all, if fewer than 3)"

#guard
  let g := afterDraw.applyTriggeredAbility caster klawAbility none #[]
  handSize g opp == handSize afterDraw opp

/- Printed notations and target metadata stay intact. -/
#guard TriggeredAbility.toNotation klawAbility ==
  "When this permanent enters, target player reveals a number of cards from their hand equal to 1 plus the number of creature cards in your graveyard. You choose one of them. That player discards that card."
#guard cloakAbility.effect.targets.slots.size == 2 &&
  !cloakAbility.effect.targets.slots[0]!.allowsZero &&
  cloakAbility.effect.targets.slots[1]!.allowsZero
#guard !Effect.enterRevealDiscardFromHand.allowsZeroTargets

end Mtg.Engine.RevealFromHandTests

/-! ## Consolidated from `RevealLibrary.lean` -/

/-!
# Unified library inspection instructions (`PlayerInstr.inspectLibrary`)

Reveal top N and put a random creature onto the battlefield, reveal until a
creature (battlefield if MV ≤ lands, else hand), reveal until a Saga,
Gríma's exile until instant/sorcery for free cast, and Black Widow's exile
until nonland all execute through `PlayerInstr.inspectLibrary`.
-/

namespace Mtg.Engine.RevealLibraryTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def bear : CardDef := {
  name := "Reveal Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def elf : CardDef := {
  name := "Reveal Elf"
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def costly : CardDef := {
  name := "Costly Bear"
  manaCost := ManaCost.ofGeneric 2
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def plot : CardDef := {
  name := "Reveal Plot"
  types := #[.land]
}

def relic : CardDef := {
  name := "Reveal Relic"
  types := #[.artifact]
}

def bolt : CardDef := {
  name := "Reveal Bolt"
  types := #[.instant]
}

def tale : CardDef := {
  name := "Reveal Tale"
  types := #[.enchantment]
  subtypes := #[.saga]
  triggeredAbilities := #[TriggeredAbility.sagaChapter 1 (Effect.gainLife 1)]
}

def spy : CardDef := {
  name := "Widow Source"
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 2)
}

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Replace `p`'s library. The last card is on top. -/
def onlyLibrary (g : Game) (p : PlayerId) (cards : List CardDef) : Game :=
  cards.foldl (fun g c => putOnLibrary g c p)
    (emptyLibrary g p)

def withLands (g : Game) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addPermanent g plot caster caster) g

def stepRaw (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster ab sourceId targets

def step (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  (stepRaw g ab sourceId targets).resolveRandom

def libNames (g : Game) (p : PlayerId) : List String :=
  (g.player p).library.toList.map fun id =>
    (g.findObject? id).map (·.name) |>.getD ""

def inLib (g : Game) (p : PlayerId) (name : String) : Bool :=
  libNames g p |>.contains name

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def libId (g : Game) (p : PlayerId) (name : String) : ObjectId :=
  match (g.player p).library.find? (fun id => (g.findObject? id).any (·.name == name)) with
  | some id => id
  | none => panic! s!"missing {name}"

def ordered (g : Game) (ids : Array ObjectId := #[]) : Game :=
  match g.supplyOrder ids with
  | .ok g => g
  | .error e => panic! e

def spyId (g : Game) : ObjectId :=
  match g.battlefield.find? (·.name == "Widow Source") with
  | some o => o.id
  | none => panic! "missing Widow Source"

def noteHit (g : Game) (p : PlayerId) : Game :=
  let g :=
    if onBattlefield g "Widow Source" then g
    else addPermanent g spy caster caster
  g.noteCombatDamageTo p (g.snapshot (g.object! (spyId g)))

/- Reveal top N, put a random creature onto the battlefield, rest on bottom. -/
#guard
  let g0 := onlyLibrary (onlyLibrary afterDraw caster [relic, plot, bear]) opp [bolt]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 2)
  onBattlefield g "Reveal Bear" && !inLib g caster "Reveal Bear" &&
    libNames g caster == ["Reveal Plot", "Reveal Relic"] &&
    libNames g opp == ["Reveal Bolt"]

#guard
  let g0 := onlyLibrary afterDraw caster [relic, plot]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 1)
  !onBattlefield g "Reveal Plot" &&
    libNames g caster == ["Reveal Plot", "Reveal Relic"]

#guard
  let g0 := onlyLibrary afterDraw caster [plot, bear]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 5)
  onBattlefield g "Reveal Bear" && libNames g caster == ["Reveal Plot"]

#guard
  let g0 := onlyLibrary afterDraw caster [plot, bear, elf]
  let g := stepRaw g0 (.onDiesRevealTopPutRandomCreature 3)
  let bearId := libId g caster "Reveal Bear"
  let elfId := libId g caster "Reveal Elf"
  let waiting :=
    match g.pending with
    | .resolveRandom (.chooseObject ids) =>
      ids == #[bearId, elfId] && !onBattlefield g "Reveal Bear" && !onBattlefield g "Reveal Elf"
    | _ => false
  let g := ordered g #[elfId]
  waiting && onBattlefield g "Reveal Elf" && !onBattlefield g "Reveal Bear"

#guard
  let g0 := onlyLibrary afterDraw caster [plot, bear, elf]
  let g := step g0 (.onDiesRevealTopPutRandomCreature 3)
  let bears := onBattlefield g "Reveal Bear"
  let elves := onBattlefield g "Reveal Elf"
  bears != elves && inLib g caster "Reveal Plot"

/- Reveal until a creature: MV ≤ lands enters battlefield, otherwise hand. -/
#guard
  let g0 := onlyLibrary afterDraw caster [elf, plot, bear]
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  onBattlefield g "Reveal Bear" && !inHand g caster "Reveal Bear" &&
    libNames g caster == ["Reveal Elf", "Reveal Plot"]

#guard
  let g0 := onlyLibrary afterDraw caster [plot, costly]
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  inHand g caster "Costly Bear" && !onBattlefield g "Costly Bear" &&
    libNames g caster == ["Reveal Plot"]

#guard
  let g0 := withLands (onlyLibrary afterDraw caster [plot, costly]) 2
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  onBattlefield g "Costly Bear" && !inHand g caster "Costly Bear"

#guard
  let g0 := withLands (onlyLibrary afterDraw caster [costly]) 1
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  inHand g caster "Costly Bear" && !onBattlefield g "Costly Bear"

#guard
  let g0 := onlyLibrary afterDraw caster []
  let g := step g0 .onNontokenYouControlDiesRevealCreature
  (g.player caster).library.isEmpty

/- Reveal until a Saga: Saga enters battlefield, rest on bottom. -/
#guard
  let g0 := onlyLibrary afterDraw caster [relic, plot, tale]
  let g := step g0 .onFinalSagaChapterRevealSaga
  onBattlefield g "Reveal Tale" &&
    libNames g caster == ["Reveal Relic", "Reveal Plot"]

#guard
  let g0 := onlyLibrary afterDraw caster [tale]
  let g := step g0 .onFinalSagaChapterRevealSaga
  onBattlefield g "Reveal Tale" && (g.player caster).library.isEmpty

#guard
  let g0 := onlyLibrary afterDraw caster [bolt, plot]
  let g := step g0 .onFinalSagaChapterRevealSaga
  !onBattlefield g "Reveal Bolt" && !onBattlefield g "Reveal Plot" &&
    inLib g caster "Reveal Bolt" && inLib g caster "Reveal Plot"

/- Gríma: damaged player exiles until instant or sorcery and offers free cast. -/
#guard
  let g0 := onlyLibrary (onlyLibrary afterDraw opp [relic, bolt]) caster [bear]
  let g0 := noteHit g0 opp
  let g := step g0 .onCombatDamageImpulseInstantSorcery
  inExile g "Reveal Bolt" && inLib g opp "Reveal Relic" &&
    libNames g caster == ["Reveal Bear"] &&
    g.pending != .none

#guard
  let g0 := onlyLibrary afterDraw opp [plot, bolt]
  let g0 := noteHit g0 opp
  let g := step g0 .onCombatDamageImpulseInstantSorcery
  inExile g "Reveal Bolt" && g.pending != .none

/- Black Widow: damaged player exiles until nonland; may put +1/+1 counter or cast exiled card. -/
#guard
  let g0 := onlyLibrary (addPermanent afterDraw spy caster caster) opp [plot, bolt]
  let src := spyId g0
  let g := step g0 (.onWatch Effect.watchCombatDamageExileUntilNonland) (some src) #[Target.player opp]
  let declined := mustApply g caster .decline
  inExile g "Reveal Bolt" && libNames g opp == ["Reveal Plot"] &&
    (declined.objects.any fun o =>
      o.name == "Reveal Bolt" && o.zone == .exile && (declined.playPermission o).isSome)

#guard
  let g0 := onlyLibrary afterDraw opp [plot, bolt]
  let g := step g0 (.onWatch Effect.watchCombatDamageExileUntilNonland) none #[Target.player opp]
  inExile g "Reveal Bolt" && libNames g opp == ["Reveal Plot"] &&
    (g.objects.any fun o =>
      o.name == "Reveal Bolt" && o.zone == .exile && (g.playPermission o).isSome)

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation (.onDiesRevealTopPutRandomCreature 4) ==
  "When this creature dies, reveal the top four cards of your library. Put a creature card(s) from among them at random onto the battlefield under your control. Put the rest on the bottom of your library in a random order."
#guard TriggeredAbility.toNotation .onNontokenYouControlDiesRevealCreature ==
  "Whenever a nontoken creature you control dies, reveal cards from the top of your library until you reveal a creature card. Put the rest on the bottom of your library in a random order. If there is those objects matching permanent with mana value the number of lands you control or less, return those cards onto the battlefield under your control. Otherwise, put those cards into its owner's hand. This ability triggers only once each turn."
#guard TriggeredAbility.toNotation .onFinalSagaChapterRevealSaga ==
  "Whenever the final chapter ability of a Saga you control resolves, reveal cards from the top of your library until you reveal a Saga card. Put all of them onto the battlefield under your control. Put the rest on the bottom of your library in a random order. This ability triggers only once each turn."
#guard TriggeredAbility.toNotation .onCombatDamageImpulseInstantSorcery ==
  "Whenever this deals combat damage to a player, exile cards from the top of that player's library until you exile an instant or sorcery card. You may cast those cards matching instant or sorcery now without paying their mana costs. Put those cards on the bottom of its owner's library in a random order."

end Mtg.Engine.RevealLibraryTests

/-! ## Consolidated from `SearchLibrary.lean` -/

/-!
# Unified library-search instructions (`PlayerOp.searchLibrary`)

A Forest onto the battlefield, a basic land into hand, a basic land you
may put on top, and a Dragon from hand or library all execute via
`PlayerOp.searchLibrary` in `Game/Interpreter.lean`. Printed phrases stay
intact and changeling cards match creature subtypes in hand and library
(CR 702.73a).
-/

namespace Mtg.Engine.SearchLibraryTests

open Mtg.Engine
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def forest : CardDef := {
  name := "Search Forest"
  types := #[.land]
  supertypes := #[.basic]
  subtypes := #[.forest]
}

def mountain : CardDef := {
  name := "Search Mountain"
  types := #[.land]
  supertypes := #[.basic]
  subtypes := #[.mountain]
}

def canopy : CardDef := {
  name := "Search Canopy"
  types := #[.land]
  subtypes := #[.forest, .island]
}

def dragon : CardDef := {
  name := "Search Dragon"
  types := #[.creature]
  subtypes := #[.dragon]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
}

def handDragon : CardDef := {
  name := "Hand Dragon"
  types := #[.creature]
  subtypes := #[.dragon]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
}

def drake : CardDef := {
  name := "Search Drake"
  types := #[.creature]
  subtypes := #[.drake]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def light : CardDef := {
  name := "Search Light"
  types := #[.enchantment]
}

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Replace `p`'s library. The last card is on top. -/
def onlyLibrary (g : Game) (p : PlayerId) (cards : List CardDef) : Game :=
  cards.foldl (fun g c => putOnLibrary g c p)
    (emptyLibrary g p)

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inLibrary (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).library.any (fun id => (g.findObject? id).any (·.name == name))

def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any (fun id => (g.findObject? id).any (·.name == name))

def onBattlefield (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def permanent (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def shuffledSince (before : Nat) (g : Game) : Bool :=
  (g.log.extract before g.log.size).any (fun s => mentions s "shuffles their library")

def searchForestTapped : Effect :=
  { body := .player (.searchLibrary {
      zones := .libraryOf .you
      filter := .hasSubtype (.literal .forest)
      count := .upTo (.const 1)
      dest := .battlefield .controller
      mods := { tapped := true }
      reveal := false
      shuffle := true
    }) }

def searchBasicOnTop : Effect :=
  { body := .optional .you none (.player (.searchLibrary {
      zones := .libraryOf .you
      filter := .all #[.hasSupertype .basic, .hasType .land]
      count := .upTo (.const 1)
      dest := .library .owner .top
      reveal := true
      shuffle := true
    })) .noop }

def searchDragon (tapped : Bool := false) : Effect :=
  { body := .player (.searchLibrary {
      zones := { zones := #[.hand, .library], owner := .ofPlayer .you }
      filter := .hasSubtype (.literal .dragon)
      count := .upTo (.const 1)
      dest := .battlefield .controller
      mods := { tapped }
      reveal := false
      shuffle := true
    }) }

def stepEffect (g : Game) (e : Effect) (sourceId : Option ObjectId := none) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId #[]

/-- Answer an optional or multi-zone search, then take the first eligible card
(or decline if none are eligible). For hand-and/or-library searches, declines
searching the library when a matching card is already in hand. -/
def takeSearch (g : Game) : Game :=
  match g.pending, g.actor with
  | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch searchSpec _ _ zones) ..), some p =>
    let eligible := searchSpec.candidates
    let handElig := eligible.filter (fun id => (g.findObject? id).any (·.zone == .hand p))
    if zones.contains .hand && !handElig.isEmpty then
      let g := mustApply g p .decline
      match g.pending, g.actor with
      | .resolutionChoice _ (.chooseObjects spec), some q =>
        let n := match spec.policy with | .range _ hi _ _ => hi | _ => 1
        if spec.candidates.isEmpty then mustApply g q .decline
        else mustApply g q (.choosePermanents (spec.candidates.extract 0 n))
      | _, _ => g
    else if eligible.isEmpty then mustApply g p .decline
    else
      let g := mustApply g p .accept
      match g.pending, g.actor with
      | .resolutionChoice _ (.chooseObjects spec), some q =>
        let n := match spec.policy with | .range _ hi _ _ => hi | _ => 1
        if spec.candidates.isEmpty then mustApply g q .decline
        else mustApply g q (.choosePermanents (spec.candidates.extract 0 n))
      | _, _ => g
  | .resolutionChoice _ (.chooseObjects spec), some p =>
    let count := match spec.policy with | .range _ hi _ _ => hi | _ => 1
    if spec.candidates.isEmpty then mustApply g p .decline
    else mustApply g p (.choosePermanents (spec.candidates.extract 0 count))
  | _, _ => g

def declineSearch (g : Game) : Game :=
  match g.pending, g.actor with
  | .resolutionChoice _ _, some p => mustApply g p .decline
  | _, _ => g

def withQuest (n : Nat) : Game :=
  let g := addPermanent afterDraw light caster caster
  let o := lastPermanent g
  g.recordPutCounters o.id .quest n

#guard isForestCard forest && isBasicLandCard forest
#guard isBasicLandCard mountain && !isForestCard mountain
#guard isForestCard canopy && !isBasicLandCard canopy
#guard dragon.subtypes.contains .dragon && !drake.subtypes.contains .dragon

/- A Forest enters untapped, without summoning sickness, and without
spending a land play. A Mountain stays in the library. The library is
shuffled. A non-empty library with no matching cards still pauses so the
player can look at the entire library (CR 701.23a), then shuffles on decline. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [mountain, forest]
  let played := g0.loggedLandsPlayed caster
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 Effect.triggerSearchForest)
  onBattlefield g "Search Forest" && !onBattlefield g "Search Mountain" &&
    inLibrary g caster "Search Mountain" && !inLibrary g caster "Search Forest" &&
    !(permanent g "Search Forest").status.tapped &&
    !g.hasSummoningSickness (permanent g "Search Forest") &&
    g.loggedLandsPlayed caster == played &&
    shuffledSince before g &&
    logContains g "puts Search Forest onto the battlefield" &&
    !logContains g "onto the battlefield tapped"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [canopy]
  let g := takeSearch (stepEffect g0 Effect.triggerSearchForest)
  onBattlefield g "Search Canopy" &&
    !(permanent g "Search Canopy").status.tapped &&
    logContains g "puts Search Canopy onto the battlefield"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [mountain]
  let before := g0.log.size
  let offered := stepEffect g0 Effect.triggerSearchForest
  let g := declineSearch offered
  (match offered.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.isEmpty | _ => false) &&
    g.pending == .none && !onBattlefield g "Search Mountain" &&
    inLibrary g caster "Search Mountain" && shuffledSince before g &&
    logContains g "finds no Forest card"

/- Failing to find still shuffles. The Forest stays in the library. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest]
  let before := g0.log.size
  let g := declineSearch (stepEffect g0 Effect.triggerSearchForest)
  !onBattlefield g "Search Forest" && inLibrary g caster "Search Forest" &&
    shuffledSince before g

/- A basic land is revealed and put into hand. A nonbasic Forest is not
a basic land, so searching pauses with no eligible cards (CR 701.23a),
then declining finds nothing and shuffles. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest, mountain]
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 Effect.triggerSearchBasicLandToHand)
  inHand g caster "Search Forest" && !onBattlefield g "Search Forest" &&
    inLibrary g caster "Search Mountain" && shuffledSince before g &&
    logContains g "reveals Search Forest and puts it into their hand"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [canopy]
  let before := g0.log.size
  let offered := stepEffect g0 Effect.triggerSearchBasicLandToHand
  let g := declineSearch offered
  (match offered.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.isEmpty | _ => false) &&
    g.pending == .none && inLibrary g caster "Search Canopy" &&
    !inHand g caster "Search Canopy" && shuffledSince before g &&
    logContains g "finds no basic land card"

/- You may put a basic land on top. Declining does not shuffle. Accepting
with a non-empty library pauses to look at the entire library even when no
basic land is present, and shuffles on decline. Accepting an empty library
finds nothing and does shuffle. -/
#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest, mountain]
  let found := (g0.player caster).library[0]!
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 searchBasicOnTop)
  (g.player caster).library.back? == some found &&
    inLibrary g caster "Search Mountain" && inLibrary g caster "Search Forest" &&
    !onBattlefield g "Search Forest" && shuffledSince before g &&
    logContains g "reveals Search Forest" &&
    logContains g "on top of their library"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [forest, mountain]
  let lib := (g0.player caster).library
  let before := g0.log.size
  let g := declineSearch (stepEffect g0 searchBasicOnTop)
  (g.player caster).library == lib && !shuffledSince before g &&
    logContains g "doesn't search their library"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [canopy]
  let before := g0.log.size
  let offered := stepEffect g0 searchBasicOnTop
  let looking := mustApply offered caster .accept
  let g := declineSearch looking
  (match looking.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.isEmpty | _ => false) &&
    g.pending == .none && shuffledSince before g &&
    logContains g "finds no basic land card"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster []
  let before := g0.log.size
  let offered := stepEffect g0 searchBasicOnTop
  let g := mustApply offered caster .accept
  g.pending == .none && shuffledSince before g

/- Hand-and/or-library search: declining the library search looks only at hand
and does not shuffle; accepting looks at the entire library and always shuffles
afterward (even if the chosen card came from hand or nothing was found). -/
#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster [drake]) dragon caster
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 (searchDragon))
  onBattlefield g "Search Dragon" && !inHand g caster "Search Dragon" &&
    inLibrary g caster "Search Drake" && !onBattlefield g "Search Drake" &&
    (permanent g "Search Dragon").status.summoningSick &&
    !(permanent g "Search Dragon").status.tapped &&
    !shuffledSince before g &&
    logContains g "puts Search Dragon onto the battlefield"

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [drake, dragon]
  let before := g0.log.size
  let g := takeSearch (stepEffect g0 (searchDragon))
  onBattlefield g "Search Dragon" && inLibrary g caster "Search Drake" &&
    shuffledSince before g &&
    logContains g "puts Search Dragon onto the battlefield"

#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster [dragon])
    handDragon caster
  let libId := (g0.player caster).library.back!
  let handId := (g0.player caster).hand.back!
  let before := g0.log.size
  let offered := stepEffect g0 (searchDragon)
  let fromHandOnly := takeSearch offered
  let searchingBoth := mustApply offered caster .accept
  let fromLib := mustApply searchingBoth caster (.choosePermanents #[libId])
  let fromHandAfterLibSearch := mustApply searchingBoth caster (.choosePermanents #[handId])
  onBattlefield fromHandOnly "Hand Dragon" && inLibrary fromHandOnly caster "Search Dragon" &&
    !shuffledSince before fromHandOnly &&
    onBattlefield fromLib "Search Dragon" && inHand fromLib caster "Hand Dragon" &&
    shuffledSince before fromLib &&
    onBattlefield fromHandAfterLibSearch "Hand Dragon" &&
    inLibrary fromHandAfterLibSearch caster "Search Dragon" &&
    shuffledSince before fromHandAfterLibSearch

#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster []) dragon opp
  let g0 := onlyLibrary g0 opp [dragon]
  let before := g0.log.size
  let offered := stepEffect g0 (searchDragon)
  let gDecline := declineSearch offered
  let gAccept := mustApply offered caster .accept
  gDecline.pending == .none && !shuffledSince before gDecline &&
    gAccept.pending == .none && !onBattlefield gAccept "Search Dragon" &&
    inHand gAccept opp "Search Dragon" && inLibrary gAccept opp "Search Dragon" &&
    shuffledSince before gAccept

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [dragon]
  let before := g0.log.size
  let offered := stepEffect g0 (searchDragon)
  let gSkip := declineSearch offered
  let gFail := declineSearch (mustApply offered caster .accept)
  !onBattlefield gSkip "Search Dragon" && inLibrary gSkip caster "Search Dragon" &&
    !shuffledSince before gSkip &&
    !onBattlefield gFail "Search Dragon" && inLibrary gFail caster "Search Dragon" &&
    shuffledSince before gFail

/- Six quest counters sacrifice the source and search. Fewer than six
do not. A missing source does not search. -/
#guard
  let g0 := onlyLibrary (emptyHand (withQuest 5) caster) caster [dragon]
  let src := lastPermanent g0
  let before := g0.log.size
  let g := takeSearch (g0.applyTriggeredAbility caster .onMountainEntersQuestThenDragon
    (some src.id))
  !onBattlefield g "Search Light" && inGraveyard g caster "Search Light" &&
    onBattlefield g "Search Dragon" && shuffledSince before g &&
    logContains g "Search Light is sacrificed"

#guard
  let g0 := onlyLibrary (emptyHand (withQuest 4) caster) caster [dragon]
  let src := lastPermanent g0
  let before := g0.log.size
  let g := g0.applyTriggeredAbility caster .onMountainEntersQuestThenDragon (some src.id)
  onBattlefield g "Search Light" && (permanent g "Search Light").status.quest == 5 &&
    inLibrary g caster "Search Dragon" && !shuffledSince before g &&
    g.pending == .none

#guard
  let g0 := onlyLibrary (emptyHand afterDraw caster) caster [dragon]
  let before := g0.log.size
  let g := g0.applyTriggeredAbility caster .onMountainEntersQuestThenDragon none
  !onBattlefield g "Search Dragon" && inLibrary g caster "Search Dragon" &&
    !shuffledSince before g

/- Tapped search variants put the found permanent onto the battlefield tapped. -/
#guard
  let g0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster
    [forest, mountain, dragon]) handDragon caster
  let g := takeSearch (stepEffect g0 searchForestTapped)
  onBattlefield g "Search Forest" && (permanent g "Search Forest").status.tapped &&
    inLibrary g caster "Search Mountain" && !onBattlefield g "Search Mountain"

/- Printed phrases and notations stay intact. -/
#guard TriggeredAbility.resolutionPhrase Effect.triggerSearchForest ==
  "search your library for a Forest card, put it onto the battlefield, then shuffle"
#guard TriggeredAbility.resolutionPhrase Effect.triggerSearchBasicLandToHand ==
  "search your library for a basic land card, reveal it, put it into your hand, then shuffle"
#guard TriggeredAbility.toNotation .onEnterSearchForest ==
  "When this permanent enters, search your library for a Forest card, put it onto the battlefield, then shuffle."
#guard TriggeredAbility.toNotation .onEnterSearchBasicToHand ==
  "When this permanent enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle."
#guard TriggeredAbility.toNotation (.onEnterGainLifeSearchBasicOnTop 2) ==
  "When this permanent enters, you gain 2 life. You may search your library for a basic land card, reveal it, then shuffle and put that card on top."
#guard TriggeredAbility.toNotation .onMountainEntersQuestThenDragon ==
  "Whenever a Mountain you control enters, put a quest counter on this permanent. If the number of quest counters on this permanent is 6 or greater, sacrifice this permanent; if you do, search your hand and/or library for a Dragon card, put it onto the battlefield under your control, then shuffle."

/- CR 702.73a: Off-battlefield changeling creature cards have all creature types
in library and hand (such as Dragon), and do not have noncreature land subtypes
(such as Forest). -/
def changelingCard : CardDef := {
  name := "Search Changeling"
  types := #[.creature]
  subtypes := #[.shapeshifter]
  keywords := #[Keyword.changeling]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

#guard changelingCard.hasSubtype .dragon && !changelingCard.hasSubtype .forest

#guard
  let gLib0 := onlyLibrary (emptyHand afterDraw caster) caster [mountain, changelingCard]
  let gLib := takeSearch (stepEffect gLib0 (searchDragon))
  let gHand0 := putInHand (onlyLibrary (emptyHand afterDraw caster) caster [mountain]) changelingCard caster
  let gHand := takeSearch (stepEffect gHand0 (searchDragon))
  let gForest := takeSearch (stepEffect gLib0 Effect.triggerSearchForest)
  onBattlefield gLib "Search Changeling" &&
    !inLibrary gLib caster "Search Changeling" &&
    onBattlefield gHand "Search Changeling" &&
    !inHand gHand caster "Search Changeling" &&
    !onBattlefield gForest "Search Changeling" &&
    inLibrary gForest caster "Search Changeling"

end Mtg.Engine.SearchLibraryTests

/-! ## Consolidated from `MayCast.lean` -/

/-!
# Unified `StackOp.mayCastOrPlay` triggers

Graveyard casts, hand casts limited by legendary Wizards, hand casts limited
by last-known damage, and the impulse cast after revealing until an instant or
sorcery card from the damaged player's library.
-/

namespace Mtg.Engine.MayCastTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def victim : PlayerId := ⟨1⟩

def wizard : CardDef := {
  name := "Test Wizard"
  types := #[.creature]
  supertypes := #[.legendary]
  subtypes := #[.human, .wizard]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def costly : CardDef := {
  name := "Costly Sorcery"
  manaCost := ManaCost.ofGeneric 4
  types := #[.sorcery]
}

def bauble : CardDef := {
  name := "Test Bauble"
  types := #[.artifact]
}

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putOnLibrary (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

def namedId (g : Game) (ids : Array ObjectId) (name : String) : Option ObjectId :=
  ids.find? (fun id => (g.findObject? id).any (·.name == name))

def permanentId (g : Game) (name : String) : Option ObjectId :=
  match g.battlefield.find? (fun o => o.name == name) with
  | some o => some o.id
  | none => none

def inList (g : Game) (ids : Array ObjectId) (name : String) : Bool :=
  (namedId g ids name).isSome

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .exile)

def onStack (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .stack)

def onBattlefield (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.name == name && o.zone == .battlefield)

def withRed (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .red) n

/- One legendary Wizard makes the hand limit 2. Shock is offered; a
mana value 4 sorcery is not. Declining leaves both in hand. -/
#guard
  let g := putInHand (putInHand (addPermanent afterDraw wizard caster caster) shock caster)
    costly caster
  let src := permanentId g "Test Wizard"
  let g := g.applyTriggeredAbility caster .onYourBeginCombatCastInstantSorceryFromHand src
  let shockId := namedId g (g.player caster).hand "Shock"
  let offered :=
    match shockId, g.pending with
    | some id, .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
      eligible.contains id &&
        !eligible.any (fun i => (g.object! i).name == "Costly Sorcery")
    | _, _ => false
  let logged := g.log.any (fun s => mentions s "mana value 2 or less")
  let g := mustApply g caster .decline
  offered && logged && inList g (g.player caster).hand "Shock" &&
    inList g (g.player caster).hand "Costly Sorcery" && !onStack g "Shock"

/- Accepting casts Shock from hand without paying and leaves the sorcery. -/
#guard
  let g := putInHand (putInHand (addPermanent afterDraw wizard caster caster) shock caster)
    costly caster
  let src := permanentId g "Test Wizard"
  let g := g.applyTriggeredAbility caster .onYourBeginCombatCastInstantSorceryFromHand src
  match namedId g (g.player caster).hand "Shock" with
  | none => false
  | some shockId =>
    let g := mustApply g caster (.choosePermanents #[shockId])
    onStack g "Shock" && inList g (g.player caster).hand "Costly Sorcery" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)

/- Last-known damage 1 offers Shock and not a mana value 4 sorcery. -/
#guard
  let g := putInHand (putInHand afterDraw shock caster) costly caster
  let g := g.applyTriggeredAbility caster .onEquippedCombatDamageCastInstantSorcery
    none (lastKnownPower := some 1)
  match namedId g (g.player caster).hand "Shock", g.pending with
  | some id, .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
    eligible.contains id &&
      !eligible.any (fun i => (g.object! i).name == "Costly Sorcery") &&
      g.log.any (fun s => mentions s "mana value 1 or less")
  | _, _ => false

/- A graveyard creature is not offered. Declining leaves the instant there. -/
#guard
  let g := putInGraveyard (putInGraveyard afterDraw shock caster) grizzlyBears caster
  let g := g.applyTriggeredAbility caster .onAttackCastFromGyArtifactInstantSorcery none
  match namedId g (g.player caster).graveyard "Shock" with
  | none => false
  | some shockId =>
    let offered :=
      match g.pending with
      | .resolutionChoice _ (.castDuringResolution { eligible := ids, filter := .fromGraveyardArtifactInstantOrSorcery, .. }) =>
        ids.contains shockId &&
          !ids.any (fun i => (g.object! i).name == "Grizzly Bears")
      | _ => false
    let g := mustApply g caster .decline
    offered && inList g (g.player caster).graveyard "Shock" && g.stack.isEmpty

/- Paying for that instant exiles it instead of putting it in the graveyard. -/
#guard
  let g := putInGraveyard afterDraw shock caster
  let g := withRed g caster 1
  let g := g.applyTriggeredAbility caster .onAttackCastFromGyArtifactInstantSorcery none
  match namedId g (g.player caster).graveyard "Shock" with
  | none => false
  | some shockId =>
    let g := mustApply g caster (.cast shockId)
    let g := mustApply g caster (.target (.player victim))
    let g := passBoth (mustApply g caster .pay)
    inExile g "Shock" && !inList g (g.player caster).graveyard "Shock" &&
      (g.player victim).life == 18

/- An artifact cast from the graveyard enters the battlefield. -/
#guard
  let g := putInGraveyard afterDraw bauble caster
  let g := g.applyTriggeredAbility caster .onAttackCastFromGyArtifactInstantSorcery none
  match namedId g (g.player caster).graveyard "Test Bauble" with
  | none => false
  | some id =>
    let g := passBoth (mustApply g caster (.cast id))
    onBattlefield g "Test Bauble" && !inExile g "Test Bauble"

/- Declining the impulse returns every exiled card. Accepting casts the
instant and bottoms only the cards that were not cast. -/
#guard
  let g := addPermanent (putOnLibrary (putOnLibrary afterDraw lightningBolt victim) mountain victim)
    wizard caster caster
  let g := g.noteCombatDamageTo victim (g.snapshot (g.object! (permanentId g "Test Wizard").get!))
  let g := g.applyTriggeredAbility caster .onCombatDamageImpulseInstantSorcery none
  let offered :=
    match g.pending with
    | .resolutionChoice p (.castDuringResolution { cleanup := .bottomExiledRandom v _, .. }) =>
      p == caster && v == victim
    | _ => false
  let g := mustApply g caster .decline
  offered &&
    inList g (g.player victim).library "Lightning Bolt" &&
    inList g (g.player victim).library "Mountain" &&
    !inExile g "Lightning Bolt" && !inExile g "Mountain" &&
    !onStack g "Lightning Bolt" &&
    g.log.any (fun s => mentions s "face up")

#guard
  let g := addPermanent (putOnLibrary (putOnLibrary afterDraw lightningBolt victim) mountain victim)
    wizard caster caster
  let g := g.noteCombatDamageTo victim (g.snapshot (g.object! (permanentId g "Test Wizard").get!))
  let g := g.applyTriggeredAbility caster .onCombatDamageImpulseInstantSorcery none
  let g := mustApply g caster .accept
  let midProposalOk :=
    onStack g "Lightning Bolt" &&
      g.log.any (fun s => mentions s "as the ability resolves") &&
      inExile g "Mountain" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)
  let g := mustApply g caster (.target (.player victim))
  midProposalOk &&
    onStack g "Lightning Bolt" &&
    (g.object! (g.player victim).library[0]!).name == "Mountain" &&
    !inExile g "Mountain" &&
    g.pending == .none

end Mtg.Engine.MayCastTests
end

/-! ## Consolidated from `EffectPermanentOps.lean` -/

section
/-! ## Consolidated from `BecomeArtifact.lean` -/

/-!
# Unified become-artifact continuous effects

Who becomes an artifact until end of turn is an `ObjectExpr`.
The announced permanent, the source, the enchanted creature, and the target
while the source remains become artifacts. Any other permanent the expression
names becomes an artifact. A non-battlefield card does not.
-/

namespace Mtg.Engine.BecomeArtifactTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def becomeArtifactInstr (obj : ObjectExpr) : Instruction :=
  .installEffect (.applyContinuous .untilEndOfTurn obj
    (.all #[.modifyTypes { types := #[.artifact] }]))

def becomeArtifactAndIndestructibleInstr (obj : ObjectExpr) : Instruction :=
  .installEffect (.applyContinuous .untilEndOfTurn obj
    (.all #[.modifyTypes { types := #[.artifact] }, .grantKeywords #[Keyword.indestructible]]))

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters {
    targets := .creature
    body := becomeArtifactAndIndestructibleInstr (.target 0)
  }

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .creature) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def titan : CardDef := creature "Titan" ManaCost.empty #[] 4 4
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def golem : CardDef := {
  name := "Golem"
  types := #[.artifact, .creature]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
}
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""

def artifacted : Instruction :=
  becomeArtifactInstr (.target 0)

def both : Instruction :=
  becomeArtifactAndIndestructibleInstr (.target 0)

def flagged (g : Game) (name : String) : Bool :=
  g.additionalArtifactUntilEot (obj g name)

def became (g : Game) (name : String) : Bool :=
  let o := obj g name
  flagged g name && g.isCreature o && (g.types o).any (· == .artifact)

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

/- The announced creature becomes an artifact in addition to its other
types. An opponent's creature can too. A creature that is already an
artifact keeps both types. A land, a player, a missing target, and a
creature that has left are not affected. -/
#guard
  let g := step board artifacted (targets := #[Target.permanent (pid board "Titan")])
  became g "Titan" && !(obj g "Titan").printed.isArtifact && !flagged g "Bear"

#guard
  let g := step board artifacted (targets := #[Target.permanent (pid board "Bear")])
  became g "Bear" && !flagged g "Titan"

#guard
  let g0 := addPermanent board golem caster caster
  let g := step g0 artifacted (targets := #[Target.permanent (pid g0 "Golem")])
  became g "Golem" && (obj g "Golem").printed.isArtifact && !flagged g "Titan"

#guard
  let g := step board artifacted
  !flagged g "Titan"

#guard
  let g0 := addPermanent board land caster caster
  let g := step g0 artifacted (targets := #[Target.permanent (pid g0 "Field")])
  !flagged g "Titan" && !g.additionalArtifactUntilEot (obj g "Field") &&
    !(g.types (obj g "Field")).any (· == .artifact)

#guard
  let g := step board artifacted (targets := #[Target.player opp])
  !flagged g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 artifacted (targets := #[Target.permanent newId])
  !g.additionalArtifactUntilEot (anyObj g "Titan")

/- Becoming an artifact and gaining indestructible resolves together. -/
#guard
  let g := step board both (targets := #[Target.permanent (pid board "Titan")])
  became g "Titan" && g.hasIndestructible (obj g "Titan") &&
    !flagged g "Bear" && !g.hasIndestructible (obj g "Bear")

#guard
  let g := board.applyTriggeredAbility caster onCreature none
    #[Target.permanent (pid board "Titan")]
  became g "Titan" && g.hasIndestructible (obj g "Titan")

/- The source becomes an artifact. A missing source, and a source that
has left, do not. Gaining indestructible follows the same recipient. -/
#guard
  let g := step board (becomeArtifactInstr .this) (some (pid board "Titan")) (spec := .none)
  became g "Titan" && !flagged g "Bear"

#guard
  let g := step board (becomeArtifactAndIndestructibleInstr .this)
    (some (pid board "Titan")) (spec := .none)
  became g "Titan" && g.hasIndestructible (obj g "Titan") && !flagged g "Bear"

#guard
  let g := step board (becomeArtifactInstr .this) (spec := .none)
  !flagged g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 (becomeArtifactInstr .this) (some newId) (spec := .none)
  !g.additionalArtifactUntilEot (anyObj g "Titan")

/- The enchanted creature becomes an artifact. Nothing enchanted is
silent. An Aura that has left does not affect the creature. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := step g0 (becomeArtifactInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  became g "Titan"

#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := step g0 (becomeArtifactAndIndestructibleInstr .attachedHost)
    (some (pid g0 "Grasp")) (spec := .none)
  became g "Titan" && g.hasIndestructible (obj g "Titan")

#guard
  let g0 := addPermanent board grasp caster caster
  let g := step g0 (becomeArtifactInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  !flagged g "Titan" && g.log == g0.log

#guard
  let g0 := addPermanent board grasp caster caster
  let id := pid g0 "Grasp"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := step g1 (becomeArtifactInstr .attachedHost) (some newId) (spec := .none)
  !flagged g "Titan"

#guard
  let g := step board (becomeArtifactInstr .attachedHost) (spec := .none)
  !flagged g "Titan"

/- The target becomes an artifact only while the source remains.
A source that has left is silent. -/
def whileSourceArtifact : Instruction :=
  Instruction.ifThen (.exists .this) artifacted

#guard
  let g := step board whileSourceArtifact
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  became g "Titan" && !flagged g "Bear"

#guard
  let g := step board (Instruction.ifThen (.exists .this) both)
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  became g "Titan" && g.hasIndestructible (obj g "Titan") && !flagged g "Bear"

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 whileSourceArtifact
    (some newId) #[Target.permanent (pid g0 "Titan")]
  !flagged g "Titan" && g.log == g0.log

/- Creatures you control become artifacts; hand cards do not. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let sid := some (pid g0 "Bear")
  let handOnly := step g0 (becomeArtifactInstr (.inZones (.handOf .you) .anyObject)) sid (spec := .none)
  let yours := step g0 (becomeArtifactInstr (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))) sid (spec := .none)
  !flagged handOnly "Titan" && !flagged handOnly "Bear" &&
    !handOnly.additionalArtifactUntilEot (obj handOnly "Grasp") &&
    became yours "Titan" && !flagged yours "Bear"

/- Printed phrases stay with the recipient that produces them. -/
#guard TriggeredAbility.resolutionPhrase
    { targets := .creature, body := artifacted } ==
  "target creature becomes artifact in addition to its other types until end of turn"
#guard TriggeredAbility.resolutionPhrase
    { body := becomeArtifactInstr .this } ==
  "this permanent becomes artifact in addition to its other types until end of turn"
#guard TriggeredAbility.resolutionPhrase
    { body := becomeArtifactInstr .attachedHost } ==
  "enchanted creature becomes artifact in addition to its other types until end of turn"
#guard TriggeredAbility.resolutionPhrase
    { targets := .creature, body := both } ==
  "target creature becomes artifact in addition to its other types and gains indestructible until end of turn"
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, target creature becomes artifact in addition to its other types and gains indestructible until end of turn."

end Mtg.Engine.BecomeArtifactTests

/-! ## Consolidated from `BecomePrepared.lean` -/

/-!
# Unified `PermanentInstr.setDesignation` (`.prepared`)

Who becomes prepared is an `ObjectExpr`.
The announced permanent, the source, the enchanted creature, and the target
while the source remains become prepared. A creature that is already
prepared, or has no prepare spell, does not. Any other permanent the expression
names becomes prepared. A card in hand does not.
-/

namespace Mtg.Engine.BecomePreparedTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def prepareInstr (obj : ObjectExpr) : Instruction :=
  .permanent (.setDesignation obj .prepared true)

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters { targets := .creature, body := prepareInstr (.target 0) }

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .creature) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def markPrepared (g : Game) (name : String) : Game :=
  let o := obj g name
  g.record (GameEvent.designation g.turnNumber (g.snapshot o) .prepared true (cause := .gameRule .staticAbility))

def seed : SubFace := { kind := .prepare, name := "Seed" }

def angel : CardDef := {
  name := "Angel"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 4)
  subFaces := #[{ seed with kind := .prepare }]
}

def bear : CardDef := {
  name := "Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  subFaces := #[{ seed with kind := .prepare }]
}

def plain : CardDef := creature "Plain" ManaCost.empty #[] 1 1
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""

def prepared : Instruction :=
  prepareInstr (.target 0)

def isPrepared (g : Game) (name : String) : Bool :=
  (obj g name).status.prepared

def seedExiled (g : Game) (host : String) : Bool :=
  let hostId := (obj g host).id
  g.objects.any fun o =>
    o.zone == .exile && o.name == "Seed" &&
      ((g.playPermission o).bind (·.prepareSource)) == some hostId

def board : Game :=
  addPermanent (addPermanent afterDraw angel caster caster) bear opp opp

/- The announced creature becomes prepared. An opponent's creature can too.
A creature that is already prepared, or has no prepare spell, does not.
A land, a player, a missing target, and a creature that has left are not
affected. -/
#guard
  let g := step board prepared (targets := #[Target.permanent (pid board "Angel")])
  isPrepared g "Angel" && !isPrepared g "Bear" && seedExiled g "Angel" &&
    g.objects.size == board.objects.size + 1 &&
    logContains g "Angel becomes prepared. A copy of Seed is exiled"

#guard
  let g := step board prepared (targets := #[Target.permanent (pid board "Bear")])
  isPrepared g "Bear" && !isPrepared g "Angel" && seedExiled g "Bear" &&
    logContains g "Bear becomes prepared. A copy of Seed is exiled"

#guard
  let g1 := step board prepared (targets := #[Target.permanent (pid board "Angel")])
  let g := step g1 prepared (targets := #[Target.permanent (pid g1 "Angel")])
  isPrepared g "Angel" && g.objects.size == g1.objects.size &&
    logContains g "Angel is already prepared"

#guard
  let g0 := markPrepared board "Angel"
  let g := step g0 prepared (targets := #[Target.permanent (pid g0 "Angel")])
  isPrepared g "Angel" && g.objects.size == g0.objects.size &&
    !seedExiled g "Angel" && logContains g "Angel is already prepared"

#guard
  let g0 := addPermanent board plain caster caster
  let g := step g0 prepared (targets := #[Target.permanent (pid g0 "Plain")])
  !isPrepared g "Plain" && !isPrepared g "Angel" &&
    g.objects.size == g0.objects.size &&
    logContains g "Plain has no prepare spell and can't become prepared"

#guard
  let g := step board prepared
  !isPrepared g "Angel"

#guard
  let g0 := addPermanent board land caster caster
  let g := step g0 prepared (targets := #[Target.permanent (pid g0 "Field")])
  !isPrepared g "Angel" && !(obj g "Field").status.prepared

#guard
  let g := step board prepared (targets := #[Target.player opp])
  !isPrepared g "Angel"

#guard
  let id := pid board "Angel"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 prepared (targets := #[Target.permanent newId])
  !(anyObj g "Angel").status.prepared

/- The ability's own unified body prepares the announced creature. -/
#guard
  let g := board.applyTriggeredAbility caster onCreature none
    #[Target.permanent (pid board "Angel")]
  isPrepared g "Angel" && seedExiled g "Angel" && !isPrepared g "Bear"

/- The source becomes prepared. A missing source, and a source that has
left, do not. A source with no prepare spell does not. -/
#guard
  let g := step board (prepareInstr .this) (some (pid board "Angel")) (spec := .none)
  isPrepared g "Angel" && !isPrepared g "Bear" && seedExiled g "Angel" &&
    logContains g "Angel becomes prepared. A copy of Seed is exiled"

#guard
  let g0 := addPermanent board plain caster caster
  let g := step g0 (prepareInstr .this) (some (pid g0 "Plain")) (spec := .none)
  !isPrepared g "Plain" && !isPrepared g "Angel" &&
    logContains g "Plain has no prepare spell and can't become prepared"

#guard
  let g := step board (prepareInstr .this) (spec := .none)
  !isPrepared g "Angel"

#guard
  let id := pid board "Angel"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 (prepareInstr .this) (some newId) (spec := .none)
  !(anyObj g "Angel").status.prepared

/- The enchanted creature becomes prepared. Nothing enchanted is silent. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Angel"
  let g := step g0 (prepareInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  isPrepared g "Angel" && seedExiled g "Angel" &&
    logContains g "Angel becomes prepared. A copy of Seed is exiled"

#guard
  let g0 := addPermanent board grasp caster caster
  let g := step g0 (prepareInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  !isPrepared g "Angel" && g.log == g0.log

#guard
  let g0 := addPermanent board grasp caster caster
  let id := pid g0 "Grasp"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := step g1 (prepareInstr .attachedHost) (some newId) (spec := .none)
  !isPrepared g "Angel"

/- The target becomes prepared only while the source remains.
A source that has left is silent. -/
def whileSourcePrepared : Instruction :=
  Instruction.ifThen (.exists .this) prepared

#guard
  let g := step board whileSourcePrepared
    (some (pid board "Bear")) #[Target.permanent (pid board "Angel")]
  isPrepared g "Angel" && !isPrepared g "Bear" && seedExiled g "Angel"

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 whileSourcePrepared
    (some newId) #[Target.permanent (pid g0 "Angel")]
  !isPrepared g "Angel" && g.log == g0.log

/- Creatures you control become prepared; hand cards do not. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Angel"
  let sid := some (pid g0 "Bear")
  let handOnly := step g0 (prepareInstr (.inZones (.handOf .you) .anyObject)) sid (spec := .none)
  let yours := step g0 (prepareInstr (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))) sid (spec := .none)
  !isPrepared handOnly "Angel" && !isPrepared handOnly "Bear" &&
    !(obj handOnly "Grasp").status.prepared &&
    isPrepared yours "Angel" && !isPrepared yours "Bear"

/- Printed phrases stay with the recipient that produces them. -/
#guard TriggeredAbility.resolutionPhrase
    { targets := .creature, body := prepared } ==
  "target creature becomes prepared"
#guard TriggeredAbility.resolutionPhrase
    { body := prepareInstr .this } ==
  "this permanent becomes prepared"
#guard TriggeredAbility.resolutionPhrase
    { body := prepareInstr .attachedHost } ==
  "enchanted creature becomes prepared"
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, target creature becomes prepared."
#guard TriggeredAbility.toNotation
    (TriggeredAbility.mkTrigger .thisEnters { body := prepareInstr .this }) ==
  "When this permanent enters, this permanent becomes prepared."

end Mtg.Engine.BecomePreparedTests

/-! ## Consolidated from `Grant.lean` -/

/-!
# Unified grant effects (keywords and player protection)

Equipped attacking creatures gaining double strike, and the controller gaining
protection from everything when the source was cast.
-/

namespace Mtg.Engine.GrantTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def step (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) : Game :=
  g.applyTriggeredAbility caster ab sourceId

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attacking (g : Game) (name : String) : Game :=
  let o := obj g name
  g.markAttacking o.id

def attach (g : Game) (equip host : String) : Game :=
  let eq := obj g equip
  g.record (GameEvent.attached g.turnNumber (g.snapshot eq) (pid g host) (cause := .gameRule .staticAbility))

def cast (g : Game) (name : String) : Game :=
  let o := anyObj g name
  g.record (GameEvent.proposed g.turnNumber o.id o.owner (.hand o.owner) .normal)

def strikes (g : Game) (name : String) : Bool :=
  g.hasDoubleStrike (obj g name)

def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def cub : CardDef := creature "Cub" ManaCost.empty #[] 1 1
def foe : CardDef := creature "Foe" ManaCost.empty #[] 3 3
def axe : CardDef := artifact "Axe" ManaCost.empty "" (subtypes := #[.equipment])
def bow : CardDef := artifact "Bow" ManaCost.empty "" (subtypes := #[.equipment])
def cloak : CardDef := enchantment "Cloak" ManaCost.empty ""
def ring : CardDef := artifact "Ring" ManaCost.empty ""

def battle : Game :=
  let g := addPermanent afterDraw bear caster caster
  let g := addPermanent g cub caster caster
  let g := addPermanent g foe opp opp
  let g := addPermanent g axe caster caster
  let g := addPermanent g bow opp opp
  let g := addPermanent g cloak caster caster
  attacking (attacking g "Bear") "Foe"

/- Each equipped attacking creature gains double strike. An equipped creature
that is not attacking stays as it is. With nothing attached, attacking
creatures do too. -/
#guard
  let g0 := attach (attach (attach battle "Axe" "Bear") "Bow" "Foe") "Cloak" "Cub"
  let g := step g0 .onAttackEquippedGainDoubleStrike
  strikes g "Bear" && strikes g "Foe" && !strikes g "Cub"

#guard
  let g := step battle .onAttackEquippedGainDoubleStrike
  !strikes g "Bear" && !strikes g "Foe" && g.log.size == battle.log.size

/- An attacking creature that is attached to something, with nothing
attached to it, does not gain double strike. An attachment that has
left the battlefield does not count. -/
#guard
  let rider : CardDef := creature "Rider" ManaCost.empty #[] 2 2
  let g0 := attacking (addPermanent battle rider caster caster) "Rider"
  let riderObj := obj g0 "Rider"
  let g0 := g0.record (GameEvent.attached g0.turnNumber (g0.snapshot riderObj) (pid g0 "Cub")
    (cause := .gameRule .staticAbility))
  let g := step g0 .onAttackEquippedGainDoubleStrike
  !strikes g "Rider" && !strikes g "Cub" && !strikes g "Bear"

#guard
  let g0 := attach battle "Axe" "Bear"
  let (g1, _) := g0.move (pid g0 "Axe") (.graveyard caster)
  let g := step g1 .onAttackEquippedGainDoubleStrike
  !strikes g "Bear"

/- Protection from everything is the controller's when the source was
cast, including after that source has left the battlefield. Otherwise
nothing is granted. -/
#guard
  let g0 := cast (addPermanent afterDraw ring caster caster) "Ring"
  let g := step g0 .onEnterIfCastProtectionEverything (some (pid g0 "Ring"))
  g.protectionFromEverything caster && !g.protectionFromEverything opp

#guard
  let g0 := insertObject afterDraw ring caster (.graveyard caster)
  let g0 := cast g0 "Ring"
  let g := step g0 .onEnterIfCastProtectionEverything (some (anyObj g0 "Ring").id)
  g.protectionFromEverything caster

#guard
  let g0 := addPermanent afterDraw ring caster caster
  let g := step g0 .onEnterIfCastProtectionEverything (some (pid g0 "Ring"))
  !g.protectionFromEverything caster

#guard
  let g := step afterDraw .onEnterIfCastProtectionEverything
  !g.protectionFromEverything caster

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation .onAttackEquippedGainDoubleStrike ==
  "Whenever this creature attacks, attacking creatures with Equipment attached to it gain double strike until end of turn."
#guard TriggeredAbility.toNotation .onEnterIfCastProtectionEverything ==
  "When this permanent enters, if you cast it, you have protection from everything until your next turn."

end Mtg.Engine.GrantTests

/-! ## Consolidated from `PutCounters.lean` -/

/-!
# Unified counter placement instructions (`Instruction.putCounters`)

What counter is put (`CounterOp.put`) and who receives it (`ObjectExpr`)
execute through `Interpreter.execPermanent`.
-/

namespace Mtg.Engine.PutCountersTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def bear : CardDef := {
  name := "Counter Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def other : CardDef := {
  name := "Counter Other"
  types := #[.creature]
  subtypes := #[.goblin]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def elf : CardDef := {
  name := "Counter Elf"
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

def foe : CardDef := {
  name := "Counter Foe"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

def rock : CardDef := {
  name := "Counter Rock"
  types := #[.artifact]
}

def aura : CardDef := {
  name := "Counter Aura"
  types := #[.enchantment]
}

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none)
    (lastKnownPower : Option Int := none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets (lastKnownPower := lastKnownPower)

def obj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def plus (g : Game) (name : String) : Nat :=
  (obj g name).status.plusOnePlusOne

def board : Game :=
  let g := addPermanent afterDraw bear caster caster
  let g := addPermanent g other caster caster
  let g := addPermanent g elf caster caster
  let g := addPermanent g rock caster caster
  let g := addPermanent g foe opp opp
  addPermanent g aura caster caster

def attach (g : Game) (auraName hostName : String) : Game :=
  let a := obj g auraName
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g hostName) (cause := .gameRule .staticAbility))

def leave (g : Game) (name : String) : Game :=
  let o := obj g name
  (g.move o.id (.graveyard o.owner) none).1

/- Each creature you control gets one +1/+1 counter. A subtype limits that
to permanents of the subtype. The city's blessing puts two instead.
An opponent's creature and an artifact are left alone. -/
#guard
  let g := step board (Instruction.putPlusOne (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) 1)
  plus g "Counter Bear" == 1 && plus g "Counter Other" == 1 &&
    plus g "Counter Elf" == 1 && plus g "Counter Rock" == 0 &&
    plus g "Counter Foe" == 0

#guard
  let g := step board (Instruction.putPlusOne (.inZones .battlefield (.all #[.hasSubtype (.literal .goblin), .controlledBy .you])) 1)
  plus g "Counter Other" == 1 && plus g "Counter Bear" == 0 &&
    plus g "Counter Elf" == 0 && plus g "Counter Rock" == 0

#guard
  let plain := board.applyTriggeredAbility caster .onEquippedAttacksPlusOneEachIfCityBlessing none
  let blessed :=
    (board.record (GameEvent.gainedDesignation board.turnNumber caster .citysBlessing
      (cause := some (.gameRule .staticAbility)))).applyTriggeredAbility caster
      .onEquippedAttacksPlusOneEachIfCityBlessing none
  plus plain "Counter Bear" == 1 && plus plain "Counter Rock" == 0 &&
    plus blessed "Counter Bear" == 2 && plus blessed "Counter Elf" == 2 &&
    plus blessed "Counter Rock" == 0

/- Each other creature you control gets a counter. The source does not,
and neither does an opponent's creature. -/
#guard
  let g0 := board
  let g := step g0
    (Instruction.putPlusOne (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])) 1)
    (some (pid g0 "Counter Bear"))
  plus g "Counter Bear" == 0 && plus g "Counter Other" == 1 &&
    plus g "Counter Elf" == 1 && plus g "Counter Foe" == 0

/- The announced permanent gets the printed count. -/
#guard
  let g0 := board
  let tgt := #[Target.permanent (pid g0 "Counter Bear")]
  let two := step g0 (Instruction.putPlusOne (.target 0) 2) none tgt .creature
  let one := step g0 (Instruction.putPlusOne (.target 0) 1) none tgt .creature
  plus two "Counter Bear" == 2 && plus one "Counter Bear" == 1

/- Source, enchanted host, and while-source-remains targets receive counters cleanly. -/
#guard
  let g0 := board
  let sid := pid g0 "Counter Bear"
  let g := step g0 (Instruction.putCounters .this .loyalty (.const 1)) (some sid)
  (obj g "Counter Bear").status.loyaltyCounters == 1

#guard
  let g0 := board
  let sid := pid g0 "Counter Bear"
  let gone := step (leave g0 "Counter Bear") (Instruction.putPlusOne .this 1) (some sid)
  let absent := step g0 (Instruction.putPlusOne .this 1)
  plus gone "Counter Bear" == 0 && plus absent "Counter Bear" == 0

#guard
  let g0 := board
  let silent := step g0 (Instruction.putPlusOne .attachedHost 1) (some (pid g0 "Counter Aura"))
  let g := step (attach g0 "Counter Aura" "Counter Bear")
    (Instruction.putPlusOne .attachedHost 1) (some (pid g0 "Counter Aura"))
  plus silent "Counter Bear" == 0 && plus g "Counter Bear" == 1 &&
    plus g "Counter Aura" == 0

#guard
  let g0 := board
  let tgt := #[Target.permanent (pid g0 "Counter Bear")]
  let sid := pid g0 "Counter Aura"
  let instr := Instruction.ifThen (.exists .this) (Instruction.putPlusOne (.target 0) 1)
  let g := step g0 instr (some sid) tgt .creature
  let gone := step (leave g0 "Counter Aura") instr (some sid) tgt .creature
  plus g "Counter Bear" == 1 && plus gone "Counter Bear" == 0

/- Shield counter on source; hand selector puts no counters on permanents. -/
#guard
  let g0 := board
  let g := step g0 (Instruction.putCounters .this .shield (.const 1)) (some (pid g0 "Counter Bear"))
  (obj g "Counter Bear").status.shield == 1 && (obj g "Counter Other").status.shield == 0

#guard
  let g0 := board
  let g := step g0 (Instruction.putPlusOne (.inZones (.handOf .you) .anyObject) 1)
  plus g "Counter Bear" == 0 && plus g "Counter Other" == 0

/- Printed phrases stay intact. -/
#guard TriggeredAbility.resolutionPhrase
    { body := Instruction.putPlusOne (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) 1 } ==
  "put a +1/+1 counter on each creature you control"

/- Phase 11: Putting loyalty counters on an artifact that gained `.planeswalker`
in Layer 4 snapshots `.planeswalker` on `PermanentEvent.counters` and triggers
`TriggerPattern.youPutLoyaltyCounters`. -/
#guard
  let loyaltyWatcher : CardDef := {
    name := "Loyalty Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern .youPutLoyaltyCounters (Instruction.drawFixed 1)]
  }
  let g0 := addPermanent board loyaltyWatcher caster caster
  let rockId := pid g0 "Counter Rock"
  let g1 := g0.createEffect
    (.layered (.objects #[rockId]) (.types .add #[.planeswalker] #[.jace] #[]) .untilEndOfTurn)
  let g2 := g1.withBatch none fun g =>
    g.recordPutCounters rockId .loyalty 1 (byPlayer := some caster)
  let snapHasPw := g2.events.any fun e =>
    match e.change with
    | .rules (.permanent (.counters (.object eo) .loyalty (.put 1) (some p))) =>
      eo.id == some rockId && p == caster && eo.types.contains .planeswalker
    | _ => false
  snapHasPw &&
    g2.waitingTriggers.any (·.pattern == .youPutLoyaltyCounters)

/- Phase 25: Removing the last shield counter via `destroyPermanent` routes through
`recordRemoveCounters` and immediately expires `.whileSourceHasCounter` effects (CR 122.1c / 611.2a). -/
#guard
  let rockId := pid board "Counter Rock"
  let g1 := board.recordPutCounters rockId .shield 1 (byPlayer := some caster)
  let g2 := g1.createEffect
    (.layered (.objects #[rockId]) (.types .add #[.creature] #[] #[]) (.whileSourceHasCounter rockId .shield))
  let g3 := g2.destroyPermanent (g2.object! rockId)
  g2.isCreature (g2.object! rockId) &&
    (g3.object! rockId).isOnBattlefield &&
    (g3.object! rockId).status.shield == 0 &&
    !g3.isCreature (g3.object! rockId)

end Mtg.Engine.PutCountersTests

/-! ## Consolidated from `RemoveCounters.lean` -/

/-!
# Unified counter removal instructions (`CounterOp.remove` / `CounterOp.removeAll`)

Removing a hope counter from the source (binding `stepSucceeded` for follow-up
draw/sacrifice) and removing all counters from the enchanted creature execute
through `Interpreter.execPermanent`.
-/

namespace Mtg.Engine.RemoveCountersTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters { body }) sourceId

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def withHope (g : Game) (name : String) (n : Nat) : Game :=
  let o := obj g name
  g.recordPutCounters o.id .hope n

def load (g : Game) (name : String) : Game :=
  let o := obj g name
  let g :=
    #[(.plusOnePlusOne, 2), (.hope, 1), (.charge, 2), (.stun, 1),
      (.shield, 1), (.lore, 3), (.flying, 1)].foldl
      (fun acc (k, n) => acc.recordPutCounters o.id k n) g
  (setMarkedDamage g o.id 4).createEffect (.pump o.id 1 2)

def dawn : CardDef := { name := "Dawn", types := #[.enchantment] }
def grasp : CardDef := { name := "Grasp", types := #[.enchantment] }
def bear : CardDef := {
  name := "Bear"
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}
def foe : CardDef := {
  name := "Foe"
  types := #[.creature]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
}

def hopeFromSource : Instruction :=
  .permanent (.modifyCounters (.remove (some .hope) (.exact (.const 1))) .this)

def allFromEnchanted : Instruction :=
  .permanent (.modifyCounters (.remove none .anyNumber true) .attachedHost)

def handSize (g : Game) : Nat :=
  (g.player caster).hand.size

def stillLoaded (g : Game) (o : GameObject) : Bool :=
  let s := o.status
  s.plusOnePlusOne == 2 && s.hope == 1 && s.charge == 2 && s.stun == 1 &&
    s.shield == 1 && s.lore == 3 && s.counters.count .flying == 1 &&
    s.damage == 4 && g.pumpOf o == (1, 2)

def stripped (g : Game) (o : GameObject) : Bool :=
  let s := o.status
  !Status.hasCounters s && s.damage == 4 && g.pumpOf o == (1, 2) &&
    s.plusOnePlusOne == 0 && s.hope == 0 && s.counters.count .flying == 0

/- One hope counter leaves the source; binding `stepSucceeded` draws a card only
when a counter was actually removed; removing the last hope counter triggers
sacrifice and +4 life via `onYourEndStepRemoveHopeDrawSac`. -/
#guard
  let g0 := withHope (addPermanent afterDraw dawn caster caster) "Dawn" 3
  let g := step g0 hopeFromSource (some (pid g0 "Dawn"))
  (obj g "Dawn").status.hope == 2

#guard
  let g0 := withHope (addPermanent afterDraw dawn caster caster) "Dawn" 2
  let before := handSize g0
  let g := g0.applyTriggeredAbility caster .onYourEndStepRemoveHopeDrawSac (some (pid g0 "Dawn"))
  (obj g "Dawn").status.hope == 1 && handSize g == before + 1 &&
    (g.player caster).life == (g0.player caster).life

#guard
  let g0 := withHope (addPermanent afterDraw dawn caster caster) "Dawn" 1
  let before := handSize g0
  let life0 := (g0.player caster).life
  let g := g0.applyTriggeredAbility caster .onYourEndStepRemoveHopeDrawSac (some (pid g0 "Dawn"))
  !(g.battlefield.any (·.name == "Dawn")) && handSize g == before + 1 &&
    (g.player caster).life == life0 + 4

#guard
  let g0 := addPermanent afterDraw dawn caster caster
  let before := handSize g0
  let life0 := (g0.player caster).life
  let g := g0.applyTriggeredAbility caster .onYourEndStepRemoveHopeDrawSac (some (pid g0 "Dawn"))
  handSize g == before && !(g.battlefield.any (·.name == "Dawn")) &&
    (g.player caster).life == life0 + 4

#guard
  let g0 := withHope (addPermanent afterDraw dawn caster caster) "Dawn" 3
  let (g1, newId) := g0.move (pid g0 "Dawn") (.graveyard caster) none
  let g1 := g1.recordPutCounters (anyObj g1 "Dawn").id .hope 3
  let g := step g1 hopeFromSource (some newId)
  (anyObj g "Dawn").status.hope == 3

/- Every counter leaves the enchanted creature, including an opponent's.
Damage and a pump stay. Nothing enchanted leaves counters intact. -/
#guard
  let g0 := load (attach
    (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
    "Grasp" "Bear") "Bear"
  let g := step g0 allFromEnchanted (some (pid g0 "Grasp"))
  stripped g (obj g "Bear") && !(obj g "Bear").status.tapped

#guard
  let g0 := load (attach
    (addPermanent (addPermanent afterDraw foe opp opp) grasp caster caster)
    "Grasp" "Foe") "Foe"
  let g0 := withHope g0 "Grasp" 2
  let g := step g0 allFromEnchanted (some (pid g0 "Grasp"))
  stripped g (obj g "Foe") && (obj g "Grasp").status.hope == 2

#guard
  let g0 := load
    (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
    "Bear"
  let g := step g0 allFromEnchanted (some (pid g0 "Grasp"))
  stillLoaded g (obj g "Bear") && g.log == g0.log

#guard
  let g0 := load (addPermanent afterDraw bear caster caster) "Bear"
  let g := step g0 allFromEnchanted
  stillLoaded g (obj g "Bear") && g.log == g0.log

/- Removing hope from the enchanted creature and removing all counters from the source work too. -/
#guard
  let g0 := load (attach
    (withHope (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
      "Grasp" 2)
    "Grasp" "Bear") "Bear"
  let crossed := step g0 (.permanent (.modifyCounters (.remove (some .hope) (.exact (.const 1))) .attachedHost))
    (some (pid g0 "Grasp"))
  let swapped := step g0 (.permanent (.modifyCounters (.remove none .anyNumber true) .this))
    (some (pid g0 "Grasp"))
  (obj crossed "Bear").status.hope == 0 &&
    (obj crossed "Bear").status.plusOnePlusOne == 2 &&
    (obj crossed "Grasp").status.hope == 2 &&
    stillLoaded swapped (obj swapped "Bear") &&
    (obj swapped "Grasp").status.hope == 0

/- Tap, then remove all counters from enchanted creature (`onEnterTapEnchantedRemoveCounters`). -/
#guard
  let g0 := load (attach
    (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
    "Grasp" "Bear") "Bear"
  let g := g0.applyTriggeredAbility caster .onEnterTapEnchantedRemoveCounters
    (some (pid g0 "Grasp"))
  (obj g "Bear").status.tapped && stripped g (obj g "Bear")

#guard
  let g0 := load
    (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
    "Bear"
  let g := g0.applyTriggeredAbility caster .onEnterTapEnchantedRemoveCounters
    (some (pid g0 "Grasp"))
  !(obj g "Bear").status.tapped && stillLoaded g (obj g "Bear")

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation .onYourEndStepRemoveHopeDrawSac ==
  "At the beginning of your end step, remove a hope counter(s) from this permanent. If you do, draw a card. If there is this permanent and the number of hope counters on this permanent is 0, sacrifice this permanent; you gain 4 life."
#guard TriggeredAbility.toNotation .onEnterTapEnchantedRemoveCounters ==
  "When this permanent enters, tap enchanted creature. Remove all counters from enchanted creature."

end Mtg.Engine.RemoveCountersTests

/-! ## Consolidated from `SetBasePT.lean` -/

/-!
# Unified set-base-P/T instructions (`Instruction.setBasePT` / `ContinuousModification.setBasePT`)

Target creature, source, enchanted creature, target while source remains,
another target creature copying this creature's power and toughness (including
Layer 7a CDA, Layer 7c counters, pumps, and last-known values), and creatures
you control all execute through `Game/Interpreter.lean`.
-/

namespace Mtg.Engine.SetBasePTTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters {
    targets := .creature
    body := Instruction.setBasePTFixed (.target 0) 1 1
  }

def stepEffect (g : Game) (e : Effect)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId targets
    (lastKnownPower := lastKnownPower) (lastKnownToughness := lastKnownToughness)

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def titan : CardDef := creature "Titan" ManaCost.empty #[] 4 4
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def ogre : CardDef := creature "Ogre" ManaCost.empty #[] 3 3
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""

def fixedTarget : Effect :=
  { targets := .creature, body := Instruction.setBasePTFixed (.target 0) 1 1 }

def fixedSource : Effect :=
  { body := Instruction.setBasePTFixed .this 5 5 }

def fixedEnchanted : Effect :=
  { body := Instruction.setBasePTFixed .attachedHost 0 2 }

def fixedWhileSource : Effect :=
  { targets := .creature
    body := Instruction.ifThen (.exists .this) (Instruction.setBasePTFixed (.target 0) 3 1) }

def fixedYours : Effect :=
  { body := Instruction.setBasePTFixed
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) 1 1 }

def base (g : Game) (name : String) : Option (Int × Int) :=
  g.setBasePT (obj g name)

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

/- The announced creature's base power and toughness become the fixed
values. Another creature is unchanged. A missing target, a land, a player,
and a creature that has left are not set. -/
#guard
  let g := stepEffect board fixedTarget (targets := #[Target.permanent (pid board "Titan")])
  base g "Titan" == some (1, 1) && g.basePower (obj g "Titan") == 1 &&
    g.baseToughness (obj g "Titan") == 1 && g.power (obj g "Titan") == 1 &&
    base g "Bear" == none &&
    logContains g "Titan has base power and toughness 1/1 until end of turn"

#guard
  let o := obj board "Bear"
  let marked := board.recordPutCounters o.id .plusOnePlusOne 1
  let g := stepEffect marked fixedTarget (targets := #[Target.permanent (pid marked "Bear")])
  base g "Bear" == some (1, 1) && g.basePower (obj g "Bear") == 1 &&
    g.power (obj g "Bear") == 2 &&
    (obj g "Bear").status.plusOnePlusOne == 1

#guard
  let g := stepEffect board fixedTarget
  base g "Titan" == none

#guard
  let g0 := addPermanent board land caster caster
  let g := stepEffect g0 fixedTarget (targets := #[Target.permanent (pid g0 "Field")])
  base g "Titan" == none && base g "Field" == none &&
    logContains g "The target is no longer legal"

#guard
  let g := stepEffect board fixedTarget (targets := #[Target.player opp])
  base g "Titan" == none && logContains g "The target is no longer legal"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := stepEffect g0 fixedTarget (targets := #[Target.permanent newId])
  g.setBasePT (anyObj g "Titan") == none &&
    logContains g "The target is no longer in play"

/- The source gets the fixed base. A missing source, and a source that has
left, are not set. -/
#guard
  let g := stepEffect board fixedSource (some (pid board "Titan"))
  base g "Titan" == some (5, 5) && base g "Bear" == none &&
    logContains g "Titan has base power and toughness 5/5 until end of turn"

#guard
  let g := stepEffect board fixedSource
  base g "Titan" == none &&
    logContains g "The source is no longer in play"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := stepEffect g0 fixedSource (some newId)
  g.setBasePT (anyObj g "Titan") == none

/- The enchanted creature gets the fixed base. Nothing enchanted is silent. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := stepEffect g0 fixedEnchanted (some (pid g0 "Grasp"))
  base g "Titan" == some (0, 2) &&
    logContains g "Titan has base power and toughness 0/2 until end of turn"

#guard
  let g0 := addPermanent board grasp caster caster
  let g := stepEffect g0 fixedEnchanted (some (pid g0 "Grasp"))
  base g "Titan" == none && g.log == g0.log

#guard
  let g0 := addPermanent board grasp caster caster
  let id := pid g0 "Grasp"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := stepEffect g1 fixedEnchanted (some newId)
  base g "Titan" == none

/- The target gets the fixed base only while the source remains. A source
that has left leaves the target unchanged. -/
#guard
  let g := stepEffect board fixedWhileSource
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  base g "Titan" == some (3, 1) && base g "Bear" == none

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := stepEffect g0 fixedWhileSource
    (some newId) #[Target.permanent (pid g0 "Titan")]
  base g "Titan" == none && g.log == g0.log

/- Another target creature's base becomes this creature's power and
toughness, including a pump, and including last-known values after the
source has left. The source itself, an opponent's creature, and a
creature that has left are not set. -/
#guard
  let g0 := addPermanent board ogre caster caster
  let g := g0.applyTriggeredAbility caster .onAttackSetOtherBasePT (some (pid g0 "Titan"))
    #[Target.permanent (pid g0 "Ogre")]
  base g "Ogre" == some (4, 4) && g.power (obj g "Ogre") == 4 &&
    base g "Titan" == none &&
    logContains g "Ogre's base power and toughness become 4/4 until end of turn"

#guard
  let g0 := addPermanent board ogre caster caster
  let g0 := g0.pumpPermanent (obj g0 "Titan") 2 1
  let g := g0.applyTriggeredAbility caster .onAttackSetOtherBasePT (some (pid g0 "Titan"))
    #[Target.permanent (pid g0 "Ogre")]
  g.power (obj g "Titan") == 6 && base g "Ogre" == some (6, 5) &&
    logContains g "Ogre's base power and toughness become 6/5 until end of turn"

#guard
  let g := board.applyTriggeredAbility caster .onAttackSetOtherBasePT (some (pid board "Titan")) #[]
  base g "Bear" == none && base g "Titan" == none

#guard
  let g := board.applyTriggeredAbility caster .onAttackSetOtherBasePT (some (pid board "Titan"))
    #[Target.permanent (pid board "Titan")]
  base g "Titan" == none && logContains g "The target is no longer legal"

#guard
  let g := board.applyTriggeredAbility caster .onAttackSetOtherBasePT (some (pid board "Titan"))
    #[Target.permanent (pid board "Bear")]
  base g "Bear" == none && logContains g "The target is no longer legal"

#guard
  let g0 := addPermanent board ogre caster caster
  let id := pid g0 "Titan"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := g1.applyTriggeredAbility caster .onAttackSetOtherBasePT (some newId)
    #[Target.permanent (pid g1 "Ogre")]
    (lastKnownPower := some 4) (lastKnownToughness := some 4)
  base g "Ogre" == some (4, 4)

#guard
  let g0 := addPermanent board ogre caster caster
  let id := pid g0 "Titan"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let gLki := g1.applyTriggeredAbility caster .onAttackSetOtherBasePT (some id)
    #[Target.permanent (pid g1 "Ogre")]
  let gSnap := g1.applyTriggeredAbility caster .onAttackSetOtherBasePT (some newId)
    #[Target.permanent (pid g1 "Ogre")]
  let gNone := g1.applyTriggeredAbility caster .onAttackSetOtherBasePT none
    #[Target.permanent (pid g1 "Ogre")]
  base gLki "Ogre" == some (4, 4) &&
    base gSnap "Ogre" == some (4, 4) &&
    base gNone "Ogre" == some (0, 0)

#guard
  let g0 := addPermanent board ogre caster caster
  let id := pid g0 "Ogre"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := g1.applyTriggeredAbility caster .onAttackSetOtherBasePT (some (pid g1 "Titan"))
    #[Target.permanent newId]
  logContains g "The target is no longer in play"

/- Creatures the controller controls take a fixed base. -/
#guard
  let g0 := addPermanent board ogre caster caster
  let onYours := stepEffect g0 fixedYours (some (pid g0 "Titan"))
  base onYours "Titan" == some (1, 1) && base onYours "Ogre" == some (1, 1) &&
    base onYours "Bear" == none

/- Printed phrases and notations stay intact. -/
#guard TriggeredAbility.resolutionPhrase fixedTarget ==
  "target creature has base power and toughness 1/1 until end of turn"
#guard TriggeredAbility.resolutionPhrase fixedSource ==
  "this permanent has base power and toughness 5/5 until end of turn"
#guard TriggeredAbility.resolutionPhrase fixedEnchanted ==
  "enchanted creature has base power and toughness 0/2 until end of turn"
#guard TriggeredAbility.resolutionPhrase Effect.triggerSetOtherBasePT ==
  "up to one other target creature you control has base power and toughness this permanent's power/this permanent's toughness until end of turn"
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, target creature has base power and toughness 1/1 until end of turn."
#guard TriggeredAbility.toNotation (TriggeredAbility.mkTrigger .thisEnters fixedSource) ==
  "When this permanent enters, this permanent has base power and toughness 5/5 until end of turn."
#guard TriggeredAbility.toNotation (.onEnterEnchanted (fun o => Instruction.setBasePTFixed o 0 2)) ==
  "When this permanent enters, enchanted creature has base power and toughness 0/2 until end of turn."
#guard TriggeredAbility.toNotation (.onEnterAttachThen (fun o => Instruction.setBasePTFixed o 2 2)) ==
  "When this permanent enters, attach this permanent to target creature you control. If there is this permanent, it has base power and toughness 2/2 until end of turn."
#guard TriggeredAbility.toNotation .onAttackSetOtherBasePT ==
  "Whenever this creature attacks, up to one other target creature you control has base power and toughness this permanent's power/this permanent's toughness until end of turn."

/- Layer-derived power and toughness (including Layer 7a CDA and Layer 7c
counters) feed `Effect.triggerSetOtherBasePT`, and `attach` snapshots the
Aura's characteristics on `GameEvent.attached`. -/
#guard
  let cdaAvatar : CardDef := {
    name := "Lands Source"
    types := #[.creature]
    subtypes := #[.avatar]
    staticAbilities := #[.powerToughnessEqualLandsYouControl]
  }
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent afterDraw land caster caster) land caster caster) cdaAvatar caster caster) ogre caster caster
  let srcId := pid g0 "Lands Source"
  let g1 := g0.recordPutCounters srcId .plusOnePlusOne 1
  let g2 := g1.applyTriggeredAbility caster .onAttackSetOtherBasePT (some srcId)
    #[Target.permanent (pid g1 "Ogre")]
  let gAtt := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let attSnapOk := gAtt.events.any fun e =>
    match e.change with
    | .rules (.permanent (.attached eo hid _)) =>
      eo.name == "Grasp" && eo.types.contains .enchantment && hid == pid gAtt "Titan"
    | _ => false
  g1.power (obj g1 "Lands Source") == 3 &&
    g1.toughness (obj g1 "Lands Source") == 3 &&
    base g2 "Ogre" == some (3, 3) &&
    attSnapOk

end Mtg.Engine.SetBasePTTests

/-! ## Consolidated from `Untap.lean` -/

/-!
# Unified untap instructions (`Instruction.untap` / `PermanentOp.setTapped`)

Target creature, source, enchanted creature, target while source remains,
each attacking creature, and untapping attackers plus an additional combat
phase all execute through `Game/Interpreter.lean`. A stun counter is removed
instead of untapping (CR 122.1d).
-/

namespace Mtg.Engine.UntapTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters {
    targets := .creature
    body := Instruction.untap (.target 0)
  }

def stepEffect (g : Game) (e : Effect)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def mark (g : Game) (name : String) (tapped : Bool := true)
    (attacking : Bool := false) (stun : Nat := 0)
    (cantFrom : Option ObjectId := none) : Game :=
  let o := obj g name
  let g := if stun > 0 then g.recordPutCounters o.id .stun stun else g
  let g := if attacking then g.markAttacking o.id else g
  let g := setTapped g o.id tapped
  match cantFrom with
  | some srcId => g.createEffect (.cantUntapWhileSource o.id srcId)
  | none => g

def tapped (g : Game) (name : String) : Bool :=
  (obj g name).status.tapped

def stunOf (g : Game) (name : String) : Nat :=
  (obj g name).status.stun

def titan : CardDef := creature "Titan" ManaCost.empty #[] 4 4
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def scout : CardDef := creature "Scout" ManaCost.empty #[] 1 1
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""

def untapTarget : Effect :=
  { targets := .creature, body := Instruction.untap (.target 0) }

def untapSource : Effect :=
  { body := Instruction.untap .this }

def untapEnchanted : Effect :=
  { body := Instruction.untap .attachedHost }

def untapWhileSource : Effect :=
  { targets := .creature
    body := Instruction.ifThen (.exists .this) (Instruction.untap (.target 0)) }

def untapAttackers : Effect :=
  { body := Instruction.untap (.inZones .battlefield (.combatRole .attacking)) }

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

/- The announced creature untaps. An opponent's creature does too. An
already untapped creature stays untapped. A stun counter is removed
instead (CR 122.1d). A creature that can't become untapped stays tapped.
A land, a player, a missing target, and a creature that has left are not
untapped. -/
#guard
  let g0 := mark (mark board "Titan") "Bear"
  let g := stepEffect g0 untapTarget (targets := #[Target.permanent (pid g0 "Titan")])
  !tapped g "Titan" && tapped g "Bear" &&
    logContains g "Titan untaps"

#guard
  let g0 := mark board "Bear"
  let g := stepEffect g0 untapTarget (targets := #[Target.permanent (pid g0 "Bear")])
  !tapped g "Bear" && logContains g "Bear untaps"

#guard
  let g := stepEffect board untapTarget (targets := #[Target.permanent (pid board "Titan")])
  !tapped g "Titan" && logContains g "Titan is already untapped"

#guard
  let g0 := mark board "Titan" (stun := 2)
  let g := stepEffect g0 untapTarget (targets := #[Target.permanent (pid g0 "Titan")])
  tapped g "Titan" && stunOf g "Titan" == 1 &&
    logContains g "A stun counter is removed from Titan instead of untapping it"

#guard
  let g0 := mark board "Titan" (cantFrom := some (pid board "Bear"))
  let g := stepEffect g0 untapTarget (targets := #[Target.permanent (pid g0 "Titan")])
  tapped g "Titan" && logContains g "Titan can't become untapped"

#guard
  let g0 := addPermanent (mark board "Titan") land caster caster
  let g0 := mark g0 "Field"
  let g := stepEffect g0 untapTarget (targets := #[Target.permanent (pid g0 "Field")])
  tapped g "Titan" && tapped g "Field" &&
    logContains g "The target is no longer legal"

#guard
  let g0 := mark board "Titan"
  let g := stepEffect g0 untapTarget (targets := #[Target.player opp])
  tapped g "Titan" && logContains g "The target is no longer legal"

#guard
  let g := stepEffect (mark board "Titan") untapTarget
  tapped g "Titan"

#guard
  let g0 := mark board "Titan"
  let id := pid g0 "Titan"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := stepEffect g1 untapTarget (targets := #[Target.permanent newId])
  logContains g "The target is no longer in play" &&
    !(logContains g "Titan untaps")

/- The source untaps. Another creature stays tapped. A missing source, and
a source that has left, untap nothing. -/
#guard
  let g0 := mark (mark board "Bear") "Titan"
  let g := stepEffect g0 untapSource (some (pid g0 "Titan"))
  !tapped g "Titan" && tapped g "Bear" && logContains g "Titan untaps"

#guard
  let g := stepEffect (mark board "Titan") untapSource
  tapped g "Titan"

#guard
  let g0 := mark board "Titan"
  let id := pid g0 "Titan"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := stepEffect g1 untapSource (some newId)
  !(logContains g "Titan untaps")

/- The enchanted creature untaps, including an opponent's. Nothing
enchanted, a missing host, and a missing source untap nothing. -/
#guard
  let g0 := attach
    (addPermanent (mark board "Titan") grasp caster caster) "Grasp" "Titan"
  let g := stepEffect g0 untapEnchanted (some (pid g0 "Grasp"))
  !tapped g "Titan" && !tapped g "Grasp" && logContains g "Titan untaps"

#guard
  let g0 := attach
    (addPermanent (mark board "Bear") grasp caster caster) "Grasp" "Bear"
  let g := stepEffect g0 untapEnchanted (some (pid g0 "Grasp"))
  !tapped g "Bear" && logContains g "Bear untaps"

#guard
  let g0 := addPermanent (mark board "Titan") grasp caster caster
  let g := stepEffect g0 untapEnchanted (some (pid g0 "Grasp"))
  tapped g "Titan" && g.log == g0.log

#guard
  let g0 := attach
    (addPermanent (mark board "Titan") grasp caster caster) "Grasp" "Titan"
  let aura := obj g0 "Grasp"
  let g0 := g0.record (GameEvent.attached g0.turnNumber (g0.snapshot aura) ⟨99999⟩ (cause := .gameRule .staticAbility))
  let g := stepEffect g0 untapEnchanted (some (pid g0 "Grasp"))
  tapped g "Titan" && g.log == g0.log

#guard
  let g := stepEffect (mark board "Titan") untapEnchanted
  tapped g "Titan"

/- The target untaps only while the source remains. A source that has left
is silent. -/
#guard
  let g0 := mark (mark board "Titan") "Bear"
  let g := stepEffect g0 untapWhileSource
    (some (pid g0 "Bear")) #[Target.permanent (pid g0 "Titan")]
  !tapped g "Titan" && tapped g "Bear" && logContains g "Titan untaps"

#guard
  let g0 := mark board "Titan"
  let id := pid g0 "Bear"
  let (g1, newId) := g0.move id (.graveyard opp) none
  let g := stepEffect g1 untapWhileSource
    (some newId) #[Target.permanent (pid g1 "Titan")]
  tapped g "Titan" && g.log == g1.log

#guard
  let g := stepEffect (mark board "Titan") untapWhileSource
  tapped g "Titan" && g.log == (mark board "Titan").log

/- Each attacking permanent untaps, including an opponent's creature and a
land. A creature that is not attacking stays tapped. A stun counter is
removed instead. A creature that can't become untapped stays tapped. An
already untapped attacker is unchanged. No attackers changes nothing. -/
#guard
  let g0 := mark (mark board "Titan" (attacking := true)) "Bear" (attacking := true)
  let g0 := addPermanent g0 scout caster caster
  let g0 := mark g0 "Scout"
  let g0 := addPermanent g0 land caster caster
  let g0 := mark g0 "Field" (attacking := true)
  let g := stepEffect g0 untapAttackers
  !tapped g "Titan" && !tapped g "Bear" && !tapped g "Field" &&
    tapped g "Scout" && g.additionalCombatPhases == 0 &&
    logContains g "Titan untaps" && logContains g "Bear untaps" &&
    logContains g "Field untaps"

#guard
  let g0 := mark board "Titan" (attacking := true) (stun := 1)
  let g := stepEffect g0 untapAttackers
  tapped g "Titan" && stunOf g "Titan" == 0 &&
    logContains g "A stun counter is removed from Titan instead of untapping it"

#guard
  let g0 := mark board "Titan" (attacking := true) (cantFrom := some (pid board "Bear"))
  let g := stepEffect g0 untapAttackers
  tapped g "Titan" && logContains g "Titan can't become untapped"

#guard
  let g0 := mark board "Titan" false true
  let g := stepEffect g0 untapAttackers
  !tapped g "Titan" && logContains g "Titan is already untapped"

#guard
  let g0 := mark board "Titan"
  let g := stepEffect g0 untapAttackers
  tapped g "Titan" && g.log == g0.log

/- Untapping attackers and the extra combat are one unified sequence. -/
#guard
  let g0 := mark (mark board "Titan" (attacking := true)) "Bear"
  let g := g0.applyTriggeredAbility caster (.onAttackWithTotalPowerUntapExtraCombat 12) none
    #[Target.permanent (pid g0 "Bear")]
  !tapped g "Titan" && tapped g "Bear" && g.additionalCombatPhases == 1 &&
    logContains g "Attacking creatures untap. After this phase, there is an additional combat phase"

/- Printed phrases and notations stay intact. -/
#guard TriggeredAbility.resolutionPhrase untapTarget == "untap target creature"
#guard TriggeredAbility.resolutionPhrase untapSource == "untap this permanent"
#guard TriggeredAbility.resolutionPhrase untapEnchanted == "untap enchanted creature"
#guard TriggeredAbility.resolutionPhrase Effect.triggerUntapAttackersExtraCombat ==
  "untap attacking creature. After this phase, there is an additional combat phase"
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, untap target creature."
#guard TriggeredAbility.toNotation (TriggeredAbility.mkTrigger .thisEnters untapSource) ==
  "When this permanent enters, untap this permanent."
#guard TriggeredAbility.toNotation (.onEnterEnchanted Instruction.untap) ==
  "When this permanent enters, untap enchanted creature."
#guard TriggeredAbility.toNotation (.onEnterAttachThen Instruction.untap) ==
  "When this permanent enters, attach this permanent to target creature you control. If there is this permanent, untap it."
#guard TriggeredAbility.toNotation (.onAttackWithTotalPowerUntapExtraCombat 12) ==
  "Whenever you attack with creatures with total power 12 or greater, untap attacking creature. After this phase, there is an additional combat phase. This ability triggers only once each turn."

end Mtg.Engine.UntapTests
end
