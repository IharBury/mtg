import Mtg.Engine.Tests.Builders
import Mtg.Engine.Catalog
import Mtg.Engine.Fixture
import Mtg.Engine.Game
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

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
  "When this permanent enters, destroy artifact or enchantment an opponent controls. You gain life equal to the number of cards moved this way."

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
