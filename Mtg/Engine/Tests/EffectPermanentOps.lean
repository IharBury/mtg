import Mtg.Engine.Catalog
import Mtg.Engine.Fixture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Game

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
