import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Catalog
import Mtg.Engine.Fixture
import Mtg.Engine.Game

/-!
# Shared `#guard`-free test helpers

Shared game-setup and assertion helpers extracted from `#guard`-heavy test
modules (`Tests/Turns`, `Tests/Auras`, `Tests/Abilities`, `Tests/Effects`,
`Tests/Equipment`, `Tests/Activation`, `FraOracleTests*`, `FraCardTests*`,
`MshOracleTests`, and `OracleRulingTests`) so all gameplay, card, and ruling
test suites compile in parallel.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- A 0/0 creature kept alive only by an until-end-of-turn pump. -/
def zeroZero : CardDef :=
  creature "Zero/Zero" ManaCost.empty #[] 0 0

def addPumpedCreature (g : Game) (card : CardDef) (pumpP pumpT : Int) : Game :=
  let g := insertObject g card g.activePlayer .battlefield (some g.activePlayer)
    { summoningSick := false }
  let o := g.battlefield.back!
  g.createEffect (.pump o.id pumpP pumpT)

/-- Put `card` into `p`'s hand without drawing. -/
def addToHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

/-- Put `card` into `p`'s graveyard. -/
def addToGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

/-- Put `card` on top of `p`'s library (the back of the library array). -/
def addToLibraryTop (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.library p)

/-- Propose a spell (CR 601.2a) and announce its target (CR 601.2c). -/
def proposeTargeted (g : Game) (p : PlayerId) (id : ObjectId) (t : Target) : Game :=
  mustApply (mustApply g p (.cast id)) p (.target t)

def handCardNamed (g : Game) (p : PlayerId) (name : String) : GameObject :=
  match (g.handObjects p).find? (fun o => o.name == name) with
  | some o => o
  | none => panic! s!"expected {name} in hand"

def namedPermanent (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (fun o => o.name == name) with
  | some o => o
  | none => panic! s!"expected {name} on the battlefield"

/-- True when a battlefield permanent named `n` exists. -/
def onBattlefield (g : Game) (n : String) : Bool :=
  g.battlefield.any (fun o => o.name == n)

/-- Put `card` on the battlefield and let its enters abilities trigger. -/
def mshEnter (g : Game) (card : CardDef) : Game :=
  let (g, obj) := g.allocObject card ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
  (g.afterPermanentEnters (g.object! newId)).receivePriority ⟨0⟩

def namedGraveyardCard (g : Game) (p : PlayerId) (name : String) : GameObject :=
  match g.objects.find? (fun o => o.name == name && o.zone == .graveyard p) with
  | some o => o
  | none => panic! s!"expected {name} in the graveyard"

/-- Fill `p`'s mana pool with `n` mana of color `c`. -/
def withMana (g : Game) (p : PlayerId) (c : Color) (n : Nat := 4) : Game :=
  g.addMana p (.colored c) n

/-- Fill `p`'s mana pool with `n` green mana. -/
def withGreenMana (g : Game) (p : PlayerId) (n : Nat := 4) : Game :=
  withMana g p .green n

/-- Fill `p`'s mana pool with `n` red mana. -/
def withRedMana (g : Game) (p : PlayerId) (n : Nat := 4) : Game :=
  withMana g p .red n

/-- Fill `p`'s mana pool with `n` black mana. -/
def withBlackMana (g : Game) (p : PlayerId) (n : Nat := 4) : Game :=
  withMana g p .black n

/-- Fill `p`'s mana pool with `n` white mana. -/
def withWhiteMana (g : Game) (p : PlayerId) (n : Nat := 5) : Game :=
  withMana g p .white n

/-- Fill `p`'s mana pool with `n` blue mana. -/
def withBlueMana (g : Game) (p : PlayerId) (n : Nat := 4) : Game :=
  withMana g p .blue n

/-- Empty `p`'s hand and mark a land already played this turn. -/
def clearHandPlayedLand (g : Game) (p : PlayerId) : Game :=
  (emptyHand g p).recordLandPlayed p

/-- Put `aura` onto the battlefield already attached to `host`. -/
def addAttachedAura (g : Game) (aura : CardDef) (host : GameObject)
    (owner controller : PlayerId) : Game :=
  let (g, _) := g.allocObject aura owner .battlefield (some controller)
    (attachedTo := some host.id)
  g

/-- Keep the looked-at cards on top in their current order (CR 701.22). -/
def keepScry (g : Game) : Game :=
  match g.pending with
  | .scry p n _ => mustApply g p (.scry (g.scryLookedIds p n) #[])
  | _ => panic! "expected a pending scry"

def readyMain (g : Game) : Game :=
  g.recordLandPlayed ⟨0⟩

def addForests (g : Game) (p : PlayerId) : Nat → Game
  | 0 => g
  | n + 1 => addPermanent (addForests g p n) forest p p

def tapNextMana (g : Game) (p : PlayerId) : Game :=
  match (g.manaSources p)[0]? with
  | none => panic! "expected a mana source"
  | some (src, types) =>
    match types[0]? with
    | none => panic! "expected a mana type"
    | some t => mustApply g p (.tapForMana src.id t)

namespace Idle

/-- Apply idle actions until the stack is empty and no choice is pending. -/
def settle (g : Game) : Nat → Game
  | 0 => panic! "settle fuel exhausted"
  | n + 1 =>
    if g.over then g
    else if g.stack.isEmpty && g.pending == .none && !g.hasWaitingTriggers then g
    else settle (applyIdle g) n

/-- Add one lore counter to the named Saga and resolve the resulting chapter. -/
def addSagaLore (g : Game) (name : String) : Game :=
  let g := g.addOneLoreCounter (namedPermanent g name)
  settle (g.receivePriority ⟨0⟩) 24

end Idle

end Mtg.Engine.Tests

namespace Mtg.Engine.FraRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- True when `c` keeps an unparsed prepare-face rules line. -/
def keepsPrintedText (c : CardDef) : Bool :=
  match c.prepareFace with
  | some face => face.spellEffect.isNone
  | none => false

/-- Put `card` onto the battlefield under `p`'s control as if it entered,
so it gets loyalty counters and enters prepared. -/
def enterPermanent (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let (g, obj) := g.allocObject card p (.outside p) none
  let (g, newId) := g.putOntoBattlefield obj.id p (summoningSick := false)
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.afterLastPermanentEnters (some obj.id) false)
  else
    g.afterPermanentEnters (g.object! newId)

/-- The first Jace planeswalker token `p` controls. -/
def jaceTokenOf (g : Game) (p : PlayerId := ⟨0⟩) : GameObject :=
  match (g.jacePlaneswalkerTokens p)[0]? with
  | some o => o
  | none => panic! "expected a Jace planeswalker token"

/-- True when applying `a` is rejected and the error mentions `needle`. -/
def rejects (g : Game) (p : PlayerId) (a : Action) (needle : String) : Bool :=
  match g.apply p a with
  | .error e => mentions e needle
  | .ok _ => false

/-- Exiled objects named `name`. -/
def exiledCopies (g : Game) (name : String) : Array GameObject :=
  g.objects.filter (fun o => o.zone == .exile && o.name == name)

/-- The object named `name` in `p`'s graveyard. -/
def graveyardCard (g : Game) (p : PlayerId) (name : String) : GameObject :=
  match (g.player p).graveyard.find? (fun id => (g.object! id).name == name) with
  | some id => g.object! id
  | none => panic! s!"expected {name} in the graveyard"

/-- Pass priority until the stack is empty, resolving each object. -/
def resolveStack (g : Game) : Nat → Game
  | 0 => g
  | n + 1 => if g.stack.isEmpty && g.pending == .none then g else resolveStack (applyIdle g) n

/-- Grant lifelink until end of turn so the creature's combat damage gains life. -/
def withLifelink (g : Game) (name : String) : Game :=
  let o := namedPermanent g name
  g.createEffect (.keywordsUntilEot o.id #[Keyword.lifelink])

/-- Attack with every creature named in `names` and let combat damage happen,
optionally blocked by `blockers` (blocker name, attacker name). -/
def attackWith (g : Game) (names : Array String)
    (blockers : Array (String × String) := #[]) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (names.map (fun n => (namedPermanent g n).id)))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers (blockers.map (fun (b, a) =>
    ((namedPermanent g b).id, (namedPermanent g a).id))))
  passBoth g

def playLandNamed (g : Game) (card : CardDef) : Game :=
  let g := addToHand g card ⟨0⟩
  mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ card.name).id)

/-- The top stack object's name, if any. -/
def topOfStack (g : Game) : String :=
  match g.stack.back? with
  | some e => (g.object! e.objectId).name
  | none => ""

/-- Cast Shock at Nissa from Chandra's hand and stop after paying. -/
def castShockAtNissa (g : Game) : Game :=
  let g := withRedMana (addToHand g shock ⟨0⟩) ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  mustApply g ⟨0⟩ .pay

end Mtg.Engine.FraRulingTests

namespace Mtg.Engine.FraCardTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

/-- Add `n` mana of every color to `p`'s pool. -/
def everyColor (g : Game) (p : PlayerId := me) (n : Nat := 4) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun g c => withMana g p c n) g

/-- Put `card` into `p`'s hand and cast it: `steps` announce modes, costs, and
targets in order; then pay. -/
def castFra (g : Game) (card : CardDef) (steps : List Action := []) (p : PlayerId := me) :
    Game :=
  let g := everyColor (addToHand g card p) p
  let g := mustApply g p (.cast (handCardNamed g p card.name).id)
  let g := steps.foldl (fun g a => mustApply g p a) g
  mustApply g p .pay

def resolved (g : Game) : Game := resolveStack g 40

def perm (g : Game) (name : String) : Target := .permanent (namedPermanent g name).id

def tgt (g : Game) (name : String) : Action := .target (perm g name)

def gyTarget (g : Game) (p : PlayerId) (name : String) : Action :=
  .target (.card (graveyardCard g p name).id)

def handSize (g : Game) (p : PlayerId) : Nat := (g.player p).hand.size

def life (g : Game) (p : PlayerId) : Int := (g.player p).life

def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).graveyard.any (fun id => (g.object! id).name == name)

def inExile (g : Game) (name : String) : Bool :=
  g.objects.any (fun o => o.zone == .exile && o.name == name)

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

def counters (g : Game) (name : String) : Nat :=
  (namedPermanent g name).status.plusOnePlusOne

def creaturesNamed (g : Game) (name : String) : Nat :=
  (g.battlefield.filter (·.name == name)).size

/-- True when casting `card` with `steps` is rejected at some step. -/
def castRejected (g : Game) (card : CardDef) (steps : List Action) (p : PlayerId := me) : Bool :=
  let g := everyColor (addToHand g card p) p
  let run := (g.apply p (.cast (handCardNamed g p card.name).id)).bind fun g =>
    steps.foldlM (fun g a => g.apply p a) g
  match run with
  | .error _ => true
  | .ok _ => false

def withBears : Game := addPermanent afterDraw grizzlyBears opp opp
def withGiant : Game := addPermanent afterDraw hillGiant opp opp

end Mtg.Engine.FraCardTests

namespace Mtg.Engine.FraCardTests2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

/-- Put waiting triggers on the stack and resolve everything with default
choices. -/
def settle (g : Game) : Game := resolveStack (g.receivePriority g.activePlayer) 60

/-- Put waiting triggers on the stack (choosing targets by default) without
resolving them. -/
def stackTriggers (g : Game) : Game := g.receivePriority g.activePlayer

/-- Resolve the top of the stack. -/
def resolveTop (g : Game) : Game := passBoth g

def pendingFra (g : Game) : Option ResolutionChoice :=
  match g.pending with
  | .resolutionChoice _ c => some c
  | _ => none

def tapped (g : Game) (name : String) : Game :=
  setTapped g (namedPermanent g name).id true

def plusOnes (g : Game) (name : String) (n : Nat) : Game :=
  let o := namedPermanent g name
  let g := g.recordRemoveCounters o.id .plusOnePlusOne o.status.plusOnePlusOne
  g.recordPutCounters o.id .plusOnePlusOne n

def mine (g : Game) (name : String) : GameObject :=
  ((g.permanentsOf me).find? (·.name == name)).get!

def theirs (g : Game) (name : String) : GameObject :=
  ((g.permanentsOf opp).find? (·.name == name)).get!

/-- Attack with `names`, resolving attack triggers by default, then have the
opponent block with `blockers` and finish combat damage. -/
def attackThen (g : Game) (names : Array String)
    (blockers : Array (String × String) := #[]) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me (.declareAttackers (names.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  let g := mustApply g opp (.declareBlockers (blockers.map (fun (b, a) =>
    ((namedPermanent g b).id, (namedPermanent g a).id))))
  settle (skipTo g .postcombatMain 80)

def libraryTopName (g : Game) (p : PlayerId) : String :=
  ((g.player p).library.back?.map (fun id => (g.object! id).name)).getD ""

end Mtg.Engine.FraCardTests2

namespace Mtg.Engine.FraCardTests3

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2

/-- Index of `o`'s activated ability whose printed line (or effect phrase)
mentions `needle`. -/
def abIdx (g : Game) (o : GameObject) (needle : String) : Nat :=
  let abs := g.activatedAbilitiesOf o
  ((List.range abs.size).find? (fun i =>
    mentions abs[i]!.toNotation needle || mentions abs[i]!.effect.toNotation needle)).getD 0

/-- Index of `o`'s loyalty ability with symbol `sym`. -/
def loyIdx (g : Game) (o : GameObject) (sym : LoyaltySymbol) : Nat :=
  let abs := g.activatedAbilitiesOf o
  ((List.range abs.size).find? (fun i => abs[i]!.cost.loyalty == some sym)).getD 0

/-- Begin activating ability `idx` of object `id`: `steps` announce X and
targets, then mana is paid from a pool with every color. -/
def activateId (g : Game) (id : ObjectId) (idx : Nat) (steps : List Action := [])
    (p : PlayerId := me) : Game :=
  let g := everyColor g p 6
  let g := mustApply g p (.activate id idx)
  let g := steps.foldl (fun g a => mustApply g p a) g
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

/-- Activate the ability of permanent `name` that mentions `needle`. -/
def activateNamed (g : Game) (name needle : String) (steps : List Action := [])
    (p : PlayerId := me) : Game :=
  let o := namedPermanent g name
  activateId g o.id (abIdx g o needle) steps p

/-- Activate the loyalty ability `sym` of planeswalker `name`. -/
def loyaltyAbility (g : Game) (name : String) (sym : LoyaltySymbol)
    (steps : List Action := []) : Game :=
  let o := namedPermanent g name
  activateId g o.id (loyIdx g o sym) steps

/-- True when activating `needle` of `o` is rejected. -/
def activationRejected (g : Game) (o : GameObject) (needle : String)
    (steps : List Action := []) (p : PlayerId := me) : Bool :=
  let g := everyColor g p 6
  match (g.apply p (.activate o.id (abIdx g o needle))).bind fun g =>
      steps.foldlM (fun g a => g.apply p a) g with
  | .error _ => true
  | .ok _ => false

def withLoyalty (g : Game) (name : String) (n : Nat) : Game :=
  let o := namedPermanent g name
  let g := g.recordRemoveCounters o.id .loyalty o.status.loyaltyCounters
  g.recordPutCounters o.id .loyalty n

def pw (card : CardDef) (n : Nat) (g : Game := afterDraw) : Game :=
  withLoyalty (addPermanent g card me me) card.name n

def loyaltyOf (g : Game) (name : String) : Nat := (namedPermanent g name).status.loyaltyCounters

def graveyardObj (g : Game) (p : PlayerId) (name : String) : GameObject := graveyardCard g p name

def handObj (g : Game) (p : PlayerId) (name : String) : GameObject := handCardNamed g p name

def power (g : Game) (name : String) : Int := g.power (namedPermanent g name)

def toughness (g : Game) (name : String) : Int := g.toughness (namedPermanent g name)

def kw (g : Game) (name : String) : Array KeywordAbility := g.currentKeywords (namedPermanent g name)

def millN (g : Game) (p : PlayerId) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addToGraveyard g island p) g

def equip (g : Game) (gear host : String) : Game :=
  let o := namedPermanent g gear
  g.attachSourceTo o (namedPermanent g host)

end Mtg.Engine.FraCardTests3

namespace Mtg.Engine.MshRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Snapshot used to exercise `finishProposedSpell` restricted-mana payment. -/
def dummyProposal (_g : Game) (kind : ProposalKind) (src : GameObject) (cost : ManaCost)
    (discardSource : Bool := false) : ProposedSpell :=
  { caster := ⟨0⟩
    cost
    spellId := src.id
    original := src
    kind
    sourceId := if kind == .spell then none else some src.id
    activation :=
      if kind == .activatedAbility && src.zone == .graveyard ⟨0⟩ then
        some { cost := CostSpec.empty, activeZones := #[.graveyard], effect := default }
      else none
    discardSource }

/-- True when the proposed cost is paid (not reversed). -/
def paidOk (g : Game) (prop : ProposedSpell) : Bool :=
  let g := (g.pushProposalScope prop.caster (.spell true)).change (.proposedSpell (some prop))
  match g.finishProposedSpell with
  | .error _ => false
  | .ok g' => !g'.log.any (fun s => mentions s "reversed")

/-- True when the engine reverses the proposal for lack of payable mana. -/
def reversedPay (g : Game) (prop : ProposedSpell) : Bool :=
  let g := (g.pushProposalScope prop.caster (.spell true)).change (.proposedSpell (some prop))
  match g.finishProposedSpell with
  | .error _ => true
  | .ok g' => g'.log.any (fun s => mentions s "reversed")

def graveyardCardNamed (g : Game) (p : PlayerId) (name : String) : GameObject :=
  match g.objects.find? (fun o => o.name == name && o.zone == .graveyard p) with
  | some o => o
  | none => panic! s!"expected {name} in graveyard"

def discardNamed (g : Game) (p : PlayerId) (name : String) : Game :=
  match g.pending with
  | .resolutionChoice q (.chooseObjects { acceptDiscardAlias := true, .. }) =>
    if q == p then mustApply g p (.discard (handCardNamed g p name).id) else g
  | _ => g

end Mtg.Engine.MshRulingTests

namespace Mtg.Engine.RulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- A 0/0 legendary Storied creature used only to test judge ruling 26. -/
def zeroStoried : CardDef :=
  legendaryCreature "Zero Story" ManaCost.empty #["Dwarf"] 0 0
    (keywords := #[Keyword.storied])

/-- Attach `equipName` to `hostName` and put `n` hone counters on the Equipment. -/
def honeOn (g : Game) (equipName hostName : String) (n : Nat) : Game :=
  let eq := namedPermanent g equipName
  let host := namedPermanent g hostName
  let g := g.attachSourceTo eq host
  g.recordPutCounters (namedPermanent g equipName).id .hone n

def namedObject (g : Game) (name : String) : GameObject :=
  match g.objects.find? (fun o => o.name == name && o.zone == .battlefield) with
  | some o => o
  | none => panic! s!"expected {name} in the battlefield zone"

def countWaiting (g : Game) (ab : TriggeredAbility) : Nat :=
  g.waitingTriggers.filter (fun wt => wt.ability == ab) |>.size

def xGreenCreature : CardDef :=
  creature "X Beast" { symbols := #[.x, .colored .green] } #["Beast"] 0 1

end Mtg.Engine.RulingTests
