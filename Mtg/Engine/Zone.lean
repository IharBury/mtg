/-!
# Zones (CR 400)

A zone is a place where objects can be during a game. There are normally
seven zones: library, hand, battlefield, graveyard, stack, exile, and
command. Some older cards also use the ante zone.
-/

namespace Mtg.Engine

/-- Identifier for a player, used as an index into `Game.players` (CR 102). -/
structure PlayerId where
  idx : Nat
deriving DecidableEq, Repr, Hashable, Inhabited, BEq

instance : ToString PlayerId where
  toString p := s!"Player {p.idx}"

/-- Unique identity of an in-game object. Moving zones assigns a new id (CR 400.7). -/
structure ObjectId where
  raw : Nat
deriving DecidableEq, Repr, Hashable, Inhabited, BEq

instance : ToString ObjectId where
  toString o := s!"#{o.raw}"

/-- Unique identity of an effect (one-shot per CR 610, or continuous per CR 611).
Allocated independently of `ObjectId` so effect identifiers never interfere with
object identifiers. -/
structure EffectId where
  raw : Nat
deriving DecidableEq, Repr, Hashable, Inhabited, BEq

instance : ToString EffectId where
  toString e := s!"E#{e.raw}"

/-- Identifier for a simultaneous batch of events (CR 603.2c / 608.2f). -/
structure BatchId where
  raw : Nat
deriving DecidableEq, Repr, Hashable, Inhabited, BEq

instance : ToString BatchId where
  toString b := s!"batch#{b.raw}"

/-- The zones of the game (CR 400.1). -/
inductive Zone where
  /-- Per-player hidden zone; the player’s deck at the start of the game (CR 401). -/
  | library (owner : PlayerId)
  /-- Per-player hidden zone of drawn cards (CR 402). -/
  | hand (owner : PlayerId)
  /-- Shared public zone; objects here are permanents (CR 403). -/
  | battlefield
  /-- Per-player public discard pile (CR 404). -/
  | graveyard (owner : PlayerId)
  /-- Shared public zone of pending spells and abilities (CR 405). -/
  | stack
  /-- Shared public holding area (CR 406). -/
  | exile
  /-- Shared public zone for commanders, emblems, schemes, etc. (CR 408). -/
  | command
  /-- Legacy “for keeps” zone (CR 407). -/
  | ante
  /-- Cards a player owns outside the game, such as their sideboard
  (CR 400.11b). Not a zone; these cards aren't in the game. -/
  | outside (owner : PlayerId)
deriving DecidableEq, Repr, Inhabited, BEq

namespace Zone

/-- Graveyard, battlefield, stack, exile, ante, and command are public (CR 400.2). -/
def isPublic : Zone → Bool
  | .library _ | .hand _ | .outside _ => false
  | .battlefield | .graveyard _ | .stack | .exile | .command | .ante => true

/-- Library and hand are hidden even if every card happens to be revealed (CR 400.2). -/
def isHidden (z : Zone) : Bool := !z.isPublic

/-- Each player has their own library, hand, and graveyard (CR 400.1). -/
def isOwned : Zone → Bool
  | .library _ | .hand _ | .graveyard _ => true
  | _ => false

/-- Enforce CR 400.3: if an object would go to any library, graveyard, or hand
other than its owner's, redirect it to its owner's corresponding zone. Shared
zones and `outside` are left unchanged. -/
def toOwnerZone (z : Zone) (owner : PlayerId) : Zone :=
  match z with
  | .library _ => .library owner
  | .hand _ => .hand owner
  | .graveyard _ => .graveyard owner
  | other => other

def owner? : Zone → Option PlayerId
  | .library p | .hand p | .graveyard p | .outside p => some p
  | _ => none

@[simp] theorem toOwnerZone_library (p owner : PlayerId) :
    (Zone.library p).toOwnerZone owner = .library owner := rfl

@[simp] theorem toOwnerZone_hand (p owner : PlayerId) :
    (Zone.hand p).toOwnerZone owner = .hand owner := rfl

@[simp] theorem toOwnerZone_graveyard (p owner : PlayerId) :
    (Zone.graveyard p).toOwnerZone owner = .graveyard owner := rfl

@[simp] theorem toOwnerZone_battlefield (owner : PlayerId) :
    Zone.battlefield.toOwnerZone owner = .battlefield := rfl

@[simp] theorem toOwnerZone_stack (owner : PlayerId) :
    Zone.stack.toOwnerZone owner = .stack := rfl

@[simp] theorem toOwnerZone_exile (owner : PlayerId) :
    Zone.exile.toOwnerZone owner = .exile := rfl

@[simp] theorem toOwnerZone_command (owner : PlayerId) :
    Zone.command.toOwnerZone owner = .command := rfl

@[simp] theorem toOwnerZone_ante (owner : PlayerId) :
    Zone.ante.toOwnerZone owner = .ante := rfl

@[simp] theorem toOwnerZone_outside (p owner : PlayerId) :
    (Zone.outside p).toOwnerZone owner = .outside p := rfl

theorem toOwnerZone_idem (z : Zone) (p q : PlayerId) :
    (z.toOwnerZone p).toOwnerZone q = z.toOwnerZone q := by
  cases z <;> rfl

theorem toOwnerZone_eq_self_of_not_isOwned (z : Zone) (owner : PlayerId)
    (h : z.isOwned = false) :
    z.toOwnerZone owner = z := by
  cases z <;> simp [isOwned] at h ⊢

theorem toOwnerZone_eq_self_of_owner (z : Zone) (owner : PlayerId)
    (h : z.owner? = some owner) :
    z.toOwnerZone owner = z := by
  cases z <;> simp [owner?] at h <;> subst h <;> rfl

theorem toOwnerZone_isOwned (z : Zone) (owner : PlayerId) :
    (z.toOwnerZone owner).isOwned = z.isOwned := by
  cases z <;> rfl

theorem toOwnerZone_isPublic (z : Zone) (owner : PlayerId) :
    (z.toOwnerZone owner).isPublic = z.isPublic := by
  cases z <;> rfl

theorem toOwnerZone_isHidden (z : Zone) (owner : PlayerId) :
    (z.toOwnerZone owner).isHidden = z.isHidden := by
  cases z <;> rfl

theorem toOwnerZone_owner_of_isOwned (z : Zone) (owner : PlayerId)
    (h : z.isOwned = true) :
    (z.toOwnerZone owner).owner? = some owner := by
  cases z <;> simp [isOwned] at h <;> rfl

def englishName : Zone → String
  | .library p => s!"{p}'s library"
  | .hand p => s!"{p}'s hand"
  | .battlefield => "battlefield"
  | .graveyard p => s!"{p}'s graveyard"
  | .stack => "stack"
  | .exile => "exile"
  | .command => "command"
  | .ante => "ante"
  | .outside p => s!"outside the game ({p})"

instance : ToString Zone where
  toString := englishName

end Zone

end Mtg.Engine
