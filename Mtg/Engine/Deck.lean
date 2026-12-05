import Mtg.Engine.Card.CardDef

/-!
# Deck construction (CR 100.2)

Constructed decks have a minimum size of 60. A constructed deck may contain
any number of basic land cards and no more than four of any other English
name.
-/

namespace Mtg.Engine

/-- How a deck is validated before a game begins. -/
inductive Format where
  /-- CR 100.2a: minimum 60, four-of except basic lands. -/
  | constructed
  /-- CR 100.2b: minimum 40, duplicates unrestricted. -/
  | limited
deriving DecidableEq, Repr, Inhabited, BEq

namespace Format

def minDeckSize : Format → Nat
  | .constructed => 60
  | .limited => 40

def englishName : Format → String
  | .constructed => "constructed"
  | .limited => "limited"

instance : ToString Format where
  toString := englishName

end Format

inductive DeckError where
  | tooSmall (got required : Nat)
  | tooManyCopies (cardName : String) (got : Nat)
deriving Repr

namespace DeckError

def message : DeckError → String
  | .tooSmall got required =>
    s!"Deck has {got} cards; minimum is {required}"
  | .tooManyCopies cardName got =>
    s!"Deck has {got} copies of {cardName}; constructed maximum is 4"

instance : ToString DeckError where
  toString := message

end DeckError

/-- Increment the copy count of `name` in an association list, appending
`(name, 1)` when `name` is not yet present. -/
def incName (acc : List (String × Nat)) (name : String) : List (String × Nat) :=
  match acc with
  | [] => [(name, 1)]
  | (k, n) :: rest =>
    if k == name then (k, n + 1) :: rest
    else (k, n) :: incName rest name

/-- Count copies of each English name. -/
def countNames (cards : Array CardDef) : List (String × Nat) :=
  cards.foldl (fun acc c => incName acc c.name) []

/-- Maximum copies of `c` permitted in a constructed deck, or `none` when
unlimited (basic lands and cards with an unlimited deck-limit override; CR 100.2a). -/
def cardDeckCopyLimit? (c : CardDef) : Option Nat :=
  if isBasicLandCard c then none
  else
    match c.deckLimitOverride with
    | some .unlimited => none
    | some (.maxCopies k) => some k
    | none => some 4

/-- Validate constructed copy-count entries against `cards` (CR 100.2a). -/
def checkConstructedCounts (cards : Array CardDef) :
    List (String × Nat) → Except DeckError Unit
  | [] => .ok ()
  | (name, n) :: rest =>
    let limit? : Option Nat :=
      match cards.find? (fun c => c.name == name) with
      | some c => cardDeckCopyLimit? c
      | none => some 4
    match limit? with
    | some maxAllowed =>
      if n > maxAllowed then .error (.tooManyCopies name n)
      else checkConstructedCounts cards rest
    | none => checkConstructedCounts cards rest

/-- Declarative validity specification for a deck in format `fmt` (CR 100.2). -/
def DeckValid (fmt : Format) (cards : Array CardDef) : Prop :=
  fmt.minDeckSize ≤ cards.size ∧
  (fmt = .constructed →
    ∀ (name : String) (c : CardDef) (maxAllowed : Nat),
      cards.find? (fun card => card.name == name) = some c →
      cardDeckCopyLimit? c = some maxAllowed →
      cards.toList.countP (fun card => card.name == name) ≤ maxAllowed)

/-- Validate a deck against format construction rules (CR 100.2). Basic
lands and cards saying a deck can have any number of them are not limited to
four (ruling 769). -/
def validateDeck (fmt : Format) (cards : Array CardDef) : Except DeckError Unit := do
  let need := fmt.minDeckSize
  if cards.size < need then
    throw (.tooSmall cards.size need)
  if fmt == .constructed then
    checkConstructedCounts cards (countNames cards)
  return ()

def isLegalDeck (fmt : Format) (cards : Array CardDef) : Bool :=
  match validateDeck fmt cards with
  | .ok _ => true
  | .error _ => false

end Mtg.Engine
