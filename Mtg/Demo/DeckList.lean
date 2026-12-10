import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Supported

/-!
# Deck list files

Parse a text deck list whose card names are in `supportedCatalogCards`.
Each non-empty, non-comment line is a card name, optionally preceded by a
copy count (`4 Lightning Bolt` or `4x Lightning Bolt`). Lines that are
exactly `Deck` or `Sideboard` are section headers; sideboard cards are
ignored.
-/

namespace Mtg.Demo

open Mtg.Engine
open Mtg.Engine.Catalog

/-- First card in `catalog` whose English name matches, ignoring case. -/
def findCardIn? (catalog : Array CardDef) (name : String) : Option CardDef :=
  let lower := name.map Char.toLower
  match catalog.find? (fun c => c.name == name || c.combinedName == name) with
  | some c => some c
  | none =>
    catalog.find? (fun c =>
      c.name.map Char.toLower == lower || c.combinedName.map Char.toLower == lower)

/-- First supported catalog card whose English name matches, ignoring case. -/
def supportedCard? (name : String) : Option CardDef :=
  findCardIn? supportedCatalogCards name

/-- Leading copy count and the remaining card name, if the line starts with
a number and a separator (`4 Name` or `4x Name`). -/
def parseDeckCountPrefix (s : String) : Option (Nat × String) :=
  let cs := s.toList
  let digits := cs.takeWhile Char.isDigit
  if digits.isEmpty then
    none
  else
    match String.ofList digits |>.toNat? with
    | none => none
    | some n =>
      let rest := cs.drop digits.length
      match rest with
      | [] => none
      | c :: rest' =>
        if c.isWhitespace then
          let name := String.ofList rest' |>.trimAscii.copy
          if name.isEmpty then none else some (n, name)
        else if c == 'x' || c == 'X' then
          match rest' with
          | [] => none
          | d :: rest'' =>
            if d.isWhitespace then
              let name := String.ofList rest'' |>.trimAscii.copy
              if name.isEmpty then none else some (n, name)
            else none
        else none

/-- `none` for blank lines, `#` comments, and `Deck` / `Sideboard` headers. -/
def deckListEntry? (raw : String) : Option (Nat × String) :=
  let line := raw.trimAscii.copy
  if line.isEmpty || line.startsWith "#" then
    none
  else
    let lower := line.map Char.toLower
    if lower == "deck" || lower == "sideboard" then
      none
    else
      match parseDeckCountPrefix line with
      | some p => some p
      | none => some (1, line)

/-- True after a `Sideboard` header until a later `Deck` header. -/
def isSideboardHeader (raw : String) : Bool :=
  raw.trimAscii.copy.map Char.toLower == "sideboard"

def isDeckHeader (raw : String) : Bool :=
  raw.trimAscii.copy.map Char.toLower == "deck"

/-- Tail-recursive worker for `parseDeckListWithSideboardIn`. -/
def parseDeckListWithSideboardLoop (catalog : Array CardDef) (lines : Array String)
    (idx : Nat) (sideboard : Bool) (cards side : Array CardDef) :
    Except String (Array CardDef × Array CardDef) :=
  if h : idx < lines.size then
    let raw := lines[idx]
    let lineNo := idx + 1
    if isSideboardHeader raw then
      parseDeckListWithSideboardLoop catalog lines (idx + 1) true cards side
    else if isDeckHeader raw then
      parseDeckListWithSideboardLoop catalog lines (idx + 1) false cards side
    else
      match deckListEntry? raw with
      | none =>
        parseDeckListWithSideboardLoop catalog lines (idx + 1) sideboard cards side
      | some (n, name) =>
        if n == 0 then
          .error s!"line {lineNo}: count must be at least 1"
        else
          match findCardIn? catalog name with
          | none => .error s!"line {lineNo}: unsupported card: {name}"
          | some c =>
            if sideboard then
              parseDeckListWithSideboardLoop catalog lines (idx + 1) sideboard cards (side ++ copies n c)
            else
              parseDeckListWithSideboardLoop catalog lines (idx + 1) sideboard (cards ++ copies n c) side
  else if cards.isEmpty then
    .error "Deck list is empty"
  else
    .ok (cards, side)
termination_by lines.size - idx

/-- Expand a deck list into its main deck and sideboard using `catalog` (CR 100.4). -/
def parseDeckListWithSideboardIn (catalog : Array CardDef) (lines : Array String) :
    Except String (Array CardDef × Array CardDef) :=
  parseDeckListWithSideboardLoop catalog lines 0 false #[] #[]

/-- Expand a deck list into cards from `catalog`. Sideboard lines are omitted. -/
def parseDeckListIn (catalog : Array CardDef) (lines : Array String) : Except String (Array CardDef) :=
  (parseDeckListWithSideboardIn catalog lines).map (·.1)

/-- Expand a deck list into its main deck and sideboard (CR 100.4). -/
def parseDeckListWithSideboard (lines : Array String) :
    Except String (Array CardDef × Array CardDef) :=
  parseDeckListWithSideboardIn supportedCatalogCards lines

/-- Expand a deck list into catalog cards. Sideboard lines are omitted. -/
def parseDeckList (lines : Array String) : Except String (Array CardDef) :=
  parseDeckListIn supportedCatalogCards lines

/-- Read a deck list file and resolve every name against the supported catalog. -/
def loadDeckListFile (path : String) : IO (Except String (Array CardDef × Array CardDef)) := do
  try
    let lines ← IO.FS.lines path
    match parseDeckListWithSideboard lines with
    | .ok cards => return .ok cards
    | .error e => return .error s!"Deck list {path}: {e}"
  catch e =>
    return .error s!"Failed to read deck list {path}: {e}"

end Mtg.Demo
