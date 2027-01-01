import Std.Data.HashSet
import Mtg.Engine.Catalog.Supported
import Mtg.Demo.WelcomeDecks
import Mtg.Demo.StandardDecks
import Mtg.Demo.DeckList
import Mtg.Demo.WebJson

/-!
Exports `web/data/builtin-decks.json`, `web/data/catalog.json`, and
`web/data/replays.json` directly from the authoritative Lean catalog, built-in
decks, and `examples/` directory.

Run via:
  lake env lean --run scripts/export-web-data.lean
-/

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Demo
open Mtg.Demo.WebJson.Json

private def colorLetters (cs : ColorSet) : Array String :=
  (Color.all.filter cs.contains |>.map Color.letter).toArray

private def cardEntryJson (c : CardDef) : String :=
  rawObj #[
    ("name", rawStr c.name),
    ("combinedName", rawStr c.combinedName),
    ("manaCost", rawStr (if c.manaCost.symbols.isEmpty then "" else toString c.manaCost)),
    ("typeLine", rawStr c.typeLine),
    ("pt", rawStr c.ptString),
    ("colors", rawArr ((colorLetters c.colors).map rawStr)),
    ("oracle", rawStr c.renderFullOracle)
  ]

private def countCards (cards : Array CardDef) : Array (Nat × String) :=
  Id.run do
    let mut out : Array (Nat × String) := #[]
    for c in cards do
      match h : out.findIdx? (fun (_, nm) => nm == c.name) with
      | some idx =>
        have hlt : idx < out.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        let (n, nm) := out[idx]'hlt
        out := out.set idx (n + 1, nm) hlt
      | none =>
        out := out.push (1, c.name)
    return out

private def deckTextOf (cards sb : Array CardDef) : String :=
  let mainLines := (countCards cards).toList.map fun (n, nm) => s!"{n} {nm}"
  let sbLines := (countCards sb).toList.map fun (n, nm) => s!"{n} {nm}"
  if sbLines.isEmpty then
    String.intercalate "\n" mainLines
  else
    String.intercalate "\n" (mainLines ++ ["", "Sideboard"] ++ sbLines)

private def builtinDeckJson (id displayName category formatStr description : String)
    (colors : Array String) (main sb : Array CardDef) : String :=
  rawObj #[
    ("id", rawStr id),
    ("name", rawStr displayName),
    ("category", rawStr category),
    ("format", rawStr formatStr),
    ("description", rawStr description),
    ("colors", rawArr (colors.map rawStr)),
    ("cardCount", rawNat main.size),
    ("sideboardCount", rawNat sb.size),
    ("deckText", rawStr (deckTextOf main sb)),
    ("cards", rawArr (main.map fun c => rawStr c.name)),
    ("sideboard", rawArr (sb.map fun c => rawStr c.name))
  ]

private def collectUniqueOracle (allCards : Array CardDef) : Array (String × String) :=
  Id.run do
    let mut seen : Array (String × String) := #[]
    for c in allCards do
      if !seen.any (fun (k, _) => k == c.name) then
        seen := seen.push (c.name, c.renderFullOracle)
    return seen

def main : IO Unit := do
  IO.FS.createDirAll "web/data"

  -- 1. Built-in Hobbit Welcome Decks + Standard Constructed Decks + Example Decks
  let welcomeSpecs : Array (String × String × String × Color × Array String) := #[
    ("white", "White — Hobbit Welcome Deck", "40-card Limited Welcome Deck (Bofur, Fiend Hunter, Dawn of a New Age)", .white, #["W"]),
    ("blue", "Blue — Hobbit Welcome Deck", "40-card Limited Welcome Deck (Bilbo, Lórien Revealed, Colossal Whale)", .blue, #["U"]),
    ("black", "Black — Hobbit Welcome Deck", "40-card Limited Welcome Deck (Gollum, Languish, Shadow of the Enemy)", .black, #["B"]),
    ("red", "Red — Hobbit Welcome Deck", "40-card Limited Welcome Deck (Smaug, Gandalf, Inferno Titan)", .red, #["R"]),
    ("green", "Green — Hobbit Welcome Deck", "40-card Limited Welcome Deck (Celeborn, Beorn, Elvish Archdruid)", .green, #["G"])
  ]

  let standardSpecs : Array (StandardDeck × String × Array String) := #[
    (.azoriusMomo, "60-card Standard Constructed + 15-card sideboard (uses dedicated matchup AI vs. 4c Control)", #["W", "U"]),
    (.fourColorControl, "60-card Standard Constructed + 15-card sideboard (uses dedicated matchup AI vs. Azorius Momo)", #["W", "U", "B", "R"]),
    (.azoriusMomoVs4cControl, "Post-sideboard 60-card Azorius Momo tuned against 4c Control", #["W", "U"]),
    (.fourColorControlVsAzoriusMomo, "Post-sideboard 60-card 4c Control tuned against Azorius Momo", #["W", "U", "B", "R"])
  ]

  let mut deckJsons : Array String := #[]
  let mut builtinCardsAcc : Array CardDef := #[]

  for (id, nm, desc, col, cols) in welcomeSpecs do
    let cards := hobbitDeck col
    builtinCardsAcc := builtinCardsAcc ++ cards
    deckJsons := deckJsons.push (builtinDeckJson id nm "welcome" "limited" desc cols cards #[])

  for (sd, desc, cols) in standardSpecs do
    let cards := sd.deck
    let sb := sd.sideboard
    builtinCardsAcc := builtinCardsAcc ++ cards ++ sb
    deckJsons := deckJsons.push (builtinDeckJson sd.id sd.displayName "standard" "constructed" desc cols cards sb)

  -- Example deck files under examples/decks/
  let exampleDeckFiles : Array (String × String × String) := #[
    ("examples/decks/Alex_Rohan_MSH_Draft.txt", "Alex Rohan — MSH Draft", "limited"),
    ("examples/decks/Bernardo_Tores_MSH_Draft.txt", "Bernardo Tores — MSH Draft", "limited"),
    ("examples/decks/NicolaiBolas_FRA_Draft.txt", "NicolaiBolas — FRA Draft", "limited"),
    ("examples/decks/Tomb1_FRA_Draft.txt", "Tomb1 — FRA Draft", "limited"),
    ("examples/decks/LSV_TRK_Draft.txt", "LSV — TRK Draft", "limited"),
    ("examples/decks/Shouloucou_TRK_Draft.txt", "Shouloucou — TRK Draft", "limited"),
    ("examples/decks/Mono_Black_Magic_Standard.txt", "Mono Black Magic — Standard", "constructed"),
    ("examples/decks/arnavjoshua_Standard.txt", "arnavjoshua — Standard", "constructed")
  ]

  for (path, label, fmt) in exampleDeckFiles do
    match (← loadDeckListFile path) with
    | .ok (cards, sb) =>
      builtinCardsAcc := builtinCardsAcc ++ cards ++ sb
      let mut colorSet : ColorSet := {}
      for c in cards do
        colorSet := ColorSet.union colorSet c.colors
      let cols := colorLetters colorSet
      deckJsons := deckJsons.push (builtinDeckJson path label "example" fmt s!"Deck list from {path}" cols cards sb)
    | .error e =>
      IO.eprintln s!"Warning: skipping {path}: {e}"

  let builtinOraclePairs := collectUniqueOracle builtinCardsAcc
  let builtinCardMap := rawObj (builtinOraclePairs.map fun (nm, txt) => (nm, rawStr txt))

  let builtinJson := rawObj #[
    ("decks", rawArr deckJsons),
    ("cards", builtinCardMap)
  ]
  IO.FS.writeFile "web/data/builtin-decks.json" builtinJson
  IO.println s!"Wrote web/data/builtin-decks.json ({deckJsons.size} decks, {builtinOraclePairs.size} unique cards)"

  -- 2. Full supported catalog for custom deck lists & card browser
  let mut catalogEntries : Array String := #[]
  let mut seenNames : Std.HashSet String := Std.HashSet.emptyWithCapacity supportedCatalogCards.size
  for c in supportedCatalogCards do
    if !seenNames.contains c.name then
      seenNames := seenNames.insert c.name
      catalogEntries := catalogEntries.push (cardEntryJson c)
  let catalogJson := rawObj #[
    ("count", rawNat catalogEntries.size),
    ("cards", rawArr catalogEntries)
  ]
  IO.FS.writeFile "web/data/catalog.json" catalogJson
  IO.println s!"Wrote web/data/catalog.json ({catalogEntries.size} unique catalog cards)"

  -- 3. Example replay scripts from examples/*.txt
  let replayFiles : Array (String × String) := #[
    ("examples/Red_vs_Green_1.txt", "Red vs. Green #1 (Chandra vs. Nissa)"),
    ("examples/Red_vs_Green_2.txt", "Red vs. Green #2 (Chandra vs. Nissa)"),
    ("examples/White_vs_Blue_1.txt", "White vs. Blue #1 (Adam vs. Eva)"),
    ("examples/Red_vs_Black_1.txt", "Red vs. Black #1 (Adam vs. Eva)"),
    ("examples/Red_vs_Black_2.txt", "Red vs. Black #2 (Adam vs. Eva)"),
    ("examples/Green_vs_Black_1.txt", "Green vs. Black #1 (Adam vs. Eva)"),
    ("examples/Green_vs_Black_2.txt", "Green vs. Black #2 (Chakka vs. KingLW1)"),
    ("examples/MSH_draft_1.txt", "MSH Draft #1"),
    ("examples/FRA_draft_1.txt", "FRA Draft #1"),
    ("examples/TRK_draft_1.txt", "TRK Draft #1"),
    ("examples/Standard_2026_1.txt", "Standard 2026 #1")
  ]
  let mut replayJsons : Array String := #[]
  for (path, title) in replayFiles do
    let content ← IO.FS.readFile path
    replayJsons := replayJsons.push (rawObj #[
      ("id", rawStr path),
      ("title", rawStr title),
      ("script", rawStr content)
    ])
  IO.FS.writeFile "web/data/replays.json" (rawObj #[("replays", rawArr replayJsons)])
  IO.println s!"Wrote web/data/replays.json ({replayJsons.size} replay scripts)"
