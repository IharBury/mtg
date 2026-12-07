import Mtg.Demo.DeckList
import Mtg.Demo.WelcomeDecks

/-!
# Compile-time deck-list and Welcome Deck tests (`Mtg.Demo.DeckTests`)

Relocates the `#guard` assertions formerly inline in `Mtg/Demo/DeckList.lean`
and `Mtg/Demo/WelcomeDecks.lean` so the `mtg-demo` executable elaborates with
zero `#guard`s.
-/

namespace Mtg.Demo

open Mtg.Engine

/-! ### Deck list parsing (`DeckList.lean`) -/

#guard
  match parseDeckCountPrefix "4 Lightning Bolt" with
  | some (4, "Lightning Bolt") => true
  | _ => false

#guard
  match parseDeckCountPrefix "4x Mountain" with
  | some (4, "Mountain") => true
  | _ => false

#guard
  match parseDeckCountPrefix "16X Forest" with
  | some (16, "Forest") => true
  | _ => false

#guard parseDeckCountPrefix "Lightning Bolt" == none
#guard parseDeckCountPrefix "4" == none
#guard parseDeckCountPrefix "4x" == none

#guard deckListEntry? "" == none
#guard deckListEntry? "  " == none
#guard deckListEntry? "# comment" == none
#guard deckListEntry? "Deck" == none
#guard deckListEntry? "Sideboard" == none
#guard deckListEntry? "Lightning Bolt" == some (1, "Lightning Bolt")
#guard deckListEntry? "2 Shock" == some (2, "Shock")

-- Test lookup, syntax, headers, errors, and sideboards against a small local card slice
-- so compile-time `#guard`s do not initialize full `supportedCatalogCards` in bytecode
-- (full-catalog `supportedCard?` and `hobbitRed` deck-list checks run natively in `OracleRoundtrip.lean`).
private def sampleDeckCatalog : Array CardDef := #[
  Catalog.lightningBolt,
  Catalog.mountain,
  Catalog.shock,
  Catalog.giantGrowth,
  Catalog.forest
]

#guard
  (findCardIn? sampleDeckCatalog "Lightning Bolt").isSome &&
    (findCardIn? sampleDeckCatalog "lightning bolt").isSome &&
    (findCardIn? sampleDeckCatalog "Mountain").isSome &&
    (findCardIn? sampleDeckCatalog "Black Lotus").isNone &&
    (findCardIn? sampleDeckCatalog "Treasure").isNone &&
    (match parseDeckListIn sampleDeckCatalog #["4 Lightning Bolt", "20 Mountain"] with
      | .ok cards =>
        cards.size == 24 &&
          cards[0]!.name == "Lightning Bolt" &&
          cards[4]!.name == "Mountain"
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["# comment", "", "Shock"] with
      | .ok cards => cards.size == 1 && cards[0]!.name == "Shock"
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["1x Giant Growth"] with
      | .ok cards => cards.size == 1 && cards[0]!.name == "Giant Growth"
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["black lotus"] with
      | .error msg => msg == "line 1: unsupported card: black lotus"
      | .ok _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["# only comments"] with
      | .error msg => msg == "Deck list is empty"
      | .ok _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["0 Mountain"] with
      | .error msg => msg == "line 1: count must be at least 1"
      | .ok _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["Deck", "2 Lightning Bolt", "Sideboard", "1 Shock"] with
      | .ok cards =>
        cards.size == 2 && cards.all (fun c => c.name == "Lightning Bolt")
      | .error _ => false) &&
    (match parseDeckListWithSideboardIn sampleDeckCatalog #["Deck", "2 Lightning Bolt", "Sideboard", "1 Shock"] with
      | .ok (_, side) => side.size == 1 && side.all (fun c => c.name == "Shock")
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["40 Forest"] with
      | .ok cards => cards.size == 40 && cards.all (fun c => c.name == "Forest")
      | .error _ => false)

/-! ### Hobbit Welcome Decks (`WelcomeDecks.lean`) -/

#guard hobbitWhite.size == 40
#guard hobbitBlue.size == 40
#guard hobbitBlack.size == 40
#guard hobbitRed.size == 40
#guard hobbitGreen.size == 40
#guard isLegalDeck .limited hobbitWhite
#guard isLegalDeck .limited hobbitBlue
#guard isLegalDeck .limited hobbitBlack
#guard isLegalDeck .limited hobbitRed
#guard isLegalDeck .limited hobbitGreen
#guard !isLegalDeck .constructed hobbitRed
#guard Color.all.all (fun c => (hobbitDeck c).size == 40 && isLegalDeck .limited (hobbitDeck c))
#guard (hobbitDeck .white).any (fun c => c.name == "Bofur, Reliable Guardian")
#guard (hobbitDeck .blue).any (fun c => c.name == "Bilbo Baggins, Burglar")
#guard (hobbitDeck .black).any (fun c => c.name == "Bilbo's Deadly Slice")
#guard (hobbitDeck .black).any (fun c => c.name == "Gollum, Silent Slinker")
#guard (hobbitDeck .red).any (fun c => c.name == "Smaug, the Great Calamity")
#guard (hobbitDeck .green).any (fun c => c.name == "Elvish Archdruid")

end Mtg.Demo
