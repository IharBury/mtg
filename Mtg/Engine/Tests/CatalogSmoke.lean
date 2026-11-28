import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.Supported

/-!
# Catalog membership smoke test

Kept out of `Mtg.Engine.Tests.Marvel` so the 609-card name scan does not
block the MSH gameplay fixtures the demo checks import.

Every supported card, including its back face, must parse with no leftover
rules line. Parsing itself rejects a card that is not fully parsed or whose
spell, mode, adventure, prepare face, Saga chapter, or activated ability
would not resolve.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

def unmodeledSpellReport : String :=
  supportedCatalogCards.foldl (fun acc c =>
    match c.modellingError? with
    | some e => acc ++ e ++ "\n"
    | none => acc) ""

#guard
  if unmodeledSpellReport.isEmpty then true
  else panic! unmodeledSpellReport

private def hasUniqueNames (cards : Array CardDef) : Bool :=
  let names := cards.map (·.name)
  names.foldl (fun (seen : Array String × Bool) nm =>
    if !seen.2 || seen.1.contains nm then (seen.1, false)
    else (seen.1.push nm, true)) (#[], true) |>.2

#guard
  let names := supportedCatalogCards.map (·.name)
  hobbitCards.size == 193 &&
    hobbitEternalCards.size == 117 &&
    mshCards.size == 286 &&
    realityFractureCards.size == 285 &&
    realityFractureCommanderCards.size == 87 &&
    starTrekCards.size == 311 &&
    starTrekCommanderCards.size == 351 &&
    [hobbitCards, hobbitEternalCards, mshCards, realityFractureCards,
      realityFractureCommanderCards, starTrekCards, starTrekCommanderCards].all hasUniqueNames &&
    ["Brave Brawler", "Jennifer Walters", "The Sensational She-Hulk",
      "Stature, Size Shifter", "Academic Ascent", "Blossom-Blessed Angel",
      "Jace's Machinations", "U.S.S. Enterprise-D, Galaxy-Class",
      "Federation Resupply", "Captain Benjamin Sisko",
      "All Good Things . . .", "Hit It!",
      "Hugh, First of Many", "Võx, Child of the Collective",
      "Sulu, Heroic Helmsman", "World at War", "Own the Day",
      "The Best of Both Worlds"].all names.contains

end Mtg.Engine.Tests
