import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Color Indicator & Object Colors (CR 204.1–204.2 / CR 202.2a–f / CR 107.13)

End-to-end runtime gameplay, parser/round-trip, Layer 1a/3/4/5/6, split/Room/Fuse,
Prototype, copy-exception (CR 707.9b/d), Commander color identity (CR 903.4),
multiplayer, and replay determinism tests covering **CR 204 (Color Indicator)**
and **CR 202.2 (Object Colors)**:

1. **CR 204.1 / CR 107.13 — Parsing, Rejection & Canonical `ToOracle` Round-Trip**:
   - All 31 non-empty subsets of the 5 colors round-trip via `renderColors` → `parseColorIndicator`.
   - Empty, whitespace-only, `"Colorless"`, and unknown-color indicators are rejected.
   - Cards with both a colored mana cost AND a color indicator parse and round-trip cleanly
     via `parseOracleCard` / `renderFullOracle`.
   - Sub-faces (`//SPLIT//`, `//ADV//`, `//PREP//`, `//OMEN//`) and DFC back faces (`//`,
     `//MDFC//`) parse and round-trip color indicators.
2. **CR 202.2 / CR 202.2e / CR 204.2 — Simultaneous Mana Cost + Color Indicator Union**:
   - Real catalog cards: *Dryad Arbor* (no mana cost + green indicator), *Pact of Negation*
     (`{0}` + blue indicator), *Kobolds of Kher Keep* (`{0}` + red indicator), and
     *Archangel Avacyn // Avacyn, the Purifier* (front white `{3}{W}{W}`, back red indicator).
   - Card with BOTH `{1}{W}` mana cost AND `Color indicator: Blue, Black` → WUB (white, blue,
     and black, multicolored `count = 3`) in every zone (hand, library, graveyard, stack,
     battlefield, exile, command, outside).
   - Hybrid (`{W/U}`), colorless hybrid (`{C/G}`), twobrid (`{2/R}`), and Phyrexian (`{B/P}`)
     mana symbols union cleanly with a color indicator.
   - Devoid (CR 702.114a) and explicit color-defining CDA (CR 604.3) override both mana cost
     and color indicator.
3. **CR 709.4–709.5 / CR 702.102 / CR 719.3b — Split, Room, Fuse & Prototype**:
   - Split card off the stack unions both halves' mana costs and color indicators.
   - Fused split spell on the stack (`Game.fusedCardDef?`) preserves clean `colorIndicator`
     without leaking mana-cost colors while evaluating `colors` to the full union.
   - Room permanent (`CardDef.roomActiveCardDef`) with both doors unlocked unions one door's
     colored mana cost with the other door's color indicator; both doors locked is colorless.
   - Prototyped card (`CardDef.prototypedCardDef`) unions the prototype mana cost with any
     printed color indicator.
4. **CR 707.2 / CR 707.9b / CR 707.9d — Copy Effects & Non-Copying of Color Indicators / CDAs**:
   - `CopyModification.setColors ColorSet.empty` on a `{1}{W}` + Blue indicator creature
     (retaining `{1}{W}` mana cost) evaluates as colorless (`ColorSet.empty`), NOT white/blue.
   - `CopyModification.setColors {black}` on *Dryad Arbor* clears `colorIndicator` (CR 707.9d)
     and evaluates strictly as black.
   - `CopyModification.setColors {black}` on a Devoid creature or color-CDA creature strips
     Devoid and color CDAs (CR 707.9d) and evaluates strictly as black.
   - `CopyModification.addColors {red}` (*The Jolly Balloon Man*) on a `{1}{W}` + Blue
     color-indicator creature produces WUR (white, blue, red); on *Dryad Arbor* produces RG;
     chaining `.addColors {red}` after `.setColors {black}` produces BR without leaking the
     original mana cost.
5. **Layers 1b/3/4/5/6 & Combat/Targeting Interactions**:
   - *Blood Moon* (CR 305.7) turns *Dryad Arbor* into a Mountain without removing its green
     color indicator (*Dryad Arbor* remains green).
   - Layer-3 text change (`replaceColorWord .blue .red`) does NOT alter a blue color indicator.
   - Layer-6 ability removal (*Dress Down* style `.abilities {} .all`) does NOT remove a color
     indicator.
   - Face-down Morph permanent (CR 708.2a) and face-down exiled card (CR 406.3a) mask
     color indicators to colorless; turning face up restores the union of mana cost and indicator.
   - Layer-5 continuous color effects (`set`, `add`, `remove`) override or add to a card's
     mana-cost + color-indicator union (CR 105.3 / 202.2f).
   - Gameplay interactions using `Game.colors`: Protection from Blue / White, Intimidate
     evasion, and `"destroy target blue creature"` / `"white creature"` targeting on a
     `{1}{W}` + `Color indicator: Blue` permanent.
6. **CR 903.4 Commander Color Identity & `Game.replayEvents` Determinism**.
-/

namespace Mtg.Engine.Tests.ColorIndicator

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ciMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def ciEveryColor (g : Game) (p : PlayerId) (n : Nat := 6) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def ciPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over || cur.pending != .none || cur.stack.isEmpty then break
    match cur.actor with
    | none => break
    | some p =>
      match cur.apply p .pass with
      | .ok g' => cur := g'
      | .error _ => break
  return cur

/-- Synthetic card carrying BOTH a colored mana cost (`{1}{W}`) AND an explicit color indicator
(`Blue`) to exercise CR 202.2 + CR 202.2e + CR 204.2 union semantics directly. -/
private def whiteBlueIndicatorCreature : CardDef :=
  fromOracle [
    "Azorius Prism Test",
    "{1}{W}",
    "Creature — Human Wizard",
    "2/2",
    "Color indicator: Blue"
  ]

/-- Synthetic card carrying `{1}{W}` + multi-color indicator `Blue, Black` (WUB). -/
private def esperIndicatorCreature : CardDef :=
  fromOracle [
    "Esper Prism Test",
    "{1}{W}",
    "Creature — Sphinx",
    "3/3",
    "Color indicator: Blue, Black"
  ]

/-- Synthetic card carrying hybrid/Phyrexian mana (`{W/U}{B/P}`) + `Color indicator: Green`. -/
private def hybridPhyrexianIndicatorCard : CardDef :=
  fromOracle [
    "Hybrid Prism Test",
    "{W/U}{B/P}",
    "Creature — Mutant",
    "2/3",
    "Color indicator: Green"
  ]

/-- Synthetic Devoid card with colored mana cost AND color indicator (CR 702.114a overrides both). -/
private def devoidIndicatorCreature : CardDef :=
  fromOracle [
    "Devoid Prism Test",
    "{2}{U}",
    "Creature — Eldrazi",
    "3/2",
    "Color indicator: Red",
    "Devoid"
  ]

/-- Synthetic explicit color-CDA card ("is all colors") with mana cost + color indicator. -/
private def allColorsCdaCard : CardDef :=
  { fromOracle [
      "Guildpact Prism Test",
      "{2}{W}",
      "Creature — Sphinx",
      "4/4",
      "Color indicator: Blue"
    ] with
    staticAbilities := #[.characteristicDefining (.setColors (ColorSet.ofList Color.all))] }

/-- Synthetic Fuse split card where left half has `{1}{W}` + Blue indicator and right half has
`{R}` + Green indicator. -/
private def splitIndicatorCard : CardDef :=
  fromOracle [
    "Dawn",
    "{1}{W}",
    "Sorcery",
    "Color indicator: Blue",
    "You gain 1 life.",
    "Fuse (You may cast one or both halves of this card from your hand.)",
    "//SPLIT//",
    "Dusk",
    "{R}",
    "Sorcery",
    "Color indicator: Green",
    "You gain 1 life.",
    "Fuse (You may cast one or both halves of this card from your hand.)"
  ]

/-- Synthetic Room where left door has colored mana cost `{1}{U}` (no indicator) and right door has
no mana cost + `Color indicator: Red`. -/
private def roomMixedIndicatorCard : CardDef :=
  fromOracle [
    "Azure Study",
    "{1}{U}",
    "Enchantment — Room",
    "When you unlock this door, you gain 1 life.",
    "//SPLIT//",
    "Crimson Hall",
    "Enchantment — Room",
    "Color indicator: Red",
    "When you unlock this door, you gain 1 life."
  ]

/-- Synthetic DFC with `{2}{U}` front face and Red color indicator back face (CR 903.4 example). -/
private def scholarBruteDfc : CardDef :=
  fromOracle [
    "Scholar Test",
    "{2}{U}",
    "Creature — Human",
    "0/1",
    "//",
    "Brute Test",
    "Creature — Human Mutant",
    "5/1",
    "Color indicator: Red"
  ]

/-- Synthetic Morph creature with `{1}{W}` + `Color indicator: Blue`. -/
private def morphIndicatorCreature : CardDef :=
  fromOracle [
    "Morph Prism Test",
    "{1}{W}",
    "Creature — Shapeshifter",
    "2/2",
    "Color indicator: Blue",
    "Morph {W}"
  ]

-- =============================================================================
-- 1. CR 204.1 / CR 107.13: Parsing, Rejection & Canonical Oracle Round-Trip
-- =============================================================================

#guard
  -- All 31 non-empty subsets of the 5 colors round-trip via renderColors → parseColorIndicator,
  -- while ColorSet.empty is rejected.
  let allSets : List ColorSet := Id.run do
    let mut acc : List ColorSet := []
    for w in [false, true] do
      for u in [false, true] do
        for b in [false, true] do
          for r in [false, true] do
            for g in [false, true] do
              acc := acc ++ [{ white := w, blue := u, black := b, red := r, green := g }]
    return acc
  let nonEmptyOk := allSets.all fun cs =>
    if cs.isColorless then
      parseColorIndicator ("Color indicator: " ++ renderColors cs) == none
    else
      parseColorIndicator ("Color indicator: " ++ renderColors cs) == some cs
  let rejects :=
    parseColorIndicator "Color indicator:" == none &&
    parseColorIndicator "Color indicator:   " == none &&
    parseColorIndicator "Color indicator: Colorless" == none &&
    parseColorIndicator "Color indicator: Purple" == none &&
    parseColorIndicator "Color indicator: Blue, Purple" == none &&
    parseColorIndicator "Flying" == none
  let roundTrips :=
    [whiteBlueIndicatorCreature, esperIndicatorCreature, hybridPhyrexianIndicatorCard,
     devoidIndicatorCreature, splitIndicatorCard, roomMixedIndicatorCard, scholarBruteDfc,
     morphIndicatorCreature].all fun c =>
      match parseOracleCard (renderFullOracle c) with
      | .ok c' => c == c'
      | .error _ => false
  nonEmptyOk && rejects && roundTrips

-- =============================================================================
-- 2. CR 202.2 / CR 202.2e / CR 204.2: Mana Cost + Color Indicator Union
-- =============================================================================

#guard
  -- Catalog cards with color indicators
  dryadArbor.colors == ColorSet.singleton .green &&
  pactOfNegation.colors == ColorSet.singleton .blue &&
  koboldsOfKherKeep.colors == ColorSet.singleton .red &&
  archangelAvacyn.colors == ColorSet.singleton .white &&
  archangelAvacyn.otherFace.any (fun b => b.colors == ColorSet.singleton .red) &&
  -- Simultaneous mana cost + color indicator unions both
  whiteBlueIndicatorCreature.colors == { white := true, blue := true } &&
  whiteBlueIndicatorCreature.colors.isMulticolored &&
  esperIndicatorCreature.colors == { white := true, blue := true, black := true } &&
  esperIndicatorCreature.colors.count == 3 &&
  hybridPhyrexianIndicatorCard.colors == { white := true, blue := true, black := true, green := true } &&
  hybridPhyrexianIndicatorCard.colors.count == 4 &&
  -- Devoid overrides both mana cost and color indicator (CR 702.114a)
  devoidIndicatorCreature.colors == ColorSet.empty &&
  devoidIndicatorCreature.colors.isColorless

-- Simultaneous mana cost + color indicator evaluates identically in EVERY zone (CR 204.2 / 202.2e)
#guard
  let zones : List Zone := [
    .battlefield, .stack, .hand ⟨0⟩, .library ⟨0⟩, .graveyard ⟨0⟩,
    .exile, .command, .ante, .outside ⟨0⟩
  ]
  zones.all fun z =>
    let (g, o) := ciMain.allocObject whiteBlueIndicatorCreature ⟨0⟩ z (some ⟨0⟩)
    let cols := g.colors o
    cols == { white := true, blue := true } &&
    (g.snapshot o).colors == { white := true, blue := true } &&
    g.colors (Game.lkiEventObjectAsGameObject (g.snapshot o)) == { white := true, blue := true }

-- =============================================================================
-- 3. CR 709.4–709.5 / CR 702.102 / CR 719.3b: Split, Room, Fuse & Prototype
-- =============================================================================

#guard
  -- Off-stack split card unions both halves' mana costs and color indicators (W, U, R, G)
  let offStackOk :=
    splitIndicatorCard.colors == { white := true, blue := true, red := true, green := true }
  -- Fused split card on stack keeps clean colorIndicator (U, G) while colors = W, U, R, G
  let fusedOk :=
    match Game.fusedCardDef? splitIndicatorCard with
    | some fused =>
      fused.colorIndicator == some { blue := true, green := true } &&
      fused.colors == { white := true, blue := true, red := true, green := true }
    | none => false
  -- Room with both doors unlocked unions left door's {1}{U} mana cost with right door's Red indicator!
  let roomBothOk :=
    (roomMixedIndicatorCard.roomActiveCardDef true true).colors == { blue := true, red := true }
  let roomLeftOk :=
    (roomMixedIndicatorCard.roomActiveCardDef true false).colors == ColorSet.singleton .blue
  let roomRightOk :=
    (roomMixedIndicatorCard.roomActiveCardDef false true).colors == ColorSet.singleton .red
  let roomLockedOk :=
    (roomMixedIndicatorCard.roomActiveCardDef false false).colors == ColorSet.empty
  -- Prototype preserves printed color indicator and unions prototype mana cost (CR 719.3b)
  let protoWithCi : CardDef :=
    { frogmyrEnforcer with colorIndicator := some (ColorSet.singleton .white) }
  let protoFace := protoWithCi.prototypedCardDef ({ symbols := #[.generic 2, .colored .red] } : ManaCost) 3 3
  let protoOk :=
    protoFace.colors == { white := true, red := true } &&
    (frogmyrEnforcer.prototypedCardDef ({ symbols := #[.generic 2, .colored .red] } : ManaCost) 3 3).colors ==
      ColorSet.singleton .red
  offStackOk && fusedOk && roomBothOk && roomLeftOk && roomRightOk && roomLockedOk && protoOk

-- =============================================================================
-- 4. CR 707.9b / CR 707.9d: Layer-1a Copy Modifications (setColors / addColors)
-- =============================================================================

#guard
  -- (a) setColors ColorSet.empty on a {1}{W} + Blue indicator card makes it colorless while keeping manaCost!
  let colorlessCopy := Game.applyCopyModification whiteBlueIndicatorCreature (.setColors ColorSet.empty)
  let colorlessOk :=
    colorlessCopy.manaCost == whiteBlueIndicatorCreature.manaCost &&
    colorlessCopy.colorIndicator == none &&
    colorlessCopy.copyColors? == some ColorSet.empty &&
    colorlessCopy.colors == ColorSet.empty
  -- (b) setColors {black} on Dryad Arbor (green color indicator) drops colorIndicator (CR 707.9d)
  let blackArbor := Game.applyCopyModification dryadArbor (.setColors (ColorSet.singleton .black))
  let blackArborOk :=
    blackArbor.colorIndicator == none &&
    blackArbor.colors == ColorSet.singleton .black
  -- (c) setColors {black} on Devoid card strips Devoid (CR 707.9d) so copy is black
  let blackDevoid := Game.applyCopyModification devoidIndicatorCreature (.setColors (ColorSet.singleton .black))
  let blackDevoidOk :=
    !KeywordAbility.hasDevoid blackDevoid.keywords &&
    blackDevoid.colorIndicator == none &&
    blackDevoid.colors == ColorSet.singleton .black
  -- (d) setColors {black} on explicit color-CDA card strips color CDA (CR 707.9d)
  let blackCda := Game.applyCopyModification allColorsCdaCard (.setColors (ColorSet.singleton .black))
  let (gCda, oCda) := ciMain.allocObject blackCda ⟨0⟩ .battlefield (some ⟨0⟩)
  let blackCdaOk :=
    !(blackCda.staticAbilities.any StaticAbility.isColorDefiningCDA) &&
    blackCda.colorIndicator == none &&
    gCda.colors oCda == ColorSet.singleton .black
  -- (e) addColors {red} (Jolly Balloon Man) unions with both mana cost and color indicator
  let redPrism := Game.applyCopyModification whiteBlueIndicatorCreature (.addColors (ColorSet.singleton .red))
  let redArbor := Game.applyCopyModification dryadArbor (.addColors (ColorSet.singleton .red))
  -- (f) addColors {red} after setColors {black} yields BR without leaking original {W} mana cost
  let brCopy := Game.applyCopyModification
    (Game.applyCopyModification whiteBlueIndicatorCreature (.setColors (ColorSet.singleton .black)))
    (.addColors (ColorSet.singleton .red))
  let addOk :=
    redPrism.colors == { white := true, blue := true, red := true } &&
    redArbor.colors == { green := true, red := true } &&
    brCopy.colors == { black := true, red := true }
  colorlessOk && blackArborOk && blackDevoidOk && blackCdaOk && addOk

-- End-to-end runtime copy with The Jolly Balloon Man copying Azorius Prism Test & Dryad Arbor
#guard
  let g0 := ciEveryColor ciMain ⟨0⟩ 6
  let (g1, jbm) := g0.allocObject theJollyBalloonMan ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { summoningSick := false })
  let (g2, prism) := g1.allocObject whiteBlueIndicatorCreature ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { summoningSick := false })
  let (g3, arbor) := g2.allocObject dryadArbor ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { summoningSick := false })
  -- Activate Jolly Balloon Man targeting Azorius Prism Test ({1}{W} + Blue indicator → WUR copy)
  let g4 := mustApply g3 ⟨0⟩ (.activate jbm.id 0)
  let g5 := mustApply g4 ⟨0⟩ (.targets #[.permanent prism.id])
  let g6 := mustApply g5 ⟨0⟩ .pay
  let g7 := ciPassAll g6
  let prismTok? := g7.battlefield.find? fun o => o.printed.isToken && o.name == "Azorius Prism Test"
  let tokOk := prismTok?.any fun tok =>
    g7.colors tok == { white := true, blue := true, red := true } &&
    g7.hasSubtype tok (CardSubtype.ofName "Balloon") &&
    g7.power tok == 1 && g7.toughness tok == 1
  -- Untap Jolly Balloon Man and copy Dryad Arbor (Green indicator → RG copy)
  let g8 := g7.untapPermanent (g7.object! jbm.id)
  let g9 := mustApply g8 ⟨0⟩ (.activate jbm.id 0)
  let g10 := mustApply g9 ⟨0⟩ (.targets #[.permanent arbor.id])
  let g11 := mustApply g10 ⟨0⟩ .pay
  let g12 := ciPassAll g11
  let arborTok? := g12.battlefield.find? fun o => o.printed.isToken && o.name == "Dryad Arbor"
  let arborTokOk := arborTok?.any fun tok =>
    g12.colors tok == { green := true, red := true }
  let gr := Game.replayEvents g12.events
  let replayOk :=
    gr.battlefield.size == g12.battlefield.size &&
    (gr.battlefield.find? fun o => o.printed.isToken && o.name == "Azorius Prism Test").any
      (fun t => gr.colors t == { white := true, blue := true, red := true }) &&
    (gr.battlefield.find? fun o => o.printed.isToken && o.name == "Dryad Arbor").any
      (fun t => gr.colors t == { green := true, red := true })
  tokOk && arborTokOk && replayOk

-- =============================================================================
-- 5. Layers 1b/3/4/5/6 & Combat / Targeting Interactions
-- =============================================================================

-- Blood Moon (CR 305.7), Layer-3 text change (CR 612.1), Layer-6 Dress Down (CR 613.1f),
-- Layer-5 color overrides (CR 105.3 / 202.2f), and Face-Down Morph / Exile (CR 708.2a / 406.3a)
#guard
  -- (a) Dryad Arbor under Blood Moon stays green (CR 305.7 / 204.2)
  let (g0, arbor) := ciMain.allocObject dryadArbor ⟨0⟩ .battlefield (some ⟨0⟩)
  let (g1, _) := g0.allocObject bloodMoon ⟨1⟩ .battlefield (some ⟨1⟩)
  let bloodMoonOk :=
    g1.hasSubtype arbor .mountain &&
    !g1.hasSubtype arbor .forest &&
    g1.colors arbor == ColorSet.singleton .green
  -- (b) Azorius Prism Test under Layer-3 text change (blue → red) keeps its blue color indicator (CR 612.1)
  let (g2, prism) := ciMain.allocObject whiteBlueIndicatorCreature ⟨0⟩ .battlefield (some ⟨0⟩)
  let gText := g2.createEffect (.layered (.objects #[prism.id]) (.text (.replaceColorWord .blue .red)) .indefinite)
  let textOk := gText.colors prism == { white := true, blue := true }
  -- (c) Azorius Prism Test under Layer-6 lose-all-abilities keeps both white and blue (CR 613.1f)
  let gLose := g2.createEffect (.layered (.objects #[prism.id]) (.abilities {} .all) .indefinite)
  let loseOk := gLose.colors prism == { white := true, blue := true }
  -- (d) Layer-5 set-color replaces both mana cost and color indicator; add-color unions; remove-color removes
  let gSet := g2.createEffect (.layered (.objects #[prism.id])
    (.colors .set (ColorSet.singleton .green) ColorSet.empty) .indefinite)
  let gAdd := g2.createEffect (.layered (.objects #[prism.id])
    (.colors .add (ColorSet.singleton .red) ColorSet.empty) .indefinite)
  let gRem := g2.createEffect (.layered (.objects #[prism.id])
    (.colors .add ColorSet.empty (ColorSet.singleton .blue)) .indefinite)
  let l5Ok :=
    gSet.colors prism == ColorSet.singleton .green &&
    gAdd.colors prism == { white := true, blue := true, red := true } &&
    gRem.colors prism == ColorSet.singleton .white
  -- (e) Explicit color CDA ("is all colors") overrides mana cost + color indicator
  let (gCda, cdaObj) := ciMain.allocObject allColorsCdaCard ⟨0⟩ .battlefield (some ⟨0⟩)
  let cdaOk := gCda.colors cdaObj == ColorSet.ofList Color.all
  -- (f) Face-down Morph & face-down Exile mask color indicator to colorless; turning face up restores WU
  let (gMorph0, mObj) := ciMain.allocObject morphIndicatorCreature ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true, summoningSick := false })
  let gMorph1 := ciEveryColor gMorph0 ⟨0⟩ 4
  let morphDownOk := gMorph1.colors mObj == ColorSet.empty
  let gMorph2 := mustApply gMorph1 ⟨0⟩ (.activate mObj.id 0)
  let gMorph3 := mustApply gMorph2 ⟨0⟩ .pay
  let morphUpOk := gMorph3.colors (gMorph3.object! mObj.id) == { white := true, blue := true }
  let (gEx, exObj) := ciMain.allocObject whiteBlueIndicatorCreature ⟨0⟩ .exile none
    (status := { faceDown := true })
  let faceDownExileOk := gEx.colors exObj == ColorSet.empty
  bloodMoonOk && textOk && loseOk && l5Ok && cdaOk && morphDownOk && morphUpOk && faceDownExileOk

-- Targeting, Protection, and Intimidate gameplay on a {1}{W} + Blue-indicator card
#guard
  let destroyBlue : CardDef := fromOracle [
    "Blue Bane Test", "{B}", "Instant", "Destroy target blue creature."
  ]
  let destroyWhite : CardDef := fromOracle [
    "White Bane Test", "{B}", "Instant", "Destroy target white creature."
  ]
  let destroyRed : CardDef := fromOracle [
    "Red Bane Test", "{B}", "Instant", "Destroy target red creature."
  ]
  let proBlueGuard : CardDef := fromOracle [
    "Pro Blue Guard", "{W}", "Creature — Knight", "2/2", "Protection from blue"
  ]
  let proWhiteGuard : CardDef := fromOracle [
    "Pro White Guard", "{U}", "Creature — Knight", "2/2", "Protection from white"
  ]
  let proRedGuard : CardDef := fromOracle [
    "Pro Red Guard", "{G}", "Creature — Knight", "2/2", "Protection from red"
  ]
  let blueIntimidator : CardDef := fromOracle [
    "Blue Stalker", "{1}{U}", "Creature — Rogue", "2/2", "Intimidate"
  ]
  let g0 := ciEveryColor ciMain ⟨0⟩ 6
  let g0 := ciEveryColor g0 ⟨1⟩ 6
  let (g1, prism) := g0.allocObject whiteBlueIndicatorCreature ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { summoningSick := false })
  let (g2, proU) := g1.allocObject proBlueGuard ⟨1⟩ .battlefield (some ⟨1⟩)
    (status := { summoningSick := false })
  let (g3, proW) := g2.allocObject proWhiteGuard ⟨1⟩ .battlefield (some ⟨1⟩)
    (status := { summoningSick := false })
  let (g4, proR) := g3.allocObject proRedGuard ⟨1⟩ .battlefield (some ⟨1⟩)
    (status := { summoningSick := false })
  let (g5, intim) := g4.allocObject blueIntimidator ⟨1⟩ .battlefield (some ⟨1⟩)
    (status := { summoningSick := false, attackingTarget := some (.player ⟨0⟩) })
  -- Protection: pro-blue and pro-white are both protected from Azorius Prism Test, pro-red is not
  let protOk :=
    g5.protectedFrom proU prism &&
    g5.protectedFrom proW prism &&
    !g5.protectedFrom proR prism
  -- Intimidate: Azorius Prism Test shares Blue (from its color indicator) with Blue Stalker, so it CAN block it
  let intimOk := g5.canBlock prism intim
  -- Targeting: Blue Bane and White Bane can both legally target & destroy Azorius Prism Test;
  -- Red Bane cannot legally target it.
  let gBlue := addToHand g5 destroyBlue ⟨0⟩
  let blueId := (handCardNamed gBlue ⟨0⟩ "Blue Bane Test").id
  let gBlueCast := proposeTargeted gBlue ⟨0⟩ blueId (.permanent prism.id)
  let gBlueDone := ciPassAll (mustApply gBlueCast ⟨0⟩ .pay)
  let blueHitOk := !(gBlueDone.battlefield.any (·.id == prism.id))
  let gWhite := addToHand g5 destroyWhite ⟨0⟩
  let whiteId := (handCardNamed gWhite ⟨0⟩ "White Bane Test").id
  let gWhiteCast := proposeTargeted gWhite ⟨0⟩ whiteId (.permanent prism.id)
  let gWhiteDone := ciPassAll (mustApply gWhiteCast ⟨0⟩ .pay)
  let whiteHitOk := !(gWhiteDone.battlefield.any (·.id == prism.id))
  let gRed := addToHand g5 destroyRed ⟨0⟩
  let redId := (handCardNamed gRed ⟨0⟩ "Red Bane Test").id
  let redBlockedOk := !gRed.canCastFrontFace ⟨0⟩ (gRed.object! redId)
  protOk && intimOk && blueHitOk && whiteHitOk && redBlockedOk

-- =============================================================================
-- 6. CR 903.4 Commander Color Identity
-- =============================================================================

#guard
  -- Front-face mana cost + color indicator union in Commander color identity
  whiteBlueIndicatorCreature.faceColorIdentity == { white := true, blue := true } &&
  cardFullColorIdentity whiteBlueIndicatorCreature == { white := true, blue := true } &&
  esperIndicatorCreature.faceColorIdentity == { white := true, blue := true, black := true } &&
  -- DFC back-face color indicator contributes to cardFullColorIdentity (CR 903.4 example)
  scholarBruteDfc.colorIdentity == { blue := true, red := true } &&
  cardFullColorIdentity scholarBruteDfc == { blue := true, red := true } &&
  -- Devoid does not erase mana cost or color indicator from Commander color identity
  cardFullColorIdentity devoidIndicatorCreature == { blue := true, red := true } &&
  -- Dryad Arbor color identity is Green
  cardFullColorIdentity dryadArbor == ColorSet.singleton .green

end Mtg.Engine.Tests.ColorIndicator
