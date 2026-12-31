import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Forecast (CR 702.57)

End-to-end runtime gameplay, Oracle parser, canonical `ToOracle` round-trip,
Layer-3 `HasTextChange`, hand-only activation (CR 702.57a), owner's upkeep &
once-each-turn enforcement (CR 702.57b), persistent reveal in hand until the
card leaves hand or a non-upkeep step or phase begins (CR 702.57b), consecutive
upkeep steps (*Paradox Haze* & *Obeka, Splitter of Seconds*), skipped draw step,
ending the turn (CR 725.1), mid-stack leave-hand independence (CR 113.7a),
countered forecast persistence (*Stifle*), CR 400.7 bounce-and-reforecast,
CR 602.2 / 734.1 proposal reversal rollback, CR 701.20c *Telepathy*
coexistence & departure, forecast mana abilities (CR 605.3), *Pithing Needle* /
*Silence* / *Split Second* / *Training Grounds* interactions, 3-player FFA &
CR 800.4a departure, Two-Headed Giant shared upkeep & per-head hand isolation
(CR 805.4a / 810.5), CR 724 controlling another player's turn, `Agent.choose`,
and `Game.replayEvents` determinism tests covering **CR 702.57a–b**:

> **702.57a** A forecast ability is an activated ability that can be activated
> only from a player's hand. It's written "Forecast — [Activated ability]."
>
> **702.57b** A forecast ability may be activated only during the upkeep step
> of the card's owner and only once each turn. The controller of the forecast
> ability reveals the card with that ability from their hand as the ability is
> activated. That player plays with that card revealed in their hand until it
> leaves the player's hand or until a step or phase that isn't an upkeep step
> begins, whichever comes first.
-/

namespace Mtg.Engine.Tests.Forecast

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fcPassAll (g : Game) : Game := Id.run do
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

private def fcIsErr (r : Except String Game) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

private def fcReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def fcRoundTripOk (lines : List String) : Bool :=
  let srcText := String.intercalate "\n" lines
  match parseOracleCard srcText with
  | .error _ => false
  | .ok card =>
    card.modellingError?.isNone &&
    match parseOracleCard (renderFullOracle card) with
    | .error _ => false
    | .ok reparsed => card == reparsed

private def fcTurn3Upkeep : Game :=
  let gUp := skipTo (skipTo (skipTo miniAfterDraw .end 40) .precombatMain 40) .upkeep 80
  emptyHand (emptyHand gUp ⟨0⟩) ⟨1⟩

private def fcTurn1Upkeep : Game :=
  let g0 := miniStart #[
    ("Chandra", none, Array.replicate 10 mountain, Array.replicate 3 mountain),
    ("Nissa", none, Array.replicate 10 forest, Array.replicate 3 forest)
  ]
  emptyHand (emptyHand g0 ⟨0⟩) ⟨1⟩

private def fcTwoHeadedUpkeep : Game :=
  let g0 := miniStart #[
    ("Chandra", some ⟨1⟩, Array.replicate 10 mountain, Array.replicate 3 mountain),
    ("Nissa", some ⟨0⟩, Array.replicate 10 forest, Array.replicate 3 forest),
    ("Liliana", some ⟨3⟩, Array.replicate 10 swamp, Array.replicate 3 swamp),
    ("Jace", some ⟨2⟩, Array.replicate 10 island, Array.replicate 3 island)
  ]
  emptyHand (emptyHand (emptyHand (emptyHand g0 ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def fcThreePlayerUpkeep : Game :=
  let g0 := miniStart #[
    ("Alice", none, Array.replicate 10 mountain, Array.replicate 3 mountain),
    ("Bob", none, Array.replicate 10 forest, Array.replicate 3 forest),
    ("Charlie", none, Array.replicate 10 island, Array.replicate 3 island)
  ]
  emptyHand (emptyHand (emptyHand g0 ⟨0⟩) ⟨1⟩) ⟨2⟩

private def fcAzoriusKnight : CardDef :=
  fromOracle [
    "Azorius Knight FC",
    "{W}{U}",
    "Creature — Human Knight",
    "2/2"
  ]

private def fcPrideOfTheClouds : CardDef :=
  fromOracle [
    "Pride of the Clouds",
    "{W}{U}",
    "Creature — Elemental Cat",
    "1/1",
    "Flying",
    "This creature gets +1/+1 for each other creature on the battlefield with flying.",
    "Forecast — {2}{W}{U}, Reveal this creature from your hand: Create a 1/1 white and blue Bird creature token with flying. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcSpiritEnDal : CardDef :=
  fromOracle [
    "Spirit en-Dal",
    "{2}{W}",
    "Creature — Spirit",
    "2/1",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Forecast — {1}{W}, Reveal this creature from your hand: Target creature gains shadow until end of turn. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcSteelingStance : CardDef :=
  fromOracle [
    "Steeling Stance",
    "{1}{W}{W}",
    "Instant",
    "Creatures you control get +1/+1 until end of turn.",
    "Forecast — {W}, Reveal this card from your hand: Target creature gets +1/+1 until end of turn. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcPlumesOfPeace : CardDef :=
  fromOracle [
    "Plumes of Peace",
    "{1}{W}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature doesn't untap during its controller's untap step.",
    "Forecast — {W}{U}, Reveal this card from your hand: Tap target creature. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcSkyscribing : CardDef :=
  fromOracle [
    "Skyscribing",
    "{X}{U}{U}",
    "Sorcery",
    "Each player draws X cards.",
    "Forecast — {2}{U}, Reveal this card from your hand: Each player draws a card. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcWritOfPassage : CardDef :=
  fromOracle [
    "Writ of Passage",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature attacks, if its power is 2 or less, it can't be blocked this turn.",
    "Forecast — {1}{U}, Reveal this card from your hand: Target creature with power 2 or less can't be blocked this turn. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcProclamationOfRebirth : CardDef :=
  fromOracle [
    "Proclamation of Rebirth",
    "{2}{W}",
    "Sorcery",
    "Return up to three target creature cards with mana value 1 or less from your graveyard to the battlefield.",
    "Forecast — {5}{W}, Reveal this card from your hand: Return target creature card with mana value 1 or less from your graveyard to the battlefield. (Activate only during your upkeep and only once each turn.)"
  ]

private def fcExtraCondForecast : CardDef :=
  fromOracle [
    "Conditional Forecast FC",
    "{2}{W}",
    "Creature — Human Wizard",
    "2/2",
    "Forecast — {W}, Reveal this card from your hand: Draw a card. Activate only if you control a Plains."
  ]

private def fcManaForecastCard : CardDef :=
  fromOracle [
    "Mana Forecast FC",
    "{2}{U}",
    "Creature — Bird Wizard",
    "1/2",
    "Forecast — {1}, Reveal this card from your hand: Add {W}{U}. (Activate only during your upkeep and only once each turn.)"
  ]

/-- Programmatically constructed Forecast ability omitting `activeZones`, `turnLimit?`,
`condition?`, and `.revealSelf` to verify runtime CR 702.57a–b enforcement directly on
`ActivationMechanicTag.forecast`. -/
private def fcBareProgrammaticCard : CardDef :=
  { name := "Bare Forecast FC"
    manaCost := ManaCost.ofGeneric 2
    types := #[.creature]
    subtypes := #[.bird]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    activatedAbilities := #[{
      cost := CostSpec.ofMana (ManaCost.ofColor .white)
      effect := { body := .player (.drawCards .you (.const 1)) }
      timing := .instant
      activeZones := #[]
      turnLimit? := none
      condition? := none
      tag? := some .forecast
    }] }

private def fcTelepathyCard : CardDef :=
  fromOracle [
    "Telepathy FC",
    "{U}",
    "Enchantment",
    "Your opponents play with their hands revealed."
  ]

private def fcSilenceCard : CardDef :=
  fromOracle [
    "Silence FC",
    "{W}",
    "Instant",
    "Your opponents can't cast spells this turn."
  ]

private def fcStifleCard : CardDef :=
  fromOracle [
    "Stifle FC",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]

private def fcSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Shock FC",
    "{1}{R}",
    "Instant",
    "Split second",
    "This spell deals 2 damage to any target."
  ]

private def fcTrainingGroundsCard : CardDef :=
  fromOracle [
    "Training Grounds FC",
    "{U}",
    "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def fcEndTurnCard : CardDef :=
  fromOracle [
    "Sundial FC",
    "{2}",
    "Artifact",
    "{1}, {T}: End the turn. Activate only during your turn."
  ]

private def fcBounceCard : CardDef :=
  fromOracle [
    "Unsummon FC",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def fcDiscardInstant : CardDef :=
  fromOracle [
    "Quick Discard FC",
    "{B}",
    "Instant",
    "Target player discards a card."
  ]

private def fcNaturalizeInstant : CardDef :=
  fromOracle [
    "Disenchant FC",
    "{1}{W}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def fcHasRevealedEvent (g : Game) (p : PlayerId) (oid : ObjectId) (sinceIdx : Nat := 0) : Bool :=
  (g.events.extract sinceIdx g.events.size).any fun ev =>
    match ev.change with
    | .rules (.player (.revealed q ids)) => q == p && ids.contains oid
    | _ => false

/-! ### 1. Oracle Parser, AST, Canonical `ToOracle` Round-Trip & Layer-3 `HasTextChange` -/

#guard
  let cards : List (List String) := [
    [
      "Sky Hussar", "{3}{W}{U}", "Creature — Human Knight", "4/3",
      "Flying",
      "When this creature enters, untap all creatures you control.",
      "Forecast — Tap two untapped white and/or blue creatures you control, Reveal this card from your hand: Draw a card. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Sky Hussar No Reminder", "{3}{W}{U}", "Creature — Human Knight", "4/3",
      "Forecast — Tap two untapped white and/or blue creatures you control, Reveal this card from your hand: Draw a card."
    ],
    [
      "Pride of the Clouds", "{W}{U}", "Creature — Elemental Cat", "1/1",
      "Flying",
      "This creature gets +1/+1 for each other creature on the battlefield with flying.",
      "Forecast — {2}{W}{U}, Reveal this creature from your hand: Create a 1/1 white and blue Bird creature token with flying. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Spirit en-Dal", "{2}{W}", "Creature — Spirit", "2/1",
      "Shadow (This creature can block or be blocked by only creatures with shadow.)",
      "Forecast — {1}{W}, Reveal this creature from your hand: Target creature gains shadow until end of turn. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Paladin of Prahv", "{4}{W}{W}", "Creature — Human Knight", "3/4",
      "Whenever this creature deals damage, you gain that much life.",
      "Forecast — {1}{W}, Reveal this card from your hand: Whenever target creature deals damage this turn, you gain that much life. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Steeling Stance", "{1}{W}{W}", "Instant",
      "Creatures you control get +1/+1 until end of turn.",
      "Forecast — {W}, Reveal this card from your hand: Target creature gets +1/+1 until end of turn. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Plumes of Peace", "{1}{W}{U}", "Enchantment — Aura", "Enchant creature",
      "Enchanted creature doesn't untap during its controller's untap step.",
      "Forecast — {W}{U}, Reveal this card from your hand: Tap target creature. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Skyscribing", "{X}{U}{U}", "Sorcery",
      "Each player draws X cards.",
      "Forecast — {2}{U}, Reveal this card from your hand: Each player draws a card. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Writ of Passage", "{U}", "Enchantment — Aura", "Enchant creature",
      "Whenever enchanted creature attacks, if its power is 2 or less, it can't be blocked this turn.",
      "Forecast — {1}{U}, Reveal this card from your hand: Target creature with power 2 or less can't be blocked this turn. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Proclamation of Rebirth", "{2}{W}", "Sorcery",
      "Return up to three target creature cards with mana value 1 or less from your graveyard to the battlefield.",
      "Forecast — {5}{W}, Reveal this card from your hand: Return target creature card with mana value 1 or less from your graveyard to the battlefield. (Activate only during your upkeep and only once each turn.)"
    ],
    [
      "Conditional Forecast FC", "{2}{W}", "Creature — Human Wizard", "2/2",
      "Forecast — {W}, Reveal this card from your hand: Draw a card. Activate only if you control a Plains."
    ],
    [
      "Mana Forecast FC", "{2}{U}", "Creature — Bird Wizard", "1/2",
      "Forecast — {1}, Reveal this card from your hand: Add {W}{U}. (Activate only during your upkeep and only once each turn.)"
    ]
  ]
  cards.all fcRoundTripOk

#guard
  let ab := skyHussar.activatedAbilities[0]!
  let prideAb := fcPrideOfTheClouds.activatedAbilities[0]!
  let spiritAb := fcSpiritEnDal.activatedAbilities[0]!
  let bareAb := fcBareProgrammaticCard.activatedAbilities[0]!
  -- Official Gatherer self-reveal wordings ("this creature", "this artifact", "this enchantment",
  -- and card-name self-reference) all parse to `CostItem.revealSelf`.
  let selfRevealVariantsOk :=
    [
      ["Reveal Artifact FC", "{2}", "Artifact",
       "Forecast — {1}, Reveal this artifact from your hand: Draw a card."],
      ["Reveal Enchantment FC", "{1}{W}", "Enchantment",
       "Forecast — {W}, Reveal this enchantment from your hand: Draw a card."],
      ["Pride Legacy FC", "{W}{U}", "Creature — Elemental Cat", "1/1",
       "Forecast — {2}{W}{U}, Reveal Pride Legacy FC from your hand: Draw a card."]
    ].all fun ls =>
      match parseOracleCard (String.intercalate "\n" ls) with
      | .ok c =>
        c.modellingError?.isNone &&
        c.activatedAbilities.any (fun a => a.isForecast && a.cost.items.contains .revealSelf) &&
        fcRoundTripOk ls
      | .error _ => false
  -- Runtime activation of Spirit en-Dal (official Gatherer "Reveal this creature from your hand")
  let gSp0 := withWhiteMana
    (addPermanent (addToHand fcTurn3Upkeep fcSpiritEnDal ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let sp := handCardNamed gSp0 ⟨0⟩ "Spirit en-Dal"
  let bear := namedPermanent gSp0 "Grizzly Bears"
  let gSp1 := fcPassAll (mustApply (mustApply (mustApply gSp0 ⟨0⟩ (.activate sp.id 0))
    ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let gSpDraw := skipTo gSp1 .draw 20
  let spiritRuntimeOk :=
    gSp1.isIndividuallyRevealedInHand sp.id &&
    fcHasRevealedEvent gSp1 ⟨0⟩ sp.id gSp0.events.size &&
    gSp1.hasKeyword (namedPermanent gSp1 "Grizzly Bears") (· == Keyword.shadow) &&
    !gSpDraw.isIndividuallyRevealedInHand sp.id &&
    fcReplayOk gSpDraw
  ab.isForecast &&
    ab.isFromHand &&
    ab.activeZones == #[.hand] &&
    ab.turnLimit? == some 1 &&
    ab.cost.items.contains .revealSelf &&
    prideAb.isForecast &&
    prideAb.isFromHand &&
    prideAb.activeZones == #[.hand] &&
    prideAb.turnLimit? == some 1 &&
    prideAb.cost.items.contains .revealSelf &&
    spiritAb.isForecast &&
    spiritAb.isFromHand &&
    spiritAb.activeZones == #[.hand] &&
    spiritAb.turnLimit? == some 1 &&
    spiritAb.cost.items.contains .revealSelf &&
    selfRevealVariantsOk &&
    spiritRuntimeOk &&
    bareAb.isForecast &&
    bareAb.isFromHand &&
    -- Layer-3 HasTextChange preserves `.forecast` tag and `.revealSelf` while transforming colors
    let tc := TextChange.replaceColorWord .white .red
    let abChanged := HasTextChange.applyTextChanges #[tc] ab
    abChanged.isForecast && abChanged.cost.items.contains .revealSelf && abChanged != ab

/-! ### 2. Core CR 702.57a–b Lifecycle: Persistent Reveal, Normal Draw Expiry & Replay -/

#guard
  let g0 :=
    addToHand (addToHand (addPermanent (addPermanent fcTurn3Upkeep
      fcAzoriusKnight ⟨0⟩ ⟨0⟩) fcAzoriusKnight ⟨0⟩ ⟨0⟩) skyHussar ⟨0⟩) grizzlyBears ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Sky Hussar"
  let otherCard := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let knights := (g0.permanentsOf ⟨0⟩).filter (fun o => g0.name o == "Azorius Knight FC")
  let k1 := (knights[0]!).id
  let k2 := (knights[1]!).id
  let evBefore := g0.events.size
  -- Before activation: neither card is revealed
  let preOk := !g0.isIndividuallyRevealedInHand sh.id && !g0.isCardRevealedInHand sh.id &&
    g0.individuallyRevealedHandIds ⟨0⟩ == #[]
  -- At announcement (before choosing tap targets): Sky Hussar is ALREADY revealed (CR 602.2a / 702.57b)
  let gAnn := mustApply g0 ⟨0⟩ (.activate sh.id 0)
  let annOk :=
    fcHasRevealedEvent gAnn ⟨0⟩ sh.id evBefore &&
    gAnn.isIndividuallyRevealedInHand sh.id &&
    gAnn.isCardRevealedInHand sh.id &&
    !gAnn.isIndividuallyRevealedInHand otherCard.id &&
    gAnn.individuallyRevealedHandIds ⟨0⟩ == #[sh.id]
  -- Finish paying tap cost & resolve Forecast during upkeep: Sky Hussar STAYS revealed in hand
  let gPaid := mustApply gAnn ⟨0⟩ (.choosePermanents #[k1, k2])
  let gRes := fcPassAll gPaid
  let resOk :=
    gRes.step == .upkeep &&
    (gRes.player ⟨0⟩).hand.size == 3 &&
    gRes.isIndividuallyRevealedInHand sh.id &&
    gRes.isCardRevealedInHand sh.id &&
    !gRes.isIndividuallyRevealedInHand otherCard.id &&
    gRes.individuallyRevealedHandIds ⟨0⟩ == #[sh.id] &&
    -- Still a hidden zone per CR 400.2
    (gRes.findObject? sh.id).any (fun o => o.zone == .hand ⟨0⟩ && o.zone.isHidden)
  -- Advance from upkeep to draw step: reveal EXPIRES immediately (CR 702.57b)
  let gDraw := skipTo gRes .draw 20
  let drawOk :=
    gDraw.step == .draw &&
    !gDraw.isIndividuallyRevealedInHand sh.id &&
    !gDraw.isCardRevealedInHand sh.id &&
    gDraw.individuallyRevealedHandIds ⟨0⟩ == #[] &&
    (gDraw.handObjects ⟨0⟩).any (·.id == sh.id)
  -- Cannot activate during draw step or precombat main
  let gMain := skipTo gDraw .precombatMain 20
  let nonUpkeepRejected :=
    fcIsErr (gDraw.apply ⟨0⟩ (.activate sh.id 0)) &&
    fcIsErr (gMain.apply ⟨0⟩ (.activate sh.id 0))
  -- Advance to owner's next turn upkeep: CAN activate Forecast again (CR 702.57b)
  let gNextUp := skipTo (skipTo (skipTo gMain .end 40) .precombatMain 40) .upkeep 80
  let shNext := handCardNamed gNextUp ⟨0⟩ "Sky Hussar"
  let gNextAct := mustApply gNextUp ⟨0⟩ (.activate shNext.id 0)
  let nextTurnOk :=
    gNextUp.step == .upkeep &&
    gNextUp.activePlayer == ⟨0⟩ &&
    gNextAct.isIndividuallyRevealedInHand shNext.id
  preOk && annOk && resOk && drawOk && nonUpkeepRejected && nextTurnOk &&
    fcReplayOk gAnn && fcReplayOk gRes && fcReplayOk gDraw && fcReplayOk gNextAct

/-! ### 3. Skipped Draw Step Expiry (CR 103.8a: Upkeep -> Precombat Main) -/

#guard
  let g0 := withWhiteMana (withBlueMana (addToHand fcTurn1Upkeep fcPrideOfTheClouds ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let pride := handCardNamed g0 ⟨0⟩ "Pride of the Clouds"
  let gRes := fcPassAll (mustApply (mustApply g0 ⟨0⟩ (.activate pride.id 0)) ⟨0⟩ .pay)
  let inUpkeepOk :=
    gRes.step == .upkeep &&
    onBattlefield gRes "Bird" &&
    gRes.isIndividuallyRevealedInHand pride.id
  -- Turn 1 skips draw step directly into precombatMain -> reveal MUST expire!
  let gMain := skipTo gRes .precombatMain 20
  let inMainOk :=
    gMain.step == .precombatMain &&
    !gMain.isIndividuallyRevealedInHand pride.id &&
    gMain.individuallyRevealedHandIds ⟨0⟩ == #[]
  inUpkeepOk && inMainOk && fcReplayOk gRes && fcReplayOk gMain

/-! ### 4. Consecutive Upkeep Steps (*Paradox Haze* & *Obeka*): Stays Revealed, Once/Turn Still Enforced -/

#guard
  -- Case A: Paradox Haze (`pendingExtraSteps` = #[.upkeep]) within same beginning phase
  let g0 := withWhiteMana (withBlueMana (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 6
  let pride := handCardNamed g0 ⟨0⟩ "Pride of the Clouds"
  let gExtra := g0.record (GameEvent.extraStepAdded g0.turnNumber .upkeep .afterCurrent (cause := .gameRule .staticAbility))
  let gRes1 := fcPassAll (mustApply (mustApply gExtra ⟨0⟩ (.activate pride.id 0)) ⟨0⟩ .pay)
  -- Pass through upkeep #1 into upkeep #2
  let gUp2 := mustApply (mustApply gRes1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let up2Ok :=
    gUp2.step == .upkeep &&
    gUp2.turnNumber == gRes1.turnNumber &&
    -- Still revealed in hand during consecutive upkeep #2 (no non-upkeep step began!)
    gUp2.isIndividuallyRevealedInHand pride.id &&
    -- Still CANNOT activate a second time this turn (once each turn, NOT once per upkeep!)
    fcIsErr (gUp2.apply ⟨0⟩ (.activate pride.id 0))
  -- Advance from upkeep #2 into draw step -> now expires!
  let gDraw := skipTo gUp2 .draw 20
  let drawCleared := gDraw.step == .draw && !gDraw.isIndividuallyRevealedInHand pride.id
  -- Case B: Obeka-style consecutive upkeep-only beginning phases (`pendingAfterPhaseStack`)
  let gOb0 := (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩)
    |>.record (GameEvent.extraStepAdded fcTurn3Upkeep.turnNumber .upkeep .afterCurrentPhase (cause := .gameRule .staticAbility))
    |>.record (GameEvent.extraStepAdded fcTurn3Upkeep.turnNumber .upkeep .afterCurrentPhase (cause := .gameRule .staticAbility))
  -- Advance into Obeka's upkeep #1 (after combat), then add mana during upkeep #1
  let gObUp1 := withWhiteMana (withBlueMana (skipTo (skipTo gOb0 .endOfCombat 40) .upkeep 40) ⟨0⟩ 4) ⟨0⟩ 6
  let prideOb := handCardNamed gObUp1 ⟨0⟩ "Pride of the Clouds"
  let gObRes1 := fcPassAll (mustApply (mustApply gObUp1 ⟨0⟩ (.activate prideOb.id 0)) ⟨0⟩ .pay)
  let gObUp2 := mustApply (mustApply gObRes1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let obUp2Ok :=
    gObUp2.step == .upkeep &&
    gObUp2.isIndividuallyRevealedInHand prideOb.id &&
    fcIsErr (gObUp2.apply ⟨0⟩ (.activate prideOb.id 0))
  let gObPost := skipTo gObUp2 .postcombatMain 20
  let obPostCleared := gObPost.step == .postcombatMain && !gObPost.isIndividuallyRevealedInHand prideOb.id
  up2Ok && drawCleared && obUp2Ok && obPostCleared && fcReplayOk gDraw && fcReplayOk gObPost

/-! ### 5. End the Turn During Upkeep (CR 725.1 *Sundial of the Infinite*) Expires Reveal -/

#guard
  let g0 :=
    withWhiteMana (withBlueMana
      (addPermanent (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcEndTurnCard ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 3) ⟨0⟩ 5
  let pride := handCardNamed g0 ⟨0⟩ "Pride of the Clouds"
  let gRes := fcPassAll (mustApply (mustApply g0 ⟨0⟩ (.activate pride.id 0)) ⟨0⟩ .pay)
  let sundial := namedPermanent gRes "Sundial FC"
  let gEnd := fcPassAll (mustApply (mustApply gRes ⟨0⟩ (.activate sundial.id 0)) ⟨0⟩ .pay)
  gRes.isIndividuallyRevealedInHand pride.id &&
    !gEnd.isIndividuallyRevealedInHand pride.id &&
    gEnd.individuallyRevealedHandIds ⟨0⟩ == #[] &&
    fcReplayOk gEnd

/-! ### 6. Card Leaves Hand (Cast / Discard / Return-to-Hand CR 400.7) & Mid-Stack CR 113.7a -/

#guard
  -- Two cards forecasted in same upkeep; casting instant Steeling Stance ends ONLY its own reveal
  let g0 :=
    withWhiteMana (withBlueMana
      (addPermanent (addToHand (addToHand fcTurn3Upkeep fcSteelingStance ⟨0⟩) fcPrideOfTheClouds ⟨0⟩)
        grizzlyBears ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 3) ⟨0⟩ 8
  let stance := handCardNamed g0 ⟨0⟩ "Steeling Stance"
  let pride := handCardNamed g0 ⟨0⟩ "Pride of the Clouds"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := fcPassAll (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate stance.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g2 := fcPassAll (mustApply (mustApply g1 ⟨0⟩ (.activate pride.id 0)) ⟨0⟩ .pay)
  let bothRev :=
    g2.isIndividuallyRevealedInHand stance.id &&
    g2.isIndividuallyRevealedInHand pride.id &&
    (g2.individuallyRevealedHandIds ⟨0⟩).size == 2
  -- Cast Steeling Stance at instant speed during upkeep -> leaves hand -> no longer revealed,
  -- while Pride of the Clouds stays revealed!
  let gCast := fcPassAll (mustApply (mustApply g2 ⟨0⟩ (.cast stance.id)) ⟨0⟩ .pay)
  let afterCastOk :=
    !gCast.isIndividuallyRevealedInHand stance.id &&
    gCast.isIndividuallyRevealedInHand pride.id &&
    gCast.individuallyRevealedHandIds ⟨0⟩ == #[pride.id] &&
    gCast.power (namedPermanent gCast "Grizzly Bears") == 4
  -- Discard Pride of the Clouds while its Forecast ability is on the stack (CR 113.7a):
  -- ability STILL resolves to create the Bird, while Pride is no longer revealed in hand!
  let gMid0 :=
    withBlackMana (withWhiteMana (withBlueMana
      (addToHand (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcDiscardInstant ⟨0⟩)
      ⟨0⟩ 2) ⟨0⟩ 4) ⟨0⟩ 2
  let pMid := handCardNamed gMid0 ⟨0⟩ "Pride of the Clouds"
  let discSpell := handCardNamed gMid0 ⟨0⟩ "Quick Discard FC"
  let gOnStack := mustApply (mustApply gMid0 ⟨0⟩ (.activate pMid.id 0)) ⟨0⟩ .pay
  let gDiscWait := fcPassAll (mustApply (proposeTargeted gOnStack ⟨0⟩ discSpell.id (.player ⟨0⟩)) ⟨0⟩ .pay)
  let gDisc := fcPassAll (mustApply gDiscWait ⟨0⟩ (.discard pMid.id))
  let midStackOk :=
    !gDisc.isIndividuallyRevealedInHand pMid.id &&
    onBattlefield gDisc "Bird" &&
    (gDisc.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && gDisc.name o == "Pride of the Clouds"))
  -- CR 400.7: Forecasted card leaves hand (cast w/ Flash or put onto bf & bounced back to hand)
  -- in the SAME upkeep -> new ObjectId is NOT revealed AND can be forecasted again!
  let gBounce0 :=
    withWhiteMana (withBlueMana
      (addToHand (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcBounceCard ⟨0⟩)
      ⟨0⟩ 4) ⟨0⟩ 6
  let pB := handCardNamed gBounce0 ⟨0⟩ "Pride of the Clouds"
  let gB1 := fcPassAll (mustApply (mustApply gBounce0 ⟨0⟩ (.activate pB.id 0)) ⟨0⟩ .pay)
  -- Move Pride from hand to battlefield, then bounce it back to hand in the same upkeep
  let (gB2, bfId) := gB1.move pB.id .battlefield (some ⟨0⟩)
  let bounceSpell := handCardNamed gB2 ⟨0⟩ "Unsummon FC"
  let gB3 := fcPassAll (mustApply (proposeTargeted gB2 ⟨0⟩ bounceSpell.id (.permanent bfId)) ⟨0⟩ .pay)
  let pBNew := handCardNamed gB3 ⟨0⟩ "Pride of the Clouds"
  let gB4 := fcPassAll (mustApply (mustApply gB3 ⟨0⟩ (.activate pBNew.id 0)) ⟨0⟩ .pay)
  let bounceOk :=
    pBNew.id != pB.id &&
    !gB3.isIndividuallyRevealedInHand pBNew.id &&
    gB4.isIndividuallyRevealedInHand pBNew.id &&
    (gB4.battlefield.filter (fun o => gB4.name o == "Bird")).size == 2
  bothRev && afterCastOk && midStackOk && bounceOk && fcReplayOk gCast && fcReplayOk gDisc && fcReplayOk gB4

/-! ### 7. Two Copies, Countered Forecast (*Stifle*), & Proposal Reversal (CR 734.1) -/

#guard
  -- Two distinct copies of Pride of the Clouds in hand: BOTH can be forecasted once each
  let gDup0 := withWhiteMana (withBlueMana
    (addToHand (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcPrideOfTheClouds ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 8
  let prides := (gDup0.handObjects ⟨0⟩).filter (fun o => gDup0.name o == "Pride of the Clouds")
  let pA := (prides[0]!).id
  let pB := (prides[1]!).id
  let gDup1 := fcPassAll (mustApply (mustApply gDup0 ⟨0⟩ (.activate pA 0)) ⟨0⟩ .pay)
  let gDup2 := fcPassAll (mustApply (mustApply gDup1 ⟨0⟩ (.activate pB 0)) ⟨0⟩ .pay)
  let dupOk :=
    pA != pB &&
    gDup2.isIndividuallyRevealedInHand pA &&
    gDup2.isIndividuallyRevealedInHand pB &&
    (gDup2.battlefield.filter (fun o => gDup2.name o == "Bird")).size == 2 &&
    fcIsErr (gDup2.apply ⟨0⟩ (.activate pA 0)) &&
    fcIsErr (gDup2.apply ⟨0⟩ (.activate pB 0))
  -- Countered Forecast (*Stifle*): card STAYS revealed in hand & cannot be re-activated this turn!
  let gSt0 := withWhiteMana (withBlueMana
    (addToHand (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcStifleCard ⟨1⟩) ⟨0⟩ 4) ⟨0⟩ 8
  let gSt0 := withBlueMana gSt0 ⟨1⟩ 2
  let pSt := handCardNamed gSt0 ⟨0⟩ "Pride of the Clouds"
  let stifle := handCardNamed gSt0 ⟨1⟩ "Stifle FC"
  let gSt1 := mustApply (mustApply gSt0 ⟨0⟩ (.activate pSt.id 0)) ⟨0⟩ .pay
  let abStackId := (gSt1.stack.back!).objectId
  let gSt2 := mustApply gSt1 ⟨0⟩ .pass
  let gSt3 := fcPassAll (mustApply (proposeTargeted gSt2 ⟨1⟩ stifle.id (.card abStackId)) ⟨1⟩ .pay)
  let stifleOk :=
    !onBattlefield gSt3 "Bird" &&
    gSt3.step == .upkeep &&
    gSt3.isIndividuallyRevealedInHand pSt.id &&
    fcIsErr (gSt3.apply ⟨0⟩ (.activate pSt.id 0))
  -- CR 602.2 / 734.1 proposal reversal: unpayable mana cost cancels cleanly, undoing reveal
  -- and NOT consuming the once-per-turn activation!
  let gRev0 := addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩
  let pRev := handCardNamed gRev0 ⟨0⟩ "Pride of the Clouds"
  let gRev1 := mustApply gRev0 ⟨0⟩ (.activate pRev.id 0)
  let revealedMidProp := gRev1.isIndividuallyRevealedInHand pRev.id
  let gRev2 := mustApply gRev1 ⟨0⟩ .pay
  let revRolledBack :=
    !gRev2.isIndividuallyRevealedInHand pRev.id &&
    gRev2.individuallyRevealedHandIds ⟨0⟩ == #[] &&
    gRev2.abilityActivationsThisTurn pRev.id 0 == 0
  let gRevRetry := fcPassAll (mustApply (mustApply (withWhiteMana (withBlueMana gRev2 ⟨0⟩ 2) ⟨0⟩ 3)
    ⟨0⟩ (.activate pRev.id 0)) ⟨0⟩ .pay)
  let retryOk := onBattlefield gRevRetry "Bird" && gRevRetry.isIndividuallyRevealedInHand pRev.id
  dupOk && stifleOk && revealedMidProp && revRolledBack && retryOk &&
    fcReplayOk gDup2 && fcReplayOk gSt3 && fcReplayOk gRevRetry

/-! ### 8. CR 701.20c *Telepathy* Coexistence & Mid-Upkeep Removal -/

#guard
  let g0 :=
    withWhiteMana (withBlueMana
      (addToHand (addToHand (addToHand (addPermanent fcTurn3Upkeep fcTelepathyCard ⟨1⟩ ⟨1⟩)
        fcPrideOfTheClouds ⟨0⟩) grizzlyBears ⟨0⟩) fcNaturalizeInstant ⟨0⟩)
      ⟨0⟩ 3) ⟨0⟩ 6
  let tele := namedPermanent g0 "Telepathy FC"
  let g0 := g0.createEffect (.playerRule ⟨0⟩ .handRevealed (.whileSourceOnBattlefield tele.id))
  let pride := handCardNamed g0 ⟨0⟩ "Pride of the Clouds"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let disench := handCardNamed g0 ⟨0⟩ "Disenchant FC"
  -- Under Telepathy, whole hand is revealed; Forecast STILL works (CR 701.20c) and emits revealed event
  let evBefore := g0.events.size
  let g1 := fcPassAll (mustApply (mustApply g0 ⟨0⟩ (.activate pride.id 0)) ⟨0⟩ .pay)
  let duringTeleOk :=
    g1.handRevealedThisTurn ⟨0⟩ &&
    fcHasRevealedEvent g1 ⟨0⟩ pride.id evBefore &&
    g1.isIndividuallyRevealedInHand pride.id &&
    g1.isCardRevealedInHand bear.id &&
    !g1.isIndividuallyRevealedInHand bear.id
  -- Destroy Telepathy during the SAME upkeep: Bears becomes hidden, Pride STAYS revealed!
  let g2 := fcPassAll (mustApply (proposeTargeted g1 ⟨0⟩ disench.id (.permanent tele.id)) ⟨0⟩ .pay)
  let afterTeleOk :=
    !g2.handRevealedThisTurn ⟨0⟩ &&
    g2.isIndividuallyRevealedInHand pride.id &&
    g2.isCardRevealedInHand pride.id &&
    !g2.isCardRevealedInHand bear.id &&
    g2.individuallyRevealedHandIds ⟨0⟩ == #[pride.id]
  duringTeleOk && afterTeleOk && fcReplayOk g2

/-! ### 9. Programmatic Bare Forecast, Zone Exclusivity, Opponent Upkeep, & Forecast Mana Ability -/

#guard
  -- Programmatic Forecast without activeZones/turnLimit?/condition?/.revealSelf still enforces ALL of CR 702.57a-b
  let gUp := withWhiteMana (addToHand fcTurn3Upkeep fcBareProgrammaticCard ⟨0⟩) ⟨0⟩ 3
  let bare := handCardNamed gUp ⟨0⟩ "Bare Forecast FC"
  let evBefore := gUp.events.size
  let gAct := fcPassAll (mustApply (mustApply gUp ⟨0⟩ (.activate bare.id 0)) ⟨0⟩ .pay)
  let bareOk :=
    fcHasRevealedEvent gAct ⟨0⟩ bare.id evBefore &&
    gAct.isIndividuallyRevealedInHand bare.id &&
    fcIsErr (gAct.apply ⟨0⟩ (.activate bare.id 0))
  -- Rejected from battlefield, graveyard, exile, command zone (CR 702.57a)
  let gBf := withWhiteMana (addPermanent fcTurn3Upkeep fcBareProgrammaticCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gGy := withWhiteMana (addToGraveyard fcTurn3Upkeep fcBareProgrammaticCard ⟨0⟩) ⟨0⟩ 2
  let gEx := withWhiteMana (insertObject fcTurn3Upkeep fcBareProgrammaticCard ⟨0⟩ .exile) ⟨0⟩ 2
  let gCmd := withWhiteMana (insertObject fcTurn3Upkeep fcBareProgrammaticCard ⟨0⟩ .command) ⟨0⟩ 2
  let nonHandRejected :=
    fcIsErr (gBf.apply ⟨0⟩ (.activate (namedPermanent gBf "Bare Forecast FC").id 0)) &&
    fcIsErr (gGy.apply ⟨0⟩ (.activate (namedGraveyardCard gGy ⟨0⟩ "Bare Forecast FC").id 0)) &&
    fcIsErr (gEx.apply ⟨0⟩ (.activate ((gEx.zoneObjects .exile).find? (·.name == "Bare Forecast FC") |>.get!).id 0)) &&
    fcIsErr (gCmd.apply ⟨0⟩ (.activate ((gCmd.zoneObjects .command).find? (·.name == "Bare Forecast FC") |>.get!).id 0))
  -- Rejected during opponent's upkeep (CR 702.57b)
  let gOppUp := mustApply (withWhiteMana (addToHand fcTurn3Upkeep fcBareProgrammaticCard ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ .pass
  let oppBare := handCardNamed gOppUp ⟨1⟩ "Bare Forecast FC"
  let oppUpRejected := fcIsErr (gOppUp.apply ⟨1⟩ (.activate oppBare.id 0))
  -- Rejected during non-upkeep step (CR 702.57b)
  let gMain := withWhiteMana (addToHand miniAfterDraw fcBareProgrammaticCard ⟨0⟩) ⟨0⟩ 2
  let mainBare := handCardNamed gMain ⟨0⟩ "Bare Forecast FC"
  let mainRejected := fcIsErr (gMain.apply ⟨0⟩ (.activate mainBare.id 0))
  -- Forecast mana ability (CR 605.3 + CR 702.57a-b): stackless, reveals persistently in hand, once/turn, upkeep-only
  let gMana0 := withWhiteMana (addToHand fcTurn3Upkeep fcManaForecastCard ⟨0⟩) ⟨0⟩ 3
  let mf := handCardNamed gMana0 ⟨0⟩ "Mana Forecast FC"
  let evManaBefore := gMana0.events.size
  let gMana1 := mustApply gMana0 ⟨0⟩ (.activateManaAbility mf.id 0 #[.colored .white, .colored .blue] #[])
  let manaOk :=
    gMana1.stack.isEmpty &&
    fcHasRevealedEvent gMana1 ⟨0⟩ mf.id evManaBefore &&
    gMana1.isIndividuallyRevealedInHand mf.id &&
    (gMana1.player ⟨0⟩).manaPool.countWhere (·.mana == .colored .blue) == 1 &&
    -- Once per turn enforced on Forecast mana ability
    fcIsErr (gMana1.apply ⟨0⟩ (.activateManaAbility mf.id 0 #[.colored .white, .colored .blue] #[])) &&
    -- Expires at draw step
    !(skipTo gMana1 .draw 20).isIndividuallyRevealedInHand mf.id
  let gManaMain := withWhiteMana (addToHand miniAfterDraw fcManaForecastCard ⟨0⟩) ⟨0⟩ 2
  let mfMain := handCardNamed gManaMain ⟨0⟩ "Mana Forecast FC"
  let manaMainRejected :=
    fcIsErr (gManaMain.apply ⟨0⟩ (.activateManaAbility mfMain.id 0 #[.colored .white, .colored .blue] #[]))
  bareOk && nonHandRejected && oppUpRejected && mainRejected && manaOk && manaMainRejected &&
    fcReplayOk gAct && fcReplayOk gMana1

/-! ### 10. Locks, Cost Modifiers, 3-Player FFA, 2HG, CR 724, & `Agent.choose` -/

#guard
  -- Silence does NOT stop Forecast (it's an activated ability, not a spell)
  let gSil0 := withWhiteMana (withBlueMana
    (addToHand (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcSilenceCard ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let gSil0 := withWhiteMana gSil0 ⟨1⟩ 1
  let gSil1 := fcPassAll (mustApply (mustApply (mustApply gSil0 ⟨0⟩ .pass) ⟨1⟩ (.cast (handCardNamed gSil0 ⟨1⟩ "Silence FC").id)) ⟨1⟩ .pay)
  let prideSil := handCardNamed gSil1 ⟨0⟩ "Pride of the Clouds"
  let gSil2 := fcPassAll (mustApply (mustApply gSil1 ⟨0⟩ (.activate prideSil.id 0)) ⟨0⟩ .pay)
  let silenceOk := onBattlefield gSil2 "Bird" && gSil2.isIndividuallyRevealedInHand prideSil.id
  -- Split Second blocks non-mana Forecast (CR 702.61a) while allowing Forecast mana ability (CR 702.61b)
  let gSS0 := withRedMana (withWhiteMana (withBlueMana
    (addToHand (addToHand (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcManaForecastCard ⟨0⟩)
      fcSplitSecondSpell ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 5) ⟨0⟩ 2
  let ssSpell := handCardNamed gSS0 ⟨0⟩ "Sudden Shock FC"
  let gSS1 := mustApply (proposeTargeted gSS0 ⟨0⟩ ssSpell.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let ssPride := handCardNamed gSS1 ⟨0⟩ "Pride of the Clouds"
  let ssMana := handCardNamed gSS1 ⟨0⟩ "Mana Forecast FC"
  let splitSecondOk :=
    fcIsErr (gSS1.apply ⟨0⟩ (.activate ssPride.id 0)) &&
    (gSS1.apply ⟨0⟩ (.activateManaAbility ssMana.id 0 #[.colored .white, .colored .blue] #[])).isOk
  -- Pithing Needle naming Pride of the Clouds blocks Forecast in hand (CR 602.1 / 113.6)
  let gPin0 := withWhiteMana (withBlueMana
    (addPermanent (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩)
      (fromOracle ["Pithing Needle FC", "{1}", "Artifact",
        "As this artifact enters, choose a card name.",
        "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."])
      ⟨1⟩ ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let needle := namedPermanent gPin0 "Pithing Needle FC"
  let gPin1 := gPin0.changeObject needle.id (.chosenName (some "Pride of the Clouds"))
  let needleBlocked := fcIsErr (gPin1.apply ⟨0⟩ (.activate (handCardNamed gPin1 ⟨0⟩ "Pride of the Clouds").id 0))
  -- Training Grounds (battlefield creatures) does NOT reduce Forecast cost in hand
  let gTg0 := withWhiteMana (withBlueMana
    (addPermanent (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) fcTrainingGroundsCard ⟨0⟩ ⟨0⟩)
    ⟨0⟩ 1) ⟨0⟩ 1
  let tgPride := handCardNamed gTg0 ⟨0⟩ "Pride of the Clouds"
  let tgCost := gTg0.activationManaCost ⟨0⟩ (fcPrideOfTheClouds.activatedAbilities[0]!) (some tgPride)
  let trainingGroundsOk := tgCost.genericCount == 2
  -- 3-player FFA: CR 800.4a departure of forecasting player expires `.cardRevealedInHand`
  let g3p0 := withWhiteMana (withBlueMana (addToHand fcThreePlayerUpkeep fcPrideOfTheClouds ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let p3 := handCardNamed g3p0 ⟨0⟩ "Pride of the Clouds"
  let g3p1 := fcPassAll (mustApply (mustApply g3p0 ⟨0⟩ (.activate p3.id 0)) ⟨0⟩ .pay)
  let g3pConc := g3p1.concede ⟨0⟩
  let ffaOk :=
    g3p1.isIndividuallyRevealedInHand p3.id &&
    !g3pConc.isIndividuallyRevealedInHand p3.id &&
    g3pConc.individuallyRevealedHandIds ⟨0⟩ == #[]
  -- Two-Headed Giant (CR 805.4a / 810.5): BOTH teammates can forecast their own hand card
  -- during their shared upkeep; neither can forecast the other's card or during opponents' upkeep
  let g2hg0 :=
    withWhiteMana (withBlueMana
      (withWhiteMana (withBlueMana
        (addToHand (addToHand (addToHand fcTwoHeadedUpkeep fcPrideOfTheClouds ⟨0⟩) fcPrideOfTheClouds ⟨1⟩)
          fcPrideOfTheClouds ⟨2⟩)
        ⟨0⟩ 2) ⟨0⟩ 3)
      ⟨1⟩ 2) ⟨1⟩ 3
  let g2hg0 := withWhiteMana (withBlueMana g2hg0 ⟨2⟩ 2) ⟨2⟩ 3
  let p0Card := handCardNamed g2hg0 ⟨0⟩ "Pride of the Clouds"
  let p1Card := handCardNamed g2hg0 ⟨1⟩ "Pride of the Clouds"
  let p2Card := handCardNamed g2hg0 ⟨2⟩ "Pride of the Clouds"
  -- Teammate 0 activates own card, cannot activate teammate 1's card
  let p0CannotActP1 := fcIsErr (g2hg0.apply ⟨0⟩ (.activate p1Card.id 0))
  let g2hg1 := fcPassAll (mustApply (mustApply g2hg0 ⟨0⟩ (.activate p0Card.id 0)) ⟨0⟩ .pay)
  -- Pass priority to teammate 1 during the SAME shared upkeep: teammate 1 activates own card!
  let g2hg1P1 := mustApply g2hg1 ⟨0⟩ .pass
  let g2hg2 := fcPassAll (mustApply (mustApply g2hg1P1 ⟨1⟩ (.activate p1Card.id 0)) ⟨1⟩ .pay)
  -- Opponent ⟨2⟩ cannot activate during team 0/1's upkeep
  let g2hgOppPrio := mustApply (mustApply g2hg2 ⟨0⟩ .pass) ⟨1⟩ .pass
  let opp2Rejected := fcIsErr (g2hgOppPrio.apply ⟨2⟩ (.activate p2Card.id 0))
  let twoHgOk :=
    p0CannotActP1 &&
    g2hg2.isIndividuallyRevealedInHand p0Card.id &&
    g2hg2.isIndividuallyRevealedInHand p1Card.id &&
    opp2Rejected
  -- CR 724 (*Mindslaver*): controller ⟨1⟩ may activate controlled player ⟨0⟩'s Forecast
  -- during ⟨0⟩'s upkeep (while ⟨0⟩ itself cannot act directly because ⟨1⟩ makes their choices)
  let gCtrl0 := withWhiteMana (withBlueMana (addToHand fcTurn3Upkeep fcPrideOfTheClouds ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let gCtrl1 := gCtrl0.createEffect (.playerRule ⟨1⟩ (.controlsPlayer ⟨0⟩ false false false) .untilEndOfTurn)
  let pCtrl := handCardNamed gCtrl1 ⟨0⟩ "Pride of the Clouds"
  let gCtrl2 := fcPassAll (mustApply (mustApply gCtrl1 ⟨1⟩ (.activate pCtrl.id 0)) ⟨1⟩ .pay)
  let ctrlOk :=
    gCtrl1.controllingPlayerOf? ⟨0⟩ == some ⟨1⟩ &&
    fcIsErr (gCtrl1.apply ⟨0⟩ (.activate pCtrl.id 0)) &&
    onBattlefield gCtrl2 "Bird" &&
    gCtrl2.isIndividuallyRevealedInHand pCtrl.id
  -- Agent.choose activates instant Forecast (Steeling Stance) during upkeep even when castable!
  let gAg0 := withWhiteMana (addPermanent (addToHand fcTurn3Upkeep fcSteelingStance ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let agStance := handCardNamed gAg0 ⟨0⟩ "Steeling Stance"
  let agChoice := Agent.choose gAg0 ⟨0⟩
  let agentOk :=
    match agChoice with
    | some (.activate id 0) => id == agStance.id
    | _ => false
  silenceOk && splitSecondOk && needleBlocked && trainingGroundsOk &&
    ffaOk && twoHgOk && ctrlOk && agentOk &&
    fcReplayOk gSil2 && fcReplayOk g2hg2 && fcReplayOk gCtrl2

end Mtg.Engine.Tests.Forecast
