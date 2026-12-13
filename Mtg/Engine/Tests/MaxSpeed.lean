import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Max speed (CR 702.178)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
CR 702.178 (`702.178a–b`) and official Gatherer rulings 1904 and 1905:
- `Max speed — [Ability]` parses strictly as a static ability granting `[Ability]`
  while your speed is 4 (CR 702.178a), never as a printed keyword, activated
  ability, or triggered ability
- Speed thresholds (`none` / 0, 1, 2, 3 vs. 4) including natural progression via
  `Start your engines!` (CR 702.179) and per-player speed isolation (CR 702.178a)
- Battlefield `Max speed —` keywords (bare keywords, Ward, Equip, Prowess),
  activated abilities (regular, mana with `ManaSolver`, Exhaust, Equip with cost
  reduction, modal, linked mana-spent triggers), triggered abilities (cast,
  look-back dies LKI, state triggers, triggered mana abilities, modal), and static
  abilities (Layer 7c buffs, Layer 6 peer keywords & Chromatic Lantern, cost
  modifiers, draw replacement, player rules, `cantHaveKeywords`, and *Tsagan,
  Raider Warlord*)
- CR 702.178b non-battlefield zone enforcement:
  - Battlefield-only abilities granted by `Max speed —` do NOT exist on objects
    in the hand, graveyard, exile, or stack even at speed 4
  - Abilities stating non-battlefield zones function from those zones at speed 4
    (graveyard activated abilities, hand activated abilities, self-graveyard &
    self-exile cast permissions, face-down exile guard, spell cost reductions,
    spell uncounterability, Flash, Cycling, Unearth, Flashback, stack cast
    triggers, graveyard upkeep triggers, cycle triggers, and graveyard-active
    continuous statics)
- Explicit CR 702.178a / Ruling 1905 equivalence (`"As long as your speed is 4,
  this object has ..."` and `"As long as you have max speed, this object has ..."`),
  canonical `ToOracle` round-trips, distinct non-grant statics, control change,
  phasing, Layer 6 ability removal, CR 613.7a timestamps, copy effects, and
  quoted `Max speed —` grants on Equipment
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def msMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def msNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "msNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def msSetSpeed (g : Game) (p : PlayerId) (spd : Nat) : Game :=
  g.record (GameEvent.speedSet g.turnNumber p spd (cause := .gameRule .speedIncrease))

private def msRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-! ### 1. Parser, Structural CR 702.178a AST & Canonical `ToOracle` Round-Trip -/

private def msKeywordCard : CardDef :=
  fromOracle [
    "Sky Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "Max speed — Flying, lifelink"
  ]

private def msKeywordExplicitCard : CardDef :=
  fromOracle [
    "Sky Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "As long as your speed is 4, this object has flying and lifelink."
  ]

private def msWardCard : CardDef :=
  fromOracle [
    "Aegis Racer", "{2}", "Artifact",
    "Max speed — Ward {2}"
  ]

private def msEquipCard : CardDef :=
  fromOracle [
    "Blade Racer", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Max speed — Equip {2}"
  ]

private def msProwessCard : CardDef :=
  fromOracle [
    "Spark Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "Max speed — Prowess"
  ]

private def msActivatedDrawCard : CardDef :=
  fromOracle [
    "Tome Racer", "{2}", "Artifact",
    "Max speed — {1}: Draw a card."
  ]

private def msActivatedDrawExplicitCard : CardDef :=
  fromOracle [
    "Tome Racer", "{2}", "Artifact",
    "As long as you have max speed, this object has \"{1}: Draw a card.\""
  ]

private def msActivatedManaCard : CardDef :=
  fromOracle [
    "Raceway Spire", "{2}", "Artifact",
    "Max speed — {T}: Add {W}."
  ]

private def msActivatedExhaustCard : CardDef :=
  fromOracle [
    "Turbo Engine", "{2}", "Artifact",
    "Max speed — Exhaust — {1}: Draw a card."
  ]

private def msActivatedEquipReductionCard : CardDef :=
  fromOracle [
    "Forge Racer", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+2.",
    "Max speed — Equip {3}. This ability costs {1} less to activate for each Equipment you control."
  ]

private def msTriggeredCastCard : CardDef :=
  fromOracle [
    "Echo Racer", "{2}", "Artifact",
    "Max speed — Whenever you cast an instant or sorcery spell, draw a card."
  ]

private def msTriggeredCastExplicitCard : CardDef :=
  fromOracle [
    "Echo Racer", "{2}", "Artifact",
    "As long as your speed is 4, this object has \"Whenever you cast an instant or sorcery spell, draw a card.\""
  ]

private def msTriggeredDiesCard : CardDef :=
  fromOracle [
    "Legacy Racer", "{2}", "Artifact",
    "Max speed — When Legacy Racer dies, draw two cards."
  ]

private def msStateTriggerCard : CardDef :=
  fromOracle [
    "Fragile Racer", "{2}", "Artifact",
    "Max speed — When you control no creatures, sacrifice Fragile Racer."
  ]

private def msStateCounterCard : CardDef :=
  fromOracle [
    "Charged Racer", "{2}", "Artifact",
    "Max speed — When there are two or more charge counters on this artifact, exile it."
  ]

private def msTriggeredManaCard : CardDef :=
  fromOracle [
    "Bloom Racer", "{2}", "Artifact",
    "Max speed — Whenever you tap a land for mana, add an additional {G}."
  ]

private def msStaticLordCard : CardDef :=
  fromOracle [
    "Banner Racer", "{2}", "Artifact",
    "Max speed — Creatures you control get +1/+1."
  ]

private def msStaticPeerFlyCard : CardDef :=
  fromOracle [
    "Gale Racer", "{2}", "Artifact",
    "Max speed — Creatures you control have flying."
  ]

private def msStaticLanternCard : CardDef :=
  fromOracle [
    "Rainbow Racer", "{2}", "Artifact",
    "Max speed — Lands you control have \"{T}: Add one mana of any color.\""
  ]

private def msStaticCostCard : CardDef :=
  fromOracle [
    "Focus Racer", "{2}", "Artifact",
    "Max speed — Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def msStaticDrawReplCard : CardDef :=
  fromOracle [
    "Verbose Racer", "{1}{U}", "Creature — Homunculus", "0/4",
    "Max speed — If you would draw a card, draw two cards instead."
  ]

private def msStaticPlayerHexproofCard : CardDef :=
  fromOracle [
    "Sanctuary Racer", "{2}", "Artifact",
    "Max speed — You have hexproof."
  ]

private def msStaticCantHaveHexproofCard : CardDef :=
  fromOracle [
    "Beacon Racer", "{2}", "Artifact",
    "Max speed — Creatures your opponents control can't have hexproof."
  ]

private def msNonGrantStaticCard : CardDef :=
  fromOracle [
    "Golem Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "As long as you have max speed, this creature gets +2/+2."
  ]

private def msGrantSelfBuffCard : CardDef :=
  fromOracle [
    "Golem Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "Max speed — This creature gets +2/+2."
  ]

private def msModalActivatedCard : CardDef :=
  fromOracle [
    "Oracle Racer", "{2}", "Artifact",
    "Max speed — {T}: Choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def msModalTriggeredCard : CardDef :=
  fromOracle [
    "Prophet Racer", "{2}", "Artifact",
    "Max speed — At the beginning of your end step, choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def msCompoundExplicitCard : CardDef :=
  fromOracle [
    "Dual Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "As long as your speed is 4, this creature has flying and \"{1}: Draw a card.\""
  ]

private def msManaSpentPrintedCard : CardDef :=
  fromOracle [
    "Wellspring Racer", "{2}", "Artifact",
    "Max speed — {T}: Add {G}. When that mana is spent to cast a spell, draw a card."
  ]

private def msQuotedGrantEquipCard : CardDef :=
  fromOracle [
    "Speed Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"Max speed — Flying.\"",
    "Equip {1}"
  ]

private def msQuotedCantHaveEquipCard : CardDef :=
  fromOracle [
    "Beacon Speed Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"Max speed — Creatures your opponents control can't have hexproof.\"",
    "Equip {1}"
  ]

private def msQuotedManaSpentEquipCard : CardDef :=
  fromOracle [
    "Wellspring Speed Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"Max speed — {T}: Add {G}. When that mana is spent to cast a spell, draw a card.\"",
    "Equip {1}"
  ]

-- CR 702.178b non-battlefield cards
private def msGyActivatedCard : CardDef :=
  fromOracle [
    "Goblin Surveyor Test", "{2}{R}", "Creature — Goblin Scout", "3/2",
    "Start your engines!",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

private def msGyActivatedExplicitCard : CardDef :=
  fromOracle [
    "Goblin Surveyor Test", "{2}{R}", "Creature — Goblin Scout", "3/2",
    "Start your engines!",
    "As long as you have max speed, this object has \"{3}, Exile this card from your graveyard: Draw a card.\""
  ]

private def msHandActivatedCard : CardDef :=
  fromOracle [
    "Hand Spark Racer", "{2}{R}", "Creature — Goblin", "2/2",
    "Max speed — {1}, Discard this card: Draw a card."
  ]

private def msGyCastCard : CardDef :=
  fromOracle [
    "Lightwheel Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Start your engines!",
    "Enchanted creature gets +1/+1 and has vigilance.",
    "Max speed — You may cast this card from your graveyard."
  ]

private def msGyCastExplicitCard : CardDef :=
  fromOracle [
    "Lightwheel Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Start your engines!",
    "Enchanted creature gets +1/+1 and has vigilance.",
    "As long as your speed is 4, this object has \"You may cast this card from your graveyard.\""
  ]

private def msExileCastCard : CardDef :=
  fromOracle [
    "Eternal Racer", "{1}{R}", "Creature — Goblin", "2/1",
    "Max speed — You may cast this card from exile."
  ]

private def msSpellCostReductionCard : CardDef :=
  fromOracle [
    "Boost Bolt", "{1}{R}", "Instant",
    "Max speed — This spell costs {1} less to cast.",
    "You gain 2 life."
  ]

private def msSpellUncounterableCard : CardDef :=
  fromOracle [
    "Unstoppable Sprint", "{R}", "Instant",
    "Max speed — This spell can't be countered.",
    "You gain 3 life."
  ]

private def msFlashCard : CardDef :=
  fromOracle [
    "Quick Racer", "{1}{G}", "Creature — Elf", "2/2",
    "Max speed — Flash"
  ]

private def msCyclingCard : CardDef :=
  fromOracle [
    "Drift Racer", "{2}{U}", "Creature — Merfolk", "2/2",
    "Max speed — Cycling {2}"
  ]

private def msUnearthCard : CardDef :=
  fromOracle [
    "Scrap Racer", "{2}{B}", "Creature — Zombie", "2/2",
    "Max speed — Unearth {1}"
  ]

private def msFlashbackCard : CardDef :=
  fromOracle [
    "Replay Spark", "{1}{R}", "Sorcery",
    "Max speed — Flashback {R}",
    "You gain 2 life."
  ]

private def msCastTriggerSpellCard : CardDef :=
  fromOracle [
    "Overdrive Pulse", "{1}{R}", "Sorcery",
    "Max speed — When you cast this spell, draw a card.",
    "You gain 1 life."
  ]

private def msGyUpkeepTriggerCard : CardDef :=
  fromOracle [
    "Revenant Racer", "{2}{B}", "Creature — Skeleton", "2/1",
    "Max speed — At the beginning of your upkeep, if this card is in your graveyard, return this card to your hand."
  ]

private def msCycleTriggerCard : CardDef :=
  fromOracle [
    "Slipstream Racer", "{2}{U}", "Creature — Pilot", "2/2",
    "Cycling {1}",
    "Max speed — When you cycle this card, draw a card."
  ]

private def msGyHasteCard : CardDef :=
  fromOracle [
    "Fury Racer", "{3}{R}", "Creature — Incarnation", "2/2",
    "Max speed — As long as this card is in your graveyard, creatures you control have haste."
  ]

-- Structural CR 702.178a checks: `Max speed — [Ability]` lives strictly on `staticAbilities`,
-- never on `keywords`, `activatedAbilities`, or `triggeredAbilities`; direct activated/triggered
-- parsers reject `Max speed —`.
#guard
  tsaganRaiderWarlord.staticAbilities.size == 1 &&
    msRoundtripOk tsaganRaiderWarlord &&
    tsaganRaiderWarlord.renderFullOracle.contains "Max speed — " &&
    msKeywordCard.keywords.isEmpty && msKeywordCard.staticAbilities.size == 1 &&
    msWardCard.keywords.isEmpty && msWardCard.staticAbilities.size == 1 &&
    msEquipCard.keywords.isEmpty && msEquipCard.activatedAbilities.isEmpty &&
    msProwessCard.keywords.isEmpty && msProwessCard.staticAbilities.size == 1 &&
    msActivatedDrawCard.activatedAbilities.isEmpty && msActivatedDrawCard.staticAbilities.size == 1 &&
    msActivatedManaCard.activatedAbilities.isEmpty && msActivatedManaCard.staticAbilities.size == 1 &&
    msActivatedExhaustCard.activatedAbilities.isEmpty && msActivatedExhaustCard.staticAbilities.size == 1 &&
    msActivatedEquipReductionCard.activatedAbilities.isEmpty && msActivatedEquipReductionCard.staticAbilities.size == 2 &&
    msTriggeredCastCard.triggeredAbilities.isEmpty && msTriggeredCastCard.staticAbilities.size == 1 &&
    msTriggeredDiesCard.triggeredAbilities.isEmpty && msTriggeredDiesCard.staticAbilities.size == 1 &&
    msStateTriggerCard.triggeredAbilities.isEmpty && msStateTriggerCard.staticAbilities.size == 1 &&
    msTriggeredManaCard.triggeredAbilities.isEmpty && msTriggeredManaCard.staticAbilities.size == 1 &&
    msStaticLordCard.staticAbilities.size == 1 &&
    msStaticPeerFlyCard.staticAbilities.size == 1 &&
    msStaticLanternCard.staticAbilities.size == 1 &&
    msStaticCostCard.staticAbilities.size == 1 &&
    msStaticDrawReplCard.staticAbilities.size == 1 &&
    msStaticPlayerHexproofCard.staticAbilities.size == 1 &&
    msStaticCantHaveHexproofCard.staticAbilities.size == 1 &&
    msManaSpentPrintedCard.staticAbilities.size == 1 &&
    msManaSpentPrintedCard.activatedAbilities.isEmpty &&
    msManaSpentPrintedCard.triggeredAbilities.isEmpty &&
    msGyActivatedCard.activatedAbilities.isEmpty && msGyActivatedCard.staticAbilities.size == 1 &&
    msHandActivatedCard.activatedAbilities.isEmpty && msHandActivatedCard.staticAbilities.size == 1 &&
    msGyCastCard.staticAbilities.size == 2 &&
    msExileCastCard.staticAbilities.size == 1 &&
    msSpellCostReductionCard.staticAbilities.size == 1 &&
    msSpellUncounterableCard.staticAbilities.size == 1 &&
    msFlashCard.keywords.isEmpty && msFlashCard.staticAbilities.size == 1 &&
    msCyclingCard.keywords.isEmpty && msCyclingCard.staticAbilities.size == 1 &&
    msUnearthCard.keywords.isEmpty && msUnearthCard.staticAbilities.size == 1 &&
    msFlashbackCard.keywords.isEmpty && msFlashbackCard.staticAbilities.size == 1 &&
    msCastTriggerSpellCard.triggeredAbilities.isEmpty && msCastTriggerSpellCard.staticAbilities.size == 1 &&
    msGyUpkeepTriggerCard.triggeredAbilities.isEmpty && msGyUpkeepTriggerCard.staticAbilities.size == 1 &&
    msCycleTriggerCard.triggeredAbilities.isEmpty && msCycleTriggerCard.staticAbilities.size == 1 &&
    msGyHasteCard.staticAbilities.size == 1 &&
    (Parser.parseActivatedAbilityComp "Max speed — {T}: Draw a card.").isNone &&
    (Parser.parseTriggeredAbilityComp "Max speed — At the beginning of your end step, draw a card.").isNone

-- Canonical `ToOracle` round-trip across all `Max speed —` forms and explicit CR 702.178a equivalence.
#guard msRoundtripOk msKeywordCard
#guard msRoundtripOk msWardCard
#guard msRoundtripOk msEquipCard
#guard msRoundtripOk msProwessCard
#guard msRoundtripOk msActivatedDrawCard
#guard msRoundtripOk msActivatedManaCard
#guard msRoundtripOk msActivatedExhaustCard
#guard msRoundtripOk msActivatedEquipReductionCard
#guard msRoundtripOk msTriggeredCastCard
#guard msRoundtripOk msTriggeredDiesCard
#guard msRoundtripOk msStateCounterCard
#guard msRoundtripOk msTriggeredManaCard
#guard msRoundtripOk msStaticLordCard
#guard msRoundtripOk msStaticPeerFlyCard
#guard msRoundtripOk msStaticLanternCard
#guard msRoundtripOk msStaticCostCard
#guard msRoundtripOk msStaticDrawReplCard
#guard msRoundtripOk msStaticPlayerHexproofCard
#guard msRoundtripOk msStaticCantHaveHexproofCard
#guard msRoundtripOk msNonGrantStaticCard
#guard msRoundtripOk msGrantSelfBuffCard
#guard msRoundtripOk msModalActivatedCard
#guard msRoundtripOk msModalTriggeredCard
#guard msRoundtripOk msCompoundExplicitCard
#guard msRoundtripOk msManaSpentPrintedCard
#guard msRoundtripOk msQuotedGrantEquipCard
#guard msRoundtripOk msQuotedCantHaveEquipCard
#guard msRoundtripOk msQuotedManaSpentEquipCard
#guard msRoundtripOk msGyActivatedCard
#guard msRoundtripOk msHandActivatedCard
#guard msRoundtripOk msGyCastCard
#guard msRoundtripOk msExileCastCard
#guard msRoundtripOk msSpellCostReductionCard
#guard msRoundtripOk msSpellUncounterableCard
#guard msRoundtripOk msFlashCard
#guard msRoundtripOk msCyclingCard
#guard msRoundtripOk msUnearthCard
#guard msRoundtripOk msFlashbackCard
#guard msRoundtripOk msCastTriggerSpellCard
#guard msRoundtripOk msGyUpkeepTriggerCard
#guard msRoundtripOk msCycleTriggerCard
#guard msRoundtripOk msGyHasteCard

-- CR 702.178a & Ruling 1905 equivalence: explicit `"As long as your speed is 4 / you have max speed,
-- this object has ..."` parses to the exact same canonical AST as `"Max speed — [Ability]"`,
-- while non-grant `"As long as you have max speed, this creature gets +2/+2."` stays distinct.
#guard
  msKeywordCard == msKeywordExplicitCard &&
    msActivatedDrawCard == msActivatedDrawExplicitCard &&
    msTriggeredCastCard == msTriggeredCastExplicitCard &&
    msGyActivatedCard == msGyActivatedExplicitCard &&
    msGyCastCard == msGyCastExplicitCard &&
    msNonGrantStaticCard != msGrantSelfBuffCard &&
    msNonGrantStaticCard.renderFullOracle.contains "As long as you have max speed, this creature gets +2/+2." &&
    msGrantSelfBuffCard.renderFullOracle.contains "Max speed — This creature gets +2/+2." &&
    msKeywordCard.renderFullOracle.contains "Max speed — Flying, lifelink" &&
    msActivatedDrawCard.renderFullOracle.contains "Max speed — {1}: Draw a card." &&
    msGyActivatedCard.renderFullOracle.contains "Max speed — {3}, Exile this card from your graveyard: Draw a card." &&
    msGyCastCard.renderFullOracle.contains "Max speed — You may cast this card from your graveyard."

/-! ### 2. CR 702.178a: Speed Thresholds (0–3 vs. 4) & Battlefield `Max speed — [Keyword]` -/

#guard
  -- Speed 0 (none), 1, 2, 3 all leave Max speed abilities inactive; speed 4 enables them.
  let g0 := addPermanent msMain msKeywordCard ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g0 "Sky Racer").id
  let s0 := !g0.hasFlying (g0.object! id) && !g0.hasLifelink (g0.object! id)
  let g1 := msSetSpeed g0 ⟨0⟩ 1
  let s1 := !g1.hasFlying (g1.object! id)
  let g2 := msSetSpeed g1 ⟨0⟩ 2
  let s2 := !g2.hasFlying (g2.object! id)
  let g3 := msSetSpeed g2 ⟨0⟩ 3
  let s3 := !g3.hasFlying (g3.object! id) && !g3.hasLifelink (g3.object! id)
  -- Opponent having speed 4 does NOT enable player 0's Max speed ability!
  let gOpp4 := msSetSpeed g3 ⟨1⟩ 4
  let opp4NoEffect := !gOpp4.hasFlying (gOpp4.object! id)
  let g4 := msSetSpeed g3 ⟨0⟩ 4
  let s4 := g4.hasFlying (g4.object! id) && g4.hasLifelink (g4.object! id)
  -- Ward {2}
  let gW3 := msSetSpeed (addPermanent msMain msWardCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let wid := (namedPermanent gW3 "Aegis Racer").id
  let wardOff := (gW3.wardCostsOn (gW3.object! wid)).isEmpty
  let gW4 := msSetSpeed gW3 ⟨0⟩ 4
  let wardOn := (gW4.wardCostsOn (gW4.object! wid)).size == 1
  -- Equip {2}
  let gE3 := withWhiteMana (msSetSpeed (addPermanent (addPermanent msMain msEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let eqId := (namedPermanent gE3 "Blade Racer").id
  let bearId := (namedPermanent gE3 "Grizzly Bears").id
  let equipOff := (gE3.activatedAbilitiesOf (gE3.object! eqId)).isEmpty
  let gE4 := msSetSpeed gE3 ⟨0⟩ 4
  let equipOn := (gE4.activatedAbilitiesOf (gE4.object! eqId)).size == 1
  let gEq := Idle.settle (mustApply (mustApply (mustApply gE4 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let equipWorked := (gEq.object! eqId).attachedTo == some bearId && gEq.power (gEq.object! bearId) == 4
  -- Prowess
  let heal := fromOracle ["Test Heal", "{W}", "Instant", "You gain 1 life."]
  let gP3 := addToHand (withWhiteMana (msSetSpeed (addPermanent msMain msProwessCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) heal ⟨0⟩
  let pid := (namedPermanent gP3 "Spark Racer").id
  let gP3Cast := Idle.settle (mustApply (mustApply gP3 ⟨0⟩ (.cast (handCardNamed gP3 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay) 20
  let prowessOff := gP3Cast.power (gP3Cast.object! pid) == 2 && gP3Cast.toughness (gP3Cast.object! pid) == 2
  let gP4 := msSetSpeed gP3 ⟨0⟩ 4
  let gP4Cast := Idle.settle (mustApply (mustApply gP4 ⟨0⟩ (.cast (handCardNamed gP4 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay) 20
  let prowessOn := gP4Cast.power (gP4Cast.object! pid) == 3 && gP4Cast.toughness (gP4Cast.object! pid) == 3
  s0 && s1 && s2 && s3 && opp4NoEffect && s4 &&
    wardOff && wardOn && equipOff && equipOn && equipWorked && prowessOff && prowessOn

/-! ### 3. CR 702.178a: Battlefield `Max speed — [Activated]` (Regular, Mana, Exhaust, Equip Reduction) -/

#guard
  -- (a) Regular activated ability
  let g0 := withWhiteMana (msSetSpeed (addPermanent msMain msActivatedDrawCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let tid := (namedPermanent g0 "Tome Racer").id
  let actOff := (g0.activatedAbilitiesOf (g0.object! tid)).isEmpty && !(g0.activateAbility ⟨0⟩ tid 0).isOk
  let g4 := msSetSpeed g0 ⟨0⟩ 4
  let gRes := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate tid 0)) ⟨0⟩ .pay) 20
  let actOn := (g4.activatedAbilitiesOf (g4.object! tid)).size == 1 && (gRes.player ⟨0⟩).hand.size == 1
  -- (b) Activated mana ability (CR 605.1a + ManaSolver)
  let wSpell := fromOracle ["White Ping", "{W}", "Instant", "You gain 1 life."]
  let gM3 := addToHand (msSetSpeed (addPermanent msMain msActivatedManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) wSpell ⟨0⟩
  let mid := (namedPermanent gM3 "Raceway Spire").id
  let spId := (handCardNamed gM3 ⟨0⟩ "White Ping").id
  let manaOff := (gM3.manaAbilityDefs (gM3.object! mid)).isEmpty &&
    !gM3.canPaySpellCostFromSources ⟨0⟩ (gM3.object! spId) (gM3.object! spId).printed.manaCost
  let gM4 := msSetSpeed gM3 ⟨0⟩ 4
  let manaSolverOk := (gM4.manaAbilityDefs (gM4.object! mid)).size == 1 &&
    gM4.canPaySpellCostFromSources ⟨0⟩ (gM4.object! spId) (gM4.object! spId).printed.manaCost
  let gMTap := mustApply gM4 ⟨0⟩ (.activateManaAbility mid 0 #[.colored .white])
  let manaProduced := (gMTap.player ⟨0⟩).manaPool.white == 1 && (gMTap.object! mid).status.tapped
  -- (c) Exhaust activated ability
  let gX4 := withWhiteMana (msSetSpeed (addPermanent msMain msActivatedExhaustCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let xid := (namedPermanent gX4 "Turbo Engine").id
  let gX1 := Idle.settle (mustApply (mustApply gX4 ⟨0⟩ (.activate xid 0)) ⟨0⟩ .pay) 20
  let exhaustOnceOk := (gX1.player ⟨0⟩).hand.size == 1 && !(gX1.activateAbility ⟨0⟩ xid 0).isOk
  -- (d) Equip with cost reduction (`Equip {3}`, minus `{1}` per Equipment = `{2}` for itself)
  let gEq4 := withWhiteMana (msSetSpeed (addPermanent (addPermanent msMain msActivatedEquipReductionCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 2
  let fId := (namedPermanent gEq4 "Forge Racer").id
  let fbId := (namedPermanent gEq4 "Grizzly Bears").id
  let gEqDone := Idle.settle (mustApply (mustApply (mustApply gEq4 ⟨0⟩ (.activate fId 0)) ⟨0⟩ (.target (.permanent fbId))) ⟨0⟩ .pay) 20
  let equipRedOk := (gEqDone.object! fId).attachedTo == some fbId && gEqDone.power (gEqDone.object! fbId) == 4
  actOff && actOn && manaOff && manaSolverOk && manaProduced && exhaustOnceOk && equipRedOk

/-! ### 4. CR 702.178a: Battlefield `Max speed — [Triggered]` (Cast, Dies LKI, State, Triggered Mana) -/

#guard
  let heal := fromOracle ["Test Heal", "{W}", "Instant", "You gain 1 life."]
  let shatter := fromOracle ["Shatter Test", "{R}", "Instant", "Destroy target artifact."]
  let doom := fromOracle ["Doom Test", "{B}", "Instant", "Destroy target creature."]
  -- (a) Cast trigger: does not fire at speed 3; fires at speed 4 and resolves even if destroyed in response (CR 113.7a)
  let gC3 := addToHand (withWhiteMana (msSetSpeed (addPermanent msMain msTriggeredCastCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) heal ⟨0⟩
  let cid := (namedPermanent gC3 "Echo Racer").id
  let gC3Res := Idle.settle (mustApply (mustApply gC3 ⟨0⟩ (.cast (handCardNamed gC3 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay) 20
  let castOff := (gC3Res.player ⟨0⟩).hand.isEmpty
  let gC4 := addToHand (withRedMana (msSetSpeed gC3 ⟨0⟩ 4) ⟨1⟩ 2) shatter ⟨1⟩
  let cHand0 := (gC4.player ⟨0⟩).hand.size
  let gC4Cast := mustApply (mustApply gC4 ⟨0⟩ (.cast (handCardNamed gC4 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay
  let castTrigStacked := gC4Cast.stack.size == 2
  let gC4Pass := mustApply gC4Cast ⟨0⟩ .pass
  let gC4Resp := proposeTargeted gC4Pass ⟨1⟩ (handCardNamed gC4Pass ⟨1⟩ "Shatter Test").id (.permanent cid)
  let gC4Res := Idle.settle (mustApply gC4Resp ⟨1⟩ .pay) 20
  let castOn := !onBattlefield gC4Res "Echo Racer" && (gC4Res.player ⟨0⟩).hand.size == cHand0 - 1 + 1
  -- (b) Look-back dies trigger (CR 603.10a)
  let gD3 := addToHand (withRedMana (msSetSpeed (addPermanent msMain msTriggeredDiesCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) shatter ⟨0⟩
  let did := (namedPermanent gD3 "Legacy Racer").id
  let dHand0 := (gD3.player ⟨0⟩).hand.size
  let gD3Dead := Idle.settle (mustApply (proposeTargeted gD3 ⟨0⟩ (handCardNamed gD3 ⟨0⟩ "Shatter Test").id (.permanent did)) ⟨0⟩ .pay) 20
  let diesOff := !onBattlefield gD3Dead "Legacy Racer" && (gD3Dead.player ⟨0⟩).hand.size == dHand0 - 1
  let gD4 := msSetSpeed gD3 ⟨0⟩ 4
  let gD4Dead := Idle.settle (mustApply (proposeTargeted gD4 ⟨0⟩ (handCardNamed gD4 ⟨0⟩ "Shatter Test").id (.permanent did)) ⟨0⟩ .pay) 20
  let diesOn := !onBattlefield gD4Dead "Legacy Racer" && (gD4Dead.player ⟨0⟩).hand.size == dHand0 - 1 + 2
  -- (c) State-triggered ability (CR 603.8)
  let gS3 := Idle.settle (msSetSpeed (addPermanent msMain msStateTriggerCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) 10
  let stateOff := onBattlefield gS3 "Fragile Racer"
  let gS4 := addPermanent (msSetSpeed (addPermanent msMain msStateTriggerCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩
  let gS4 := addToHand (withBlackMana gS4 ⟨0⟩ 2) doom ⟨0⟩
  let stateStaysWithBear := onBattlefield gS4 "Fragile Racer"
  let gS4 := Idle.settle (mustApply (proposeTargeted gS4 ⟨0⟩ (handCardNamed gS4 ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gS4 "Grizzly Bears").id)) ⟨0⟩ .pay) 20
  let stateOn := !onBattlefield gS4 "Fragile Racer"
  -- (d) Triggered mana ability (CR 605.1b + ManaSolver)
  let twoGreen := fromOracle ["Green Pair", "{G}{G}", "Instant", "You gain 1 life."]
  let gTM3 := addToHand (addForests (msSetSpeed (addPermanent msMain msTriggeredManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1) twoGreen ⟨0⟩
  let fId := (namedPermanent gTM3 "Forest").id
  let gPairId := (handCardNamed gTM3 ⟨0⟩ "Green Pair").id
  let gTM3Tap := mustApply gTM3 ⟨0⟩ (.tapForMana fId (.colored .green))
  let tmOff := (gTM3Tap.player ⟨0⟩).manaPool.green == 1 && gTM3Tap.stack.isEmpty &&
    !gTM3.canPaySpellCostFromSources ⟨0⟩ (gTM3.object! gPairId)
      (gTM3.playManaCost (gTM3.object! gPairId) (gTM3.object! gPairId).printed)
  let gTM4 := msSetSpeed gTM3 ⟨0⟩ 4
  let tmSolverOk := gTM4.canPaySpellCostFromSources ⟨0⟩ (gTM4.object! gPairId)
    (gTM4.playManaCost (gTM4.object! gPairId) (gTM4.object! gPairId).printed)
  let gTM4Tap := mustApply gTM4 ⟨0⟩ (.tapForMana fId (.colored .green))
  let tmOn := (gTM4Tap.player ⟨0⟩).manaPool.green == 2 && gTM4Tap.stack.isEmpty
  castOff && castTrigStacked && castOn && diesOff && diesOn &&
    stateOff && stateStaysWithBear && stateOn && tmOff && tmSolverOk && tmOn

/-! ### 5. CR 702.178a: Battlefield `Max speed — [Static]` (Layers 6/7, Cost Mod, Replacements, Rules, Tsagan) -/

#guard
  -- (a) Layer 7c lord buff
  let gL3 := msSetSpeed (addPermanent (addPermanent msMain msStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let lBear := (namedPermanent gL3 "Grizzly Bears").id
  let lordOff := gL3.power (gL3.object! lBear) == 2
  let gL4 := msSetSpeed gL3 ⟨0⟩ 4
  let lordOn := gL4.power (gL4.object! lBear) == 3 && gL4.toughness (gL4.object! lBear) == 3
  -- (b) Layer 6 peer keyword grant + Tsagan compound Max speed static
  let gT3 := msSetSpeed (addPermanent (addPermanent msMain tsaganRaiderWarlord ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let tsId := (namedPermanent gT3 "Tsagan, Raider Warlord").id
  let tbId := (namedPermanent gT3 "Grizzly Bears").id
  let tsaganOff := !gT3.hasDeathtouch (gT3.object! tsId) && !gT3.hasFirstStrike (gT3.object! tbId)
  let gT4 := msSetSpeed gT3 ⟨0⟩ 4
  let tsaganOn := gT4.hasDeathtouch (gT4.object! tsId) && gT4.hasFirstStrike (gT4.object! tbId)
  -- (c) Layer 6 Chromatic Lantern grant
  let gLan3 := addForests (msSetSpeed (addPermanent msMain msStaticLanternCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let lanF := (namedPermanent gLan3 "Forest").id
  let lanOff := !gLan3.landHasLanternGrant (gLan3.object! lanF)
  let gLan4 := msSetSpeed gLan3 ⟨0⟩ 4
  let lanOn := gLan4.landHasLanternGrant (gLan4.object! lanF) &&
    (gLan4.manaAbilitiesOf (gLan4.object! lanF)).contains (.colored .blue)
  -- (d) Cost reduction
  let redSpell := fromOracle ["Arcane Spark", "{1}{R}", "Instant", "You gain 1 life."]
  let gC3 := addToHand (withRedMana (msSetSpeed (addPermanent msMain msStaticCostCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1) redSpell ⟨0⟩
  let cSpId := (handCardNamed gC3 ⟨0⟩ "Arcane Spark").id
  let costOff := !gC3.canPaySpellCostFromSources ⟨0⟩ (gC3.object! cSpId)
    (gC3.playManaCost (gC3.object! cSpId) (gC3.object! cSpId).printed)
  let gC4 := msSetSpeed gC3 ⟨0⟩ 4
  let costOn := gC4.canPaySpellCostFromSources ⟨0⟩ (gC4.object! cSpId)
    (gC4.playManaCost (gC4.object! cSpId) (gC4.object! cSpId).printed)
  -- (e) Draw replacement (Vnwxt style: `Max speed — If you would draw a card, draw two cards instead.`)
  let gD3 := msSetSpeed (addPermanent msMain msStaticDrawReplCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gD3Draw := Idle.settle (gD3.draw ⟨0⟩) 10
  let drawReplOff := (gD3Draw.player ⟨0⟩).hand.size == 1
  let gD4 := msSetSpeed gD3 ⟨0⟩ 4
  let gD4Draw := Idle.settle (gD4.draw ⟨0⟩) 10
  let drawReplOn := (gD4Draw.player ⟨0⟩).hand.size == 2
  -- (f) Player hexproof & opponent `cantHaveKeywords`
  let gP3 := msSetSpeed (addPermanent msMain msStaticPlayerHexproofCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let pHexOff := !gP3.playerHasHexproof ⟨0⟩
  let pHexOn := (msSetSpeed gP3 ⟨0⟩ 4).playerHasHexproof ⟨0⟩
  let hexBear := fromOracle ["Slippery Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gH3 := msSetSpeed (addPermanent (addPermanent msMain msStaticCantHaveHexproofCard ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let hBear := (namedPermanent gH3 "Slippery Bear").id
  let cantHaveOff := gH3.hasHexproof (gH3.object! hBear)
  let cantHaveOn := !(msSetSpeed gH3 ⟨0⟩ 4).hasHexproof ((msSetSpeed gH3 ⟨0⟩ 4).object! hBear)
  lordOff && lordOn && tsaganOff && tsaganOn && lanOff && lanOn &&
    costOff && costOn && drawReplOff && drawReplOn &&
    pHexOff && pHexOn && cantHaveOff && cantHaveOn

/-! ### 6. CR 702.178b: Non-Battlefield Zones (Negative Guards & Positive Zone-Stated Grants) -/

-- (a) Negative CR 702.178b guards: battlefield-only abilities granted by `Max speed —` do NOT
-- exist on objects in the hand, graveyard, or exile even while their owner has speed 4.
#guard
  let g4 := msSetSpeed msMain ⟨0⟩ 4
  let g4 := addToHand g4 msKeywordCard ⟨0⟩
  let g4 := addToGraveyard g4 msKeywordCard ⟨0⟩
  let g4 := addToGraveyard g4 msActivatedDrawCard ⟨0⟩
  let g4 := addToGraveyard g4 msTriggeredCastCard ⟨0⟩
  let g4 := addPermanent (addToGraveyard g4 msStaticLordCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let (g4, exKwId) := g4.move (handCardNamed g4 ⟨0⟩ "Sky Racer").id .exile none
  let gyKw := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Sky Racer")).get!
  let gyAct := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Tome Racer")).get!
  let gyTrig := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Echo Racer")).get!
  let gyLord := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Banner Racer")).get!
  let bfBear := namedPermanent g4 "Grizzly Bears"
  !g4.hasFlying (g4.object! exKwId) &&
    !g4.hasFlying gyKw &&
    !g4.hasLifelink gyKw &&
    (g4.activatedAbilitiesOf gyAct).isEmpty &&
    (g4.triggeredAbilities gyTrig).isEmpty &&
    (g4.staticAbilities gyLord).size == 1 &&
    g4.power bfBear == 2

-- (b) CR 702.178b graveyard & hand activated abilities (Surveyor cycle & discard-from-hand)
#guard
  -- Surveyor cycle: `Max speed — {3}, Exile this card from your graveyard: Draw a card.`
  let g0 := withWhiteMana (addToHand (addToGraveyard msMain msGyActivatedCard ⟨0⟩) msGyActivatedCard ⟨0⟩) ⟨0⟩ 3
  let gyId := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Goblin Surveyor Test")).get!.id
  let handId := (handCardNamed g0 ⟨0⟩ "Goblin Surveyor Test").id
  let g3 := msSetSpeed g0 ⟨0⟩ 3
  let gyOffAt3 := (g3.activatedAbilitiesOf (g3.object! gyId)).isEmpty && !(g3.activateAbility ⟨0⟩ gyId 0).isOk
  let g4 := msSetSpeed g3 ⟨0⟩ 4
  -- In hand at speed 4, graveyard-only ability is NOT granted (CR 702.178b)!
  let handNoGyAb := (g4.activatedAbilitiesOf (g4.object! handId)).isEmpty
  let gyHasAbAt4 := (g4.activatedAbilitiesOf (g4.object! gyId)).size == 1
  let hBefore := (g4.player ⟨0⟩).hand.size
  let gGyRes := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate gyId 0)) ⟨0⟩ .pay) 20
  let gyActivatedOk := (gGyRes.player ⟨0⟩).hand.size == hBefore + 1 &&
    gGyRes.objects.any (fun o => o.zone == .exile && o.name == "Goblin Surveyor Test")
  -- Hand activated ability: `Max speed — {1}, Discard this card: Draw a card.`
  let gH0 := withWhiteMana (addToGraveyard (addToHand msMain msHandActivatedCard ⟨0⟩) msHandActivatedCard ⟨0⟩) ⟨0⟩ 1
  let hActId := (handCardNamed gH0 ⟨0⟩ "Hand Spark Racer").id
  let gActId := (gH0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Hand Spark Racer")).get!.id
  let gH3 := msSetSpeed gH0 ⟨0⟩ 3
  let handOffAt3 := (gH3.activatedAbilitiesOf (gH3.object! hActId)).isEmpty
  let gH4 := msSetSpeed gH3 ⟨0⟩ 4
  let gyNoHandAb := (gH4.activatedAbilitiesOf (gH4.object! gActId)).isEmpty
  let gHRes := Idle.settle (mustApply (mustApply gH4 ⟨0⟩ (.activate hActId 0)) ⟨0⟩ .pay) 20
  let handActivatedOk := (gH4.activatedAbilitiesOf (gH4.object! hActId)).size == 1 &&
    (gHRes.player ⟨0⟩).hand.size == 1 &&
    (gHRes.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Hand Spark Racer")).size == 2
  gyOffAt3 && handNoGyAb && gyHasAbAt4 && gyActivatedOk &&
    handOffAt3 && gyNoHandAb && handActivatedOk

-- (c) CR 702.178b self-graveyard & self-exile cast permissions (Lightwheel Enhancements & Eternal Racer),
-- plus CR 406.3a face-down exile guard.
#guard
  let g0 := withWhiteMana (addPermanent (addToGraveyard msMain msGyCastCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gyId := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Lightwheel Test")).get!.id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g3 := msSetSpeed g0 ⟨0⟩ 3
  let gyCastOffAt3 := !g3.mayPlayFromGraveyard ⟨0⟩ (g3.object! gyId) && !(g3.castSpell ⟨0⟩ gyId).isOk
  let g4 := msSetSpeed g3 ⟨0⟩ 4
  let gyCastOnAt4 := g4.mayPlayFromGraveyard ⟨0⟩ (g4.object! gyId)
  let gCastRes := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast gyId)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let gyCastResolved := onBattlefield gCastRes "Lightwheel Test" &&
    gCastRes.power (gCastRes.object! bearId) == 3 &&
    gCastRes.hasVigilance (gCastRes.object! bearId)
  -- Self-exile cast permission + face-down exile guard (CR 406.3a)
  let gE0 := withRedMana (addToHand msMain msExileCastCard ⟨0⟩) ⟨0⟩ 2
  let hEId := (handCardNamed gE0 ⟨0⟩ "Eternal Racer").id
  let (gEUp, exUpId) := gE0.move hEId .exile none
  let gEUp3 := msSetSpeed gEUp ⟨0⟩ 3
  let exOffAt3 := !gEUp3.mayPlayFromExile ⟨0⟩ (gEUp3.object! exUpId)
  let gEUp4 := msSetSpeed gEUp3 ⟨0⟩ 4
  let exOnAt4 := gEUp4.mayPlayFromExile ⟨0⟩ (gEUp4.object! exUpId)
  let gECast := Idle.settle (mustApply (mustApply gEUp4 ⟨0⟩ (.cast exUpId)) ⟨0⟩ .pay) 20
  let exCastResolved := onBattlefield gECast "Eternal Racer"
  let (gEFd0, exFdId) := gE0.move hEId .exile none (faceDown? := some true)
  let gEFd4 := msSetSpeed gEFd0 ⟨0⟩ 4
  let faceDownExileBlocked := !gEFd4.mayPlayFromExile ⟨0⟩ (gEFd4.object! exFdId)
  gyCastOffAt3 && gyCastOnAt4 && gyCastResolved &&
    exOffAt3 && exOnAt4 && exCastResolved && faceDownExileBlocked

-- (d) CR 702.178b spell cost reduction, spell uncounterability, and non-battlefield keywords
-- (Flash, Cycling, Unearth, Flashback)
#guard
  -- Spell cost reduction (`{1}{R}` -> `{R}` at speed 4)
  let gC0 := withRedMana (addToHand msMain msSpellCostReductionCard ⟨0⟩) ⟨0⟩ 1
  let cId := (handCardNamed gC0 ⟨0⟩ "Boost Bolt").id
  let gC3 := msSetSpeed gC0 ⟨0⟩ 3
  let spellCostOff := !gC3.canPaySpellCostFromSources ⟨0⟩ (gC3.object! cId)
    (gC3.playManaCost (gC3.object! cId) (gC3.object! cId).printed)
  let gC4 := msSetSpeed gC3 ⟨0⟩ 4
  let spellCostOn := gC4.canPaySpellCostFromSources ⟨0⟩ (gC4.object! cId)
    (gC4.playManaCost (gC4.object! cId) (gC4.object! cId).printed)
  let gCRes := Idle.settle (mustApply (mustApply gC4 ⟨0⟩ (.cast cId)) ⟨0⟩ .pay) 20
  let spellCostWorked := (gCRes.player ⟨0⟩).life == 22
  -- Spell uncounterability (`Max speed — This spell can't be countered.`)
  let counterSpell := fromOracle ["Cancel Test", "{U}", "Instant", "Counter target spell."]
  let gU0 := withBlueMana (withRedMana (addToHand (addToHand msMain msSpellUncounterableCard ⟨0⟩) counterSpell ⟨1⟩) ⟨0⟩ 1) ⟨1⟩ 1
  let uId := (handCardNamed gU0 ⟨0⟩ "Unstoppable Sprint").id
  let ctrId := (handCardNamed gU0 ⟨1⟩ "Cancel Test").id
  let gU3 := msSetSpeed gU0 ⟨0⟩ 3
  let gU3Stack := mustApply (mustApply (mustApply gU3 ⟨0⟩ (.cast uId)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let u3StackId := (gU3Stack.stack.back?).get!.objectId
  let gU3Ctr := Idle.settle (mustApply (mustApply (mustApply gU3Stack ⟨1⟩ (.cast ctrId)) ⟨1⟩ (.target (.card u3StackId))) ⟨1⟩ .pay) 20
  let counteredAt3 := (gU3Ctr.player ⟨0⟩).life == 20
  let gU4 := msSetSpeed gU0 ⟨0⟩ 4
  let gU4Stack := mustApply (mustApply (mustApply gU4 ⟨0⟩ (.cast uId)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let u4StackId := (gU4Stack.stack.back?).get!.objectId
  let gU4Ctr := Idle.settle (mustApply (mustApply (mustApply gU4Stack ⟨1⟩ (.cast ctrId)) ⟨1⟩ (.target (.card u4StackId))) ⟨1⟩ .pay) 20
  let uncounterableAt4 := (gU4Ctr.player ⟨0⟩).life == 23
  -- Flash during opponent's main phase
  let gOppTurn := msNextMainOf msMain ⟨1⟩
  let gOppPass := mustApply gOppTurn ⟨1⟩ .pass
  let gF0 := withGreenMana (addToHand gOppPass msFlashCard ⟨0⟩) ⟨0⟩ 2
  let fId := (handCardNamed gF0 ⟨0⟩ "Quick Racer").id
  let gF3 := msSetSpeed gF0 ⟨0⟩ 3
  let flashOff := !(gF3.castSpell ⟨0⟩ fId).isOk
  let gF4 := msSetSpeed gF3 ⟨0⟩ 4
  let gFRes := Idle.settle (mustApply (mustApply gF4 ⟨0⟩ (.cast fId)) ⟨0⟩ .pay) 20
  let flashOn := onBattlefield gFRes "Quick Racer"
  -- Cycling from hand (absent at speed 3 and absent in graveyard at speed 4)
  let gCy0 := withBlueMana (addToGraveyard (addToHand msMain msCyclingCard ⟨0⟩) msCyclingCard ⟨0⟩) ⟨0⟩ 2
  let cyHId := (handCardNamed gCy0 ⟨0⟩ "Drift Racer").id
  let cyGId := (gCy0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Drift Racer")).get!.id
  let gCy3 := msSetSpeed gCy0 ⟨0⟩ 3
  let cyOffAt3 := (gCy3.activatedAbilitiesOf (gCy3.object! cyHId)).isEmpty
  let gCy4 := msSetSpeed gCy3 ⟨0⟩ 4
  let cyAbsentInGy := (gCy4.activatedAbilitiesOf (gCy4.object! cyGId)).isEmpty
  let gCyRes := Idle.settle (mustApply (mustApply gCy4 ⟨0⟩ (.activate cyHId 0)) ⟨0⟩ .pay) 20
  let cyOnAt4 := (gCy4.activatedAbilitiesOf (gCy4.object! cyHId)).size == 1 && (gCyRes.player ⟨0⟩).hand.size == 1
  -- Unearth from graveyard
  let gUn0 := withBlackMana (addToGraveyard msMain msUnearthCard ⟨0⟩) ⟨0⟩ 1
  let unId := (gUn0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Scrap Racer")).get!.id
  let gUn3 := msSetSpeed gUn0 ⟨0⟩ 3
  let unOffAt3 := (gUn3.activatedAbilitiesOf (gUn3.object! unId)).isEmpty
  let gUn4 := msSetSpeed gUn3 ⟨0⟩ 4
  let gUnRes := Idle.settle (mustApply (mustApply gUn4 ⟨0⟩ (.activate unId 0)) ⟨0⟩ .pay) 20
  let unOnAt4 := onBattlefield gUnRes "Scrap Racer" && gUnRes.hasHaste (namedPermanent gUnRes "Scrap Racer")
  -- Flashback from graveyard
  let gFb0 := withRedMana (addToGraveyard msMain msFlashbackCard ⟨0⟩) ⟨0⟩ 1
  let fbId := (gFb0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Replay Spark")).get!.id
  let gFb3 := msSetSpeed gFb0 ⟨0⟩ 3
  let fbOffAt3 := !gFb3.mayPlayFromGraveyard ⟨0⟩ (gFb3.object! fbId)
  let gFb4 := msSetSpeed gFb3 ⟨0⟩ 4
  let gFbRes := Idle.settle (mustApply (mustApply gFb4 ⟨0⟩ (.cast fbId)) ⟨0⟩ .pay) 20
  let fbOnAt4 := (gFbRes.player ⟨0⟩).life == 22 &&
    gFbRes.objects.any (fun o => o.zone == .exile && o.name == "Replay Spark")
  spellCostOff && spellCostOn && spellCostWorked &&
    counteredAt3 && uncounterableAt4 &&
    flashOff && flashOn &&
    cyOffAt3 && cyAbsentInGy && cyOnAt4 &&
    unOffAt3 && unOnAt4 &&
    fbOffAt3 && fbOnAt4

-- (e) CR 702.178b non-battlefield triggers (cast trigger on stack, graveyard upkeep trigger,
-- hand cycle trigger) and graveyard-active continuous static (Anger-style haste grant)
#guard
  -- Stack cast trigger (`Max speed — When you cast this spell, draw a card.`)
  let gSt0 := withRedMana (addToHand msMain msCastTriggerSpellCard ⟨0⟩) ⟨0⟩ 2
  let stId := (handCardNamed gSt0 ⟨0⟩ "Overdrive Pulse").id
  let gSt3 := Idle.settle (mustApply (mustApply (msSetSpeed gSt0 ⟨0⟩ 3) ⟨0⟩ (.cast stId)) ⟨0⟩ .pay) 20
  let stackTrigOff := (gSt3.player ⟨0⟩).hand.isEmpty
  let gSt4 := Idle.settle (mustApply (mustApply (msSetSpeed gSt0 ⟨0⟩ 4) ⟨0⟩ (.cast stId)) ⟨0⟩ .pay) 20
  let stackTrigOn := (gSt4.player ⟨0⟩).hand.size == 1
  -- Graveyard upkeep trigger (`Max speed — At the beginning of your upkeep, if this card is in your graveyard, ...`)
  let gUp0 := addToGraveyard msMain msGyUpkeepTriggerCard ⟨0⟩
  let gUp3 := msNextMainOf (msSetSpeed gUp0 ⟨0⟩ 3) ⟨0⟩
  let gyUpkeepOff := !gUp3.objects.any (fun o => o.zone == .hand ⟨0⟩ && o.name == "Revenant Racer") &&
    gUp3.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Revenant Racer")
  let gUp4 := msNextMainOf (msSetSpeed gUp0 ⟨0⟩ 4) ⟨0⟩
  let gyUpkeepOn := gUp4.objects.any (fun o => o.zone == .hand ⟨0⟩ && o.name == "Revenant Racer")
  -- Cycle trigger from hand (`Cycling {1}` + `Max speed — When you cycle this card, draw a card.`)
  let gCt0 := withBlueMana (addToHand msMain msCycleTriggerCard ⟨0⟩) ⟨0⟩ 1
  let ctId := (handCardNamed gCt0 ⟨0⟩ "Slipstream Racer").id
  let gCt3 := Idle.settle (mustApply (mustApply (msSetSpeed gCt0 ⟨0⟩ 3) ⟨0⟩ (.activate ctId 0)) ⟨0⟩ .pay) 20
  let cycleTrigOff := (gCt3.player ⟨0⟩).hand.size == 1
  let gCt4 := Idle.settle (mustApply (mustApply (msSetSpeed gCt0 ⟨0⟩ 4) ⟨0⟩ (.activate ctId 0)) ⟨0⟩ .pay) 20
  let cycleTrigOn := (gCt4.player ⟨0⟩).hand.size == 2
  -- Graveyard-active continuous static (`Max speed — As long as this card is in your graveyard, creatures you control have haste.`)
  let gGh0 := addPermanent (addToGraveyard msMain msGyHasteCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let ghBear := (namedPermanent gGh0 "Grizzly Bears").id
  let gyHasteOff := !(msSetSpeed gGh0 ⟨0⟩ 3).hasHaste ((msSetSpeed gGh0 ⟨0⟩ 3).object! ghBear)
  let gyHasteOn := (msSetSpeed gGh0 ⟨0⟩ 4).hasHaste ((msSetSpeed gGh0 ⟨0⟩ 4).object! ghBear)
  stackTrigOff && stackTrigOn && gyUpkeepOff && gyUpkeepOn &&
    cycleTrigOff && cycleTrigOn && gyHasteOff && gyHasteOn

/-! ### 7. Control Change, Phasing, Layer 6 Ability Loss, Timestamps, Copies & Quoted Equipment Grants -/

#guard
  -- (a) Control change: `"your speed"` follows the current controller (CR 702.178a / 109.5)
  let g0 := msSetSpeed (addPermanent msMain msActivatedManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let mid := (namedPermanent g0 "Raceway Spire").id
  let p0HasMana := (g0.manaAbilityDefs (g0.object! mid)).size == 1
  let gStolen := g0.createEffect (.layered (.objects #[mid]) (.control ⟨1⟩) .indefinite)
  let p1NoSpeedNoMana := (gStolen.manaAbilityDefs (gStolen.object! mid)).isEmpty
  let gP1Speed4 := msSetSpeed gStolen ⟨1⟩ 4
  let p1Speed4HasMana := (gP1Speed4.manaAbilityDefs (gP1Speed4.object! mid)).size == 1
  -- (b) Phasing pauses Max speed static and resumes on phase-in
  let gPh0 := msSetSpeed (addPermanent (addPermanent msMain msStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let phId := (namedPermanent gPh0 "Banner Racer").id
  let phBear := (namedPermanent gPh0 "Grizzly Bears").id
  let gPhOut := gPh0.phaseOut (gPh0.object! phId)
  let phasedOutOk := (gPhOut.object! phId).status.phasedOut && gPhOut.power (gPhOut.object! phBear) == 2
  let gPhIn := msNextMainOf gPhOut ⟨0⟩
  let phasedInOk := !(gPhIn.object! phId).status.phasedOut && gPhIn.power (gPhIn.object! phBear) == 3
  -- (c) Layer 6 `loseAllAbilities` strips Max speed static and its granted ability until EOT
  let gLost := g0.createEffect (.layered (.objects #[mid]) (.abilities {} .all) .untilEndOfTurn)
  let lostOk := (gLost.manaAbilityDefs (gLost.object! mid)).isEmpty
  let gRec := msNextMainOf gLost ⟨0⟩
  let recOk := (gRec.manaAbilityDefs (gRec.object! mid)).size == 1
  -- (d) CR 613.7a timestamps: entry timestamp of Max speed permanent (NOT when speed reached 4)
  -- determines Layer 6 ordering relative to `"Creatures lose all abilities."`
  let blanket := fromOracle ["Humility Blanket", "{1}{U}", "Enchantment", "Creatures lose all abilities."]
  let gTsA := msSetSpeed (addPermanent (addPermanent (addPermanent msMain msStaticPeerFlyCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) blanket ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let tsBeforeBlanketNoFly := !gTsA.hasFlying (namedPermanent gTsA "Grizzly Bears")
  let gTsB := msSetSpeed (addPermanent (addPermanent (addPermanent msMain blanket ⟨1⟩ ⟨1⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) msStaticPeerFlyCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let tsAfterBlanketHasFly := gTsB.hasFlying (namedPermanent gTsB "Grizzly Bears")
  -- (e) Copy effects copy the Max speed static ability and check the copy's controller's speed
  let gCp0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let oppBearId := (namedPermanent gCp0 "Grizzly Bears").id
  let gCp1 := gCp0.createEffect (.copy oppBearId msKeywordCard)
  let copyChecksOwnControllerSpeed := !gCp1.hasFlying (gCp1.object! oppBearId) &&
    (msSetSpeed gCp1 ⟨1⟩ 4).hasFlying ((msSetSpeed gCp1 ⟨1⟩ 4).object! oppBearId)
  -- (f) Quoted `Max speed —` on Equipment (flying, `cantHaveKeywords`, and linked mana-spent trigger)
  let gQ0 := withWhiteMana (addPermanent (addPermanent msMain msQuotedGrantEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let qEqId := (namedPermanent gQ0 "Speed Harness").id
  let qBearId := (namedPermanent gQ0 "Grizzly Bears").id
  let gQEq := Idle.settle (mustApply (mustApply (mustApply gQ0 ⟨0⟩ (.activate qEqId 0)) ⟨0⟩ (.target (.permanent qBearId))) ⟨0⟩ .pay) 20
  let quotedOff := !gQEq.hasFlying (gQEq.object! qBearId)
  let quotedOn := (msSetSpeed gQEq ⟨0⟩ 4).hasFlying ((msSetSpeed gQEq ⟨0⟩ 4).object! qBearId)
  let hexBear := fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gQC0 := withWhiteMana (addPermanent (addPermanent (addPermanent msMain msQuotedCantHaveEquipCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 2
  let qcEqId := (namedPermanent gQC0 "Beacon Speed Harness").id
  let qcBearId := (namedPermanent gQC0 "Grizzly Bears").id
  let qcHexId := (namedPermanent gQC0 "Hex Bear").id
  let gQCEq := Idle.settle (mustApply (mustApply (mustApply gQC0 ⟨0⟩ (.activate qcEqId 0)) ⟨0⟩ (.target (.permanent qcBearId))) ⟨0⟩ .pay) 20
  let quotedCantHaveOff := gQCEq.hasHexproof (gQCEq.object! qcHexId)
  let quotedCantHaveOn := !(msSetSpeed gQCEq ⟨0⟩ 4).hasHexproof ((msSetSpeed gQCEq ⟨0⟩ 4).object! qcHexId)
  let sproutSpell := fromOracle ["Sprout Pulse", "{G}", "Sorcery", "You gain 1 life."]
  let gQM0 := msNextMainOf (addPermanent (addPermanent msMain msQuotedManaSpentEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gQM0 := withWhiteMana (emptyHand gQM0 ⟨0⟩) ⟨0⟩ 1
  let qmEqId := (namedPermanent gQM0 "Wellspring Speed Harness").id
  let qmBearId := (namedPermanent gQM0 "Grizzly Bears").id
  let gQMEq := Idle.settle (mustApply (mustApply (mustApply gQM0 ⟨0⟩ (.activate qmEqId 0)) ⟨0⟩ (.target (.permanent qmBearId))) ⟨0⟩ .pay) 20
  let quotedManaOff := (gQMEq.manaAbilityDefs (gQMEq.object! qmBearId)).isEmpty &&
    (gQMEq.triggeredAbilities (gQMEq.object! qmBearId)).isEmpty
  let gQM4 := addToHand (msSetSpeed gQMEq ⟨0⟩ 4) sproutSpell ⟨0⟩
  let sproutId := (handCardNamed gQM4 ⟨0⟩ "Sprout Pulse").id
  let gQMTapped := mustApply gQM4 ⟨0⟩ (.activateManaAbility qmBearId 0 #[.colored .green])
  let gQMCast := Idle.settle (mustApply (mustApply gQMTapped ⟨0⟩ (.cast sproutId)) ⟨0⟩ .pay) 40
  let quotedManaOn := (gQM4.manaAbilityDefs (gQM4.object! qmBearId)).size == 1 &&
    (gQM4.triggeredAbilities (gQM4.object! qmBearId)).size == 1 &&
    (gQMCast.player ⟨0⟩).hand.size == 1
  p0HasMana && p1NoSpeedNoMana && p1Speed4HasMana &&
    phasedOutOk && phasedInOk && lostOk && recOk &&
    tsBeforeBlanketNoFly && tsAfterBlanketHasFly &&
    copyChecksOwnControllerSpeed &&
    quotedOff && quotedOn && quotedCantHaveOff && quotedCantHaveOn &&
    quotedManaOff && quotedManaOn

/-! ### 8. Additional Non-Battlefield & Emblem Edge Cases (Suspend, Shuffle Replacement, Dual Cycle Triggers, Command-Zone Emblems) -/

private def msSuspendCard : CardDef :=
  fromOracle [
    "Delayed Drift", "{3}{U}", "Sorcery",
    "Draw two cards.",
    "Max speed — Suspend 2—{U}"
  ]

private def msShuffleReplCard : CardDef :=
  fromOracle [
    "Looping Racer", "{2}{U}", "Sorcery",
    "Draw a card.",
    "Max speed — If Looping Racer would be put into a graveyard from anywhere, reveal it and shuffle it into its owner's library instead."
  ]

private def msDualCycleTriggerCard : CardDef :=
  fromOracle [
    "Turbo Cyclist", "{2}{U}", "Creature — Human Pilot", "2/2",
    "Cycling {1}",
    "When you cycle Turbo Cyclist, you gain 2 life.",
    "Max speed — When you cycle Turbo Cyclist, draw a card."
  ]

private def msEmblemCard : CardDef :=
  { fromOracle [
      "Max Speed Emblem", "", "Artifact",
      "Max speed — Creatures you control get +1/+1.",
      "Max speed — Creatures you control have flying."
    ] with types := #[] }

private def msEmblemSpellCard : CardDef :=
  fromOracle [
    "Rallying Emblem", "{1}{W}", "Sorcery",
    "You get an emblem with \"Max speed — Creatures you control have vigilance.\""
  ]

#guard
  -- (a) Suspend from hand via `Max speed — Suspend 2—{U}`
  let gSu0 := withBlueMana (addToHand msMain msSuspendCard ⟨0⟩) ⟨0⟩ 1
  let suId := (handCardNamed gSu0 ⟨0⟩ "Delayed Drift").id
  let suspOff := !((msSetSpeed gSu0 ⟨0⟩ 3).suspendCard ⟨0⟩ suId).isOk
  let gSu4 := mustApply (msSetSpeed gSu0 ⟨0⟩ 4) ⟨0⟩ (.suspend suId)
  let suspOn := gSu4.objects.any (fun o => o.zone == .exile && o.name == "Delayed Drift" && o.status.time == 2)
  -- (b) Shuffle-into-library replacement from non-battlefield zone (cast from hand -> resolves from stack)
  let gSh0 := withBlueMana (addToHand msMain msShuffleReplCard ⟨0⟩) ⟨0⟩ 3
  let shId := (handCardNamed gSh0 ⟨0⟩ "Looping Racer").id
  let gSh3 := Idle.settle (mustApply (mustApply (msSetSpeed gSh0 ⟨0⟩ 3) ⟨0⟩ (.cast shId)) ⟨0⟩ .pay) 20
  let shOffAt3 := gSh3.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Looping Racer")
  let gSh4 := Idle.settle (mustApply (mustApply (msSetSpeed gSh0 ⟨0⟩ 4) ⟨0⟩ (.cast shId)) ⟨0⟩ .pay) 20
  let shOnAt4 := !gSh4.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Looping Racer") &&
    gSh4.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Looping Racer")
  -- (c) Dual printed + `Max speed —` cycle trigger: speed 3 fires printed only; speed 4 fires both
  let gDc0 := withBlueMana (addToHand msMain msDualCycleTriggerCard ⟨0⟩) ⟨0⟩ 1
  let dcId := (handCardNamed gDc0 ⟨0⟩ "Turbo Cyclist").id
  let gDc3 := Idle.settle (mustApply (mustApply (msSetSpeed gDc0 ⟨0⟩ 3) ⟨0⟩ (.activate dcId 0)) ⟨0⟩ .pay) 20
  let dcAt3 := (gDc3.player ⟨0⟩).life == 22 && (gDc3.player ⟨0⟩).hand.size == 1
  let gDc4 := Idle.settle (mustApply (mustApply (msSetSpeed gDc0 ⟨0⟩ 4) ⟨0⟩ (.activate dcId 0)) ⟨0⟩ .pay) 20
  let dcAt4 := (gDc4.player ⟨0⟩).life == 22 && (gDc4.player ⟨0⟩).hand.size == 2
  -- (d) Command-zone emblem with `Max speed —` static abilities (CR 114.4 + CR 702.178)
  let (gEm0, _) := (addPermanent msMain grizzlyBears ⟨0⟩ ⟨0⟩).allocObject msEmblemCard ⟨0⟩ .command (some ⟨0⟩)
  let emBearId := (namedPermanent gEm0 "Grizzly Bears").id
  let gEm3 := msSetSpeed gEm0 ⟨0⟩ 3
  let emOff := gEm3.power (gEm3.object! emBearId) == 2 && !gEm3.hasFlying (gEm3.object! emBearId)
  let gEm4 := msSetSpeed gEm0 ⟨0⟩ 4
  let emOn := gEm4.power (gEm4.object! emBearId) == 3 && gEm4.hasFlying (gEm4.object! emBearId)
  -- (e) Emblem created by resolving `"You get an emblem with \"Max speed — ...\""`
  let gES0 := withWhiteMana (addToHand (addPermanent msMain grizzlyBears ⟨0⟩ ⟨0⟩) msEmblemSpellCard ⟨0⟩) ⟨0⟩ 2
  let esBearId := (namedPermanent gES0 "Grizzly Bears").id
  let esId := (handCardNamed gES0 ⟨0⟩ "Rallying Emblem").id
  let gESRes := Idle.settle (mustApply (mustApply gES0 ⟨0⟩ (.cast esId)) ⟨0⟩ .pay) 20
  let esOff := !(msSetSpeed gESRes ⟨0⟩ 3).hasVigilance ((msSetSpeed gESRes ⟨0⟩ 3).object! esBearId)
  let esOn := (msSetSpeed gESRes ⟨0⟩ 4).hasVigilance ((msSetSpeed gESRes ⟨0⟩ 4).object! esBearId)
  -- (f) CR 704.5aa: graveyard-active continuous static granting Start your engines! still sets speed 1 on SBA check
  let gySyeCard : CardDef :=
    { name := "Graveyard Ignition"
      types := #[.creature]
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      staticAbilities := #[
        .continuous
          (some (.exists (.inZones { zones := #[.graveyard], owner := .ofPlayer .you } (.sameAs .this))))
          { zones := { zones := #[.battlefield], owner := .any }, pred := .all #[.hasType .creature, .controlledBy .you] }
          (.grantKeywords #[.startYourEngines])
      ] }
  let gGySye0 := addPermanent (addToGraveyard msMain gySyeCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gGySye1 := gGySye0.checkSBA
  let gySyeOk := (gGySye0.player ⟨0⟩).speed.isNone &&
    (gGySye1.player ⟨0⟩).speed == some 1 &&
    gGySye1.events.any (fun e =>
      match e.change with
      | .rules (.player (.speedSet p 1)) => p == ⟨0⟩
      | _ => false)
  suspOff && suspOn && shOffAt3 && shOnAt4 && dcAt3 && dcAt4 && emOff && emOn && esOff && esOn && gySyeOk

end Mtg.Engine.Tests
