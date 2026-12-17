import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Surge (CR 702.117)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.117** (sole subrule **CR 702.117a**):

1. **Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - All 11 official Gatherer *Oath of the Gatewatch* (OGW) Surge cards verified verbatim
     against Gatherer (*Boulder Salvo*, *Comparative Analysis*, *Containment Membrane*,
     *Crush of Tentacles*, *Fall of the Titans*, *Goblin Freerunner*, *Grip of the Roil*,
     *Jwar Isle Avenger*, *Overwhelming Denial*, *Reckless Bushwhacker*, *Tyrant of Valakut*),
     both with and without reminder text
   - Synthetic cards covering `{0}`, hybrid, Phyrexian, `{X}` mana & non-mana costs, arbitrary
     non-mana/mixed costs (life, return permanent, sacrifice, discard, mill), static spell grants
     (`"Goblin spells you cast have surge {R}"`, `"Spells you cast have surge {U}"`),
     `CastContextPred.surgePaid` phrasings, and `"with surge"` / `"without surge"` predicates
   - `ParamKeywordTag.surge`, `Keyword.surge`, `KeywordAbility.surgeCosts` / `hasSurge`,
     `CardDef.surgeCosts` / `hasSurge`, `KeywordAbility.expand`, `Deck.keywordColors` CR 903.4
     Commander color identity, CR 612.2 `HasTextChange` functoriality, and negative parse guards
2. **Core CR 702.117a Spell-Cast Condition Matrix**:
   - Unmet on a fresh turn (no prompt, `hasGameStatePriorityAction` false when only surge mana
     available, printed cost required)
   - Met after casting another spell that resolved, was countered, or is still on the stack
     (official Gatherer ruling 2016-01-22)
   - Met when recasting the same card after it returned to hand (CR 400.7 new object identity)
   - Met on an opponent's turn after casting another instant earlier that turn; resets on the
     next turn
   - Exclusions: opponent's spell cast, land play (CR 305.1), activated mana & non-mana
     abilities (CR 602.2), uncast stack copy (CR 707.10), and CR 734.1 illegal-cast reversal
     (in Section 6)
   - Timing invariance: Surge does not grant Flash to sorceries or creatures
3. **Iconic Official Gatherer Surge Cards & Official Rulings**:
   - *Reckless Bushwhacker* (surged ETB `+1/+0` & Haste to other creatures you control while
     self stays `2/1`; normal cast no trigger; blinked/non-cast and *Clone* no trigger;
     bounced-and-recast normally CR 400.7 no trigger; mid-stack removal LKI still resolves)
   - *Tyrant of Valakut* (surged ETB 3 damage to any target vs. normal cast no trigger)
   - *Crush of Tentacles* (surged bounces all nonland permanents leaving lands untouched then
     creates `8/8` blue Octopus token; normal cast creates no token; CR 707.10 stack copy of
     surged *Crush of Tentacles* also counts as surged per Gatherer ruling 2016-01-22)
   - *Fall of the Titans* (`{X}{X}{R}` with `Surge {X}{R}`: choosing `X = 4` pays `{4}{R}`,
     deals 4 damage to each of two targets, and has stack mana value `9` per CR 202.3e and
     Gatherer ruling 2016-01-22; `X = 0` pays `{R}` with MV `1`; normal cast pays `{X}{X}{R}`)
   - *Overwhelming Denial* (surged `{U}{U}` in response to own spell on stack, uncounterable),
     *Containment Membrane* (surged `{U}` Aura keeping enchanted creature tapped through untap),
     and *Boulder Salvo* (surged `{1}{R}` dealing 4 damage while preserving stack MV `5` per
     CR 202.3 and Gatherer ruling 2016-01-22)
4. **Advanced Rules, Non-Mana Costs, Zones, Exclusivity, Layers, Multiplayer & Determinism**:
   - CR 107.3b printed-`{X}` reset when Surge cost has no `{X}`, late `chooseX` for mana `{X}`
     and non-mana `Pay X life` Surge costs on non-`{X}` spells
   - Non-mana/mixed Surge costs (`{0}`, hybrid, Phyrexian, life, sacrifice, discard, return
     permanent, CR 601.2h phase-2 mill with CR 701.17b short-library guard, fail-closed CR 118.3)
   - Static spell grants, multi-cost `OptionChoiceKind.surgeCost` choice & identical-cost dedup
   - Non-hand zones (Command Zone with CR 903.8 `{2}` commander tax, clean exile & graveyard
     play permissions) and Adventure subface isolation
   - CR 118.9a exclusivity (forced free cast, Flashback, Escape), CR 118.6a no-mana-cost
     Suspend card granted Surge, CR 601.2f cost increases/reductions, and CR 118.9d Kicker +
     Surge coexistence
   - Layers 3 & 6 (`HasTextChange` on non-mana Surge cost & static grant, wildcard & selective
     `loseKeywords`, `cantHaveKeywords`, `Max speed —` CR 702.178a–b castable-zone scope,
     `"with"` / `"without surge"` predicates)
   - CR 734.1 illegal-cast reversal
   - Multiplayer: Two-Headed Giant teammate spell unlocking Surge while opposing team spells do
     not (CR 702.117a / 102.3 / 810.5); 3-player FFA opponent isolation & CR 800.4a departure
     mid-`.surgeCost` prompt
   - `Agent.choose` handling `.chooseAlternativeCast _ .surge` and `.surgeCost`, and
     `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Surge

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def sgMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def sgRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def sgIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def sgPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def sgInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def sgWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def sgWithC (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

private def sgAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (tapped : Bool := false)
    (summoningSick : Bool := false) : Game :=
  (g.allocObject card owner .battlefield (some controller)
    (status := { tapped, summoningSick })).1

-- Verbatim official Gatherer *Oath of the Gatewatch* (OGW) Surge fixtures

private def sgBoulderSalvo : CardDef :=
  fromOracle [
    "Boulder Salvo",
    "{4}{R}",
    "Sorcery",
    "Surge {1}{R} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Boulder Salvo deals 4 damage to target creature."
  ]

private def sgComparativeAnalysis : CardDef :=
  fromOracle [
    "Comparative Analysis",
    "{3}{U}",
    "Instant",
    "Surge {2}{U} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Target player draws two cards."
  ]

private def sgContainmentMembrane : CardDef :=
  fromOracle [
    "Containment Membrane",
    "{2}{U}",
    "Enchantment — Aura",
    "Surge {U} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Enchant creature",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

private def sgCrushOfTentacles : CardDef :=
  fromOracle [
    "Crush of Tentacles",
    "{4}{U}{U}",
    "Sorcery",
    "Surge {3}{U}{U} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Return all nonland permanents to their owners' hands. If this spell's surge cost was paid, create an 8/8 blue Octopus creature token."
  ]

private def sgFallOfTheTitans : CardDef :=
  fromOracle [
    "Fall of the Titans",
    "{X}{X}{R}",
    "Instant",
    "Surge {X}{R} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Fall of the Titans deals X damage to each of up to two targets."
  ]

private def sgGoblinFreerunner : CardDef :=
  fromOracle [
    "Goblin Freerunner",
    "{3}{R}",
    "Creature — Goblin Warrior Ally",
    "3/2",
    "Surge {1}{R} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

private def sgGripOfTheRoil : CardDef :=
  fromOracle [
    "Grip of the Roil",
    "{2}{U}",
    "Instant",
    "Surge {1}{U} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Tap target creature. It doesn't untap during its controller's next untap step.",
    "Draw a card."
  ]

private def sgJwarIsleAvenger : CardDef :=
  fromOracle [
    "Jwar Isle Avenger",
    "{4}{U}",
    "Creature — Sphinx",
    "3/3",
    "Surge {2}{U} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Flying"
  ]

private def sgOverwhelmingDenial : CardDef :=
  fromOracle [
    "Overwhelming Denial",
    "{2}{U}{U}",
    "Instant",
    "Surge {U}{U} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "This spell can't be countered.",
    "Counter target spell."
  ]

private def sgRecklessBushwhacker : CardDef :=
  fromOracle [
    "Reckless Bushwhacker",
    "{2}{R}",
    "Creature — Goblin Warrior Ally",
    "2/1",
    "Surge {1}{R} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Haste",
    "When this creature enters, if its surge cost was paid, other creatures you control get +1/+0 and gain haste until end of turn."
  ]

private def sgTyrantOfValakut : CardDef :=
  fromOracle [
    "Tyrant of Valakut",
    "{5}{R}{R}",
    "Creature — Dragon",
    "5/4",
    "Surge {3}{R}{R} (You may cast this spell for its surge cost if you or a teammate has cast another spell this turn.)",
    "Flying",
    "When this creature enters, if its surge cost was paid, it deals 3 damage to any target."
  ]

-- Synthetic helper fixtures (clearly marked synthetic)

private def sgCheapEnabler : CardDef :=
  fromOracle [
    "Synthetic Surge Spark",
    "{0}",
    "Instant",
    "You gain 1 life."
  ]

private def sgBear : CardDef :=
  fromOracle [
    "Synthetic Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def sgHillGiant : CardDef :=
  fromOracle [
    "Synthetic Hill Giant",
    "{3}{R}",
    "Creature — Giant",
    "3/3"
  ]

private def sgCounterspell : CardDef :=
  fromOracle [
    "Synthetic Counterspell",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def sgTwincast : CardDef :=
  fromOracle [
    "Synthetic Spell Copier",
    "{U}{U}",
    "Instant",
    "Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

private def sgBounce : CardDef :=
  fromOracle [
    "Synthetic Unsummon",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def sgKill : CardDef :=
  fromOracle [
    "Synthetic Murder",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def sgGoblinSurgeGrant : CardDef :=
  fromOracle [
    "Synthetic Goblin Surge Lord",
    "{1}{R}",
    "Creature — Goblin Shaman",
    "2/2",
    "Goblin spells you cast have surge {R}."
  ]

private def sgAllSpellSurgeGrant : CardDef :=
  fromOracle [
    "Synthetic Universal Surge Conduit",
    "{2}{U}",
    "Artifact",
    "Spells you cast have surge {U}."
  ]

/-- Cast and resolve `sgCheapEnabler` for `p` so `p` (and `p`'s team) has cast another spell this turn. -/
private def sgCastEnabler (g : Game) (p : PlayerId) : Game := Id.run do
  let g0 := sgPassTo g p
  let g1 := addToHand g0 sgCheapEnabler p
  let cid := (handCardNamed g1 p sgCheapEnabler.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g2 := if g2.pending == .activateManaAbilities p then mustApply g2 p .pay else g2
  let mut cur := g2
  for _ in [0:12] do
    if cur.stack.isEmpty || cur.pending != .none || cur.over then break
    match cur.actor with
    | some a => cur := mustApply cur a .pass
    | none => break
  return cur

-- =============================================================================
-- 1. Parser, AST, Color Identity, Text Changes, Negative Guards, & Round-Trips
-- =============================================================================

#guard
  let ogwCards : Array CardDef := #[
    sgBoulderSalvo, sgComparativeAnalysis, sgContainmentMembrane, sgCrushOfTentacles,
    sgFallOfTheTitans, sgGoblinFreerunner, sgGripOfTheRoil, sgJwarIsleAvenger,
    sgOverwhelmingDenial, sgRecklessBushwhacker, sgTyrantOfValakut
  ]
  let allOgwOk := ogwCards.all fun c =>
    sgRoundtripOk c && c.hasSurge && c.surgeCosts.size == 1 &&
      c.keywords.any (fun k => k.matchesTag (.param .surge))
  let noReminder : CardDef :=
    fromOracle [
      "Boulder Salvo",
      "{4}{R}",
      "Sorcery",
      "Surge {1}{R}",
      "Boulder Salvo deals 4 damage to target creature."
    ]
  let noReminderEq := noReminder == sgBoulderSalvo
  -- Synthetic cost variants: {0}, hybrid, Phyrexian, {X}, non-mana/mixed, static grant, predicates
  let synthZero : CardDef := fromOracle ["Synthetic Zero Surge", "{3}{R}", "Sorcery", "Surge {0}", "Draw a card."]
  let synthHyb : CardDef := fromOracle ["Synthetic Hybrid Surge", "{3}{U}{R}", "Instant", "Surge {U/R}", "Draw a card."]
  let synthPhyr : CardDef := fromOracle ["Synthetic Phyrexian Surge", "{3}{R}", "Instant", "Surge {R/P}", "Draw a card."]
  let synthLife : CardDef := fromOracle ["Synthetic Life Surge", "{3}{B}", "Sorcery", "Surge—{B}, Pay 2 life.", "Draw a card."]
  let synthBounce : CardDef := fromOracle ["Synthetic Bounce Surge", "{3}{U}", "Instant", "Surge—Return a blue creature you control to its owner's hand.", "Draw a card."]
  let synthSac : CardDef := fromOracle ["Synthetic Sac Surge", "{3}{B}", "Sorcery", "Surge—Sacrifice a creature.", "Draw a card."]
  let synthDisc : CardDef := fromOracle ["Synthetic Disc Surge", "{3}{R}", "Sorcery", "Surge—Discard a card.", "Draw a card."]
  let synthMill : CardDef := fromOracle ["Synthetic Mill Surge", "{3}{U}", "Sorcery", "Surge—Mill two cards.", "Draw a card."]
  let synthXLife : CardDef := fromOracle ["Synthetic X Life Surge", "{4}{B}", "Sorcery", "Surge—Pay X life.", "Target player loses X life."]
  let synthWithPred : CardDef := fromOracle ["Synthetic Surge Watcher", "{2}{R}", "Creature — Goblin", "2/2", "Creatures you control with surge get +1/+1."]
  let synthWithoutPred : CardDef := fromOracle ["Synthetic Non-Surge Watcher", "{2}{R}", "Creature — Goblin", "2/2", "Creatures you control without surge get +1/+1."]
  let synthThatPaid : CardDef := fromOracle ["Synthetic That Surge Paid", "{2}{U}", "Creature — Wizard", "2/2", "Whenever you cast a spell, if that spell's surge cost was paid, draw a card."]
  let synthsOk :=
    [synthZero, synthHyb, synthPhyr, synthLife, synthBounce, synthSac, synthDisc, synthMill,
      synthXLife, sgGoblinSurgeGrant, sgAllSpellSurgeGrant, synthWithPred, synthWithoutPred,
      synthThatPaid].all sgRoundtripOk
  -- Keyword tag, expand, Commander color identity (CR 903.4), and CR 612.2 HasTextChange
  let redCost : CostSpec := CostSpec.ofMana { symbols := #[.colored .red] }
  let tagOk :=
    ParamKeywordTag.ofOracle? "surge" == some .surge &&
    ParamKeywordTag.surge.oracleName == "surge" &&
    Keyword.surge redCost == .surge redCost
  let exp := KeywordAbility.expand (.surge redCost)
  let expandOk :=
    exp.alternativeCosts.size == 1 &&
    exp.staticAbilities.isEmpty && exp.triggeredAbilities.isEmpty &&
    exp.activatedAbilities.isEmpty && exp.specialActions.isEmpty &&
    exp.additionalCosts.isEmpty && exp.spellInstructions.isEmpty &&
    (exp.alternativeCosts[0]?.bind (·.keywordTag?)) == some .surge
  let colorlessBlueSurge : CardDef :=
    fromOracle ["Synthetic Colorless Surge", "{4}", "Artifact", "Surge {U}"]
  let colorIdOk :=
    faceFullColorIdentity colorlessBlueSurge == ColorSet.singleton .blue
  let tcKw :=
    synthBounce.keywords.map (HasTextChange.applyTextChanges #[.replaceColorWord .blue .red])
  let tcChanged : CardDef := { synthBounce with keywords := tcKw }
  let textChangeOk :=
    tcChanged.renderFullOracle.contains "red" && !tcChanged.renderFullOracle.contains "blue"
  -- Negative parse guards: malformed bare "Surge" / "Surge—" must NOT parse cleanly as surge,
  -- and card names containing "Surge" must NOT falsely produce KeywordAbility.surge.
  let badBare := parseOracleCard "Synthetic Bad Surge\n{2}{R}\nSorcery\nSurge"
  let badDash := parseOracleCard "Synthetic Bad Dash Surge\n{2}{R}\nSorcery\nSurge—"
  let badBareOk := match badBare with | .ok c => !c.hasSurge | .error _ => true
  let badDashOk := match badDash with | .ok c => !c.hasSurge | .error _ => true
  let nameNotKw : CardDef :=
    fromOracle ["Voltage Surge", "{R}", "Instant", "Voltage Surge deals 2 damage to target creature or planeswalker."]
  let nameGuardOk := !nameNotKw.hasSurge && sgRoundtripOk nameNotKw
  allOgwOk && noReminderEq && synthsOk && tagOk && expandOk && colorIdOk && textChangeOk &&
    badBareOk && badDashOk && nameGuardOk

-- =============================================================================
-- 2. Core CR 702.117a Spell-Cast Condition Matrix
-- =============================================================================

#guard
  -- (a) Fresh turn: surgeConditionMet = false; priority action false with only {1}{R};
  --     casting Boulder Salvo with {4}{R} does NOT offer Surge prompt.
  let g0 := addPermanent sgMain sgHillGiant ⟨1⟩ ⟨1⟩
  let gOnlySurgeMana := addToHand (sgWithC (withMana g0 ⟨0⟩ .red 1) ⟨0⟩ 1) sgBoulderSalvo ⟨0⟩
  let noPrioBefore := !gOnlySurgeMana.hasGameStatePriorityAction ⟨0⟩ && !g0.surgeConditionMet ⟨0⟩
  let gFullMana := addToHand (sgWithC (withMana g0 ⟨0⟩ .red 1) ⟨0⟩ 4) sgBoulderSalvo ⟨0⟩
  let gCastNoSurge := mustApply gFullMana ⟨0⟩ (.cast (handCardNamed gFullMana ⟨0⟩ "Boulder Salvo").id)
  let noPromptBefore := gCastNoSurge.pending == .chooseTargets ⟨0⟩
  -- (b) After casting another spell that resolved: surgeConditionMet = true,
  --     priority action true with only {1}{R}, choosing Surge pays {1}{R}, declining pays {4}{R}.
  let gAfter := sgCastEnabler g0 ⟨0⟩
  let gAfterOnly := addToHand (sgWithC (withMana gAfter ⟨0⟩ .red 1) ⟨0⟩ 1) sgBoulderSalvo ⟨0⟩
  let prioAfter := gAfterOnly.surgeConditionMet ⟨0⟩ && gAfterOnly.hasGameStatePriorityAction ⟨0⟩
  let gCast1 := mustApply gAfterOnly ⟨0⟩ (.cast (handCardNamed gAfterOnly ⟨0⟩ "Boulder Salvo").id)
  let offeredSurge := gCast1.pending == .chooseAlternativeCast ⟨0⟩ .surge
  let gChooseYes := mustApply gCast1 ⟨0⟩ (.announceAlternativeCast true)
  let giantId := (namedPermanent gChooseYes "Synthetic Hill Giant").id
  let gPaid := mustApply (mustApply gChooseYes ⟨0⟩ (.targets #[.permanent giantId])) ⟨0⟩ .pay
  let stackMv5 :=
    match gPaid.stack.back?.bind (fun e => gPaid.findObject? e.objectId) with
    | some sp => gPaid.objectManaValue sp == 5 -- CR 202.3 / Gatherer ruling: printed {4}{R} = 5
    | none => false
  let gResolved := Idle.settle (passBoth gPaid) 40
  let surgeCastOk :=
    offeredSurge && stackMv5 &&
    !onBattlefield gResolved "Synthetic Hill Giant" &&
    (gResolved.player ⟨0⟩).manaPool.red == 0 && (gResolved.player ⟨0⟩).manaPool.colorless == 0
  -- Declining Surge pays printed {4}{R}
  let gDecl0 := addToHand (sgWithC (withMana gAfter ⟨0⟩ .red 1) ⟨0⟩ 4) sgBoulderSalvo ⟨0⟩
  let gDecl1 := mustApply gDecl0 ⟨0⟩ (.cast (handCardNamed gDecl0 ⟨0⟩ "Boulder Salvo").id)
  let gDecl2 := mustApply gDecl1 ⟨0⟩ (.announceAlternativeCast false)
  let gDecl3 := mustApply (mustApply gDecl2 ⟨0⟩ (.targets #[.permanent giantId])) ⟨0⟩ .pay
  let declPaidPrinted :=
    (gDecl3.player ⟨0⟩).manaPool.red == 0 && (gDecl3.player ⟨0⟩).manaPool.colorless == 0
  -- (c) Countered earlier spell still satisfies Surge (Gatherer ruling 2016-01-22)
  let gCnt0 := addToHand (addToHand (withMana g0 ⟨1⟩ .blue 2) sgCheapEnabler ⟨0⟩) sgCounterspell ⟨1⟩
  let gCnt1 := mustApply gCnt0 ⟨0⟩ (.cast (handCardNamed gCnt0 ⟨0⟩ sgCheapEnabler.name).id)
  let sparkStackId := gCnt1.stack.back!.objectId
  let gCnt2 := mustApply gCnt1 ⟨0⟩ .pass
  let gCnt3 := mustApply (mustApply (mustApply gCnt2 ⟨1⟩
    (.cast (handCardNamed gCnt2 ⟨1⟩ sgCounterspell.name).id)) ⟨1⟩
    (.targets #[.card sparkStackId])) ⟨1⟩ .pay
  let gCntDone := Idle.settle (passBoth gCnt3) 40
  let counteredUnlocks := gCntDone.surgeConditionMet ⟨0⟩ && gCntDone.surgeConditionMet ⟨1⟩
  -- (d) Earlier spell STILL ON THE STACK unlocks instant Surge (Gatherer ruling 2016-01-22)
  let gStk0 := addToHand (addToHand (withMana g0 ⟨0⟩ .blue 3) sgCheapEnabler ⟨0⟩) sgComparativeAnalysis ⟨0⟩
  let gStk1 := mustApply gStk0 ⟨0⟩ (.cast (handCardNamed gStk0 ⟨0⟩ sgCheapEnabler.name).id)
  let gStk2 := mustApply gStk1 ⟨0⟩ (.cast (handCardNamed gStk1 ⟨0⟩ "Comparative Analysis").id)
  let stillOnStackUnlocks :=
    gStk1.stack.size == 1 && gStk1.surgeConditionMet ⟨0⟩ &&
    gStk2.pending == .chooseAlternativeCast ⟨0⟩ .surge
  -- (e) Recasting the SAME card after bouncing it to hand unlocks Surge (CR 400.7)
  let gRec0 := addToHand (addToHand (withMana g0 ⟨0⟩ .red 3) sgRecklessBushwhacker ⟨0⟩) sgBounce ⟨0⟩
  let gRec1 := mustApply (mustApply gRec0 ⟨0⟩ (.cast (handCardNamed gRec0 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩ .pay
  let gRec2 := withMana (Idle.settle (passBoth gRec1) 40) ⟨0⟩ .blue 1
  let bwId := (namedPermanent gRec2 "Reckless Bushwhacker").id
  let gRec3 := mustApply (mustApply (mustApply gRec2 ⟨0⟩
    (.cast (handCardNamed gRec2 ⟨0⟩ sgBounce.name).id)) ⟨0⟩ (.targets #[.permanent bwId])) ⟨0⟩ .pay
  let gRec4 := withMana (Idle.settle (passBoth gRec3) 40) ⟨0⟩ .red 2
  let gRec5 := mustApply gRec4 ⟨0⟩ (.cast (handCardNamed gRec4 ⟨0⟩ "Reckless Bushwhacker").id)
  let recastSameCardUnlocks := gRec5.pending == .chooseAlternativeCast ⟨0⟩ .surge
  -- (f) Next-turn reset: spell cast on turn N does NOT unlock Surge on turn N+1;
  --     casting on opponent's turn after casting another instant on that same turn DOES unlock Surge.
  let gNextTurn := skipTo (skipTo gAfter .end 80) .precombatMain 80
  let nextTurnReset := gNextTurn.turnNumber > gAfter.turnNumber && !gNextTurn.surgeConditionMet ⟨0⟩
  let gOppTurn0 := sgPassTo gNextTurn ⟨0⟩
  let gOppTurn1 := sgCastEnabler gOppTurn0 ⟨0⟩
  let oppTurnInstantOk :=
    gOppTurn1.activePlayer == ⟨1⟩ && gOppTurn1.surgeConditionMet ⟨0⟩ && !gOppTurn1.surgeConditionMet ⟨1⟩
  -- (g) Exclusions: opponent cast, land play (CR 305.1), activated ability (CR 602.2),
  --     uncast stack copy (CR 707.10), and sorcery timing invariance!
  let gOppCast := sgCastEnabler (sgPassTo g0 ⟨1⟩) ⟨1⟩
  let oppExcluded := !gOppCast.surgeConditionMet ⟨0⟩ && gOppCast.surgeConditionMet ⟨1⟩
  let gLand0 := addToHand g0 mountain ⟨0⟩
  let gLand1 := mustApply gLand0 ⟨0⟩ (.playLand (handCardNamed gLand0 ⟨0⟩ "Mountain").id)
  let mtnId := (namedPermanent gLand1 "Mountain").id
  let gManaAct := mustApply gLand1 ⟨0⟩ (.tapForMana mtnId (.colored .red))
  let landExcluded := !gLand1.surgeConditionMet ⟨0⟩ && !gManaAct.surgeConditionMet ⟨0⟩
  let pingCard : CardDef :=
    fromOracle ["Synthetic Tapper", "{R}", "Creature — Goblin", "1/1", "{T}: Target player gains 1 life."]
  let gAct0 := addPermanent g0 pingCard ⟨0⟩ ⟨0⟩
  let tapperId := (namedPermanent gAct0 "Synthetic Tapper").id
  let gAct1 := mustApply (mustApply gAct0 ⟨0⟩ (.activate tapperId 0)) ⟨0⟩
    (.targets #[.player ⟨0⟩])
  let gAct2 := Idle.settle (passBoth gAct1) 40
  let actExcluded := !gAct2.surgeConditionMet ⟨0⟩
  -- Uncast stack copy created for P0 does not count as casting a spell (CR 707.10):
  let copySnap : EventObject := { id := some ⟨999⟩, name := "Copied Spell", types := #[.instant], controller := some ⟨0⟩ }
  let gCopyOnly := g0.record (GameEvent.stackObjectCopied g0.turnNumber ⟨998⟩ copySnap ⟨0⟩
    (cause := .oneShotEffect (source := some ⟨998⟩) (controller := some ⟨0⟩)))
  let stackCopyExcluded := !gCopyOnly.surgeConditionMet ⟨0⟩
  -- Sorcery with Surge still obeys sorcery timing on opponent's turn even when Surge is met!
  let gSorcOpp := addToHand (sgWithC (withMana gOppTurn1 ⟨0⟩ .red 1) ⟨0⟩ 1) sgBoulderSalvo ⟨0⟩
  let sorceryTimingOk :=
    sgIsErr (gSorcOpp.apply ⟨0⟩ (.cast (handCardNamed gSorcOpp ⟨0⟩ "Boulder Salvo").id))
  noPrioBefore && noPromptBefore && prioAfter && surgeCastOk && declPaidPrinted &&
    counteredUnlocks && stillOnStackUnlocks && recastSameCardUnlocks &&
    nextTurnReset && oppTurnInstantOk && oppExcluded && landExcluded && actExcluded &&
    stackCopyExcluded && sorceryTimingOk

-- =============================================================================
-- 3. Iconic Official Gatherer Surge Cards & Official Rulings
-- =============================================================================

#guard
  let gBase := sgCastEnabler sgMain ⟨0⟩
  -- (a) Reckless Bushwhacker:
  --     (i) Surged {1}{R}: enters with Haste, ETB trigger buffs other creature (+1/+0 & Haste)
  --         while Bushwhacker itself remains 2/1!
  let gBw0 := addToHand (sgAddPerm (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 1) sgBear ⟨0⟩ ⟨0⟩ (summoningSick := true)) sgRecklessBushwhacker ⟨0⟩
  let gBw1 := mustApply (mustApply (mustApply gBw0 ⟨0⟩
    (.cast (handCardNamed gBw0 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gBwEnters := Idle.settle (passBoth gBw1) 40
  let bearAfter := namedPermanent gBwEnters "Synthetic Bear"
  let bwAfter := namedPermanent gBwEnters "Reckless Bushwhacker"
  let bwSurgedOk :=
    gBwEnters.power bearAfter == 3 && gBwEnters.toughness bearAfter == 2 &&
    gBwEnters.hasHaste bearAfter &&
    gBwEnters.power bwAfter == 2 && gBwEnters.toughness bwAfter == 1 &&
    gBwEnters.hasHaste bwAfter &&
    (gBwEnters.player ⟨0⟩).manaPool.red == 0 && (gBwEnters.player ⟨0⟩).manaPool.colorless == 0
  --     (ii) Normal cast {2}{R} (declining Surge): NO ETB trigger!
  let gBwNorm0 := addToHand (sgAddPerm (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 2) sgBear ⟨0⟩ ⟨0⟩ (summoningSick := true)) sgRecklessBushwhacker ⟨0⟩
  let gBwNorm1 := mustApply (mustApply (mustApply gBwNorm0 ⟨0⟩
    (.cast (handCardNamed gBwNorm0 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gBwNormDone := Idle.settle (passBoth gBwNorm1) 40
  let bearNorm := namedPermanent gBwNormDone "Synthetic Bear"
  let bwNormalOk :=
    gBwNormDone.power bearNorm == 2 && !gBwNormDone.hasHaste bearNorm
  --     (iii) Non-cast entry (put directly onto battlefield), Clone of surged Bushwhacker,
  --           and bounced-then-cast-normally (CR 400.7): NO trigger!
  let (gDirect0, directBw) := gBase.allocObject sgRecklessBushwhacker ⟨0⟩ (.hand ⟨0⟩) none
  let gDirect1 := sgAddPerm gDirect0 sgBear ⟨0⟩ ⟨0⟩ (summoningSick := true)
  let gDirect2 := Idle.settle ((gDirect1.move directBw.id .battlefield (some ⟨0⟩)).1) 40
  let bwDirectOk := gDirect2.power (namedPermanent gDirect2 "Synthetic Bear") == 2
  -- Clone entering as a copy of surged Reckless Bushwhacker: Clone was NOT cast for Surge -> NO trigger!
  let cloneCard : CardDef := fromOracle [
    "Synthetic Clone", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]
  let gCl0 := addToHand (sgWithC (withMana (sgAddPerm gBwEnters sgHillGiant ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ 3) cloneCard ⟨0⟩
  let gCl1 := mustApply (mustApply gCl0 ⟨0⟩ (.cast (handCardNamed gCl0 ⟨0⟩ "Synthetic Clone").id)) ⟨0⟩ .pay
  let gCl2 := passBoth gCl1
  let gClDone : Game :=
    match gCl2.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      match choices.find? (fun (c : ReplacementId) =>
          c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some bwAfter.id) with
      | some cId => Idle.settle (mustApply gCl2 ⟨0⟩ (.chooseReplacement cId)) 40
      | none => Idle.settle gCl2 40
    | _ => Idle.settle gCl2 40
  let bwCloneNoTriggerOk :=
    (gClDone.battlefield.filter (fun (o : GameObject) => gClDone.name o == "Reckless Bushwhacker")).size == 2 &&
    gClDone.power (namedPermanent gClDone "Synthetic Hill Giant") == (3 : Int)
  -- Bounced-and-recast-normally (CR 400.7): new object does NOT remember prior surged cast!
  let gBr0 := addToHand (withMana gBwEnters ⟨0⟩ .blue 1) sgBounce ⟨0⟩
  let gBr1 := mustApply (mustApply (mustApply gBr0 ⟨0⟩ (.cast (handCardNamed gBr0 ⟨0⟩ sgBounce.name).id))
    ⟨0⟩ (.targets #[.permanent (namedPermanent gBr0 "Reckless Bushwhacker").id])) ⟨0⟩ .pay
  let gBr2 := sgAddPerm (sgWithC (withMana (Idle.settle (passBoth gBr1) 40) ⟨0⟩ .red 1) ⟨0⟩ 2) sgHillGiant ⟨0⟩ ⟨0⟩
  let gBr3 := mustApply (mustApply (mustApply gBr2 ⟨0⟩
    (.cast (handCardNamed gBr2 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gBrDone := Idle.settle (passBoth gBr3) 40
  let bwBounceRecastNormalOk :=
    onBattlefield gBrDone "Reckless Bushwhacker" &&
    gBrDone.power (namedPermanent gBrDone "Synthetic Hill Giant") == 3
  --     (iv) Mid-stack kill of surged Reckless Bushwhacker before ETB trigger resolves:
  --          LKI still confirms surge cost was paid and buffs other creature!
  let gBwKill0 := addToHand (addToHand (sgAddPerm (withMana (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 1) ⟨1⟩ .black 1) sgBear ⟨0⟩ ⟨0⟩ (summoningSick := true)) sgRecklessBushwhacker ⟨0⟩) sgKill ⟨1⟩
  let gBwKill1 := mustApply (mustApply (mustApply gBwKill0 ⟨0⟩
    (.cast (handCardNamed gBwKill0 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gBwKillOnBf := passBoth gBwKill1 -- spell resolves, ETB trigger now on stack!
  let bwLiveId := (namedPermanent gBwKillOnBf "Reckless Bushwhacker").id
  let gBwKill2 := mustApply gBwKillOnBf ⟨0⟩ .pass
  let gBwKill3 := mustApply (mustApply (mustApply gBwKill2 ⟨1⟩
    (.cast (handCardNamed gBwKill2 ⟨1⟩ sgKill.name).id)) ⟨1⟩
    (.targets #[.permanent bwLiveId])) ⟨1⟩ .pay
  let gBwKillDone := Idle.settle (passBoth (Idle.settle (passBoth gBwKill3) 40)) 40
  let bwLkiKillOk :=
    !onBattlefield gBwKillDone "Reckless Bushwhacker" &&
    gBwKillDone.power (namedPermanent gBwKillDone "Synthetic Bear") == 3 &&
    gBwKillDone.hasHaste (namedPermanent gBwKillDone "Synthetic Bear")
  -- (b) Tyrant of Valakut: surged {3}{R}{R} deals 3 damage to opponent; normal {5}{R}{R} does not!
  let gTy0 := addToHand (sgWithC (withMana gBase ⟨0⟩ .red 2) ⟨0⟩ 3) sgTyrantOfValakut ⟨0⟩
  let gTy1 := mustApply (mustApply (mustApply gTy0 ⟨0⟩
    (.cast (handCardNamed gTy0 ⟨0⟩ "Tyrant of Valakut").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTyEtb := passBoth gTy1
  let gTyTgt := mustApply gTyEtb ⟨0⟩ (.targets #[.player ⟨1⟩])
  let gTyDone := Idle.settle (passBoth gTyTgt) 40
  let tyrantSurgedOk :=
    onBattlefield gTyDone "Tyrant of Valakut" &&
    (gTyDone.player ⟨1⟩).life == (gTy0.player ⟨1⟩).life - 3
  let gTyNorm0 := addToHand (sgWithC (withMana gBase ⟨0⟩ .red 2) ⟨0⟩ 5) sgTyrantOfValakut ⟨0⟩
  let gTyNorm1 := mustApply (mustApply (mustApply gTyNorm0 ⟨0⟩
    (.cast (handCardNamed gTyNorm0 ⟨0⟩ "Tyrant of Valakut").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gTyNormDone := Idle.settle (passBoth gTyNorm1) 40
  let tyrantNormalOk :=
    onBattlefield gTyNormDone "Tyrant of Valakut" &&
    (gTyNormDone.player ⟨1⟩).life == (gTyNorm0.player ⟨1⟩).life
  -- (c) Crush of Tentacles:
  --     (i) Surged {3}{U}{U}: bounces all nonland permanents (lands stay!), creates 8/8 blue Octopus token!
  let gCr0 := addToHand (addPermanent (addPermanent (sgWithC (withMana gBase ⟨0⟩ .blue 2) ⟨0⟩ 3) sgBear ⟨1⟩ ⟨1⟩) island ⟨0⟩ ⟨0⟩) sgCrushOfTentacles ⟨0⟩
  let gCr1 := mustApply (mustApply (mustApply gCr0 ⟨0⟩
    (.cast (handCardNamed gCr0 ⟨0⟩ "Crush of Tentacles").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCrDone := Idle.settle (passBoth gCr1) 40
  let octos := gCrDone.battlefield.filter fun o => o.printed.isToken && gCrDone.hasSubtype o .octopus
  let crushSurgedOk :=
    onBattlefield gCrDone "Island" &&
    !onBattlefield gCrDone "Synthetic Bear" &&
    sgInHand gCrDone ⟨1⟩ "Synthetic Bear" &&
    octos.size == 1 &&
    octos.all (fun o => gCrDone.power o == 8 && gCrDone.toughness o == 8 && gCrDone.colors o == ColorSet.singleton .blue)
  --     (ii) Normal {4}{U}{U}: bounces nonland permanents, NO Octopus token!
  let gCrN0 := addToHand (addPermanent (sgWithC (withMana gBase ⟨0⟩ .blue 2) ⟨0⟩ 4) sgBear ⟨1⟩ ⟨1⟩) sgCrushOfTentacles ⟨0⟩
  let gCrN1 := mustApply (mustApply (mustApply gCrN0 ⟨0⟩
    (.cast (handCardNamed gCrN0 ⟨0⟩ "Crush of Tentacles").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gCrNDone := Idle.settle (passBoth gCrN1) 40
  let crushNormalOk :=
    !onBattlefield gCrNDone "Synthetic Bear" &&
    (gCrNDone.battlefield.filter fun o => o.printed.isToken && gCrNDone.hasSubtype o .octopus).isEmpty
  --     (iii) CR 707.10 / Gatherer ruling 2016-01-22: stack copy of surged Crush of Tentacles
  --           also counts as surged -> copy creates an 8/8 Octopus!
  let gCrCp0 := addToHand (addToHand (sgWithC (withMana gBase ⟨0⟩ .blue 4) ⟨0⟩ 3) sgCrushOfTentacles ⟨0⟩) sgTwincast ⟨0⟩
  let gCrCp1 := mustApply (mustApply (mustApply gCrCp0 ⟨0⟩
    (.cast (handCardNamed gCrCp0 ⟨0⟩ "Crush of Tentacles").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let crushStackId := gCrCp1.stack.back!.objectId
  let gCrCp2 := mustApply (mustApply (mustApply gCrCp1 ⟨0⟩
    (.cast (handCardNamed gCrCp1 ⟨0⟩ sgTwincast.name).id)) ⟨0⟩
    (.targets #[.card crushStackId])) ⟨0⟩ .pay
  let gCrCpCopyOnStack := passBoth gCrCp2 -- Twincast resolves, copy of Crush is on top of stack!
  let copyStackId := gCrCpCopyOnStack.stack.back!.objectId
  let copyCountsAsSurged :=
    copyStackId != crushStackId &&
    GameEvent.castForSurge gCrCpCopyOnStack.events copyStackId
  let gCrCpAfterCopy := passBoth gCrCpCopyOnStack -- Copy resolves -> creates 1st Octopus!
  let copyCreatedOcto :=
    (gCrCpAfterCopy.battlefield.filter fun o => o.printed.isToken && gCrCpAfterCopy.hasSubtype o .octopus).size == 1
  -- (d) Fall of the Titans ({X}{X}{R}, Surge {X}{R}):
  --     Choose X = 4, choose Surge -> pays {4}{R} (NOT {8}{R}), deals 4 damage to each of two
  --     targets, AND stack MV = 4 + 4 + 1 = 9 (CR 202.3e / Gatherer ruling 2016-01-22)!
  let gFt0 := addToHand (addPermanent (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 4) sgBear ⟨1⟩ ⟨1⟩) sgFallOfTheTitans ⟨0⟩
  let gFt1 := mustApply gFt0 ⟨0⟩ (.cast (handCardNamed gFt0 ⟨0⟩ "Fall of the Titans").id)
  let gFt2 := mustApply gFt1 ⟨0⟩ (.chooseX 4)
  let gFt3 := mustApply gFt2 ⟨0⟩ (.announceAlternativeCast true)
  let ftBearId := (namedPermanent gFt3 "Synthetic Bear").id
  let gFt4 := mustApply (mustApply gFt3 ⟨0⟩ (.targets #[.player ⟨1⟩, .permanent ftBearId])) ⟨0⟩ .pay
  let ftMv9 :=
    match gFt4.stack.back?.bind (fun e => gFt4.findObject? e.objectId) with
    | some sp => gFt4.objectManaValue sp == 9
    | none => false
  let gFtDone := Idle.settle (passBoth gFt4) 40
  let fallSurgedOk :=
    ftMv9 &&
    (gFtDone.player ⟨0⟩).manaPool.red == 0 && (gFtDone.player ⟨0⟩).manaPool.colorless == 0 &&
    (gFtDone.player ⟨1⟩).life == (gFt0.player ⟨1⟩).life - 4 &&
    !onBattlefield gFtDone "Synthetic Bear"
  --     Fall of the Titans with X = 0 for Surge {X}{R}: pays {R}, stack MV = 1;
  --     Normal cast (declining Surge) with X = 2 pays {4}{R} ({X}{X}{R}) and deals 2 damage!
  let gFtZ0 := addToHand (withMana gBase ⟨0⟩ .red 1) sgFallOfTheTitans ⟨0⟩
  let gFtZ1 := mustApply (mustApply (mustApply (mustApply (mustApply gFtZ0 ⟨0⟩
    (.cast (handCardNamed gFtZ0 ⟨0⟩ "Fall of the Titans").id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .decline) ⟨0⟩ .pay
  let gFtN0 := addToHand (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 4) sgFallOfTheTitans ⟨0⟩
  let gFtN1 := mustApply (mustApply (mustApply (mustApply (mustApply gFtN0 ⟨0⟩
    (.cast (handCardNamed gFtN0 ⟨0⟩ "Fall of the Titans").id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gFtNDone := Idle.settle (passBoth gFtN1) 40
  let fallZeroOk :=
    (match gFtZ1.stack.back?.bind (fun e => gFtZ1.findObject? e.objectId) with
     | some sp => gFtZ1.objectManaValue sp == 1
     | none => false) &&
    (gFtZ1.player ⟨0⟩).manaPool.red == 0 &&
    (gFtNDone.player ⟨0⟩).manaPool.red == 0 && (gFtNDone.player ⟨0⟩).manaPool.colorless == 0 &&
    (gFtNDone.player ⟨1⟩).life == (gFtN0.player ⟨1⟩).life - 2
  -- (e) Overwhelming Denial ({2}{U}{U}, Surge {U}{U}) countering a spell while own spell is on stack,
  --     and Containment Membrane ({2}{U}, Surge {U}) keeping enchanted creature tapped through untap!
  let gOd0 := addToHand (addToHand (addToHand (withMana (withMana sgMain ⟨0⟩ .blue 2) ⟨1⟩ .blue 2) sgCheapEnabler ⟨0⟩) sgOverwhelmingDenial ⟨0⟩) sgCounterspell ⟨1⟩
  let gOd1 := mustApply gOd0 ⟨0⟩ (.cast (handCardNamed gOd0 ⟨0⟩ sgCheapEnabler.name).id)
  let sparkId := gOd1.stack.back!.objectId
  let gOd2 := mustApply gOd1 ⟨0⟩ .pass
  let gOd3 := mustApply (mustApply (mustApply gOd2 ⟨1⟩
    (.cast (handCardNamed gOd2 ⟨1⟩ sgCounterspell.name).id)) ⟨1⟩ (.targets #[.card sparkId])) ⟨1⟩ .pay
  let oppCsId := gOd3.stack.back!.objectId
  let gOd4 := mustApply gOd3 ⟨1⟩ .pass
  let gOd5 := mustApply (mustApply (mustApply (mustApply gOd4 ⟨0⟩
    (.cast (handCardNamed gOd4 ⟨0⟩ "Overwhelming Denial").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.targets #[.card oppCsId])) ⟨0⟩ .pay
  let gOdDone := Idle.settle (passBoth (Idle.settle (passBoth gOd5) 40)) 40
  let denialOk :=
    (gOdDone.player ⟨0⟩).life == (gOd0.player ⟨0⟩).life + 1 &&
    (gOdDone.player ⟨0⟩).manaPool.blue == 0
  let gCm0 := addToHand (sgAddPerm (withMana gBase ⟨0⟩ .blue 1) sgBear ⟨1⟩ ⟨1⟩ (tapped := true)) sgContainmentMembrane ⟨0⟩
  let cmBearId := (namedPermanent gCm0 "Synthetic Bear").id
  let gCm1 := mustApply (mustApply (mustApply (mustApply gCm0 ⟨0⟩
    (.cast (handCardNamed gCm0 ⟨0⟩ "Containment Membrane").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.targets #[.permanent cmBearId])) ⟨0⟩ .pay
  let gCm2 := Idle.settle (passBoth gCm1) 40
  let gCmNext := skipTo (mustApply gCm2 ⟨0⟩ .pass) .precombatMain 80
  let membraneOk :=
    onBattlefield gCmNext "Containment Membrane" &&
    (namedPermanent gCmNext "Synthetic Bear").status.tapped
  bwSurgedOk && bwNormalOk && bwDirectOk && bwCloneNoTriggerOk && bwBounceRecastNormalOk && bwLkiKillOk &&
    tyrantSurgedOk && tyrantNormalOk &&
    crushSurgedOk && crushNormalOk && copyCountsAsSurged && copyCreatedOcto &&
    fallSurgedOk && fallZeroOk && denialOk && membraneOk

-- =============================================================================
-- 4. CR 107.3b `{X}`, Non-Mana/Mixed Surge Costs, & Fail-Closed CR 118.3 / 701.17b
-- =============================================================================

#guard
  let gBase := sgCastEnabler sgMain ⟨0⟩
  -- (a) CR 107.3b: printed `{X}` spell cast for non-`{X}` Surge cost resets `chosenX` to `0`;
  --     non-`{X}` spell cast for mana `{X}` or non-mana `Pay X life` Surge runs late `chooseX`!
  let xPrintedCard : CardDef :=
    fromOracle ["Synthetic X Printed Surge", "{X}{R}", "Sorcery", "Surge {R}", "Target player loses X life."]
  let gXr0 := addToHand (withMana gBase ⟨0⟩ .red 1) xPrintedCard ⟨0⟩
  let gXr1 := mustApply (mustApply (mustApply (mustApply (mustApply gXr0 ⟨0⟩
    (.cast (handCardNamed gXr0 ⟨0⟩ "Synthetic X Printed Surge").id)) ⟨0⟩ (.chooseX 5)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gXrDone := Idle.settle (passBoth gXr1) 40
  let resetXOk := (gXrDone.player ⟨1⟩).life == (gXr0.player ⟨1⟩).life
  -- Late `chooseX` for mana `{X}` Surge on a non-`{X}` spell (CR 202.3: stack MV remains printed 5)
  let lateXManaCard : CardDef :=
    fromOracle ["Synthetic Late X Mana Surge", "{4}{R}", "Sorcery", "Surge {X}{R}", "Target player loses X life."]
  let gLm0 := addToHand (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 3) lateXManaCard ⟨0⟩
  let gLm1 := mustApply (mustApply gLm0 ⟨0⟩
    (.cast (handCardNamed gLm0 ⟨0⟩ "Synthetic Late X Mana Surge").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let lateXManaPrompt := gLm1.pending == .chooseX ⟨0⟩
  let gLm2 := mustApply (mustApply (mustApply gLm1 ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let lateXManaMv5 :=
    match gLm2.stack.back?.bind (fun e => gLm2.findObject? e.objectId) with
    | some sp => gLm2.objectManaValue sp == 5
    | none => false
  let gLmDone := Idle.settle (passBoth gLm2) 40
  let lateXManaOk :=
    lateXManaPrompt && lateXManaMv5 &&
    (gLmDone.player ⟨0⟩).manaPool.red == 0 && (gLmDone.player ⟨0⟩).manaPool.colorless == 0 &&
    (gLmDone.player ⟨1⟩).life == (gLm0.player ⟨1⟩).life - 3
  -- Late `chooseX` for non-mana `Pay X life` Surge on a non-`{X}` spell
  let lateXLifeCard : CardDef :=
    fromOracle ["Synthetic Late X Life Surge", "{4}{B}", "Sorcery", "Surge—Pay X life.", "Target player loses X life."]
  let gLx0 := addToHand gBase lateXLifeCard ⟨0⟩
  let gLx1 := mustApply (mustApply (mustApply (mustApply (mustApply gLx0 ⟨0⟩
    (.cast (handCardNamed gLx0 ⟨0⟩ "Synthetic Late X Life Surge").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.chooseX 3)) ⟨0⟩
    (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gLxDone := Idle.settle (passBoth gLx1) 40
  let lateXLifeOk :=
    (gLxDone.player ⟨0⟩).life == (gLx0.player ⟨0⟩).life - 3 &&
    (gLxDone.player ⟨1⟩).life == (gLx0.player ⟨1⟩).life - 3
  -- (b) Non-mana & mixed Surge costs: {0}, hybrid {U/R}, Phyrexian {R/P}, mixed life, sacrifice,
  --     discard, return permanent, mill + CR 701.17b short-library guard, fail-closed CR 118.3!
  let zeroCard : CardDef := fromOracle ["Synthetic Free Surge", "{5}{R}", "Sorcery", "Surge {0}", "You gain 2 life."]
  let gZ0 := addToHand gBase zeroCard ⟨0⟩
  let gZ1 := mustApply (mustApply gZ0 ⟨0⟩
    (.cast (handCardNamed gZ0 ⟨0⟩ "Synthetic Free Surge").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let gZ1 := if gZ1.pending == .activateManaAbilities ⟨0⟩ then mustApply gZ1 ⟨0⟩ .pay else gZ1
  let gZDone := Idle.settle (passBoth gZ1) 40
  let zeroCostOk := (gZDone.player ⟨0⟩).life == (gZ0.player ⟨0⟩).life + 2
  -- Hybrid {U/R} paid with {U} and with {R}
  let hybCard : CardDef := fromOracle ["Synthetic Hybrid Surge Spell", "{4}{U}", "Sorcery", "Surge {U/R}", "You gain 2 life."]
  let gHyU := Idle.settle (passBoth (mustApply (mustApply (mustApply (addToHand (withMana gBase ⟨0⟩ .blue 1) hybCard ⟨0⟩)
    ⟨0⟩ (.cast (handCardNamed (addToHand (withMana gBase ⟨0⟩ .blue 1) hybCard ⟨0⟩) ⟨0⟩ "Synthetic Hybrid Surge Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let gHyR := Idle.settle (passBoth (mustApply (mustApply (mustApply (addToHand (withMana gBase ⟨0⟩ .red 1) hybCard ⟨0⟩)
    ⟨0⟩ (.cast (handCardNamed (addToHand (withMana gBase ⟨0⟩ .red 1) hybCard ⟨0⟩) ⟨0⟩ "Synthetic Hybrid Surge Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let hybridOk :=
    (gHyU.player ⟨0⟩).life == (gBase.player ⟨0⟩).life + 2 && (gHyU.player ⟨0⟩).manaPool.blue == 0 &&
    (gHyR.player ⟨0⟩).life == (gBase.player ⟨0⟩).life + 2 && (gHyR.player ⟨0⟩).manaPool.red == 0
  -- Phyrexian {R/P} paid with 2 life vs {R}
  let phyrCard : CardDef := fromOracle ["Synthetic Phyrexian Surge Spell", "{4}{R}", "Sorcery", "Surge {R/P}", "You gain 1 life."]
  let gPh0 := addToHand gBase phyrCard ⟨0⟩
  let gPh1 := mustApply (mustApply gPh0 ⟨0⟩ (.cast (handCardNamed gPh0 ⟨0⟩ "Synthetic Phyrexian Surge Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPh2 := mustApply gPh1 ⟨0⟩ .accept -- pay 2 life
  let gPh3 := if gPh2.pending == .activateManaAbilities ⟨0⟩ then mustApply gPh2 ⟨0⟩ .pay else gPh2
  let gPhDone := Idle.settle (passBoth gPh3) 40
  let gPhM0 := addToHand (withMana gBase ⟨0⟩ .red 1) phyrCard ⟨0⟩
  let gPhM1 := mustApply (mustApply gPhM0 ⟨0⟩ (.cast (handCardNamed gPhM0 ⟨0⟩ "Synthetic Phyrexian Surge Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPhM2 := mustApply (mustApply gPhM1 ⟨0⟩ .decline) ⟨0⟩ .pay -- pay {R}
  let gPhMDone := Idle.settle (passBoth gPhM2) 40
  let phyrexianOk :=
    (gPhDone.player ⟨0⟩).life == (gPh0.player ⟨0⟩).life - 1 &&
    (gPhMDone.player ⟨0⟩).life == (gPhM0.player ⟨0⟩).life + 1 && (gPhMDone.player ⟨0⟩).manaPool.red == 0
  -- Mixed mana + life (`Surge—{B}, Pay 2 life.`)
  let lifeMixedCard : CardDef := fromOracle ["Synthetic Mixed Life Surge", "{4}{B}", "Sorcery", "Surge—{B}, Pay 2 life.", "You gain 5 life."]
  let gLmMix0 := addToHand (withMana gBase ⟨0⟩ .black 1) lifeMixedCard ⟨0⟩
  let gLmMix1 := mustApply (mustApply (mustApply gLmMix0 ⟨0⟩
    (.cast (handCardNamed gLmMix0 ⟨0⟩ "Synthetic Mixed Life Surge").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gLmMixDone := Idle.settle (passBoth gLmMix1) 40
  let lifeMixedOk :=
    (gLmMixDone.player ⟨0⟩).life == (gLmMix0.player ⟨0⟩).life + 3 && (gLmMixDone.player ⟨0⟩).manaPool.black == 0
  -- Sacrifice a creature + unpayable guard
  let sacCard : CardDef := fromOracle ["Synthetic Sac Surge Spell", "{4}{B}", "Sorcery", "Surge—Sacrifice a creature.", "You gain 3 life."]
  let gSc0 := addToHand (addPermanent gBase sgBear ⟨0⟩ ⟨0⟩) sacCard ⟨0⟩
  let sacBearId := (namedPermanent gSc0 "Synthetic Bear").id
  let gSc1 := mustApply (mustApply (mustApply gSc0 ⟨0⟩
    (.cast (handCardNamed gSc0 ⟨0⟩ "Synthetic Sac Surge Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.sacrifice sacBearId)
  let gScDone := Idle.settle (passBoth gSc1) 40
  let sacCostOk := !onBattlefield gScDone "Synthetic Bear" && (gScDone.player ⟨0⟩).life == (gSc0.player ⟨0⟩).life + 3
  let gNoSac := addToHand (sgWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 4) sacCard ⟨0⟩
  let gNoSacCast := mustApply gNoSac ⟨0⟩ (.cast (handCardNamed gNoSac ⟨0⟩ "Synthetic Sac Surge Spell").id)
  let unpayableSacSkipped := gNoSacCast.pending == .activateManaAbilities ⟨0⟩
  -- Discard a card (`Surge—Discard a card.`)
  let discCard : CardDef := fromOracle ["Synthetic Disc Surge Spell", "{4}{R}", "Sorcery", "Surge—Discard a card.", "You gain 3 life."]
  let gDs0 := addToHand (addToHand gBase discCard ⟨0⟩) sgBear ⟨0⟩
  let gDs1 := mustApply (mustApply (mustApply gDs0 ⟨0⟩
    (.cast (handCardNamed gDs0 ⟨0⟩ "Synthetic Disc Surge Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[(handCardNamed gDs0 ⟨0⟩ "Synthetic Bear").id])
  let gDsDone := Idle.settle (passBoth gDs1) 40
  let discardCostOk := !sgInHand gDsDone ⟨0⟩ "Synthetic Bear" && (gDsDone.player ⟨0⟩).life == (gDs0.player ⟨0⟩).life + 3
  -- Return a blue creature you control to its owner's hand
  let blueCreature : CardDef := fromOracle ["Synthetic Blue Merfolk", "{U}", "Creature — Merfolk", "1/1"]
  let retCard : CardDef := fromOracle ["Synthetic Bounce Surge Spell", "{4}{U}", "Sorcery", "Surge—Return a blue creature you control to its owner's hand.", "You gain 3 life."]
  let gRt0 := addToHand (addPermanent gBase blueCreature ⟨0⟩ ⟨0⟩) retCard ⟨0⟩
  let merfolkId := (namedPermanent gRt0 "Synthetic Blue Merfolk").id
  let gRt1 := mustApply (mustApply (mustApply gRt0 ⟨0⟩
    (.cast (handCardNamed gRt0 ⟨0⟩ "Synthetic Bounce Surge Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[merfolkId])
  let gRtDone := Idle.settle (passBoth gRt1) 40
  let returnCostOk :=
    !onBattlefield gRtDone "Synthetic Blue Merfolk" &&
    sgInHand gRtDone ⟨0⟩ "Synthetic Blue Merfolk" &&
    (gRtDone.player ⟨0⟩).life == (gRt0.player ⟨0⟩).life + 3
  -- Mill Surge cost + CR 701.17b short-library guard + fail-closed `{T}`/`{Q}` (CR 118.3)
  let millCard : CardDef := fromOracle ["Synthetic Mill Surge Spell", "{4}{U}", "Sorcery", "Surge—Mill two cards.", "You gain 2 life."]
  let gMl0 := addToHand gBase millCard ⟨0⟩
  let libBefore := (gMl0.player ⟨0⟩).library.size
  let gMl1 := mustApply (mustApply gMl0 ⟨0⟩
    (.cast (handCardNamed gMl0 ⟨0⟩ "Synthetic Mill Surge Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let gMlDone := Idle.settle (passBoth gMl1) 40
  let millCostOk := (gMlDone.player ⟨0⟩).library.size == libBefore - 2 && (gMlDone.player ⟨0⟩).life == (gMl0.player ⟨0⟩).life + 2
  let gShort0 := (gBase.player ⟨0⟩).library.foldl (fun acc id =>
    if (acc.player ⟨0⟩).library.size > 1 then (acc.move id .exile none).1 else acc) gBase
  let gShort1 := addToHand (sgWithC (withMana gShort0 ⟨0⟩ .blue 1) ⟨0⟩ 4) millCard ⟨0⟩
  let gShortCast := mustApply gShort1 ⟨0⟩ (.cast (handCardNamed gShort1 ⟨0⟩ "Synthetic Mill Surge Spell").id)
  let shortLibOk := gShortCast.pending != .chooseAlternativeCast ⟨0⟩ .surge
  let badTapCard : CardDef := { sgBoulderSalvo with
    name := "Synthetic Bad Tap Surge", keywords := #[Keyword.surge (CostSpec.ofItem .tapSelf)] }
  let gBt0 := addToHand (addPermanent (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 4) sgBear ⟨1⟩ ⟨1⟩) badTapCard ⟨0⟩
  let gBtCast := mustApply gBt0 ⟨0⟩ (.cast (handCardNamed gBt0 ⟨0⟩ "Synthetic Bad Tap Surge").id)
  let failClosedOk := gBtCast.pending != .chooseAlternativeCast ⟨0⟩ .surge
  resetXOk && lateXManaOk && lateXLifeOk && zeroCostOk && hybridOk && phyrexianOk &&
    lifeMixedOk && sacCostOk && unpayableSacSkipped && discardCostOk && returnCostOk &&
    millCostOk && shortLibOk && failClosedOk

-- =============================================================================
-- 5. Static Grants, Multi-Cost, Non-Hand Zones, Adventure, CR 118.9a/d, 118.6a & 601.2f
-- =============================================================================

#guard
  let gBase := sgCastEnabler sgMain ⟨0⟩
  -- (a) Static spell grant + multi-cost OptionChoiceKind.surgeCost + identical-cost deduplication
  --     Reckless Bushwhacker (printed Surge {1}{R}) + Goblin Surge Lord (granted Surge {R}) -> prompts surgeCost!
  let gMc0 := addToHand (addPermanent (withMana gBase ⟨0⟩ .red 1) sgGoblinSurgeGrant ⟨0⟩ ⟨0⟩) sgRecklessBushwhacker ⟨0⟩
  let gMc1 := mustApply (mustApply gMc0 ⟨0⟩
    (.cast (handCardNamed gMc0 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩ (.announceAlternativeCast true)
  let multiCostPrompt :=
    match gMc1.pending with
    | .resolutionChoice q (.chooseOption (.surgeCost opts)) => q == ⟨0⟩ && opts.size == 2
    | _ => false
  let gMc2 := mustApply (mustApply gMc1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let gMcDone := Idle.settle (passBoth gMc2) 40
  let multiCostOk :=
    multiCostPrompt && onBattlefield gMcDone "Reckless Bushwhacker" &&
    (gMcDone.player ⟨0⟩).manaPool.red == 0 &&
    gMcDone.power (namedPermanent gMcDone "Synthetic Goblin Surge Lord") == 3
  -- Identical duplicate Surge grants deduplicate (no surgeCost option prompt)
  let gDup0 := addToHand (addPermanent (addPermanent (withMana gBase ⟨0⟩ .blue 1) sgAllSpellSurgeGrant ⟨0⟩ ⟨0⟩) sgAllSpellSurgeGrant ⟨0⟩ ⟨0⟩) sgBear ⟨0⟩
  let gDup1 := mustApply (mustApply gDup0 ⟨0⟩
    (.cast (handCardNamed gDup0 ⟨0⟩ "Synthetic Bear").id)) ⟨0⟩ (.announceAlternativeCast true)
  let dedupOk := gDup1.pending == .activateManaAbilities ⟨0⟩
  -- (b) Non-hand zones: Command Zone + CR 903.8 {2} Commander Tax, Clean Exile, Clean Graveyard,
  --     and Adventure subface isolation!
  let cmdSurgeCard : CardDef :=
    fromOracle [
      "Synthetic Surge Commander",
      "{4}{R}",
      "Legendary Creature — Goblin",
      "3/3",
      "Surge {R}"
    ]
  let (gCmd0, cmdObj) := gBase.allocObject cmdSurgeCard ⟨0⟩ .command none (isCommander := true)
  let gCmd1 := withMana gCmd0 ⟨0⟩ .red 1
  let gCmd2 := mustApply (mustApply (mustApply gCmd1 ⟨0⟩ (.cast cmdObj.id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdOnBf := Idle.settle (passBoth gCmd2) 40
  let cmdBfId := (namedPermanent gCmdOnBf "Synthetic Surge Commander").id
  let (gCmdBack, _) := gCmdOnBf.move cmdBfId .command none
  let cmd2Id := (gCmdBack.zoneObjects .command |>.find? (·.name == "Synthetic Surge Commander")).get!.id
  let gCmdTax := sgWithC (withMana gCmdBack ⟨0⟩ .red 1) ⟨0⟩ 2
  let gCmdTax1 := mustApply (mustApply (mustApply gCmdTax ⟨0⟩ (.cast cmd2Id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdTaxDone := Idle.settle (passBoth gCmdTax1) 40
  let cmdTaxOk :=
    onBattlefield gCmdTaxDone "Synthetic Surge Commander" &&
    (gCmdTaxDone.player ⟨0⟩).manaPool.red == 0 && (gCmdTaxDone.player ⟨0⟩).manaPool.colorless == 0
  -- Clean exile impulse permission -> Surge ALLOWED!
  let (gEx0, exGfObj) := gBase.allocObject sgGoblinFreerunner ⟨0⟩ .exile (some ⟨0⟩)
  let gEx1 := sgWithC (withMana (gEx0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile exGfObj.id { player := ⟨0⟩ }) .untilEndOfTurn)) ⟨0⟩ .red 1) ⟨0⟩ 1
  let exCleanPrio := gEx1.hasGameStatePriorityAction ⟨0⟩
  let gEx2 := mustApply gEx1 ⟨0⟩ (.cast exGfObj.id)
  let gExDone := Idle.settle (passBoth (mustApply (mustApply gEx2 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let exileCleanOk :=
    exCleanPrio && gEx2.pending == .chooseAlternativeCast ⟨0⟩ .surge &&
    onBattlefield gExDone "Goblin Freerunner"
  -- Clean graveyard permission -> Surge ALLOWED!
  let cleanGyPerm : CardDef := fromOracle [
    "Synthetic Clean GY Perm", "{2}{B}", "Enchantment",
    "You may play cards from your graveyard."
  ]
  let gGy0 := addToGraveyard (addPermanent (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 1) cleanGyPerm ⟨0⟩ ⟨0⟩) sgGoblinFreerunner ⟨0⟩
  let gyGfId := (namedGraveyardCard gGy0 ⟨0⟩ "Goblin Freerunner").id
  let gyCleanPrio := gGy0.hasGameStatePriorityAction ⟨0⟩
  let gGy1 := mustApply gGy0 ⟨0⟩ (.cast gyGfId)
  let gGyDone := Idle.settle (passBoth (mustApply (mustApply gGy1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let gyCleanOk :=
    gyCleanPrio && gGy1.pending == .chooseAlternativeCast ⟨0⟩ .surge &&
    onBattlefield gGyDone "Goblin Freerunner"
  -- Adventure subface isolation: front-face Surge does NOT leak to Adventure;
  -- static Instant-spell Surge grant DOES apply to Adventure Instant!
  let advSurgeCard : CardDef := fromOracle [
    "Synthetic Surge Adventurer", "{4}{R}", "Creature — Goblin", "3/3",
    "Surge {1}{R}",
    "//ADV//",
    "Quick Surge Peek", "{2}{U}", "Instant — Adventure",
    "Draw a card."
  ]
  let gAdv0 := addToHand (withMana gBase ⟨0⟩ .blue 3) advSurgeCard ⟨0⟩
  let gAdvCast := mustApply gAdv0 ⟨0⟩ (.castAdventure (handCardNamed gAdv0 ⟨0⟩ "Synthetic Surge Adventurer").id)
  let advNoLeak := gAdvCast.pending != .chooseAlternativeCast ⟨0⟩ .surge
  let instSurgeGrant : CardDef := fromOracle [
    "Synthetic Instant Surge Conduit", "{2}{U}", "Enchantment",
    "Instant spells you cast have surge {U}."
  ]
  let gAdvG0 := addToHand (addPermanent (withMana gBase ⟨0⟩ .blue 1) instSurgeGrant ⟨0⟩ ⟨0⟩) advSurgeCard ⟨0⟩
  let advGrantPrio := gAdvG0.hasGameStatePriorityAction ⟨0⟩
  let gAdvG1 := mustApply gAdvG0 ⟨0⟩ (.castAdventure (handCardNamed gAdvG0 ⟨0⟩ "Synthetic Surge Adventurer").id)
  let gAdvGDone := Idle.settle (passBoth (mustApply (mustApply gAdvG1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let advOk :=
    advNoLeak && advGrantPrio && gAdvG1.pending == .chooseAlternativeCast ⟨0⟩ .surge &&
    (gAdvGDone.player ⟨0⟩).manaPool.blue == 0 && (gAdvGDone.player ⟨0⟩).hand.size == 1
  -- (c) CR 118.6a: No-mana-cost Suspend card granted Surge {U} can be cast for Surge,
  --     blocked before another spell is cast, and declining Surge throws CR 118.6 error!
  let noCostCard : CardDef :=
    fromOracle [
      "Synthetic No Cost Surge Target",
      "",
      "Sorcery",
      "Suspend 2—{U}",
      "You gain 3 life."
    ]
  let gNcBefore := addToHand (addPermanent (withMana sgMain ⟨0⟩ .blue 1) sgAllSpellSurgeGrant ⟨0⟩ ⟨0⟩) noCostCard ⟨0⟩
  let noCostBlockedBefore := sgIsErr (gNcBefore.apply ⟨0⟩ (.cast (handCardNamed gNcBefore ⟨0⟩ "Synthetic No Cost Surge Target").id))
  let gNc0 := addToHand (addPermanent (withMana gBase ⟨0⟩ .blue 1) sgAllSpellSurgeGrant ⟨0⟩ ⟨0⟩) noCostCard ⟨0⟩
  let gNc1 := mustApply gNc0 ⟨0⟩ (.cast (handCardNamed gNc0 ⟨0⟩ "Synthetic No Cost Surge Target").id)
  let noCostDeclErr := sgIsErr (gNc1.apply ⟨0⟩ (.announceAlternativeCast false))
  let gNc2 := mustApply (mustApply gNc1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gNcDone := Idle.settle (passBoth gNc2) 40
  let noCostOk := noCostBlockedBefore && noCostDeclErr && (gNcDone.player ⟨0⟩).life == (gNc0.player ⟨0⟩).life + 3
  -- (d) CR 118.9a exclusivity: forced free cast, Flashback, & Escape cannot also use Surge!
  let (gFree0, freeGfObj) := gBase.allocObject sgGoblinFreerunner ⟨0⟩ .exile (some ⟨0⟩)
  let gFree1 := gFree0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile freeGfObj.id { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFreeCast := mustApply gFree1 ⟨0⟩ (.cast freeGfObj.id)
  let freeExclusiveOk := gFreeCast.pending != .chooseAlternativeCast ⟨0⟩ .surge
  let fbSurgeCard : CardDef :=
    fromOracle [
      "Synthetic Flashback Surge",
      "{4}{R}",
      "Sorcery",
      "Surge {R}",
      "Flashback {2}{R}",
      "You gain 2 life."
    ]
  let (gFb0, fbObj) := gBase.allocObject fbSurgeCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let gFb1 := sgWithC (withMana gFb0 ⟨0⟩ .red 1) ⟨0⟩ 2
  let gFb2 := mustApply gFb1 ⟨0⟩ (.cast fbObj.id)
  let fbExclusiveOk := gFb2.pending == .activateManaAbilities ⟨0⟩
  let escSurgeCard : CardDef :=
    fromOracle [
      "Synthetic Escape Surge",
      "{4}{R}",
      "Creature — Goblin",
      "3/3",
      "Surge {R}",
      "Escape—{2}{R}, Exile two other cards from your graveyard."
    ]
  let (gEsc0, escObj) := (addToGraveyard (addToGraveyard gBase sgBear ⟨0⟩) sgHillGiant ⟨0⟩).allocObject escSurgeCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let gEsc1 := sgWithC (withMana gEsc0 ⟨0⟩ .red 1) ⟨0⟩ 2
  let gEsc2 := mustApply gEsc1 ⟨0⟩ (.cast escObj.id)
  let escExclusiveOk := gEsc2.pending != .chooseAlternativeCast ⟨0⟩ .surge
  -- (e) CR 601.2f cost increase (+{1}) & reduction (-{1}) + CR 118.9d Kicker apply on top of Surge cost!
  let taxPerm : CardDef := fromOracle [
    "Synthetic Thalia Tax", "{1}{W}", "Creature — Human Soldier", "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  let gTax0 := addToHand (addPermanent (addPermanent (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 2) taxPerm ⟨1⟩ ⟨1⟩) sgHillGiant ⟨1⟩ ⟨1⟩) sgBoulderSalvo ⟨0⟩
  let gTax1 := mustApply (mustApply (mustApply (mustApply gTax0 ⟨0⟩
    (.cast (handCardNamed gTax0 ⟨0⟩ "Boulder Salvo").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.targets #[.permanent (namedPermanent gTax0 "Synthetic Hill Giant").id])) ⟨0⟩ .pay
  let gTaxDone := Idle.settle (passBoth gTax1) 40
  let costIncOk :=
    !onBattlefield gTaxDone "Synthetic Hill Giant" &&
    (gTaxDone.player ⟨0⟩).manaPool.red == 0 && (gTaxDone.player ⟨0⟩).manaPool.colorless == 0
  let redPerm : CardDef := fromOracle [
    "Synthetic Electromancer", "{U}{R}", "Creature — Goblin Wizard", "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]
  let gRed0 := addToHand (addPermanent (addPermanent (withMana gBase ⟨0⟩ .red 1) redPerm ⟨0⟩ ⟨0⟩) sgHillGiant ⟨1⟩ ⟨1⟩) sgBoulderSalvo ⟨0⟩
  let gRed1 := mustApply (mustApply (mustApply (mustApply gRed0 ⟨0⟩
    (.cast (handCardNamed gRed0 ⟨0⟩ "Boulder Salvo").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.targets #[.permanent (namedPermanent gRed0 "Synthetic Hill Giant").id])) ⟨0⟩ .pay
  let gRedDone := Idle.settle (passBoth gRed1) 40
  let costRedOk :=
    !onBattlefield gRedDone "Synthetic Hill Giant" &&
    (gRedDone.player ⟨0⟩).manaPool.red == 0
  let kickSurgeCard : CardDef :=
    fromOracle [
      "Synthetic Kicker Surge",
      "{4}{R}",
      "Sorcery",
      "Surge {R}",
      "Kicker {1}",
      "You gain 2 life. If this spell was kicked, you gain 3 life instead."
    ]
  let gKs0 := addToHand (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 1) kickSurgeCard ⟨0⟩
  let gKs1 := mustApply (mustApply (mustApply (mustApply gKs0 ⟨0⟩
    (.cast (handCardNamed gKs0 ⟨0⟩ "Synthetic Kicker Surge").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay
  let gKsDone := Idle.settle (passBoth gKs1) 40
  let kickerWithSurgeOk :=
    (gKsDone.player ⟨0⟩).life == (gKs0.player ⟨0⟩).life + 3 &&
    (gKsDone.player ⟨0⟩).manaPool.red == 0 && (gKsDone.player ⟨0⟩).manaPool.colorless == 0
  multiCostOk && dedupOk && cmdTaxOk && exileCleanOk && gyCleanOk && advOk &&
    noCostOk && freeExclusiveOk && fbExclusiveOk && escExclusiveOk &&
    costIncOk && costRedOk && kickerWithSurgeOk

-- =============================================================================
-- 6. Layers 3 & 6, CR 734.1 Reversal, 2HG Teammate Surge, 3-Player FFA, Agent & Replay
-- =============================================================================

#guard
  let gBase := sgCastEnabler sgMain ⟨0⟩
  -- (a) Layer 6: wildcard & selective `loseKeywords`, `cantHaveKeywords`,
  --     "with surge" / "without surge" predicates, Max speed — Surge {R} (CR 702.178a–b)
  let gL6 := addPermanent (addPermanent gBase sgGoblinFreerunner ⟨0⟩ ⟨0⟩) sgBear ⟨0⟩ ⟨0⟩
  let frObj := namedPermanent gL6 "Goblin Freerunner"
  let bearObj := namedPermanent gL6 "Synthetic Bear"
  let withSg := EvalExpr.evalObjectPred gL6 { controller := ⟨0⟩ } (.live frObj) (.hasKeyword (.param .surge))
  let withoutSg := !EvalExpr.evalObjectPred gL6 { controller := ⟨0⟩ } (.live bearObj) (.hasKeyword (.param .surge))
  let gWildLose := gL6.createEffect
    (.layered (.objects #[frObj.id]) (.abilities {} (.loseKeywords #[Keyword.surge {}])) .untilEndOfTurn)
  let wildLoseOk := !gWildLose.hasSurge (namedPermanent gWildLose "Goblin Freerunner")
  let redCost : CostSpec := CostSpec.ofMana { symbols := #[.colored .red] }
  let dualSurgeCard : CardDef := { sgGoblinFreerunner with
    name := "Synthetic Dual Surge Goblin"
    keywords := sgGoblinFreerunner.keywords.push (Keyword.surge redCost) }
  let gSel0 := addPermanent gBase dualSurgeCard ⟨0⟩ ⟨0⟩
  let dualId := (namedPermanent gSel0 "Synthetic Dual Surge Goblin").id
  let gSel1 := gSel0.createEffect
    (.layered (.objects #[dualId]) (.abilities {} (.loseKeywords #[Keyword.surge redCost])) .untilEndOfTurn)
  let selLoseOk :=
    (gSel0.surgeCosts (namedPermanent gSel0 "Synthetic Dual Surge Goblin")).size == 2 &&
    (gSel1.surgeCosts (namedPermanent gSel1 "Synthetic Dual Surge Goblin")).size == 1 &&
    gSel1.hasSurge (namedPermanent gSel1 "Synthetic Dual Surge Goblin")
  let gCant := gL6.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.surge {}]) .untilEndOfTurn)
  let cantHaveOk := !gCant.hasSurge (namedPermanent gCant "Goblin Freerunner")
  let maxSpeedSurge : CardDef :=
    fromOracle [
      "Synthetic Max Speed Surge",
      "{4}{R}",
      "Creature — Goblin",
      "3/3",
      "Start your engines!",
      "Max speed — Surge {R}"
    ]
  let gMsLow := addToHand (sgWithSpeed (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 3) maxSpeedSurge ⟨0⟩
  let msLowNo := !gMsLow.hasSurge (handCardNamed gMsLow ⟨0⟩ "Synthetic Max Speed Surge")
  let gMsHigh := addToHand (sgWithSpeed (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 4) maxSpeedSurge ⟨0⟩
  let msHighYes := gMsHigh.hasSurge (handCardNamed gMsHigh ⟨0⟩ "Synthetic Max Speed Surge")
  let gMsCast := mustApply (mustApply (mustApply gMsHigh ⟨0⟩
    (.cast (handCardNamed gMsHigh ⟨0⟩ "Synthetic Max Speed Surge").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMsDone := Idle.settle (passBoth gMsCast) 40
  let maxSpeedOk := msLowNo && msHighYes && onBattlefield gMsDone "Synthetic Max Speed Surge"
  -- (b) Layer 3 text change on Goblin Surge Lord (`Goblin → Bear`): now grants Surge {R} to Bears!
  let gTc0 := addPermanent gBase sgGoblinSurgeGrant ⟨0⟩ ⟨0⟩
  let lordId := (namedPermanent gTc0 "Synthetic Goblin Surge Lord").id
  let gTc1 := gTc0.createEffect
    (.layered (.objects #[lordId]) (.text (.replaceCreatureType .goblin .bear)) .untilEndOfTurn)
  let gTc2 := addToHand (withMana gTc1 ⟨0⟩ .red 1) sgBear ⟨0⟩
  let gTc3 := mustApply gTc2 ⟨0⟩ (.cast (handCardNamed gTc2 ⟨0⟩ "Synthetic Bear").id)
  let gTc4 := mustApply (mustApply gTc3 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTcDone := Idle.settle (passBoth gTc4) 40
  let layer3Ok := gTc3.pending == .chooseAlternativeCast ⟨0⟩ .surge && onBattlefield gTcDone "Synthetic Bear"
  -- (c) CR 734.1 illegal-cast reversal when choosing Surge {1}{R} with only {R} available,
  --     and a reversed spell on a fresh turn does NOT satisfy Surge!
  let gRev0 := addToHand (withMana gBase ⟨0⟩ .red 1) sgGoblinFreerunner ⟨0⟩
  let gRev1 := mustApply (mustApply gRev0 ⟨0⟩
    (.cast (handCardNamed gRev0 ⟨0⟩ "Goblin Freerunner").id)) ⟨0⟩ (.announceAlternativeCast true)
  let gRev2 := mustApply gRev1 ⟨0⟩ .pay
  let gRevFresh0 := addToHand (withMana sgMain ⟨0⟩ .red 1) sgGoblinFreerunner ⟨0⟩
  let gRevFresh1 := mustApply (mustApply gRevFresh0 ⟨0⟩
    (.cast (handCardNamed gRevFresh0 ⟨0⟩ "Goblin Freerunner").id)) ⟨0⟩ .pay
  let reversalOk :=
    gRev2.pending == .none && gRev2.stack.isEmpty &&
    sgInHand gRev2 ⟨0⟩ "Goblin Freerunner" && (gRev2.player ⟨0⟩).manaPool.red == 1 &&
    !gRevFresh1.surgeConditionMet ⟨0⟩ && sgInHand gRevFresh1 ⟨0⟩ "Goblin Freerunner"
  -- (d) Two-Headed Giant (CR 702.117a / 102.3 / 810.5):
  --     Teammate `mate` casts an instant spell -> `h0` unlocks Surge and casts Reckless Bushwhacker
  --     for {1}{R} (triggering surged ETB!), while Opposing Team Head 2 & Head 3 do NOT unlock Surge!
  --     Also verify `mate` can cast an instant (`Comparative Analysis`) for Surge after `h0` casts!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let opps := g2h0.livingPlayers.filter fun pl => pl.id != h0 && !g2h0.areTeammates h0 pl.id
  let opp0 := opps[0]!.id
  let opp1 := opps[1]!.id
  let g2h1 := sgCastEnabler g2h0 mate
  let twoHgCondOk :=
    g2h1.surgeConditionMet h0 && g2h1.surgeConditionMet mate &&
    !g2h1.surgeConditionMet opp0 && !g2h1.surgeConditionMet opp1
  let g2h2 := addToHand (sgAddPerm (sgWithC (withMana (sgPassTo g2h1 h0) h0 .red 1) h0 1) sgBear h0 h0 (summoningSick := true)) sgRecklessBushwhacker h0
  let g2h3 := mustApply (mustApply (mustApply g2h2 h0
    (.cast (handCardNamed g2h2 h0 "Reckless Bushwhacker").id)) h0
    (.announceAlternativeCast true)) h0 .pay
  let g2hDone := Id.run do
    let mut cur := g2h3
    for _ in [0:24] do
      if cur.stack.isEmpty && cur.pending == .none then break
      match cur.actor with
      | some a => cur := mustApply cur a .pass
      | none => break
    return cur
  let twoHgPlayOk :=
    onBattlefield g2hDone "Reckless Bushwhacker" &&
    g2hDone.power (namedPermanent g2hDone "Synthetic Bear") == 3 &&
    g2hDone.hasHaste (namedPermanent g2hDone "Synthetic Bear")
  let g2hMate0 := sgCastEnabler g2h0 h0
  let g2hMate1 := addToHand (sgWithC (withMana (sgPassTo g2hMate0 mate) mate .blue 1) mate 2) sgComparativeAnalysis mate
  let g2hMate2 := mustApply (mustApply (mustApply (mustApply g2hMate1 mate
    (.cast (handCardNamed g2hMate1 mate "Comparative Analysis").id)) mate
    (.announceAlternativeCast true)) mate (.targets #[.player mate])) mate .pay
  let twoHgMateInstantOk :=
    g2hMate0.surgeConditionMet mate && !g2hMate0.surgeConditionMet opp0 &&
    (g2hMate2.player mate).manaPool.blue == 0 && (g2hMate2.player mate).manaPool.colorless == 0
  -- (e) 3-player FFA: opponent spells don't unlock Surge for others, and CR 800.4a departure
  --     mid-`.surgeCost` prompt cleanly clears pending!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3p0.activePlayer
  let pOthers := g3p0.apnapOrder.filter (· != p0)
  let p1 := pOthers[0]!
  let p2 := pOthers[1]!
  let g3p1 := sgCastEnabler g3p0 p0
  let ffaIsoOk :=
    g3p1.surgeConditionMet p0 && !g3p1.surgeConditionMet p1 && !g3p1.surgeConditionMet p2
  let g3pMc := addToHand (addPermanent (withMana g3p1 p0 .red 1) sgGoblinSurgeGrant p0 p0) sgRecklessBushwhacker p0
  let g3pOpt := mustApply (mustApply g3pMc p0
    (.cast (handCardNamed g3pMc p0 "Reckless Bushwhacker").id)) p0 (.announceAlternativeCast true)
  let g3pConc := mustApply g3pOpt p0 .concede
  let ffaLeaveOk :=
    (match g3pOpt.pending with | .resolutionChoice q (.chooseOption (.surgeCost _)) => q == p0 | _ => false) &&
    g3pConc.pending == .none
  -- (f) `Agent.choose` handling `.chooseAlternativeCast _ .surge` and `.surgeCost`!
  let gAg0 := addToHand (sgWithC (withMana gBase ⟨0⟩ .red 1) ⟨0⟩ 1) sgGoblinFreerunner ⟨0⟩
  let gAg1 := mustApply gAg0 ⟨0⟩ (.cast (handCardNamed gAg0 ⟨0⟩ "Goblin Freerunner").id)
  let agentAltOk :=
    match Agent.choose gAg1 ⟨0⟩ with
    | some (.announceAlternativeCast true) => true
    | _ => false
  let gAgMc := addToHand (addPermanent (withMana gBase ⟨0⟩ .red 1) sgGoblinSurgeGrant ⟨0⟩ ⟨0⟩) sgRecklessBushwhacker ⟨0⟩
  let gAgMc1 := mustApply (mustApply gAgMc ⟨0⟩
    (.cast (handCardNamed gAgMc ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩ (.announceAlternativeCast true)
  let agentMultiOk :=
    match Agent.choose gAgMc1 ⟨0⟩ with
    | some (.chooseMode 1) => true -- chooses cheaper {R} over {1}{R}
    | _ => false
  -- (g) `Game.replayEvents` determinism across enabler cast + surged Reckless Bushwhacker + ETB trigger!
  let gRepStart := sgAddPerm sgMain sgBear ⟨0⟩ ⟨0⟩ (summoningSick := true)
  let gRep1 := sgCastEnabler gRepStart ⟨0⟩
  let gRep2 := addToHand (sgWithC (withMana gRep1 ⟨0⟩ .red 1) ⟨0⟩ 1) sgRecklessBushwhacker ⟨0⟩
  let gRep3 := mustApply (mustApply (mustApply gRep2 ⟨0⟩
    (.cast (handCardNamed gRep2 ⟨0⟩ "Reckless Bushwhacker").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gRepDone := Idle.settle (passBoth gRep3) 40
  let replayed := gRepStart.replayEvents (gRepDone.events.extract gRepStart.events.size gRepDone.events.size)
  let replayOk :=
    replayed.surgeConditionMet ⟨0⟩ &&
    onBattlefield replayed "Reckless Bushwhacker" &&
    replayed.power (namedPermanent replayed "Synthetic Bear") == 3 &&
    replayed.hasHaste (namedPermanent replayed "Synthetic Bear") &&
    replayed.events.size == gRepDone.events.size
  withSg && withoutSg && wildLoseOk && selLoseOk && cantHaveOk && maxSpeedOk && layer3Ok && reversalOk &&
    twoHgCondOk && twoHgPlayOk && twoHgMateInstantOk && ffaIsoOk && ffaLeaveOk &&
    agentAltOk && agentMultiOk && replayOk

end Mtg.Engine.Tests.Surge
