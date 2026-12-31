import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.MarchOfTheMachineMultiverseLegends
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Escape (CR 702.138)

End-to-end Oracle parser, canonical `ToOracle` round-trip, AST equivalence,
and live runtime gameplay tests covering **CR 702.138a–d**:

> **702.138a** Escape represents a static ability that functions while the card
> with escape is in a player's graveyard. "Escape [cost]" means "You may cast
> this card from your graveyard by paying [cost] rather than paying its mana
> cost." Casting a spell using its escape ability follows the rules for paying
> alternative costs in rules 601.2b and 601.2f–h.
> **702.138b** A spell or permanent "escaped" if that spell or the spell that
> became that permanent as it resolved was cast from a graveyard with an escape
> ability.
> **702.138c** An ability that reads "[This permanent] escapes with [one or
> more of a kind of counter]" means "If this permanent escaped, it enters with
> [those counters]" That ability may have a triggered ability linked to it that
> triggers "When it enters this way." (See rule 603.11.) Such a triggered
> ability triggers when that permanent enters the battlefield after its
> replacement effect was applied, even if that replacement effect had no effect.
> **702.138d** An ability that reads "[This permanent] escapes with [ability]"
> means "If this permanent escaped, it has [ability]."
-/

namespace Mtg.Engine.Tests.Escape

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def escMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def escReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def escRoundTripOk (lines : List String) : Bool :=
  let srcText := String.intercalate "\n" lines
  match parseOracleCard srcText with
  | .error _ => false
  | .ok card =>
    card.modellingError?.isNone &&
    match parseOracleCard (renderFullOracle card) with
    | .error _ => false
    | .ok reparsed => card == reparsed

private def escCardRoundTripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
  match parseOracleCard (renderFullOracle c) with
  | .error _ => false
  | .ok reparsed => c == reparsed

private def addGyFiller (g : Game) (p : PlayerId) (n : Nat) : Game := Id.run do
  let mut cur := g
  for _ in [0:n] do
    cur := addToGraveyard cur forest p
  return cur

/-- Cast `id` from `p`'s graveyard for its Escape cost, exiling `exileCount` other
cards from `p`'s graveyard, optionally answering a `chooseMode` or `chooseTargets`
prompt, and leaving the spell on the stack (or settling if `settle := true`). -/
private def escCastFromGy (g : Game) (p : PlayerId) (id : ObjectId) (exileCount : Nat)
    (target? : Option Target := none) (settle : Bool := true) : Game := Id.run do
  let mut cur := mustApply g p (.cast id)
  for _ in [0:20] do
    if cur.over then break
    match cur.pending with
    | .chooseAlternativeCast q _ =>
      cur := mustApply cur q (.announceAlternativeCast true)
    | .resolutionChoice q (.chooseOption (.graveyardCastPermission opts)) =>
      let escIdx := (opts.findIdx? fun o =>
        match o with | .escape _ => true | _ => false).getD 0
      cur := mustApply cur q (.chooseMode escIdx)
    | .chooseTargets q =>
      match target? with
      | some t => cur := mustApply cur q (.target t)
      | none => break
    | .activateManaAbilities q =>
      cur := mustApply cur q .pay
    | .resolutionChoice q (.payProposalCost _ _) =>
      let others := (cur.player q).graveyard.filter (· != id)
      cur := mustApply cur q (.choosePermanents (others.extract 0 exileCount))
    | _ => break
  if !settle then return cur
  for _ in [0:40] do
    if cur.over then break
    match cur.pending with
    | .chooseTriggerToStack q =>
      cur := mustApply cur q (.stackTriggers (Array.range cur.waitingTriggers.size))
    | .chooseTargets q =>
      match target? with
      | some t => cur := mustApply cur q (.target t)
      | none => cur := applyIdle cur
    | .none =>
      if cur.stack.isEmpty then break
      match cur.actor with
      | none => break
      | some q =>
        match cur.apply q .pass with
        | .ok g' => cur := g'
        | .error _ => break
    | _ => break
  return cur

private def escPassAll (g : Game) (target? : Option Target := none) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over then break
    match cur.pending with
    | .chooseTriggerToStack q =>
      cur := mustApply cur q (.stackTriggers (Array.range cur.waitingTriggers.size))
    | .chooseTargets q =>
      match target? with
      | some t => cur := mustApply cur q (.target t)
      | none => cur := applyIdle cur
    | .none =>
      if cur.stack.isEmpty then break
      match cur.actor with
      | none => break
      | some q =>
        match cur.apply q .pass with
        | .ok g' => cur := g'
        | .error _ => break
    | _ => break
  return cur

private def escCastFromHand (g : Game) (p : PlayerId) (id : ObjectId)
    (target? : Option Target := none) (trigTarget? : Option Target := target?) : Game := Id.run do
  let mut cur := mustApply g p (.cast id)
  if let (.chooseTargets q, some t) := (cur.pending, target?) then
    cur := mustApply cur q (.target t)
  if let .activateManaAbilities q := cur.pending then
    cur := mustApply cur q .pay
  return escPassAll cur trigTarget?

private def escPickCloneCopy (g : Game) (p : PlayerId) (targetId : ObjectId) : Game :=
  match g.pending with
  | .chooseReplacement q choices =>
    if q == p then
      match choices.find? (fun rid =>
        rid.kind == .entersAsCopy && rid.grantor == some targetId) with
      | some rid => escPassAll (mustApply g p (.chooseReplacement rid))
      | none =>
        match choices.find? (fun rid => rid.kind == .entersAsCopy) with
        | some rid => escPassAll (mustApply g p (.chooseReplacement rid))
        | none => g
    else g
  | .resolutionChoice q (.chooseObjects _) =>
    if q == p then escPassAll (mustApply g p (.choosePermanents #[targetId])) else g
  | _ => g

-- Fixture cards (official Gatherer Escape wordings & synthetic CR 702.138a–d tests)

private def polukranosCard : CardDef := fromOracle [
  "Polukranos, Unchained",
  "{2}{B}{G}",
  "Legendary Creature — Zombie Hydra",
  "0/0",
  "Polukranos enters with six +1/+1 counters on it. It escapes with twelve +1/+1 counters on it instead.",
  "Escape—{4}{B}{G}, Exile six other cards from your graveyard."
]

private def tizerusChargerCard : CardDef := fromOracle [
  "Tizerus Charger",
  "{2}{B}",
  "Creature — Pegasus",
  "3/2",
  "Escape—{4}{B}, Exile five other cards from your graveyard.",
  "This creature escapes with your choice of a +1/+1 counter or a flying counter on it."
]

private def pharikasSpawnCard : CardDef := fromOracle [
  "Pharika's Spawn",
  "{3}{B}",
  "Creature — Gorgon",
  "3/4",
  "Escape—{5}{B}, Exile three other cards from your graveyard.",
  "This creature escapes with two +1/+1 counters on it. When it enters this way, each opponent sacrifices a non-Gorgon creature of their choice."
]

private def chainwebAracnirCard : CardDef := fromOracle [
  "Chainweb Aracnir",
  "{G}",
  "Creature — Spider",
  "1/2",
  "Reach",
  "When this creature enters, it deals damage equal to its power to target creature with flying an opponent controls.",
  "Escape—{3}{G}{G}, Exile four other cards from your graveyard.",
  "This creature escapes with three +1/+1 counters on it."
]

private def escLinkedDrawCard : CardDef := fromOracle [
  "Escape Linked Scholar",
  "{1}{U}",
  "Creature — Wizard",
  "2/2",
  "Escape—{2}{U}, Exile three other cards from your graveyard.",
  "This creature escapes with two +1/+1 counters on it. When it enters this way, you draw a card."
]

private def escHasteCard : CardDef := fromOracle [
  "Escape Hound",
  "{1}{R}",
  "Creature — Dog",
  "3/1",
  "Escape—{2}{R}, Exile three other cards from your graveyard.",
  "This creature escapes with haste."
]

private def escMultiKwCard : CardDef := fromOracle [
  "Escape Skyhound",
  "{2}{W}",
  "Creature — Griffin",
  "2/2",
  "Escape—{3}{W}, Exile three other cards from your graveyard.",
  "This creature escapes with flying and haste."
]

private def escWardCard : CardDef := fromOracle [
  "Escape Guardian",
  "{2}{U}",
  "Creature — Sphinx",
  "3/3",
  "Escape—{3}{U}, Exile three other cards from your graveyard.",
  "This creature escapes with ward {2}."
]

private def escActivatedCard : CardDef := fromOracle [
  "Escape Archivist",
  "{1}{U}",
  "Creature — Wizard",
  "1/3",
  "Escape—{2}{U}, Exile three other cards from your graveyard.",
  "This creature escapes with \"{T}: Draw a card.\""
]

private def escTriggeredCard : CardDef := fromOracle [
  "Escape Herald",
  "{1}{W}",
  "Creature — Spirit",
  "2/2",
  "Escape—{2}{W}, Exile three other cards from your graveyard.",
  "This creature escapes with \"When this creature enters, draw a card.\""
]

private def escAttackTrigCard : CardDef := fromOracle [
  "Escape Raider",
  "{1}{R}",
  "Creature — Warrior",
  "2/2",
  "Haste",
  "Escape—{2}{R}, Exile three other cards from your graveyard.",
  "This creature escapes with \"Whenever this creature attacks, draw a card.\""
]

private def escStaticLordCard : CardDef := fromOracle [
  "Escape Marshal",
  "{2}{W}",
  "Creature — Soldier",
  "2/2",
  "Escape—{3}{W}, Exile three other cards from your graveyard.",
  "This creature escapes with \"Other creatures you control get +1/+1.\""
]

private def escCombinedCountersHasteCard : CardDef := fromOracle [
  "Escape Berserker",
  "{2}{R}",
  "Creature — Minotaur",
  "2/2",
  "Escape—{3}{R}, Exile three other cards from your graveyard.",
  "This creature escapes with two +1/+1 counters on it and haste."
]

private def escNonManaOnlyCard : CardDef := fromOracle [
  "Free Escaper",
  "{3}{B}",
  "Creature — Shade",
  "2/2",
  "Escape—Exile three other cards from your graveyard."
]

private def escFlashCard : CardDef := fromOracle [
  "Flash Escaper",
  "{1}{U}",
  "Creature — Spirit",
  "2/1",
  "Flash",
  "Escape—{2}{U}, Exile two other cards from your graveyard."
]

private def escCopyPermSpell : CardDef := fromOracle [
  "Copy Permanent Spell",
  "{U}",
  "Instant",
  "Copy target permanent spell you control."
]

private def escSolemnityCard : CardDef := fromOracle [
  "Solemnity Esc",
  "{2}{W}",
  "Enchantment",
  "Creatures can't have counters put on them."
]

private def escDressDownCard : CardDef := fromOracle [
  "Dress Down Esc",
  "{1}{U}",
  "Enchantment",
  "Creatures lose all abilities."
]

private def escGyCastPermCard : CardDef := fromOracle [
  "Muldrotha Bench",
  "{2}{G}",
  "Enchantment",
  "You may cast creature spells from your graveyard."
]

private def escHasteWatcher : CardDef := fromOracle [
  "Haste Watcher",
  "{1}{W}",
  "Enchantment",
  "Whenever a creature with haste enters, you gain 2 life."
]

private def escDestroyEnch : CardDef := fromOracle [
  "Disenchant Esc",
  "{1}{W}",
  "Instant",
  "Destroy target enchantment."
]

private def escTaxCard : CardDef := fromOracle [
  "Escape Tax",
  "{1}{W}",
  "Enchantment",
  "Creature spells you cast cost {1} more to cast."
]

private def escInstantCard : CardDef := fromOracle [
  "Escaped Spark",
  "{R}",
  "Instant",
  "This spell deals 2 damage to target opponent. If this spell escaped, draw a card.",
  "Escape—{2}{R}, Exile two other cards from your graveyard."
]

private def escCopyInstSpell : CardDef := fromOracle [
  "Copy Instant Esc",
  "{U}",
  "Instant",
  "Copy target instant or sorcery spell."
]

private def escJailerCard : CardDef := fromOracle [
  "Jailer Esc",
  "{1}{B}",
  "Creature — Zombie Wizard",
  "2/1",
  "Cards in graveyards lose all abilities."
]

private def escZeroZeroLinkedCard : CardDef := fromOracle [
  "Zero Escape Scholar",
  "{1}{U}",
  "Creature — Illusion",
  "0/0",
  "Escape—{2}{U}, Exile three other cards from your graveyard.",
  "This creature escapes with two +1/+1 counters on it. When it enters this way, you draw a card."
]

/-! ### 1. Parser, AST Phrasing Equivalence, & Canonical `ToOracle` Round-Trips -/

#guard
  -- All catalog Escape cards + Gatherer/synthetic CR 702.138a–d cards parse cleanly and round-trip.
  escCardRoundTripOk woeStrider &&
  escCardRoundTripOk charredGraverobber &&
  escCardRoundTripOk kroxaTitanOfDeathsHunger &&
  escCardRoundTripOk phlageTitanOfFiresFury &&
  escCardRoundTripOk uroTitanOfNaturesWrath &&
  escCardRoundTripOk underworldBreach &&
  escCardRoundTripOk nethergoyf &&
  escCardRoundTripOk polukranosCard &&
  escCardRoundTripOk tizerusChargerCard &&
  escCardRoundTripOk pharikasSpawnCard &&
  escCardRoundTripOk chainwebAracnirCard &&
  escCardRoundTripOk escLinkedDrawCard &&
  escCardRoundTripOk escHasteCard &&
  escCardRoundTripOk escMultiKwCard &&
  escCardRoundTripOk escWardCard &&
  escCardRoundTripOk escActivatedCard &&
  escCardRoundTripOk escTriggeredCard &&
  escCardRoundTripOk escAttackTrigCard &&
  escCardRoundTripOk escStaticLordCard &&
  escCardRoundTripOk escCombinedCountersHasteCard &&
  escCardRoundTripOk escNonManaOnlyCard &&
  escRoundTripOk [
    "Explicit 702.138c",
    "{2}{B}",
    "Creature — Horror",
    "2/2",
    "Escape—{3}{B}, Exile three other cards from your graveyard.",
    "If this creature escaped, it enters with two +1/+1 counters on it."
  ] &&
  escRoundTripOk [
    "Explicit 702.138d",
    "{2}{R}",
    "Creature — Dog",
    "2/2",
    "Escape—{3}{R}, Exile three other cards from your graveyard.",
    "If this creature escaped, it has haste."
  ]

#guard
  -- CR 702.138c & CR 702.138d exact AST phrasing equivalence:
  -- "[This permanent] escapes with ..." == "If this permanent escaped, it enters with / has ...".
  let eqCard (a b : List String) : Bool :=
    match parseOracleCard (String.intercalate "\n" a),
          parseOracleCard (String.intercalate "\n" b) with
    | .ok c1, .ok c2 => c1.staticAbilities == c2.staticAbilities && !c1.staticAbilities.isEmpty
    | _, _ => false
  let c702_138c := eqCard
    ["W", "{2}{B}", "Creature — Horror", "3/2",
     "Escape—{3}{B}{B}, Exile four other cards from your graveyard.",
     "This creature escapes with two +1/+1 counters on it."]
    ["W", "{2}{B}", "Creature — Horror", "3/2",
     "Escape—{3}{B}{B}, Exile four other cards from your graveyard.",
     "If this creature escaped, it enters with two +1/+1 counters on it."]
  let c702_138d_kw := eqCard
    ["H", "{1}{R}", "Creature — Dog", "3/1",
     "Escape—{2}{R}, Exile three other cards from your graveyard.",
     "This creature escapes with haste."]
    ["H", "{1}{R}", "Creature — Dog", "3/1",
     "Escape—{2}{R}, Exile three other cards from your graveyard.",
     "If this creature escaped, it has haste."]
  let c702_138d_act := eqCard
    ["A", "{1}{U}", "Creature — Wizard", "1/3",
     "Escape—{2}{U}, Exile three other cards from your graveyard.",
     "This creature escapes with \"{T}: Draw a card.\""]
    ["A", "{1}{U}", "Creature — Wizard", "1/3",
     "Escape—{2}{U}, Exile three other cards from your graveyard.",
     "If this creature escaped, it has \"{T}: Draw a card.\""]
  let c702_138d_trig := eqCard
    ["T", "{1}{W}", "Creature — Spirit", "2/2",
     "Escape—{2}{W}, Exile three other cards from your graveyard.",
     "This creature escapes with \"When this creature enters, draw a card.\""]
    ["T", "{1}{W}", "Creature — Spirit", "2/2",
     "Escape—{2}{W}, Exile three other cards from your graveyard.",
     "If this creature escaped, it has \"When this creature enters, draw a card.\""]
  let c702_138d_stat := eqCard
    ["S", "{2}{W}", "Creature — Soldier", "2/2",
     "Escape—{3}{W}, Exile three other cards from your graveyard.",
     "This creature escapes with \"Other creatures you control get +1/+1.\""]
    ["S", "{2}{W}", "Creature — Soldier", "2/2",
     "Escape—{3}{W}, Exile three other cards from your graveyard.",
     "If this creature escaped, it has \"Other creatures you control get +1/+1.\""]
  let polukranosAst :=
    polukranosCard.staticAbilities == #[
      .replacement (some (.not (.castPred (.escapePaid .this))))
        (.entersWithCounters .self .plusOnePlusOne (.const 6) false),
      .replacement (some (.castPred (.escapePaid .this)))
        (.entersWithCounters .self .plusOnePlusOne (.const 12) false)]
  let tizerusAst :=
    tizerusChargerCard.staticAbilities == #[
      .replacement (some (.castPred (.escapePaid .this)))
        (.entersWithChosenCounter #[(.plusOnePlusOne, .const 1), (.flying, .const 1)])]
  let spawnAst :=
    pharikasSpawnCard.staticAbilities == #[
      .replacement (some (.castPred (.escapePaid .this)))
        (.entersWithCounters .self .plusOnePlusOne (.const 2) false)] &&
    pharikasSpawnCard.triggeredAbilities.size == 1 &&
    pharikasSpawnCard.triggeredAbilities[0]?.map (·.pattern) == some .entersViaEscapeReplacement
  c702_138c && c702_138d_kw && c702_138d_act && c702_138d_trig && c702_138d_stat &&
    polukranosAst && tizerusAst && spawnAst

/-! ### 2. CR 702.138a — Graveyard Static Ability, Costs, Permissions & Restrictions -/

#guard
  -- Non-mana-only Escape cost (`Escape—Exile three other cards from your graveyard.`):
  -- castable with 0 mana in pool when 3 other cards exist, rejected when only 2 other cards exist
  -- (CR 601.2h self-exclusion), and rejected from opponent's graveyard or exile.
  let gFew := addGyFiller (addToGraveyard escMain escNonManaOnlyCard ⟨0⟩) ⟨0⟩ 2
  let fewId := (namedGraveyardCard gFew ⟨0⟩ "Free Escaper").id
  let rejectedFew := !(gFew.apply ⟨0⟩ (.cast fewId)).isOk
  let gOpp := addGyFiller (addToGraveyard escMain escNonManaOnlyCard ⟨1⟩) ⟨0⟩ 4
  let oppId := (namedGraveyardCard gOpp ⟨1⟩ "Free Escaper").id
  let rejectedOpp := !(gOpp.apply ⟨0⟩ (.cast oppId)).isOk
  let gOk := addGyFiller (addToGraveyard escMain escNonManaOnlyCard ⟨0⟩) ⟨0⟩ 3
  let okId := (namedGraveyardCard gOk ⟨0⟩ "Free Escaper").id
  let gDone := escCastFromGy gOk ⟨0⟩ okId 3
  let perm := namedPermanent gDone "Free Escaper"
  rejectedFew && rejectedOpp && perm.status.escaped &&
    (gDone.player ⟨0⟩).graveyard.isEmpty && (gDone.zoneObjects .exile).size == 3 &&
    escReplayOk gDone

#guard
  -- CR 702.138a + CR 118.6: Underworld Breach grants Escape to nonland cards with a mana cost,
  -- does NOT grant playable Escape to lands or no-mana-cost cards (*Living End*), and respects
  -- command-zone Emblem Escape grants (CR 114.4).
  let g0 := addPermanent escMain underworldBreach ⟨0⟩ ⟨0⟩
  let g0 := addGyFiller (addToGraveyard (addToGraveyard g0 livingEnd ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let leObj := namedGraveyardCard g0 ⟨0⟩ "Living End"
  let landObj := namedGraveyardCard g0 ⟨0⟩ "Forest"
  let bearObj := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let noLivingEnd := (g0.playableEscapeCosts ⟨0⟩ leObj leObj.printed).isEmpty &&
    !(g0.apply ⟨0⟩ (.cast leObj.id)).isOk
  let noLand := (g0.playableEscapeCosts ⟨0⟩ landObj landObj.printed).isEmpty &&
    !(g0.apply ⟨0⟩ (.cast landObj.id)).isOk
  let gBear := escCastFromGy g0 ⟨0⟩ bearObj.id 3
  let bearEscaped := (namedPermanent gBear "Grizzly Bears").status.escaped
  -- Command-zone Emblem granting Escape (CR 114.4):
  let breachAb := underworldBreach.staticAbilities[0]!
  let embCard : CardDef := {
    name := "Breach Emblem",
    types := #[],
    staticAbilities := #[breachAb]
  }
  let gEmb0 := escMain.createCommandObject ⟨0⟩ embCard
  let gEmb0 := addGyFiller (addToGraveyard gEmb0 grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let gEmb0 := withGreenMana (gEmb0.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let embBear := namedGraveyardCard gEmb0 ⟨0⟩ "Grizzly Bears"
  let gEmb1 := escCastFromGy gEmb0 ⟨0⟩ embBear.id 3
  let embOk := (namedPermanent gEmb1 "Grizzly Bears").status.escaped
  noLivingEnd && noLand && bearEscaped && embOk && escReplayOk gBear && escReplayOk gEmb1

#guard
  -- CR 702.138a timing, CR 601.2f cost taxes, CR 202.3 mana value invariance, and repeatable Escape
  -- (no exile-on-leave-stack like Flashback):
  -- (a) Sorcery-speed creature cannot escape on opponent's turn, while Flash creature CAN.
  let gOppTurn := skipTo (emptyHand (emptyHand escMain ⟨0⟩) ⟨1⟩) .precombatMain 30
  let gOppTurn := Id.run do
    let mut cur := gOppTurn
    for _ in [0:40] do
      if cur.activePlayer == ⟨1⟩ && cur.step == .precombatMain then break
      cur := applyIdle cur
    return cur
  -- Pass priority from ⟨1⟩ to ⟨0⟩ during ⟨1⟩'s main phase.
  let gOppPrio := mustApply gOppTurn ⟨1⟩ .pass
  let gOppPrio := withBlueMana (addGyFiller (addToGraveyard (addToGraveyard gOppPrio escFlashCard ⟨0⟩)
    escNonManaOnlyCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let sorcId := (namedGraveyardCard gOppPrio ⟨0⟩ "Free Escaper").id
  let flashId := (namedGraveyardCard gOppPrio ⟨0⟩ "Flash Escaper").id
  let sorcBlocked := !(gOppPrio.apply ⟨0⟩ (.cast sorcId)).isOk
  let gFlashDone := escCastFromGy gOppPrio ⟨0⟩ flashId 2
  let flashOk := (namedPermanent gFlashDone "Flash Escaper").status.escaped
  -- (b) CR 601.2f tax applies on top of Escape cost, while stack mana value remains printed MV (2).
  let gTax0 := addPermanent escMain escTaxCard ⟨0⟩ ⟨0⟩
  let gTax0 := addGyFiller (addToGraveyard gTax0 escFlashCard ⟨0⟩) ⟨0⟩ 2
  let gTaxShort := withBlueMana gTax0 ⟨0⟩ 3
  let flShort := (namedGraveyardCard gTaxShort ⟨0⟩ "Flash Escaper").id
  let gTaxShortProp := mustApply gTaxShort ⟨0⟩ (.cast flShort)
  let gTaxShortAfter := mustApply gTaxShortProp ⟨0⟩ .pay
  let taxNeedsExtra := gTaxShortAfter.stack.isEmpty && !onBattlefield gTaxShortAfter "Flash Escaper"
  let gTaxOk := withBlueMana gTax0 ⟨0⟩ 4
  let flOk := (namedGraveyardCard gTaxOk ⟨0⟩ "Flash Escaper").id
  let gTaxStack := escCastFromGy gTaxOk ⟨0⟩ flOk 2 (settle := false)
  let stackMvOk := match gTaxStack.stack[0]? with
    | some se => match gTaxStack.findObject? se.objectId with
      | some so => gTaxStack.objectManaValue so == 2
      | none => false
    | none => false
  let gTaxDone := escPassAll gTaxStack
  let paidTaxOk := (gTaxDone.player ⟨0⟩).manaPool.total == 0 &&
    (namedPermanent gTaxDone "Flash Escaper").status.escaped
  -- (c) Escaping, dying (going back to graveyard, NOT exiled), and escaping a second time!
  let gRep0 := addGyFiller (addToGraveyard escMain escNonManaOnlyCard ⟨0⟩) ⟨0⟩ 6
  let id1 := (namedGraveyardCard gRep0 ⟨0⟩ "Free Escaper").id
  let gRep1 := escCastFromGy gRep0 ⟨0⟩ id1 3
  let perm1 := namedPermanent gRep1 "Free Escaper"
  let (gRepDied, _) := gRep1.move perm1.id (.graveyard ⟨0⟩) (cause := some (.oneShotEffect none none none))
  let id2 := (namedGraveyardCard gRepDied ⟨0⟩ "Free Escaper").id
  let gRep2 := escCastFromGy gRepDied ⟨0⟩ id2 3
  let repeatOk := (namedPermanent gRep2 "Free Escaper").status.escaped &&
    (gRep2.zoneObjects .exile).size == 6
  sorcBlocked && flashOk && taxNeedsExtra && stackMvOk && paidTaxOk && repeatOk &&
    escReplayOk gRep2

/-! ### 3. CR 702.138b — Definition of "Escaped" (Hand, Escape, Reanimate, Blink, Normal GY Cast, & Stack Copy CR 707.10f) -/

#guard
  -- *Phlage, Titan of Fire's Fury* CR 702.138b matrix:
  -- (a) Cast from hand → sacrifices itself.
  let gHand0 := withWhiteMana (withRedMana (addToHand (escMain.addMana ⟨0⟩ .colorless 1)
    phlageTitanOfFiresFury ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let phHand := (handCardNamed gHand0 ⟨0⟩ "Phlage, Titan of Fire's Fury").id
  let gHand1 := escCastFromHand gHand0 ⟨0⟩ phHand (target? := some (.player ⟨1⟩))
  let handSacrificed := !onBattlefield gHand1 "Phlage, Titan of Fire's Fury" &&
    (gHand1.player ⟨1⟩).life == 17
  -- (b) Escaped from graveyard → survives with `status.escaped == true`!
  let gEsc0 := withWhiteMana (withRedMana (addGyFiller (addToGraveyard escMain
    phlageTitanOfFiresFury ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2) ⟨0⟩ 2
  let phGy := (namedGraveyardCard gEsc0 ⟨0⟩ "Phlage, Titan of Fire's Fury").id
  let gEsc1 := escCastFromGy gEsc0 ⟨0⟩ phGy 5 (target? := some (.player ⟨1⟩))
  let escSurvived := onBattlefield gEsc1 "Phlage, Titan of Fire's Fury" &&
    (namedPermanent gEsc1 "Phlage, Titan of Fire's Fury").status.escaped &&
    (gEsc1.player ⟨1⟩).life == 17
  -- (c) Reanimated directly from graveyard → did NOT escape → sacrifices itself!
  let gRean0 := withBlackMana (addToHand (addToGraveyard escMain phlageTitanOfFiresFury ⟨0⟩)
    reanimate ⟨0⟩) ⟨0⟩ 1
  let phReanGy := (namedGraveyardCard gRean0 ⟨0⟩ "Phlage, Titan of Fire's Fury").id
  let reanId := (handCardNamed gRean0 ⟨0⟩ "Reanimate").id
  let gRean1 := escCastFromHand gRean0 ⟨0⟩ reanId (target? := some (.card phReanGy))
    (trigTarget? := some (.player ⟨1⟩))
  let gRean2 := escPassAll gRean1 (target? := some (.player ⟨1⟩))
  let reanSacrificed := !onBattlefield gRean2 "Phlage, Titan of Fire's Fury"
  -- (d) Escaped Phlage blinked with Cloudshift → CR 400.7 new object did NOT escape → sacrifices itself!
  let gBlink0 := withWhiteMana (addToHand gEsc1 cloudshift ⟨0⟩) ⟨0⟩ 1
  let phBfId := (namedPermanent gBlink0 "Phlage, Titan of Fire's Fury").id
  let csId := (handCardNamed gBlink0 ⟨0⟩ "Cloudshift").id
  let gBlink1 := escCastFromHand gBlink0 ⟨0⟩ csId (target? := some (.permanent phBfId))
    (trigTarget? := some (.player ⟨1⟩))
  let gBlink2 := escPassAll gBlink1 (target? := some (.player ⟨1⟩))
  let blinkSacrificed := !onBattlefield gBlink2 "Phlage, Titan of Fire's Fury"
  -- (e) Cast from graveyard via non-escape permission ("You may cast creature spells from your graveyard.")
  -- → did NOT escape → sacrifices itself!
  let gNormGy0 := addPermanent escMain escGyCastPermCard ⟨0⟩ ⟨0⟩
  let gNormGy0 := withWhiteMana (withRedMana (addToGraveyard (gNormGy0.addMana ⟨0⟩ .colorless 1)
    phlageTitanOfFiresFury ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let phNormGy := (namedGraveyardCard gNormGy0 ⟨0⟩ "Phlage, Titan of Fire's Fury").id
  let gNormGy1 := mustApply gNormGy0 ⟨0⟩ (.cast phNormGy)
  let gNormGy2 :=
    match gNormGy1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let normIdx := (opts.findIdx? fun o =>
        match o with | .normalStatic => true | _ => false).getD 0
      mustApply gNormGy1 ⟨0⟩ (.chooseMode normIdx)
    | _ => gNormGy1
  let gNormGy3 := escPassAll (mustApply gNormGy2 ⟨0⟩ .pay) (target? := some (.player ⟨1⟩))
  let normGySacrificed := !onBattlefield gNormGy3 "Phlage, Titan of Fire's Fury"
  handSacrificed && escSurvived && reanSacrificed && blinkSacrificed && normGySacrificed &&
    escReplayOk gEsc1 && escReplayOk gBlink2 && escReplayOk gNormGy3

#guard
  -- CR 702.138b + CR 707.10f: Copying an escaped permanent spell on the stack!
  -- Cast *Phlage* with Escape; respond with "Copy target permanent spell you control."
  -- The copy resolves first as a token that did NOT escape → sacrifices itself to Phlage's trigger!
  -- Then the original escaped *Phlage* resolves → survives with `status.escaped == true`!
  let g0 := withWhiteMana (withRedMana (addToHand (addGyFiller
    (addToGraveyard escMain phlageTitanOfFiresFury ⟨0⟩) ⟨0⟩ 5) escCopyPermSpell ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let phGy := (namedGraveyardCard g0 ⟨0⟩ "Phlage, Titan of Fire's Fury").id
  let gStack := withBlueMana (escCastFromGy g0 ⟨0⟩ phGy 5 (settle := false)) ⟨0⟩ 1
  let spellId := gStack.stack[0]!.objectId
  let copySpellId := (handCardNamed gStack ⟨0⟩ "Copy Permanent Spell").id
  let gCopied := mustApply (proposeTargeted gStack ⟨0⟩ copySpellId (.card spellId)) ⟨0⟩ .pay
  let gDone := escPassAll gCopied (target? := some (.player ⟨1⟩))
  let phlages := gDone.battlefield.filter (·.name == "Phlage, Titan of Fire's Fury")
  let onlyOrigSurvives := phlages.size == 1 && !phlages[0]!.printed.isToken &&
    phlages[0]!.status.escaped && (gDone.player ⟨1⟩).life == 14 && (gDone.player ⟨0⟩).life == 26
  -- Also test stack copy of escaped *Woe Strider*: copy resolves with 0 +1/+1 counters (token),
  -- original resolves with 2 +1/+1 counters (`escaped == true`)!
  let gW0 := withBlackMana (addToHand (addGyFiller
    (addToGraveyard escMain woeStrider ⟨0⟩) ⟨0⟩ 4) escCopyPermSpell ⟨0⟩) ⟨0⟩ 5
  let wGy := (namedGraveyardCard gW0 ⟨0⟩ "Woe Strider").id
  let gWStack := withBlueMana (escCastFromGy gW0 ⟨0⟩ wGy 4 (settle := false)) ⟨0⟩ 1
  let wSpellId := gWStack.stack[0]!.objectId
  let wCopyId := (handCardNamed gWStack ⟨0⟩ "Copy Permanent Spell").id
  let gWCopied := mustApply (proposeTargeted gWStack ⟨0⟩ wCopyId (.card wSpellId)) ⟨0⟩ .pay
  let gWDone := escPassAll gWCopied
  let wsTok? := gWDone.battlefield.find? (fun o => o.name == "Woe Strider" && o.printed.isToken)
  let wsOrig? := gWDone.battlefield.find? (fun o => o.name == "Woe Strider" && !o.printed.isToken)
  let wsCopyZero := match wsTok? with
    | some t => !t.status.escaped && t.status.counterCount .plusOnePlusOne == 0
    | none => false
  let wsOrigTwo := match wsOrig? with
    | some o => o.status.escaped && o.status.counterCount .plusOnePlusOne == 2
    | none => false
  onlyOrigSurvives && wsCopyZero && wsOrigTwo && escReplayOk gDone && escReplayOk gWDone

/-! ### 4. CR 702.138c & CR 603.11 — `"Escapes with [counters]"`, `"Instead"`, Chosen Counters, & Linked `"When it enters this way."` -/

#guard
  -- *Woe Strider* & *Charred Graverobber*: 0 counters from hand, 2 / 1 +1/+1 counters when escaped;
  -- *Hardened Scales* & *Doubling Season* increase escape counters cleanly (CR 616.1g).
  let gWH0 := withBlackMana (addToHand escMain woeStrider ⟨0⟩) ⟨0⟩ 3
  let gWH1 := escCastFromHand gWH0 ⟨0⟩ (handCardNamed gWH0 ⟨0⟩ "Woe Strider").id
  let handZero := (namedPermanent gWH1 "Woe Strider").status.counterCount .plusOnePlusOne == 0 &&
    !(namedPermanent gWH1 "Woe Strider").status.escaped
  let gWE0 := withBlackMana (addGyFiller (addToGraveyard escMain woeStrider ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 5
  let gWE1 := escCastFromGy gWE0 ⟨0⟩ (namedGraveyardCard gWE0 ⟨0⟩ "Woe Strider").id 4
  let escTwo := (namedPermanent gWE1 "Woe Strider").status.counterCount .plusOnePlusOne == 2 &&
    (namedPermanent gWE1 "Woe Strider").status.escaped &&
    (namedPermanent gWE1 "Woe Strider").status.escapeReplacementApplied
  let gHS0 := addPermanent gWE0 hardenedScales ⟨0⟩ ⟨0⟩
  let gHS1 := escCastFromGy gHS0 ⟨0⟩ (namedGraveyardCard gHS0 ⟨0⟩ "Woe Strider").id 4
  let hsThree := (namedPermanent gHS1 "Woe Strider").status.counterCount .plusOnePlusOne == 3
  let gDS0 := addPermanent gWE0 doublingSeason ⟨0⟩ ⟨0⟩
  let gDS1 := escCastFromGy gDS0 ⟨0⟩ (namedGraveyardCard gDS0 ⟨0⟩ "Woe Strider").id 4
  let dsFour := (namedPermanent gDS1 "Woe Strider").status.counterCount .plusOnePlusOne == 4
  -- *Charred Graverobber*: 1 +1/+1 counter on escape.
  let gCG0 := withBlackMana (addGyFiller (addToGraveyard escMain charredGraverobber ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 5
  let gCG1 := escCastFromGy gCG0 ⟨0⟩ (namedGraveyardCard gCG0 ⟨0⟩ "Charred Graverobber").id 4
  let cgOne := (namedPermanent gCG1 "Charred Graverobber").status.counterCount .plusOnePlusOne == 1
  handZero && escTwo && hsThree && dsFour && cgOne && escReplayOk gWE1 && escReplayOk gDS1

#guard
  -- *Polukranos, Unchained*: enters with 6 +1/+1 counters from hand (and reanimated),
  -- enters with 12 +1/+1 counters (NOT 18!) when escaped!
  let gH0 := withGreenMana (withBlackMana (addToHand (escMain.addMana ⟨0⟩ .colorless 2)
    polukranosCard ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let gH1 := escCastFromHand gH0 ⟨0⟩ (handCardNamed gH0 ⟨0⟩ "Polukranos, Unchained").id
  let handSix := (namedPermanent gH1 "Polukranos, Unchained").status.counterCount .plusOnePlusOne == 6 &&
    gH1.snapshotPower (namedPermanent gH1 "Polukranos, Unchained") == 6
  let gE0 := withGreenMana (withBlackMana (addGyFiller (addToGraveyard
    (escMain.addMana ⟨0⟩ .colorless 4) polukranosCard ⟨0⟩) ⟨0⟩ 6) ⟨0⟩ 1) ⟨0⟩ 1
  let gE1 := escCastFromGy gE0 ⟨0⟩ (namedGraveyardCard gE0 ⟨0⟩ "Polukranos, Unchained").id 6
  let escTwelve := (namedPermanent gE1 "Polukranos, Unchained").status.counterCount .plusOnePlusOne == 12 &&
    gE1.snapshotPower (namedPermanent gE1 "Polukranos, Unchained") == 12 &&
    (namedPermanent gE1 "Polukranos, Unchained").status.escaped
  handSix && escTwelve && escReplayOk gH1 && escReplayOk gE1

#guard
  -- *Tizerus Charger* (CR 702.138c + CR 616.1e):
  -- Cast from hand → no prompt, 0 counters, no flying.
  -- Escaped → pauses on `Pending.chooseReplacement` with BOTH `+1/+1` and `flying` choices!
  let gH0 := withBlackMana (addToHand escMain tizerusChargerCard ⟨0⟩) ⟨0⟩ 3
  let gH1 := escCastFromHand gH0 ⟨0⟩ (handCardNamed gH0 ⟨0⟩ "Tizerus Charger").id
  let tcHand := namedPermanent gH1 "Tizerus Charger"
  let handClean := gH1.pending == .none &&
    tcHand.status.counterCount .plusOnePlusOne == 0 &&
    tcHand.status.counterCount .flying == 0 &&
    !gH1.hasFlying tcHand
  let gE0 := withBlackMana (addGyFiller (addToGraveyard escMain tizerusChargerCard ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 5
  let gEWait := escCastFromGy gE0 ⟨0⟩ (namedGraveyardCard gE0 ⟨0⟩ "Tizerus Charger").id 5
  let (promptOk, pickPlus1?, pickFlying?) :=
    match gEWait.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      let p1 := choices.find? (fun c =>
        match c.kind with | .entersWithChosenCounter _ .plusOnePlusOne true => true | _ => false)
      let fl := choices.find? (fun c =>
        match c.kind with | .entersWithChosenCounter _ .flying true => true | _ => false)
      (choices.size == 2 && p1.isSome && fl.isSome, p1, fl)
    | _ => (false, none, none)
  let gPlus1 := match pickPlus1? with
    | some rid => escPassAll (mustApply gEWait ⟨0⟩ (.chooseReplacement rid))
    | none => gEWait
  let tcP1 := namedPermanent gPlus1 "Tizerus Charger"
  let plus1Ok := tcP1.status.counterCount .plusOnePlusOne == 1 &&
    tcP1.status.counterCount .flying == 0 &&
    gPlus1.snapshotPower tcP1 == 4 && gPlus1.snapshotToughness tcP1 == 3 &&
    !gPlus1.hasFlying tcP1 && tcP1.status.escapeReplacementApplied
  let gFly := match pickFlying? with
    | some rid => escPassAll (mustApply gEWait ⟨0⟩ (.chooseReplacement rid))
    | none => gEWait
  let tcFl := namedPermanent gFly "Tizerus Charger"
  let flyingOk := tcFl.status.counterCount .plusOnePlusOne == 0 &&
    tcFl.status.counterCount .flying == 1 &&
    gFly.snapshotPower tcFl == 3 && gFly.snapshotToughness tcFl == 2 &&
    gFly.hasFlying tcFl && tcFl.status.escapeReplacementApplied
  handClean && promptOk && plus1Ok && flyingOk && escReplayOk gPlus1 && escReplayOk gFly

#guard
  -- CR 702.138c & CR 603.11 linked `"When it enters this way."` triggers:
  -- (a) Escaped *Pharika's Spawn* enters with 2 +1/+1 counters AND opponent sacrifices a non-Gorgon creature.
  let gSp0 := addPermanent (withBlackMana (addGyFiller (addToGraveyard escMain
    pharikasSpawnCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6) grizzlyBears ⟨1⟩ ⟨1⟩
  let gSp1 := Idle.settle (escCastFromGy gSp0 ⟨0⟩ (namedGraveyardCard gSp0 ⟨0⟩ "Pharika's Spawn").id 3) 20
  let spawnOk := (namedPermanent gSp1 "Pharika's Spawn").status.counterCount .plusOnePlusOne == 2 &&
    !onBattlefield gSp1 "Grizzly Bears"
  -- (b) CR 702.138c: Under *Solemnity* ("even if that replacement effect had no effect"),
  -- escaped *Pharika's Spawn* gets 0 +1/+1 counters YET `"When it enters this way"` STILL FIRES!
  let gSol0 := addPermanent gSp0 escSolemnityCard ⟨0⟩ ⟨0⟩
  let gSol1 := Idle.settle (escCastFromGy gSol0 ⟨0⟩ (namedGraveyardCard gSol0 ⟨0⟩ "Pharika's Spawn").id 3) 20
  let solemnityStillTriggers :=
    (namedPermanent gSol1 "Pharika's Spawn").status.counterCount .plusOnePlusOne == 0 &&
    (namedPermanent gSol1 "Pharika's Spawn").status.escapeReplacementApplied &&
    !onBattlefield gSol1 "Grizzly Bears"
  -- (c) Cast from hand → does NOT fire `"When it enters this way"`.
  let gSpHand0 := addPermanent (withBlackMana (addToHand escMain pharikasSpawnCard ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let gSpHand1 := escCastFromHand gSpHand0 ⟨0⟩ (handCardNamed gSpHand0 ⟨0⟩ "Pharika's Spawn").id
  let handNoTrigger := (namedPermanent gSpHand1 "Pharika's Spawn").status.counterCount .plusOnePlusOne == 0 &&
    !(namedPermanent gSpHand1 "Pharika's Spawn").status.escapeReplacementApplied &&
    onBattlefield gSpHand1 "Grizzly Bears"
  -- (d) CR 614.12 lookahead under *Dress Down*: replacement is stripped BEFORE entry, so 0 counters
  -- AND `"When it enters this way"` does NOT fire!
  let gDd0 := addPermanent gSp0 escDressDownCard ⟨0⟩ ⟨0⟩
  let gDd1 := escCastFromGy gDd0 ⟨0⟩ (namedGraveyardCard gDd0 ⟨0⟩ "Pharika's Spawn").id 3
  let dressDownNoTrigger :=
    (namedPermanent gDd1 "Pharika's Spawn").status.counterCount .plusOnePlusOne == 0 &&
    !(namedPermanent gDd1 "Pharika's Spawn").status.escapeReplacementApplied &&
    onBattlefield gDd1 "Grizzly Bears"
  -- (e) *Panharmonicon* (CR 603.2d) doubles `"When it enters this way"`, *Torpor Orb* suppresses it!
  let gDrawBase := withBlueMana (addGyFiller (addToGraveyard escMain escLinkedDrawCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let gPan0 := addPermanent gDrawBase panharmonicon ⟨0⟩ ⟨0⟩
  let gPan1 := escCastFromGy gPan0 ⟨0⟩ (namedGraveyardCard gPan0 ⟨0⟩ "Escape Linked Scholar").id 3
  let panDoubles := (gPan1.player ⟨0⟩).hand.size == 2
  let gTorp0 := addPermanent gDrawBase torporOrb ⟨0⟩ ⟨0⟩
  let gTorp1 := escCastFromGy gTorp0 ⟨0⟩ (namedGraveyardCard gTorp0 ⟨0⟩ "Escape Linked Scholar").id 3
  let torpSuppresses := (gTorp1.player ⟨0⟩).hand.size == 0 &&
    (namedPermanent gTorp1 "Escape Linked Scholar").status.counterCount .plusOnePlusOne == 2
  -- (f) Escaped *Clone* (via *Underworld Breach*) copying *Escape Linked Scholar* enters with 2 counters
  -- and draws 1; hand-cast *Clone* copying an escaped *Escape Linked Scholar* gets 0 counters and draws 0!
  let gCl0 := addPermanent (addPermanent escMain escLinkedDrawCard ⟨1⟩ ⟨1⟩) underworldBreach ⟨0⟩ ⟨0⟩
  let oppScholarId := (namedPermanent gCl0 "Escape Linked Scholar").id
  let gCl0 := withBlueMana (addGyFiller (addToGraveyard gCl0 clone ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let cloneGy := (namedGraveyardCard gCl0 ⟨0⟩ "Clone").id
  let gCl1 := escCastFromGy gCl0 ⟨0⟩ cloneGy 3
  let gCl2 := escPickCloneCopy gCl1 ⟨0⟩ oppScholarId
  let clonedSelf? := gCl2.battlefield.find? (fun o => o.controller == some ⟨0⟩ && o.name == "Escape Linked Scholar")
  let escapedCloneOk := match clonedSelf? with
    | some c => c.status.escaped && c.status.counterCount .plusOnePlusOne == 2 &&
        (gCl2.player ⟨0⟩).hand.size == 1
    | none => false
  -- Give P0 another Clone in hand to copy P0's already-escaped Scholar:
  let gClH0 := withBlueMana (addToHand gCl2 clone ⟨0⟩) ⟨0⟩ 4
  let handBefore := (gClH0.player ⟨0⟩).hand.size
  let gClH1 := mustApply (mustApply gClH0 ⟨0⟩ (.cast (handCardNamed gClH0 ⟨0⟩ "Clone").id)) ⟨0⟩ .pay
  let gClH2 := escPassAll gClH1
  let escId := (clonedSelf?.map (·.id)).getD oppScholarId
  let gClH3 := escPickCloneCopy gClH2 ⟨0⟩ escId
  let clonesOfP0 := gClH3.battlefield.filter (fun o => o.controller == some ⟨0⟩ && o.name == "Escape Linked Scholar")
  let handCloneUnescaped := clonesOfP0.size == 2 &&
    clonesOfP0.any (fun o => !o.status.escaped && o.status.counterCount .plusOnePlusOne == 0) &&
    (gClH3.player ⟨0⟩).hand.size == handBefore - 1
  spawnOk && solemnityStillTriggers && handNoTrigger && dressDownNoTrigger &&
    panDoubles && torpSuppresses && escapedCloneOk && handCloneUnescaped &&
    escReplayOk gSol1 && escReplayOk gClH3

/-! ### 5. CR 702.138d — `"Escapes with [ability]"` (Layer-6 Static Ability Semantics) -/

#guard
  -- (a) `"This creature escapes with haste."`:
  -- Hand cast → no haste, watcher doesn't trigger, summoning sick (cannot attack).
  -- Escaped → HAS haste on entry (triggers `"Whenever a creature with haste enters"`!), CAN attack immediately!
  let gH0 := addPermanent (withRedMana (addToHand escMain escHasteCard ⟨0⟩) ⟨0⟩ 2) escHasteWatcher ⟨0⟩ ⟨0⟩
  let gH1 := escCastFromHand gH0 ⟨0⟩ (handCardNamed gH0 ⟨0⟩ "Escape Hound").id
  let handNoHaste := !gH1.hasHaste (namedPermanent gH1 "Escape Hound") && (gH1.player ⟨0⟩).life == 20
  let gE0 := addPermanent (withRedMana (addGyFiller (addToGraveyard escMain escHasteCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3)
    escHasteWatcher ⟨0⟩ ⟨0⟩
  let gE1 := escCastFromGy gE0 ⟨0⟩ (namedGraveyardCard gE0 ⟨0⟩ "Escape Hound").id 3
  let hound := namedPermanent gE1 "Escape Hound"
  let escHasHaste := hound.status.escaped && gE1.hasHaste hound && (gE1.player ⟨0⟩).life == 22
  -- Can declare attacker immediately on the turn it escaped!
  let gAtk := skipToPending gE1 .declareAttackers 20
  let canAttackNow := (gAtk.apply ⟨0⟩ (.declareAttackers #[hound.id] (defender := some ⟨1⟩))).isOk
  -- (b) Layer-6 semantics: *Dress Down* removes CR 702.138d haste while active, destroying *Dress Down* restores it!
  let gDd := addPermanent gE1 escDressDownCard ⟨1⟩ ⟨1⟩
  let ddStripped := !gDd.hasHaste (namedPermanent gDd "Escape Hound")
  let gDis0 := withWhiteMana (addToHand gDd escDestroyEnch ⟨0⟩) ⟨0⟩ 2
  let ddId := (namedPermanent gDis0 "Dress Down Esc").id
  let gRestored := escCastFromHand gDis0 ⟨0⟩ (handCardNamed gDis0 ⟨0⟩ "Disenchant Esc").id
    (target? := some (.permanent ddId))
  let ddRestored := gRestored.hasHaste (namedPermanent gRestored "Escape Hound")
  -- (c) Blinking clears `status.escaped` (CR 400.7), so the blinked permanent no longer has CR 702.138d haste!
  let gBl0 := withWhiteMana (addToHand gRestored cloudshift ⟨0⟩) ⟨0⟩ 1
  let hId := (namedPermanent gBl0 "Escape Hound").id
  let gBl1 := escCastFromHand gBl0 ⟨0⟩ (handCardNamed gBl0 ⟨0⟩ "Cloudshift").id
    (target? := some (.permanent hId))
  let blinkLostHaste := !(namedPermanent gBl1 "Escape Hound").status.escaped &&
    !gBl1.hasHaste (namedPermanent gBl1 "Escape Hound")
  -- (d) Multi-keyword (`flying and haste`) + combined counters & keyword (`two +1/+1 counters on it and haste`)
  let gM0 := withWhiteMana (addGyFiller (addToGraveyard escMain escMultiKwCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let gM1 := escCastFromGy gM0 ⟨0⟩ (namedGraveyardCard gM0 ⟨0⟩ "Escape Skyhound").id 3
  let sky := namedPermanent gM1 "Escape Skyhound"
  let multiKwOk := gM1.hasFlying sky && gM1.hasHaste sky
  let gC0 := withRedMana (addGyFiller (addToGraveyard escMain escCombinedCountersHasteCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let gC1 := escCastFromGy gC0 ⟨0⟩ (namedGraveyardCard gC0 ⟨0⟩ "Escape Berserker").id 3
  let bers := namedPermanent gC1 "Escape Berserker"
  let combinedOk := bers.status.counterCount .plusOnePlusOne == 2 && gC1.hasHaste bers
  handNoHaste && escHasHaste && canAttackNow && ddStripped && ddRestored && blinkLostHaste &&
    multiKwOk && combinedOk && escReplayOk gBl1 && escReplayOk gC1

#guard
  -- CR 702.138d quoted activated, triggered, and static abilities:
  -- (a) Activated: `"This creature escapes with \"{T}: Draw a card.\""`
  let gActH0 := withBlueMana (addToHand escMain escActivatedCard ⟨0⟩) ⟨0⟩ 2
  let gActH1 := escCastFromHand gActH0 ⟨0⟩ (handCardNamed gActH0 ⟨0⟩ "Escape Archivist").id
  let handNoAct := (gActH1.activatedAbilitiesOf (namedPermanent gActH1 "Escape Archivist")).isEmpty
  let gActE0 := withBlueMana (addGyFiller (addToGraveyard escMain escActivatedCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let gActE1 := escCastFromGy gActE0 ⟨0⟩ (namedGraveyardCard gActE0 ⟨0⟩ "Escape Archivist").id 3
  let arch := namedPermanent gActE1 "Escape Archivist"
  let escHasAct := (gActE1.activatedAbilitiesOf arch).size == 1
  -- Clear summoning sickness via granting haste or clearing sickness flag on next turn, then activate!
  let gActReady := gActE1.createEffect (.keywordsUntilEot arch.id #[Keyword.haste])
  let gActProp := mustApply gActReady ⟨0⟩ (.activate arch.id 0)
  let gActPaid := if gActProp.pending == .activateManaAbilities ⟨0⟩ then mustApply gActProp ⟨0⟩ .pay else gActProp
  let gActUsed := escPassAll gActPaid
  let actDrew := (gActUsed.player ⟨0⟩).hand.size == 1
  -- (b) Triggered (ETB): `"This creature escapes with \"When this creature enters, draw a card.\""`
  let gTrH0 := withWhiteMana (addToHand escMain escTriggeredCard ⟨0⟩) ⟨0⟩ 2
  let gTrH1 := escCastFromHand gTrH0 ⟨0⟩ (handCardNamed gTrH0 ⟨0⟩ "Escape Herald").id
  let trigHandZero := (gTrH1.player ⟨0⟩).hand.size == 0
  let gTrE0 := withWhiteMana (addGyFiller (addToGraveyard escMain escTriggeredCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let gTrE1 := escCastFromGy gTrE0 ⟨0⟩ (namedGraveyardCard gTrE0 ⟨0⟩ "Escape Herald").id 3
  let trigEscDrew := (gTrE1.player ⟨0⟩).hand.size == 1
  -- (c) Triggered (Attack): `"This creature escapes with \"Whenever this creature attacks, draw a card.\""`
  let gAtkE0 := withRedMana (addGyFiller (addToGraveyard escMain escAttackTrigCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let gAtkE1 := escCastFromGy gAtkE0 ⟨0⟩ (namedGraveyardCard gAtkE0 ⟨0⟩ "Escape Raider").id 3
  let raider := namedPermanent gAtkE1 "Escape Raider"
  let gAtkStep := skipToPending gAtkE1 .declareAttackers 20
  let gAtkDone := escPassAll (mustApply gAtkStep ⟨0⟩ (.declareAttackers #[raider.id] (defender := some ⟨1⟩)))
  let atkTrigDrew := (gAtkDone.player ⟨0⟩).hand.size == 1
  -- (d) Static: `"This creature escapes with \"Other creatures you control get +1/+1.\""`
  let gStH0 := addPermanent (withWhiteMana (addToHand escMain escStaticLordCard ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let gStH1 := escCastFromHand gStH0 ⟨0⟩ (handCardNamed gStH0 ⟨0⟩ "Escape Marshal").id
  let statHandUnbuffed := gStH1.snapshotPower (namedPermanent gStH1 "Grizzly Bears") == 2
  let gStE0 := addPermanent (withWhiteMana (addGyFiller (addToGraveyard escMain
    escStaticLordCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩
  let gStE1 := escCastFromGy gStE0 ⟨0⟩ (namedGraveyardCard gStE0 ⟨0⟩ "Escape Marshal").id 3
  let statEscBuffed := gStE1.snapshotPower (namedPermanent gStE1 "Grizzly Bears") == 3 &&
    gStE1.snapshotToughness (namedPermanent gStE1 "Grizzly Bears") == 3
  -- (e) Hand-cast *Clone* copying an escaped *Escape Marshal* does NOT inherit escaped status
  -- (doesn't buff Grizzly Bears further); escaped *Clone* DOES!
  let gClSt0 := withBlueMana (addToHand gStE1 clone ⟨0⟩) ⟨0⟩ 4
  let mId := (namedPermanent gClSt0 "Escape Marshal").id
  let gClSt1 := escPassAll (mustApply (mustApply gClSt0 ⟨0⟩ (.cast (handCardNamed gClSt0 ⟨0⟩ "Clone").id)) ⟨0⟩ .pay)
  let gClSt2 := escPickCloneCopy gClSt1 ⟨0⟩ mId
  let handCloneNoDoubleBuff := gClSt2.snapshotPower (namedPermanent gClSt2 "Grizzly Bears") == 3
  handNoAct && escHasAct && actDrew && trigHandZero && trigEscDrew && atkTrigDrew &&
    statHandUnbuffed && statEscBuffed && handCloneNoDoubleBuff &&
    escReplayOk gActUsed && escReplayOk gTrE1 && escReplayOk gStE1

/-! ### 6. Multiplayer (3-Player FFA / CR 800.4a, Two-Headed Giant CR 810.5), `Agent.choose` & Determinism -/

#guard
  -- 3-player FFA: Escaped *Pharika's Spawn* forces BOTH living opponents (Bob ⟨1⟩ and Charlie ⟨2⟩)
  -- to sacrifice a non-Gorgon creature, while ignoring a departed opponent (CR 800.4a).
  let g3p0 := skipTo (emptyHand (emptyHand (emptyHand miniThreePlayer ⟨0⟩) ⟨1⟩) ⟨2⟩) .precombatMain 40
  let g3p0 := addPermanent (addPermanent g3p0 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨2⟩ ⟨2⟩
  let g3p0 := withBlackMana (addGyFiller (addToGraveyard g3p0 pharikasSpawnCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6
  let g3p1 := Idle.settle (escCastFromGy g3p0 ⟨0⟩ (namedGraveyardCard g3p0 ⟨0⟩ "Pharika's Spawn").id 3) 30
  let bothSac := !onBattlefield g3p1 "Grizzly Bears" && !onBattlefield g3p1 "Hill Giant" &&
    (namedPermanent g3p1 "Pharika's Spawn").status.counterCount .plusOnePlusOne == 2
  -- CR 800.4a: If Charlie concedes before Pharika's Spawn escapes, only living opponent Bob sacrifices.
  let g3pDep := mustApply g3p0 ⟨2⟩ .concede
  let g3pDep1 := Idle.settle (escCastFromGy g3pDep ⟨0⟩ (namedGraveyardCard g3pDep ⟨0⟩ "Pharika's Spawn").id 3) 30
  let depOk := !onBattlefield g3pDep1 "Grizzly Bears" && escReplayOk g3pDep1
  -- Two-Headed Giant (CR 810.5): Seat 0's graveyard is isolated from teammate Seat 1's graveyard;
  -- Seat 0 cannot escape using cards in teammate Seat 1's graveyard!
  let g2hg0 := skipTo (emptyHand (emptyHand miniTwoHeadedGiant ⟨0⟩) ⟨1⟩) .precombatMain 40
  let g2hg0 := addGyFiller (addToGraveyard g2hg0 escNonManaOnlyCard ⟨0⟩) ⟨1⟩ 4
  let escId2hg := (namedGraveyardCard g2hg0 ⟨0⟩ "Free Escaper").id
  let thgIsolated := !(g2hg0.apply ⟨0⟩ (.cast escId2hg)).isOk
  -- `Agent.choose` handles *Tizerus Charger* `.entersWithChosenCounter` replacement prompt cleanly!
  let gAg0 := withBlackMana (addGyFiller (addToGraveyard escMain tizerusChargerCard ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 5
  let gAgWait := escCastFromGy gAg0 ⟨0⟩ (namedGraveyardCard gAg0 ⟨0⟩ "Tizerus Charger").id 5
  let agentOk := match Agent.choose gAgWait ⟨0⟩ with
    | some act =>
      match gAgWait.apply ⟨0⟩ act with
      | .ok gAgDone =>
        let gAgSettled := escPassAll gAgDone
        let tc := namedPermanent gAgSettled "Tizerus Charger"
        (tc.status.counterCount .plusOnePlusOne == 1 || tc.status.counterCount .flying == 1) &&
          escReplayOk gAgSettled
      | .error _ => false
    | none => false
  bothSac && depOk && thgIsolated && agentOk && escReplayOk g3p1

#guard
  -- Extra CR 702.138a–c edge cases:
  -- (a) CR 702.138b on an Instant spell ("If this spell escaped, draw a card.") + CR 707.10 stack copy:
  -- hand cast draws 0; escaped cast draws 1; stack copy of escaped instant draws 0 (only original draws 1)!
  let rtOk := escCardRoundTripOk escInstantCard && escCardRoundTripOk escZeroZeroLinkedCard
  let gIH0 := withRedMana (addToHand escMain escInstantCard ⟨0⟩) ⟨0⟩ 1
  let gIH1 := escCastFromHand gIH0 ⟨0⟩ (handCardNamed gIH0 ⟨0⟩ "Escaped Spark").id
    (target? := some (.player ⟨1⟩))
  let instHandOk := (gIH1.player ⟨1⟩).life == 18 && (gIH1.player ⟨0⟩).hand.size == 0
  let gIE0 := withRedMana (addGyFiller (addToGraveyard escMain escInstantCard ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let gIE1 := escCastFromGy gIE0 ⟨0⟩ (namedGraveyardCard gIE0 ⟨0⟩ "Escaped Spark").id 2
    (target? := some (.player ⟨1⟩))
  let instEscOk := (gIE1.player ⟨1⟩).life == 18 && (gIE1.player ⟨0⟩).hand.size == 1
  let gIC0 := withRedMana (addToHand (addGyFiller (addToGraveyard escMain escInstantCard ⟨0⟩) ⟨0⟩ 2)
    escCopyInstSpell ⟨0⟩) ⟨0⟩ 3
  let gICStack := withBlueMana (escCastFromGy gIC0 ⟨0⟩ (namedGraveyardCard gIC0 ⟨0⟩ "Escaped Spark").id 2
    (target? := some (.player ⟨1⟩)) (settle := false)) ⟨0⟩ 1
  let spId := gICStack.stack[0]!.objectId
  let cpId := (handCardNamed gICStack ⟨0⟩ "Copy Instant Esc").id
  let gICCopied := mustApply (proposeTargeted gICStack ⟨0⟩ cpId (.card spId)) ⟨0⟩ .pay
  let gICDone := escPassAll gICCopied
  let instCopyOk := (gICDone.player ⟨1⟩).life == 16 && (gICDone.player ⟨0⟩).hand.size == 1
  -- (b) CR 702.138a Layer-6 graveyard ability removal (*Yixlid Jailer*) strips printed Escape,
  -- and dual Escape costs (printed Escape + *Underworld Breach*) offer both options!
  let gJail0 := addPermanent (addGyFiller (addToGraveyard escMain escNonManaOnlyCard ⟨0⟩) ⟨0⟩ 3)
    escJailerCard ⟨1⟩ ⟨1⟩
  let jId := (namedGraveyardCard gJail0 ⟨0⟩ "Free Escaper").id
  let jailerStrips := (gJail0.playableEscapeCosts ⟨0⟩ (namedGraveyardCard gJail0 ⟨0⟩ "Free Escaper")
    escNonManaOnlyCard).isEmpty && !(gJail0.apply ⟨0⟩ (.cast jId)).isOk
  let gDual0 := addPermanent (withBlueMana (addGyFiller (addToGraveyard escMain escFlashCard ⟨0⟩) ⟨0⟩ 3)
    ⟨0⟩ 3) underworldBreach ⟨0⟩ ⟨0⟩
  let dId := (namedGraveyardCard gDual0 ⟨0⟩ "Flash Escaper").id
  let gDualProp := mustApply gDual0 ⟨0⟩ (.cast dId)
  let dualPromptOk := match gDualProp.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) => opts.size == 2
    | _ => false
  -- (c) CR 702.138c: `0/0` creature escaping under *Solemnity* enters with 0 counters, dies to
  -- CR 704.5f SBA, AND its linked `"When it enters this way, you draw a card."` trigger STILL draws!
  let gZZ0 := addPermanent (withBlueMana (addGyFiller (addToGraveyard escMain escZeroZeroLinkedCard ⟨0⟩)
    ⟨0⟩ 3) ⟨0⟩ 3) escSolemnityCard ⟨0⟩ ⟨0⟩
  let gZZ1 := escCastFromGy gZZ0 ⟨0⟩ (namedGraveyardCard gZZ0 ⟨0⟩ "Zero Escape Scholar").id 3
  let zzOk := !onBattlefield gZZ1 "Zero Escape Scholar" && (gZZ1.player ⟨0⟩).hand.size == 1
  rtOk && instHandOk && instEscOk && instCopyOk && jailerStrips && dualPromptOk && zzOk &&
    escReplayOk gICDone && escReplayOk gZZ1

end Mtg.Engine.Tests.Escape
