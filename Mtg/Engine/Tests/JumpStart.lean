import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Jump-Start (CR 702.133)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of **CR 702.133** (sole subrule **CR 702.133a**) and its
cross-CR interactions:
- Parser, AST (`MechanicKeyword.jumpStart`, `Keyword.jumpStart`,
  `KeywordAbility.hasJumpStart`, `CardDef.hasJumpStart`, `CastContextPred.jumpStartPaid`,
  `KeywordAbility.expand`, `KeywordAbility.matchesTag`), CR 612.2 `HasTextChange`
  immunity, CR 122.1b absence of jump-start counters, negative parse guards, and
  canonical `renderFullOracle` structural `BEq CardDef` round-trips across all 13
  official Gatherer paper Jump-start fixtures (*Beacon Bolt*, *Chemister's Insight*,
  *Dihada's Ploy*, *Direct Current*, *Filigree Racer*, *Gravitic Punch*,
  *Maximize Altitude*, *Maximize Velocity*, *Niv-Mizzet, Supreme*, *Quasiduplicate*,
  *Radical Idea*, *Risk Factor*, *Sonic Assault*), plus reminder-text, duplicate,
  `"with"`/`"without jump-start"`, `loseKeywords`, `cantHaveKeywords`, `Max speed —`,
  and `"If this spell was cast using its jump-start ability"` Oracle forms
- CR 702.133a core lifecycle & Gatherer rulings:
  - Cast from hand (no discard, resolves to graveyard) → immediate graveyard Jump-start
    cast on the same turn before an opponent acts (pays mana + discards a card as an
    additional cost, exiles on resolution)
  - Empty hand rejection (`canCast` / `mayPlayFromGraveyard` false, `castSpell` error)
  - Timing invariance: Sorceries restricted to main phase + empty stack (unless granted
    Flash); Instants castable on opponent's turn and in response on a non-empty stack
  - Leave-stack exile replacement on EVERY non-exile stack exit: resolution, countering
    (*Counterspell*), fizzling (CR 608.2b), bounce from stack (*Unsubstantiate*), tuck
    to library (*Memory Lapse*), already moving to exile (*Dissipate*), and CR 707.10
    stack copy (*Twincast* copy ceases to exist while original exiles), contrasted with
    hand-cast spells not being exiled
- Iconic Gatherer card behaviors & rulings:
  - *Beacon Bolt* (doesn't count itself on the stack; counts discarded instant/sorcery +
    exiled/graveyard instants/sorceries; ignores creatures/lands)
  - *Dihada's Ploy* (counts Jump-start discard + resolution discard + earlier turn discards)
  - *Sonic Assault* (tapped target still deals 2 damage; illegal target fizzles & exiles)
  - *Risk Factor* (opponent takes 4 vs. declines so you draw 3, both exiling on Jump-start)
  - *Gravitic Punch*, *Quasiduplicate*, *Maximize Altitude*, *Maximize Velocity*,
    *Chemister's Insight*, *Direct Current*, *Radical Idea*, and
    `"If this spell was cast using its jump-start ability"` conditional bonus
  - *Niv-Mizzet, Supreme* (exactly two colors in your graveyard: excludes 0/1/3 colors,
    Devoid, creatures, and opponent graveyard; includes 2-color split card *Fire // Ice*
    casting either half; still exiles if *Niv-Mizzet* leaves battlefield mid-stack)
  - *Filigree Racer* (ETB `{E}{E}{E}{E}`, Crew 1, attack trigger pays `{E}{E}`, reflexive
    trigger grants Jump-start until EOT to target instant/sorcery in your graveyard,
    exiles on leaving stack, and expires cleanly at cleanup CR 514.2 if unused)
- CR 702.133a `"if the resulting spell is an instant or sorcery spell"` gate:
  - Non-instant/non-sorcery cards (creature, artifact, enchantment, land) rejected even
    when granted Jump-start
  - Adventurer cards (CR 716: creature blocked, Instant Adventure allowed, resolves to
    Adventure exile CR 716.3d, countered/fizzled exiles normally)
  - Omen cards (CR 721: creature blocked, Sorcery Omen allowed, Jump-start replaces
    library shuffle with exile)
  - Modal DFCs (CR 712: creature front blocked, instant/sorcery back face allowed & exiled)
- CR 118.9d alternative costs, additional costs, simultaneous double-discard, taxes, `{X}`,
  Madness, *Rest in Peace*, & CR 734.1 reversal:
  - Alternative costs (*Fist of Suns*, *Overload*, *Spectacle*, CR 118.6a Suspend card)
    compose with Jump-start while still requiring the discard and exiling
  - Simultaneous mandatory discard (*Tormenting Voice* + Jump-start) requires 2 cards in
    hand and discards both; alternative additional cost (`"pay {2} or discard a card"`)
    preserves Jump-start discard on the `{2}` branch and requires 2 cards on the discard branch
  - Kicker, Thalia tax & Goblin Electromancer reduction, `{X}` spells, discard triggers,
    Madness CR 702.35a on discarded card, *Rest in Peace* on discarded card, and CR 734.1
    illegal-cast reversal
- Multiple graveyard cast permissions (`GyCastOption` choice with *Yawgmoth's Will* and
  Flashback), locks (Split Second, *Silence*, *Drannith Magistrate*, forbidden spell name),
  Layers 3 & 6 (`cantHaveKeywords`, graveyard ability removal, `Max speed —` CR 702.178b,
  CR 612.2 text-change immunity), 3-player FFA (opponent graveyard isolation & CR 800.4a
  departure), Two-Headed Giant per-head graveyard/hand isolation (CR 810.5), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def jsMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def jsEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def jsRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def jsIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def jsPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def jsInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def jsInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def jsInExile (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any (·.name == name)

private def jsInLibrary (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.library) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def jsWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def jsAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "jsAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.activePlayer != p || g.step != .precombatMain
        let g' :=
          match g.pending with
          | .none => mustApply g g.priority .pass
          | _ => applyIdle g
        go g' left' n
  go g false 200

/-- True when `g` is waiting for `p` to discard a card to pay a proposal discard cost. -/
private def jsIsDiscardPrompt (g : Game) (p : PlayerId) : Bool :=
  match g.pending with
  | .resolutionChoice q (.payProposalCost _ (.discardCard _)) => q == p
  | _ => false

/-- Discard `discId` to pay a pending `.payProposalCost _ (.discardCard _)` prompt. -/
private def jsPayDiscard (g : Game) (p : PlayerId) (discId : ObjectId) : Game :=
  mustApply g p (.discard discId)

/-- Choose a `.graveyardCastPermission` option matching `pred`. -/
private def jsPickGyOpt (g : Game) (p : PlayerId) (pred : GyCastOption → Bool) : Game :=
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.graveyardCastPermission opts)) =>
    match opts.findIdx? pred with
    | some idx => mustApply g p (.chooseMode idx)
    | none => panic! "jsPickGyOpt: no matching GyCastOption"
  | _ => panic! "jsPickGyOpt: expected .resolutionChoice (.chooseOption (.graveyardCastPermission ..))"

-- ============================================================================
-- Section 1: All 13 Official Gatherer Paper Jump-Start Fixtures
-- ============================================================================

private def jsBeaconBolt : CardDef :=
  fromOracle [
    "Beacon Bolt",
    "{1}{U}{R}",
    "Sorcery",
    "Beacon Bolt deals damage to target creature equal to the total number of instant and sorcery cards you own in exile and in your graveyard.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsChemistersInsight : CardDef :=
  fromOracle [
    "Chemister's Insight",
    "{3}{U}",
    "Instant",
    "Draw two cards.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsDihadasPloy : CardDef :=
  fromOracle [
    "Dihada's Ploy",
    "{1}{U}{B}",
    "Instant",
    "Draw two cards, then discard a card. You gain life equal to the number of cards you've discarded this turn.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsDirectCurrent : CardDef :=
  fromOracle [
    "Direct Current",
    "{1}{R}{R}",
    "Sorcery",
    "Direct Current deals 2 damage to any target.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsFiligreeRacer : CardDef :=
  fromOracle [
    "Filigree Racer",
    "{3}{R}",
    "Artifact — Vehicle",
    "5/5",
    "When this Vehicle enters, you get {E}{E}{E}{E} (four energy counters).",
    "Whenever this Vehicle attacks, you may pay {E}{E}. When you do, target instant or sorcery card in your graveyard gains jump-start until end of turn. (You may cast that card from your graveyard by discarding a card in addition to paying its other costs. Then exile it.)",
    "Crew 1"
  ]

private def jsGraviticPunch : CardDef :=
  fromOracle [
    "Gravitic Punch",
    "{3}{R}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target player.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsMaximizeAltitude : CardDef :=
  fromOracle [
    "Maximize Altitude",
    "{U}",
    "Sorcery",
    "Target creature gets +1/+1 and gains flying until end of turn.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsMaximizeVelocity : CardDef :=
  fromOracle [
    "Maximize Velocity",
    "{R}",
    "Sorcery",
    "Target creature gets +1/+1 and gains haste until end of turn.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsNivMizzetSupreme : CardDef :=
  fromOracle [
    "Niv-Mizzet, Supreme",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Avatar",
    "5/5",
    "Flying, hexproof from monocolored",
    "Each instant and sorcery card in your graveyard that's exactly two colors has jump-start. (You may cast that card from your graveyard by discarding a card in addition to paying its other costs. Then exile it.)"
  ]

private def jsQuasiduplicate : CardDef :=
  fromOracle [
    "Quasiduplicate",
    "{1}{U}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsRadicalIdea : CardDef :=
  fromOracle [
    "Radical Idea",
    "{1}{U}",
    "Instant",
    "Draw a card.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsRiskFactor : CardDef :=
  fromOracle [
    "Risk Factor",
    "{2}{R}",
    "Instant",
    "Target opponent may have Risk Factor deal 4 damage to them. If that player doesn't, you draw three cards.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsSonicAssault : CardDef :=
  fromOracle [
    "Sonic Assault",
    "{1}{U}{R}",
    "Instant",
    "Tap target creature. Sonic Assault deals 2 damage to that creature's controller.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

-- Supporting test fixtures
private def jsBear : CardDef :=
  fromOracle ["Grizzly Bears", "{1}{G}", "Creature — Bear", "2/2"]

private def jsBigBear : CardDef :=
  fromOracle ["Hill Giant", "{3}{R}", "Creature — Giant", "3/3"]

private def jsFodder : CardDef :=
  fromOracle ["Forest Fodder", "{G}", "Creature — Elf", "1/1"]

private def jsCounterspell : CardDef :=
  fromOracle ["Counterspell", "{U}{U}", "Instant", "Counter target spell."]

private def jsUnsubstantiate : CardDef :=
  fromOracle ["Unsubstantiate", "{1}{U}", "Instant", "Return target spell or creature to its owner's hand."]

private def jsMemoryLapse : CardDef :=
  fromOracle ["Aether Tuck", "{1}{U}", "Instant", "The owner of target spell or creature puts it on their choice of the top or bottom of their library."]

private def jsDissipate : CardDef :=
  fromOracle ["Dissipate", "{1}{U}{U}", "Instant", "Counter target spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard."]

private def jsTwincast : CardDef :=
  fromOracle ["Twincast", "{U}{U}", "Instant", "Copy target instant or sorcery spell. You may choose new targets for the copy."]

private def jsMurder : CardDef :=
  fromOracle ["Murder", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def jsLightningBolt : CardDef :=
  fromOracle ["Lightning Bolt", "{R}", "Instant", "Lightning Bolt deals 3 damage to any target."]

private def jsDivination : CardDef :=
  fromOracle ["Divination", "{2}{U}", "Sorcery", "Draw two cards."]

private def jsJumpStartWatcher : CardDef :=
  fromOracle [
    "Jump-Start Watcher", "{1}{U}", "Instant",
    "Draw a card. If this spell was cast using its jump-start ability, draw two cards.",
    "Jump-start"
  ]

private def jsTwoColorInstant : CardDef :=
  fromOracle ["Izzet Spark", "{U}{R}", "Instant", "Izzet Spark deals 2 damage to any target."]

private def jsTwoColorSorcery : CardDef :=
  fromOracle ["Boros Blast", "{R}{W}", "Sorcery", "Boros Blast deals 3 damage to any target."]

private def jsZeroColorInstant : CardDef :=
  fromOracle ["Colorless Ping", "{2}", "Instant", "Colorless Ping deals 1 damage to any target."]

private def jsDevoidTwoPipInstant : CardDef :=
  fromOracle ["Devoid Spark", "{U}{R}", "Instant", "Devoid", "Devoid Spark deals 2 damage to any target."]

private def jsThreeColorInstant : CardDef :=
  fromOracle ["Jeskai Spark", "{U}{R}{W}", "Instant", "Jeskai Spark deals 2 damage to any target."]

private def jsTwoColorCreature : CardDef :=
  fromOracle ["Izzet Goblin", "{U}{R}", "Creature — Goblin", "2/2"]

private def jsFireIce : CardDef :=
  fromOracle [
    "Fire", "{1}{R}", "Instant",
    "Fire deals 2 damage divided as you choose among one or two targets.",
    "//SPLIT//",
    "Ice", "{1}{U}", "Instant",
    "Tap target permanent.",
    "Draw a card."
  ]

-- ============================================================================
-- Section 2: Parser, AST, Expansion, TextChange & Round-Trip Checks
-- ============================================================================

#guard MechanicKeyword.jumpStart.oracleName == "jump-start"
#guard MechanicKeyword.ofName? "jump-start" == some .jumpStart
#guard SimpleKeyword.ofName? "Jump-start" == some (.mechanic .jumpStart)
#guard KeywordAbility.ofSimpleName? "Jump-start" == some Keyword.jumpStart
#guard Keyword.jumpStart.isCumulative == false
#guard KeywordAbility.merge #[Keyword.jumpStart] #[Keyword.jumpStart] == #[Keyword.jumpStart]
#guard HasTextChange.applyTextChanges #[.replaceColorWord .blue .red, .replaceCreatureType .goblin .elf] Keyword.jumpStart == Keyword.jumpStart
#guard CounterKind.keywordCounters.all (fun (_, kw) => kw != Keyword.jumpStart)

-- Negative parse guards
#guard jsIsErr (parseOracleCard "Bad One\n{U}\nInstant\nDraw a card.\nJump start")
#guard jsIsErr (parseOracleCard "Bad Two\n{U}\nInstant\nDraw a card.\nJump-start {1}{R}")
#guard jsIsErr (parseOracleCard "Bad Three\n{U}\nInstant\nDraw a card.\nJumpstart")

-- All 13 official Gatherer paper Jump-start fixtures parse cleanly and round-trip structurally
#guard [
  jsBeaconBolt, jsChemistersInsight, jsDihadasPloy, jsDirectCurrent,
  jsFiligreeRacer, jsGraviticPunch, jsMaximizeAltitude, jsMaximizeVelocity,
  jsNivMizzetSupreme, jsQuasiduplicate, jsRadicalIdea, jsRiskFactor, jsSonicAssault
].all jsRoundtripOk

#guard jsBeaconBolt.hasJumpStart
#guard jsChemistersInsight.hasJumpStart
#guard jsDihadasPloy.hasJumpStart
#guard jsDirectCurrent.hasJumpStart
#guard jsGraviticPunch.hasJumpStart
#guard jsMaximizeAltitude.hasJumpStart
#guard jsMaximizeVelocity.hasJumpStart
#guard jsQuasiduplicate.hasJumpStart
#guard jsRadicalIdea.hasJumpStart
#guard jsRiskFactor.hasJumpStart
#guard jsSonicAssault.hasJumpStart
#guard !jsFiligreeRacer.hasJumpStart
#guard !jsNivMizzetSupreme.hasJumpStart

-- Keyword predicates, removals, prohibitions, Max speed, and CastContextPred round-trips
private def jsPredicateCard : CardDef :=
  fromOracle [
    "Jump-Start Checker", "{1}{U}", "Enchantment",
    "Instant and sorcery cards in your graveyard have jump-start.",
    "Instant and sorcery cards in your graveyard can't have jump-start."
  ]
private def jsLoseKwCard : CardDef :=
  fromOracle [
    "Jump-Start Stripper", "{1}{U}", "Enchantment",
    "Instant and sorcery cards in your graveyard lose jump-start."
  ]
private def jsMaxSpeedCard : CardDef :=
  fromOracle [
    "Speedy Insight", "{1}{U}", "Instant",
    "Max speed — Jump-start",
    "Draw a card."
  ]

#guard jsRoundtripOk jsJumpStartWatcher
#guard jsRoundtripOk jsPredicateCard
#guard jsRoundtripOk jsLoseKwCard
#guard jsRoundtripOk jsMaxSpeedCard

-- ============================================================================
-- Section 3: Core CR 702.133a Lifecycle, Empty Hand, Timing & Leave-Stack Exile
-- ============================================================================

-- 3a. Hand cast (no discard, resolves to graveyard) -> immediate graveyard Jump-start
-- cast on the same turn before opponent acts (pays mana + discards, resolves & exiles)
#guard
  let g0 := jsEveryColor (addToHand (addToHand jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let cardId := (handCardNamed g0 ⟨0⟩ "Radical Idea").id
  let handBefore := (g0.handObjects ⟨0⟩).size
  -- Cast from hand: no discard prompt!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cardId)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  -- After hand cast: active player still has priority on same turn, Radical Idea is in graveyard!
  let gyObj := namedGraveyardCard g2 ⟨0⟩ "Radical Idea"
  let activeHasPrio := g2.priority == ⟨0⟩ && g2.canCast ⟨0⟩ gyObj
  -- Immediately cast via Jump-start from graveyard, discarding Forest Fodder
  let fodderId := (handCardNamed g2 ⟨0⟩ "Forest Fodder").id
  let g3 := mustApply g2 ⟨0⟩ (.cast gyObj.id)
  let g4 := mustApply g3 ⟨0⟩ .pay
  let promptedDiscard := jsIsDiscardPrompt g4 ⟨0⟩
  let g5 := jsPayDiscard g4 ⟨0⟩ fodderId
  let onStack := g5.stack.size == 1 && g5.castViaJumpStart (g5.object! g5.stack[0]!.objectId)
  let g6 := Idle.settle g5 40
  let replayed := g0.replayEvents (g6.events.extract g0.events.size g6.events.size)
  handBefore == 2 && activeHasPrio && promptedDiscard && onStack &&
    jsInGraveyard g6 ⟨0⟩ "Forest Fodder" &&
    jsInExile g6 "Radical Idea" && !jsInGraveyard g6 ⟨0⟩ "Radical Idea" &&
    (g6.handObjects ⟨0⟩).size == 2 &&
    jsInExile replayed "Radical Idea" && replayed.events.size == g6.events.size

-- 3b. Empty hand rejection & `hasGameStatePriorityAction`: cannot cast Jump-start without a card
-- in hand to discard; `hasGameStatePriorityAction` is false with empty hand and true with hand card + mana
#guard
  let g0 := jsEveryColor (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) ⟨0⟩ 6
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let gWithCard := addToHand g0 jsFodder ⟨0⟩
  !g0.mayPlayFromGraveyard ⟨0⟩ gyObj &&
    !g0.canCast ⟨0⟩ gyObj &&
    !g0.canCastWithJumpStart ⟨0⟩ gyObj jsRadicalIdea &&
    !g0.hasGameStatePriorityAction ⟨0⟩ &&
    gWithCard.hasGameStatePriorityAction ⟨0⟩ &&
    jsIsErr (g0.castSpell ⟨0⟩ gyObj.id)

-- 3c. Timing invariance: Sorcery (*Direct Current*) blocked on opponent's turn & non-empty stack;
-- Instant (*Radical Idea*) legal on opponent's turn & in response on non-empty stack
#guard
  let g0 := jsEveryColor (addToHand (addToGraveyard (addToGraveyard jsMain jsDirectCurrent ⟨0⟩) jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let dcGy := namedGraveyardCard g0 ⟨0⟩ "Direct Current"
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let canDcMainEmpty := g0.canCast ⟨0⟩ dcGy
  -- Put a spell on the stack so stack is non-empty
  let g1 := addToHand g0 jsLightningBolt ⟨0⟩
  let boltId := (handCardNamed g1 ⟨0⟩ "Lightning Bolt").id
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast boltId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let canDcNonEmpty := g2.canCast ⟨0⟩ dcGy
  let canRiNonEmpty := g2.canCast ⟨0⟩ riGy
  -- Advance to opponent's main phase and pass priority to P0
  let gOpp := jsPassTo (jsAdvanceToMainOf g0 ⟨1⟩) ⟨0⟩
  let dcOpp := namedGraveyardCard gOpp ⟨0⟩ "Direct Current"
  let riOpp := namedGraveyardCard gOpp ⟨0⟩ "Radical Idea"
  canDcMainEmpty && !canDcNonEmpty && canRiNonEmpty &&
    !gOpp.canCast ⟨0⟩ dcOpp && gOpp.canCast ⟨0⟩ riOpp

-- 3d. Sorcery with granted Flash CAN be jump-started on opponent's turn
#guard
  let flashGrantor := fromOracle [
    "Quicken Leyline", "{2}{U}", "Enchantment",
    "You may cast sorcery spells as though they had flash."
  ]
  let g0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsDirectCurrent ⟨0⟩) jsFodder ⟨0⟩) flashGrantor ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let gOpp := jsPassTo (jsAdvanceToMainOf g0 ⟨1⟩) ⟨0⟩
  let dcOpp := namedGraveyardCard gOpp ⟨0⟩ "Direct Current"
  gOpp.canCast ⟨0⟩ dcOpp

-- 3e. Leave-stack exile on Counterspell (countered -> exiled, NOT graveyard)
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsCounterspell ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let csId := (handCardNamed g2 ⟨1⟩ "Counterspell").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast csId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInExile g3 "Radical Idea" && !jsInGraveyard g3 ⟨0⟩ "Radical Idea"

-- 3f. Leave-stack exile on Fizzle (all targets illegal CR 608.2b -> exiled, NOT graveyard)
#guard
  let g0 := jsEveryColor (jsEveryColor (addPermanent (addToHand (addToHand (addToGraveyard jsMain jsSonicAssault ⟨0⟩) jsFodder ⟨0⟩) jsMurder ⟨1⟩) jsBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let saGy := namedGraveyardCard g0 ⟨0⟩ "Sonic Assault"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast saGy.id)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let murderId := (handCardNamed g2 ⟨1⟩ "Murder").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast murderId)) ⟨1⟩ (.target (.permanent bearId))) ⟨1⟩ .pay) 40
  (g3.player ⟨1⟩).life == 20 &&
    jsInExile g3 "Sonic Assault" && !jsInGraveyard g3 ⟨0⟩ "Sonic Assault"

-- 3g. Leave-stack exile on Bounce from stack (*Unsubstantiate* -> exiled, NOT returned to hand!)
-- and *Remand* counter-to-hand replacement (CR 614.6 / 616.1 -> ALWAYS exiled, NOT returned to hand!)
#guard
  let remand := fromOracle [
    "Remand", "{1}{U}", "Instant",
    "Counter target spell. If that spell is countered this way, put it into its owner's hand instead of into that player's graveyard.",
    "Draw a card."
  ]
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsUnsubstantiate ⟨1⟩) remand ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let unsubId := (handCardNamed g2 ⟨1⟩ "Unsubstantiate").id
  let gUnsub := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast unsubId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  let remId := (handCardNamed g2 ⟨1⟩ "Remand").id
  let gRem := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast remId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInExile gUnsub "Radical Idea" && !jsInHand gUnsub ⟨0⟩ "Radical Idea" && !jsInGraveyard gUnsub ⟨0⟩ "Radical Idea" &&
    jsInExile gRem "Radical Idea" && !jsInHand gRem ⟨0⟩ "Radical Idea" && !jsInGraveyard gRem ⟨0⟩ "Radical Idea"

-- 3h. Leave-stack exile on Tuck to library (*Memory Lapse* -> exiled, NOT library!)
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsMemoryLapse ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let mlId := (handCardNamed g2 ⟨1⟩ "Aether Tuck").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast mlId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInExile g3 "Radical Idea" && !jsInLibrary g3 ⟨0⟩ "Radical Idea" && !jsInGraveyard g3 ⟨0⟩ "Radical Idea"

-- 3i. Already moving to exile (*Dissipate*) exiles cleanly with no spurious replacement prompt
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsDissipate ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let disId := (handCardNamed g2 ⟨1⟩ "Dissipate").id
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast disId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay
  let g4 := mustApply (mustApply g3 ⟨1⟩ .pass) ⟨0⟩ .pass
  g4.pending == .none && jsInExile g4 "Radical Idea"

-- 3j. CR 707.10 stack copy (*Twincast*): copy was NOT cast using Jump-start (ceases to exist;
-- `jumpStartPaid` is false on copy, true on original); original IS exiled
#guard
  let g0 := jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsJumpStartWatcher ⟨0⟩) jsFodder ⟨0⟩) jsTwincast ⟨0⟩) ⟨0⟩ 10
  let wGy := namedGraveyardCard g0 ⟨0⟩ "Jump-Start Watcher"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast wGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let origSpellId := g1.stack[0]!.objectId
  let tcId := (handCardNamed g1 ⟨0⟩ "Twincast").id
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast tcId)) ⟨0⟩ (.target (.card origSpellId))) ⟨0⟩ .pay
  let g3 := mustApply (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .pass
  let copyObj := g3.object! g3.stack.back!.objectId
  let copyNotJs := copyObj.isCopy && !g3.castViaJumpStart copyObj
  let origIsJs := g3.castViaJumpStart (g3.object! origSpellId)
  let g4 := Idle.settle g3 40
  let exileCount := ((g4.zoneObjects .exile).filter (·.name == "Jump-Start Watcher")).size
  copyNotJs && origIsJs && (g4.handObjects ⟨0⟩).size == 4 && exileCount == 1

-- 3k. Hand-cast spell with printed Jump-start bounced by *Unsubstantiate* returns to hand (NOT exiled!)
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand jsMain jsRadicalIdea ⟨0⟩) jsUnsubstantiate ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riId := (handCardNamed g0 ⟨0⟩ "Radical Idea").id
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast riId)) ⟨0⟩ .pay
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let unsubId := (handCardNamed g2 ⟨1⟩ "Unsubstantiate").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast unsubId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInHand g3 ⟨0⟩ "Radical Idea" && !jsInExile g3 "Radical Idea"

-- ============================================================================
-- Section 4: Iconic Gatherer Card Behaviors & Rulings
-- ============================================================================

-- 4a. *Beacon Bolt*: doesn't count itself on the stack; counts discarded instant + existing
-- graveyard sorcery + exiled instant; ignores creature in graveyard and creature in exile (total = 3)
#guard
  let g0 := addPermanent (addToHand (addToGraveyard (addToGraveyard (addToGraveyard jsMain jsBeaconBolt ⟨0⟩) jsDivination ⟨0⟩) jsBear ⟨0⟩) jsLightningBolt ⟨0⟩) jsBigBear ⟨1⟩ ⟨1⟩
  let g0 := insertObject (insertObject g0 jsRadicalIdea ⟨0⟩ .exile) jsFodder ⟨0⟩ .exile
  let g0 := jsEveryColor g0 ⟨0⟩ 6
  let bbGy := namedGraveyardCard g0 ⟨0⟩ "Beacon Bolt"
  let boltId := (handCardNamed g0 ⟨0⟩ "Lightning Bolt").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bbGy.id)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ .pay) ⟨0⟩ boltId
  let g2 := Idle.settle g1 40
  !onBattlefield g2 "Hill Giant" && jsInExile g2 "Beacon Bolt" && jsInGraveyard g2 ⟨0⟩ "Lightning Bolt"

-- 4b. *Dihada's Ploy* Gatherer ruling: counts Jump-start discard (1) + resolution discard (1) = 2 life gained!
#guard
  let g0 := jsEveryColor (addToHand (addToGraveyard jsMain jsDihadasPloy ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let dpGy := namedGraveyardCard g0 ⟨0⟩ "Dihada's Ploy"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast dpGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let disc2 := (g2.handObjects ⟨0⟩)[0]!.id
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.discard disc2)) 40
  (g3.player ⟨0⟩).life == 22 && jsInExile g3 "Dihada's Ploy"

-- 4c. *Sonic Assault* Gatherer ruling: can target an already-tapped creature and still deals 2 damage
#guard
  let g0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsSonicAssault ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.becomeTapped (g0.object! bearId)
  let saGy := namedGraveyardCard g0 ⟨0⟩ "Sonic Assault"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast saGy.id)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  (g1.player ⟨1⟩).life == 18 && jsInExile g1 "Sonic Assault"

-- 4d. *Risk Factor*: opponent chooses take 4 damage vs. decline (caster draws 3), both exiling on Jump-start
#guard
  let g0 := jsEveryColor (addToHand (addToGraveyard jsMain jsRiskFactor ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let rfGy := namedGraveyardCard g0 ⟨0⟩ "Risk Factor"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rfGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTake := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let gDecline := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40
  (gTake.player ⟨1⟩).life == 16 && (gTake.handObjects ⟨0⟩).size == 0 && jsInExile gTake "Risk Factor" &&
    (gDecline.player ⟨1⟩).life == 20 && (gDecline.handObjects ⟨0⟩).size == 3 && jsInExile gDecline "Risk Factor"

-- 4e. *Gravitic Punch*, *Maximize Altitude*, *Maximize Velocity*, *Quasiduplicate*, *Chemister's Insight*, *Direct Current*
#guard
  let gGp0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsGraviticPunch ⟨0⟩) jsFodder ⟨0⟩) jsBigBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let giantId := (namedPermanent gGp0 "Hill Giant").id
  let gpGy := namedGraveyardCard gGp0 ⟨0⟩ "Gravitic Punch"
  let gpFod := (handCardNamed gGp0 ⟨0⟩ "Forest Fodder").id
  let gGp1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply (mustApply gGp0 ⟨0⟩ (.cast gpGy.id)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ gpFod) 40
  let gMa0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsMaximizeAltitude ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearMa := (namedPermanent gMa0 "Grizzly Bears").id
  let maGy := namedGraveyardCard gMa0 ⟨0⟩ "Maximize Altitude"
  let maFod := (handCardNamed gMa0 ⟨0⟩ "Forest Fodder").id
  let gMa1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gMa0 ⟨0⟩ (.cast maGy.id)) ⟨0⟩ (.target (.permanent bearMa))) ⟨0⟩ .pay) ⟨0⟩ maFod) 40
  let gMv0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsMaximizeVelocity ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearMv := (namedPermanent gMv0 "Grizzly Bears").id
  let mvGy := namedGraveyardCard gMv0 ⟨0⟩ "Maximize Velocity"
  let mvFod := (handCardNamed gMv0 ⟨0⟩ "Forest Fodder").id
  let gMv1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gMv0 ⟨0⟩ (.cast mvGy.id)) ⟨0⟩ (.target (.permanent bearMv))) ⟨0⟩ .pay) ⟨0⟩ mvFod) 40
  let gQd0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsQuasiduplicate ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearQd := (namedPermanent gQd0 "Grizzly Bears").id
  let qdGy := namedGraveyardCard gQd0 ⟨0⟩ "Quasiduplicate"
  let qdFod := (handCardNamed gQd0 ⟨0⟩ "Forest Fodder").id
  let gQd1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gQd0 ⟨0⟩ (.cast qdGy.id)) ⟨0⟩ (.target (.permanent bearQd))) ⟨0⟩ .pay) ⟨0⟩ qdFod) 40
  let gCi0 := jsEveryColor (addToHand (addToGraveyard jsMain jsChemistersInsight ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let ciGy := namedGraveyardCard gCi0 ⟨0⟩ "Chemister's Insight"
  let ciFod := (handCardNamed gCi0 ⟨0⟩ "Forest Fodder").id
  let gCi1 := Idle.settle (jsPayDiscard (mustApply (mustApply gCi0 ⟨0⟩ (.cast ciGy.id)) ⟨0⟩ .pay) ⟨0⟩ ciFod) 40
  let gDc0 := jsEveryColor (addToHand (addToGraveyard jsMain jsDirectCurrent ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let dcGy := namedGraveyardCard gDc0 ⟨0⟩ "Direct Current"
  let dcFod := (handCardNamed gDc0 ⟨0⟩ "Forest Fodder").id
  let gDc1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ dcFod) 40
  (gGp1.player ⟨1⟩).life == 17 && jsInExile gGp1 "Gravitic Punch" &&
    gMa1.power (gMa1.object! bearMa) == 3 && gMa1.hasFlying (gMa1.object! bearMa) && jsInExile gMa1 "Maximize Altitude" &&
    gMv1.power (gMv1.object! bearMv) == 3 && gMv1.hasHaste (gMv1.object! bearMv) && jsInExile gMv1 "Maximize Velocity" &&
    (gQd1.battlefield.filter (·.name == "Grizzly Bears")).size == 2 && jsInExile gQd1 "Quasiduplicate" &&
    (gCi1.handObjects ⟨0⟩).size == 2 && jsInExile gCi1 "Chemister's Insight" &&
    (gDc1.player ⟨1⟩).life == 18 && jsInExile gDc1 "Direct Current"

-- ============================================================================
-- Section 5: *Niv-Mizzet, Supreme* & *Filigree Racer*
-- ============================================================================

-- 5a. *Niv-Mizzet, Supreme*: exactly two colors in YOUR graveyard (includes 2-color instant,
-- 2-color sorcery, and 2-color split card *Fire // Ice* casting either half; excludes 0/1/3 colors,
-- Devoid, 2-color creature, and opponent's graveyard); still exiles if Niv-Mizzet dies mid-stack!
#guard
  let g0 := addPermanent jsMain jsNivMizzetSupreme ⟨0⟩ ⟨0⟩
  let g0 := addToHand (jsEveryColor (jsEveryColor g0 ⟨0⟩ 10) ⟨1⟩ 10) jsFodder ⟨0⟩
  let g0 := addToHand g0 jsMurder ⟨1⟩
  let g0 := addToGraveyard g0 jsTwoColorInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsTwoColorSorcery ⟨0⟩
  let g0 := addToGraveyard g0 jsLightningBolt ⟨0⟩
  let g0 := addToGraveyard g0 jsZeroColorInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsDevoidTwoPipInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsThreeColorInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsTwoColorCreature ⟨0⟩
  let g0 := addToGraveyard g0 jsFireIce ⟨0⟩
  let g0 := addToGraveyard g0 jsTwoColorInstant ⟨1⟩
  let ok2Inst := g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Izzet Spark")
  let ok2Sorc := g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Boros Blast")
  let no1Col := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt")
  let no0Col := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Colorless Ping")
  let noDevoid := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Devoid Spark")
  let no3Col := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Jeskai Spark")
  let noCreat := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Izzet Goblin")
  let noOppGy := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨1⟩ "Izzet Spark")
  let fiObj := namedGraveyardCard g0 ⟨0⟩ "Fire"
  let okFire := g0.canCast ⟨0⟩ fiObj
  let okIce := g0.canCastSplitRight ⟨0⟩ fiObj
  let nivId := (namedPermanent g0 "Niv-Mizzet, Supreme").id
  let twoColorKill := fromOracle ["Terminate", "{B}{R}", "Instant", "Destroy target creature."]
  let g0 := addToHand g0 twoColorKill ⟨1⟩
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight fiObj.id)) ⟨0⟩ (.target (.permanent nivId))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let murderId := (handCardNamed g2 ⟨1⟩ "Murder").id
  let termId := (handCardNamed g2 ⟨1⟩ "Terminate").id
  let murderBlocked := jsIsErr (g2.apply ⟨1⟩ (.cast murderId))
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast termId)) ⟨1⟩ (.target (.permanent nivId))) ⟨1⟩ .pay) 40
  ok2Inst && ok2Sorc && no1Col && no0Col && noDevoid && no3Col && noCreat && noOppGy &&
    okFire && okIce && murderBlocked && !onBattlefield g3 "Niv-Mizzet, Supreme" &&
    jsInExile g3 "Fire" && !jsInGraveyard g3 ⟨0⟩ "Fire"

-- 5b. *Filigree Racer*: ETB {E}{E}{E}{E}, Crew 1, attack trigger pays {E}{E}, reflexive trigger
-- grants Jump-start until EOT to target instant/sorcery in your graveyard; castable + exiled,
-- and expires cleanly at cleanup (CR 514.2) if unused!
#guard
  let g0 := jsEveryColor (addToHand (addToHand (addToGraveyard (addPermanent jsMain jsBear ⟨0⟩ ⟨0⟩) jsLightningBolt ⟨0⟩) jsFiligreeRacer ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let frId := (handCardNamed g0 ⟨0⟩ "Filigree Racer").id
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast frId)) ⟨0⟩ .pay) 40
  let got4Energy := (g1.player ⟨0⟩).counterCount .energy == 4
  let g2 := jsEveryColor (jsAdvanceToMainOf g1 ⟨0⟩) ⟨0⟩ 10
  let racerId := (namedPermanent g2 "Filigree Racer").id
  let bearId := (namedPermanent g2 "Grizzly Bears").id
  let boltGy := namedGraveyardCard g2 ⟨0⟩ "Lightning Bolt"
  let beforeGrant := !g2.canCast ⟨0⟩ boltGy
  let g3 := mustApply g2 ⟨0⟩ (.activate racerId 0)
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[bearId])) 40
  let gAtk := skipToPending g4 .declareAttackers 40
  let g5 := mustApply gAtk ⟨0⟩ (.declareAttackers #[racerId] (some ⟨1⟩))
  let g6 := mustApply (mustApply g5 ⟨0⟩ .pass) ⟨1⟩ .pass
  let g7 := mustApply g6 ⟨0⟩ .accept
  let g8 := Idle.settle (mustApply g7 ⟨0⟩ (.target (.card boltGy.id))) 40
  let paid2Energy := (g8.player ⟨0⟩).counterCount .energy == 2
  let boltAfter := namedGraveyardCard g8 ⟨0⟩ "Lightning Bolt"
  let grantedJs := g8.hasJumpStart boltAfter && g8.canCast ⟨0⟩ boltAfter
  let g8Mana := jsEveryColor g8 ⟨0⟩ 6
  let fodderId := (handCardNamed g8Mana ⟨0⟩ "Forest Fodder").id
  let gCast := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g8Mana ⟨0⟩ (.cast boltAfter.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  let gNext := jsAdvanceToMainOf g8 ⟨1⟩
  let boltNext := namedGraveyardCard gNext ⟨0⟩ "Lightning Bolt"
  got4Energy && beforeGrant && paid2Energy && grantedJs &&
    jsInExile gCast "Lightning Bolt" && !jsInGraveyard gCast ⟨0⟩ "Lightning Bolt" &&
    !gNext.hasJumpStart boltNext

-- ============================================================================
-- Section 6: CR 702.133a Instant/Sorcery Resulting-Spell Gate & Multi-Face Cards
-- ============================================================================

-- 6a. Non-instant/non-sorcery cards (Creature, Artifact, Enchantment, Land) CANNOT be
-- jump-started even when granted Jump-start by a continuous effect
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let landCard := fromOracle ["Plain Land", "Land", "{T}: Add {W}."]
  let artCard := fromOracle ["Test Relic", "{1}", "Artifact"]
  let enchCard := fromOracle ["Test Aura", "{1}{W}", "Enchantment"]
  let g0 := jsEveryColor (addToHand (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 jsBear ⟨0⟩) artCard ⟨0⟩) enchCard ⟨0⟩) landCard ⟨0⟩
  let bGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let aGy := namedGraveyardCard g0 ⟨0⟩ "Test Relic"
  let eGy := namedGraveyardCard g0 ⟨0⟩ "Test Aura"
  let lGy := namedGraveyardCard g0 ⟨0⟩ "Plain Land"
  g0.hasJumpStart bGy && !g0.canCastWithJumpStart ⟨0⟩ bGy jsBear && !g0.canCast ⟨0⟩ bGy &&
    g0.hasJumpStart aGy && !g0.canCastWithJumpStart ⟨0⟩ aGy artCard && !g0.canCast ⟨0⟩ aGy &&
    g0.hasJumpStart eGy && !g0.canCastWithJumpStart ⟨0⟩ eGy enchCard && !g0.canCast ⟨0⟩ eGy &&
    g0.hasJumpStart lGy && !g0.mayPlayFromGraveyard ⟨0⟩ lGy

-- 6b. Adventurer card (CR 716): creature main face blocked; Instant Adventure face allowed!
-- Resolves onto Adventure exile (CR 716.3d), and exiles on Counterspell!
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let advCard := fromOracle [
    "Giant Knight", "{3}{R}", "Creature — Giant Knight", "4/3",
    "//ADV//",
    "Stomp Shot", "{1}{R}", "Instant — Adventure",
    "Stomp Shot deals 2 damage to any target."
  ]
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) advCard ⟨0⟩) jsFodder ⟨0⟩) jsCounterspell ⟨1⟩) ⟨0⟩ 10) ⟨1⟩ 10
  let advGy := namedGraveyardCard g0 ⟨0⟩ "Giant Knight"
  let mainBlocked := !g0.canCast ⟨0⟩ advGy
  let advAllowed := g0.canCastAdventure ⟨0⟩ advGy
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castAdventure advGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let gRes := Idle.settle g1 40
  let exiledAdv := (gRes.zoneObjects .exile).find? (·.name == "Giant Knight")
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let csId := (handCardNamed g2 ⟨1⟩ "Counterspell").id
  let gCnt := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast csId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  mainBlocked && advAllowed &&
    (gRes.player ⟨1⟩).life == 18 && exiledAdv.isSome &&
    jsInExile gCnt "Giant Knight" && !jsInGraveyard gCnt ⟨0⟩ "Giant Knight"

-- 6c. Omen card (CR 721): creature main face blocked; Sorcery Omen face allowed, and
-- Jump-start replaces Omen's library shuffle on resolution with exile!
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let omenCard := fromOracle [
    "Omen Dragon", "{4}{R}", "Creature — Dragon", "4/4",
    "//OMEN//",
    "Fiery Omen", "{1}{R}", "Sorcery — Omen",
    "Fiery Omen deals 2 damage to any target."
  ]
  let g0 := jsEveryColor (addToHand (addToGraveyard (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) omenCard ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let omGy := namedGraveyardCard g0 ⟨0⟩ "Omen Dragon"
  let mainBlocked := !g0.canCast ⟨0⟩ omGy
  let omenAllowed := g0.canCastOmen ⟨0⟩ omGy
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castOmen omGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  mainBlocked && omenAllowed && (g1.player ⟨1⟩).life == 18 &&
    jsInExile g1 "Omen Dragon" && !jsInLibrary g1 ⟨0⟩ "Omen Dragon"

-- 6d. Modal DFC (CR 712): creature front face blocked; instant back face allowed & exiled!
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let mdfcCard := fromOracle [
    "Front Soldier", "{2}{W}", "Creature — Soldier", "2/2",
    "//",
    "Back Spark", "{R}", "Instant",
    "Back Spark deals 2 damage to any target."
  ]
  let g0 := jsEveryColor (addToHand (addToGraveyard (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) mdfcCard ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let mdGy := namedGraveyardCard g0 ⟨0⟩ "Front Soldier"
  let frontBlocked := !g0.canCast ⟨0⟩ mdGy
  let backAllowed := g0.canCastBackFace ⟨0⟩ mdGy
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castBackFace mdGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  frontBlocked && backAllowed && (g1.player ⟨1⟩).life == 18 &&
    jsInExile g1 "Front Soldier" && !jsInGraveyard g1 ⟨0⟩ "Front Soldier"

-- ============================================================================
-- Section 7: CR 118.9d Alternative Costs, Double Discard, Taxes, {X}, Madness & Reversal
-- ============================================================================

-- 7a. Alternative cost (static alt cost) + Jump-start (CR 118.9d):
-- still requires discarding a card and still exiles the spell when leaving the stack!
#guard
  let fistOfSuns := fromOracle [
    "Fist of Suns Pattern", "{3}", "Artifact",
    "You may pay {W}{U}{B}{R}{G} rather than pay the mana cost for instant and sorcery spells you cast."
  ]
  let bigJs := fromOracle [
    "Huge Insight", "{7}{U}", "Instant",
    "Draw two cards.",
    "Jump-start"
  ]
  -- Give P0 only {W}{U}{B}{R}{G} (5 mana, NOT enough for {7}{U}!) plus 1 card in hand to discard
  let g0 := jsEveryColor (addToHand (addToGraveyard (addPermanent jsMain fistOfSuns ⟨0⟩ ⟨0⟩) bigJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 1
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Huge Insight"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply g0 ⟨0⟩ (.cast gyObj.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  (g4.handObjects ⟨0⟩).size == 2 && jsInExile g4 "Huge Insight" && jsInGraveyard g4 ⟨0⟩ "Forest Fodder"

-- 7b. Overload + Jump-start (CR 118.9d): cast overloaded from graveyard via Jump-start,
-- still requires discarding a card and still exiles!
#guard
  let overloadJs := fromOracle [
    "Overloaded Destruction", "{1}{B}", "Sorcery",
    "Destroy target creature you don't control.",
    "Overload {3}{B}",
    "Jump-start"
  ]
  let g0 := jsEveryColor (addPermanent (addPermanent (addToHand (addToGraveyard jsMain overloadJs ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨1⟩ ⟨1⟩) jsBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Overloaded Destruction"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply g0 ⟨0⟩ (.cast gyObj.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  (g4.battlefield.filter (·.name == "Grizzly Bears")).isEmpty && jsInExile g4 "Overloaded Destruction"

-- 7c. Spectacle + Jump-start (CR 118.9d): opponent lost life this turn unlocks Spectacle alt cost
-- alongside Jump-start (still requires discard & exiles)!
#guard
  let specJs := fromOracle [
    "Spectacle Insight", "{4}{U}", "Sorcery",
    "Draw two cards.",
    "Spectacle {1}{U}",
    "Jump-start"
  ]
  let g0 := addToHand (addToGraveyard jsMain specJs ⟨0⟩) jsFodder ⟨0⟩
  let g0 := withMana (g0.loseLife ⟨1⟩ 1) ⟨0⟩ .blue 2
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Spectacle Insight"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply g0 ⟨0⟩ (.cast gyObj.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  (g4.handObjects ⟨0⟩).size == 2 && jsInExile g4 "Spectacle Insight"

-- 7d. CR 118.6a no-mana-cost Suspend sorcery with Jump-start: blocked alone, castable via
-- Jump-start + *Fist of Suns* alternative cost (with discard & exile)!
#guard
  let noCostJs := fromOracle [
    "Ancestral Jump", "Sorcery",
    "Suspend 4—{U}",
    "Draw three cards.",
    "Jump-start"
  ]
  let fistOfSuns := fromOracle [
    "Fist of Suns Pattern", "{3}", "Artifact",
    "You may pay {W}{U}{B}{R}{G} rather than pay the mana cost for instant and sorcery spells you cast."
  ]
  let gNoAlt := jsEveryColor (addToHand (addToGraveyard jsMain noCostJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 4
  let gyBlocked := namedGraveyardCard gNoAlt ⟨0⟩ "Ancestral Jump"
  let blockedAlone := !gNoAlt.canCast ⟨0⟩ gyBlocked && jsIsErr (gNoAlt.castSpell ⟨0⟩ gyBlocked.id)
  let gWithAlt := addPermanent gNoAlt fistOfSuns ⟨0⟩ ⟨0⟩
  let gyAlt := namedGraveyardCard gWithAlt ⟨0⟩ "Ancestral Jump"
  let fodderId := (handCardNamed gWithAlt ⟨0⟩ "Forest Fodder").id
  let legalWithAlt := gWithAlt.canCast ⟨0⟩ gyAlt
  let g1 := mustApply gWithAlt ⟨0⟩ (.cast gyAlt.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  blockedAlone && legalWithAlt && (g4.handObjects ⟨0⟩).size == 3 && jsInExile g4 "Ancestral Jump"

-- 7e. Simultaneous mandatory discard + Jump-start (*Tormenting Voice* with Jump-start):
-- blocked with 1 card in hand; legal with 2 cards in hand and discards BOTH cards!
#guard
  let tVoice := fromOracle [
    "Tormenting Voice", "{1}{R}", "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards.",
    "Jump-start"
  ]
  let gOne := jsEveryColor (addToHand (addToGraveyard jsMain tVoice ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let tvOne := namedGraveyardCard gOne ⟨0⟩ "Tormenting Voice"
  let blockedWithOne := !gOne.canCast ⟨0⟩ tvOne && !gOne.canCastWithJumpStart ⟨0⟩ tvOne tVoice
  let gTwo := addToHand gOne jsBear ⟨0⟩
  let tvTwo := namedGraveyardCard gTwo ⟨0⟩ "Tormenting Voice"
  let fodderId := (handCardNamed gTwo ⟨0⟩ "Forest Fodder").id
  let bearId := (handCardNamed gTwo ⟨0⟩ "Grizzly Bears").id
  let legalWithTwo := gTwo.canCast ⟨0⟩ tvTwo
  let g1 := mustApply (mustApply gTwo ⟨0⟩ (.cast tvTwo.id)) ⟨0⟩ .pay
  let g2 := jsPayDiscard g1 ⟨0⟩ fodderId
  let secondPrompt := jsIsDiscardPrompt g2 ⟨0⟩
  let g3 := Idle.settle (jsPayDiscard g2 ⟨0⟩ bearId) 40
  blockedWithOne && legalWithTwo && secondPrompt &&
    jsInGraveyard g3 ⟨0⟩ "Forest Fodder" && jsInGraveyard g3 ⟨0⟩ "Grizzly Bears" &&
    jsInExile g3 "Tormenting Voice" && (g3.handObjects ⟨0⟩).size == 2

-- 7f. Alternative additional cost ("pay {2} or discard a card") + Jump-start:
-- choosing the {2} branch (`true`) STILL requires the Jump-start discard (works with 1 card in hand!);
-- choosing the discard branch (`false`) is blocked with only 1 card in hand!
#guard
  let altAddJs := fromOracle [
    "Choice Insight", "{1}{U}", "Instant",
    "As an additional cost to cast this spell, pay {2} or discard a card.",
    "Draw two cards.",
    "Jump-start"
  ]
  let gOne := jsEveryColor (addToHand (addToGraveyard jsMain altAddJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let cGy := namedGraveyardCard gOne ⟨0⟩ "Choice Insight"
  let fodderId := (handCardNamed gOne ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply gOne ⟨0⟩ (.cast cGy.id)
  let discBranchBlocked := jsIsErr (g1.apply ⟨0⟩ (.chooseAdditionalCost false))
  let g2 := mustApply g1 ⟨0⟩ (.chooseAdditionalCost true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let stillPromptsJs := jsIsDiscardPrompt g3 ⟨0⟩
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  discBranchBlocked && stillPromptsJs &&
    jsInGraveyard g4 ⟨0⟩ "Forest Fodder" && jsInExile g4 "Choice Insight" &&
    (g4.handObjects ⟨0⟩).size == 2

-- 7g. Kicker + Jump-start, Thalia tax & Goblin Electromancer reduction, and {X} spell with Jump-start
#guard
  let kickJs := fromOracle [
    "Kicked Idea", "{U}", "Instant",
    "Kicker {1}{U}",
    "Draw a card. If this spell was kicked, draw two cards.",
    "Jump-start"
  ]
  let thalia := fromOracle [
    "Tax Soldier", "{1}{W}", "Legendary Creature — Human Soldier", "2/1",
    "First strike",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  let electro := fromOracle [
    "Goblin Electromancer", "{U}{R}", "Creature — Goblin Wizard", "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]
  let xJs := fromOracle [
    "Blaze Jump", "{X}{R}", "Sorcery",
    "Blaze Jump deals X damage to any target.",
    "Jump-start"
  ]
  let gK0 := withMana (addPermanent (addPermanent (addToHand (addToGraveyard jsMain kickJs ⟨0⟩) jsFodder ⟨0⟩) thalia ⟨1⟩ ⟨1⟩) electro ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 3
  let kGy := namedGraveyardCard gK0 ⟨0⟩ "Kicked Idea"
  let kFod := (handCardNamed gK0 ⟨0⟩ "Forest Fodder").id
  let gK1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gK0 ⟨0⟩ (.cast kGy.id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay) ⟨0⟩ kFod) 40
  let gX0 := withMana (addToHand (addToGraveyard jsMain xJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ .red 4
  let xGy := namedGraveyardCard gX0 ⟨0⟩ "Blaze Jump"
  let xFod := (handCardNamed gX0 ⟨0⟩ "Forest Fodder").id
  let gX1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xGy.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ xFod) 40
  (gK1.handObjects ⟨0⟩).size == 3 && jsInExile gK1 "Kicked Idea" &&
    (gX1.player ⟨1⟩).life == 17 && jsInExile gX1 "Blaze Jump"

-- 7h. Discard trigger, Madness (CR 702.35a), and *Rest in Peace* on the card discarded for Jump-start
#guard
  let discWatcher := fromOracle [
    "Discard Watcher", "{1}{B}", "Enchantment",
    "Whenever you discard a card, each opponent loses 1 life."
  ]
  let madnessCard := fromOracle [
    "Fiery Temper", "{1}{R}{R}", "Instant",
    "Fiery Temper deals 3 damage to any target.",
    "Madness {R}"
  ]
  let restInPeace := fromOracle [
    "Rest in Peace", "{1}{W}", "Enchantment",
    "When Rest in Peace enters, exile all graveyards.",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]
  let gM0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) madnessCard ⟨0⟩) discWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let riGy := namedGraveyardCard gM0 ⟨0⟩ "Radical Idea"
  let ftId := (handCardNamed gM0 ⟨0⟩ "Fiery Temper").id
  let gM1 := jsPayDiscard (mustApply (mustApply gM0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ ftId
  let ftExiledForMadness := jsInExile gM1 "Fiery Temper"
  let gM2 := Idle.settle gM1 40
  let watcherFired := (gM2.player ⟨1⟩).life == 19
  let gR0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) restInPeace ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let riRip := namedGraveyardCard gR0 ⟨0⟩ "Radical Idea"
  let ripFod := (handCardNamed gR0 ⟨0⟩ "Forest Fodder").id
  let gR1 := Idle.settle (jsPayDiscard (mustApply (mustApply gR0 ⟨0⟩ (.cast riRip.id)) ⟨0⟩ .pay) ⟨0⟩ ripFod) 40
  ftExiledForMadness && watcherFired && jsInExile gM2 "Radical Idea" &&
    jsInExile gR1 "Forest Fodder" && jsInExile gR1 "Radical Idea"

-- 7i. CR 734.1 illegal-cast reversal restores hand and graveyard cleanly when mana is insufficient
#guard
  let g0 := withMana (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ .blue 1
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let g1 := mustApply g0 ⟨0⟩ (.cast riGy.id)
  let gRev := mustApply g1 ⟨0⟩ .pay
  gRev.pending == .none && gRev.proposedSpell.isNone && gRev.stack.isEmpty &&
    jsInGraveyard gRev ⟨0⟩ "Radical Idea" && jsInHand gRev ⟨0⟩ "Forest Fodder" &&
    !jsInExile gRev "Radical Idea" && (gRev.player ⟨0⟩).manaPool.blue == 1

-- ============================================================================
-- Section 8: Multiple Graveyard Permissions, Locks, Layers, Multiplayer & Replay
-- ============================================================================

-- 8a. Multiple graveyard cast permissions (static GY permission + Jump-start & Flashback + Jump-start)
#guard
  let gyPermEnch := fromOracle [
    "Graveyard Conduit", "{2}{U}", "Enchantment",
    "During your turn, you may play cards from your graveyard."
  ]
  let g0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) gyPermEnch ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let g1 := mustApply g0 ⟨0⟩ (.cast riGy.id)
  let hasChoice := match g1.pending with
    | .resolutionChoice p (.chooseOption (.graveyardCastPermission opts)) =>
      p == ⟨0⟩ && opts.contains .normalStatic && opts.contains .jumpStart
    | _ => false
  let gNorm := Idle.settle (mustApply (jsPickGyOpt g1 ⟨0⟩ (· == .normalStatic)) ⟨0⟩ .pay) 40
  let fodderId := (handCardNamed g1 ⟨0⟩ "Forest Fodder").id
  let gJs := Idle.settle (jsPayDiscard (mustApply (jsPickGyOpt g1 ⟨0⟩ (· == .jumpStart)) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  let fbJs := fromOracle [
    "Dual Cast", "{1}{U}", "Instant",
    "Draw a card.",
    "Flashback {3}{U}",
    "Jump-start"
  ]
  let gFb0 := jsEveryColor (addToHand (addToGraveyard jsMain fbJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 8
  let fbGy := namedGraveyardCard gFb0 ⟨0⟩ "Dual Cast"
  let gFb1 := mustApply gFb0 ⟨0⟩ (.cast fbGy.id)
  let hasFbChoice := match gFb1.pending with
    | .resolutionChoice p (.chooseOption (.graveyardCastPermission opts)) =>
      p == ⟨0⟩ && opts.contains .jumpStart && opts.any (fun | .flashback _ => true | _ => false)
    | _ => false
  hasChoice && hasFbChoice &&
    jsInHand gNorm ⟨0⟩ "Forest Fodder" && jsInGraveyard gNorm ⟨0⟩ "Radical Idea" && !jsInExile gNorm "Radical Idea" &&
    jsInGraveyard gJs ⟨0⟩ "Forest Fodder" && jsInExile gJs "Radical Idea"

-- 8b. Locks: Split Second, *Silence*, *Drannith Magistrate*, and `.cantCastOutsideZone .hand`
#guard
  let splitSec := fromOracle ["Krosan Trick", "{U}", "Instant", "Split second", "Draw a card."]
  let silence := fromOracle ["Silence", "{W}", "Instant", "Your opponents can't cast spells this turn."]
  let drannith := fromOracle ["Drannith Magistrate", "{1}{W}", "Creature — Human Wizard", "1/3", "Your opponents can't cast spells from anywhere other than their hands."]
  let gBase := jsEveryColor (jsEveryColor (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riBase := namedGraveyardCard gBase ⟨0⟩ "Radical Idea"
  let gSs0 := addToHand gBase splitSec ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Krosan Trick").id
  let gSs1 := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let blockedSplitSec := !gSs1.canCast ⟨0⟩ riBase
  let gSil0 := jsPassTo (addToHand gBase silence ⟨1⟩) ⟨1⟩
  let silId := (handCardNamed gSil0 ⟨1⟩ "Silence").id
  let gSil1 := jsPassTo (Idle.settle (mustApply (mustApply gSil0 ⟨1⟩ (.cast silId)) ⟨1⟩ .pay) 40) ⟨0⟩
  let blockedSilence := !gSil1.canCast ⟨0⟩ riBase
  let gDran := addPermanent gBase drannith ⟨1⟩ ⟨1⟩
  let blockedDran := !gDran.canCast ⟨0⟩ riBase
  let gZoneLock := gBase.createEffect (.playerRule ⟨0⟩ (.cantCastOutsideZone .hand) .untilEndOfTurn)
  let blockedZoneLock := !gZoneLock.canCast ⟨0⟩ riBase
  blockedSplitSec && blockedSilence && blockedDran && blockedZoneLock

-- 8c. Layers 3 & 6: `cantHaveKeywords` (battlefield CR 101.2), `loseKeywords` in graveyard,
-- and `Max speed —` (CR 702.178b graveyard zone scope)
#guard
  let jsPerm := fromOracle ["Jump-Start Bear", "{1}{G}", "Creature — Bear", "2/2", "Jump-start"]
  let gBf0 := addPermanent jsMain jsPerm ⟨0⟩ ⟨0⟩
  let gBfCant := gBf0.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.jumpStart]) .untilEndOfTurn)
  let cantBfOk := gBf0.hasJumpStart (namedPermanent gBf0 "Jump-Start Bear") &&
    !gBfCant.hasJumpStart (namedPermanent gBfCant "Jump-Start Bear")
  let g0 := jsEveryColor (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let gLose := addPermanent g0 jsLoseKwCard ⟨0⟩ ⟨0⟩
  let riLose := namedGraveyardCard gLose ⟨0⟩ "Radical Idea"
  let gSp0 := jsEveryColor (addToHand (addToGraveyard jsMain jsMaxSpeedCard ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let gSp3 := jsWithSpeed gSp0 ⟨0⟩ 3
  let gSp4 := jsWithSpeed gSp0 ⟨0⟩ 4
  let sp3Obj := namedGraveyardCard gSp3 ⟨0⟩ "Speedy Insight"
  let sp4Obj := namedGraveyardCard gSp4 ⟨0⟩ "Speedy Insight"
  cantBfOk &&
    !gLose.hasJumpStart riLose && !gLose.canCast ⟨0⟩ riLose &&
    !gSp3.hasJumpStart sp3Obj && !gSp3.canCast ⟨0⟩ sp3Obj &&
    gSp4.hasJumpStart sp4Obj && gSp4.canCast ⟨0⟩ sp4Obj

-- 8d. 3-player FFA: opponent graveyard isolation & CR 800.4a departure
#guard
  let gBase3 := skipTo miniThreePlayer .precombatMain 40
  let p0 := gBase3.activePlayer
  let others := gBase3.apnapOrder.filter (· != p0)
  let p1 := others[0]!
  let p2 := others[1]!
  let g0 := emptyHand (emptyHand (emptyHand gBase3 p0) p1) p2
  let g0 := jsEveryColor (addToHand (addToGraveyard (addToGraveyard g0 jsRadicalIdea p0) jsRadicalIdea p1) jsFodder p0) p0 6
  let p0Gy := namedGraveyardCard g0 p0 "Radical Idea"
  let p1Gy := namedGraveyardCard g0 p1 "Radical Idea"
  let ownAllowed := g0.canCast p0 p0Gy
  let oppBlocked := !g0.canCast p0 p1Gy
  let fodderId := (handCardNamed g0 p0 "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 p0 (.cast p0Gy.id)) p0 .pay) p0 fodderId
  let g2 := Idle.settle (mustApply g1 p2 .concede) 40
  let replayed := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  ownAllowed && oppBlocked && jsInExile g2 "Radical Idea" && (g2.handObjects p0).size == 1 &&
    jsInExile replayed "Radical Idea" && replayed.events.size == g2.events.size

-- 8e. Two-Headed Giant (CR 810.5): per-head graveyard & hand isolation
-- (Head 0 cannot jump-start teammate's graveyard card, and empty hand cannot discard from teammate's hand!)
#guard
  let g2hBase := skipTo miniTwoHeadedGiant .precombatMain 60
  let h0 := g2hBase.activePlayer
  let mate := (g2hBase.livingPlayers.find? fun pl => pl.id != h0 && g2hBase.areTeammates h0 pl.id).get!.id
  let g0 := emptyHand (emptyHand g2hBase h0) mate
  let g0 := jsEveryColor (addToHand (addToGraveyard (addToGraveyard g0 jsRadicalIdea h0) jsRadicalIdea mate) jsFodder mate) h0 6
  let h0Gy := namedGraveyardCard g0 h0 "Radical Idea"
  let mateGy := namedGraveyardCard g0 mate "Radical Idea"
  let h0BlockedEmptyHand := !g0.canCast h0 h0Gy
  let h0BlockedTeammateGy := !g0.canCast h0 mateGy
  let g1 := addToHand g0 jsFodder h0
  let h0CanOwn := g1.canCast h0 (namedGraveyardCard g1 h0 "Radical Idea")
  let h0StillBlockedTeammate := !g1.canCast h0 (namedGraveyardCard g1 mate "Radical Idea")
  h0BlockedEmptyHand && h0BlockedTeammateGy && h0CanOwn && h0StillBlockedTeammate

end Mtg.Engine.Tests
