import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Bolster (CR 701.39)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 701.39 (`701.39a`), CR 101.4 (APNAP multi-player),
and related rules interactions:
- Parser, AST (`PlayerOp.bolster`), `HasTextChange` functoriality (CR 612.2 / 613.1c),
  negative parse guards, verbatim official Gatherer fixtures (*Cached Defenses*,
  *Dromoka's Gift*, *Honor's Reward*, *Abzan Advantage*, *Map the Wastes*,
  *Scale Blessing*, *Abzan Skycaptain*, *Anafenza, Kin-Tree Spirit*,
  *Dromoka, the Eternal*, *Elite Scaleguard*, *Dragonscale General*,
  *Gleam of Authority*), reminder-text stripping, `{X}` / optional / subject forms
  (`Each player bolsters N`, `Each opponent bolsters N`, `Target player bolsters N`),
  and `renderFullOracle` structural `BEq CardDef` round-trips
- Core CR 701.39a least-toughness selection:
  - Single creature auto-selected without prompt; strict least toughness among multiple
    creatures (power ignored when toughness is strictly smaller)
  - Zero creatures controlled: no prompt, no counters, remaining spell clauses still resolve
  - Interactive tie-breaking (`ObjectChoiceAction.chooseBolsterTarget`): rejects decline,
    multi-creature splitting, strictly higher-toughness creatures, opponent creatures,
    and wrong-player answers; accepts any tied creature and puts all `N` `+1/+1` counters
    on that single creature
  - Sequential Bolster (`"Bolster 2. Bolster 2."`, multiple *Dromoka, the Eternal* attack
    triggers, and *Scale Blessing* `", then "` chaining) re-evaluating live toughness
- Non-targeting (CR 115.10a: Shroud, Hexproof, Protection from color/everything, no Ward,
  no crime), marked damage invariance (CR 120.3e / 208.2 / 613.4), mid-resolution negative toughness before
  SBAs (CR 107.1b / 704.3), `Bolster 0` / *Dragonscale General* (`X = 0` vs. `X > 0`
  evaluated at resolution, bolstered creature need not be tapped, no `"one or more"`
  counter events/replacements/triggers when `X = 0`), and spell `{X}` (incl. CR 107.3b
  free cast forcing `X = 0`)
- Layer 1a–7d interactions: noncreature exclusion & crewed Vehicle inclusion (Layer 4),
  phased-out exclusion (CR 702.26b), Morph face-down `2/2` & face-up response (CR 708.2a),
  Layer 7a CDA, Layer 7b base P/T setting, Layer 7c anthems/pumps/counters & CR 704.5q
  `-1 / -1` annihilation, Layer 7d P/T switching, Layer 6 *Gleam of Authority* activated grant,
  Layer 3 text changes on dynamic `where X is ...` bolster counts, mid-stack responses
  (removal, pump, *Dress Down* CR 113.7a), *Abzan Skycaptain* dies trigger, *Abzan Advantage*
  target-fizzle (CR 608.2b) vs. 0-enchantment resolution, *Anafenza, Kin-Tree Spirit* ETB
  watcher, *Elite Scaleguard* ETB + attack tap, and *Map the Wastes* tutor + bolster
- CR 616.1 counter replacements (*Doubling Season*, *Hardened Scales*, non-commuting
  interactive ordering, pause-safe *Scale Blessing* continuation), CR 101.2 *Solemnity*
  (mandatory least-toughness choice even when prevented vs. tied choice with one prevented),
  CR 122.6 counter-placement triggers, and CR 603.2d *Panharmonicon* trigger doubling
- CR 101.4 two-phase APNAP multi-player `"Each player bolsters N"` (simultaneous single
  batch, pause-safe across non-commuting CR 616.1 replacements), `"Target player bolsters N"`,
  `"Each opponent bolsters N"`, `"You may bolster N"`, 3-player FFA CR 800.4a departure
  mid-choice (both choosing-player departure and non-choosing-player departure breaking a tie),
  Two-Headed Giant per-head control isolation (CR 810.5), CR 724 controlling another player,
  and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def bolMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def bolEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def bolRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def bolIsErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def bolGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def bolEventBatch? : GameEvent → Option BatchId
  | .rules _ _ _ b => b
  | .engine _ _ b => b

private def bolPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def bolPassAll (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.pending != .none || g.over || g.stack.isEmpty then g
      else
        let preStack := g.stack.size
        let actor := (g.controllingPlayerOf? g.priority).getD g.priority
        let g1 := mustApply g actor .pass
        if g1.stack.size < preStack || g1.pending != .none then g1
        else go g1 n
  go g 12

private def bolCastToStack (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  match g2.pending with
  | .activateManaAbilities _ => mustApply g2 p .pay
  | _ => g2

private def bolCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  Idle.settle (bolCastToStack g p card) 60

private def bolCastXToStack (g : Game) (p : PlayerId) (card : CardDef) (x : Nat) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p (x + 12)) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.chooseX x)
  mustApply g3 p .pay

private def bolCastTargetPlayer (g : Game) (p : PlayerId) (card : CardDef) (tgt : PlayerId) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.target (.player tgt))
  mustApply g3 p .pay

private def bolCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef) (tgt : ObjectId) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.target (.permanent tgt))
  mustApply g3 p .pay

private def bolAdvanceToStep (g : Game) (targetStep : Step) (owner : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.step == targetStep && g.activePlayer == owner && g.stack.isEmpty && g.pending == .none then g
      else
        let g' :=
          if g.pending == .none then mustApply g g.priority .pass
          else if g.step == targetStep && g.activePlayer == owner then g
          else Idle.settle g 20
        if g' == g then g else go g' n
  go g 160

private def bolAdvanceToNextTurnMain (g : Game) (owner : PlayerId) : Game :=
  let startTurn := g.turnNumber
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.turnNumber > startTurn && g.activePlayer == owner && g.step == .precombatMain &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let g' :=
          if g.pending == .none then
            let actor := (g.controllingPlayerOf? g.priority).getD g.priority
            mustApply g actor .pass
          else Idle.settle g 20
        go g' n
  go g 160

/-! ### Official Gatherer & Synthetic Bolster Fixtures -/

private def bolCachedDefenses : CardDef :=
  fromOracle [
    "Cached Defenses", "{2}{G}", "Sorcery",
    "Bolster 3. (Choose a creature with the least toughness among creatures you control and put three +1/+1 counters on it.)"
  ]

private def bolDromokasGift : CardDef :=
  fromOracle [
    "Dromoka's Gift", "{4}{G}", "Instant",
    "Bolster 4. (Choose a creature with the least toughness among creatures you control and put four +1/+1 counters on it.)"
  ]

private def bolHonorsReward : CardDef :=
  fromOracle [
    "Honor's Reward", "{2}{W}", "Instant",
    "You gain 4 life. Bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)"
  ]

private def bolAbzanAdvantage : CardDef :=
  fromOracle [
    "Abzan Advantage", "{1}{W}", "Instant",
    "Target player sacrifices an enchantment.",
    "Bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolMapTheWastes : CardDef :=
  fromOracle [
    "Map the Wastes", "{2}{G}", "Sorcery",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolScaleBlessing : CardDef :=
  fromOracle [
    "Scale Blessing", "{3}{W}", "Instant",
    "Bolster 1, then put a +1/+1 counter on each creature you control with a +1/+1 counter on it. (To bolster 1, choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolAbzanSkycaptain : CardDef :=
  fromOracle [
    "Abzan Skycaptain", "{3}{W}", "Creature — Bird Soldier", "2/2",
    "Flying",
    "When Abzan Skycaptain dies, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)"
  ]

private def bolAnafenza : CardDef :=
  fromOracle [
    "Anafenza, Kin-Tree Spirit", "{W}{W}", "Legendary Creature — Spirit Soldier", "2/2",
    "Whenever another nontoken creature you control enters, bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolDromokaEternal : CardDef :=
  fromOracle [
    "Dromoka, the Eternal", "{3}{G}{W}", "Legendary Creature — Dragon", "5/5",
    "Flying",
    "Whenever a Dragon you control attacks, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)"
  ]

private def bolEliteScaleguard : CardDef :=
  fromOracle [
    "Elite Scaleguard", "{4}{W}", "Creature — Human Soldier", "2/3",
    "When Elite Scaleguard enters, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)",
    "Whenever a creature you control with a +1/+1 counter on it attacks, tap target creature defending player controls."
  ]

private def bolDragonscaleGeneral : CardDef :=
  fromOracle [
    "Dragonscale General", "{3}{W}", "Creature — Human Warrior", "2/3",
    "At the beginning of your end step, bolster X, where X is the number of tapped creatures you control. (Choose a creature with the least toughness among creatures you control and put X +1/+1 counters on it.)"
  ]

private def bolGleamOfAuthority : CardDef :=
  fromOracle [
    "Gleam of Authority", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each +1/+1 counter on other creatures you control.",
    "Enchanted creature has vigilance and \"{W}, {T}: Bolster 1.\" (To bolster 1, choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolOptimusPrime : CardDef :=
  fromOracle [
    "Optimus Prime, Autobot Leader", "{3}{U}{R}{W}", "Legendary Artifact — Vehicle", "6/8",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Trample",
    "Whenever you attack, bolster 2. The chosen creature gains trample until end of turn. When that creature deals combat damage to a player this turn, convert Optimus Prime.",
    "//",
    "Optimus Prime, Hero", "Legendary Artifact Creature — Robot", "4/8",
    "At the beginning of each end step, bolster 1."
  ]

private def bolThenChosenTrample : CardDef :=
  fromOracle [
    "Then Chosen Trample Bol Test", "{1}{W}", "Instant",
    "Bolster 2, then the chosen creature gains trample until end of turn."
  ]

private def bolDrawThenBolsterDelayed : CardDef :=
  fromOracle [
    "Draw Bolster Delayed Test", "{2}{W}", "Artifact",
    "Whenever you attack, draw a card. Bolster 2. The chosen creature gains trample until end of turn. When that creature deals combat damage to a player this turn, transform this artifact.",
    "//",
    "Draw Bolster Delayed Back", "Artifact Creature — Construct", "4/4"
  ]

private def bolSpellX : CardDef :=
  fromOracle ["Bolster X Test", "{X}{W}", "Instant", "Bolster X."]

private def bolZeroSpell : CardDef :=
  fromOracle ["Bolster Zero Test", "{W}", "Instant", "Bolster 0."]

private def bolDoubleSpell : CardDef :=
  fromOracle ["Double Bolster Test", "{2}{W}", "Instant", "Bolster 2. Bolster 2."]

private def bolMaySpell : CardDef :=
  fromOracle ["May Bolster Test", "{W}", "Instant", "You may bolster 2."]

private def bolEachPlayerSpell : CardDef :=
  fromOracle ["Each Player Bolsters Test", "{2}{W}", "Sorcery", "Each player bolsters 2."]

private def bolEachOpponentSpell : CardDef :=
  fromOracle ["Each Opponent Bolsters Test", "{1}{W}", "Sorcery", "Each opponent bolsters 1."]

private def bolTargetPlayerSpell : CardDef :=
  fromOracle ["Target Player Bolsters Test", "{1}{W}", "Instant", "Target player bolsters 2."]

private def bolShrinkThenBolster : CardDef :=
  fromOracle [
    "Shrink Then Bolster Test", "{1}{B}{W}", "Instant",
    "Target creature gets -2/-2 until end of turn. Bolster 2."
  ]

private def bolSoldierWhereX : CardDef :=
  fromOracle [
    "Soldier Bolster X Test", "{2}{W}", "Instant",
    "Bolster X, where X is the number of tapped Soldiers you control."
  ]

private def bolFreeCastSpell : CardDef :=
  fromOracle [
    "Free Cast Bolster X Test", "{W}", "Instant",
    "You may cast an instant or sorcery card from your hand without paying its mana cost."
  ]

private def bolCreature (name : String) (pt : String) (text : List String := [])
    (subtypes : String := "Human") (mana : String := "{1}{W}") : CardDef :=
  fromOracle ([name, mana, s!"Creature — {subtypes}", pt] ++ text)

private def bolBearA : CardDef := bolCreature "Bolster Bear A" "2/2"
private def bolBearB : CardDef := bolCreature "Bolster Bear B" "2/2"
private def bolGlassCannon : CardDef := bolCreature "Glass Cannon Bol Test" "3/1"
private def bolWall : CardDef := bolCreature "Tough Wall Bol Test" "1/4"
private def bolOneOne : CardDef := bolCreature "Tiny One Bol Test" "1/1"
private def bolThreeThree : CardDef := bolCreature "Mid Three Bol Test" "3/3"
private def bolFiveFive : CardDef := bolCreature "Big Five Bol Test" "5/5"
private def bolDoubleStrikeOne : CardDef := bolCreature "Double Strike One Bol Test" "1/1" ["Double strike"]
private def bolStifle : CardDef :=
  fromOracle ["Stifle Bol Test", "{U}", "Instant", "Counter target triggered ability."]
private def bolDragonMate : CardDef := bolCreature "Winged Dragon Bol Test" "4/4" ["Flying"] "Dragon" "{3}{R}"
private def bolShroudOne : CardDef := bolCreature "Shroud One Bol Test" "1/1" ["Shroud"]
private def bolHexproofOne : CardDef := bolCreature "Hexproof One Bol Test" "1/1" ["Hexproof"]
private def bolProtAllOne : CardDef := bolCreature "Pro All One Bol Test" "1/1" ["Protection from everything"]
private def bolWardOne : CardDef := bolCreature "Ward One Bol Test" "1/1" ["Ward {2}"]
private def bolTokenMaker : CardDef :=
  fromOracle ["Token Maker Bol Test", "{W}", "Sorcery", "Create a 1/1 white Soldier creature token."]

private def bolVehicle : CardDef :=
  fromOracle ["Bolster Cruiser Test", "{2}", "Artifact — Vehicle", "3/1", "Crew 1"]

private def bolMorphCard : CardDef :=
  fromOracle ["Morph Giant Bol Test", "{4}{G}", "Creature — Giant", "5/5", "Morph {1}{G}"]

private def bolCdaCreature : CardDef :=
  fromOracle [
    "Land Cda Bol Test", "{2}{G}", "Creature — Elemental", "*/*",
    "This creature's power and toughness are each equal to the number of lands you control."
  ]

private def bolPlains : CardDef :=
  fromOracle ["Plains", "", "Basic Land — Plains"]

private def bolSetBaseOneOne : CardDef :=
  fromOracle [
    "Humble Bol Test", "{1}{W}", "Instant",
    "Target creature has base power and toughness 1/1 until end of turn."
  ]

private def bolSwitchPT : CardDef :=
  fromOracle [
    "Inside Out Bol Test", "{1}{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def bolGiantGrowth : CardDef :=
  fromOracle ["Growth Bol Test", "{G}", "Instant", "Target creature gets +3/+3 until end of turn."]

private def bolPing2 : CardDef :=
  fromOracle ["Shock Bol Test", "{R}", "Instant", "This spell deals 2 damage to target creature."]

private def bolMurder : CardDef :=
  fromOracle ["Murder Bol Test", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def bolPhaseOutSpell : CardDef :=
  fromOracle ["Phase Out Bol Test", "{U}", "Instant", "Target creature phases out."]

private def bolDressDown : CardDef :=
  fromOracle ["Dress Down Bol Test", "{1}{U}", "Enchantment", "Flash", "Creatures lose all abilities."]

private def bolDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Bol Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def bolHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Bol Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def bolSolemnity : CardDef :=
  fromOracle [
    "Solemnity Bol Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def bolNoCountersAura : CardDef :=
  fromOracle [
    "Lock Counters Aura Bol Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't have counters put on it."
  ]

private def bolCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Bol Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 3 life."
  ]

private def bolGlobalCounterWatcher : CardDef :=
  fromOracle [
    "Global Counter Watcher Bol Test", "{2}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature, you gain 2 life."
  ]

private def bolPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Bol Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def bolDummyEnchantment : CardDef :=
  fromOracle ["Dummy Enchantment Bol Test", "{W}", "Enchantment"]

private def bolPlayerHexproof : CardDef :=
  fromOracle ["Leyline Hex Bol Test", "{2}{W}{W}", "Enchantment", "You have hexproof."]

private def bolMindslaver : CardDef :=
  fromOracle ["Control Turn Bol Test", "{4}", "Sorcery", "You control target player during their next turn."]

private def bolGrantFlyingSpell : CardDef :=
  fromOracle [
    "Bolster Grant Fly Test", "{2}{W}", "Instant",
    "Bolster 2. That creature gains flying until end of turn."
  ]

private def bolEachPlayerFlyingSpell : CardDef :=
  fromOracle [
    "Each Player Bolsters Fly Test", "{2}{W}", "Instant",
    "Each player bolsters 2. Those creatures gain flying until end of turn."
  ]

private def bolStealSpell : CardDef :=
  fromOracle [
    "Steal Creature Bol Test", "{2}{U}{U}", "Sorcery",
    "Gain control of target creature."
  ]

private def bolToughnessAura : CardDef :=
  fromOracle [
    "Toughness Aura Bol Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +0/+2."
  ]

private def bolRedTwoThree : CardDef :=
  fromOracle ["Red Hill Bol Test", "{2}{R}", "Creature — Giant", "2/3"]

private def bolRedMinusToughnessAnthem : CardDef :=
  fromOracle ["Red Shrink Anthem Bol Test", "{1}{B}", "Enchantment", "Red creatures get -0/-1."]

private def bolNegativeXPowerSpell : CardDef :=
  fromOracle [
    "Negative X Bolster Test", "{1}{W}", "Instant",
    "Bolster X, where X is the greatest power among creatures you control."
  ]

private def bolChillPowerSpell : CardDef :=
  fromOracle ["Chill Power Bol Test", "{U}", "Instant", "Target creature gets -3/-0 until end of turn."]

/-! ### Section 1: Parser, AST, `HasTextChange`, Negative Guards, & Canonical `ToOracle` Round-Trips -/

#guard
  let allOfficial := #[
    bolCachedDefenses, bolDromokasGift, bolHonorsReward, bolAbzanAdvantage,
    bolMapTheWastes, bolScaleBlessing, bolAbzanSkycaptain, bolAnafenza,
    bolDromokaEternal, bolEliteScaleguard, bolDragonscaleGeneral, bolGleamOfAuthority,
    bolOptimusPrime
  ]
  let allExtra := #[
    bolSpellX, bolZeroSpell, bolDoubleSpell, bolMaySpell,
    bolEachPlayerSpell, bolEachOpponentSpell, bolTargetPlayerSpell,
    bolShrinkThenBolster, bolSoldierWhereX, bolThenChosenTrample,
    bolDrawThenBolsterDelayed
  ]
  let roundtripsOk := (allOfficial ++ allExtra).all bolRoundtripOk
  -- Exact AST checks
  let cachedAstOk :=
    bolCachedDefenses.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster .you (.const 3))
  let eachAstOk :=
    bolEachPlayerSpell.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster .eachPlayer (.const 2))
  let oppAstOk :=
    bolEachOpponentSpell.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster .opponents (.const 1))
  let tgtAstOk :=
    bolTargetPlayerSpell.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster (.target 0) (.const 2)) &&
      sa.effect.targetSpec.slots.size == 1
  let generalAstOk :=
    bolDragonscaleGeneral.triggeredAbilities.any fun ta =>
      match ta.effect.body with
      | .player (.bolster .you (.aggregate .count .one _)) => true
      | _ => false
  -- Layer-3 HasTextChange: creature-type change transforms dynamic bolster count while leaving fixed bolster invariant
  let tc : Array TextChange := #[.replaceCreatureType .soldier .goblin]
  let soldierBefore := (bolSoldierWhereX.spellAbility.map (·.effect.body)).getD .noop
  let soldierAfter := HasTextChange.applyTextChanges tc soldierBefore
  let cachedBefore := (bolCachedDefenses.spellAbility.map (·.effect.body)).getD .noop
  let cachedAfter := HasTextChange.applyTextChanges tc cachedBefore
  let textChangeOk :=
    soldierAfter != soldierBefore &&
    (toOracleStr soldierAfter {}).contains "Goblin" &&
    cachedAfter == cachedBefore
  -- Negative parse guard: bare `"Bolster."` with no amount must fail modelling
  let negGuardOk :=
    match parseOracleCard "Bad Bare Bolster\n{W}\nSorcery\nBolster." with
    | .error _ => true
    | .ok c => c.modellingError?.isSome
  roundtripsOk && cachedAstOk && eachAstOk && oppAstOk && tgtAstOk &&
    generalAstOk && textChangeOk && negGuardOk

/-! ### Section 2: Core CR 701.39a Semantics — Least Toughness, Ties, Validation, Zero Creatures, & Sequential Bolster -/

#guard
  -- (a) Single creature auto-chosen without prompt
  let g0 := addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩
  let g1 := bolCastToBf g0 ⟨0⟩ bolCachedDefenses
  let singleOk :=
    g1.pending == .none &&
    (namedPermanent g1 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    g1.power (namedPermanent g1 "Bolster Bear A") == 5 &&
    g1.toughness (namedPermanent g1 "Bolster Bear A") == 5
  -- (b) Strict least toughness among 3/1, 2/2, 1/4 chooses 3/1 (toughness 1, ignoring higher power 3)
  let gStrict0 := addPermanent (addPermanent (addPermanent bolMain bolGlassCannon ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolWall ⟨0⟩ ⟨0⟩
  let gStrict1 := bolCastToBf gStrict0 ⟨0⟩ bolCachedDefenses
  let strictOk :=
    (namedPermanent gStrict1 "Glass Cannon Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gStrict1 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gStrict1 "Tough Wall Bol Test").status.plusOnePlusOne == 0
  -- (c) Zero creatures controlled: no prompt, no counters, other clauses (Honor's Reward +4 life) still happen!
  let life0 := (bolMain.player ⟨0⟩).life
  let gEmpty := bolCastToBf bolMain ⟨0⟩ bolHonorsReward
  let emptyOk :=
    gEmpty.pending == .none &&
    (gEmpty.player ⟨0⟩).life == life0 + 4 &&
    gEmpty.battlefield.isEmpty
  -- (d) Tie-breaking interactive choice & strict validation
  let gTie0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolThreeThree ⟨0⟩ ⟨0⟩) bolOneOne ⟨1⟩ ⟨1⟩
  let idA := (namedPermanent gTie0 "Bolster Bear A").id
  let idB := (namedPermanent gTie0 "Bolster Bear B").id
  let idBig := (namedPermanent gTie0 "Mid Three Bol Test").id
  let idOpp := (namedPermanent gTie0 "Tiny One Bol Test").id
  let gTiePrompt := bolPassAll (bolCastToStack gTie0 ⟨0⟩ bolDromokasGift)
  let promptOk :=
    match gTiePrompt.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨0⟩ &&
      spec.candidates.size == 2 &&
      spec.candidates.contains idA &&
      spec.candidates.contains idB &&
      !spec.candidates.contains idBig &&
      !spec.candidates.contains idOpp &&
      (match spec.action with | .chooseBolsterTarget .. => true | _ => false)
    | _ => false
  let rejDecline := bolIsErr (gTiePrompt.apply ⟨0⟩ .decline)
  let rejSplit := bolIsErr (gTiePrompt.apply ⟨0⟩ (.choosePermanents #[idA, idB]))
  let rejHigher := bolIsErr (gTiePrompt.apply ⟨0⟩ (.choosePermanents #[idBig]))
  let rejOpp := bolIsErr (gTiePrompt.apply ⟨0⟩ (.choosePermanents #[idOpp]))
  let rejWrongPlayer := bolIsErr (gTiePrompt.apply ⟨1⟩ (.choosePermanents #[idA]))
  let gPickA := Idle.settle (mustApply gTiePrompt ⟨0⟩ (.choosePermanents #[idA])) 40
  let gPickB := Idle.settle (mustApply gTiePrompt ⟨0⟩ (.choosePermanents #[idB])) 40
  let tieOk :=
    promptOk && rejDecline && rejSplit && rejHigher && rejOpp && rejWrongPlayer &&
    (namedPermanent gPickA "Bolster Bear A").status.plusOnePlusOne == 4 &&
    (namedPermanent gPickA "Bolster Bear B").status.plusOnePlusOne == 0 &&
    (namedPermanent gPickB "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gPickB "Bolster Bear B").status.plusOnePlusOne == 4
  -- (e) Sequential Bolster (`"Bolster 2. Bolster 2."`): 1/1 -> 3/3 on first, then 2/2 -> 4/4 on second!
  let gSeq0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gSeq1 := bolCastToBf gSeq0 ⟨0⟩ bolDoubleSpell
  let seqOk :=
    (namedPermanent gSeq1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gSeq1 "Bolster Bear A").status.plusOnePlusOne == 2
  -- (f) Scale Blessing: Bolster 1 puts a +1/+1 counter on 1/1, then second clause puts ANOTHER +1/+1 counter
  -- on every creature you control with a +1/+1 counter (both the newly bolstered 1/1 AND a pre-countered 3/3, not 2/2)!
  let gSb0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolThreeThree ⟨0⟩ ⟨0⟩
  let gSb1 := gSb0.addPlusOnePlusOneTo (namedPermanent gSb0 "Mid Three Bol Test") 1
  let gSb2 := bolCastToBf gSb1 ⟨0⟩ bolScaleBlessing
  let scaleBlessingOk :=
    (namedPermanent gSb2 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gSb2 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gSb2 "Mid Three Bol Test").status.plusOnePlusOne == 2
  singleOk && strictOk && emptyOk && tieOk && seqOk && scaleBlessingOk

/-! ### Section 3: Non-Targeting (CR 115.10a), Marked Damage (CR 120.3e / 208.2 / 613.4), Negative Toughness (CR 107.1b / 704.3), `Bolster 0`, & Dynamic `X` -/

#guard
  -- (a) Shroud, Hexproof, Protection from everything, and Ward: Bolster does NOT target!
  let gShr := bolCastToBf (addPermanent (addPermanent bolMain bolShroudOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let gHex := bolCastToBf (addPermanent (addPermanent bolMain bolHexproofOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let gPro := bolCastToBf (addPermanent (addPermanent bolMain bolProtAllOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let gWrd := bolCastToBf (addPermanent (addPermanent bolMain bolWardOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let nonTargetOk :=
    (namedPermanent gShr "Shroud One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gHex "Hexproof One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gPro "Pro All One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gWrd "Ward One Bol Test").status.plusOnePlusOne == 3
  -- (b) Marked damage does NOT reduce toughness (CR 120.3e / 208.2 / 613.4): 3/3 with 2 damage still has toughness 3 > 2!
  let gDmg0 := addPermanent (addPermanent bolMain bolThreeThree ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gDmg1 := Idle.settle (bolCastTargetPerm gDmg0 ⟨0⟩ bolPing2 (namedPermanent gDmg0 "Mid Three Bol Test").id) 40
  let gDmg2 := bolCastToBf gDmg1 ⟨0⟩ bolCachedDefenses
  let dmgOk :=
    (namedPermanent gDmg1 "Mid Three Bol Test").status.damage == 2 &&
    (namedPermanent gDmg2 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (namedPermanent gDmg2 "Mid Three Bol Test").status.plusOnePlusOne == 0
  -- (c) Mid-resolution negative toughness before SBA (CR 107.1b / 704.3):
  -- 1/1 gets -2/-2 (toughness -1 < 2), then Bolster 2 gives it two +1/+1 counters -> 1/1 and SURVIVES!
  let gNeg0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let idOne := (namedPermanent gNeg0 "Tiny One Bol Test").id
  let gNeg1 := Idle.settle (bolCastTargetPerm gNeg0 ⟨0⟩ bolShrinkThenBolster idOne) 40
  let negSurviveOk :=
    (gNeg1.findObject? idOne).any (·.isOnBattlefield) &&
    (namedPermanent gNeg1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gNeg1 "Bolster Bear A").status.plusOnePlusOne == 0
  -- (d) `Bolster 0`: with 1 creature + Hardened Scales + Counter Watcher, emits ZERO counters and ZERO triggers!
  let gZ0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) bolCounterWatcher ⟨0⟩ ⟨0⟩
  let zLife0 := (gZ0.player ⟨0⟩).life
  let gZ1 := bolCastToBf gZ0 ⟨0⟩ bolZeroSpell
  let zeroSingleOk :=
    (namedPermanent gZ1 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (gZ1.player ⟨0⟩).life == zLife0
  -- (e) `Bolster 0` with two tied creatures still prompts per CR 701.39a, then puts 0 counters with no replacement/trigger!
  let gZT0 := addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gZTPrompt := bolPassAll (bolCastToStack gZT0 ⟨0⟩ bolZeroSpell)
  let zeroTiePromptOk := match gZTPrompt.pending with | .resolutionChoice _ (.chooseObjects _) => true | _ => false
  let gZTDone := Idle.settle (mustApply gZTPrompt ⟨0⟩ (.choosePermanents #[(namedPermanent gZT0 "Bolster Bear B").id])) 40
  let zeroTieOk :=
    zeroTiePromptOk &&
    (namedPermanent gZTDone "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gZTDone "Bolster Bear B").status.plusOnePlusOne == 0
  -- (f) Spell `{X}` (`Bolster X`) with X = 3, X = 0, and free cast forcing X = 0 (CR 107.3b)
  let gX3 := Idle.settle (bolCastXToStack (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) ⟨0⟩ bolSpellX 3) 40
  let gX0 := Idle.settle (bolCastXToStack (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) ⟨0⟩ bolSpellX 0) 40
  let gFree0 := addToHand (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) bolSpellX ⟨0⟩
  let gFree1 := bolCastToBf gFree0 ⟨0⟩ bolFreeCastSpell
  let spellXOk :=
    (namedPermanent gX3 "Tiny One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gX0 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gFree1 "Tiny One Bol Test").status.plusOnePlusOne == 0
  -- (g) Dragonscale General: end-step trigger evaluates tapped creatures at resolution;
  -- bolstered creature need NOT be tapped! Also X = 0 when none tapped!
  let gDg0 := addPermanent (addPermanent (addPermanent bolMain bolDragonscaleGeneral ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩) bolWall ⟨0⟩ ⟨0⟩
  let gDgTapped :=
    let g1 := setTapped gDg0 (namedPermanent gDg0 "Dragonscale General").id true
    setTapped g1 (namedPermanent g1 "Tough Wall Bol Test").id true
  let gDgEnd := Idle.settle (bolAdvanceToStep gDgTapped .end ⟨0⟩) 60
  let dgTappedOk :=
    (namedPermanent gDgEnd "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gDgEnd "Dragonscale General").status.plusOnePlusOne == 0 &&
    (namedPermanent gDgEnd "Tough Wall Bol Test").status.plusOnePlusOne == 0
  let gDgZero0 := addPermanent (addPermanent (addPermanent bolMain bolDragonscaleGeneral ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gDgZeroEnd := Idle.settle (bolAdvanceToStep gDgZero0 .end ⟨0⟩) 60
  let dgZeroOk :=
    (namedPermanent gDgZeroEnd "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gDgZeroEnd "Dragonscale General").status.plusOnePlusOne == 0
  -- (h) Negative X clamped to 0 (CR 107.1b): 1/1 with -3/-0 has power -2 -> Bolster X puts 0 counters!
  let gNegX0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let negXId := (namedPermanent gNegX0 "Tiny One Bol Test").id
  let gNegX1 := Idle.settle (bolCastTargetPerm gNegX0 ⟨0⟩ bolChillPowerSpell negXId) 40
  let gNegX2 := bolCastToBf gNegX1 ⟨0⟩ bolNegativeXPowerSpell
  let negXOk :=
    gNegX1.power (namedPermanent gNegX1 "Tiny One Bol Test") == -2 &&
    (namedPermanent gNegX2 "Tiny One Bol Test").status.plusOnePlusOne == 0
  nonTargetOk && dmgOk && negSurviveOk && zeroSingleOk && zeroTieOk && spellXOk && dgTappedOk && dgZeroOk && negXOk

/-! ### Section 4: Layers 1a–7d, Morph, Phasing, Mid-Stack Responses, & Official Card Interactions -/

#guard
  -- (a) Noncreature exclusion (uncrewed Vehicle 3/1 ignored -> Bear 2/2 bolstered) vs. crewed Vehicle (3/1 bolstered!)
  let gVeh0 := addPermanent (addPermanent bolMain bolVehicle ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gVehUncrewed := bolCastToBf gVeh0 ⟨0⟩ bolCachedDefenses
  let vehUncrewedOk :=
    (namedPermanent gVehUncrewed "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (namedPermanent gVehUncrewed "Bolster Cruiser Test").status.plusOnePlusOne == 0
  let gVehCrew0 := bolPassTo gVeh0 ⟨0⟩
  let vehId := (namedPermanent gVehCrew0 "Bolster Cruiser Test").id
  let bearId := (namedPermanent gVehCrew0 "Bolster Bear A").id
  let gVehCrew1 := mustApply gVehCrew0 ⟨0⟩ (.activate vehId 0)
  let gVehCrew2 := Idle.settle (mustApply gVehCrew1 ⟨0⟩ (.choosePermanents #[bearId])) 40
  let gVehCrewed := bolCastToBf gVehCrew2 ⟨0⟩ bolCachedDefenses
  let vehCrewedOk :=
    (namedPermanent gVehCrewed "Bolster Cruiser Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gVehCrewed "Bolster Bear A").status.plusOnePlusOne == 0
  -- (b) Phased-out creature excluded (CR 702.26b): 1/1 phased out -> 2/2 bolstered!
  let gPh0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gPh1 := Idle.settle (bolCastTargetPerm gPh0 ⟨0⟩ bolPhaseOutSpell (namedPermanent gPh0 "Tiny One Bol Test").id) 40
  let gPh2 := bolCastToBf gPh1 ⟨0⟩ bolCachedDefenses
  let phasedOk :=
    (namedPermanent gPh2 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (gPh2.objects.find? (·.printed.name == "Tiny One Bol Test")).any (fun o => o.status.phasedOut && o.status.plusOnePlusOne == 0)
  -- (c) Face-down Morph 2/2 participates at toughness 2; turning face up to 5/5 in response shifts Bolster to 3/3!
  let gM0 := addToHand (bolEveryColor (addPermanent bolMain bolThreeThree ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) bolMorphCard ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Morph Giant Bol Test").id
  let gMFaceDown := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 60
  let morphId := ((gMFaceDown.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!.id
  let gMBolFD := bolCastToBf gMFaceDown ⟨0⟩ bolCachedDefenses
  let gMOnStack := bolCastToStack gMFaceDown ⟨0⟩ bolCachedDefenses
  let gMFlipped := mustApply (mustApply (bolEveryColor gMOnStack ⟨0⟩ 6) ⟨0⟩ (.activate morphId 0)) ⟨0⟩ .pay
  let gMFlippedDone := Idle.settle gMFlipped 60
  let morphOk :=
    (gMBolFD.findObject? morphId).any (fun o => o.status.faceDown && o.status.plusOnePlusOne == 3) &&
    (namedPermanent gMBolFD "Mid Three Bol Test").status.plusOnePlusOne == 0 &&
    (gMFlippedDone.findObject? morphId).any (fun o => !o.status.faceDown && o.status.plusOnePlusOne == 0) &&
    (namedPermanent gMFlippedDone "Mid Three Bol Test").status.plusOnePlusOne == 3
  -- (d) Layer 7a CDA (1 land -> 1/1 < 2/2), Layer 7b base P/T 1/1 (3/3 -> 1/1 < 2/2),
  -- Layer 7c -1/-1 counter + CR 704.5q annihilation (2/2 with -1/-1 is 1/1 < 2/2, bolster 2 -> net +1/+1),
  -- Layer 7d P/T switch (1/4 switched to 4/1 has toughness 1 < 2/2)!
  let gCda0 := addPermanent (addPermanent (addPermanent bolMain bolCdaCreature ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolPlains ⟨0⟩ ⟨0⟩
  let gCda1 := bolCastToBf gCda0 ⟨0⟩ bolCachedDefenses
  let gL7b0 := addPermanent (addPermanent bolMain bolThreeThree ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gL7b1 := Idle.settle (bolCastTargetPerm gL7b0 ⟨0⟩ bolSetBaseOneOne (namedPermanent gL7b0 "Mid Three Bol Test").id) 40
  let gL7b2 := bolCastToBf gL7b1 ⟨0⟩ bolCachedDefenses
  let gL7c0 := addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩
  let gL7c1 := gL7c0.putCountersCore (namedPermanent gL7c0 "Bolster Bear A").id .minusOneMinusOne 1
  let gL7c2 := bolCastToBf gL7c1 ⟨0⟩ bolHonorsReward
  let gL7d0 := addPermanent (addPermanent bolMain bolWall ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gL7d1 := Idle.settle (bolCastTargetPerm gL7d0 ⟨0⟩ bolSwitchPT (namedPermanent gL7d0 "Tough Wall Bol Test").id) 40
  let gL7d2 := bolCastToBf gL7d1 ⟨0⟩ bolCachedDefenses
  -- Layer 7c static Aura pump (+0/+2 on 1/1 -> 1/3 > 2/2, so 2/2 now has strictly least toughness!)
  let gAuraT0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gAuraT1 := Idle.settle (bolCastTargetPerm gAuraT0 ⟨0⟩ bolToughnessAura (namedPermanent gAuraT0 "Tiny One Bol Test").id) 40
  let gAuraT2 := bolCastToBf gAuraT1 ⟨0⟩ bolCachedDefenses
  let layers7Ok :=
    (namedPermanent gCda1 "Land Cda Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gL7b2 "Mid Three Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gL7c2 "Bolster Bear A").status.plusOnePlusOne == 1 &&
    (namedPermanent gL7c2 "Bolster Bear A").status.minusOneMinusOne == 0 &&
    (namedPermanent gL7c2 "Bolster Bear B").status.plusOnePlusOne == 0 &&
    (namedPermanent gL7d2 "Tough Wall Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gL7d2 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gAuraT2 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (namedPermanent gAuraT2 "Tiny One Bol Test").status.plusOnePlusOne == 0
  -- (e) Mid-stack response: pumping 1/1 (+3/+3 -> 4/4) in response shifts Bolster to 2/2!
  let gResp0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gResp1 := bolCastToStack gResp0 ⟨0⟩ bolCachedDefenses
  let gResp2 := Idle.settle (bolCastTargetPerm gResp1 ⟨0⟩ bolGiantGrowth (namedPermanent gResp1 "Tiny One Bol Test").id) 60
  let respPumpOk :=
    (namedPermanent gResp2 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gResp2 "Bolster Bear A").status.plusOnePlusOne == 3
  -- Split Section 4 into two guards for crisp diagnostics
  vehUncrewedOk && vehCrewedOk && phasedOk && morphOk && layers7Ok && respPumpOk

#guard
  -- (f) Gleam of Authority: grants vigilance + `"{W}, {T}: Bolster 1."` activated ability in Layer 6!
  let gGl0 := addPermanent (addPermanent bolMain bolWall ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩
  let wallId := (namedPermanent gGl0 "Tough Wall Bol Test").id
  let gGl1 := Idle.settle (bolCastTargetPerm gGl0 ⟨0⟩ bolGleamOfAuthority wallId) 40
  let gGl2 := bolEveryColor gGl1 ⟨0⟩ 4
  let gGl3 := Idle.settle (mustApply (mustApply gGl2 ⟨0⟩ (.activate wallId 0)) ⟨0⟩ .pay) 40
  let gleamOk :=
    gGl1.hasVigilance (namedPermanent gGl1 "Tough Wall Bol Test") &&
    (namedPermanent gGl3 "Tough Wall Bol Test").status.tapped &&
    (namedPermanent gGl3 "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gGl3 "Tough Wall Bol Test").status.plusOnePlusOne == 0
  gleamOk
#guard
  -- (g) Abzan Skycaptain dies trigger: Skycaptain is in graveyard, bolsters surviving Bear!
  let gSky0 := addPermanent (addPermanent bolMain bolAbzanSkycaptain ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gSky1 := Idle.settle (bolCastTargetPerm gSky0 ⟨0⟩ bolMurder (namedPermanent gSky0 "Abzan Skycaptain").id) 60
  bolGyHas gSky1 ⟨0⟩ "Abzan Skycaptain" &&
    (namedPermanent gSky1 "Bolster Bear A").status.plusOnePlusOne == 2
#guard
  -- (h) Abzan Advantage: legal target with 0 enchantments STILL bolsters 1; illegal target fizzles (CR 608.2b)!
  let gAdv0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDummyEnchantment ⟨1⟩ ⟨1⟩
  let gAdvSac := Idle.settle (bolCastTargetPlayer gAdv0 ⟨0⟩ bolAbzanAdvantage ⟨1⟩) 40
  let gAdvNoEnch := Idle.settle (bolCastTargetPlayer (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) ⟨0⟩ bolAbzanAdvantage ⟨1⟩) 40
  let gAdvFizz0 := addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩
  let gAdvFizz1 := bolCastTargetPlayer gAdvFizz0 ⟨0⟩ bolAbzanAdvantage ⟨1⟩
  let gAdvFizz2 := Idle.settle (addPermanent gAdvFizz1 bolPlayerHexproof ⟨1⟩ ⟨1⟩) 60
  bolGyHas gAdvSac ⟨1⟩ "Dummy Enchantment Bol Test" &&
    (namedPermanent gAdvSac "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAdvNoEnch "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAdvFizz2 "Tiny One Bol Test").status.plusOnePlusOne == 0
#guard
  -- (i) Anafenza, Kin-Tree Spirit: triggers on another nontoken creature (can bolster it!), NOT on tokens!
  let gAna0 := addPermanent bolMain bolAnafenza ⟨0⟩ ⟨0⟩
  let gAnaTok := bolCastToBf gAna0 ⟨0⟩ bolTokenMaker
  let gAnaCrea := bolCastToBf gAna0 ⟨0⟩ bolOneOne
  (namedPermanent gAnaTok "Anafenza, Kin-Tree Spirit").status.plusOnePlusOne == 0 &&
    (namedPermanent gAnaCrea "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAnaCrea "Anafenza, Kin-Tree Spirit").status.plusOnePlusOne == 0
#guard
  -- (j) Elite Scaleguard ETB bolsters 2 (even if Dress Down strips abilities while trigger is on stack, CR 113.7a)
  let gEs0 := addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩
  let gEs1 := bolCastToStack gEs0 ⟨0⟩ bolEliteScaleguard
  let gEsTrig := bolPassAll gEs1
  let gEsDd := Idle.settle (bolCastToStack gEsTrig ⟨1⟩ bolDressDown) 60
  let eliteOk :=
    (namedPermanent gEsDd "Bolster Bear A").status.plusOnePlusOne == 2 &&
    (namedPermanent gEsDd "Elite Scaleguard").status.plusOnePlusOne == 0
  eliteOk
#guard
  -- (k) Dromoka, the Eternal: two Dragons attacking triggers Bolster 2 TWICE sequentially!
  let gDr0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolDromokaEternal ⟨0⟩ ⟨0⟩) bolDragonMate ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gDrAtk := skipToPending gDr0 .declareAttackers 40
  let dromId := (namedPermanent gDrAtk "Dromoka, the Eternal").id
  let mateId := (namedPermanent gDrAtk "Winged Dragon Bol Test").id
  let gDrDecl := Idle.settle (mustApply gDrAtk ⟨0⟩ (.declareAttackers #[dromId, mateId])) 60
  let dromokaOk :=
    (namedPermanent gDrDecl "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gDrDecl "Bolster Bear A").status.plusOnePlusOne == 2
  dromokaOk
#guard
  -- (l) Map the Wastes: searches basic land tapped, shuffles, then bolsters 1!
  let gMap0 := addToLibraryTop (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolPlains ⟨0⟩
  let gMapP := bolPassAll (bolCastToStack gMap0 ⟨0⟩ bolMapTheWastes)
  let gMap1 :=
    match gMapP.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some lid => Idle.settle (mustApply gMapP p (.choosePermanents #[lid])) 60
      | none => Idle.settle gMapP 60
    | _ => Idle.settle gMapP 60
  let mapOk :=
    (namedPermanent gMap1 "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (gMap1.permanentsOf ⟨0⟩).any (fun o => gMap1.isLand o && o.status.tapped)
  mapOk

/-! ### Section 5: CR 616.1 Counter Replacements, *Solemnity*, CR 122.6 Triggers, & CR 603.2d Trigger Doubling -/

#guard
  -- (a) Doubling Season (2 -> 4) and Hardened Scales (2 -> 3)
  let gDs := bolCastToBf (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ bolHonorsReward
  let gHs := bolCastToBf (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) ⟨0⟩ bolHonorsReward
  let simpleReplOk :=
    (namedPermanent gDs "Tiny One Bol Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gHs "Tiny One Bol Test").status.plusOnePlusOne == 3
  -- (b) Non-commuting Doubling Season + Hardened Scales interactive CR 616.1 ordering (`2*(2+1)=6` vs `(2*2)+1=5`)
  let gNc0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gNcPrompt := bolPassAll (bolCastToStack gNc0 ⟨0⟩ bolHonorsReward)
  let ncChoices := match gNcPrompt.pending with | .chooseReplacement ⟨0⟩ cs => cs | _ => #[]
  let nonCommuteOk :=
    match ncChoices[0]?, ncChoices[1]? with
    | some r0, some r1 =>
      let ncOpt0 := Idle.settle (mustApply gNcPrompt ⟨0⟩ (.chooseReplacement r0)) 40
      let ncOpt1 := Idle.settle (mustApply gNcPrompt ⟨0⟩ (.chooseReplacement r1)) 40
      let c0 := (namedPermanent ncOpt0 "Tiny One Bol Test").status.plusOnePlusOne
      let c1 := (namedPermanent ncOpt1 "Tiny One Bol Test").status.plusOnePlusOne
      ncChoices.size == 2 && ((c0 == 5 && c1 == 6) || (c0 == 6 && c1 == 5))
    | _, _ => false
  -- (c) Pause-safe Scale Blessing continuation across non-commuting CR 616.1 counter replacement!
  let gSbNc0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gSbNcP1 := bolPassAll (bolCastToStack gSbNc0 ⟨0⟩ bolScaleBlessing)
  let scalePauseOk :=
    match gSbNcP1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs[0]? with
      | some r0 =>
        let gSbNcDone := Idle.settle (mustApply gSbNcP1 ⟨0⟩ (.chooseReplacement r0)) 60
        cs.size == 2 && (namedPermanent gSbNcDone "Tiny One Bol Test").status.plusOnePlusOne >= 6
      | none => false
    | _ => false
  -- (d) Solemnity (CR 101.2): MUST still choose strict least-toughness 1/1 (cannot skip to 2/2!), 0 counters placed!
  let gSol0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolSolemnity ⟨0⟩ ⟨0⟩
  let gSol1 := bolCastToBf gSol0 ⟨0⟩ bolCachedDefenses
  let gLock0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gLock1 := Idle.settle (bolCastTargetPerm gLock0 ⟨0⟩ bolNoCountersAura (namedPermanent gLock0 "Tiny One Bol Test").id) 40
  let gLock2 := bolCastToBf gLock1 ⟨0⟩ bolCachedDefenses
  let gTieLock0 := addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩
  let gTieLock1 := Idle.settle (bolCastTargetPerm gTieLock0 ⟨0⟩ bolNoCountersAura (namedPermanent gTieLock0 "Bolster Bear A").id) 40
  let gTieLockP := bolPassAll (bolCastToStack gTieLock1 ⟨0⟩ bolCachedDefenses)
  let gTiePickLocked := Idle.settle (mustApply gTieLockP ⟨0⟩ (.choosePermanents #[(namedPermanent gTieLock1 "Bolster Bear A").id])) 40
  let gTiePickFree := Idle.settle (mustApply gTieLockP ⟨0⟩ (.choosePermanents #[(namedPermanent gTieLock1 "Bolster Bear B").id])) 40
  let solemnityOk :=
    (namedPermanent gSol1 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gSol1 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gLock2 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gLock2 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickLocked "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickLocked "Bolster Bear B").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickFree "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickFree "Bolster Bear B").status.plusOnePlusOne == 3
  -- (e) CR 122.6 counter trigger fires on Bolster N > 0, does NOT fire under Solemnity!
  let gW0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolCounterWatcher ⟨0⟩ ⟨0⟩
  let wLife0 := (gW0.player ⟨0⟩).life
  let gW1 := bolCastToBf gW0 ⟨0⟩ bolCachedDefenses
  let gWSol := bolCastToBf (addPermanent gW0 bolSolemnity ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let watcherOk :=
    (gW1.player ⟨0⟩).life == wLife0 + 3 &&
    (gWSol.player ⟨0⟩).life == wLife0
  -- (f) CR 603.2d Panharmonicon doubles Elite Scaleguard's ETB Bolster 2 -> sequentially bolsters 1/1 then 2/2!
  let gPan0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolPanharmonicon ⟨0⟩ ⟨0⟩
  let gPan1 := bolCastToBf gPan0 ⟨0⟩ bolEliteScaleguard
  let panOk :=
    (namedPermanent gPan1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gPan1 "Bolster Bear A").status.plusOnePlusOne == 2 &&
    (namedPermanent gPan1 "Elite Scaleguard").status.plusOnePlusOne == 0
  simpleReplOk && nonCommuteOk && scalePauseOk && solemnityOk && watcherOk && panOk

/-! ### Section 6: Multi-Player APNAP (CR 101.4), Optional, FFA Departure (CR 800.4a), 2HG (CR 810.5), CR 724, & Replay -/

#guard
  -- (a) CR 101.4 Two-Phase APNAP `"Each player bolsters 2."`:
  -- P0 (AP) has tied Bear A & Bear B; P1 (NAP) has tied Bear A & Bear B.
  -- P0 chooses FIRST; during P1's choice, P0's chosen Bear STILL has 0 counters; then BOTH get 2 counters simultaneously in ONE batch!
  let gAp0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolBearA ⟨1⟩ ⟨1⟩) bolBearB ⟨1⟩ ⟨1⟩) bolGlobalCounterWatcher ⟨0⟩ ⟨0⟩
  let p0A := ((gAp0.permanentsOf ⟨0⟩).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p1B := ((gAp0.permanentsOf ⟨1⟩).find? (·.printed.name == "Bolster Bear B")).get!.id
  let gApP0 := bolPassAll (bolCastToStack gAp0 ⟨0⟩ bolEachPlayerSpell)
  let apP0PromptOk := match gApP0.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false
  let gApP1 := mustApply gApP0 ⟨0⟩ (.choosePermanents #[p0A])
  let apP1PromptOk :=
    (match gApP1.pending with | .resolutionChoice ⟨1⟩ (.chooseObjects _) => true | _ => false) &&
    (gApP1.object! p0A).status.plusOnePlusOne == 0
  let gApDone := Idle.settle (mustApply gApP1 ⟨1⟩ (.choosePermanents #[p1B])) 60
  let counterEvents := (gApDone.events.extract gAp0.events.size gApDone.events.size).filter fun ev =>
    !ev.countersPutInEvent.isEmpty
  let sameBatchOk :=
    counterEvents.size == 2 &&
    (match counterEvents[0]?, counterEvents[1]? with
     | some e0, some e1 => (bolEventBatch? e0).isSome && bolEventBatch? e0 == bolEventBatch? e1
     | _, _ => false)
  let apnapOk :=
    apP0PromptOk && apP1PromptOk && sameBatchOk &&
    (gApDone.object! p0A).status.plusOnePlusOne == 2 &&
    (gApDone.object! p1B).status.plusOnePlusOne == 2 &&
    (gApDone.player ⟨0⟩).life == (gAp0.player ⟨0⟩).life + 4
  -- (b) Multi-player `"Each player bolsters 2."` with non-commuting CR 616.1 replacement on P0:
  -- pauses on P0's replacement choice, then places BOTH P0's and P1's counters in the SAME batch!
  let gApNc0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolOneOne ⟨1⟩ ⟨1⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gApNcP := bolPassAll (bolCastToStack gApNc0 ⟨0⟩ bolEachPlayerSpell)
  let apnapReplOk :=
    match gApNcP.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs[0]? with
      | some r0 =>
        let gApNcDone := Idle.settle (mustApply gApNcP ⟨0⟩ (.chooseReplacement r0)) 60
        let ncCevs := (gApNcDone.events.extract gApNc0.events.size gApNcDone.events.size).filter fun ev =>
          !ev.countersPutInEvent.isEmpty
        cs.size == 2 &&
        ((gApNcDone.permanentsOf ⟨0⟩).find? (·.printed.name == "Tiny One Bol Test")).any (fun o => o.status.plusOnePlusOne == 5 || o.status.plusOnePlusOne == 6) &&
        ((gApNcDone.permanentsOf ⟨1⟩).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 2) &&
        ncCevs.size == 2 &&
        (match ncCevs[0]?, ncCevs[1]? with
         | some e0, some e1 => (bolEventBatch? e0).isSome && bolEventBatch? e0 == bolEventBatch? e1
         | _, _ => false)
      | none => false
    | _ => false
  -- (c) `"Target player bolsters 2."`, `"Each opponent bolsters 1."`, and `"You may bolster 2."` (accept vs. decline)
  let gTp := Idle.settle (bolCastTargetPlayer (addPermanent bolMain bolOneOne ⟨1⟩ ⟨1⟩) ⟨0⟩ bolTargetPlayerSpell ⟨1⟩) 40
  let gEo := bolCastToBf (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolOneOne ⟨1⟩ ⟨1⟩) ⟨0⟩ bolEachOpponentSpell
  let gMayP := bolPassAll (bolCastToStack (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) ⟨0⟩ bolMaySpell)
  let gMayYes := Idle.settle (mustApply gMayP ⟨0⟩ .accept) 40
  let gMayNo := Idle.settle (mustApply gMayP ⟨0⟩ .decline) 40
  let variantsOk :=
    (namedPermanent gTp "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    ((gEo.permanentsOf ⟨0⟩).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 0) &&
    ((gEo.permanentsOf ⟨1⟩).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 1) &&
    (namedPermanent gMayYes "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gMayNo "Tiny One Bol Test").status.plusOnePlusOne == 0
  -- (d) 3-player FFA CR 800.4a departure mid-choice:
  -- Case 1: P0 chose Bear A, P1 (choosing between tied Bears) concedes -> P2 still chooses & P0 + P2 both get counters!
  let g3pBase := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3pBase.activePlayer
  let others := g3pBase.apnapOrder.filter (· != p0)
  let p1 := others[0]!
  let p2 := others[1]!
  let g3p0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g3pBase bolBearA p0 p0)
            bolBearB p0 p0)
          bolBearA p1 p1)
        bolBearB p1 p1)
      bolOneOne p2 p2
  let p0BearA := ((g3p0.permanentsOf p0).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p2One := ((g3p0.permanentsOf p2).find? (·.printed.name == "Tiny One Bol Test")).get!.id
  let g3pP0 := bolPassAll (bolCastToStack g3p0 p0 bolEachPlayerSpell)
  let g3pP1 := mustApply g3pP0 p0 (.choosePermanents #[p0BearA])
  let g3pP1Gone := Idle.settle (mustApply g3pP1 p1 .concede) 60
  let ffaCase1Ok :=
    (match g3pP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pP1Gone.findPlayer? p1).any (·.leftTheGame) &&
    (g3pP1Gone.object! p0BearA).status.plusOnePlusOne == 2 &&
    (g3pP1Gone.object! p2One).status.plusOnePlusOne == 2
  -- Case 2: P2 owns one of P1's tied Bears; P2 concedes while P1 is choosing -> tie breaks, P1 auto-bolsters own Bear!
  let g3pB0 := addPermanent (addPermanent g3pBase bolBearA p1 p1) bolBearB p2 p1
  let p1OwnBear := ((g3pB0.permanentsOf p1).find? (·.printed.name == "Bolster Bear A")).get!.id
  let g3pBP1 := bolPassAll (bolCastToStack g3pB0 p0 bolEachPlayerSpell)
  let g3pBP2Gone := Idle.settle (mustApply g3pBP1 p2 .concede) 60
  let ffaCase2Ok :=
    (match g3pBP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pBP2Gone.findPlayer? p2).any (·.leftTheGame) &&
    (g3pBP2Gone.object! p1OwnBear).status.plusOnePlusOne == 2
  -- Case 3: P2 controls `"Red creatures get -0/-1"` tying P1's red 2/3 (2/2) with P1's white 2/2;
  -- when P2 concedes mid-choice, anthem leaves -> red 2/3 reverts to toughness 3 -> P1 auto-bolsters white 2/2!
  let g3pC0 := addPermanent (addPermanent (addPermanent g3pBase bolBearA p1 p1) bolRedTwoThree p1 p1) bolRedMinusToughnessAnthem p2 p2
  let p1WhiteBear := ((g3pC0.permanentsOf p1).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p1RedHill := ((g3pC0.permanentsOf p1).find? (·.printed.name == "Red Hill Bol Test")).get!.id
  let g3pCP1 := bolPassAll (bolCastToStack g3pC0 p0 bolEachPlayerSpell)
  let g3pCP2Gone := Idle.settle (mustApply g3pCP1 p2 .concede) 60
  let ffaCase3Ok :=
    (match g3pCP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pCP2Gone.findPlayer? p2).any (·.leftTheGame) &&
    (g3pCP2Gone.object! p1WhiteBear).status.plusOnePlusOne == 2 &&
    (g3pCP2Gone.object! p1RedHill).status.plusOnePlusOne == 0
  -- Case 4 (CR 800.4a / 800.4d / 701.39a / 608.2c / 609.3):
  -- P0 controls a 3/3 owned by P2 via P0's `"Gain control of target creature."` effect; P1 controls two tied 2/2s; P2 controls a 1/1.
  -- P2 casts `"Each player bolsters 2. Those creatures gain flying until end of turn."` on P0's main phase.
  -- P0 auto-chooses the stolen 3/3, then P1 is prompted for its tie. Before P1 chooses, P0 concedes:
  -- P0's control-changing effect ends and the 3/3 returns to P2 on the battlefield. When P1 picks Bear A,
  -- P2 auto-chooses its 1/1, and ALL THREE creatures (including the returned 3/3!) still receive
  -- two +1/+1 counters in one batch, with the returned 3/3's counter event attributed to P2
  -- (`Game.counterPutter`, NOT departed P0), and all three gain flying from `StepOutcome.objects`!
  let g3pD0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g3pBase bolThreeThree p2 p2)
          bolBearA p1 p1)
        bolBearB p1 p1)
      bolOneOne p2 p2
  let stolenId := ((g3pD0.permanentsOf p2).find? (·.printed.name == "Mid Three Bol Test")).get!.id
  let p1BearA := ((g3pD0.permanentsOf p1).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p2TinyId := ((g3pD0.permanentsOf p2).find? (·.printed.name == "Tiny One Bol Test")).get!.id
  let g3pD1 := Idle.settle (bolCastTargetPerm g3pD0 p0 bolStealSpell stolenId) 60
  let g3pD2 := mustApply (mustApply g3pD1 p0 .pass) p1 .pass
  let g3pDP1 := bolPassAll (bolCastToStack g3pD2 p2 bolEachPlayerFlyingSpell)
  let g3pDP0Gone := mustApply g3pDP1 p0 .concede
  let g3pDDone := Idle.settle (mustApply g3pDP0Gone p1 (.choosePermanents #[p1BearA])) 60
  let stolenCounterActor? :=
    (g3pDDone.events.extract g3pD2.events.size g3pDDone.events.size).findSome? fun ev =>
      match ev with
      | .rules _ (.permanent (.counters (.object eo) .plusOnePlusOne (.put _) actor)) _ _ =>
        if eo.id == some stolenId then some actor else none
      | _ => none
  let dCevs := (g3pDDone.events.extract g3pD2.events.size g3pDDone.events.size).filter fun ev =>
    !ev.countersPutInEvent.isEmpty
  let dSameBatchOk :=
    dCevs.size == 3 &&
    (match dCevs[0]?, dCevs[1]?, dCevs[2]? with
     | some e0, some e1, some e2 =>
       (bolEventBatch? e0).isSome &&
       bolEventBatch? e0 == bolEventBatch? e1 &&
       bolEventBatch? e1 == bolEventBatch? e2
     | _, _, _ => false)
  let dReplayed := g3pD2.replayEvents (g3pDDone.events.extract g3pD2.events.size g3pDDone.events.size)
  let ffaCase4Ok :=
    g3pD1.controlledBy (g3pD1.object! stolenId) p0 &&
    (match g3pDP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pDP0Gone.findPlayer? p0).any (·.leftTheGame) &&
    g3pDP0Gone.controlledBy (g3pDP0Gone.object! stolenId) p2 &&
    (match g3pDP0Gone.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pDDone.object! stolenId).status.plusOnePlusOne == 2 &&
    (g3pDDone.object! p1BearA).status.plusOnePlusOne == 2 &&
    (g3pDDone.object! p2TinyId).status.plusOnePlusOne == 2 &&
    stolenCounterActor? == some (some p2) &&
    dSameBatchOk &&
    g3pDDone.hasFlying (g3pDDone.object! stolenId) &&
    g3pDDone.hasFlying (g3pDDone.object! p1BearA) &&
    g3pDDone.hasFlying (g3pDDone.object! p2TinyId) &&
    (dReplayed.object! stolenId).status.plusOnePlusOne == 2 &&
    dReplayed.hasFlying (dReplayed.object! stolenId)
  -- (d2) StepOutcome `"That creature"` delivery across interactive tie-break AND CR 616.1 replacement pause!
  let gBind0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let bindB := (namedPermanent gBind0 "Bolster Bear B").id
  let gBindP1 := bolPassAll (bolCastToStack gBind0 ⟨0⟩ bolGrantFlyingSpell)
  let gBindP2 := mustApply gBindP1 ⟨0⟩ (.choosePermanents #[bindB])
  let bindFollowUpOk :=
    match gBindP2.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs[0]? with
      | some r0 =>
        let gBindDone := Idle.settle (mustApply gBindP2 ⟨0⟩ (.chooseReplacement r0)) 60
        cs.size == 2 &&
        ((namedPermanent gBindDone "Bolster Bear B").status.plusOnePlusOne == 5 ||
          (namedPermanent gBindDone "Bolster Bear B").status.plusOnePlusOne == 6) &&
        gBindDone.hasFlying (namedPermanent gBindDone "Bolster Bear B") &&
        !gBindDone.hasFlying (namedPermanent gBindDone "Bolster Bear A")
      | none => false
    | _ => false
  -- (e) Two-Headed Giant (CR 810.5): Head 0 bolsters ONLY its own 2/2, ignoring teammate Head 1's smaller 1/1!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let g2h1 := addPermanent (addPermanent g2h0 bolBearA h0 h0) bolOneOne mate mate
  let g2hDone := bolCastToBf g2h1 h0 bolCachedDefenses
  let twoHgOk :=
    ((g2hDone.permanentsOf h0).find? (·.printed.name == "Bolster Bear A")).any (·.status.plusOnePlusOne == 3) &&
    ((g2hDone.permanentsOf mate).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 0)
  -- (f) CR 724 Controlling another player: controller makes the Bolster tie-break choice for the controlled player!
  let gCtrl0 := addPermanent (addPermanent bolMain bolBearA ⟨1⟩ ⟨1⟩) bolBearB ⟨1⟩ ⟨1⟩
  let gCtrl1 := Idle.settle (bolCastTargetPlayer gCtrl0 ⟨0⟩ bolMindslaver ⟨1⟩) 60
  let gCtrlP1Turn := bolAdvanceToNextTurnMain gCtrl1 ⟨1⟩
  let p1BearB := ((gCtrlP1Turn.permanentsOf ⟨1⟩).find? (·.printed.name == "Bolster Bear B")).get!.id
  let gCtrlCast0 := addToHand (bolEveryColor gCtrlP1Turn ⟨1⟩ 8) bolCachedDefenses ⟨1⟩
  let gCtrlCast1 := mustApply gCtrlCast0 ⟨0⟩ (.cast (handCardNamed gCtrlCast0 ⟨1⟩ "Cached Defenses").id)
  let gCtrlCast2 := bolPassAll (mustApply gCtrlCast1 ⟨0⟩ .pay)
  let gCtrlDone := Idle.settle (mustApply gCtrlCast2 ⟨0⟩ (.choosePermanents #[p1BearB])) 40
  let ctrlOtherOk :=
    (gCtrlDone.object! p1BearB).status.plusOnePlusOne == 3
  -- (g) Deterministic `Game.replayEvents` across tie-break choice + simultaneous APNAP counter batch!
  let replayed := gAp0.replayEvents (gApDone.events.extract gAp0.events.size gApDone.events.size)
  let replayOk :=
    (replayed.object! p0A).status.plusOnePlusOne == 2 &&
    (replayed.object! p1B).status.plusOnePlusOne == 2 &&
    (replayed.player ⟨0⟩).life == (gApDone.player ⟨0⟩).life &&
    replayed.events.size == gApDone.events.size
  apnapOk && apnapReplOk && variantsOk && ffaCase1Ok && ffaCase2Ok && ffaCase3Ok && ffaCase4Ok && bindFollowUpOk && twoHgOk && ctrlOtherOk && replayOk

/-! ### Section 7: *Optimus Prime, Autobot Leader* Follow-Up Linking (`"The chosen creature"` & `"When that creature ... this turn"`, CR 608.2c / 603.7) -/

#guard
  -- (a) Unique least-toughness creature (`1/1`) vs. larger creature (`3/3`) alongside Optimus Prime (`6/8`):
  -- Attack with `1/1` and `3/3`: Bolster 2 chooses `1/1` -> `1/1` gets +2/+2 and gains trample, `3/3` gets neither.
  let gOpt0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent bolMain bolOptimusPrime ⟨0⟩ ⟨0⟩)
          bolOneOne ⟨0⟩ ⟨0⟩)
        bolThreeThree ⟨0⟩ ⟨0⟩)
      bolFiveFive ⟨1⟩ ⟨1⟩
  let optId := (namedPermanent gOpt0 "Optimus Prime, Autobot Leader").id
  let oneId := (namedPermanent gOpt0 "Tiny One Bol Test").id
  let threeId := (namedPermanent gOpt0 "Mid Three Bol Test").id
  let wallId := (namedPermanent gOpt0 "Big Five Bol Test").id
  let gOptAtk := skipToPending gOpt0 .declareAttackers 40
  let gOptDec := mustApply gOptAtk ⟨0⟩ (.declareAttackers #[oneId, threeId])
  let gOptPostTrig := Idle.settle gOptDec 40
  let optTrampleOk :=
    (gOptPostTrig.object! oneId).status.plusOnePlusOne == 2 &&
    (gOptPostTrig.object! threeId).status.plusOnePlusOne == 0 &&
    gOptPostTrig.hasTrample (gOptPostTrig.object! oneId) &&
    !gOptPostTrig.hasTrample (gOptPostTrig.object! threeId) &&
    !(gOptPostTrig.object! optId).status.transformed
  -- Branch A: opponent blocks the bolstered `1/1` (now 3/3 trample) with a 5/5 (0 combat damage to player),
  -- leaving the non-bolstered `3/3` unblocked (deals 3 combat damage to player) -> Optimus does NOT convert!
  let gOptBlkA := skipToPending gOptPostTrig .declareBlockers 40
  let gOptDoneA := skipTo (mustApply gOptBlkA ⟨1⟩ (.declareBlockers #[(wallId, oneId)])) .postcombatMain 60
  let optNonBolsteredNoConvertOk :=
    !(gOptDoneA.object! optId).status.transformed &&
    gOptDoneA.name (gOptDoneA.object! optId) == "Optimus Prime, Autobot Leader" &&
    (gOptDoneA.player ⟨1⟩).life == (gOpt0.player ⟨1⟩).life - 3
  -- Branch B: opponent blocks the non-bolstered `3/3` with the 5/5, leaving the bolstered `1/1` (now 3/3)
  -- unblocked (deals 3 combat damage to player) -> delayed trigger fires and converts Optimus to Hero!
  let gOptDoneB := skipTo (mustApply gOptBlkA ⟨1⟩ (.declareBlockers #[(wallId, threeId)])) .postcombatMain 60
  let optBolsteredConvertsOk :=
    (gOptDoneB.object! optId).status.transformed &&
    gOptDoneB.name (gOptDoneB.object! optId) == "Optimus Prime, Hero" &&
    (gOptDoneB.player ⟨1⟩).life == (gOpt0.player ⟨1⟩).life - 3
  -- (b) Tie-break path (`2/2` Bear A & `2/2` Bear B tied): player picks Bear B ->
  -- ONLY Bear B gets +2/+2 and trample; Bear A dealing combat damage does NOT convert Optimus,
  -- while Bear B dealing combat damage DOES convert Optimus!
  let gTieOpt0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent bolMain bolOptimusPrime ⟨0⟩ ⟨0⟩)
          bolBearA ⟨0⟩ ⟨0⟩)
        bolBearB ⟨0⟩ ⟨0⟩)
      bolFiveFive ⟨1⟩ ⟨1⟩
  let tOptId := (namedPermanent gTieOpt0 "Optimus Prime, Autobot Leader").id
  let tAId := (namedPermanent gTieOpt0 "Bolster Bear A").id
  let tBId := (namedPermanent gTieOpt0 "Bolster Bear B").id
  let tWallId := (namedPermanent gTieOpt0 "Big Five Bol Test").id
  let gTieOptAtk := skipToPending gTieOpt0 .declareAttackers 40
  let gTieOptDec := bolPassAll (mustApply gTieOptAtk ⟨0⟩ (.declareAttackers #[tAId, tBId]))
  let gTieOptPost := Idle.settle (mustApply gTieOptDec ⟨0⟩ (.choosePermanents #[tBId])) 40
  let tieTrampleOk :=
    (gTieOptPost.object! tBId).status.plusOnePlusOne == 2 &&
    (gTieOptPost.object! tAId).status.plusOnePlusOne == 0 &&
    gTieOptPost.hasTrample (gTieOptPost.object! tBId) &&
    !gTieOptPost.hasTrample (gTieOptPost.object! tAId)
  let gTieOptBlk := skipToPending gTieOptPost .declareBlockers 40
  let gTieOptNoConv := skipTo (mustApply gTieOptBlk ⟨1⟩ (.declareBlockers #[(tWallId, tBId)])) .postcombatMain 60
  let gTieOptConv := skipTo (mustApply gTieOptBlk ⟨1⟩ (.declareBlockers #[(tWallId, tAId)])) .postcombatMain 60
  let tieReplay := gTieOpt0.replayEvents (gTieOptConv.events.extract gTieOpt0.events.size gTieOptConv.events.size)
  let tieConvertOk :=
    !(gTieOptNoConv.object! tOptId).status.transformed &&
    (gTieOptConv.object! tOptId).status.transformed &&
    gTieOptConv.name (gTieOptConv.object! tOptId) == "Optimus Prime, Hero" &&
    (tieReplay.object! tOptId).status.transformed
  -- (c) CR 603.7b stated duration (`"this turn"`): `oneShot := false` so the delayed trigger fires
  -- on EVERY matching combat-damage event that turn! Give the bolstered creature double strike,
  -- counter the first-strike convert trigger with Stifle -> Optimus stays front-face -> regular
  -- combat damage fires the delayed trigger a SECOND time and converts Optimus to Hero!
  let gDs0 :=
    addPermanent
      (addPermanent
        (addPermanent bolMain bolOptimusPrime ⟨0⟩ ⟨0⟩)
        bolDoubleStrikeOne ⟨0⟩ ⟨0⟩)
      bolThreeThree ⟨0⟩ ⟨0⟩
  let dsOptId := (namedPermanent gDs0 "Optimus Prime, Autobot Leader").id
  let dsOneId := (namedPermanent gDs0 "Double Strike One Bol Test").id
  let gDsAtk := skipToPending gDs0 .declareAttackers 40
  let gDsPostTrig := Idle.settle (mustApply gDsAtk ⟨0⟩ (.declareAttackers #[dsOneId])) 40
  let gDsBlk := skipToPending gDsPostTrig .declareBlockers 40
  let gDsNoBlk := mustApply gDsBlk ⟨1⟩ (.declareBlockers #[])
  -- Pass priority in Declare Blockers to enter first-strike combat damage step where the trigger stacks!
  let gDsFirstTrig := mustApply (mustApply gDsNoBlk ⟨0⟩ .pass) ⟨1⟩ .pass
  let dsTrigOk :=
    gDsFirstTrig.step == .combatDamage &&
    gDsFirstTrig.stack.size == 1 &&
    !(gDsFirstTrig.object! dsOptId).status.transformed
  -- Player 1 casts Stifle targeting the first-strike convert trigger!
  let dsTrigId := gDsFirstTrig.stack.back!.objectId
  let gDsP1 := bolPassTo gDsFirstTrig ⟨1⟩
  let gDsHand := addToHand (bolEveryColor gDsP1 ⟨1⟩ 6) bolStifle ⟨1⟩
  let gDsCast := mustApply gDsHand ⟨1⟩ (.cast (handCardNamed gDsHand ⟨1⟩ "Stifle Bol Test").id)
  let gDsTgt := mustApply gDsCast ⟨1⟩ (.target (.card dsTrigId))
  let gDsPaid := mustApply gDsTgt ⟨1⟩ .pay
  let gDsAfterStifle := Idle.settle gDsPaid 40
  let dsStifledOk :=
    gDsAfterStifle.stack.isEmpty &&
    !(gDsAfterStifle.object! dsOptId).status.transformed &&
    gDsAfterStifle.name (gDsAfterStifle.object! dsOptId) == "Optimus Prime, Autobot Leader"
  -- Advance through regular combat damage step to postcombat main: second hit fires trigger again and converts Optimus!
  let gDsDone := skipTo gDsAfterStifle .postcombatMain 60
  let dsReplay := gDs0.replayEvents (gDsDone.events.extract gDs0.events.size gDsDone.events.size)
  let dsSecondHitConvertsOk :=
    dsTrigOk && dsStifledOk &&
    (gDsDone.object! dsOptId).status.transformed &&
    gDsDone.name (gDsDone.object! dsOptId) == "Optimus Prime, Hero" &&
    (gDsDone.player ⟨1⟩).life == (gDs0.player ⟨1⟩).life - 6 &&
    (dsReplay.object! dsOptId).status.transformed
  -- (d) `", then "` form (`"Bolster 2, then the chosen creature gains trample until end of turn."`)
  let gThen0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolThreeThree ⟨0⟩ ⟨0⟩
  let gThen1 := bolCastToBf gThen0 ⟨0⟩ bolThenChosenTrample
  let thenFormOk :=
    (namedPermanent gThen1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    gThen1.hasTrample (namedPermanent gThen1 "Tiny One Bol Test") &&
    !gThen1.hasTrample (namedPermanent gThen1 "Mid Three Bol Test")
  optTrampleOk && optNonBolsteredNoConvertOk && optBolsteredConvertsOk &&
    tieTrampleOk && tieConvertOk && dsSecondHitConvertsOk && thenFormOk

end Mtg.Engine.Tests
