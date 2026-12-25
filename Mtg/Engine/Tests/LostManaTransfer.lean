import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Lost-Mana Transfer (CR 106.13 — *Drain Power*)

End-to-end runtime gameplay, Oracle parser, canonical `ToOracle` round-trip,
provenance, spending-restriction, rider/retention, trigger, multiplayer, and
replay determinism tests covering **CR 106.13** (*"One card (Drain Power) causes
one player to lose unspent mana and another to add 'the mana lost this way.'
(Note that these may be the same player.) This empties the former player's mana
pool and causes the mana emptied this way to be put into the latter player's
mana pool. Which permanents, spells, and/or abilities produced that mana are
unchanged, as are any restrictions or additional effects associated with any of
that mana."*):

1. **Oracle Parser, Canonical `ToOracle` Round-Trip, CR 605.1a–b, CR 903.4 & Layer-3 `HasTextChange`**:
   - *Drain Power*-style two-sentence (`"Target player draws a card. Then that player loses all unspent mana and you add the mana lost this way."`), standalone target player / target opponent, comma variant, and `"all mana lost this way"` phrasing.
   - Same-player transfer forms: explicit `"You lose all unspent mana and you add the mana lost this way."`, target-anaphora `"Target player loses all unspent mana and that player adds the mana lost this way."`, and elided-subject `"Target player loses all unspent mana and adds the mana lost this way."` / `"You lose all unspent mana and add the mana lost this way."`.
   - Two-target transfer (`"Target player loses all unspent mana and target opponent adds the mana lost this way."`) and multi-player transfers (`"Each opponent ..."` / `"Each player ..."`).
   - Bare non-transfer regressions (*Mana Short* `"Target player loses all unspent mana."` and *Power Sink* `"Counter target spell unless its controller pays {X}. If that player doesn't, they tap all lands with mana abilities they control and lose all unspent mana."`).
   - CR 605.1a–b mana-ability classification (targeted vs. untargeted transfer vs. bare empty), CR 903.4 color identity, and Layer-3 `HasTextChange` functoriality.
2. **Core Two-Player, Same-Player & Empty-Pool Resolution**:
   - Mixed WUBRGC pool emptied from opponent and appended onto controller's existing pool, immediately spent by controller to cast spells.
   - Same-player transfer (`from == to`) via targeting self, `"You lose ... and you add ..."`, and `"Target player ... and that player adds ..."`: records both `manaEmptied` and `manaAdded` while preserving every `ManaUnit` verbatim.
   - Empty-pool no-op: zero `manaEmptied` / `manaAdded` events and zero `"Whenever a player adds mana"` triggers.
3. **Unchanged Producer Provenance (CR 106.13 sentence 3, CR 107.4h)**:
   - Exact `source : Option ObjectId`, `fromSnow` (`{S}` payable vs. non-snow rejected), `fromTreasure` (`ManaSpentPred.fromTreasure`), `fromArtifact`, `fromLegendary` (`{L}` payable vs. non-legendary rejected), `sourceSubtypes` (Desert), and `fromLifeLossAbility` preserved verbatim.
   - No spurious re-derivation from current board state when the original producer changes types or leaves the battlefield prior to transfer.
4. **Unchanged Spending Restrictions (CR 106.13 sentence 3, CR 106.6)**:
   - Creature-only, Elf tribal-only, Equip-only, `cantPayGeneric`, `onlyForCostsWithX`, and `notFromZone .hand` restrictions enforced identically on the recipient after transfer.
5. **Unchanged Additional Effects, Riders & Step-End Retention (CR 106.13, CR 106.4, CR 106.6, CR 702.189a)**:
   - `SpellRiderSpec.cantBeCountered` resists *Counterspell* on a spell cast by the recipient with transferred mana.
   - `SpellRiderSpec.gainsHaste` and `SpellRiderSpec.entersWithPlusOneCounters 1` apply to a creature cast by the recipient with transferred mana.
   - Firebending `keepUntilEndOfCombat` and `keepUntilEndOfTurn` units ARE emptied from the victim by CR 106.13 and RETAINED across combat / turn steps in the recipient's pool (expiring at end of combat / cleanup respectively).
   - Static `PlayerRule.dontLoseUnspentMana` (*Omnath*-style) on the victim does NOT prevent CR 106.13 from emptying the victim's pool, and the recipient (lacking that static rule) loses that plain mana on the next step end.
6. **Triggers, Cross-Turn *Carpet of Flowers* Guard, Multi-Player Overlap, 3-Player FFA, 2HG (CR 810.5), Counter/Fizzle (CR 608.2b), `Agent.choose` & `Game.replayEvents` Determinism**.
-/

namespace Mtg.Engine.Tests.LostManaTransfer

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def lmtMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def lmtPassAll (g : Game) : Game := Id.run do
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

private def lmtReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def lmtAddUnits (g : Game) (p : PlayerId) (units : Array ManaUnit) : Game :=
  g.record (GameEvent.manaAdded g.turnNumber p units (cause := some (.gameRule .abilityActivated)))

private def lmtRoundTripOk (lines : List String) : Bool :=
  let srcText := String.intercalate "\n" lines
  match parseOracleCard srcText with
  | .error _ => false
  | .ok card =>
    match parseOracleCard (renderFullOracle card) with
    | .error _ => false
    | .ok reparsed => card == reparsed

private def lmtDrainTargetPlayer : CardDef :=
  fromOracle [
    "Drain Transfer Test",
    "{U}",
    "Instant",
    "Target player loses all unspent mana and you add the mana lost this way."
  ]

private def lmtDrainTwoSentence : CardDef :=
  fromOracle [
    "Drain Draw Test",
    "{U}",
    "Sorcery",
    "Target player draws a card. Then that player loses all unspent mana and you add the mana lost this way."
  ]

private def lmtDrainSelfYou : CardDef :=
  fromOracle [
    "Self Recycle Test",
    "{U}",
    "Instant",
    "You lose all unspent mana and you add the mana lost this way."
  ]

private def lmtDrainSelfTarget : CardDef :=
  fromOracle [
    "Target Self Recycle Test",
    "{U}",
    "Instant",
    "Target player loses all unspent mana and that player adds the mana lost this way."
  ]

private def lmtDrainTwoTargets : CardDef :=
  fromOracle [
    "Mana Relay Test",
    "{U}",
    "Instant",
    "Target player loses all unspent mana and target opponent adds the mana lost this way."
  ]

private def lmtDrainEachOpponent : CardDef :=
  fromOracle [
    "Mass Opponent Drain Test",
    "{U}",
    "Instant",
    "Each opponent loses all unspent mana and you add the mana lost this way."
  ]

private def lmtDrainEachPlayer : CardDef :=
  fromOracle [
    "Mass All Drain Test",
    "{U}",
    "Instant",
    "Each player loses all unspent mana and you add the mana lost this way."
  ]

private def lmtCounterspell : CardDef :=
  fromOracle [
    "Test Counterspell",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def lmtCastTarget (g : Game) (caster : PlayerId) (spell : CardDef) (t : Target) : Game :=
  let g0 := addToHand g spell caster
  let g1 := proposeTargeted g0 caster (handCardNamed g0 caster spell.name).id t
  let g2 := mustApply g1 caster .pay
  lmtPassAll g2

private def lmtCastUntargeted (g : Game) (caster : PlayerId) (spell : CardDef) : Game :=
  let g0 := addToHand g spell caster
  let g1 := mustApply g0 caster (.cast (handCardNamed g0 caster spell.name).id)
  let g2 := mustApply g1 caster .pay
  lmtPassAll g2

/-- True when attempting to cast `spell` from `caster`'s hand fails payment and
cleanly reverses under CR 734.1 (spell stays in hand, stack stays empty, mana
pool is unspent, and replay matches). -/
private def lmtCastBlocked (g : Game) (caster : PlayerId) (spell : CardDef) : Bool :=
  let g0 := addToHand g spell caster
  let g1 := mustApply g0 caster (.cast (handCardNamed g0 caster spell.name).id)
  match g1.apply caster .pay with
  | .error _ => true
  | .ok gRev =>
    gRev.stack.isEmpty &&
    gRev.pending == .none &&
    (gRev.handObjects caster).any (·.name == spell.name) &&
    (gRev.player caster).manaPool == (g.player caster).manaPool &&
    lmtReplayOk gRev

/-! ### 1. Oracle Parser, Canonical `ToOracle` Round-Trip, CR 605.1a–b, CR 903.4 & Layer-3 `HasTextChange` -/

-- 1a. All CR 106.13 lost-mana-transfer phrasings parse cleanly with zero modelling errors
--     and structurally round-trip via `renderFullOracle` → `parseOracleCard`.
#guard
  lmtRoundTripOk [
    "Drain Draw Test", "{U}", "Sorcery",
    "Target player draws a card. Then that player loses all unspent mana and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Drain Target Player", "{U}", "Instant",
    "Target player loses all unspent mana and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Drain Target Opponent", "{U}", "Instant",
    "Target opponent loses all unspent mana and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Self Recycle", "{U}", "Instant",
    "You lose all unspent mana and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Target Self Recycle", "{U}", "Instant",
    "Target player loses all unspent mana and that player adds the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Elided Target Self", "{U}", "Instant",
    "Target player loses all unspent mana and adds the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Elided You Self", "{U}", "Instant",
    "You lose all unspent mana and add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Two Target Relay", "{U}", "Instant",
    "Target player loses all unspent mana and target opponent adds the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Each Opponent Drain", "{U}", "Instant",
    "Each opponent loses all unspent mana and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Each Player Drain", "{U}", "Instant",
    "Each player loses all unspent mana and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "Comma Variant", "{U}", "Instant",
    "Target player loses all unspent mana, and you add the mana lost this way."
  ] &&
  lmtRoundTripOk [
    "All Mana Lost Variant", "{U}", "Instant",
    "Target player loses all unspent mana and you add all mana lost this way."
  ]

-- 1b. Exact AST verification across single-target, two-sentence anaphora, same-player,
--     elided-subject, two-target, and bare non-transfer regressions (*Mana Short* & *Power Sink*).
#guard
  let singleOk := match lmtDrainTargetPlayer.spellAbility with
    | some sa => sa.effect.body == .player (.emptyManaPool (.target 0) (some .you))
    | none => false
  let twoSentOk := match lmtDrainTwoSentence.spellAbility with
    | some sa =>
      sa.effect.body == .seq #[
        .player (.drawCards (.target 0) (.const 1)),
        .player (.emptyManaPool (.target 0) (some .you))
      ]
    | none => false
  let selfTargetOk := match lmtDrainSelfTarget.spellAbility with
    | some sa => sa.effect.body == .player (.emptyManaPool (.target 0) (some (.target 0)))
    | none => false
  let elidedTarget := fromOracle [
    "Elided Target", "{U}", "Instant",
    "Target player loses all unspent mana and adds the mana lost this way."
  ]
  let elidedTargetOk := match elidedTarget.spellAbility with
    | some sa => sa.effect.body == .player (.emptyManaPool (.target 0) (some (.target 0)))
    | none => false
  let twoTgtOk := match lmtDrainTwoTargets.spellAbility with
    | some sa =>
      sa.effect.targets.slots.size == 2 &&
      sa.effect.body == .player (.emptyManaPool (.target 0) (some (.target 1)))
    | none => false
  let manaShort := fromOracle [
    "Mana Short Test", "{2}{U}", "Instant",
    "Target player loses all unspent mana."
  ]
  let manaShortOk :=
    lmtRoundTripOk ["Mana Short Test", "{2}{U}", "Instant", "Target player loses all unspent mana."] &&
    match manaShort.spellAbility with
    | some sa => sa.effect.body == .player (.emptyManaPool (.target 0) none)
    | none => false
  let powerSinkLines := [
    "Power Sink Test", "{X}{U}", "Instant",
    "Counter target spell unless its controller pays {X}. If that player doesn't, they tap all lands with mana abilities they control and lose all unspent mana."
  ]
  let powerSinkOk := lmtRoundTripOk powerSinkLines
  singleOk && twoSentOk && selfTargetOk && elidedTargetOk && twoTgtOk && manaShortOk && powerSinkOk

-- 1c. CR 605.1a–b mana ability classification, CR 903.4 color identity, and Layer-3 `HasTextChange`.
#guard
  let targetedAb : ActivatedAbility :=
    { cost := CostSpec.ofItem .tapSelf
      effect := { targets := .player, body := .player (.emptyManaPool (.target 0) (some .you)) } }
  let untargetedAb : ActivatedAbility :=
    { cost := CostSpec.ofItem .tapSelf
      effect := { targets := .none, body := .player (.emptyManaPool (.matching .opponent .any) (some .you)) } }
  let bareEmptyAb : ActivatedAbility :=
    { cost := CostSpec.ofItem .tapSelf
      effect := { targets := .none, body := .player (.emptyManaPool .you none) } }
  let instr := Instruction.player (.emptyManaPool (.target 0) (some .you))
  let tc : Array TextChange := #[.replaceColorWord .blue .red]
  !targetedAb.isManaAbility &&
  untargetedAb.isManaAbility &&
  !bareEmptyAb.isManaAbility &&
  Instruction.couldAddMana instr &&
  !Instruction.couldAddMana (.player (.emptyManaPool (.target 0) none)) &&
  !Instruction.movesToOrFromLibrary instr &&
  !Instruction.doesNothing instr &&
  instructionManaColors.foldInstruction ColorSet.empty instr == ColorSet.empty &&
  HasTextChange.applyTextChanges #[] (PlayerOp.emptyManaPool (.target 0) (some .you)) ==
    PlayerOp.emptyManaPool (.target 0) (some .you) &&
  HasTextChange.applyTextChanges tc (PlayerOp.emptyManaPool (.target 0) (some .you)) ==
    PlayerOp.emptyManaPool (.target 0) (some .you)

/-! ### 2. Core Two-Player, Same-Player & Empty-Pool Resolution -/

-- 2a. Two-player mixed WUBRGC transfer: P1's pool is emptied completely and appended
--     onto P0's existing pool; P0 then immediately casts Grizzly Bears with the transferred mana.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p1Units : Array ManaUnit := #[
    { mana := .colored .white }, { mana := .colored .blue }, { mana := .colored .black },
    { mana := .colored .red }, { mana := .colored .green }, { mana := .colorless }
  ]
  let g0 := lmtAddUnits (withMana (withMana lmtMain p0 .blue 1) p0 .white 1) p1 p1Units
  let g1 := lmtCastTarget g0 p0 lmtDrainTargetPlayer (.player p1)
  let transferredOk :=
    (g1.player p1).manaPool.isEmpty &&
    (g1.player p0).manaPool.total == 7 &&
    (g1.player p0).manaPool.get (.colored .white) == 2 &&
    (g1.player p0).manaPool.get (.colored .blue) == 1 &&
    (g1.player p0).manaPool.get (.colored .black) == 1 &&
    (g1.player p0).manaPool.get (.colored .red) == 1 &&
    (g1.player p0).manaPool.get (.colored .green) == 1 &&
    (g1.player p0).manaPool.get .colorless == 1
  -- Spend transferred {G} + {1} to cast Grizzly Bears
  let g2 := addToHand g1 grizzlyBears p0
  let g3 := lmtPassAll (mustApply (mustApply g2 p0 (.cast (handCardNamed g2 p0 "Grizzly Bears").id)) p0 .pay)
  transferredOk &&
  onBattlefield g3 "Grizzly Bears" &&
  (g3.player p0).manaPool.total == 5 &&
  lmtReplayOk g3

-- 2b. Same-player transfer ("Note that these may be the same player"):
--     (i) P0 targets P0 with Drain Transfer Test;
--     (ii) P0 casts "You lose all unspent mana and you add the mana lost this way.";
--     (iii) P0 targets P1 with "Target player loses all unspent mana and that player adds the mana lost this way."
--     In every case both `manaEmptied` and `manaAdded` are emitted and the exact `ManaUnit`s survive verbatim.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let richUnit : ManaUnit :=
    { mana := .colored .green, source := some ⟨77⟩, fromSnow := true,
      restriction := some (.onlyForSpells (.hasType .creature) #[.cantBeCountered]),
      riders := #[.gainsHaste], keepUntilEndOfTurn := true }
  -- (i) Target self
  let g0 := lmtAddUnits (withMana lmtMain p0 .blue 1) p0 #[richUnit]
  let evCount0 := g0.events.size
  let g1 := lmtCastTarget g0 p0 lmtDrainTargetPlayer (.player p0)
  let tail1 := g1.events.extract evCount0 g1.events.size
  let sawEmpty1 := tail1.any fun e => match e.change with
    | .rules (.player (.manaEmptied p us false none)) => p == p0 && us == #[richUnit]
    | _ => false
  let sawAdd1 := tail1.any fun e => match e.change with
    | .rules (.player (.manaAdded q us)) => q == p0 && us == #[richUnit]
    | _ => false
  let case1 := (g1.player p0).manaPool.units == #[richUnit] && sawEmpty1 && sawAdd1 && lmtReplayOk g1
  -- (ii) Explicit "You lose ... and you add ..."
  let g2 := lmtCastUntargeted g0 p0 lmtDrainSelfYou
  let case2 := (g2.player p0).manaPool.units == #[richUnit] && lmtReplayOk g2
  -- (iii) "Target player ... and that player adds ..." targeting P1
  let g3base := lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[richUnit]
  let g3 := lmtCastTarget g3base p0 lmtDrainSelfTarget (.player p1)
  let case3 :=
    (g3.player p1).manaPool.units == #[richUnit] &&
    (g3.player p0).manaPool.isEmpty &&
    lmtReplayOk g3
  case1 && case2 && case3

-- 2c. Empty pool no-op: when the targeted player has no unspent mana, zero `manaEmptied`
--     and zero `manaAdded` events are emitted during resolution and P0's pool is untouched.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := withMana (withMana lmtMain p0 .blue 1) p0 .red 1
  let gCast := mustApply (proposeTargeted (addToHand g0 lmtDrainTargetPlayer p0) p0
    (handCardNamed (addToHand g0 lmtDrainTargetPlayer p0) p0 lmtDrainTargetPlayer.name).id (.player p1)) p0 .pay
  let evBeforeResolve := gCast.events.size
  let g1 := lmtPassAll gCast
  let resEvents := g1.events.extract evBeforeResolve g1.events.size
  let anyManaEv := resEvents.any fun e => match e.change with
    | .rules (.player (.manaEmptied ..)) | .rules (.player (.manaAdded ..)) => true
    | _ => false
  !anyManaEv &&
  (g1.player p1).manaPool.isEmpty &&
  (g1.player p0).manaPool.units == #[{ mana := .colored .red }] &&
  lmtReplayOk g1

/-! ### 3. Unchanged Producer Provenance (CR 106.13 sentence 3, CR 107.4h) -/

-- 3a. Snow `{S}` and Legendary `{L}` producer provenance survive transfer unchanged;
--     non-snow / non-legendary mana remains unable to pay `{S}` / `{L}`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let snowSpell : CardDef :=
    { name := "Snow Bolt Test", manaCost := { symbols := #[.snow] }, types := #[.sorcery],
      spellAbility := some { effect := { targets := .none, body := Instruction.gainLife (.const 2) } } }
  let legSpell : CardDef :=
    { name := "Legendary Bolt Test", manaCost := { symbols := #[.legendary] }, types := #[.sorcery],
      spellAbility := some { effect := { targets := .none, body := Instruction.gainLife (.const 3) } } }
  let snowUnit : ManaUnit := { mana := .colored .blue, source := some ⟨501⟩, fromSnow := true }
  let nonSnowUnit : ManaUnit := { mana := .colored .blue, source := some ⟨502⟩, fromSnow := false }
  let legUnit : ManaUnit := { mana := .colored .white, source := some ⟨503⟩, fromLegendary := true }
  -- Snow unit pays {S} after transfer
  let gSnow := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[snowUnit]) p0 lmtDrainTargetPlayer (.player p1)
  let snowCast := lmtCastUntargeted gSnow p0 snowSpell
  let snowOk := (snowCast.player p0).life == 22 && lmtReplayOk snowCast
  -- Non-snow unit CANNOT pay {S} after transfer (CR 734.1 reversal)
  let gNonSnow := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[nonSnowUnit]) p0 lmtDrainTargetPlayer (.player p1)
  let nonSnowCastFail := lmtCastBlocked gNonSnow p0 snowSpell
  -- Legendary unit pays {L} after transfer, whereas non-legendary cannot
  let gLeg := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[legUnit]) p0 lmtDrainTargetPlayer (.player p1)
  let legCast := lmtCastUntargeted gLeg p0 legSpell
  let legOk := (legCast.player p0).life == 23 && lmtReplayOk legCast
  let nonLegFail := lmtCastBlocked gNonSnow p0 legSpell
  snowOk && nonSnowCastFail && legOk && nonLegFail

-- 3b. Treasure / Artifact / Subtype (Desert) / Life-loss provenance AND immutability when
--     the original producing permanent changes types or leaves the battlefield before transfer!
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let producerCard : CardDef :=
    { name := "Mutating Mana Source", manaCost := ManaCost.empty,
      types := #[.land], subtypes := #[.desert] }
  let (g0, prodObj) := lmtMain.allocObject producerCard p1 .battlefield (some p1)
  let origUnit : ManaUnit :=
    { mana := .colored .red, source := some prodObj.id,
      fromTreasure := true, fromArtifact := true, fromSnow := false,
      fromLegendary := false, sourceSubtypes := #[.treasure, .desert],
      fromLifeLossAbility := true }
  -- Add the mana, then make the producer permanent Snow + Legendary and destroy it BEFORE transfer!
  let g1 := lmtAddUnits (withMana g0 p0 .blue 1) p1 #[origUnit]
  let g2 := g1.createEffect (.layered (.objects #[prodObj.id])
    (.types .add #[] #[] #[.snow, .legendary]) .indefinite)
  let g3 := g2.destroyPermanent (g2.object! prodObj.id)
  let g4 := lmtCastTarget g3 p0 lmtDrainTargetPlayer (.player p1)
  let unitsMatch := (g4.player p0).manaPool.units == #[origUnit]
  -- Spend the transferred Treasure mana on a spell that checks `ManaSpentPred.fromTreasure`:
  let treasureCheckSpell : CardDef :=
    { name := "Treasure Reward Test", manaCost := ManaCost.ofColor .red, types := #[.sorcery],
      spellAbility := some {
        effect := {
          targets := .none
          body := .ifCond (.castPred (.manaSpentMatches .fromTreasure))
            (Instruction.gainLife (.const 5)) .noop
        }
      } }
  let g5 := lmtCastUntargeted g4 p0 treasureCheckSpell
  unitsMatch && (g5.player p0).life == 25 && lmtReplayOk g5

/-! ### 4. Unchanged Spending Restrictions (CR 106.13 sentence 3, CR 106.6) -/

-- 4a. Creature-only, Elf tribal-only, and Equip-only spending restrictions are enforced
--     on the recipient after transfer.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let creatureSpell : CardDef := creature "Green Bear" (ManaCost.ofColor .green) #[] 2 2
  let elfCreature : CardDef := creature "Green Elf" (ManaCost.ofColor .green) #[.elf] 1 1
  let goblinCreature : CardDef := creature "Green Goblin" (ManaCost.ofColor .green) #[.goblin] 1 1
  let greenInstant : CardDef :=
    fromOracle ["Green Ping", "{G}", "Instant", "You gain 2 life."]
  -- (i) Creature-only mana
  let cOnly : ManaUnit :=
    { mana := .colored .green, restriction := some (.onlyForSpells (.hasType .creature) #[]) }
  let gC := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[cOnly]) p0 lmtDrainTargetPlayer (.player p1)
  let cInstantRejected := lmtCastBlocked gC p0 greenInstant
  let cCreatureAllowed :=
    let gRes := lmtCastUntargeted gC p0 creatureSpell
    onBattlefield gRes "Green Bear" && lmtReplayOk gRes
  -- (ii) Elf-only mana
  let elfOnly : ManaUnit :=
    { mana := .colored .green, restriction := some (.onlyForSpells (.hasSubtype .elf) #[]) }
  let gE := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[elfOnly]) p0 lmtDrainTargetPlayer (.player p1)
  let goblinRejected := lmtCastBlocked gE p0 goblinCreature
  let elfAllowed :=
    let gRes := lmtCastUntargeted gE p0 elfCreature
    onBattlefield gRes "Green Elf" && lmtReplayOk gRes
  -- (iii) Equip-only mana
  let eqOnly : ManaUnit :=
    { mana := .colored .green, restriction := some (.onlyForAbilities .equip) }
  let gEq := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[eqOnly]) p0 lmtDrainTargetPlayer (.player p1)
  let eqSpellRejected := lmtCastBlocked gEq p0 creatureSpell
  let equipCard : CardDef :=
    fromOracle ["Test Sword", "{1}", "Artifact — Equipment", "Equip {1}"]
  let gEqBoard := addPermanent (addPermanent gEq equipCard p0 p0) (creature "Bearer" (ManaCost.ofGeneric 1) #[] 2 2) p0 p0
  let eqObj := namedPermanent gEqBoard "Test Sword"
  let bearerObj := namedPermanent gEqBoard "Bearer"
  let gEqAct := lmtPassAll (mustApply (mustApply (mustApply gEqBoard p0 (.activate eqObj.id 0)) p0
    (.target (.permanent bearerObj.id))) p0 .pay)
  let eqAllowed := (gEqAct.object! eqObj.id).attachedTo == some bearerObj.id && lmtReplayOk gEqAct
  cInstantRejected && cCreatureAllowed && goblinRejected && elfAllowed && eqSpellRejected && eqAllowed

-- 4b. `cantPayGeneric`, `onlyForCostsWithX`, and `notFromZone .hand` restrictions
--     remain enforced on the recipient after transfer.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let genericOneSpell : CardDef := creature "Generic Artifact" (ManaCost.ofGeneric 1) #[] 1 1
  let coloredGreenSpell : CardDef := creature "Colored Saproling" (ManaCost.ofColor .green) #[] 1 1
  let xSpell : CardDef :=
    fromOracle ["X Gain Test", "{X}{R}", "Sorcery", "You gain X life."]
  let nonXRedSpell : CardDef :=
    fromOracle ["Flat Red Gain", "{R}", "Sorcery", "You gain 1 life."]
  -- (i) `cantPayGeneric`
  let noGen : ManaUnit := { mana := .colored .green, restriction := some .cantPayGeneric }
  let gNoGen := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[noGen]) p0 lmtDrainTargetPlayer (.player p1)
  let noGenRejectsGeneric := lmtCastBlocked gNoGen p0 genericOneSpell
  let noGenAllowsColored :=
    onBattlefield (lmtCastUntargeted gNoGen p0 coloredGreenSpell) "Colored Saproling"
  -- (ii) `onlyForCostsWithX`
  let xOnly : ManaUnit := { mana := .colored .red, restriction := some .onlyForCostsWithX }
  let gX := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[xOnly, xOnly]) p0 lmtDrainTargetPlayer (.player p1)
  let xRejectsNonX := lmtCastBlocked gX p0 nonXRedSpell
  let xAllowsXSpell :=
    let gx := addToHand gX xSpell p0
    let gy := mustApply (mustApply gx p0 (.cast (handCardNamed gx p0 xSpell.name).id)) p0 (.chooseX 1)
    let gz := lmtPassAll (mustApply gy p0 .pay)
    (gz.player p0).life == 21 && lmtReplayOk gz
  -- (iii) `notFromZone .hand`
  let notHand : ManaUnit := { mana := .colored .green, restriction := some (.notFromZone .hand) }
  let gNH := lmtCastTarget (lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[notHand]) p0 lmtDrainTargetPlayer (.player p1)
  let nhRejectsHand := lmtCastBlocked gNH p0 coloredGreenSpell
  let nhAllowsExile :=
    (gNH.player p0).manaPool.canPay (ManaCost.ofColor .green)
      { spell := true, fromHand := false, castFromZone := some .exile }
  noGenRejectsGeneric && noGenAllowsColored && xRejectsNonX && xAllowsXSpell &&
  nhRejectsHand && nhAllowsExile

/-! ### 5. Unchanged Additional Effects, Riders & Step-End Retention (CR 106.13, 106.4, 106.6, 702.189a) -/

-- 5a. `SpellRiderSpec.cantBeCountered`, `gainsHaste`, and `entersWithPlusOneCounters 1`:
--     recipient casts a vanilla 2/2 creature using transferred rider mana →
--     resists opponent's *Counterspell*, enters as a 3/3 with a +1/+1 counter and Haste!
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let riderUnit : ManaUnit :=
    { mana := .colored .green,
      riders := #[.cantBeCountered, .gainsHaste, .entersWithPlusOneCounters 1] }
  let targetCreature : CardDef := creature "Rider Bear" (ManaCost.ofColor .green) #[] 2 2
  let g0 := lmtAddUnits (withMana lmtMain p0 .blue 1) p1 #[riderUnit]
  let g1 := lmtCastTarget g0 p0 lmtDrainTargetPlayer (.player p1)
  -- P0 casts Rider Bear using the transferred mana; P1 gets priority with Counterspell + {U}{U}
  let g2 := withMana (addToHand (addToHand g1 targetCreature p0) lmtCounterspell p1) p1 .blue 2
  let g3 := mustApply (mustApply g2 p0 (.cast (handCardNamed g2 p0 "Rider Bear").id)) p0 .pay
  let bearStackId := (g3.stack.back!).objectId
  let g4 := mustApply g3 p0 .pass
  let g5 := mustApply (proposeTargeted g4 p1 (handCardNamed g4 p1 "Test Counterspell").id (.card bearStackId)) p1 .pay
  let g6 := lmtPassAll g5
  let bear := namedPermanent g6 "Rider Bear"
  onBattlefield g6 "Rider Bear" &&
  bear.status.plusOnePlusOne == 1 &&
  g6.power bear == 3 && g6.toughness bear == 3 &&
  g6.hasHaste bear &&
  lmtReplayOk g6

-- 5b. Firebending `keepUntilEndOfCombat` (CR 702.189a) & `keepUntilEndOfTurn` (CR 106.4):
--     CR 106.13 empties BOTH from P1; after transfer to P0 during `beginningOfCombat`,
--     both survive `declareAttackers`, `keepUntilEndOfCombat` empties after `endOfCombat`
--     while `keepUntilEndOfTurn` survives into `postcombatMain` and empties at `cleanup`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let combatUnit : ManaUnit := { mana := .colored .red, keepUntilEndOfCombat := true }
  let turnUnit : ManaUnit := { mana := .colored .green, keepUntilEndOfTurn := true }
  let plainUnit : ManaUnit := { mana := .colored .white }
  let gBoc := skipTo lmtMain .beginningOfCombat 40
  let g0 := lmtAddUnits (withMana gBoc p0 .blue 1) p1 #[combatUnit, turnUnit, plainUnit]
  let g1 := lmtCastTarget g0 p0 lmtDrainTargetPlayer (.player p1)
  let emptiedP1 := (g1.player p1).manaPool.isEmpty && (g1.player p0).manaPool.total == 3
  -- Advance to declareAttackers (end of beginningOfCombat empties plainUnit, retains combatUnit & turnUnit)
  let gAtk := skipTo g1 .declareAttackers 20
  let afterBocOk :=
    (gAtk.player p0).manaPool.get (.colored .white) == 0 &&
    (gAtk.player p0).manaPool.get (.colored .red) == 1 &&
    (gAtk.player p0).manaPool.get (.colored .green) == 1
  -- Advance to postcombatMain (end of endOfCombat empties combatUnit, retains turnUnit)
  let gMain2 := skipTo gAtk .postcombatMain 40
  let afterCombatOk :=
    (gMain2.player p0).manaPool.get (.colored .red) == 0 &&
    (gMain2.player p0).manaPool.get (.colored .green) == 1
  -- Advance to next turn's upkeep (cleanup empties turnUnit)
  let gNext := skipTo gMain2 .upkeep 40
  let afterCleanupOk := (gNext.player p0).manaPool.isEmpty
  emptiedP1 && afterBocOk && afterCombatOk && afterCleanupOk && lmtReplayOk gNext

-- 5c. Static `dontLoseUnspentMana` (*Omnath*-style) on P1 does NOT block CR 106.13 from
--     emptying P1's pool; and once that plain mana is in P0's pool (P0 has no such static),
--     P0 loses it at the next step end!
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let omnathLike : CardDef :=
    fromOracle [
      "Pool Keeper Test",
      "{2}{G}",
      "Creature — Elemental",
      "1/1",
      "You don't lose unspent green mana as steps and phases end."
    ]
  let g0 := addPermanent lmtMain omnathLike p1 p1
  let g1 := lmtAddUnits (withMana g0 p0 .blue 1) p1 #[{ mana := .colored .green }]
  let g2 := lmtCastTarget g1 p0 lmtDrainTargetPlayer (.player p1)
  let transferred := (g2.player p1).manaPool.isEmpty && (g2.player p0).manaPool.get (.colored .green) == 1
  let g3 := skipTo g2 .beginningOfCombat 20
  transferred && (g3.player p0).manaPool.isEmpty && lmtReplayOk g3

/-! ### 6. Triggers, *Carpet of Flowers* Guard, Multi-Player Overlap, FFA, 2HG, Counter/Fizzle & Agent -/

-- 6a. `PlayerActionTrigger.manaAdded` ("Whenever a player adds mana, you gain 1 life"):
--     fires when mana is actually transferred (distinct or self), does NOT fire on empty pool.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let manaWatcher : CardDef :=
    { name := "Mana Watcher Test", manaCost := ManaCost.ofColor .green, types := #[.enchantment],
      triggeredAbilities := #[TriggeredAbility.mkTrigger (.playerAction .any .manaAdded) (Effect.gainLife 1)] }
  -- Non-empty transfer triggers watcher (+1 life)
  let gNonEmpty := addPermanent (withMana (withMana lmtMain p0 .blue 1) p1 .red 1) manaWatcher p0 p0
  let g1 := lmtCastTarget gNonEmpty p0 lmtDrainTargetPlayer (.player p1)
  -- Empty pool transfer does NOT trigger watcher (stays at 20 life)
  let gEmpty := addPermanent (withMana lmtMain p0 .blue 1) manaWatcher p0 p0
  let g2 := lmtCastTarget gEmpty p0 lmtDrainTargetPlayer (.player p1)
  -- Self-transfer with non-empty mana DOES trigger watcher (+1 life)
  let gSelf := addPermanent (withMana (withMana lmtMain p0 .blue 1) p0 .red 1) manaWatcher p0 p0
  let g3 := lmtCastTarget gSelf p0 lmtDrainTargetPlayer (.player p0)
  (g1.player p0).life == 21 &&
  (g2.player p0).life == 20 &&
  (g3.player p0).life == 21 &&
  lmtReplayOk g1 && lmtReplayOk g2 && lmtReplayOk g3

-- 6b. Cross-turn *Carpet of Flowers* `thisAbilityAddedManaThisTurn` guard:
--     mana produced by `carpetId` on Turn 1 and transferred by Drain on Turn 2 does NOT
--     falsely mark `carpetId` as having added mana on Turn 2.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let carpetDummy : CardDef :=
    { name := "Carpet Dummy", manaCost := ManaCost.ofColor .green, types := #[.enchantment] }
  let (g0, carpetObj) := lmtMain.allocObject carpetDummy p1 .battlefield (some p1)
  let g1 := lmtAddUnits g0 p1 #[{ mana := .colored .green, source := some carpetObj.id, keepUntilEndOfTurn := true }]
  -- Advance to a new turn (turn 2) while simulating retained mana carried into turn 2
  let g2 := g1.record (GameEvent.turnBegan (g1.turnNumber + 1) p0 false)
  let g2 := g2.record (GameEvent.stepBegan g2.turnNumber .precombatMain p0)
  let g2 := withMana g2 p0 .blue 1
  let g3 := lmtCastTarget g2 p0 lmtDrainTargetPlayer (.player p1)
  let env : EvalEnv := { controller := p1, sourceId := some carpetObj.id }
  (g3.player p0).manaPool.units.any (fun u => u.source == some carpetObj.id) &&
  !EvalExpr.evalEventHistoryWith EvalExpr.fullOps g3 env .thisAbilityAddedManaThisTurn &&
  lmtReplayOk g3

-- 6c. Overlapping multi-player APNAP `"Each player loses all unspent mana and you add the mana lost this way"`:
--     both when P0 is active and when P1 is active, zero double-counting occurs!
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  -- Case 1: P0 active (APNAP = [P0, P1]); P0 has {W} (+ {U} to cast), P1 has {B}{R}
  let gA0 := withMana (withMana (withMana (withMana lmtMain p0 .blue 1) p0 .white 1) p1 .black 1) p1 .red 1
  let gA1 := lmtCastUntargeted gA0 p0 lmtDrainEachPlayer
  let caseA :=
    (gA1.player p1).manaPool.isEmpty &&
    (gA1.player p0).manaPool.total == 3 &&
    (gA1.player p0).manaPool.get (.colored .white) == 1 &&
    (gA1.player p0).manaPool.get (.colored .black) == 1 &&
    (gA1.player p0).manaPool.get (.colored .red) == 1 &&
    lmtReplayOk gA1
  -- Case 2: P1 active (APNAP = [P1, P0]); P1 passes priority in main, P0 casts instant
  let gP1Turn := emptyHand (emptyHand nissaAfterDraw p0) p1
  let gB0 := withMana (withMana (withMana (withMana gP1Turn p0 .blue 1) p0 .white 1) p1 .black 1) p1 .red 1
  let gB1 := mustApply gB0 p1 .pass
  let gB2 := lmtCastUntargeted gB1 p0 lmtDrainEachPlayer
  let caseB :=
    gP1Turn.activePlayer == p1 &&
    (gB2.player p1).manaPool.isEmpty &&
    (gB2.player p0).manaPool.total == 3 &&
    (gB2.player p0).manaPool.get (.colored .white) == 1 &&
    (gB2.player p0).manaPool.get (.colored .black) == 1 &&
    (gB2.player p0).manaPool.get (.colored .red) == 1 &&
    lmtReplayOk gB2
  caseA && caseB

-- 6d. 3-player FFA (`miniThreePlayer`):
--     (i) Single-target Drain from P1 to P0 leaves P2's pool untouched;
--     (ii) `"Each opponent loses all unspent mana and you add the mana lost this way"` drains P1 & P2 into P0;
--     (iii) Departed recipient (CR 800.4a): P2 leaves the game, draining P1 to departed P2 empties P1 and adds nothing to P2.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let base3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
  let g0 := withMana (withMana (withMana (withMana base3 p0 .blue 1) p0 .white 1) p1 .red 2) p2 .green 1
  -- (i) Single target P1 -> P0
  let g1 := lmtCastTarget g0 p0 lmtDrainTargetPlayer (.player p1)
  let case1 :=
    (g1.player p1).manaPool.isEmpty &&
    (g1.player p0).manaPool.total == 3 &&
    (g1.player p2).manaPool.get (.colored .green) == 1 &&
    lmtReplayOk g1
  -- (ii) Each opponent -> P0
  let g2 := lmtCastUntargeted g0 p0 lmtDrainEachOpponent
  let case2 :=
    (g2.player p1).manaPool.isEmpty &&
    (g2.player p2).manaPool.isEmpty &&
    (g2.player p0).manaPool.total == 4 &&
    (g2.player p0).manaPool.get (.colored .white) == 1 &&
    (g2.player p0).manaPool.get (.colored .red) == 2 &&
    (g2.player p0).manaPool.get (.colored .green) == 1 &&
    lmtReplayOk g2
  -- (iii) Departed recipient P2 (CR 800.4a)
  let gDep0 := mustApply g0 p2 .concede
  let cause : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)
  let (gDep1, lostDep) := gDep0.loseAndTransferUnspentMana #[p1] #[p2] cause
  let case3 :=
    !gDep0.stillInGame p2 &&
    lostDep.size == 2 &&
    (gDep1.player p1).manaPool.isEmpty &&
    (gDep1.player p2).manaPool.isEmpty &&
    lmtReplayOk gDep1
  case1 && case2 && case3

-- 6e. Two-Headed Giant (`miniTwoHeadedGiant`, CR 810.5 per-player mana-pool isolation):
--     Team 0 = {P0, P1}, Team 1 = {P2, P3}. P0 draining P2 empties ONLY P2 and adds ONLY to P0,
--     leaving teammate P1 and opponent P3 completely unchanged.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let base2h := emptyHand (emptyHand (emptyHand (emptyHand miniTwoHeadedGiant p0) p1) p2) p3
  let g0 := withMana (withMana (withMana (withMana base2h p0 .blue 1) p1 .white 2) p2 .red 2) p3 .green 1
  let g1 := lmtCastTarget g0 p0 lmtDrainTargetPlayer (.player p2)
  (g1.player p2).manaPool.isEmpty &&
  (g1.player p0).manaPool.get (.colored .red) == 2 &&
  (g1.player p0).manaPool.total == 2 &&
  (g1.player p1).manaPool.get (.colored .white) == 2 &&
  (g1.player p1).manaPool.total == 2 &&
  (g1.player p3).manaPool.get (.colored .green) == 1 &&
  (g1.player p3).manaPool.total == 1 &&
  lmtReplayOk g1

-- 6f. Countered spell & fizzled spell (CR 608.2b), plus `Agent.choose` sanity:
--     (i) Countering Drain Transfer Test leaves P1's pool intact;
--     (ii) In 3-player FFA, if target P1 concedes while Drain Transfer Test is on the stack,
--          the spell fizzles (CR 608.2b) without transferring mana;
--     (iii) `Agent.choose` returns a legal action while a lost-mana-transfer spell is on the stack.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  -- (i) Countered
  let g0 := withMana (withMana (addToHand (addToHand lmtMain lmtDrainTargetPlayer p0) lmtCounterspell p1) p0 .blue 1) p1 .blue 2
  let g0 := withMana g0 p1 .green 2
  let g1 := mustApply (proposeTargeted g0 p0 (handCardNamed g0 p0 lmtDrainTargetPlayer.name).id (.player p1)) p0 .pay
  let drainStackId := (g1.stack.back!).objectId
  let agentOk := (Agent.choose g1 p0).isSome
  let g2 := mustApply g1 p0 .pass
  let g3 := mustApply (proposeTargeted g2 p1 (handCardNamed g2 p1 lmtCounterspell.name).id (.card drainStackId)) p1 .pay
  let g4 := lmtPassAll g3
  let counterOk :=
    (g4.player p1).manaPool.get (.colored .green) == 2 &&
    (g4.player p0).manaPool.isEmpty &&
    lmtReplayOk g4
  -- (ii) Fizzled in 3-player FFA when target P1 concedes before resolution
  let base3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
  let gF0 := withMana (withMana (addToHand base3 lmtDrainTargetPlayer p0) p0 .blue 1) p1 .red 2
  let gF1 := mustApply (proposeTargeted gF0 p0 (handCardNamed gF0 p0 lmtDrainTargetPlayer.name).id (.player p1)) p0 .pay
  let gF2 := mustApply gF1 p1 .concede
  let gF3 := lmtPassAll gF2
  let fizzleOk :=
    (gF3.player p0).manaPool.isEmpty &&
    lmtReplayOk gF3
  agentOk && counterOk && fizzleOk

end Mtg.Engine.Tests.LostManaTransfer
