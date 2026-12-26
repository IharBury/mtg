import Mtg.Engine.Game.Layers.EvalExprCore

/-!
# Top-Level Pure Expression & Static-Scope Evaluators (`Layers.EvalExpr`)

Parameterized convenience, cast-predicate, event-history, condition, duration,
library-position, and mana-spec evaluators plus Layer-5/6 `Game.evalStatic*Core`
and `Game.matchesStaticScopeCore` wrappers built over `Layers.EvalExprCore`.
-/

namespace Mtg.Engine
namespace EvalExpr

/-! ### Top-Level Parameterized Convenience, Condition, History, Duration & ManaSpec Evaluators -/

/-- First `ObjectView` matching `expr` under `ops`, if any. -/
def evalObjectViewWith? (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Option ObjectView :=
  (evalObjectsWith ops g env expr)[0]?

/-- First `ObjectId` matching `expr` under `ops`, if any. -/
def evalObjectIdWith? (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Option ObjectId :=
  (evalObjectViewWith? ops g env expr).bind ObjectView.id?

/-- Evaluate a `CastContextPred` against `boardState g env` under `ops` (CR 400.7d / 707.10). -/
def evalCastPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pred : CastContextPred) : Bool :=
  let st := boardState g env
  let evalObj (ref : ObjectRef) (f : ObjectId → Bool) : Bool :=
    (resolveRefIdsWith ops g env ref).any f
  match pred with
  | .wasKicked ref =>
    evalObj ref fun oid =>
      GameEvent.wasKicked st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.kicked
         | none => false)
  | .wasBargained ref =>
    evalObj ref fun oid =>
      GameEvent.wasBargained st.events oid ||
        (match st.proposedSpell with
         | some prop => (prop.spellId == oid || prop.original.id == oid) && prop.bargained
         | none => false)
  | .wasKickedWith cost ref =>
    evalObj ref fun oid =>
      GameEvent.wasKickedWith st.events oid cost ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.kickedCosts.contains cost
         | none => false)
  | .giftPromised ref =>
    evalObj ref fun oid =>
      GameEvent.giftPromised st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.giftTo.isSome
         | none => false)
  | .impendingPaid ref => evalObj ref (GameEvent.castForImpending st.events)
  | .teamworkPaid ref =>
    evalObj ref fun oid =>
      GameEvent.teamwork st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.teamworkPaid
         | none => false)
  | .sneakPaid ref thisTurn =>
    evalObj ref fun oid =>
      if thisTurn then GameEvent.sneakPaidOnTurn st.events oid st.turnNumber
      else (GameEvent.sneakAttackTarget? st.events oid).isSome
  | .beamMeUpPaid ref =>
    evalObj ref fun oid =>
      GameEvent.beamMeUpPaid st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.beamMeUpCreature.isSome
         | none => false)
  | .evokePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForEvoke st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .evoke
         | none => false)
  | .warpPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForWarp st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .warp
         | none => false)
  | .blitzPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForBlitz st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .blitz
         | none => false)
  | .dashPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForDash st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .dash
         | none => false)
  | .escapePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForEscape st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .escape
         | none => false)
  | .flashbackPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castWithFlashback st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.flashbackCostAnnounced
         | none => false)
  | .harmonizePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castWithHarmonize st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.harmonizeCostSpec?.isSome
         | none => false)
  | .freerunningPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForFreerunning st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .freerunning
         | none => false)
  | .surgePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForSurge st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .surge
         | none => false)
  | .controlledSubtypeWhenCast sub ref =>
    evalObj ref fun oid =>
      match st.findObject? oid with
      | some o => o.castTimeControlledSubtypes.contains sub
      | none =>
        match GameEvent.lastKnownBefore? st.events oid with
        | some eo => eo.castTimeControlledSubtypes.contains sub
        | none => false
  | .prowlPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForProwl st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .prowl
         | none => false)
  | .emergePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForEmerge st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .emerge
         | none => false)
  | .jumpStartPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castWithJumpStart st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.needsJumpStartDiscard
         | none => false)
  | .mayhemPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForMayhem st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .mayhem
         | none => false)
  | .webSlingingPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForWebSlinging st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && (prop.chosenAltCast == some .webSlinging || prop.webSlingingAnnounced)
         | none => false)
  | .offspringPaid ref =>
    evalObj ref fun oid =>
      GameEvent.timesOffspring st.events oid > 0 ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.timesOffspring > 0
         | none => false)
  | .wasForetold ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => GameEvent.wasCastForetold st.events oid (viewIsCopy st v)
      | none => false
  | .castFrom zk ref yourZone =>
    let owner? := if yourZone then some env.controller else none
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => objectCastFrom st.events oid zk (viewIsCopy st v) owner?
      | none => false
  | .castDuringYourMainPhase ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid =>
        if viewIsCopy st v then false
        else
          GameEvent.castDuringControllersMainPhase st.events oid false ||
            (match st.proposedSpell with
             | some prop =>
               prop.spellId == oid && (st.step == .precombatMain || st.step == .postcombatMain) &&
                 st.isOnActiveTeam prop.caster
             | none => false)
      | none => false
  | .selfAltCostPaid ref =>
    evalObj ref (GameEvent.wasSelfAltCostPaid st.events)
  | .manaSpentMatches mp ref =>
    evalObj ref fun oid =>
      let units := manaUnitsSpentOn st.events oid
      match mp with
      | .fromTreasure =>
        let sid := GameEvent.stackSpellIdOf st.events oid
        !GameEvent.isUncastStackCopy st.events sid && GameEvent.wasCast st.events oid &&
          GameEvent.treasureManaSpentOn st.events sid
      | .fromSource =>
        let sid? := (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId)
        match sid? with
        | some sid => units.any (·.source == some sid)
        | none => false
      | .ofColor c => units.any (·.mana == .colored c)
      | .amount op n => op.eval (Int.ofNat units.size) (Int.ofNat n)
      | .colorCount op n =>
        let cols := units.foldl (fun acc u =>
          match u.mana with
          | .colored c => pushUnique acc c
          | .colorless => acc) #[]
        op.eval (Int.ofNat cols.size) (Int.ofNat n)
      | .withRider r => units.any (·.hasRider r)
      | .byAnotherPlayer => (manaSpentByAnotherPlayer? st.events oid).isSome
      | .manaTypes reqs =>
        let sid := GameEvent.stackSpellIdOf st.events oid
        if GameEvent.isUncastStackCopy st.events sid || !GameEvent.wasCast st.events oid then false
        else
          let countIn (xs : Array ManaType) (mt : ManaType) : Nat :=
            xs.foldl (fun acc m => if m == mt then acc + 1 else acc) 0
          let avail := units.map (·.mana)
          #[ManaType.colored .white, .colored .blue, .colored .black,
            .colored .red, .colored .green, .colorless].all fun mt =>
            countIn avail mt ≥ countIn reqs mt
  | .hasXInManaCost ref =>
    (resolveRefViewsWith ops g env ref).any fun v => (viewManaCost st v).containsX
  | .additionalCostPaid ref =>
    evalObj ref fun oid =>
      GameEvent.additionalCostPaid st.events oid ||
        (match st.proposedSpell with
         | some prop =>
           (prop.spellId == oid || prop.original.id == oid) &&
             (prop.needsBehold.isSome || prop.needsBlight > 0 ||
              prop.needsCollectEvidence.isSome ||
              prop.needsChooseTypeBehold > 0 || prop.timesConspire > 0 ||
              prop.additionalGeneric > 0 ||
              prop.needsSacrificeOther || prop.needsDiscardCard ||
              prop.needsJumpStartDiscard ||
              !prop.additionalSacrificeIds.isEmpty || prop.kicked ||
              prop.giftTo.isSome || prop.teamworkPaid)
         | none => false)
  | .beheld sub ref =>
    evalObj ref fun oid =>
      GameEvent.beheldFor st.events oid sub ||
        (match st.proposedSpell with
         | some prop => (prop.spellId == oid || prop.original.id == oid) && prop.needsBehold == some sub
         | none => false)
  | .castByYouFromOtherThanHand ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => GameEvent.castByFromOtherThanHand st.events oid env.controller (viewIsCopy st v)
      | none => false
  | .cleaveBracketRemoved idx ref =>
    (resolveRefViewsWith ops g env ref).any fun
      | .live o =>
        o.status.removedCleaveBrackets.contains idx ||
          GameEvent.castWithCleave st.events o.id ||
          (match st.proposedSpell with
           | some prop => prop.spellId == o.id && prop.cleaved
           | none => false)
      | .lki eo => eo.id.any (GameEvent.castWithCleave st.events)

/-- Players matching `who` for historical turn-event checks, recognizing players
who later left the game when `who.pred == .any` (CR 800.4i / Ruling 226). -/
def evalHistPlayersWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (who : PlayerFilter) : Array PlayerId :=
  let st := boardState g env
  match who.pred with
  | .any =>
    st.players.filterMap fun pl =>
      let relOk :=
        match who.relation with
        | .you => pl.id == env.controller
        | .opponent => pl.id != env.controller && !st.areTeammates env.controller pl.id
        | .teammate => st.areTeammates env.controller pl.id
        | .yourTeam => pl.id == env.controller || st.areTeammates env.controller pl.id
        | .anyPlayer => true
      if relOk then some pl.id else none
  | _ => evalPlayerFilterWith ops g env who

/-- Evaluate an `EventPattern` for players `who` on a specific `targetTurn` using
per-turn event bounds. -/
def evalEventPatternOnTurnWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (targetTurn : Nat) (who : PlayerFilter) (pat : EventPattern) : Bool :=
  let st := boardState g env
  let pids := evalHistPlayersWith ops g env who
  if pids.isEmpty then false
  else
    let (lo, hi) := st.turnEventRange targetTurn
    let hi' := min hi st.events.size
    let anyPlayer := who == .any
    let matchesOwnerOrCtrl (p? : Option PlayerId) : Bool :=
      match p? with
      | some p => pids.contains p
      | none => anyPlayer
    let anyEventOnTurn (f : Nat → GameEvent → Bool) : Bool := Id.run do
      for h : i in [lo:hi'] do
        let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
        if e.turn == targetTurn && f i e then
          return true
      return false
    match pat with
    | .exerted pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.permanent (.exerted eo actor)) =>
          (anyPlayer || pids.contains actor) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
        | _ => false
    | .permanentDealtDamage pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.damage (.dealt pkts)) =>
          pkts.any fun pkt =>
            pkt.amount > 0 &&
              match pkt.recipient with
              | .permanent eo => evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
              | _ => false
        | _ => false
    | .permanentEnteredOrLeft pred =>
      anyEventOnTurn fun i e =>
        let eEnv : EvalEnv := { env with eventIdx? := some i }
        match e.change with
        | .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
          fromZ != .battlefield && !after.phasedOut &&
            evalObjectPredWith ops g eEnv (.lki after) pred
        | .rules (.zone (.created obj _)) =>
          obj.zone == .battlefield && !obj.phasedOut &&
            evalObjectPredWith ops g eEnv (.lki obj) pred
        | .rules (.zone (.moved before _ .battlefield toZ ..)) =>
          toZ != .battlefield && !before.phasedOut &&
            evalObjectPredWith ops g eEnv (.lki before) pred
        | _ => false
    | .permanentEntered pred minCount =>
      let count : Nat := Id.run do
        let mut n := 0
        for h : i in [lo:hi'] do
          let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
          if e.turn == targetTurn then
            let eEnv : EvalEnv := { env with eventIdx? := some i }
            match e.change with
            | .rules (.zone (.moved _ after fromZ .battlefield _ _ _ _)) =>
              if fromZ != .battlefield && !after.phasedOut &&
                  matchesOwnerOrCtrl after.controller &&
                  evalObjectPredWith ops g eEnv (.lki after) pred then
                n := n + 1
            | .rules (.zone (.created obj ctrl)) =>
              if obj.zone == .battlefield && !obj.phasedOut &&
                  pids.contains (obj.controller.getD ctrl) &&
                  evalObjectPredWith ops g eEnv (.lki obj) pred then
                n := n + 1
            | _ => pure ()
        return n
      count >= minCount
    | .permanentDied pred minCount =>
      let count : Nat := Id.run do
        let mut n := 0
        for h : i in [lo:hi'] do
          let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
          if e.turn == targetTurn then
            match e.change with
            -- CR 713.8: count 1 permanent leaving per melded permanent (`meldSplitSecondary := false`).
            | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
              if !before.phasedOut && matchesOwnerOrCtrl before.controller &&
                  evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred then
                n := n + 1
            | _ => pure ()
        return n
      count >= minCount
    | .permanentLeftBattlefield pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ .battlefield toZ _ _ _ _ false)) =>
          toZ != .battlefield && !before.phasedOut &&
            matchesOwnerOrCtrl before.controller &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | .rules (.zone (.ceasedToExist before)) =>
          before.zone == .battlefield && !before.phasedOut &&
            matchesOwnerOrCtrl before.controller &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .permanentReturnedToHand pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ .battlefield (.hand _) _ _ _ _ false)) =>
          !before.phasedOut && matchesOwnerOrCtrl before.controller &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .sacrificedPermanent pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ .battlefield _ .sacrifice actor _ _ false)) =>
          !before.phasedOut &&
            matchesOwnerOrCtrl (actor.orElse fun _ => before.controller) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .facedDilemma minCount =>
      let count : Nat :=
        GameEvent.foldTurnRange st.events targetTurn 0 (fun n e =>
          match e.change with
          | .rules (.player (.facedDilemma q)) => if pids.contains q then n + 1 else n
          | _ => n) lo hi
      count ≥ minCount
    | .attackedWith pred minCount thisCombatOnly =>
      let scanLo? : Option Nat :=
        if !thisCombatOnly then some lo
        else Id.run do
          let mut found : Option Nat := none
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == targetTurn then
              match e.change with
              | .rules (.turn (.phaseBegan .combat)) => found := some i
              | _ => pure ()
          return found
      match scanLo? with
      | none => false
      | some scanLo =>
        pids.any fun p => Id.run do
          let mut count : Nat := 0
          for h : i in [scanLo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == targetTurn then
              match e.change with
              | .rules (.combat (.attackersDeclared q decls)) =>
                if q == p then
                  for (eo, _) in decls do
                    if evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred then
                      count := count + 1
              | _ => pure ()
          return count ≥ minCount
    | .activatedExhaust =>
      anyEventOnTurn fun _ e =>
        match e.change with
        | .rules (.cast (.abilityActivated _ _ q (.nonMana _ _ _ _ _ true _))) => pids.contains q
        | .rules (.cast (.abilityActivated _ _ q (.mana _ _ true _))) => pids.contains q
        | _ => false
    | .castSpell pred notFromZ? warpedOnly fromZone? =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.cast (.spellCast eo q fromZone)) =>
          pids.contains q &&
            notFromZ?.all (fun z => fromZone.kind != z) &&
            fromZone?.all (fun z => fromZone.kind == z) &&
            (!warpedOnly || eo.id.any (GameEvent.castForWarp st.events)) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
        | _ => false
    | .committedCrime =>
      anyEventOnTurn fun _ e =>
        match e.change with
        | .rules (.player (.committedCrime q)) => pids.contains q
        | _ => false
    | .searchedLibrary =>
      anyEventOnTurn fun _ e =>
        match e.change with
        | .rules (.player (.searched q libOwner _)) => pids.contains q && libOwner == q
        | _ => false
    | .castOrCopySpell pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.cast (.spellCast eo q _)) =>
          pids.contains q && evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
        | .rules (.stackObject (.copied _ copy ctrl)) =>
          pids.contains ctrl && !copy.types.isEmpty &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki copy) pred
        | _ => false
    | .playedLand pred notFromZ? =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved _ after fromZone .battlefield .playLand actor? _ _)) =>
          matchesOwnerOrCtrl (actor?.orElse fun _ => after.controller) &&
            notFromZ?.all (fun z => fromZone.kind != z) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki after) pred
        | _ => false
    | .drewCard minCount =>
      pids.any fun p => GameEvent.draws st.events targetTurn p lo hi ≥ minCount
    | .discardedCard pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ (.hand q) toZ .discard _ _ _)) =>
          pids.contains q && toZ != .hand q &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .milledCard minCount =>
      pids.any fun p => GameEvent.milled st.events targetTurn p lo hi ≥ minCount
    | .gainedLife minAmount =>
      pids.any fun p => GameEvent.lifeGained st.events targetTurn p lo hi ≥ minAmount
    | .lostLife minAmount =>
      pids.any fun p => GameEvent.lifeLost st.events targetTurn p lo hi ≥ minAmount
    | .dealtDamage combatOnly noncombatOnly minAmount sourcePred? _ =>
      let need := max 1 minAmount
      pids.any fun p =>
        let (dmgSum, lifeDmgSum) : Nat × Nat := Id.run do
          let mut dSum : Nat := 0
          let mut lSum : Nat := 0
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == targetTurn then
              match e.change with
              | .rules (.damage (.dealt pkts)) =>
                for pkt in pkts do
                  if pkt.amount > 0 && (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat) then
                    let recOk := match pkt.recipient with | .player q => q == p | _ => false
                    if recOk then
                      let srcOk := match sourcePred? with
                        | none => true
                        | some sp => evalObjectPredWith ops g { env with eventIdx? := some i } (.lki pkt.source) sp
                      if srcOk then dSum := dSum + pkt.amount
              | .rules (.life (.lost q amt true isCombat)) =>
                if sourcePred?.isNone && amt > 0 && q == p && (!combatOnly || isCombat) && (!noncombatOnly || !isCombat) then
                  lSum := lSum + amt
              | _ => pure ()
          return (dSum, lSum)
        (if dmgSum > 0 then dmgSum else lifeDmgSum) >= need
    | .activatedLoyalty =>
      pids.any fun p => GameEvent.activatedLoyalty st.events targetTurn p lo hi
    | .beheld sub =>
      GameEvent.anyTurnRange st.events targetTurn (fun e =>
        match e.change with
        | .rules (.player (.beheld q s)) => pids.contains q && s == sub
        | _ => false) lo hi
    | .proliferated =>
      GameEvent.anyTurnRange st.events targetTurn (fun e =>
        match e.change with
        | .rules (.player (.proliferated q _ _)) => pids.contains q
        | _ => false) lo hi
    | .cardExiled pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before after fromZ .exile ..)) =>
          fromZ != .exile && !before.token && !(fromZ != .battlefield && before.isCopy) &&
            !after.token && !after.isCopy &&
            (anyPlayer || pids.contains after.owner) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki after) pred
        | _ => false
    | .cardLeftGraveyard pred minCount =>
      let need := max 1 minCount
      if need <= 1 then
        anyEventOnTurn fun i e =>
          match e.change with
          | .rules (.zone (.moved before _ (.graveyard gyOwner) toZ ..)) =>
            toZ != .graveyard gyOwner && !before.token && !before.isCopy &&
              (anyPlayer || pids.contains gyOwner) &&
              evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
          | _ => false
      else
        let hi' := min hi st.events.size
        let cnt : Nat := Id.run do
          let mut n := 0
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == targetTurn then
              match e.change with
              | .rules (.zone (.moved before _ (.graveyard gyOwner) toZ ..)) =>
                if toZ != .graveyard gyOwner && !before.token && !before.isCopy &&
                    (anyPlayer || pids.contains gyOwner) &&
                    evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred then
                  n := n + 1
              | _ => pure ()
          return n
        cnt >= need
    | .putCounter pred kind? =>
      anyEventOnTurn fun i e =>
        e.countersPutInEvent.any fun (obj, k, n, actor) =>
          n > 0 && kind?.all (· == k) && (anyPlayer || matchesOwnerOrCtrl actor) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki obj) pred
    | .bent kind =>
      anyEventOnTurn fun _ e =>
        match e.change with
        | .rules (.player (.bent q k)) =>
          k == kind && (anyPlayer || pids.contains q)
        | _ => false
    | .turnedFaceUp pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.permanent (.turnedFaceUp eo _)) =>
          (anyPlayer || matchesOwnerOrCtrl ((e.cause?.bind EventCause.actor?).orElse fun _ => eo.controller)) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
        | _ => false
    | .descended minCount =>
      let need := max 1 minCount
      pids.any fun p => GameEvent.timesDescended st.events targetTurn p lo hi ≥ need

/-- Evaluate an `EventHistoryPred` against `st.events` (`boardState g env`) under `ops`. -/
def evalEventHistoryWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (hp : EventHistoryPred) : Bool :=
  let st := boardState g env
  let turn := st.turnNumber
  let (lo, hi) := st.turnEventRange turn
  match hp with
  | .scriedThisTurn who =>
    (evalHistPlayersWith ops g env who).any fun p => GameEvent.scried st.events turn p lo hi
  | .surveilledThisTurn who =>
    (evalHistPlayersWith ops g env who).any fun p => GameEvent.surveilled st.events turn p lo hi
  | .eventOccurredThisTurn who pat =>
    evalEventPatternOnTurnWith ops g env turn who pat
  | .eventOccurredLastTurn who pat =>
    if turn > 1 then evalEventPatternOnTurnWith ops g env (turn - 1) who pat
    else false
  | .nthResolutionThisTurn n =>
    let ab? := st.resolvingAbility.bind fun id =>
      (st.findObject? id).bind fun abObj =>
        if abObj.sourceId == env.sourceId then abObj.triggeredAbility else none
    GameEvent.resolutions st.events turn env.controller env.sourceId ab? lo hi == n
  | .optionalOnceUnusedThisTurn =>
    match env.sourceId with
    | none => true
    | some sid => !st.optionalOnceUsedThisTurn sid
  | .thisAbilityAddedManaThisTurn =>
    match env.sourceId with
    | none => false
    | some sid =>
      GameEvent.foldTurnRange st.events turn false (fun acc e =>
        if acc then true
        else
          match e with
          | .rules _ (.player (.manaAdded _ units)) cause _ =>
            cause != .gameRule .abilityActivated &&
              (match cause.oneShotSourceId? with
               | some csrc => csrc == sid
               | none => true) &&
              units.any (fun u => u.source == some sid)
          | _ => false) lo hi
  | .thisAbilityActivatedAtLeastThisTurn n =>
    let (sid?, idx?) : Option ObjectId × Option Nat :=
      match st.resolvingAbility with
      | some aid =>
        match st.events.findSomeRev? (fun e =>
          match e.change with
          | .rules (.cast (.abilityActivated actId src _ kind)) =>
            if actId == aid then some (src.id, kind.abilityIdx?) else none
          | _ => none) with
        | some pair => pair
        | none => (env.sourceId, none)
      | none => (env.sourceId, none)
    match sid?, idx? with
    | some sid, some idx => st.abilityActivationsThisTurn sid idx ≥ n
    | some sid, none =>
      let cnt := GameEvent.foldTurnRange st.events turn 0 (fun acc e =>
        match e.change with
        | .rules (.cast (.abilityActivated _ src _ _)) =>
          if src.id == some sid then acc + 1 else acc
        | _ => acc) lo hi
      cnt ≥ n
    | none, _ => false
  | .playerAttackedYouLastTurn =>
    st.players.any fun pl =>
      st.playerAttackedTargetDuringLastTurn pl.id env.controller
  | .noSpellsCastLastTurn =>
    if turn ≤ 1 then false
    else
      let prev := turn - 1
      let (pLo, pHi) := st.turnEventRange prev
      !st.players.any (fun pl => GameEvent.spellsCast st.events prev pl.id pLo pHi > 0)
  | .anyPlayerCastMinSpellsLastTurn minCount =>
    if turn ≤ 1 then false
    else
      let prev := turn - 1
      let (pLo, pHi) := st.turnEventRange prev
      st.players.any (fun pl => GameEvent.spellsCast st.events prev pl.id pLo pHi ≥ minCount)
  | .wasMonarchAtTurnStart who =>
    let pids := evalHistPlayersWith ops g env who
    let monarchAtStart? : Option PlayerId := Id.run do
      let mut prev : Option PlayerId := none
      let mut sawBefore := false
      let limit := min lo st.events.size
      for h : i in [0:limit] do
        let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right lo st.events.size))
        if e.turn < turn then
          match e.change with
          | .rules (.player (.becameMonarch p _)) =>
            prev := some p
            sawBefore := true
          | .rules (.player (.leftGame p)) =>
            if prev == some p then prev := none
            sawBefore := true
          | _ => pure ()
      if sawBefore then return prev
      let hi' := min hi st.events.size
      let mut changedThisTurn := false
      for h : i in [lo:hi'] do
        let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
        if e.turn == turn then
          match e.change with
          | .rules (.player (.becameMonarch _ prevMon?)) =>
            return prevMon?
          | .rules (.player (.leftGame _)) =>
            changedThisTurn := true
          | _ => pure ()
      if changedThisTurn then return none
      return (st.players.find? (·.isMonarch)).map (·.id)
    match monarchAtStart? with
    | some m => pids.contains m
    | none => false
  | .planeswalkedToThisThisTurn who =>
    let pids := evalHistPlayersWith ops g env who
    match env.sourceId with
    | none => false
    | some sid =>
      GameEvent.anyTurnRange st.events turn (fun e =>
        match e.change with
        | .rules (.player (.planeswalked actor toPlane? _ extraTo)) =>
          pids.contains actor && (toPlane? == some sid || extraTo.contains sid)
        | _ => false) lo hi
  | .dealtCombatDamageSinceLastTurn who =>
    let pids := evalHistPlayersWith ops g env who
    pids.any fun p => Id.run do
      let mut lastTurnOfP : Nat :=
        if (p == st.startingPlayer || st.areTeammates p st.startingPlayer) && turn > 1 then 1 else 0
      for e in st.events do
        if e.turn < turn then
          if let .rules (.turn (.turnBegan q _)) := e.change then
            if q == p || st.areTeammates q p then
              lastTurnOfP := max lastTurnOfP e.turn
      for e in st.events do
        if e.turn > lastTurnOfP then
          if let .rules (.damage (.dealt pkts)) := e.change then
            if pkts.any (fun pkt => pkt.combat && pkt.amount > 0 && pkt.recipient == .player p) then
              return true
      return false

/-- Evaluate a pure `Condition` over `(g, env)` under `ops` (CR 603.4 / 608.2 / 611). -/
def evalConditionWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (cond : Condition) : Bool :=
  let st := boardState g env
  match cond with
  | .cmp op a b => op.eval (evalValueWith ops g env a) (evalValueWith ops g env b)
  | .exists objs => !(evalObjectsWith ops g env objs).isEmpty
  | .forAll objs pred =>
    let views := evalObjectsWith ops g env objs
    if views.isEmpty then true
    else
      let hoist :=
        if views.size >= 2 && predHasHoistableRefs pred then buildHoistedPredCtx ops g env pred
        else {}
      views.all (fun v => evalObjectPredWith ops g env v pred hoist)
  | .allShare objs char =>
    let views := evalObjectsWith ops g env objs
    match views[0]? with
    | none => true
    | some v0 =>
      match char with
      | .color =>
        let c0 := viewColorsWith ops st v0
        (#[Color.white, .blue, .black, .red, .green]).any (fun c =>
          c0.contains c && views.all (fun v => (viewColorsWith ops st v).contains c))
      | .cardType => (viewTypes st v0).any (fun t => views.all (fun v => (viewTypes st v).contains t))
      | .permanentType => (viewTypes st v0).any (fun t => t.isPermanentType && views.all (fun v => (viewTypes st v).contains t))
      | .creatureType =>
        (viewSubtypes st v0).any (fun s => !s.isNoncreature && views.all (fun v => (viewSubtypes st v).contains s))
      | .landType =>
        (viewSubtypes st v0).any (fun s => s.kind == .land && views.all (fun v => (viewSubtypes st v).contains s))
      | .subtype => (viewSubtypes st v0).any (fun s => views.all (fun v => (viewSubtypes st v).contains s))
      | .name =>
        (viewNames st v0).any (fun nm => !nm.isEmpty && views.all (fun v => (viewNames st v).contains nm))
  | .playerPred who pred =>
    let ps := evalPlayerWith ops g env who
    !ps.isEmpty && ps.all (fun p => evalPlayerPredWith ops g env p pred)
  | .castPred cp => evalCastPredWith ops g env cp
  | .turnHistory hp => evalEventHistoryWith ops g env hp
  | .stepSucceeded v => (env.stepOutcome? v).map (·.succeeded) |>.getD false
  | .duringStep s => st.step == s
  | .afterStep s => st.step.orderIndex > s.orderIndex
  | .sameColorSet objs =>
    let views := evalObjectsWith ops g env objs
    match views[0]? with
    | none => true
    | some v0 =>
      let c0 := viewColorsWith ops st v0
      views.all (fun v => viewColorsWith ops st v == c0)
  | .sameCardTypeSet objs =>
    let views := evalObjectsWith ops g env objs
    if views.size < 2 then false
    else
      let typeSets := views.map fun v =>
        (viewTypes st v).foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
      let eqSet (a b : Array CardType) : Bool :=
        a.size == b.size && a.all (b.contains ·)
      Id.run do
        for i in [0 : typeSets.size] do
          for j in [i + 1 : typeSets.size] do
            if h1 : i < typeSets.size then
              if h2 : j < typeSets.size then
                if eqSet typeSets[i] typeSets[j] then return true
        return false
  | .matchesUncrossedDigit obj =>
    let digits : Array (Nat × Bool) :=
      match sourceViewWith? ops g env with
      | some (.live so) => so.status.chosenDigits
      | _ => #[]
    if digits.isEmpty then false
    else
      (evalObjectsWith ops g env obj).any fun v =>
        match viewStatWith? ops st v .manaValue with
        | some mv => digits.any fun (d, crossed) => !crossed && Int.ofNat d == mv
        | none => false
  | .beforeStep s =>
    if st.step.orderIndex ≥ s.orderIndex then false
    else if !s.isCombatPhase then true
    else
      -- CR 506.8d: "Cast this spell only before [a combat step]" (without
      -- "during combat") refers to that step of the *first* combat phase of
      -- the turn; an extra combat phase does not reopen the casting window.
      let (lo, hi) := st.turnEventRange st.turnNumber
      !GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.turn (.stepBegan bs _)) =>
          bs == s || (bs.isCombatPhase && bs.orderIndex ≥ s.orderIndex)
        | .rules (.turn (.phaseEnded .combat)) => true
        | _ => false) lo hi
  | .duringPhase ph => st.step.phase == ph
  | .isFirstCombatPhaseOfTurn =>
    if st.step.phase != .combat then false
    else
      let (lo, hi) := st.turnEventRange st.turnNumber
      !GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.turn (.phaseEnded .combat)) => true
        | _ => false) lo hi
  | .isFirstStepOfTurn step =>
    if st.step != step then false
    else
      let (lo, hi) := st.turnEventRange st.turnNumber
      !GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.turn (.stepEnded s)) => s == step
        | _ => false) lo hi
  | .beforeFirstCombatAttackers =>
    let beforeAtkStep :=
      match st.step with
      | .untap | .upkeep | .draw | .precombatMain | .beginningOfCombat => true
      | _ => false
    if !st.isOnActiveTeam env.controller || !beforeAtkStep then false
    else
      let (lo, hi) := st.turnEventRange st.turnNumber
      !GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.turn (.stepBegan .declareAttackers _))
        | .rules (.turn (.phaseEnded .combat))
        | .rules (.combat (.attackersDeclared _ _)) => true
        | _ => false) lo hi
  | .isYourTurn => st.isOnActiveTeam env.controller
  | .isNight => st.isNight
  | .sharesColorWithTriggerMana obj =>
    let producedColors : ColorSet :=
      match env.triggerSubjectId with
      | none => ColorSet.empty
      | some lid =>
        (st.events.findSomeRev? fun e =>
          match e.change with
          | .rules (.player (.manaAdded _ units)) =>
            let cols := units.foldl (fun acc u =>
              if u.source == some lid then
                match u.mana with
                | .colored c => acc.insert c
                | .colorless => acc
              else acc) ColorSet.empty
            if units.any (·.source == some lid) then some cols else none
          | _ => none).getD ColorSet.empty
    if producedColors.isColorless then false
    else
      (evalObjectsWith ops g env obj).any fun v =>
        let objCols := viewColorsWith ops st v
        Color.all.any fun c => objCols.contains c && producedColors.contains c
  | .isPrime v =>
    let n := evalValueWith ops g env v
    if n < 2 then false
    else
      let k := n.toNat
      Id.run do
        let mut d := 2
        while d * d ≤ k do
          if k % d == 0 then return false
          d := d + 1
        return true
  | .all cs => cs.attach.all (fun ⟨c, _⟩ => evalConditionWith ops g env c)
  | .any cs => cs.attach.any (fun ⟨c, _⟩ => evalConditionWith ops g env c)
  | .not c => !evalConditionWith ops g env c
termination_by sizeOf cond

/-- Evaluate a symbolic `DurationExpr` into a concrete `EffectDuration` (CR 611.2a–b). -/
def evalDurationWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (dur : DurationExpr) : Option EffectDuration :=
  match dur with
  | .untilEndOfTurn => some .untilEndOfTurn
  | .untilEndOfCombat => some .untilEndOfCombat
  | .duringNextCombat => some (.duringNextCombat g.turnNumber (g.combatPhasesBegunThisTurn g.turnNumber + 1))
  | .untilEndOfStepOrPhase sp => some (.untilEndOfStepOrPhase sp)
  | .untilStepOrPhase sp => some (.untilStepOrPhase sp)
  | .untilNextTurnOf who => ((evalPlayerWith ops g env who)[0]?).map EffectDuration.untilNextTurnOf
  | .untilYourNextStep step => some (.untilNextStepOf env.controller step)
  | .untilNextStepOf who step => ((evalPlayerWith ops g env who)[0]?).map (EffectDuration.untilNextStepOf · step)
  | .untilControllersNextUntap => env.sourceId.map EffectDuration.untilControllersNextUntap
  | .untilEndOfNextTurnOf who =>
    ((evalPlayerWith ops g env who)[0]?).map EffectDuration.untilEndOfNextTurnOf
  | .duringNextTurnOf who =>
    ((evalPlayerWith ops g env who)[0]?).map (EffectDuration.duringNextTurnOf · g.turnNumber)
  | .untilAnotherExiledWith obj =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.untilAnotherExiledWith
  | .whileTapped obj =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.whileTapped
  | .whileFaceUp obj =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.whileFaceUp
  | .untilLeavesBattlefield obj =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.untilSourceLeaves
  | .whileHasCounter obj k =>
    (evalObjectIdWith? ops g env obj).map (fun oid => EffectDuration.whileSourceHasCounter oid k)
  | .whilePlayerHasCounter who k =>
    ((evalPlayerWith ops g env who)[0]?).map (fun p => EffectDuration.whilePlayerHasCounter p k)
  | .whilePlayerIsMonarch who =>
    ((evalPlayerWith ops g env who)[0]?).map EffectDuration.whilePlayerIsMonarch
  | .whileControlledBy obj who =>
    match evalObjectIdWith? ops g env obj, (evalPlayerWith ops g env who)[0]? with
    | some oid, some p => some (.whileControlledBy oid p)
    | _, _ => none
  | .whileAttached attExpr hostExpr =>
    match evalObjectIdWith? ops g env attExpr, evalObjectIdWith? ops g env hostExpr with
    | some attId, some hostId =>
      -- CR 611.2b: if the attachment is no longer attached to the host on the battlefield
      -- when the effect would be created (e.g. Eriette ruling 10586), create no effect.
      if (g.findObject? attId).any (fun o => o.isOnBattlefield && o.attachedTo == some hostId) &&
          (g.findObject? hostId).any (·.isOnBattlefield) then
        some (.whileAttached attId hostId)
      else none
    | _, _ => none
  | .whileInZone obj .battlefield =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.whileSourceOnBattlefield
  | .whileInZone obj z =>
    match evalObjectViewWith? ops g env obj with
    | some view =>
      match view.id? with
      | some oid => some (.whileInZone oid (z.toZone view.owner))
      | none => none
    | none => none
  | .indefinite => some .indefinite
  | .perpetual => some .perpetual
  | .untilPlaneswalkAwayFromPlane => some (.untilPlaneswalkAwayFromPlane g.events.size)
  | .untilControllerPaysToEnd _ => env.sourceId.map EffectDuration.whileSourceOnBattlefield

/-- Evaluate a symbolic `LibraryPosSpec` into a concrete `LibraryPosition` (CR 401). -/
def evalLibraryPosWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pos : LibraryPosSpec) : LibraryPosition :=
  match pos with
  | .top => .top
  | .bottom | .bottomRandom => .bottom
  | .fromTop v => .fromTop (evalValueWith ops g env v).toNat
  | .shuffledIn => .shuffledIn

/-- Evaluate a symbolic `ManaPoolPalette` to its concrete array of `ManaType`s under `ops`. -/
def evalManaPaletteWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType := fun _ _ => #[])
    (palette : ManaPoolPalette) : Array ManaType :=
  let st := boardState g env
  match palette with
  | .explicit ts => ts
  | .explicitPlusChosenColor ts =>
    match (sourceViewWith? ops g env).bind viewChosenColor? with
    | some c => pushUnique ts (.colored c)
    | none => ts
  | .anyColor => anyColorMana
  | .chosenColorOnSource =>
    match (sourceViewWith? ops g env).bind viewChosenColor? with
    | some c => #[.colored c]
    | none => #[]
  | .chosenColorFromStep v =>
    match (env.stepOutcome? v).bind (·.chosenColor?) with
    | some c => #[.colored c]
    | none => #[]
  | .commanderColorIdentity who =>
    let combined := (evalPlayerWith ops g env who).foldl (fun acc p =>
      match st.findPlayer? p with
      | some pl => if pl.hasCommander then ColorSet.union acc pl.commanderColorIdentity else acc
      | none => acc) ColorSet.empty
    (combined.toList.map ManaType.colored).toArray
  | .colorsAmong objs =>
    let combined := (evalObjectsWith ops g env objs).foldl (fun acc v =>
      ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty
    (combined.toList.map ManaType.colored).toArray
  | .typesLandsCouldProduce lands =>
    let liveLands := (evalObjectsWith ops g env lands).filterMap ObjectView.live?
    landsCouldProduce st liveLands
  | .lastNotedManaType =>
    match (sourceViewWith? ops g env).bind viewNotedManaType? with
    | some t => #[t]
    | none => #[]
  | .typesProducedByTrigger =>
    match env.triggerSubjectId with
    | none => #[]
    | some lid =>
      (st.events.findSomeRev? fun e =>
        match e.change with
        | .rules (.player (.manaAdded _ units)) =>
          let produced := units.foldl (fun acc u =>
            if u.source == some lid then pushUnique acc u.mana else acc) #[]
          if produced.isEmpty then none else some produced
        | _ => none).getD #[]

/-- Evaluate a symbolic `ManaSpec` into a concrete `ManaOutput` under `ops` (CR 106.1 / 605). -/
def evalManaSpecWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType := fun _ _ => #[])
    (spec : ManaSpec) : ManaOutput :=
  match spec with
  | .sequence items =>
    let mana := items.foldl (fun acc (t, amtExpr) =>
      let n := (evalValueWith ops g env amtExpr).toNat
      acc ++ Array.replicate n t) #[]
    .fixed mana
  | .oneOf pal amtExpr =>
    .oneOf (evalManaPaletteWith ops g env landsCouldProduce pal) (evalValueWith ops g env amtExpr).toNat
  | .combination pal amtExpr =>
    .combination (evalManaPaletteWith ops g env landsCouldProduce pal) (evalValueWith ops g env amtExpr).toNat
  | .distinctColors pal amtExpr =>
    .distinctColors (evalManaPaletteWith ops g env landsCouldProduce pal) (evalValueWith ops g env amtExpr).toNat
  | .colorAmong pal incC =>
    .colorAmong (evalManaPaletteWith ops g env landsCouldProduce pal) incC
  | .oneOfEachColor objs =>
    let st := boardState g env
    let combined := (evalObjectsWith ops g env objs).foldl (fun acc v =>
      ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty
    .fixed (combined.toList.map ManaType.colored).toArray

end EvalExpr

namespace Game

def staticEvalEnv (src : GameObject) (srcCtrl : PlayerId)
    (triggerSubject? : Option GameObject := none) (eventIdx? : Option Nat := none) : EvalEnv :=
  { controller := srcCtrl
    sourceId := if src.id == noSourceSentinelId then none else some src.id
    triggerSubjectId := triggerSubject?.map (·.id)
    eventIdx? := eventIdx? }

private def staticOps (src : GameObject) (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none)
    (candidateView? : Option ObjectView := none) :
    EvalExpr.CharacteristicOps :=
  { colorOf := fun _ o => colorOf o
    ptOf? := ptOf?.map (fun f _ o => f o)
    kwOf? := kwOf?.map (fun f _ o => f o)
    hasKwExtra? := hasKwExtra?.map (fun f _ o kw => f o kw)
    hasNoAbilities? := hasNoAbilities?
    hasManaAbility? := hasManaAbility?
    ok := ok
    sourceObj? := some src
    triggerSubjectObj? := triggerSubject?
    candidateView? := candidateView?
    lazyChosenX := true
    allRandomPlayers := true }

/-- Evaluate a `CastContextPred` against `g.events` without re-entering Layers 6–7 (CR 400.7d / 707.10). -/
def evalStaticCastPred (g : Game) (src : GameObject) (pred : CastContextPred)
    (triggerSubject? : Option GameObject := none) : Bool :=
  let ops : EvalExpr.CharacteristicOps :=
    { colorOf := fun st o => st.baseColorsL5 o
      sourceObj? := some src
      triggerSubjectObj? := triggerSubject?
      lazyChosenX := true
      allRandomPlayers := true }
  EvalExpr.evalCastPredWith ops g
    (staticEvalEnv src ((g.controllerOf src).getD src.owner) triggerSubject?) pred

def matchStaticPlayerFilterCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  EvalExpr.matchesPlayerFilterWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra? hasNoAbilities? hasManaAbility?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) pf p

def evalStaticPlayerExprCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pe : PlayerExpr) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Array PlayerId :=
  EvalExpr.evalPlayerWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra? hasNoAbilities? hasManaAbility?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) pe

def evalStaticPredCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  EvalExpr.evalObjectPredWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra? hasNoAbilities? hasManaAbility?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) (.live target) pred

def evalStaticObjsCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Array GameObject :=
  (EvalExpr.evalObjectsWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra? hasNoAbilities? hasManaAbility?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) expr).map fun
      | .live o => o
      | .lki eo => lkiEventObjectAsGameObject eo

def evalStaticValCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none)
    (candidateView? : Option ObjectView := none) : Int :=
  EvalExpr.evalValueWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra? hasNoAbilities? hasManaAbility? candidateView?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) v

def evalStaticCondCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  EvalExpr.evalConditionWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra? hasNoAbilities? hasManaAbility?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) c

/-- Check whether `target` matches a static ability's `ObjectFilter` scope (CR 604 / 613),
using color callback `colorOf`. Fast-paths self and attached-host scopes in $O(1)$. -/
def matchesStaticScopeCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter) (colorOf : GameObject → ColorSet)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  if StaticAbility.isScopeSelf sc then
    target.id == src.id && sc.zones.zones.contains target.zone.kind &&
      (target.zone != .battlefield || !target.status.phasedOut)
  else if StaticAbility.isScopeEquippedCreature sc || StaticAbility.isScopeEnchantedCreature sc then
    target.isOnBattlefield && src.attachedTo == some target.id && g.isCreature target
  else if StaticAbility.isScopeFortifiedLand sc then
    target.isOnBattlefield && src.attachedTo == some target.id && g.isLand target
  else if StaticAbility.isScopeEnchantedPermanent sc then
    target.isOnBattlefield && src.attachedTo == some target.id
  else
    let phaseOk :=
      target.zone != .battlefield || !target.status.phasedOut || EvalExpr.predMentionsPhasedOut sc.pred
    let ownerOk :=
      match sc.zones.owner with
      | .any => true
      | .matching pf =>
        g.matchStaticPlayerFilterCore src srcCtrl pf target.owner colorOf (fun _ => true) ptOf? kwOf? none hasKwExtra? none hasNoAbilities? hasManaAbility?
      | .ofPlayer pe =>
        (g.evalStaticPlayerExprCore src srcCtrl pe colorOf (fun _ => true) ptOf? kwOf? none hasKwExtra? none hasNoAbilities? hasManaAbility?).contains target.owner
    sc.zones.zones.contains target.zone.kind && phaseOk && ownerOk &&
      g.evalStaticPredCore src srcCtrl target sc.pred colorOf (fun _ => true) ptOf? kwOf? none hasKwExtra? none hasNoAbilities? hasManaAbility?

end Game
end Mtg.Engine
