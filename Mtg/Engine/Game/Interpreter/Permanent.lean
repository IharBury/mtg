import Mtg.Engine.Game.Casting.Completion
import Mtg.Engine.Game.Designations
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Game.Phasing
import Mtg.Engine.Game.ResolutionEffects
import Mtg.Engine.Game.ResolutionHelpers

/-!
# Interpreter Action Families 2 & 3: `create` and `permanent`

Token/emblem creation loops and permanent operations (tap/untap, counters,
transform/face-up, phasing, attachments, proliferate, assimilate, keyword grants).
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 2: `create` -/

def execCreateTokensLoop (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (pids : Array PlayerId) (n : Nat) (spec : TokenSpec) (mods : EnterMods)
    (extraCounters : CounterBag) (copyEnv : StoredEvalEnv) (cause : EventCause) :
    Game × Array InterpCont := Id.run do
  let hasPostMods : Bool :=
    !mods.grantKeywordsUntilEot.isEmpty || !mods.grantKeywordsIndefinite.isEmpty ||
      mods.goaded || mods.goadIndefinitely ||
      mods.attachTo?.isSome || mods.delayedAction?.isSome ||
      mods.attacksThisCombatIfAble ||
      mods.mustAttackPlayer?.isSome || mods.linkObjects?.isSome || mods.linkCreatedToSource || mods.blocking?.isSome
  let attachPl? : Option PlayerId :=
    mods.attachToPlayer?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?
  let attachHost? : Option ObjectId :=
    mods.attachTo?.bind fun oe =>
      ((resolveLiveObjects g env oe).filter (·.isOnBattlefield))[0]?.map (·.id)
  let mut g := g
  for i in [0:pids.size] do
    if let some p := pids[i]? then
      if g.stillInGame p then
        let resolvedTok? := g.resolveTokenPrinted? spec ctx.chosenX copyEnv (controller := p)
        let isAuraToken :=
          (match spec with | .predefined pt mods => mods.isEmpty && pt.isRole | _ => false) ||
            resolvedTok?.any (·.subtypes.contains .aura)
        let auraCanAttachHost : Bool :=
          match attachHost?.bind g.findObject?, resolvedTok? with
          | some host, some tokCard =>
            let probeAura : GameObject := {
              id := noSourceSentinelId, printed := tokCard, owner := p,
              controller := some p, zone := .battlefield
            }
            g.auraObjCanEnchant host probeAura
          | some _, none => true
          | none, _ => false
        if isAuraToken && mods.attachTo?.isSome && (attachHost?.isNone || !auraCanAttachHost) then
          g := g.logMsg "Aura token can't be attached legally and isn't created (CR 303.4i)"
        else
        let startIdx := g.events.size
        let mut requeued := false
        match mods.attacking with
        | true =>
          let oppTargets : Array AttackTarget :=
            match mods.attackingPlayer? with
            | some atkPExpr =>
              let opp? := (EvalExpr.evalPlayer g env atkPExpr)[0]?
              match opp? with
              | some opp =>
                if g.step.phase != .combat || !g.isOnActiveTeam p || !g.isLivingOpponentOf p opp then #[]
                else if mods.attackingPlayerOnly then #[.player opp]
                else
                  let permTargets : Array AttackTarget :=
                    g.battlefield.filterMap fun o =>
                      if !g.controlledBy o opp then none
                      else if g.isPlaneswalker o then
                        if g.cantAttackJace p o then none
                        else some (.planeswalker o.id)
                      else none
                  #[.player opp] ++ permTargets
              | none => #[]
            | none => g.legalEnteringAttackTargets p
          if n == 0 || oppTargets.size ≤ 1 then
            g := g.createKindTokens p spec n (tapped := mods.tapped)
              (attacking := oppTargets.size == 1) (attackingTarget := oppTargets[0]?)
              (cause := some cause) (copyEnv := copyEnv) (x := ctx.chosenX)
              (extraCounters := extraCounters) (attachToPlayer := attachPl?)
              (attachToHost := if isAuraToken then attachHost? else none)
              (isEmbalmed := mods.isEmbalmed)
          else
            let envWithX := if ctx.chosenX > 0 then { copyEnv with chosenX := ctx.chosenX } else copyEnv
            let tiedCopyIds? : Option (Array ObjectId × Array CopyModification) :=
              match spec with
              | .copyOf ref cmods =>
                let cands := g.resolveCopyTokenCandidates ref cmods ctx.chosenX envWithX (controller := p)
                let ids := cands.filterMap Prod.fst
                if cands.size > 1 && ids.size > 1 then some (ids, cmods) else none
              | _ => none
            match tiedCopyIds? with
            | some (ids, cmods) =>
              g := g.change (.recentTokenIds #[])
              g := g.beginResolutionChoice p
                (.chooseObjects {
                  candidates := ids
                  prompt := "choose an object to copy"
                  policy := .range 1 1 false
                  defaultPick := .first 1
                  action := .createTokenCopy cmods n mods.tapped true none extraCounters (some cause) ctx.sourceId oppTargets
                  autoResolveOnSingle := true
                })
                s!"{g.playerName p} chooses an object to copy"
            | none =>
              match g.resolveTokenPrinted? spec ctx.chosenX envWithX (controller := p) with
              | none =>
                g := (g.change (.recentTokenIds #[])).logMsg "no token is created (CR 111.5 / 111.12)"
              | some rawPrinted =>
                let (batches, applied, choice?) := g.replaceTokenCreationChoice {
                  controller := p
                  printed := rawPrinted
                  count := n
                  tapped := mods.tapped
                  attacking := true
                  extraCounters := extraCounters
                  attachToHost := if isAuraToken then attachHost? else none
                  attachToPlayer := attachPl?
                  cause := some cause
                }
                match choice? with
                | some (chooser, choices) =>
                  if !(g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay) then
                    if g.continuations.isEmpty then g := g.change (.pushContinuationFrame {})
                    g := g.change (.pending (.chooseReplacement chooser choices))
                    requeued := true
                | none =>
                  g := g.consumeReplacementOrder applied
                  let expanded := expandTokenBatches batches
                  if expanded.isEmpty then
                    g := g.change (.recentTokenIds #[])
                  else
                    if g.continuations.isEmpty then g := g.change (.pushContinuationFrame {})
                    g := g.change (.stagedAttackTokenBatches expanded)
                    let items := expanded.map fun b =>
                      let isCreature := g.isCreature (g.tokenBatchProbe b.controller b.printed)
                      let opts := if isCreature then oppTargets else #[]
                      EnteringAttackItem.token b.controller b.printed b.tapped opts
                    g := g.promptEnteringAttackItems items (cause := some cause)
        | false =>
          if mods.isInvestigate then
            -- CR 701.16a–b / rulings 9517, 10288: investigate N times sequentially, one Clue at
            -- a time, recording `PlayerEvent.investigated` for each action even if a replacement
            -- effect modifies or replaces the Clue token.
            let mut k := 0
            while k < n do
              if !g.stillInGame p then break
              g := g.record (GameEvent.investigated g.turnNumber p (cause := some cause))
              g := g.logMsg s!"{g.playerName p} investigates"
              if mods.tapped then
                g := g.createKindTokens p spec 1 (tapped := true) (attacking := false)
                  (cause := some cause) (copyEnv := copyEnv) (x := ctx.chosenX)
                  (extraCounters := extraCounters) (attachToPlayer := attachPl?)
                  (attachToHost := if isAuraToken then attachHost? else none)
                  (isEmbalmed := mods.isEmbalmed)
              else
                g := g.makeTokenSpecBatched p spec 1 ctx.chosenX extraCounters (some cause) copyEnv attachPl?
                  (if isAuraToken then attachHost? else none) (isEmbalmed := mods.isEmbalmed)
              k := k + 1
              if (g.sbaPaused || g.pending != .none) && k < n then
                let remThis := n - k
                let remAfter := pids.extract (i + 1) pids.size
                let mut cs : Array InterpCont := #[]
                if !remAfter.isEmpty then
                  cs := cs.push (.afterCreateTokensLoop remAfter n spec mods extraCounters copyEnv cause)
                if hasPostMods then
                  cs := cs.push (.afterTokensEnter startIdx p mods cause)
                cs := cs.push (.afterCreateTokensLoop #[p] remThis spec mods extraCounters copyEnv cause)
                return (g, cs)
          else if mods.copyEachSource then
            match spec with
            | .copyOf ref cmods =>
              let envWithX := if ctx.chosenX > 0 then { copyEnv with chosenX := ctx.chosenX } else copyEnv
              let cands := g.resolveCopyTokenCandidates ref cmods ctx.chosenX envWithX (controller := p)
              let snapshots : Array CardDef := cands.foldl (fun acc (_, cd) =>
                acc ++ Array.replicate n cd) #[]
              g := g.change (.recentTokenIds #[])
              if snapshots.isEmpty then
                g := g.logMsg "no token is created (CR 111.5 / 111.12)"
              else
                g := g.copyNontokenCreaturesStep p snapshots (cause := some cause)
            | _ =>
              g := g.makeTokenSpecBatched p spec n ctx.chosenX extraCounters (some cause) copyEnv attachPl?
                (if isAuraToken then attachHost? else none) (isEmbalmed := mods.isEmbalmed)
          else if mods.tapped then
            g := g.createKindTokens p spec n (tapped := true) (attacking := false)
              (cause := some cause) (copyEnv := copyEnv) (x := ctx.chosenX)
              (extraCounters := extraCounters) (attachToPlayer := attachPl?)
              (attachToHost := if isAuraToken then attachHost? else none)
              (isEmbalmed := mods.isEmbalmed)
          else
            g := g.makeTokenSpecBatched p spec n ctx.chosenX extraCounters (some cause) copyEnv attachPl?
              (if isAuraToken then attachHost? else none) (isEmbalmed := mods.isEmbalmed)
        if requeued then
          let remThis := pids.extract i pids.size
          return (g, #[.afterCreateTokensLoop remThis n spec mods extraCounters copyEnv cause])
        else if g.sbaPaused || g.pending != .none then
          let mut cs : Array InterpCont := #[]
          let remAfter := pids.extract (i + 1) pids.size
          if !remAfter.isEmpty then
            cs := cs.push (.afterCreateTokensLoop remAfter n spec mods extraCounters copyEnv cause)
          if hasPostMods then
            cs := cs.push (.afterTokensEnter startIdx p mods cause)
          return (g, cs)
        else
          g := applyAfterTokensEnter g env ctx startIdx p mods cause
  return (g, #[])

/-- Pause-safe multi-player APNAP `.conjure` loop (CR 101.4 / 616.1 / 805.6–7),
suspending across CR 616.1 ETB replacement prompts and `shuffleThen` random pauses. -/
def execConjureLoopStep (g : Game) (env : EvalEnv) (remainingPids : Array PlayerId)
    (cards : Array CardDef) (dest : DestZoneSpec) (tapped : Bool)
    (extraCounters : CounterBag) (attachHost? : Option ObjectId)
    (attachPl? : Option PlayerId) (shuffleAfter : Bool) (cause : EventCause) :
    Game × Array InterpCont := Id.run do
  let resolveDestOwner (ownerSpec : DestOwnerSpec) (defaultP : PlayerId) : PlayerId :=
    match ownerSpec with
    | .owner | .controller => defaultP
    | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD defaultP
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        let (destZone, enterCtrl?) : Zone × Option PlayerId :=
          match dest with
          | .battlefield dOwner => (.battlefield, some (resolveDestOwner dOwner p))
          | .hand dOwner => (.hand (resolveDestOwner dOwner p), none)
          | .library dOwner _ _ _ => (.library (resolveDestOwner dOwner p), none)
          | .graveyard => (.graveyard p, none)
          | .exile => (.exile, none)
          | .command => (.command, none)
        let (g1, _) := g.conjureCards p cards destZone
          (enteringController? := enterCtrl?)
          (tapped := tapped)
          (extraCounters := extraCounters)
          (attachToHost? := attachHost?)
          (attachToPlayer? := attachPl?)
          (cause := some cause)
        g := g1
        if shuffleAfter then
          match destZone with
          | .library libP => g := g.shuffleThen libP .none
          | _ => pure ()
        if (g.pending != .none || g.sbaPaused || g.afterRandom != .none) && !rem.isEmpty then
          return (g, #[.afterConjureLoop rem cards dest tapped extraCounters attachHost? attachPl? shuffleAfter cause])
  return (g, #[])

/-- Pause-safe multi-player APNAP CR 701.36a `.populate` loop, suspending across
token-choice prompts (`toks.size > 1`) and CR 616.1 ETB replacement pauses. -/
def execPopulateLoopStep (g : Game) (ctx : InterpCtx) (remainingPids : Array PlayerId)
    (cause : EventCause) : Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        let toks := (g.permanentsOf p).filter fun o => o.printed.isToken && g.isCreature o
        match toks with
        | #[tok] =>
          let cv := g.copiableValues tok
          g := (g.createToken p { cv with isToken := true } (recordRecent := true) (cause := some cause)).1
          if (g.pending != .none || g.sbaPaused || g.afterRandom != .none) && !rem.isEmpty then
            return (g, #[.afterPopulateLoop rem cause])
        | _ =>
          if toks.size > 1 then
            let ids := toks.map (·.id)
            g := g.beginResolutionChoice p
              (.chooseObjects {
                candidates := ids
                prompt := "choose a creature token you control to populate"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .createTokenCopy #[] 1 false false none #[] (some cause) ctx.sourceId
                liveZone? := some .battlefield
                autoResolveOnSingle := true
              })
              s!"{g.playerName p} chooses a creature token to populate"
            let conts : Array InterpCont :=
              if rem.isEmpty then #[] else #[.afterPopulateLoop rem cause]
            return (g, conts)
  return (g, #[])

def execCreate (g : Game) (ctx : InterpCtx) (op : CreateOp) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .tokens whoExpr countExpr spec mods =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if n == 0 then
      match countExpr with
      | .manaSymbols cols _ _ =>
        if cols == ColorSet.singleton .blue then (g.logMsg "No blue mana symbols", #[])
        else (g, #[])
      | _ => (g, #[])
    else
      let pids := EvalExpr.evalPlayer g env whoExpr
      let extraCounters : CounterBag := mods.counters.filterMap fun (k, ve) =>
        let c := (EvalExpr.evalValue g env ve).toNat
        if c > 0 then some (k, c) else none
      let copyEnv : StoredEvalEnv := env.toStored
      execCreateTokensLoop g env ctx pids n spec mods extraCounters copyEnv cause
  | .multiTokens whoExpr counts specs mods =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let copyEnv : StoredEvalEnv := env.toStored
    let g1 := pids.foldl (fun g p =>
      if !g.stillInGame p then g
      else
        let snapshots : Array CardDef := Id.run do
          let mut out : Array CardDef := #[]
          for i in [0 : min counts.size specs.size] do
            if let (some cntExpr, some sp) := (counts[i]?, specs[i]?) then
              let n := (EvalExpr.evalValue g env cntExpr).toNat
              if n > 0 then
                if let some printed := g.resolveTokenPrinted? sp ctx.chosenX copyEnv (controller := p) then
                  for _ in [0 : n] do
                    out := out.push printed
          return out
        if snapshots.isEmpty then g
        else
          let startIdx := g.events.size
          let g' := g.copyNontokenCreaturesStep p snapshots (cause := some cause)
          applyAfterTokensEnter g' env ctx startIdx p mods cause) g
    (g1, #[])
  | .repeatPayLifeTokens spec =>
    let nPl := g.players.size
    let order : Array PlayerId := Id.run do
      let mut out : Array PlayerId := #[]
      for k in [0:nPl] do
        let pid : PlayerId := ⟨(ctx.controller.idx + k) % nPl⟩
        if g.stillInGame pid then
          out := out.push pid
      return out
    if order.isEmpty then (g, #[])
    else
      (g, #[.repeatPayLifeTokensRound spec order 0 false #[] cause none])
  | .temptingOfferTokens countExpr spec mods drawCards =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if n == 0 && drawCards == 0 then (g, #[])
    else
      let extraCounters : CounterBag := mods.counters.filterMap fun (k, ve) =>
        let c := (EvalExpr.evalValue g env ve).toNat
        if c > 0 then some (k, c) else none
      let copyEnv : StoredEvalEnv := env.toStored
      let opps : Array PlayerId :=
        (g.playersInOrderFrom ctx.controller (fun pl => g.stillInGame pl.id)).filter fun pid =>
          g.isLivingOpponentOf ctx.controller pid
      let temptConts : Array InterpCont :=
        if opps.isEmpty then #[]
        else #[.temptingOfferTokensStep n spec mods extraCounters copyEnv opps 0 #[] cause none drawCards]
      if drawCards > 0 && g.stillInGame ctx.controller then
        -- Tempt with Bunnies (BLC rulings 9503/9667): controller draws first, then creates tokens,
        -- then opponents choose in turn order.
        let tokConts : Array InterpCont :=
          if n > 0 then #[.afterCreateTokensLoop #[ctx.controller] n spec mods extraCounters copyEnv cause]
          else #[]
        let g1 := g.draw ctx.controller drawCards (cause := some cause)
        (g1, temptConts ++ tokConts)
      else if n > 0 then
        let (g1, cs) := execCreateTokensLoop g env ctx #[ctx.controller] n spec mods extraCounters copyEnv cause
        (g1, temptConts ++ cs)
      else
        (g, temptConts)
  | .emblem whoExpr emb =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let srcName := g.effectSourceName ctx.sourceId
    let emblemCard : CardDef := {
      name := s!"{srcName} Emblem"
      types := #[]
      staticAbilities := emb.staticAbilities
      triggeredAbilities := emb.triggeredAbilities
      activatedAbilities := emb.activatedAbilities.map fun ab =>
        if ab.activeZones == #[.battlefield] then { ab with activeZones := #[.command] } else ab
    }
    let g := pids.foldl (fun g p =>
      if !g.stillInGame p then g
      else
        (g.createCommandObject p emblemCard).logMsg s!"{g.playerName p} gets an emblem") g
    (g, #[])
  | .conjure whoExpr countExpr spec dest mods shuffleAfter _randomFromDeck =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if n == 0 then (g, #[])
    else
      let rawPids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
      let pids :=
        if rawPids.size > 1 then g.apnapOrder.filter rawPids.contains
        else rawPids
      if pids.isEmpty then (g, #[])
      else
        let baseCards := spec.toCardDefs
        let cards : Array CardDef :=
          if n == 1 then baseCards
          else Id.run do
            let mut acc : Array CardDef := Array.mkEmpty (baseCards.size * n)
            for _ in [0:n] do
              acc := acc ++ baseCards
            return acc
        let extraCounters : CounterBag := mods.counters.filterMap fun (k, ve) =>
          let c := (EvalExpr.evalValue g env ve).toNat
          if c > 0 then some (k, c) else none
        let attachHost? : Option ObjectId :=
          mods.attachTo?.bind fun oe => (resolveLiveObjects g env oe)[0]?.map (·.id)
        let attachPl? : Option PlayerId :=
          mods.attachToPlayer?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?
        execConjureLoopStep g env pids cards dest mods.tapped extraCounters attachHost? attachPl? shuffleAfter cause
  | .populate whoExpr =>
    -- CR 701.36a: Populate chooses a creature token you control (without targeting)
    -- and creates a token that's a copy of it.
    let rawPids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let pids :=
      if rawPids.size > 1 then g.apnapOrder.filter rawPids.contains
      else rawPids
    if pids.isEmpty then (g, #[])
    else execPopulateLoopStep g ctx pids cause
  | .benthicAnomalyCopy =>
    -- Benthic Anomaly (M3C): for each living opponent, choose a creature they control;
    -- then copy one of them with total P/T and colorless Eldrazi creature overrides.
    let opps := g.apnapOrder.filter (g.isLivingOpponentOf ctx.controller)
    if opps.isEmpty then (g, #[])
    else (g, #[.ext (.benthicAnomalyStep opps 0 #[] false cause none)])
  | .eachPlayerChoosesToken tokA tokB =>
    -- The Pit (MOC): starting with active/controller in turn order, each player chooses
    -- tokA or tokB; once all living players have chosen, all chosen tokens enter simultaneously.
    let order := g.apnapOrder
    match order[0]? with
    | none => (g, #[])
    | some firstP =>
      let rest := order.extract 1 order.size
      let g1 := g.beginResolutionChoice firstP
        (.chooseOption (.thePitTokenChoice ctx.controller tokA tokB firstP rest #[] cause))
        s!"{g.playerName firstP} chooses which token to create"
      (g1, #[])

/-- Scale a `ManaCost` by `n` for CR 702.24a cumulative upkeep, combining generic symbols
cleanly (`{1}` × 3 → `{3}`) and yielding `{0}` when `n = 0`. -/
private def scaleManaCostByNat (mc : ManaCost) (n : Nat) : ManaCost :=
  if n == 0 then ManaCost.zero
  else Id.run do
    let mut gen : Nat := 0
    let mut nonGen : Array ManaSymbol := #[]
    for sym in mc.symbols do
      match sym with
      | .generic k => gen := gen + k * n
      | other =>
        for _ in [0:n] do
          nonGen := nonGen.push other
    let syms := if gen > 0 then #[ManaSymbol.generic gen] ++ nonGen else nonGen
    return { symbols := if syms.isEmpty then #[.generic 0] else syms }

/-- Scale a `ValueExpr` by a positive natural factor `n` for CR 702.24a cumulative upkeep. -/
private def scaleValueByNat (e : ValueExpr) (n : Nat) : ValueExpr :=
  match e with
  | .const k => .const (k * Int.ofNat n)
  | other => .binary .mul other (.const (Int.ofNat n))

/-- Scale a `CostCountSpec` by a positive natural factor `n` for CR 702.24a cumulative upkeep.
`.oneOrMore` is handled at the item level by `scaleCountedItem` (repeating once per age counter). -/
private def scaleCountByNat (c : CostCountSpec) (n : Nat) : CostCountSpec :=
  match c with
  | .count e => .count (scaleValueByNat e n)
  | .countDistinctNames e => .countDistinctNames (scaleValueByNat e n)
  | .totalPowerAtLeast e => .totalPowerAtLeast (scaleValueByNat e n)
  | .totalManaValueAtLeast e => .totalManaValueAtLeast (scaleValueByNat e n)
  | .totalManaValueExact e nonEmpty => .totalManaValueExact (scaleValueByNat e n) nonEmpty
  | .totalManaSymbolsAtLeast col? e => .totalManaSymbolsAtLeast col? (scaleValueByNat e n)
  | .distinctCardTypesAtLeast k => .distinctCardTypesAtLeast k
  | .atLeast k => .atLeast (k * n)
  | .countSharingCardType k => .countSharingCardType (k * n)
  | .countSharingCreatureType k => .countSharingCreatureType (k * n)
  | .oneOfEach preds => .oneOfEach preds
  | .anyNumber => .anyNumber
  | .oneOrMore => .oneOrMore

/-- Scale a `CostCountSpec`-bearing `CostItem` by `n` age counters: `.oneOrMore` and `.oneOfEach`
repeat the item `n` times so one object cannot pay multiple age counters (CR 702.24a); counted/threshold
specs scale their quantity by `n`. -/
private def scaleCountedItem (c : CostCountSpec) (n : Nat)
    (mk : CostCountSpec → CostItem) : Array CostItem :=
  match c with
  | .oneOrMore => Array.replicate n (mk .oneOrMore)
  | .oneOfEach preds => Array.replicate n (mk (.oneOfEach preds))
  | other => #[mk (scaleCountByNat other n)]

/-- Scale a single `CostItem` by a positive natural factor `n` for CR 702.24a cumulative upkeep,
multiplying every counted/numeric cost item and repeating choice, `.oneOrMore`, and self-action
items `n` times. -/
private def scaleCumulativeUpkeepItem (item : CostItem) (n : Nat) : Array CostItem :=
  match item with
  | .mana mc => #[.mana (scaleManaCostByNat mc n)]
  | .payLife e => #[.payLife (scaleValueByNat e n)]
  | .payGenericValue e => #[.payGenericValue (scaleValueByNat e n)]
  | .sacrifice c (.filter pred) => scaleCountedItem c n (fun c' => .sacrifice c' (.filter pred))
  | .sacrifice c .self => Array.replicate n (.sacrifice c .self)
  | .sacrifice c .grantor => Array.replicate n (.sacrifice c .grantor)
  | .discard c tgt => scaleCountedItem c n (fun c' => .discard c' tgt)
  | .exile c zs (.filter pred) ce => scaleCountedItem c n (fun c' => .exile c' zs (.filter pred) ce)
  | .exile c zs .self ce => Array.replicate n (.exile c zs .self ce)
  | .exile c zs .grantor ce => Array.replicate n (.exile c zs .grantor ce)
  | .removeCounters c ck tgt zs ak => scaleCountedItem c n (fun c' => .removeCounters c' ck tgt zs ak)
  | .putIntoGraveyard c zs (.filter pred) => scaleCountedItem c n (fun c' => .putIntoGraveyard c' zs (.filter pred))
  | .putIntoGraveyard c zs .self => Array.replicate n (.putIntoGraveyard c zs .self)
  | .putIntoGraveyard c zs .grantor => Array.replicate n (.putIntoGraveyard c zs .grantor)
  | .payPlayerCounters c ck => scaleCountedItem c n (fun c' => .payPlayerCounters c' ck)
  | .returnToHand c (.filter pred) => scaleCountedItem c n (fun c' => .returnToHand c' (.filter pred))
  | .returnToHand c .self => Array.replicate n (.returnToHand c .self)
  | .returnToHand c .grantor => Array.replicate n (.returnToHand c .grantor)
  | .tapObjects c pred => scaleCountedItem c n (fun c' => .tapObjects c' pred)
  | .untapObjects c pred => scaleCountedItem c n (fun c' => .untapObjects c' pred)
  | .putOnLibrary c zs (.filter pred) pos => scaleCountedItem c n (fun c' => .putOnLibrary c' zs (.filter pred) pos)
  | .putOnLibrary c zs .self pos => Array.replicate n (.putOnLibrary c zs .self pos)
  | .putOnLibrary c zs .grantor pos => Array.replicate n (.putOnLibrary c zs .grantor pos)
  | .unattach c pred host => scaleCountedItem c n (fun c' => .unattach c' pred host)
  | .reveal c pred => scaleCountedItem c n (fun c' => .reveal c' pred)
  | .chooseObject c opts => scaleCountedItem c n (fun c' => .chooseObject c' opts)
  | .putCounters e ck tgt => #[.putCounters (scaleValueByNat e n) ck tgt]
  | .mill e => #[.mill (scaleValueByNat e n)]
  | .waterbend e => #[.waterbend (scaleValueByNat e n)]
  | .blight e => #[.blight (scaleValueByNat e n)]
  | .havePlayerDraw who e => #[.havePlayerDraw who (scaleValueByNat e n)]
  | .haveSourceDealDamage e => #[.haveSourceDealDamage (scaleValueByNat e n)]
  | .havePlayerGainLife who e => #[.havePlayerGainLife who (scaleValueByNat e n)]
  | .behold sub cnt exile => #[.behold sub (cnt * n) exile]
  | .chooseTypeAndBehold cnt co => #[.chooseTypeAndBehold (cnt * n) co]
  | .or choices => Array.replicate n (.or choices)
  | .forage => Array.replicate n .forage
  | .tapSelf => Array.replicate n .tapSelf
  | .tapGrantor => Array.replicate n .tapGrantor
  | .untapSelf => Array.replicate n .untapSelf
  | .exertSelf => Array.replicate n .exertSelf
  | .loyalty sym => Array.replicate n (.loyalty sym)
  | .payAnyLife => Array.replicate n .payAnyLife
  | .payAnyMana c => Array.replicate n (.payAnyMana c)
  | .manaBoundedX mc e => Array.replicate n (.manaBoundedX mc e)
  | .revealSecretChoice => Array.replicate n .revealSecretChoice
  | .revealSecretPlayer => Array.replicate n .revealSecretPlayer
  | .revealSelf => Array.replicate n .revealSelf

/-- Scale a cumulative upkeep unit cost by `n` age counters (CR 702.24a). When `n = 0`
(e.g. a replacement effect prevented the age counter), the total cost is `{0}`, which the
controller may still choose not to pay in order to sacrifice the permanent. -/
def scaleCumulativeUpkeepCost (cs : CostSpec) (n : Nat) : CostSpec :=
  if n == 0 then CostSpec.ofMana ManaCost.zero
  else
    let scaledItems : Array CostItem := cs.items.foldl
      (fun acc item => acc ++ scaleCumulativeUpkeepItem item n) #[]
    { cs with items := scaledItems }

/-- Step 2 of CR 702.24a cumulative upkeep: after the age counter attempt finishes, count
the age counters on `permId` (if it is still on the battlefield) and offer the controller
an all-or-nothing optional payment of `unitCost` × age counters or sacrifice it. -/
def execCumulativeUpkeepAfterAgeCounter (g : Game) (permId : ObjectId)
    (unitCost : CostSpec) : Game × Array InterpCont :=
  match g.findObject? permId with
  | some cur =>
    if cur.isOnBattlefield then
      let n := cur.status.counterCount .age
      let totalCost := scaleCumulativeUpkeepCost unitCost n
      let optInstr : Instruction :=
        .optional .you (some totalCost) .noop (.moveZone .this .graveyard .sacrifice {}) 1
      (g, #[.seqRest #[optInstr] 0])
    else (g, #[])
  | none => (g, #[])

/-! ### Action Family 3: `permanent` -/

private def interpKeywordCounterSpecs : Array ((Game → GameObject → Bool) × CounterKind) := #[
  (Game.hasHaste, .haste),
  (Game.hasFlying, .flying),
  ((fun g o => g.hasSimpleKeyword o .firstStrike), .firstStrike),
  (Game.hasDoubleStrike, .doubleStrike),
  (Game.hasDeathtouch, .deathtouch),
  (Game.hasIndestructible, .indestructible),
  (Game.hasLifelink, .lifelink),
  (Game.hasMenace, .menace),
  ((fun g o => g.hasSimpleKeyword o .reach), .reach),
  (Game.hasTrample, .trample),
  (Game.hasVigilance, .vigilance)
]

/-- Counter bag movable from `src` onto `cur` under CR 122.5 / 122.4 / 101.2,
excluding counters blocked from removal or placement and capping by `maxCountersHeadroom`. -/
def movableCounterBag (g : Game) (src cur : GameObject) (kind? : Option CounterKind) : CounterBag :=
  src.status.toCounterBag.filterMap fun (k, cnt) =>
    if cnt > 0 && kind?.all (· == k) && !g.cantRemoveCounterFrom src k && !g.cantHaveCountersPutOn cur k then
      let take :=
        match g.maxCountersHeadroom cur k with
        | some room => min cnt room
        | none => cnt
      if take > 0 then some (k, take) else none
    else none

def putMovedCountersStep (g : Game) (ctx : InterpCtx) (targetId : ObjectId)
    (bag : Array (CounterKind × Nat)) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for j in [0:bag.size] do
    if let some (k, cnt) := bag[j]? then
      if cnt > 0 then
        if k == .plusOnePlusOne then
          if let some liveCur := g.findObject? targetId then
            if liveCur.isOnBattlefield then
              g := g.addPlusOnePlusOneTo liveCur cnt (byPlayer := some ctx.controller) (cause := some cause)
        else if (g.findObject? targetId).any (·.isOnBattlefield) then
          g := g.putCountersDeferredLog targetId k cnt (some ctx.controller) .isPutOn (cause := some cause)
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          let remBag := bag.extract (j + 1) bag.size
          if !remBag.isEmpty then
            g := g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterMoveCountersPut targetId remBag cause] })
          return g
  return g

def copyCountersFromBagStep (g : Game) (ctx : InterpCtx) (targetId : ObjectId)
    (bag : Array (CounterKind × Nat)) (dstBefore : CounterBag) (logMsg : String)
    (cause : EventCause) : Game := Id.run do
  let mut g := g
  for j in [0:bag.size] do
    if let some (k, cnt) := bag[j]? then
      if cnt > 0 then
        if (g.findObject? targetId).any (·.isOnBattlefield) then
          g := g.recordPutCounters targetId k cnt (byPlayer := some ctx.controller) (cause := some cause)
        if g.sbaPaused then
          let remBag := bag.extract (j + 1) bag.size
          g := g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterCopyCountersFromBag targetId remBag dstBefore logMsg cause] })
          return g
  return g.logIfCountersIncreased targetId dstBefore logMsg

def copyMissingKeywordsStep (g : Game) (ctx : InterpCtx) (targetId otherId : ObjectId)
    (startIdx : Nat) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for j in [startIdx : interpKeywordCounterSpecs.size] do
    if let some (has, kind) := interpKeywordCounterSpecs[j]? then
      match g.findObject? targetId, g.findObject? otherId with
      | some liveCur, some liveOther =>
        if liveCur.isOnBattlefield && liveOther.isOnBattlefield &&
            has g liveOther && !has g liveCur then
          g := g.putCountersDeferredLog liveCur.id kind 1 (g.controllerOf liveCur) .gets (cause := some cause)
          if g.sbaPaused then
            if j + 1 < interpKeywordCounterSpecs.size then
              g := g.chainTask (.interp {
                ctx, queue := #[],
                stack := #[.afterCopyMissingKeywords targetId otherId (j + 1) cause] })
            return g
      | _, _ => return g
  return g

def execCounterOpStep (g : Game) (ctx : InterpCtx)
    (ids : Array ObjectId) (mode : CounterModifyMode)
    (cause : EventCause)
    (distributeShares? : Option (Array Nat) := none) : Game × Array InterpCont := Id.run do
  if ids.isEmpty then
    return (g, #[])
  let distributeShares : Array Nat :=
    match mode with
    | .distribute _ countExpr _ =>
      match distributeShares? with
      | some sh => sh
      | none =>
        let env0 := interpEnv g ctx
        let total := (EvalExpr.evalValue g env0 countExpr).toNat
        let divided : Array Nat :=
          if !g.resolvingDivision.isEmpty then g.resolvingDivision
          else
            ((g.resolvingSpell.orElse (fun _ => g.resolvingAbility)).bind g.stackEntry?).map (·.dividedDamage) |>.getD #[]
        Array.ofFn (n := ids.size) fun idx =>
          let i := idx.val
          let id := ids[i]'idx.isLt
          let origIdx :=
            (ctx.targets.findIdx? (fun t => t == .permanent id || t == .card id)).getD i
          match divided[origIdx]? with
          | some d => d
          | none =>
            if ids.size == 0 then 0
            else total / ids.size + (if i < total % ids.size then 1 else 0)
    | _ => #[]
  let prevPending := g.pending
  let prevRandom := g.afterRandom
  let mut g := g
  for i in [0:ids.size] do
    if let some id := ids[i]? then
      match g.findObject? id with
      | none => pure ()
      | some cur =>
        let allowExileTime :=
          cur.zone == .exile &&
            match mode with
            | .remove (some .time) _ _ _ | .put .time _ _
            | .remove (some .intel) _ _ _ | .put .intel _ _ => true
            | _ => false
        if cur.isOnBattlefield || allowExileTime then
          let env := interpEnv g ctx
          match mode with
          | .put kind countExpr upTo =>
            let n :=
              if kind == .charge && countExpr == .objectStat .power .costPaidObjects then
                let rawPow := EvalExpr.evalValue g env countExpr
                let costObjs : Array ObjectView := EvalExpr.evalObjects g env .costPaidObjects
                let cObj? : Option GameObject :=
                  match costObjs[0]? with
                  | some (ObjectView.live c) => some c
                  | some (ObjectView.lki eo) => some (lkiEventObjectAsGameObject eo)
                  | none => none
                let baseStat : Int :=
                  match cObj? with
                  | some c =>
                    let rawTough := EvalExpr.evalValue g env (.objectStat .toughness .costPaidObjects)
                    if g.stationsByToughness c rawPow rawTough then rawTough else rawPow
                  | none => rawPow
                let mult :=
                  if g.hasSubtype cur .spacecraft then
                    match cObj? with
                    | some c => g.crewStationPowerMultiplier c
                    | none => 1
                  else 1
                (baseStat * Int.ofNat mult).toNat
              else
                (EvalExpr.evalValue g env countExpr).toNat
            if n > 0 then
              if upTo && g.stillInGame ctx.controller then
                g := g.beginResolutionChoice ctx.controller
                  (.chooseOption (.counterModify cur.id #[kind] (.putUpTo kind n cause)))
                  s!"{g.playerName ctx.controller} may put up to {n} {kind.oracleName} counter(s) on {g.name cur}"
              else if kind == .plusOnePlusOne then
                g := g.addPlusOnePlusOneTo cur n (byPlayer := some ctx.controller) (cause := some cause)
              else
                g := g.putCountersDeferredLog cur.id kind n (some ctx.controller) .isPutOn (cause := some cause)
          | .remove kind? range allCounters leaveCount =>
            let bag : Array (CounterKind × Nat) :=
              cur.status.toCounterBag.filter fun (k, cnt) => cnt > 0 && kind?.all (· == k)
            let total := bag.foldl (fun acc (_, cnt) => acc + cnt) 0
            if total > 0 then
              let (lo, hi) :=
                if leaveCount > 0 then
                  let remAmt := if total > leaveCount then total - leaveCount else 0
                  (remAmt, remAmt)
                else if allCounters then (total, total)
                else if range == .anyNumber then (0, total)
                else evalInterpCountRange g env range
              let loEff := min lo total
              let hiEff := min hi total
              if hiEff > 0 then
                if loEff == hiEff && (bag.size == 1 || loEff == total) then
                  if h1 : bag.size = 1 then
                    g := g.recordRemoveCounters cur.id (bag[0]'(by omega)).1 loEff (cause := some cause)
                  else
                    g := g.recordRemoveCountersMulti cur.id bag (cause := some cause)
                else
                  let kinds := bag.map Prod.fst
                  let msg :=
                    if loEff == 0 then
                      s!"{g.playerName ctx.controller} may remove up to {hiEff} counter(s) from {g.name cur}"
                    else if loEff == hiEff then
                      s!"{g.playerName ctx.controller} chooses {loEff} counter(s) to remove from {g.name cur}"
                    else
                      s!"{g.playerName ctx.controller} chooses {loEff} to {hiEff} counter(s) to remove from {g.name cur}"
                  g := g.beginResolutionChoice ctx.controller
                    (.chooseOption (.counterModify cur.id kinds (.removeCounters loEff hiEff #[] cause)))
                    msg
          | .moveAll fromExpr kind? =>
            if let some src := (resolveLiveObjects g env fromExpr)[0]? then
              if src.id != cur.id && src.isOnBattlefield && src.status.hasCounters then
                let bag := movableCounterBag g src cur kind?
                if !bag.isEmpty then
                  g := g.recordRemoveCountersMulti src.id bag (cause := some cause)
                  if g.sbaPaused then
                    g := g.chainTask (.interp {
                      ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id bag cause] })
                  else
                    g := putMovedCountersStep g ctx cur.id bag cause
          | .moveOne fromExpr kind =>
            if let some src := (resolveLiveObjects g env fromExpr)[0]? then
              if src.id != cur.id && src.isOnBattlefield && src.status.counters.count kind > 0 &&
                  !g.cantRemoveCounterFrom src kind && !g.cantPutCountersOn cur kind 1 then
                g := g.recordRemoveCounters src.id kind 1 (cause := some cause)
                let bag := #[(kind, 1)]
                if g.sbaPaused then
                  g := g.chainTask (.interp {
                    ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id bag cause] })
                else
                  g := putMovedCountersStep g ctx cur.id bag cause
          | .moveAnyOne fromExpr =>
            -- CR 122.5 (`Nesting Grounds` / Fear of Sleep Paralysis ruling 9030): choose which counter
            -- to move as the ability resolves; neither remove nor put if the counter can't be removed
            -- from the source or can't be put on the destination.
            if let some src := (resolveLiveObjects g env fromExpr)[0]? then
              if src.id != cur.id && src.isOnBattlefield && cur.isOnBattlefield && src.status.hasCounters then
                let movableKinds : Array CounterKind :=
                  src.status.toCounterBag.filterMap fun (k, cnt) =>
                    if cnt > 0 && !g.cantRemoveCounterFrom src k && !g.cantPutCountersOn cur k 1 then some k else none
                if h1 : movableKinds.size = 1 then
                  let k := movableKinds[0]'(by omega)
                  g := g.recordRemoveCounters src.id k 1 (byPlayer := some ctx.controller) (cause := some cause)
                  let bag := #[(k, 1)]
                  if g.sbaPaused then
                    g := g.chainTask (.interp {
                      ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id bag cause] })
                  else
                    g := putMovedCountersStep g ctx cur.id bag cause
                else if movableKinds.size > 1 && g.stillInGame ctx.controller then
                  g := g.beginResolutionChoice ctx.controller
                    (.chooseOption (.counterModify src.id movableKinds (.moveOneAnyTo cur.id cause)))
                    s!"{g.playerName ctx.controller} chooses a counter to move from {g.name src} onto {g.name cur}"
          | .removeAnyAmong _ _ _ => pure ()
          | .moveCount fromExpr kind countExpr =>
            let req := (EvalExpr.evalValue g env countExpr).toNat
            if req > 0 then
              if let some src := (resolveLiveObjects g env fromExpr)[0]? then
                let avail :=
                  if g.cantRemoveCounterFrom src kind || g.cantHaveCountersPutOn cur kind then 0
                  else
                    let base := src.status.counters.count kind
                    match g.maxCountersHeadroom cur kind with
                    | some room => min base room
                    | none => base
                let n := min req avail
                if src.id != cur.id && src.isOnBattlefield && n > 0 then
                  g := g.recordRemoveCounters src.id kind n (cause := some cause)
                  let bag := #[(kind, n)]
                  if g.sbaPaused then
                    g := g.chainTask (.interp {
                      ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id bag cause] })
                  else
                    g := putMovedCountersStep g ctx cur.id bag cause
          | .moveAnyNumber fromExpr kind? minOne =>
            let srcs := (resolveLiveObjects g env fromExpr).filter fun s =>
              s.id != cur.id && s.isOnBattlefield
            let rec pickFirstSrc (i : Nat) :
                Option (GameObject × CounterKind × Nat × Array CounterKind × Array ObjectId) :=
              if hi : i < srcs.size then
                let s := srcs[i]'hi
                let restSrcIds := (srcs.extract (i + 1) srcs.size).map (·.id)
                match kind? with
                | some kind =>
                  let avail :=
                    if g.cantRemoveCounterFrom s kind || g.cantHaveCountersPutOn cur kind then 0
                    else
                      let base := s.status.counterCount kind
                      match g.maxCountersHeadroom cur kind with
                      | some room => min base room
                      | none => base
                  if avail > 0 then some (s, kind, avail, #[], restSrcIds)
                  else pickFirstSrc (i + 1)
                | none =>
                  let bag := movableCounterBag g s cur none
                  match bag[0]? with
                  | some (k0, avail0) =>
                    let restKinds := (bag.extract 1 bag.size).map Prod.fst
                    some (s, k0, avail0, restKinds, restSrcIds)
                  | none => pickFirstSrc (i + 1)
              else none
            termination_by srcs.size - i
            let minTot := if minOne then 1 else 0
            if let some (src, k0, avail0, restKinds, restSrcIds) := pickFirstSrc 0 then
              let loPrompt := if minOne && restKinds.isEmpty && restSrcIds.isEmpty then 1 else 0
              g := g.beginResolutionChoice ctx.controller
                (.chooseOption (.counterModify src.id #[k0]
                  (.moveCountersTo cur.id k0 avail0 cause restKinds restSrcIds kind? minTot 0)))
                s!"{g.playerName ctx.controller} may move {loPrompt} to {avail0} {k0.oracleName} counter(s) from {g.name src} onto {g.name cur}"
          | .moveOneOfEachMissingKind fromExpr =>
            let srcs := (resolveLiveObjects g env fromExpr).filter fun s =>
              s.id != cur.id && s.isOnBattlefield
            for src in srcs do
              if let (some sCur, some dCur) := (g.findObject? src.id, g.findObject? cur.id) then
                if sCur.isOnBattlefield && dCur.isOnBattlefield then
                  let missingKinds := (movableCounterBag g sCur dCur none).filterMap fun (k, av) =>
                    if av > 0 && dCur.status.counterCount k == 0 then some k else none
                  let mut movedBag : CounterBag := #[]
                  for k in missingKinds do
                    let beforeCnt := (g.findObject? src.id).map (·.status.counterCount k) |>.getD 0
                    if beforeCnt > 0 then
                      g := g.recordRemoveCounters src.id k 1 (byPlayer := some ctx.controller) (cause := some cause)
                      let afterCnt := (g.findObject? src.id).map (·.status.counterCount k) |>.getD beforeCnt
                      let rem := beforeCnt - afterCnt
                      if rem > 0 then
                        movedBag := movedBag.add k rem
                  if !movedBag.isEmpty then
                    if g.sbaPaused then
                      g := g.chainTask (.interp {
                        ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id movedBag cause] })
                    else
                      g := putMovedCountersStep g ctx cur.id movedBag cause
          | .copyFromLki fromExpr =>
            let bag? : Option CounterBag :=
              if fromExpr == .triggerSubject then
                (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)).map (·.toCounterBag)
                  |>.orElse fun _ =>
                    (EvalExpr.evalObjects g env fromExpr)[0]?.map fun
                      | .live fo => fo.status.toCounterBag
                      | .lki eo => eo.counters
              else
                (EvalExpr.evalObjects g env fromExpr)[0]?.map fun
                  | .live fo => fo.status.toCounterBag
                  | .lki eo => eo.counters
            if let some bag := bag? then
              let dstBefore := cur.status.toCounterBag
              let msg := s!"Counters are put on {g.name cur}"
              g := copyCountersFromBagStep g ctx cur.id bag dstBefore msg cause
          | .putEventCounters onePerKind =>
            let rawBag := (g.resolvingAbilityObject?.map (·.triggerCauseCounters)).getD #[]
            let bag := if onePerKind then rawBag.map (fun (k, _) => (k, 1)) else rawBag
            if !bag.isEmpty then
              g := putMovedCountersStep g ctx cur.id bag cause
          | .copyMissingKeywords fromExpr =>
            if let some other := (resolveLiveObjects g env fromExpr)[0]? then
              if other.isOnBattlefield then
                g := copyMissingKeywordsStep g ctx cur.id other.id 0 cause
          | .double kind? =>
            let bag := cur.status.toCounterBag.filter fun (k, cnt) => cnt > 0 && kind?.all (· == k)
            if !bag.isEmpty then
              g := putMovedCountersStep g ctx cur.id bag cause
          | .putAnotherOfChosen =>
            let bag := cur.status.toCounterBag.filter (·.2 > 0)
            if h1 : bag.size = 1 then
              let k := (bag[0]'(by omega)).1
              if k == .plusOnePlusOne then
                g := g.addPlusOnePlusOneTo cur 1 (byPlayer := some ctx.controller) (cause := some cause)
              else
                g := g.putCountersDeferredLog cur.id k 1 (some ctx.controller) .isPutOn (cause := some cause)
            else if bag.size > 1 then
              let kinds := bag.map Prod.fst
              g := g.beginResolutionChoice ctx.controller
                (.chooseOption (.counterModify cur.id kinds (.putAnother cause)))
                s!"{g.playerName ctx.controller} chooses a counter kind on {g.name cur}"
          | .distribute kind _ _ =>
            let share : Nat := distributeShares[i]?.getD 0
            if share > 0 then
              if kind == .plusOnePlusOne then
                g := g.addPlusOnePlusOneTo cur share (byPlayer := some ctx.controller) (cause := some cause)
              else
                g := g.putCountersDeferredLog cur.id kind share (some ctx.controller) .isPutOn (cause := some cause)
          | .putChoiceOf kinds =>
            if h1 : kinds.size = 1 then
              let k := kinds[0]'(by omega)
              if k == .plusOnePlusOne then
                g := g.addPlusOnePlusOneTo cur 1 (byPlayer := some ctx.controller) (cause := some cause)
              else
                g := g.putCountersDeferredLog cur.id k 1 (some ctx.controller) .isPutOn (cause := some cause)
            else if kinds.size > 1 && g.stillInGame ctx.controller then
              let kindStr := String.intercalate ", " (kinds.toList.map CounterKind.oracleName)
              g := g.beginResolutionChoice ctx.controller
                (.chooseOption (.counterModify cur.id kinds (.putChoice cause)))
                s!"{g.playerName ctx.controller} chooses a counter kind ({kindStr}) to put on {g.name cur}"
          let rem := ids.extract (i + 1) ids.size
          let remShares? : Option (Array Nat) :=
            match mode with
            | .distribute .. => some (distributeShares.extract (i + 1) distributeShares.size)
            | _ => none
          if g.sbaPaused then
            if !rem.isEmpty then
              g := g.chainTask (.interp {
                ctx, queue := #[],
                stack := #[.afterCounterOpLoop rem mode cause remShares?] })
            return (g, #[])
          let openedPause :=
            (g.pending != prevPending && g.pending != .none) ||
            (g.afterRandom != prevRandom && g.afterRandom != .none)
          if openedPause then
            let cs := if rem.isEmpty then #[] else #[.afterCounterOpLoop rem mode cause remShares?]
            return (g, cs)
  return (g, #[])

private def finishAssimilateOne (g : Game) (ctx : InterpCtx)
    (origId : ObjectId) (wasOnBattlefield : Bool) (linkToSource : Bool) : Game :=
  let obj? : Option GameObject :=
    if wasOnBattlefield then
      (g.findObject? origId).filter (·.isOnBattlefield)
    else
      g.followMovedToZone? origId (· == .battlefield)
  match obj? with
  | none => g
  | some cur =>
    let g :=
      if linkToSource then
        match ctx.sourceId with
        | some sid =>
          if (g.findObject? sid).isSome then g.changeObject sid (.pushLinkedObject cur.id) else g
        | none => g
      else g
    let g := g.logMsg s!"{g.playerName ctx.controller} assimilates {g.name cur}"
    if wasOnBattlefield then g
    else
      match g.findObject? cur.id with
      | some ent => if ent.isOnBattlefield then g.afterPermanentEnters ent else g
      | none => g

/-- Pause-safe CR 701.72a–b multi-object assimilation loop across CR 616.1
replacement pauses (invoking `afterPermanentEnters` for cards entering from
non-battlefield zones). -/
def execAssimilateObjectsStep (g : Game) (ctx : InterpCtx) (ids : Array ObjectId)
    (linkToSource : Bool) (cause : EventCause)
    (pendingFrom? : Option (ObjectId × Bool) := none) : Game := Id.run do
  let mut g := g
  if let some (pid, wasBf) := pendingFrom? then
    g := finishAssimilateOne g ctx pid wasBf linkToSource
  if ids.isEmpty || !g.stillInGame ctx.controller then
    return g
  let borgLayer : LayerEffect :=
    .types .setAndKeepNoncreatureSubtypes #[.artifact, .creature] #[.borg] #[]
  for i in [0:ids.size] do
    if let some id := ids[i]? then
      match g.findObject? id with
      | none => pure ()
      | some cur =>
        if cur.isOnBattlefield then
          if g.controllerOf cur != some ctx.controller then
            g := g.createEffect (.layered (.objects #[cur.id]) (.control ctx.controller) .indefinite) (cause := some cause)
          g := g.createEffect (.layered (.objects #[cur.id]) borgLayer .indefinite) (cause := some cause)
          if let some live := g.findObject? cur.id then
            if live.isOnBattlefield then
              g := g.addPlusOnePlusOneTo live 1 (byPlayer := some ctx.controller) (cause := some cause)
          if g.sbaPaused then
            let rem := ids.extract (i + 1) ids.size
            g := g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterAssimilateLoop rem linkToSource cause (some (cur.id, true))] })
            return g
          g := finishAssimilateOne g ctx cur.id true linkToSource
        else
          let (g', _) :=
            g.putOntoBattlefield cur.id ctx.controller
              (extraEntersWith := #[(.plusOnePlusOne, 1)])
              (enterMods := #[.assimilate])
              (cause := some cause)
          g := g'
          if g.sbaPaused then
            let rem := ids.extract (i + 1) ids.size
            g := g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterAssimilateLoop rem linkToSource cause (some (cur.id, false))] })
            return g
          g := finishAssimilateOne g ctx cur.id false linkToSource
  return g

/-- CR 701.72a–b: Assimilate each object in `ids` (gain control + +1/+1 counter + Borg artifact
creature on the battlefield, or put onto the battlefield under `ctx.controller`'s control with a
+1/+1 counter from another zone), optionally linking to `ctx.sourceId`. -/
def execAssimilateObjects (g : Game) (ctx : InterpCtx) (ids : Array ObjectId)
    (linkToSource : Bool) (cause : EventCause) : Game :=
  if ids.isEmpty then g
  else
    g.withBatch (some cause) fun g =>
      execAssimilateObjectsStep g ctx ids linkToSource cause

private def predContainsAtom (pred target : ObjectPred) : Bool :=
  match pred with
  | .all ps => ps.attach.any fun ⟨p, _⟩ => predContainsAtom p target
  | p => p == target
termination_by sizeOf pred

private def objExprHasPredAtom (objs : ObjectExpr) (filter? : Option ObjectPred)
    (target : ObjectPred) : Bool :=
  let fromObjs : Bool :=
    match objs with
    | .inZones zs p => zs == .battlefield && predContainsAtom p target
    | .filter inner p => predContainsAtom p target || objExprHasPredAtom inner none target
    | _ => false
  fromObjs || filter?.any (predContainsAtom · target)
termination_by sizeOf objs

/-- Remove one counter from `cur` chosen by `chooser` under `cause`, opening
`.chooseOption (.counterModify ... (.removeCounters 1 1 #[] cause))` when `cur`
has counters of more than one kind (CR 122.1 / Mister Hyde Mode 2). -/
def removeOneCounterFrom (g : Game) (chooser : PlayerId) (cur : GameObject)
    (cause : EventCause) : Game :=
  let bag := cur.status.toCounterBag
  if bag.isEmpty then g
  else if h1 : bag.size = 1 then
    let k := (bag[0]'(by omega)).1
    let nm := g.name cur
    (g.recordRemoveCounters cur.id k 1 (byPlayer := some chooser) (cause := some cause))
      |>.logMsg s!"A counter is removed from {nm}"
  else if !g.stillInGame chooser then g
  else
    let kinds := bag.map Prod.fst
    g.beginResolutionChoice chooser
      (.chooseOption (.counterModify cur.id kinds (.removeCounters 1 1 #[] cause)))
      s!"{g.playerName chooser} chooses a counter to remove from {g.name cur}"

@[noinline] private def execPermanentSetTapped (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (cause : EventCause) (objs : ObjectExpr) (tapped : Bool) (choice? : Option MoveChoiceSpec) :
    Game × Array InterpCont :=
  let live :=
    let raw := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    if !raw.isEmpty then raw
    else if !tapped && objs == .triggerSubject && ctx.triggerSubjectId.isNone then
      match g.loggedLastBecameTapped.bind g.findObject? with
      | some o => if o.isOnBattlefield then #[o] else #[]
      | none => #[]
    else #[]
  match choice? with
  | some ch =>
    match resolveLivingMoveChooser g env ctx ch.chooser with
    | none => (g, #[])
    | some chooser =>
    let cands :=
      match ch.filter? with
      | some fp => live.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
      | none => live
    let (lo, hi) := evalInterpCountRange g env ch.count
    let reqUntapped := tapped && objExprHasPredAtom objs ch.filter? (.tapped false)
    let isHumanTap :=
      tapped && ch.count == .anyNumber && reqUntapped &&
        objExprHasPredAtom objs ch.filter? (.hasSubtype (.literal .human))
    if cands.isEmpty || hi == 0 then (g, #[])
    else if isHumanTap then
      let candIds := cands.map (·.id)
      (g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := candIds
          prompt := "may tap any number of untapped Humans you control"
          policy := .range 0 candIds.size true
          defaultPick := .agentAll
          action := .resumeInterp
          liveZone? := some .battlefield
          declineLog? := some s!"{g.playerName chooser} taps no Humans"
          requireUntapped := true
        })
        s!"{g.playerName chooser} may tap any number of untapped Humans they control",
       #[.onObjectsChoice (.setTappedObjects true cause (some chooser))])
    else if cands.size ≤ lo then
      (g.withBatch (some cause) fun g =>
        if tapped then
          cands.foldl (fun g o =>
            match g.findObject? o.id with
            | some cur => if cur.isOnBattlefield && !cur.status.tapped then g.becomeTapped cur (cause := some cause) (actor := some chooser) else g
            | none => g) g
        else
          g.untapPermanentsLoop (cands.map (·.id)) (cause := some cause) (logged := true)
            (sourceId := ctx.sourceId), #[])
    else
      let hiEff := min hi cands.size
      let canDecline := lo == 0
      let verbWord := if tapped then "tap" else "untap"
      let prompt :=
        if canDecline then s!"may {verbWord} up to {hiEff} permanent(s), or decline"
        else if lo == hiEff then s!"choose {lo} permanent(s) to {verbWord}"
        else s!"choose {lo} to {hiEff} permanent(s) to {verbWord}"
      let defPick : ObjectChoiceDefault :=
        if lo > 0 then .first lo
        else if tapped then .decline
        else .first hiEff
      (g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := cands.map (·.id)
          prompt
          policy := .range lo hiEff canDecline
          defaultPick := defPick
          action := .resumeInterp
          liveZone? := some .battlefield
          autoResolveOnSingle := lo > 0 && lo == hiEff
          requireUntapped := reqUntapped
        })
        s!"{g.playerName chooser} chooses permanent(s) to {verbWord}",
       #[.onObjectsChoice (.setTappedObjects tapped cause (some chooser))])
  | none =>
    if live.isEmpty then (g, #[])
    else
      (g.withBatch (some cause) fun g =>
        if tapped then
          live.foldl (fun g o =>
            match g.findObject? o.id with
            | some cur => if cur.isOnBattlefield then g.becomeTapped cur (cause := some cause) else g
            | none => g) g
        else
          g.untapPermanentsLoop (live.map (·.id)) (cause := some cause) (logged := true)
            (sourceId := ctx.sourceId), #[])

@[noinline] private def execPermanentModifyCounters (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (cause : EventCause) (mode : CounterModifyMode) (objs : ObjectExpr)
    (choice? : Option MoveChoiceSpec) : Game × Array InterpCont :=
  let allowExileTime : Bool :=
    match mode with
    | .remove (some .time) _ _ _ | .put .time _ _
    | .remove (some .intel) _ _ _ | .put .intel _ _ => true
    | _ => false
  let live := (resolveLiveObjects g env objs).filter fun o =>
    o.isOnBattlefield || (allowExileTime && o.zone == .exile)
  let isHydeSingleRemove : Bool :=
    match choice?, mode with
    | some ch, .remove none (.exact (.const 1)) false 0 =>
      ch.count == .exact (.const 1) && ch.filter?.isNone && ch.extremeMetric?.isNone && !ch.invertSelection
    | _, _ => false
  let isSimplePutChoice : Bool :=
    match choice?, mode with
    | some ch, .put _ _ => ch.extremeMetric?.isNone && !ch.invertSelection
    | _, _ => false
  match mode with
  | .removeAnyAmong kind? maxCount? exactCount =>
    -- `Eventide's Shadow` / `Sensational Spider-Man` / `Overseer of Vault 76`: remove any number
    -- (or up to / exact `maxCount?`) of counters (optionally restricted to `kind?`) from among permanents in `live`.
    let maxOpt? : Option Nat := maxCount?.map fun v => (EvalExpr.evalValue g env v).toNat
    if maxOpt? == some 0 then (g, #[])
    else
      let totalAvail : Nat :=
        live.foldl (fun acc o =>
          o.status.toCounterBag.foldl (fun a (k, cnt) =>
            if kind?.all (· == k) then a + cnt else a) acc) 0
      if exactCount && maxOpt?.any (fun req => totalAvail < req) then (g, #[])
      else
        let opts : Array (ObjectId × CounterKind) :=
          live.foldl (fun acc o =>
            o.status.toCounterBag.foldl (fun a (k, cnt) =>
              if cnt > 0 && kind?.all (· == k) then a.push (o.id, k) else a) acc) #[]
        if opts.isEmpty || !g.stillInGame ctx.controller then (g, #[])
        else
          let msg :=
            match maxOpt?, exactCount with
            | some m, true => s!"{g.playerName ctx.controller} removes {m} counter(s) from among permanents"
            | some m, false => s!"{g.playerName ctx.controller} may remove up to {m} counter(s) from among permanents"
            | none, _ => s!"{g.playerName ctx.controller} may remove any number of counters from among permanents"
          (g.beginResolutionChoice ctx.controller
            (.chooseOption (.removeCountersAmong opts #[] cause maxOpt? exactCount))
            msg, #[])
  | _ =>
  if isHydeSingleRemove then
    let ch := choice?.getD default
    match resolveLivingMoveChooser g env ctx ch.chooser with
    | none => (g, #[])
    | some chooser =>
    let withCounters := live.filter (·.status.hasCounters)
    match ctx.targets[0]? with
    | some (Target.permanent id) =>
      match g.findObject? id with
      | some cur =>
        if withCounters.any (·.id == cur.id) then (g.removeOneCounterFrom chooser cur cause, #[])
        else (g.logMsg "You must remove a counter from a creature you control if you can", #[])
      | none =>
        (g.logMsg "You must remove a counter from a creature you control if you can", #[])
    | _ =>
      if withCounters.isEmpty then
        (g.logMsg s!"{g.playerName chooser} controls no creature with counters", #[])
      else if h1 : withCounters.size = 1 then
        (g.removeOneCounterFrom chooser (withCounters[0]'(by omega)) cause, #[])
      else
        (g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := withCounters.map (·.id)
            prompt := "choose a creature to remove a counter from"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
            autoResolveOnSingle := true
          })
          s!"{g.playerName chooser} chooses a creature to remove a counter from",
         #[.onObjectsChoice (.removeAnyCounterAndDraw chooser cause)])
  else if isSimplePutChoice then
    match choice?, mode with
    | some ch, .put kind countExpr =>
      match resolveLivingMoveChooser g env ctx ch.chooser with
      | none => (g, #[])
      | some chooser =>
      let cands :=
        match ch.filter? with
        | some fp => live.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => live
      let (lo, hi) := evalInterpCountRange g env ch.count
      let n := (EvalExpr.evalValue g env countExpr).toNat
      if cands.isEmpty || hi == 0 || n == 0 then (g, #[])
      else if cands.size ≤ hi && lo == hi then
        g.withBatchReturn (some cause) fun g =>
          execCounterOpStep g ctx (cands.map (·.id)) (.put kind (.const (Int.ofNat n))) cause
      else
        (g.offerCardChoice chooser (cands.map (·.id)) hi (.putCounters kind n)
          s!"{g.playerName chooser} chooses {hi} permanent(s) to put {kind.countersPhrase n} on"
          (cause := some cause) (minCount := lo), #[])
    | _, _ => (g, #[])
  else
    match choice? with
    | some ch =>
      match mode with
      | .distribute kind countExpr _ =>
        match resolveLivingMoveChooser g env ctx ch.chooser with
        | none => (g, #[])
        | some chooser =>
        let cands : Array GameObject :=
          match ch.filter? with
          | some fp => live.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
          | none => live
        let total := (EvalExpr.evalValue g env countExpr).toNat
        if cands.isEmpty || total == 0 || !g.stillInGame chooser then (g, #[])
        else if h1 : cands.size = 1 then
          let oid := (cands[0]'(by omega)).id
          g.withBatchReturn (some cause) fun g =>
            execCounterOpStep g ctx #[oid] (.put kind (.const (Int.ofNat total))) cause
        else
          (g.beginResolutionChoice chooser
            (.chooseOption (.distributeCounters kind total (cands.map (·.id)) #[] cause))
            s!"{g.playerName chooser} distributes {kind.countersPhrase total}", #[])
      | _ =>
      match resolveLivingMoveChooser g env ctx ch.chooser with
      | none => (g, #[])
      | some chooser =>
      let cands0 :=
        match ch.filter? with
        | some fp => live.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => live
      let cands :=
        match ch.extremeMetric? with
        | some (wantMax, metric) => filterExtremeMetric g cands0 wantMax metric
        | none => cands0
      let (lo, hi) := evalInterpCountRange g env ch.count
      let loEff := min lo cands.size
      let hiEff := min hi cands.size
      if cands.isEmpty || hiEff == 0 then (g, #[])
      else if !ch.invertSelection && loEff > 0 && cands.size ≤ loEff && loEff == hiEff then
        g.withBatchReturn (some cause) fun g =>
          execCounterOpStep g ctx (cands.map (·.id)) mode cause
      else
        let canDecline := loEff == 0
        let prompt :=
          if canDecline then s!"may choose up to {hiEff} permanent(s), or decline"
          else if loEff == hiEff then s!"choose {loEff} permanent(s)"
          else s!"choose {loEff} to {hiEff} permanent(s)"
        (g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := cands.map (·.id)
            prompt
            policy := .range loEff hiEff canDecline
            defaultPick := if loEff > 0 then .first loEff else .decline
            action := .resumeInterp
            liveZone? := if allowExileTime then uniformLiveZone chooser cands else some .battlefield
            autoResolveOnSingle := loEff > 0 && loEff == hiEff
          })
          s!"{g.playerName chooser} chooses permanent(s)",
         #[.onObjectsChoice (.modifyCountersObjects mode cause)])
    | none =>
      if live.isEmpty then
        (if (match objs with | .this => true | _ => false) then
          g.logMsg "The triggered ability's source is no longer in play. No counter is put."
         else g, #[])
      else
        g.withBatchReturn (some cause) fun g =>
          execCounterOpStep g ctx (live.map (·.id)) mode cause

/-- Goldwardens' Gambit (Ruling 15484): collect at most one distinct Equipment choice per
remaining host token without mutating the board, then attach all chosen `(eqId, hostId)` pairs
simultaneously in one batch so the same Equipment cannot be moved across multiple tokens. -/
def stepAttachOnePerHost (g : Game) (chooser : PlayerId) (remHosts : Array ObjectId)
    (remEqs : Array ObjectId) (chosenPairs : Array (ObjectId × ObjectId))
    (cause : EventCause) : Game × Array InterpCont :=
  let rec go (i : Nat) : Game × Array InterpCont :=
    if hi : i < remHosts.size then
      let hostId := remHosts[i]'hi
      match g.findObject? hostId with
      | some host =>
        if !host.isOnBattlefield || !g.stillInGame chooser then go (i + 1)
        else
          let legalEqs := remEqs.filter fun eid =>
            (g.findObject? eid).any fun eq =>
              eq.isOnBattlefield && g.controlledBy eq chooser && g.canAttachSourceTo eq host
          if legalEqs.isEmpty then go (i + 1)
          else
            let tailHosts := remHosts.extract (i + 1) remHosts.size
            (g.beginResolutionChoice chooser
              (.chooseObjects {
                candidates := legalEqs
                prompt := s!"may attach an Equipment to {g.name host}"
                policy := .range 0 1 true
                defaultPick := .agentCanAttachTo host.id
                action := .resumeInterp
                liveZone? := some .battlefield
              })
              s!"{g.playerName chooser} may attach an Equipment to {g.name host}",
             #[.onObjectsChoice (.attachOnePerHost chooser host.id tailHosts remEqs chosenPairs cause)])
      | none => go (i + 1)
    else
      if chosenPairs.isEmpty then (g, #[])
      else
        (g.withBatch (some cause) fun g =>
          chosenPairs.foldl (fun g (eqId, hId) =>
            match g.findObject? eqId, g.findObject? hId with
            | some liveEq, some liveH =>
              if liveEq.isOnBattlefield && liveH.isOnBattlefield then
                g.attachSourceToWithExpiry liveEq liveH
              else g
            | _, _ => g) g, #[])
  termination_by remHosts.size - i
  if !g.stillInGame chooser then (g, #[]) else go 0

@[noinline] private def execPermanentAttach (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (attExpr toExpr : ObjectExpr) (chooseFromPool : Bool) : Game × Array InterpCont :=
  let hosts := (resolveLiveObjects g env toExpr).filter (·.isOnBattlefield)
  match hosts[0]? with
  | none =>
    match attExpr, toExpr with
    | _, .attachedHost =>
      (g.logMsg "The enchanted creature has left. Equipment stays where it is.", #[])
    | .target 0, .target 1 =>
      (g.logMsg "The Equipment won't move", #[])
    | _, _ => (g, #[])
  | some host =>
    if (chooseFromPool || (match toExpr with | .inZones _ _ => true | _ => false)) &&
        (match attExpr with | .this => true | _ => false) then
      let atts := (resolveLiveObjects g env attExpr).filter (·.isOnBattlefield)
      match atts[0]? with
      | none => (g, #[])
      | some att =>
        -- CR 301.5c / 301.6 / 701.3a–b: Only offer created permanents that `att` can legally attach to
        -- (so e.g. an extra Food token from a replacement effect or an animated Equipment/Fortification does
        -- not create a bogus choice or let the controller skip a mandatory attachment). When
        -- multiple legal hosts exist for an Equipment or Fortification, its controller chooses which
        -- permanent it attaches to (CR 301.5c / 301.6).
        let chooser :=
          if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller
          else ctx.controller
        let legalHosts := hosts.filter (g.canAttachSourceTo att ·)
        match legalHosts[0]? with
        | none => (g, #[])
        | some soleHost =>
          if legalHosts.size == 1 then
            (g.attachSourceToWithExpiry att soleHost, #[])
          else if !g.stillInGame chooser then (g, #[])
          else
            let hostIds := legalHosts.map (·.id)
            let hostKind := if g.isFortification att && !g.isEquipment att then "land" else "creature"
            (g.beginResolutionChoice chooser
              (.chooseObjects {
                candidates := hostIds
                prompt := s!"choose a {hostKind} to attach {g.name att} to"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .resumeInterp
                liveZone? := some .battlefield
              })
              s!"{g.playerName chooser} chooses a {hostKind} to attach {g.name att} to",
             #[.onObjectsChoice (.attachObjectToChosen att.id)])
    else if chooseFromPool then
      let atts := (resolveLiveObjects g env attExpr).filter (·.isOnBattlefield)
      if atts.isEmpty || !g.stillInGame ctx.controller then (g, #[])
      else if hosts.size > 1 then
        stepAttachOnePerHost g ctx.controller (hosts.map (·.id)) (atts.map (·.id)) #[] (interpCause g ctx)
      else
        let anyNum :=
          attExpr == .inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you]) &&
            toExpr == .target 0
        let attIds := atts.map (·.id)
        (g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := attIds
            prompt :=
              if anyNum then s!"may attach any number of Equipment to {g.name host}"
              else s!"may attach an Equipment to {g.name host}"
            policy := .range 0 (if anyNum then attIds.size else 1) true
            defaultPick := if anyNum then .canAttachTo host.id else .agentCanAttachTo host.id
            action := .attachEquipment host.id ctx.sourceId anyNum
            liveZone? := some .battlefield
          })
          (if anyNum then s!"{g.playerName ctx.controller} may attach any number of Equipment to {g.name host}"
           else s!"{g.playerName ctx.controller} may attach an Equipment to {g.name host}"), #[])
    else
      let isAllAttached := match attExpr with
        | .inZones _ (.all ps) => ps.any (fun | .attachedTo .. => true | _ => false)
        | .inZones _ (.attachedTo ..) => true
        | _ => false
      let atts :=
        if isAllAttached then
          (resolveObjectIds g env attExpr).filterMap fun id =>
            (g.findObject? id).filter (·.isOnBattlefield)
        else
          (resolveLiveObjects g env attExpr).filter (·.isOnBattlefield)
      if atts.isEmpty && (match attExpr, toExpr with | .target 0, .target 1 => true | _, _ => false) then
        (if ctx.targets.size ≤ 1 then g.logMsg "No Equipment was chosen"
         else g.logMsg "The Equipment won't move", #[])
      else
        (atts.foldl (fun g att =>
          match g.findObject? att.id, g.findObject? host.id with
          | some liveAtt, some liveHost =>
            if liveAtt.isOnBattlefield && liveHost.isOnBattlefield then g.attachSourceToWithExpiry liveAtt liveHost else g
          | _, _ => g) g, #[])

/-- CR 701.42a–c / 713: Exile `src` and `partner`; if both arrive in exile and are
physical non-token, non-copy cards forming `res`'s meld pair, combine them into
the melded permanent on the battlefield under their owner's control. Otherwise
both remain in exile (CR 701.42b–c, Gatherer ruling 5631). -/
def execMeldPair (g : Game) (controller : PlayerId) (src partner : GameObject)
    (res : NamedMeldCard) (cause : EventCause)
    (tapped : Bool := false) (attacking : Bool := false) : Game :=
  let (nameA, nameB) := res.frontFaceNames
  let meldedDef := res.toCardDef
  g.withBatch (some cause) fun g =>
    let (g, _) := g.move src.id .exile none (verb := some .exile) (actor := some controller) (cause := some cause)
    let (g, _) := g.move partner.id .exile none (verb := some .exile) (actor := some controller) (cause := some cause)
    match g.followMovedToZone? src.id (· == .exile),
          g.followMovedToZone? partner.id (· == .exile) with
    | some exSrc, some exPartner =>
      let srcCard := exSrc.printed
      let partnerCard := exPartner.printed
      let isValidPair :=
        !srcCard.isToken && !exSrc.isCopy &&
        !partnerCard.isToken && !exPartner.isCopy &&
        ((srcCard.name == nameA && partnerCard.name == nameB) ||
         (srcCard.name == nameB && partnerCard.name == nameA))
      if !isValidPair then g
      else
        let g := g.ceaseToExist exPartner.id (cause := some cause) (reconcileControl := false)
        let atkOpts : Array AttackTarget :=
          if attacking then g.legalEnteringAttackTargets controller else #[]
        if attacking && atkOpts.size > 1 then
          let item := EnteringAttackItem.card exSrc.id controller controller tapped false #[] []
            .putOntoBattlefield atkOpts false (some meldedDef) (some (srcCard, partnerCard))
          g.promptEnteringAttackItems #[item] (cause := some cause)
        else
          let (g, meldId) := g.move exSrc.id .battlefield (some controller)
            (tapped := tapped) (attacking := attacking && !atkOpts.isEmpty)
            (attackingTarget := atkOpts[0]?)
            (overridePrinted := some meldedDef)
            (meldCards? := some (srcCard, partnerCard))
            (cause := some cause)
          match g.findObject? meldId with
          | some melded =>
            if melded.zone == .battlefield then
              g.logMsg s!"{srcCard.name} and {partnerCard.name} meld into {meldedDef.name}"
            else g
          | none => g
    | _, _ => g

/-- Token specification for the N/N white Spirit creature token created by CR 701.63a Endure N. -/
def endureSpiritTokenSpec (n : Nat) : TokenSpec :=
  .custom {
    name? := some "Spirit"
    types := #[.creature]
    subtypes := #[.spirit]
    colors := { white := true }
    power? := some (.const (Int.ofNat n))
    toughness? := some (.const (Int.ofNat n))
    abilities := #[]
  }

/-- Execute one or more color iterations of `PermanentOp.putCounterPerColor` (e.g. Call the Spirit Dragons):
for each color in `remainingColors`, put a `kind` counter on a permanent matching `pred` of that color,
prompting when multiple candidates exist, and win the game if at least `winIf?` distinct permanents
received a counter this way (CR 614.6 / Call the Spirit Dragons ruling). -/
def stepPutCounterPerColor (g : Game) (controller : PlayerId) (pred : ObjectPred)
    (kind : CounterKind) (winIf? : Option Nat) (remainingColors : Array Color)
    (chosenDistinct : Array ObjectId) (cause : EventCause) (sourceId? : Option ObjectId) : Game :=
  let rec go (g : Game) (cols : List Color) (distinct : Array ObjectId) : Game :=
    match cols with
    | [] =>
      match winIf? with
      | some req =>
        if distinct.size >= req then
          let teamCantWin :=
            g.playerCantWin controller ||
              g.livingPlayers.any (fun pl => g.areTeammates controller pl.id && g.playerCantWin pl.id)
          if !g.over && g.stillInGame controller && !teamCantWin then
            let mates := g.livingPlayers.filter (fun pl => pl.id != controller && g.areTeammates controller pl.id)
            let winners := (#[controller] ++ mates.map (·.id)).filter (fun q => decide (q.idx < g.players.size))
            let msg := g.formatWinMessage winners (fun q hq => by
              simp only [winners, Array.mem_filter, decide_eq_true_eq] at hq
              exact hq.2)
            let g := g.revealFaceDownAtGameEnd
            (g.record (GameEvent.gameEnded g.turnNumber (.won controller) (cause := some cause))).logMsg msg
          else g
        else g
      | none => g
    | c :: rest =>
      if !g.stillInGame controller || g.over then g
      else
        let env : EvalEnv := { controller, sourceId := sourceId? }
        let cands := g.battlefield.filter fun o =>
          (g.colors o).contains c && EvalExpr.evalObjectPred g env (.live o) pred
        if cands.isEmpty then
          go g rest distinct
        else if cands.size == 1 then
          match cands[0]? with
          | none => go g rest distinct
          | some o =>
            let evBefore := g.events.size
            let g1 := g.addCounters o kind 1 (byPlayer := some controller) (cause := some cause)
            let putCounter := (g1.events.extract evBefore g1.events.size).any fun e =>
              e.countersPutInEvent.any fun (eo, k, n, _) =>
                eo.id == some o.id && k == kind && n > 0
            let distinct' :=
              if putCounter && !distinct.contains o.id then distinct.push o.id else distinct
            go g1 rest distinct'
        else
          let colorName :=
            match c with
            | .white => "white"
            | .blue => "blue"
            | .black => "black"
            | .red => "red"
            | .green => "green"
          g.beginResolutionChoice controller
            (.chooseObjects {
              candidates := cands.map (·.id)
              prompt := s!"choose a {colorName} permanent to put a {kind.oracleName} counter on"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .putCounterPerColor controller pred kind winIf? rest.toArray distinct cause sourceId?
              liveZone? := some .battlefield
              autoResolveOnSingle := true
            })
            s!"{g.playerName controller} chooses a {colorName} permanent for a {kind.oracleName} counter"
  go g remainingColors.toList chosenDistinct

/-- CR 701.35a: Detain a single permanent `o` until `controller`'s next turn: installs a
`.gameRule (.detained o.id) (.untilNextTurnOf controller)` continuous effect so `o` can't
attack or block and its activated abilities (including mana and loyalty abilities) can't
be activated until `controller`'s next turn. Non-battlefield objects (including phased-out
permanents, CR 110.1 / 702.26b) are unaffected. -/
def detainPermanent (g : Game) (controller : PlayerId) (o : GameObject)
    (cause : EventCause) : Game :=
  if !o.isOnBattlefield then g
  else
    (g.createEffect (.detainedUntilNextTurnOf o.id controller) (cause := some cause)).logMsg
      s!"{g.name o} is detained until {g.playerName controller}'s next turn"

/-- CR 701.35a: Detain every live phased-in battlefield permanent in `objs` until
`controller`'s next turn. -/
def detainPermanents (g : Game) (controller : PlayerId) (objs : Array GameObject)
    (cause : EventCause) : Game :=
  objs.foldl (fun acc o => acc.detainPermanent controller o cause) g

/-- CR 701.69a: Heal marked damage on a single permanent `o` (all marked damage when
`amount? = none`, or up to `n` marked damage when `amount? = some n`).
Non-battlefield objects (including phased-out permanents, CR 110.1 / 702.26b),
permanents with no marked damage (`damage ≤ 0`), and `amount? = some 0` are no-ops.
Works on any battlefield permanent with marked damage, including noncreature permanents
that retained marked damage after ceasing to be creatures (CR 120.6).
When `passive = true` (`"is healed"`), attributes removal to `o`'s controller (CR 701.69a).
Returns `(g', removedAmount)`. -/
def healPermanentDamage (g : Game) (o : GameObject) (amount? : Option Nat)
    (cause : EventCause) (passive : Bool := false) : Game × Nat :=
  if !o.isOnBattlefield then (g, 0)
  else
    match g.findObject? o.id with
    | none => (g, 0)
    | some cur =>
      if !cur.isOnBattlefield || cur.status.damage ≤ 0 then (g, 0)
      else
        let effCause := g.healDamageCause cur cause passive
        let curDmg : Nat := cur.status.damage.toNat
        match amount? with
        | none =>
          let g1 := g.record (GameEvent.damageMarkedCleared g.turnNumber #[cur.id] (cause := effCause))
          (g1.logMsg s!"All damage marked on {g.name cur} is healed", curDmg)
        | some 0 => (g, 0)
        | some n =>
          let rem := min curDmg n
          let g1 := g.record (GameEvent.damageMarkedRemoved g.turnNumber cur.id rem (cause := effCause))
          (g1.logMsg s!"{rem} damage marked on {g.name cur} is healed", rem)

/-- CR 701.69a: Heal marked damage across every live phased-in battlefield permanent in `objs`.
Returns `(g', healedIds, totalRemoved)`. -/
def healPermanentsDamage (g : Game) (objs : Array GameObject) (amount? : Option Nat)
    (cause : EventCause) (passive : Bool := false) : Game × Array ObjectId × Nat :=
  objs.foldl (fun (acc : Game × Array ObjectId × Nat) o =>
    let (gCur, ids, tot) := acc
    let (gNext, rem) := gCur.healPermanentDamage o amount? cause passive
    if rem > 0 then (gNext, ids.push o.id, tot + rem) else (gNext, ids, tot)) (g, #[], 0)

/-- CR 701.43a–c: Exert a single live phased-in battlefield permanent `o` as `actor`.
Objects not on the battlefield (including phased-out permanents, CR 701.43c / 702.26b) and
departed actors (CR 800.4a) cannot exert and return `(g, false)`. Otherwise records
`PermanentEvent.exerted` regardless of tapped status or prior exertions (CR 701.43b). -/
def exertPermanent (g : Game) (o : GameObject) (actor : PlayerId)
    (cause : EventCause) : Game × Bool :=
  if !o.isOnBattlefield || !g.stillInGame actor then (g, false)
  else
    match g.findObject? o.id with
    | none => (g, false)
    | some cur =>
      if !cur.isOnBattlefield then (g, false)
      else
        let g1 := g.record (GameEvent.exerted g.turnNumber (g.snapshot cur) actor (cause := cause))
        (g1.logMsg s!"{g.playerName actor} exerts {g.name cur}", true)

/-- CR 701.43a–c: Exert every live phased-in battlefield permanent in `objs` as `actor`.
Returns `(g', exertedIds)`. -/
def exertPermanents (g : Game) (objs : Array GameObject) (actor : PlayerId)
    (cause : EventCause) : Game × Array ObjectId :=
  objs.foldl (fun (acc : Game × Array ObjectId) o =>
    let (gCur, ids) := acc
    let (gNext, ok) := gCur.exertPermanent o actor cause
    if ok then (gNext, ids.push o.id) else (gNext, ids)) (g, #[])

/-- Prospective face-up battlefield representation of `handCard` entering under `ctrl`'s control
during CR 702.65a–b Aura swap legality checks (CR 303.4d,f,i / 614.12 / 712.8a). Uses a fresh
`ObjectId` so object-scoped effects on `handCard.id` do not interfere while global Layer 4/5/6
continuous effects still apply. -/
def auraSwapProbe (g : Game) (ctrl : PlayerId) (src handCard : GameObject) : GameObject :=
  { handCard with
    id := ⟨g.nextObjectId⟩
    zone := .battlefield
    controller := some ctrl
    defaultController := some ctrl
    attachedTo := src.attachedTo
    attachedToPlayer := src.attachedToPlayer
    status := { handCard.status with faceDown := false, phasedOut := false } }

/-- True when permanent `src` satisfies the source half of CR 702.65a–b Aura swap for `ctrl`:
`ctrl` is still in the game (CR 800.4a), `src` is phased-in on the battlefield (CR 702.26b),
and `ctrl` owns `src` so `src` can legally enter `ctrl`'s hand (CR 400.3 / 701.12d / 702.65b). -/
def auraSwapCanExchangeSource (g : Game) (ctrl : PlayerId) (src : GameObject) : Bool :=
  g.stillInGame ctrl && src.isOnBattlefield && src.owner == ctrl

/-- Legal permanent/object hosts for an unattached CR 702.65a Aura swap entering via CR 303.4f,
excluding `srcId` itself because `srcId` leaves the battlefield simultaneously. -/
def auraSwapUnattachedObjHosts (g : Game) (srcId : ObjectId) (probeAura : GameObject) :
    Array GameObject :=
  g.objects.filter fun h =>
    h.id != srcId && g.auraObjCanEnchant h probeAura

/-- Legal living player hosts for an unattached CR 702.65a Aura swap entering via CR 303.4f. -/
def auraSwapUnattachedPlayerHosts (g : Game) (probeAura : GameObject) : Array PlayerId :=
  g.players.filterMap fun pl =>
    if g.auraObjCanEnchantPlayer pl.id probeAura then some pl.id else none

/-- True when `probe` can legally enter attached to `(attachObj?, attachPlayer?)` (excluding
`srcId` itself, CR 303.4d,i / 702.16c / 702.65b). -/
def auraSwapProbeLegalAttachment (g : Game) (srcId : ObjectId) (probe : GameObject)
    (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId) : Bool :=
  match attachObj?, attachPlayer? with
  | some hostId, none =>
    match g.findObject? hostId with
    | some host => host.id != srcId && g.auraObjCanEnchant host probe
    | none => false
  | none, some hostP =>
    g.auraObjCanEnchantPlayer hostP probe
  | _, _ => false

/-- True when `handCard` is an Aura card in `ctrl`'s hand that can legally complete CR 702.65a–b
Aura swap with `src` (evaluated while `src` is still on the battlefield). -/
def auraSwapHandCardLegal (g : Game) (ctrl : PlayerId) (src handCard : GameObject) : Bool :=
  if !g.auraSwapCanExchangeSource ctrl src then false
  else if handCard.zone != Zone.hand ctrl || !isDiscardableCard handCard then false
  else if !g.hasSubtype handCard .aura then false
  else
    let probe := g.auraSwapProbe ctrl src handCard
    if !g.isAura probe || g.isCreature probe || g.isBattle probe || g.isInstantOrSorcery probe then
      false
    else
      match src.attachedTo, src.attachedToPlayer with
      | some hostId, _ =>
        match g.findObject? hostId with
        | some host => host.id != src.id && g.auraObjCanEnchant host probe
        | none => false
      | none, some hostP =>
        g.auraObjCanEnchantPlayer hostP probe
      | none, none =>
        !(g.auraSwapUnattachedObjHosts src.id probe).isEmpty ||
          !(g.auraSwapUnattachedPlayerHosts probe).isEmpty

/-- All Aura card IDs in `ctrl`'s hand that can legally complete CR 702.65a–b Aura swap with `src`. -/
def auraSwapCandidates (g : Game) (ctrl : PlayerId) (src : GameObject) : Array ObjectId :=
  if !g.auraSwapCanExchangeSource ctrl src then #[]
  else
    let handIds := (g.findPlayer? ctrl).map (·.hand) |>.getD #[]
    handIds.filter fun hid =>
      (g.findObject? hid).any (g.auraSwapHandCardLegal ctrl src ·)

/-- True when zone-change replacement effects (such as `StaticReplacementSpec.exileIfNotCast`)
unconditionally redirect `handCard` away from `.battlefield` (including when all competing
CR 616.1 zone-move replacement choices redirect it away from `.battlefield`), preventing the
incoming half of CR 702.65a–b Aura swap from completing. -/
def auraSwapIncomingRedirected (g : Game) (ctrl : PlayerId) (handCard : GameObject)
    (cause : EventCause) : Bool :=
  let preBf := g.battlefield
  let snap := g.snapshot handCard
  let rep := g.replaceZoneMove handCard snap .battlefield
    (verb := some .put) (actor := some ctrl)
    (preBattlefield := some preBf) (cause := some cause)
  if rep.dest != .battlefield then true
  else
    match rep.choice? with
    | some (_, choices) =>
      !choices.isEmpty && choices.all fun rid =>
        let g' := { g with replacementOrder := g.replacementOrder.push rid }
        let rep' := g'.replaceZoneMove handCard snap .battlefield
          (verb := some .put) (actor := some ctrl)
          (preBattlefield := some preBf) (cause := some cause)
        rep'.dest != .battlefield
    | none => false

/-- Complete logging and interpreter `StepOutcome` delivery after a paused outgoing
CR 702.65a Aura swap leave-battlefield replacement completes. -/
def finishAuraSwapOutgoing (g : Game) (ctrl : PlayerId) (srcName handName : String) : Game :=
  let g1 := g.logMsg s!"{g.playerName ctrl} exchanges {srcName} with {handName}"
  (g1.deliverStepOutcomeToInterp? { succeeded := true }).getD g1

/-- Complete the outgoing half of a CR 702.65a–b Aura swap after a CR 616.1 interactive ETB
replacement pause on the incoming Aura finishes: returns `srcId` to `ctrl`'s hand and delivers
`{ succeeded := true }` only when `handCardId` actually entered the battlefield
(`followMovedToZone?`), otherwise skipping the outgoing return and delivering
`{ succeeded := false }` (CR 702.65b / 701.12a). -/
def finishAuraSwap (g : Game) (ctrl : PlayerId) (srcId handCardId : ObjectId)
    (srcName handName : String) (cause : EventCause) : Game :=
  if (g.followMovedToZone? handCardId (· == .battlefield)).isSome then
    if (g.findObject? srcId).any (·.isOnBattlefield) then
      let (g1, _) := g.move srcId (.hand ctrl) none
        (verb := some .returnToHand) (actor := some ctrl) (cause := some cause)
      if g1.sbaPaused then
        g1.chainWork (.finishAuraSwapOutgoing ctrl srcName handName)
      else
        g1.finishAuraSwapOutgoing ctrl srcName handName
    else
      (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g
  else
    (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g

/-- Execute the simultaneous CR 702.65a–b / CR 701.12a,e exchange of `srcId` on the battlefield
with `handCardId` in `ctrl`'s hand attached to `(attachObj?, attachPlayer?)` inside a single
`withBatchReturn` batch. Returns `(g, some false)` with no state change when either half of the
exchange cannot be completed (CR 702.65b), `(g', some true)` when both halves complete
synchronously, or `(g', none)` when paused on a CR 616.1 replacement choice (with
`WorkStep.finishAuraSwap` / `WorkStep.finishAuraSwapOutgoing` completing the exchange and
delivering the final `StepOutcome` upon resumption). -/
def executeAuraSwap (g : Game) (ctrl : PlayerId) (srcId handCardId : ObjectId)
    (attachObj? : Option ObjectId) (attachPlayer? : Option PlayerId)
    (cause : EventCause) : Game × Option Bool :=
  match g.findObject? srcId, g.findObject? handCardId with
  | some src, some handCard =>
    if !g.auraSwapHandCardLegal ctrl src handCard then (g, some false)
    else
      let attachmentMatchesSrc : Bool :=
        match src.attachedTo, src.attachedToPlayer with
        | some hostId, _ => attachObj? == some hostId && attachPlayer?.isNone
        | none, some hostP => attachObj?.isNone && attachPlayer? == some hostP
        | none, none => true
      let probe := g.auraSwapProbe ctrl src handCard
      if !attachmentMatchesSrc || !g.auraSwapProbeLegalAttachment src.id probe attachObj? attachPlayer? ||
          g.auraSwapIncomingRedirected ctrl handCard cause then
        (g, some false)
      else
        let srcName := g.name src
        let handName := g.name handCard
        let (gTry, res) := g.withBatchReturn (some cause) fun gBatch =>
          let preBf := gBatch.battlefield
          let (g1, _) := gBatch.move handCardId .battlefield (some ctrl)
            (verb := some .put) (actor := some ctrl)
            (preBattlefield := some preBf)
            (attachedTo := attachObj?) (attachedToPlayer := attachPlayer?)
            (cause := some cause)
          if g1.sbaPaused then
            let g2 := g1.chainWork
              (.finishAuraSwap ctrl srcId handCardId srcName handName cause)
            (g2, none)
          else if (g1.followMovedToZone? handCardId (· == .battlefield)).isSome then
            let (g2, _) := g1.move srcId (.hand ctrl) none
              (verb := some .returnToHand) (actor := some ctrl) (cause := some cause)
            if g2.sbaPaused then
              let g3 := g2.chainWork
                (.finishAuraSwapOutgoing ctrl srcName handName)
              (g3, none)
            else
              (g2.logMsg s!"{g2.playerName ctrl} exchanges {srcName} with {handName}", some true)
          else
            (gBatch, some false)
        match res with
        | some false => (g, some false)
        | other => (gTry, other)
  | _, _ => (g, some false)

/-- Complete a chosen CR 702.65a Aura swap pick (`handCardId` for `srcId`): execute immediately
when `src` is attached (CR 701.12e) or has a unique legal host under CR 303.4f, or prompt `ctrl`
to choose a legal host when `src` is unattached and multiple legal hosts exist. -/
def beginAuraSwapAttachStep (g : Game) (ctrl : PlayerId) (srcId handCardId : ObjectId)
    (cause : EventCause) : Game × Array InterpCont × Option Bool :=
  match g.findObject? srcId, g.findObject? handCardId with
  | some src, some handCard =>
    if !g.auraSwapHandCardLegal ctrl src handCard then (g, #[], some false)
    else
      match src.attachedTo, src.attachedToPlayer with
      | some hostId, _ =>
        let (g1, doneOk?) := g.executeAuraSwap ctrl srcId handCardId (some hostId) none cause
        (g1, #[], doneOk?)
      | none, some hostP =>
        let (g1, doneOk?) := g.executeAuraSwap ctrl srcId handCardId none (some hostP) cause
        (g1, #[], doneOk?)
      | none, none =>
        let probe := g.auraSwapProbe ctrl src handCard
        let objHosts := g.auraSwapUnattachedObjHosts src.id probe
        let plHosts := g.auraSwapUnattachedPlayerHosts probe
        match objHosts.size, plHosts.size with
        | 0, 0 => (g, #[], some false)
        | 1, 0 =>
          match objHosts[0]? with
          | some h =>
            let (g1, doneOk?) := g.executeAuraSwap ctrl srcId handCardId (some h.id) none cause
            (g1, #[], doneOk?)
          | none => (g, #[], some false)
        | 0, 1 =>
          match plHosts[0]? with
          | some hp =>
            let (g1, doneOk?) := g.executeAuraSwap ctrl srcId handCardId none (some hp) cause
            (g1, #[], doneOk?)
          | none => (g, #[], some false)
        | _, 0 =>
          let hostIds := objHosts.map (·.id)
          let g1 := g.beginResolutionChoice ctrl
            (.chooseObjects {
              candidates := hostIds
              prompt := s!"choose a permanent for {g.name handCard} to enchant"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              autoResolveOnSingle := true
            })
            s!"{g.playerName ctrl} chooses what {g.name handCard} will enchant"
          (g1, #[.onObjectsChoice (.auraSwapAttachObj srcId handCardId cause)], none)
        | 0, _ =>
          let g1 := g.beginResolutionChoice ctrl
            (.chooseOption (.player plHosts none s!"choose a player for {g.name handCard} to enchant"))
            s!"{g.playerName ctrl} chooses a player for {g.name handCard} to enchant"
          (g1, #[.ext (.auraSwapAttachPlayer srcId handCardId cause)], none)
        | _, _ =>
          let hostIds := objHosts.map (·.id)
          let labels := objHosts.map g.name ++ plHosts.map g.playerName
          let avail := (List.range labels.size).toArray
          let prompt := String.intercalate ", "
            ((List.range labels.size).map fun i => s!"{i} = {labels[i]?.getD ""}")
          let g1 := g.beginResolutionChoice ctrl
            (.chooseOption (.mode .interp avail s!"choose what {g.name handCard} will enchant: {prompt}"))
            s!"{g.playerName ctrl} chooses what {g.name handCard} will enchant"
          (g1, #[.ext (.auraSwapAttachAny srcId handCardId hostIds plHosts cause)], none)
  | _, _ => (g, #[], some false)

@[noinline] private def execPermanentMisc (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (cause : EventCause) (op : PermanentOp) : Game × Array InterpCont :=
  match op with
  | .transform objs =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (g.transformPermanents ctx.controller (live.map (·.id)) cause, #[])
  | .unattach objs =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (live.foldl (fun g o =>
      match o.attachedTo with
      | some hostId =>
        let preUn := g
        let g := (g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId (cause := cause)))
          |>.logMsg s!"{g.name o} becomes unattached"
        g.expireWhileAttachedEffects o.id none (cause := some cause) (preState? := some preUn)
      | none =>
        match o.attachedToPlayer with
        | some hostP =>
          (g.record (GameEvent.unattachedFromPlayer g.turnNumber (g.snapshot o) hostP (cause := cause)))
            |>.logMsg s!"{g.name o} becomes unattached"
        | none => g) g, #[])
  | .meld partnerPred res tapped attacking =>
    -- CR 701.42a–c / 713 / Gatherer ruling 5630: Find all permanents matching `partnerPred`
    -- owned and controlled by `ctx.controller`. When more than one qualifies, prompt the
    -- controller to select one before exiling either object.
    match ctx.sourceId.bind g.findObject? with
    | none => (g, #[])
    | some src =>
      if !src.isOnBattlefield || src.owner != ctx.controller || !g.controlledBy src ctx.controller then
        (g, #[])
      else
        let partners := g.battlefield.filter fun o =>
          o.id != src.id && o.isOnBattlefield &&
            o.owner == ctx.controller && g.controlledBy o ctx.controller &&
            EvalExpr.evalObjectPred g env (.live o) partnerPred
        if partners.isEmpty then (g, #[])
        else if partners.size == 1 then
          match partners[0]? with
          | some partner => (execMeldPair g ctx.controller src partner res cause tapped attacking, #[])
          | none => (g, #[])
        else if !g.stillInGame ctx.controller then (g, #[])
        else
          let (nameA, nameB) := res.frontFaceNames
          let isPhysicalMeldCard (o : GameObject) : Bool :=
            !o.printed.isToken && !g.isCopyObject o &&
              (o.printed.name == nameA || o.printed.name == nameB)
          let ordered := (partners.filter isPhysicalMeldCard) ++ (partners.filter (!isPhysicalMeldCard ·))
          let partnerIds := ordered.map (·.id)
          (g.beginResolutionChoice ctx.controller
            (.chooseObjects {
              candidates := partnerIds
              prompt := s!"choose a permanent to exile and meld into {res.oracleName}"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .battlefield
            })
            s!"{g.playerName ctx.controller} chooses a permanent to exile and meld into {res.oracleName}",
           #[.onObjectsChoice (.meldWithChosen src.id res cause tapped attacking)])
  | .turnFaceUp objs none =>
    let live := (resolveLiveObjects g env objs).filter (fun o => o.isOnBattlefield && o.status.faceDown)
    (g.turnPermanentsFaceUp ctx.controller (live.map (·.id)) cause, #[])
  | .turnFaceUp objs (some ch) =>
    let live := (resolveLiveObjects g env objs).filter (fun o => o.isOnBattlefield && o.status.faceDown)
    let chooser :=
      match ch.chooser with
      | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD ctx.controller
      | _ => ctx.controller
    if live.isEmpty || !g.stillInGame chooser then (g, #[])
    else
      let (lo, hi) := evalInterpCountRange g env ch.count
      let hiEff := min hi live.size
      let loEff := min lo hiEff
      if loEff == hiEff && loEff == live.size then
        (g.turnPermanentsFaceUp chooser (live.map (·.id)) cause, #[])
      else
        let canDecline := loEff == 0
        let prompt :=
          if loEff == hiEff && loEff == 1 then "choose a face-down permanent to turn face up"
          else s!"choose {loEff} to {hiEff} face-down permanent(s) to turn face up"
        (g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := live.map (·.id)
            prompt
            policy := .range loEff hiEff canDecline
            defaultPick := if loEff > 0 then .first loEff else .first hiEff
            action := .resumeInterp
            liveZone? := some .battlefield
            autoResolveOnSingle := loEff > 0 && loEff == hiEff
          })
          s!"{g.playerName chooser} chooses a face-down permanent to turn face up",
         #[.onObjectsChoice (.turnFaceUpChosen cause)])
  | .changeRoomDoor objsExpr mode => Id.run do
    let live := (resolveLiveObjects g env objsExpr).filter fun o =>
      o.isOnBattlefield && !o.status.faceDown && (g.copiableValues o).isRoomCard
    let mut opts : Array (ObjectId × Bool × Bool × String) := #[]
    for o in live do
      let cv := g.copiableValues o
      let leftName := cv.name
      let rightName := (cv.splitFace.map (·.name)).getD cv.name
      if (mode == .unlock || mode == .lockOrUnlock) && !o.status.leftDoorUnlocked then
        opts := opts.push (o.id, false, true, s!"Unlock {leftName}")
      if (mode == .lock || mode == .lockOrUnlock) && o.status.leftDoorUnlocked then
        opts := opts.push (o.id, false, false, s!"Lock {leftName}")
      if (mode == .unlock || mode == .lockOrUnlock) && !o.status.rightDoorUnlocked then
        opts := opts.push (o.id, true, true, s!"Unlock {rightName}")
      if (mode == .lock || mode == .lockOrUnlock) && o.status.rightDoorUnlocked then
        opts := opts.push (o.id, true, false, s!"Lock {rightName}")
    if opts.isEmpty || !g.stillInGame ctx.controller then
      return (g, #[])
    else if h1 : opts.size = 1 then
      let (oid, rightDoor, toUnlock, _) := opts[0]'(by omega)
      let g1 :=
        if toUnlock then g.unlockPermanentDoor ctx.controller oid rightDoor (cause := cause)
        else g.lockPermanentDoor ctx.controller oid rightDoor (cause := cause)
      return (g1, #[])
    else
      let labels := opts.map (fun (_, _, _, lbl) => lbl)
      let rawOpts := opts.map (fun (oid, rd, tu, _) => (oid, rd, tu))
      let avail := (List.range opts.size).toArray
      let prompt := String.intercalate ", " ((List.range labels.size).map fun i => s!"{i} = {labels[i]?.getD ""}")
      let g1 := g.beginResolutionChoice ctx.controller
        (.chooseOption (.mode .interp avail s!"choose a Room door action: {prompt}"))
        s!"{g.playerName ctx.controller} chooses a Room door to lock or unlock"
      return (g1, #[.ext (.changeRoomDoorChoice rawOpts cause)])
  | .revealAndMayTurnFaceUp objsExpr creatureCardOnly =>
    let live := (resolveLiveObjects g env objsExpr).filter fun o =>
      o.isOnBattlefield && o.status.faceDown
    match live[0]? with
    | none => (g, #[])
    | some o =>
      let unmasked := g.unmaskedCopiableValues o
      let g1 := (g.record (GameEvent.revealed g.turnNumber ctx.controller #[o.id] (cause := some cause))).logMsg
        s!"{g.playerName ctx.controller} reveals {unmasked.name}"
      let canTurn :=
        (!creatureCardOnly || unmasked.types.contains .creature) &&
          !cardFaceIsInstantOrSorcery unmasked &&
          !g1.cantBeTurnedFaceUp o
      if canTurn && g1.stillInGame ctx.controller then
        let g2 := g1.beginResolutionChoice ctx.controller
          (.chooseBool s!"may turn {unmasked.name} face up, or decline"
            (defaultAns := .accept) (kind := .interp))
          s!"{g1.playerName ctx.controller} may turn {unmasked.name} face up"
        (g2, #[.ext (.revealAndMayTurnFaceUp o.id cause)])
      else
        (g1, #[])
  | .phaseOut objs _ untilSourceLeaves untilPlaneswalk =>
    let live := (resolveLiveObjects g env objs).filter (fun o => o.isOnBattlefield && !o.status.phasedOut)
    if live.isEmpty then (g, #[])
    else if untilPlaneswalk then
      let g1 := g.phaseOutPermanents live (cause := some cause)
      let g2 := live.foldl (fun acc o =>
        match acc.findObject? o.id with
        | some cur =>
          if cur.zone == .battlefield && cur.status.phasedOut then
            acc.changeObject cur.id (.phasedOutUntilPlaneswalk true)
          else acc
        | none => acc) g1
      (g2, #[])
    else if untilSourceLeaves then
      -- CR 610.4 / Out of Time / The Moment: if source is no longer on the battlefield, nothing phases out.
      match ctx.sourceId with
      | some sid =>
        if !(g.findObject? sid).any (·.isOnBattlefield) then (g, #[])
        else
          let g1 := g.phaseOutPermanents live (cause := some cause)
          let g2 := live.foldl (fun acc o =>
            match acc.findObject? o.id with
            | some cur =>
              if cur.zone == .battlefield && cur.status.phasedOut then
                acc.changeObject cur.id (.phasedOutUntilSourceLeaves (some sid))
              else acc
            | none => acc) g1
          (g2, #[])
      | none =>
        (g.phaseOutPermanents live (cause := some cause), #[])
    else
      (g.phaseOutPermanents live (cause := some cause), #[])
  | .phaseIn objs =>
    let phased : Array GameObject :=
      let fromExpr := resolveLiveObjects g env objs
      let fromExprPhased := fromExpr.filter (fun o => o.zone == .battlefield && o.status.phasedOut)
      if !fromExprPhased.isEmpty then fromExprPhased
      else
        let collectTargets (ts : Array Target) : Array GameObject :=
          ts.foldl (fun acc t =>
            match t with
            | .permanent oid =>
              match (g.findObject? oid).filter (fun o => o.zone == .battlefield && o.status.phasedOut) with
              | some o => if acc.any (·.id == o.id) then acc else acc.push o
              | none => acc
            | _ => acc) #[]
        match objs with
        | .target slot =>
          let slotTs := ctx.targetSlots[slot]?.getD #[]
          collectTargets (if !slotTs.isEmpty then slotTs else if slot == 0 then ctx.targets else #[])
        | .allTargets =>
          let allTs := if !ctx.targets.isEmpty then ctx.targets else ctx.targetSlots.foldl (· ++ ·) #[]
          collectTargets allTs
        | .stepObjects v =>
          ((env.stepOutcome? v).map (·.objects) |>.getD #[]).filterMap fun oid =>
            (g.findObject? oid).filter (fun o => o.zone == .battlefield && o.status.phasedOut)
        | .inZones _ pred =>
          g.objects.filter fun o =>
            o.zone == .battlefield && o.status.phasedOut &&
              EvalExpr.evalObjectPred g env (.live o) pred
        | _ => #[]
    (phased.foldl (fun acc o => acc.phaseIn o (cause := some cause)) g, #[])
  | .chooseCounterModify objs allowRemove allowAdd _optional =>
    let targets := resolveLiveObjects g env objs
    let g1 := targets.foldl (fun acc o =>
      match acc.findObject? o.id with
      | none => acc
      | some cur =>
        let kinds := cur.status.toCounterBag.filter (·.2 > 0)
        match kinds[0]? with
        | none => acc
        | some (k, _) =>
          let shouldAdd :=
            if allowAdd && !allowRemove then true
            else if allowRemove && !allowAdd then false
            else cur.zone == .battlefield && acc.controlledBy cur ctx.controller
          if cur.zone == .battlefield then
            if shouldAdd then
              acc.recordPutCounters cur.id k 1 (byPlayer := some ctx.controller) (cause := some cause)
            else
              acc.recordRemoveCounters cur.id k 1 (byPlayer := some ctx.controller) (cause := some cause)
          else
            let acc := acc.record (GameEvent.counters acc.turnNumber (some ctx.controller)
              (acc.snapshot cur) k 1 (removed := !shouldAdd) (cause := cause))
            let verb := if shouldAdd then "puts another" else "removes a"
            acc.logMsg s!"{acc.playerName ctx.controller} {verb} {k.oracleName} counter on {acc.name cur}") g
    (g1, #[])
  | .setAttacking objs defending =>
    match (EvalExpr.evalPlayer g env defending).find? g.stillInGame with
    | none => (g, #[])
    | some defP =>
      let live := (resolveLiveObjects g env objs).filter fun o =>
        o.isOnBattlefield && g.isCreature o && !o.status.attacking
      (live.foldl (fun acc o =>
        (acc.record (GameEvent.becameAttacking acc.turnNumber (acc.snapshot o) (.player defP) (cause := cause)))
          |>.logMsg s!"{acc.name o} is attacking {acc.playerName defP} (CR 508.4)") g, #[])
  | .setDesignation objs tag value =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (live.foldl (fun g o =>
      match tag with
      | .prepared =>
        if value then g.becomePrepared o (cause := some cause)
        else g.record (GameEvent.designation g.turnNumber (g.snapshot o) .prepared false (cause := cause))
      | .harnessed =>
        if value == o.status.harnessed then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed value (cause := cause))
          if value then g.logMsg s!"{g.name o} is harnessed" else g
      | .goaded =>
        if value then
          g.record (GameEvent.designation g.turnNumber (g.snapshot o) (.goaded ctx.controller true) true (cause := cause))
        else if o.status.goadedBy.isEmpty then g
        else
          let g' := o.status.goadedBy.foldl (fun acc goader =>
            acc.record (GameEvent.designation acc.turnNumber (acc.snapshot o) (.goaded goader false) false (cause := cause))) g
          g'.logMsg s!"{g'.name o} is no longer goaded"
      | .saddled =>
        let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .saddled value (cause := cause))
        if value then g.logMsg s!"{g.name o} becomes saddled" else g
      | .solved =>
        let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .solved value (cause := cause))
        if value then g.logMsg s!"{g.name o} becomes solved" else g
      | .suspected =>
        if value == o.status.suspected || (value && g.cantBecomeSuspected o) then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected value (cause := cause))
          if value then g.logMsg s!"{g.name o} becomes suspected"
          else g.logMsg s!"{g.name o} is no longer suspected"
      | .ringBearer =>
        if value then g.setRingBearer ctx.controller (some o.id) (cause := some cause) else g
      | .monstrous =>
        if value == o.status.monstrous then g
        else
          let snap := { g.snapshot o with monstrous := value, monstrosityX := if value then o.status.monstrosityX else none }
          let g := g.record (GameEvent.designation g.turnNumber snap (.monstrous none) value (cause := cause))
          if value then g.logMsg s!"{g.name o} becomes monstrous" else g
      | .renowned =>
        match g.findObject? o.id with
        | none => g
        | some cur =>
          if !cur.isOnBattlefield || value == cur.status.renowned then g
          else
            let snap := { g.snapshot cur with renowned := value }
            let g := g.record (GameEvent.designation g.turnNumber snap .renowned value (cause := cause))
            if value then g.logMsg s!"{g.name cur} becomes renowned" else g
      | .classLevel lvl =>
        let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) (.classLevel lvl) value (cause := cause))
        if value then g.logMsg s!"{g.name o} becomes level {lvl}" else g
      | .echoUnpaid =>
        if !value then
          -- CR 702.30a: Never clear `echoUnpaid` when the ability's controller no longer controls
          -- `o`, or when `o` came under their control during this same upkeep (e.g. stolen and
          -- stolen back in response before the trigger resolved).
          let stillControlled := g.controlledBy o ctx.controller
          let gainedDuringThisUpkeep :=
            g.step == .upkeep &&
              let upkeepStartIdx : Nat := Id.run do
                let mut i := g.events.size
                while i > 0 do
                  i := i - 1
                  if let some ev := g.events[i]? then
                    if ev.turn == g.turnNumber then
                      match ev.change with
                      | .rules (.turn (.stepBegan .upkeep _)) => return i
                      | _ => pure ()
                return g.events.size
              o.status.echoControlEventIdx.any (· ≥ upkeepStartIdx)
          if stillControlled && !gainedDuringThisUpkeep then
            g.record (GameEvent.designation g.turnNumber (g.snapshot o) .echoUnpaid false (cause := cause))
          else g
        else
          g.record (GameEvent.designation g.turnNumber (g.snapshot o) .echoUnpaid true (cause := cause))) g, #[])
  | .monstrosity objs amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let monX? : Option Nat := if amtExpr == .chosenX then some n else none
    let liveIds :=
      ((resolveLiveObjects g env objs).filter (fun o => o.isOnBattlefield && !o.status.monstrous)).map (·.id)
    (g.runMonstrosityList liveIds.toList n monX? ctx.controller cause, #[])
  | .removeFromCombat objs =>
    let live := (resolveLiveObjects g env objs).filter (fun o =>
      o.isOnBattlefield && (o.status.attacking || o.status.blocking.size > 0 || o.status.blocked))
    (live.foldl (fun g o =>
      (g.record (GameEvent.removedFromCombat g.turnNumber (g.snapshot o) (cause := cause)))
        |>.logMsg s!"{g.name o} is removed from combat (CR 506.4)") g, #[])
  | .turnFaceDown objs asCyberman =>
    -- CR 708.2 / 712.16 / Obscuring Aether ruling 124: double-faced permanents can't be turned face down.
    let live := (resolveLiveObjects g env objs).filter fun o =>
      o.isOnBattlefield && !o.status.faceDown && o.printed.otherFace.isNone
    (live.foldl (fun g o =>
      let nm := g.name o
      let g := g.record (GameEvent.turnedFaceDown g.turnNumber (g.snapshot o) (cause := cause))
      if asCyberman then
        (g.changeObject o.id (.faceDownCyberman true)).logMsg
          s!"{nm} is turned face down as a 2/2 Cyberman artifact creature (CR 708.2)"
      else
        g.logMsg s!"{nm} is turned face down (CR 708.2)") g, #[])
  | .tapOrUntap objs =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    if live.isEmpty || !g.stillInGame ctx.controller then (g, #[])
    else
      let names := String.intercalate ", " (live.toList.map g.name)
      (g.beginResolutionChoice ctx.controller
        (.chooseOption (.tapOrUntap (live.map (·.id)) cause s!"choose tap (0) or untap (1) for {names}"))
        s!"{g.playerName ctx.controller} chooses whether to tap or untap {names}", #[])
  | .attachToPlayer attExpr whoExpr atRandom =>
    let atts := (resolveLiveObjects g env attExpr).filter (fun o => o.isOnBattlefield && g.isAura o)
    let (chooser?, candidates) : Option PlayerId × Array PlayerId :=
      match whoExpr with
      | .chosenBy chooserExpr _ filter =>
        ((EvalExpr.evalPlayer g env chooserExpr).find? g.stillInGame,
         (EvalExpr.evalPlayer g env (.matching filter.relation filter.pred)).filter g.stillInGame)
      | _ =>
        ((if g.stillInGame ctx.controller then some ctx.controller else none),
         (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame)
    Id.run do
      let mut g := g
      for idx in [0:atts.size] do
        if let some att := atts[idx]? then
          if let some liveAtt := (g.findObject? att.id).filter (·.isOnBattlefield) then
            let legal := candidates.filter (fun q => g.stillInGame q && g.auraObjCanEnchantPlayer q liveAtt)
            if h1 : legal.size = 1 then
              g := g.attachAuraToPlayer liveAtt (legal[0]'(by omega)) (cause := some cause)
            else if legal.size > 1 then
              let rest := (atts.extract (idx + 1) atts.size).map (·.id)
              if atRandom then
                g := g.changes #[
                  .pending (.resolveRandom (.chooseIndex legal.size)),
                  .afterRandom (.continueInterpreter ctx.controller)]
                return (g, #[.afterRandomIndex (.attachAuraToRandomPlayer liveAtt.id legal rest whoExpr cause)])
              else if let some chooser := chooser? then
                g := g.beginResolutionChoice chooser
                  (.chooseOption (.attachAuraToPlayer liveAtt.id legal rest candidates))
                  s!"{g.playerName chooser} chooses a player to attach {g.name liveAtt} to"
                return (g, #[])
      return (g, #[])
  | .noteActivationManaType objs =>
    let abId? := g.resolvingAbility
    let noted? : Option ManaType :=
      g.events.findSomeRev? fun e =>
        match e.change, e.cause? with
        | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
          if !units.isEmpty && (abId?.any (fun aid => forObj == some aid || oid? == some aid)) then
            units[0]?.map (·.mana)
          else none
        | .rules (.player (.manaSpent _ units forObj)), _ =>
          if !units.isEmpty && abId?.any (fun aid => forObj == some aid) then
            units[0]?.map (·.mana)
          else none
        | _, _ => none
    match noted? with
    | none => (g, #[])
    | some mt =>
      let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      (live.foldl (fun g o =>
        (g.record (GameEvent.notedManaType g.turnNumber (g.snapshot o) mt (cause := cause)))
          |>.logMsg s!"{g.name o} notes {toString mt}") g, #[])
  | .assimilate objs choice? linkToSource =>
    -- CR 701.72a–b: Assimilate a permanent on the battlefield (gain control + +1/+1 counter + Borg artifact creature)
    -- or a permanent card in another zone (put onto battlefield under your control with a +1/+1 counter; Borg artifact creature).
    let raw := resolveLiveObjects g env objs
    match choice? with
    | none => (execAssimilateObjects g ctx (raw.map (·.id)) linkToSource cause, #[])
    | some ch =>
      match resolveLivingMoveChooser g env ctx ch.chooser with
      | none => (g, #[])
      | some chooser =>
      let cands :=
        match ch.filter? with
        | some fp => raw.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => raw
      let (lo, hi) := evalInterpCountRange g env ch.count
      if cands.isEmpty || hi == 0 then (g, #[])
      else if cands.size ≤ lo then
        (execAssimilateObjects g ctx (cands.map (·.id)) linkToSource cause, #[])
      else
        let hiEff := min hi cands.size
        let canDecline := lo == 0
        let prompt :=
          if canDecline then s!"may assimilate up to {hiEff} object(s), or decline"
          else if lo == hiEff then s!"choose {lo} object(s) to assimilate"
          else s!"choose {lo} to {hiEff} object(s) to assimilate"
        (g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := cands.map (·.id)
            prompt
            policy := .range lo hiEff canDecline
            defaultPick := if lo > 0 then .first lo else .first hiEff
            action := .resumeInterp
            liveZone? := uniformLiveZone chooser cands
            autoResolveOnSingle := lo > 0 && lo == hiEff
          })
          s!"{g.playerName chooser} chooses object(s) to assimilate",
         #[.onObjectsChoice (.assimilateObjects linkToSource cause)])
  | .reselectAttackTarget objs optional =>
    if !g.stillInGame ctx.controller then (g, #[])
    else
      let live := (resolveLiveObjects g env objs).filter fun o =>
        if !o.isOnBattlefield || !o.status.attacking then false
        else
          let attCtrl := (g.controllerOf o).getD o.owner
          !(g.livingOpponents attCtrl).isEmpty
      match live[0]? with
      | none => (g, #[])
      | some first =>
        (g.beginResolutionChoice ctx.controller
          (.chooseOption (.attackTarget (live.map (·.id)) optional (some cause)))
          s!"{g.playerName ctx.controller} may reselect what {g.name first} is attacking", #[])
  | .setAttackTarget attackersExpr targetPlayerExpr =>
    let tgtP? := (EvalExpr.evalPlayer g env targetPlayerExpr).find? g.stillInGame
    match tgtP? with
    | none => (g, #[])
    | some tgtP =>
      let live := (resolveLiveObjects g env attackersExpr).filter fun o =>
        if !o.isOnBattlefield || !o.status.attacking then false
        else
          let attCtrl := (g.controllerOf o).getD o.owner
          attCtrl != tgtP && !g.areTeammates attCtrl tgtP
      let g1 := live.foldl (fun g o =>
        let snap := { g.snapshot o with attacking := true, attackingTarget := some (.player tgtP) }
        (g.record (GameEvent.becameAttacking g.turnNumber snap (.player tgtP) (cause := cause))).logMsg
          s!"{g.name o} is now attacking {g.playerName tgtP}") g
      (g1, #[])
  | .indicate objs =>
    let live := resolveLiveObjects g env objs
    let names := String.intercalate ", " (live.toList.map g.name)
    (if names.isEmpty then g else g.logMsg s!"{g.playerName ctx.controller} indicates {names}", #[])
  | .writeTypeToBuddyList objs =>
    let live := resolveLiveObjects g env objs
    match live[0]? with
    | none => (g, #[])
    | some o =>
      let cSubs := (g.subtypes o).filter (·.isCreatureType)
      let curList := (g.findPlayer? ctx.controller).map (·.buddyList) |>.getD #[]
      let missing := cSubs.filter (!curList.contains ·)
      let cands := if missing.isEmpty then cSubs else missing
      if cands.isEmpty then (g, #[])
      else if cands.size == 1 then
        match cands[0]? with
        | some sub =>
          ((g.changePlayer ctx.controller (.addBuddyListType sub)).logMsg
            s!"{g.playerName ctx.controller} writes {sub.englishName} on their buddy list", #[])
        | none => (g, #[])
      else
        (g.beginResolutionChoice ctx.controller
          (.chooseOption (.subtype cands true "choose a creature type to write on your buddy list"
            (writeToBuddyList := true)))
          s!"{g.playerName ctx.controller} chooses one of {g.name o}'s creature types to write on their buddy list", #[])
  | .becomeBlockedBy attackersExpr blockerExpr =>
    let atks := (resolveLiveObjects g env attackersExpr).filter (fun o => o.isOnBattlefield && o.status.attacking)
    let blks := (resolveLiveObjects g env blockerExpr).filter (·.isOnBattlefield)
    let g1 := blks.foldl (fun g blk =>
      atks.foldl (fun g atk =>
        let g := g.changeObject atk.id (.blocked true)
        let curBlk := (g.findObject? blk.id).map (·.status.blocking) |>.getD #[]
        let nextBlk := if curBlk.contains atk.id then curBlk else curBlk.push atk.id
        (g.changeObject blk.id (.blocking nextBlk)).logMsg
          s!"{g.name atk} becomes blocked by {g.name blk}") g) g
    (g1, #[])
  | .hostAtRealm creatureExpr realmExpr =>
    let creas := (resolveLiveObjects g env creatureExpr).filter (·.isOnBattlefield)
    let realms := (resolveLiveObjects g env realmExpr).filter (·.isOnBattlefield)
    let g1 :=
      match creas[0]?, realms[0]? with
      | some c, some r =>
        (g.changeObject c.id (.hostedAt (some r.id))).logMsg
          s!"{g.name c} is hosted at {g.name r}"
      | _, _ => g
    (g1, #[])
  | .swapEquipmentWithHand equipExpr =>
    let equips := (resolveLiveObjects g env equipExpr).filter (·.isOnBattlefield)
    let g1 :=
      match equips[0]? with
      | none => g
      | some eq =>
        let handIds := (g.findPlayer? ctx.controller).map (·.hand) |>.getD #[]
        let handEq? := handIds.findSome? fun hid =>
          (g.findObject? hid).filter (fun o => g.hasSubtype o .equipment)
        match handEq? with
        | none => g
        | some hEq =>
          let prevHost? := eq.attachedTo
          let (g, _) := g.move eq.id (.hand eq.owner) none (verb := some .returnToHand) (actor := some ctx.controller) (cause := some cause)
          let (g, _) := g.move hEq.id .battlefield (some ctx.controller) (verb := some .put) (actor := some ctx.controller) (cause := some cause)
          match g.followMovedToZone? hEq.id (· == .battlefield), prevHost? with
          | some newEq, some hostId =>
            match g.findObject? hostId with
            | some host =>
              if newEq.isOnBattlefield && host.isOnBattlefield then
                g.attachSourceTo newEq host (cause := some cause)
              else g
            | none => g
          | _, _ => g
    (g1, #[])
  | .swapAuraWithHand auraExpr =>
    let srcs := (resolveLiveObjects g env auraExpr).filter (g.auraSwapCanExchangeSource ctx.controller)
    match srcs[0]? with
    | none => (g, #[])
    | some src =>
      let cands := g.auraSwapCandidates ctx.controller src
      if cands.isEmpty then (g, #[])
      else
        let g1 := g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := cands
            prompt := s!"may exchange {g.name src} with an Aura card in your hand (choose a card or decline)"
            policy := .range 0 1 false
            defaultPick := .decline
            action := .resumeInterp
            liveZone? := some .hand
          })
          s!"{g.playerName ctx.controller} may exchange {g.name src} with an Aura card in their hand"
        (g1, #[.onObjectsChoice (.auraSwapPick src.id cause)])
  | .spellEntersWithCounters spellExpr counters count? =>
    let spells := (resolveLiveObjects g env spellExpr).filter (·.zone == .stack)
    -- Evaluate `count?` at resolution time using LKI if the source already left the battlefield
    -- (Communal Brewing, BLC rulings 9530 & 9638).
    let amt : Nat :=
      match count? with
      | some ve => (EvalExpr.evalValue g env ve).toNat
      | none => 1
    if amt == 0 then (g, #[])
    else
      let g1 := spells.foldl (fun g sp =>
        let prev := sp.spellCopyEnterMods?.getD {}
        let extra := counters.map fun k => (k, ValueExpr.const (Int.ofNat amt))
        let next : EnterMods := { prev with counters := prev.counters ++ extra }
        (g.changeObject sp.id (.spellCopyEnterMods (some next))).logMsg
          s!"{g.name sp} will enter with additional counters") g
      (g1, #[])
  | .shareKeywords fromScope toObjs kws durExpr =>
    let dur := (EvalExpr.evalDuration g env durExpr).getD .untilEndOfTurn
    let sources := resolveLiveObjects g env fromScope.toExpr
    let targets := (resolveLiveObjects g env toObjs).filter (·.isOnBattlefield)
    let toGrant : Array KeywordAbility := Id.run do
      let mut acc : Array KeywordAbility := #[]
      for src in sources do
        for kw in g.currentKeywords src do
          if kws.any (fun tag => kw.matchesTag tag) && !acc.contains kw then
            acc := acc.push kw
      return acc
    if toGrant.isEmpty || targets.isEmpty then (g, #[])
    else
      (g.createEffect
        (.layered (.objects (targets.map (·.id))) (.abilities { keywords := toGrant } .none) dur)
        (cause := some cause)
        |>.logMsg s!"Creatures gain {KeywordAbility.joinedAnd toGrant}", #[])
  | .regenerate objs =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (live.foldl (fun g o =>
      (g.record (GameEvent.regenerationShieldAdded g.turnNumber (g.snapshot o) (cause := cause)))
        |>.logMsg s!"{g.name o} gains a regeneration shield") g, #[])
  | .detain objs =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (g.detainPermanents ctx.controller live cause, #[])
  | .evolve objExpr =>
    let live := (resolveLiveObjects g env objExpr).filter (·.isOnBattlefield)
    match live[0]? with
    | none =>
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", #[])
    | some o =>
      let evIdxBefore := g.events.size
      let g := g.withBatch (some cause) fun g =>
        let g := g.addPlusOnePlusOneTo o 1 (byPlayer := some ctx.controller) (cause := some cause)
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          g.chainWork (.finishEvolve o.id ctx.controller evIdxBefore cause)
        else
          g.finishEvolve o.id ctx.controller evIdxBefore cause
      (g, #[])
  | .train objExpr =>
    let live := (resolveLiveObjects g env objExpr).filter (·.isOnBattlefield)
    match live[0]? with
    | none =>
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", #[])
    | some o =>
      let evIdxBefore := g.events.size
      let g := g.withBatch (some cause) fun g =>
        let g := g.addPlusOnePlusOneTo o 1 (byPlayer := some ctx.controller) (cause := some cause)
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          g.chainWork (.finishTrain o.id ctx.controller evIdxBefore cause)
        else
          g.finishTrain o.id ctx.controller evIdxBefore cause
      (g, #[])
  | .mentor objExpr =>
    let live := (resolveLiveObjects g env objExpr).filter (·.isOnBattlefield)
    match live[0]? with
    | none => (g, #[])
    | some o =>
      let mentorSnap? : Option EventObject :=
        (ctx.sourceId.bind g.findObject?).map g.snapshot |>.orElse fun _ => ctx.sourceSnapshot
      let g := g.withBatch (some cause) fun g =>
        let g := g.addPlusOnePlusOneTo o 1 (byPlayer := some ctx.controller) (cause := some cause)
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          g.chainWork (.finishMentor ctx.sourceId mentorSnap? o.id ctx.controller cause)
        else
          g.finishMentor ctx.sourceId mentorSnap? o.id ctx.controller cause
      (g, #[])
  | .earthbend landExpr countersExpr =>
    -- CR 701.66a–b: Target land you control becomes a 0/0 land creature with haste
    -- in addition to its other types, put N +1/+1 counters on it, create a one-shot
    -- delayed trigger returning it tapped under your control when it dies or is exiled,
    -- and record a `.earthbend` bending event.
    let live := (resolveLiveObjects g env landExpr).filter (·.isOnBattlefield)
    if live.isEmpty || !g.stillInGame ctx.controller then (g, #[])
    else
      let n := (EvalExpr.evalValue g env countersExpr).toNat
      let g := g.withBatch (some cause) fun g => Id.run do
        let mut g := g
        for o in live do
          if let some cur := g.findObject? o.id then
            if cur.isOnBattlefield then
              let oName := g.name cur
              g := g.createEffect (.layered (.objects #[cur.id]) (.types .add #[.creature] #[] #[]) .indefinite)
                (cause := some cause)
              g := g.createEffect (.layered (.objects #[cur.id]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
                (cause := some cause)
              g := g.createEffect (.layered (.objects #[cur.id]) (.ptSet 0 0) .indefinite)
                (cause := some cause)
              if n > 0 then
                g := g.addPlusOnePlusOneTo cur n (byPlayer := some ctx.controller) (cause := some cause)
              let returnPat : TriggerPattern :=
                .or
                  (.zoneChange (.sameAs .this) .battlefield .graveyard none none none)
                  (.zoneChange (.sameAs .this) .battlefield .exile none none none)
              let returnEff : Effect := {
                body := .moveZone .triggerSubject (.battlefield .controller) .put { tapped := true }
              }
              let dt : DelayedTrigger := {
                controller := ctx.controller
                source := some cur
                kind := .generic returnPat .perOccurrence none returnEff true .indefinite #[] #[]
                cause := cause
              }
              g := g.registerDelayedTrigger dt
              g := g.logMsg s!"{g.playerName ctx.controller} earthbends {n} on {oName}"
        g := g.record (GameEvent.bent g.turnNumber ctx.controller .earthbend cause)
        return g
      (g, #[])
  | .cumulativeUpkeep unitCost =>
    -- CR 702.24a: Put an age counter on this permanent if it is still on the battlefield,
    -- then offer to pay `unitCost` for each age counter on it or sacrifice it.
    match (resolveLiveObjects g env .this).find? (·.isOnBattlefield) with
    | none => (g, #[])
    | some cur =>
      let (g1, cs) := g.withBatchReturn (some cause) fun g =>
        execCounterOpStep g ctx #[cur.id] (.put .age (.const 1)) cause
      if g1.sbaPaused || g1.pending != .none || !cs.isEmpty then
        (g1, #[.afterCumulativeUpkeepAgeCounter cur.id unitCost cause] ++ cs)
      else
        execCumulativeUpkeepAfterAgeCounter g1 cur.id unitCost
  | .endure objs amt =>
    -- CR 701.63a–b: If N is 0, nothing happens (no prompt, no counters, no Spirit token).
    -- Otherwise, the permanent's controller chooses to put N +1/+1 counters on it
    -- or create an N/N white Spirit creature token. If the permanent isn't on the
    -- battlefield or can't have N +1/+1 counters put on it (CR 701.63a / 122.4),
    -- its controller creates the Spirit token instead.
    let n := (EvalExpr.evalValue g env amt).toNat
    if n == 0 then (g, #[])
    else
      let spiritSpec := endureSpiritTokenSpec n
      let liveBf := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      match liveBf[0]? with
      | some cur =>
        let ctrl := (g.controllerOf cur).getD ctx.controller
        if !g.stillInGame ctrl then (g, #[])
        else if !g.cantPutCountersOn cur .plusOnePlusOne n then
          (g.beginResolutionChoice ctrl
            (.chooseOption (.endure cur.id ctrl n cause))
            s!"{g.playerName ctrl} chooses whether {g.name cur} endures {n} with +1/+1 counters or a Spirit token",
           #[])
        else
          let g1 := g.makeTokenSpecBatched ctrl spiritSpec 1 0 #[] (some cause)
          (g1, #[])
      | none =>
        let lkiCtrl :=
          match objs with
          | .this => (ctx.sourceSnapshot.bind (·.controller)).getD ctx.controller
          | .triggerSubject =>
            (ctx.triggerSubjectSnapshot.bind (·.controller)).getD ctx.controller
          | _ => ctx.controller
        if !g.stillInGame lkiCtrl then (g, #[])
        else
          let g1 := g.makeTokenSpecBatched lkiCtrl spiritSpec 1 0 #[] (some cause)
          (g1, #[])
  | .putCounterPerColor pred kind winIf? =>
    (stepPutCounterPerColor g ctx.controller pred kind winIf?
      #[.white, .blue, .black, .red, .green] #[] cause ctx.sourceId, #[])
  | .exploit =>
    -- CR 702.110a: "When this creature enters, you may sacrifice a creature."
    let liveThis := (resolveLiveObjects g env .this).find? (·.isOnBattlefield)
    let srcId : ObjectId := (liveThis.map (·.id)).orElse (fun _ => ctx.sourceId) |>.getD noSourceSentinelId
    let srcSnap : EventObject :=
      (liveThis.map g.snapshot).orElse (fun _ => ctx.sourceSnapshot) |>.getD default
    let cands : Array ObjectId :=
      ((g.creaturesControlledBy ctx.controller).filter fun o =>
        !g.cantSacrificeObject ctx.controller o (causeCtrl? := some ctx.controller)).map (·.id)
    if cands.isEmpty || !g.stillInGame ctx.controller then
      (g, #[])
    else
      let g1 := g.beginResolutionChoice ctx.controller
        (.chooseObjects {
          candidates := cands
          prompt := "may sacrifice a creature (exploit), or decline"
          policy := .range 0 1 true
          defaultPick := .decline
          action := .resumeInterp
          acceptSacrificeAlias := true
          liveZone? := some .battlefield
        })
        s!"{g.playerName ctx.controller} may sacrifice a creature (exploit)"
      (g1, #[.onObjectsChoice (.exploitSacrifice srcId srcSnap ctx.controller cause)])
  | .pairSoulbond subjectExpr? =>
    -- CR 702.95a: Pair this creature with another unpaired creature you control.
    match (resolveLiveObjects g env .this).find? (·.isOnBattlefield) with
    | none => (g, #[])
    | some a =>
      if !g.stillInGame ctx.controller || !g.isCreature a || !g.controlledBy a ctx.controller ||
          a.status.pairedWith.isSome then
        (g, #[])
      else
        match subjectExpr? with
        | some subjExpr =>
          match (resolveLiveObjects g env subjExpr).find? (fun b =>
              b.isOnBattlefield && b.id != a.id && g.isCreature b &&
                g.controlledBy b ctx.controller && b.status.pairedWith.isNone) with
          | none => (g, #[])
          | some b =>
            let g1 := g.beginResolutionChoice ctx.controller
              (.chooseBool s!"pair {g.name a} with {g.name b} (soulbond), or decline"
                (defaultAns := .accept) (kind := .interp))
              s!"{g.playerName ctx.controller} may pair {g.name a} with {g.name b} (soulbond)"
            (g1, #[.afterSoulbondPair a.id b.id cause])
        | none =>
          let cands :=
            ((g.creaturesControlledBy ctx.controller).filter fun b =>
              b.id != a.id && b.status.pairedWith.isNone).map (·.id)
          if cands.isEmpty then (g, #[])
          else if h1 : cands.size = 1 then
            let bId := cands[0]'(by omega)
            let bName := ((g.findObject? bId).map g.name).getD "a creature"
            let g1 := g.beginResolutionChoice ctx.controller
              (.chooseBool s!"pair {g.name a} with {bName} (soulbond), or decline"
                (defaultAns := .accept) (kind := .interp))
              s!"{g.playerName ctx.controller} may pair {g.name a} with {bName} (soulbond)"
            (g1, #[.afterSoulbondPair a.id bId cause])
          else
            let g1 := g.beginResolutionChoice ctx.controller
              (.chooseObjects {
                candidates := cands
                prompt := s!"may choose an unpaired creature to pair with {g.name a} (soulbond), or decline"
                policy := .range 0 1 true
                defaultPick := .first 1
                action := .resumeInterp
                liveZone? := some .battlefield
              })
              s!"{g.playerName ctx.controller} may choose a creature to pair with {g.name a} (soulbond)"
            (g1, #[.onObjectsChoice (.soulbondPairChosen a.id cause)])
  | .moveAuraToAnotherSameController auraExpr =>
    -- Simic Guildmage ({1}{U}): move target Aura to another permanent with the same controller
    -- as the permanent it's currently attached to, provided the Aura can legally enchant it
    -- (Ruling 12108).
    match (resolveLiveObjects g env auraExpr).find? (fun o => o.isOnBattlefield && g.hasSubtype o .aura) with
    | none => (g, #[])
    | some aura =>
      match aura.attachedTo.bind g.findObject? with
      | none => (g, #[])
      | some host =>
        if !host.isOnBattlefield then (g, #[])
        else
          let hostCtrl := (g.controllerOf host).getD host.owner
          let cands := g.battlefield.filter fun cand =>
            cand.id != host.id && g.controlledBy cand hostCtrl && g.auraObjCanEnchant cand aura
          if cands.isEmpty then
            (g, #[])
          else if h1 : cands.size = 1 then
            (g.attachSourceTo aura (cands[0]'(by omega)) (cause := some cause), #[])
          else if !g.stillInGame ctx.controller then
            (g, #[])
          else
            let g1 := g.beginResolutionChoice ctx.controller
              (.chooseObjects {
                candidates := cands.map (·.id)
                prompt := s!"choose another permanent controlled by {g.playerName hostCtrl} to attach {g.name aura} to"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .moveAuraToAnotherSameController aura.id cause
                liveZone? := some .battlefield
                autoResolveOnSingle := true
              })
              s!"{g.playerName ctx.controller} chooses another permanent to attach {g.name aura} to"
            (g1, #[])
  | .setTapped .. | .modifyCounters .. | .attach .. | .removeAllCountersFromTarget .. | .removeCountersFromTarget .. | .healDamage .. | .exert .. => (g, #[])

def execPermanent (g : Game) (ctx : InterpCtx) (op : PermanentOp) :
    Game × Option StepOutcome × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .removeAllCountersFromTarget slot =>
    let slotTargets := ctx.targetSlots[slot]?.getD #[]
    let (g1, totalRemoved, affObjs, affPlayers) :=
      slotTargets.foldl (fun (acc : Game × Nat × Array ObjectId × Array PlayerId) t =>
        let (g, tot, objs, pls) := acc
        match t with
        | .permanent oid =>
          match g.findObject? oid with
          | some o =>
            if o.isOnBattlefield && o.status.hasCounters then
              let bag := o.status.toCounterBag.filter fun (k, cnt) =>
                cnt > 0 && !g.cantRemoveCounterFrom o k
              let (g', rem) := bag.foldl (fun (a : Game × Nat) (k, cnt) =>
                let (gCur, n) := a
                let gNext := gCur.recordRemoveCounters o.id k cnt
                  (byPlayer := some ctx.controller) (cause := some cause)
                (gNext, n + cnt)) (g, 0)
              (g', tot + rem, objs.push o.id, pls)
            else (g, tot, objs, pls)
          | none => (g, tot, objs, pls)
        | .player pid =>
          if g.stillInGame pid then
            let bag : CounterBag :=
              match g.findPlayer? pid with
              | some pl => pl.counters.filter fun (_, cnt) => cnt > 0
              | none => #[]
            let (g', rem) := bag.foldl (fun (a : Game × Nat) (k, cnt) =>
              let (gCur, n) := a
              let gNext := (gCur.record (GameEvent.playerCounters gCur.turnNumber pid k (.removed cnt)
                (byPlayer := some ctx.controller) (cause := cause)))
                |>.logMsg s!"{gCur.playerName pid} loses {k.countersPhrase cnt}"
              (gNext, n + cnt)) (g, 0)
            (g', tot + rem, objs, pls.push pid)
          else (g, tot, objs, pls)
        | .card _ => (g, tot, objs, pls)) (g, 0, #[], #[])
    let ov : StepOutcome := {
      objects := affObjs
      players := affPlayers
      countersChanged := Int.ofNat totalRemoved
      succeeded := totalRemoved > 0
    }
    (g1, some ov, #[])
  | .removeCountersFromTarget slot kind? countRange =>
    let amt? : Option Nat :=
      match countRange with
      | .exact v | .upTo v | .between _ v => some (EvalExpr.evalValue g env v).toNat
      | .anyNumber => none
    if amt? == some 0 then
      (g, some { succeeded := false }, #[])
    else
      let slotTargets := ctx.targetSlots[slot]?.getD #[]
      let (g1, totalRemoved, affObjs, affPlayers) :=
        slotTargets.foldl (fun (acc : Game × Nat × Array ObjectId × Array PlayerId) t =>
          let (g, tot, objs, pls) := acc
          match t with
          | .permanent oid =>
            match g.findObject? oid with
            | some o =>
              if o.isOnBattlefield && o.status.hasCounters then
                let bag := o.status.toCounterBag.filter fun (k, cnt) =>
                  cnt > 0 && kind?.all (· == k) && !g.cantRemoveCounterFrom o k
                let (g', rem, _) := bag.foldl (fun (a : Game × Nat × Option Nat) (k, cnt) =>
                  let (gCur, removed, left?) := a
                  match left? with
                  | some 0 => (gCur, removed, some 0)
                  | some left =>
                    let take := min cnt left
                    let gNext := gCur.recordRemoveCounters o.id k take
                      (byPlayer := some ctx.controller) (cause := some cause)
                    (gNext, removed + take, some (left - take))
                  | none =>
                    let gNext := gCur.recordRemoveCounters o.id k cnt
                      (byPlayer := some ctx.controller) (cause := some cause)
                    (gNext, removed + cnt, none)) (g, 0, amt?)
                (g', tot + rem, if rem > 0 then objs.push o.id else objs, pls)
              else (g, tot, objs, pls)
            | none => (g, tot, objs, pls)
          | .player pid =>
            if g.stillInGame pid then
              let bag : CounterBag :=
                match g.findPlayer? pid with
                | some pl => pl.counters.filter fun (k, cnt) => cnt > 0 && kind?.all (· == k)
                | none => #[]
              let (g', rem, _) := bag.foldl (fun (a : Game × Nat × Option Nat) (k, cnt) =>
                let (gCur, removed, left?) := a
                match left? with
                | some 0 => (gCur, removed, some 0)
                | some left =>
                  let take := min cnt left
                  let gNext := (gCur.record (GameEvent.playerCounters gCur.turnNumber pid k (.removed take)
                    (byPlayer := some ctx.controller) (cause := cause)))
                    |>.logMsg s!"{gCur.playerName pid} loses {k.countersPhrase take}"
                  (gNext, removed + take, some (left - take))
                | none =>
                  let gNext := (gCur.record (GameEvent.playerCounters gCur.turnNumber pid k (.removed cnt)
                    (byPlayer := some ctx.controller) (cause := cause)))
                    |>.logMsg s!"{gCur.playerName pid} loses {k.countersPhrase cnt}"
                  (gNext, removed + cnt, none)) (g, 0, amt?)
              (g', tot + rem, objs, if rem > 0 then pls.push pid else pls)
            else (g, tot, objs, pls)
          | .card _ => (g, tot, objs, pls)) (g, 0, #[], #[])
      let ov : StepOutcome := {
        objects := affObjs
        players := affPlayers
        countersChanged := Int.ofNat totalRemoved
        succeeded := totalRemoved > 0
      }
      (g1, some ov, #[])
  | .setTapped objs tapped choice? =>
    let (g1, cs) := execPermanentSetTapped g ctx env cause objs tapped choice?
    let ov? : Option StepOutcome :=
      if choice?.any (·.count == .anyNumber) then some { succeeded := true } else none
    (g1, ov?, cs)
  | .modifyCounters (.moveAll fromExpr kind?) objs none =>
    -- CR 122.5 (Black Panther rulings 7–9): moving counters from a permanent onto
    -- itself is a no-op; `countersChanged` equals the counters removed from the
    -- source (not counting any extra counters added by replacement effects on the destination).
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    match live[0]?, (resolveLiveObjects g env fromExpr)[0]? with
    | some cur, some src =>
      if src.id != cur.id && src.isOnBattlefield && src.status.hasCounters then
        let bag := movableCounterBag g src cur kind?
        let removedCount := bag.foldl (fun acc (_, c) => acc + c) 0
        if removedCount == 0 then
          (g, none, #[])
        else
          let (g1, cs) := g.withBatchReturn (some cause) fun g =>
            execCounterOpStep g ctx #[cur.id] (.moveAll fromExpr kind?) cause
          let ov : StepOutcome := {
            objects := #[src.id, cur.id]
            countersChanged := Int.ofNat removedCount
            succeeded := true
          }
          (g1, some ov, cs)
      else
        (g, none, #[])
    | _, _ => (g, none, #[])
  | .modifyCounters mode objs choice? =>
    let (g1, cs) := execPermanentModifyCounters g ctx env cause mode objs choice?
    (g1, none, cs)
  | .attach attExpr toExpr chooseFromPool =>
    let (g1, cs) := execPermanentAttach g ctx env attExpr toExpr chooseFromPool
    (g1, none, cs)
  | .healDamage objs amount? passive =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    let evalAmt? : Option Nat := amount?.map fun v => (EvalExpr.evalValue g env v).toNat
    let (g1, healedIds, _) := g.healPermanentsDamage live evalAmt? cause passive
    let ov : StepOutcome := {
      objects := healedIds
      succeeded := !healedIds.isEmpty
    }
    (g1, some ov, #[])
  | .exert objs actor? =>
    let (g1, exertedIds) :=
      match actor? with
      | none =>
        let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
        if live.isEmpty then (g, #[])
        else g.withBatchReturn (some cause) fun g => g.exertPermanents live ctx.controller cause
      | some who =>
        let actors := (EvalExpr.evalPlayer g env who).filter g.stillInGame
        if actors.isEmpty then (g, #[])
        else g.withBatchReturn (some cause) fun g =>
          actors.foldl (fun (acc : Game × Array ObjectId) actor =>
            let (gCur, ids) := acc
            let envA : EvalEnv := { env with triggerPlayers := #[(.actor, actor)] ++ env.triggerPlayers }
            let live := (resolveLiveObjects gCur envA objs).filter (·.isOnBattlefield)
            let (gNext, exIds) := gCur.exertPermanents live actor cause
            (gNext, ids ++ exIds)) (g, #[])
    let ov : StepOutcome := {
      objects := exertedIds
      succeeded := !exertedIds.isEmpty
    }
    (g1, some ov, #[])
  | other =>
    let (g1, cs) := execPermanentMisc g ctx env cause other
    (g1, none, cs)

/-- CR 701.69a / 110.1 / 120.6 / 702.26b: Executing `PermanentOp.healDamage objs amount? passive`
resolves live phased-in battlefield permanents from `objs`, evaluates `amount?` once (clamping
negative values to `0` per CR 107.1b), heals marked damage via `Game.healPermanentsDamage`
(attributing passive `"is healed"` removals to each permanent's controller), and returns a
`StepOutcome` recording the healed permanent IDs and `succeeded := !healedIds.isEmpty`. -/
theorem execPermanent_healDamage (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (amount? : Option ValueExpr) (passive : Bool) :
    execPermanent g ctx (.healDamage objs amount? passive) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      let evalAmt? : Option Nat := amount?.map fun v => (EvalExpr.evalValue g env v).toNat
      let (g1, healedIds, _) := g.healPermanentsDamage live evalAmt? cause passive
      (g1, some { objects := healedIds, succeeded := !healedIds.isEmpty }, #[]) := rfl

/-- CR 701.43a–c / 110.1 / 702.26b: Executing `PermanentOp.exert objs actor?` exerts each
live phased-in battlefield permanent resolved from `objs` as `ctx.controller` (when `actor? = none`)
or as each living player matching `actor?` inside a single batch, returning a `StepOutcome`
recording the exerted permanent IDs and `succeeded := !exertedIds.isEmpty`. -/
theorem execPermanent_exert (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (actor? : Option PlayerExpr) :
    execPermanent g ctx (.exert objs actor?) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let (g1, exertedIds) :=
        match actor? with
        | none =>
          let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
          if live.isEmpty then (g, #[])
          else g.withBatchReturn (some cause) fun g => g.exertPermanents live ctx.controller cause
        | some who =>
          let actors := (EvalExpr.evalPlayer g env who).filter g.stillInGame
          if actors.isEmpty then (g, #[])
          else g.withBatchReturn (some cause) fun g =>
            actors.foldl (fun (acc : Game × Array ObjectId) actor =>
              let (gCur, ids) := acc
              let envA : EvalEnv := { env with triggerPlayers := #[(.actor, actor)] ++ env.triggerPlayers }
              let live := (resolveLiveObjects gCur envA objs).filter (·.isOnBattlefield)
              let (gNext, exIds) := gCur.exertPermanents live actor cause
              (gNext, ids ++ exIds)) (g, #[])
      (g1, some { objects := exertedIds, succeeded := !exertedIds.isEmpty }, #[]) := rfl

/-- CR 701.64a–b: Executing `PermanentOp.setDesignation objs .harnessed value` filters
resolved live objects to phased-in battlefield permanents (`isOnBattlefield`), skipping any
object whose `status.harnessed` already equals `value` and otherwise recording
`GameEvent.designation ... .harnessed value` (and logging `"<name> is harnessed"` when
`value = true`). -/
theorem execPermanent_setDesignation_harnessed (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool) :
    execPermanent g ctx (.setDesignation objs .harnessed value) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      (live.foldl (fun g o =>
        if value == o.status.harnessed then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed value (cause := cause))
          if value then g.logMsg s!"{g.name o} is harnessed" else g) g,
       none, #[]) := rfl

/-- CR 701.60a (becoming suspected or no longer suspected), CR 701.60b / CR 110.1 / CR 702.26b
(filtering to live phased-in battlefield permanents via `isOnBattlefield`), and CR 701.60d
(skipping already-suspected permanents when `value = true`): Executing
`PermanentOp.setDesignation objs .suspected value` filters resolved live objects to phased-in
battlefield permanents (`isOnBattlefield`), skips any object whose `status.suspected` already
equals `value` (CR 701.60d for `value = true`, and an engine no-op for `value = false`), and
otherwise records `GameEvent.designation ... .suspected value` (logging
`"<name> becomes suspected"` when `value = true` and `"<name> is no longer suspected"` when
`value = false`). -/
theorem execPermanent_setDesignation_suspected (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool) :
    execPermanent g ctx (.setDesignation objs .suspected value) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      (live.foldl (fun g o =>
        if value == o.status.suspected || (value && g.cantBecomeSuspected o) then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected value (cause := cause))
          if value then g.logMsg s!"{g.name o} becomes suspected"
          else g.logMsg s!"{g.name o} is no longer suspected") g,
       none, #[]) := rfl

/-- CR 702.112a–b / CR 110.1 / CR 702.26b: Executing `PermanentOp.setDesignation objs .renowned value`
filters resolved live objects to phased-in battlefield permanents (`isOnBattlefield`), re-checks the
current object on the battlefield (`g.findObject? o.id`), skips any object that is no longer phased in
on the battlefield or whose `status.renowned` already equals `value`, and otherwise records
`GameEvent.designation ... { g.snapshot cur with renowned := value } .renowned value` (logging
`"<name> becomes renowned"` when `value = true`). -/
theorem execPermanent_setDesignation_renowned (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool) :
    execPermanent g ctx (.setDesignation objs .renowned value) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      (live.foldl (fun g o =>
        match g.findObject? o.id with
        | none => g
        | some cur =>
          if !cur.isOnBattlefield || value == cur.status.renowned then g
          else
            let snap := { g.snapshot cur with renowned := value }
            let g := g.record (GameEvent.designation g.turnNumber snap .renowned value (cause := cause))
            if value then g.logMsg s!"{g.name cur} becomes renowned" else g) g,
       none, #[]) := rfl

/-- CR 110.1: Executing `PermanentOp.modifyCounters (.put .plusOnePlusOne (.const n) false) .this none`
resolves `.this` and filters to live phased-in battlefield permanents (`isOnBattlefield`), logging
`"The triggered ability's source is no longer in play. No counter is put."` with zero events when
empty, and otherwise executing `execCounterOpStep` inside a single `withBatchReturn` batch. -/
theorem execPermanent_modifyCounters_put_plusOnePlusOne_const_this (g : Game) (ctx : InterpCtx)
    (n : Int) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const n) false) .this none) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
      if live.isEmpty then
        (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[])
      else
        let (g1, cs) := g.withBatchReturn (some cause) fun g =>
          execCounterOpStep g ctx (live.map (·.id)) (.put .plusOnePlusOne (.const n) false) cause
        (g1, none, cs) := by
  unfold execPermanent execPermanentModifyCounters
  simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- CR 110.1: Executing `PermanentOp.train objExpr` resolves `objExpr` and filters to live
phased-in battlefield permanents (`isOnBattlefield`), logging
`"The triggered ability's source is no longer in play. No counter is put."` with zero events when
empty, and otherwise running `addPlusOnePlusOneTo o 1` inside a single `withBatch` batch followed
by chaining `WorkStep.finishTrain` when paused on a replacement choice or SBA pause, or invoking
`finishTrain` immediately otherwise. -/
theorem execPermanent_train (g : Game) (ctx : InterpCtx) (objExpr : ObjectExpr) :
    execPermanent g ctx (.train objExpr) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let live := (resolveLiveObjects g env objExpr).filter (·.isOnBattlefield)
      match live[0]? with
      | none =>
        (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[])
      | some o =>
        let evIdxBefore := g.events.size
        let g1 := g.withBatch (some cause) fun g =>
          let g := g.addPlusOnePlusOneTo o 1 (byPlayer := some ctx.controller) (cause := some cause)
          if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
            g.chainWork (.finishTrain o.id ctx.controller evIdxBefore cause)
          else
            g.finishTrain o.id ctx.controller evIdxBefore cause
        (g1, none, #[]) := by
  unfold execPermanent execPermanentMisc
  dsimp only
  split <;> rfl

/-- CR 701.3a–b / CR 301.5c / CR 702.182a: Executing `PermanentOp.attach .this (.stepObjects v) true`
resolves the bound step-object pool and `.this` to live phased-in battlefield permanents
(`isOnBattlefield`), filters the host pool by `Game.canAttachSourceTo att ·`, attaches immediately
via `Game.attachSourceToWithExpiry` when exactly one legal host exists, prompts the Equipment's controller
(or `ctx.controller` for non-Equipment) via `Pending.chooseObjects` + `.attachObjectToChosen att.id`
when multiple legal hosts exist and the chooser is still in the game, and safely no-ops otherwise. -/
theorem execPermanent_attach_this_stepObjects_pool (g : Game) (ctx : InterpCtx) (v : VarId) :
    execPermanent g ctx (.attach .this (.stepObjects v) true) =
      let env := interpEnv g ctx
      let hosts := (resolveLiveObjects g env (.stepObjects v)).filter (·.isOnBattlefield)
      match hosts[0]? with
      | none => (g, none, #[])
      | some _ =>
        let atts := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        match atts[0]? with
        | none => (g, none, #[])
        | some att =>
          let chooser :=
            if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller
            else ctx.controller
          let legalHosts := hosts.filter (g.canAttachSourceTo att ·)
          match legalHosts[0]? with
          | none => (g, none, #[])
          | some soleHost =>
            if legalHosts.size == 1 then
              (g.attachSourceToWithExpiry att soleHost, none, #[])
            else if !g.stillInGame chooser then (g, none, #[])
            else
              let hostIds := legalHosts.map (·.id)
              let hostKind := if g.isFortification att && !g.isEquipment att then "land" else "creature"
              (g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := hostIds
                  prompt := s!"choose a {hostKind} to attach {g.name att} to"
                  policy := .range 1 1 false
                  defaultPick := .first 1
                  action := .resumeInterp
                  liveZone? := some .battlefield
                })
                s!"{g.playerName chooser} chooses a {hostKind} to attach {g.name att} to",
               none,
               #[.onObjectsChoice (.attachObjectToChosen att.id)]) := by
  have h : execPermanentAttach g ctx (interpEnv g ctx) .this (.stepObjects v) true =
      let env := interpEnv g ctx
      let hosts := (resolveLiveObjects g env (.stepObjects v)).filter (·.isOnBattlefield)
      match hosts[0]? with
      | none => (g, #[])
      | some _ =>
        let atts := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        match atts[0]? with
        | none => (g, #[])
        | some att =>
          let chooser :=
            if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller
            else ctx.controller
          let legalHosts := hosts.filter (g.canAttachSourceTo att ·)
          match legalHosts[0]? with
          | none => (g, #[])
          | some soleHost =>
            if legalHosts.size == 1 then
              (g.attachSourceToWithExpiry att soleHost, #[])
            else if !g.stillInGame chooser then (g, #[])
            else
              let hostIds := legalHosts.map (·.id)
              let hostKind := if g.isFortification att && !g.isEquipment att then "land" else "creature"
              (g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := hostIds
                  prompt := s!"choose a {hostKind} to attach {g.name att} to"
                  policy := .range 1 1 false
                  defaultPick := .first 1
                  action := .resumeInterp
                  liveZone? := some .battlefield
                })
                s!"{g.playerName chooser} chooses a {hostKind} to attach {g.name att} to",
               #[.onObjectsChoice (.attachObjectToChosen att.id)]) := by
    unfold execPermanentAttach
    dsimp only
    generalize ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield)) = hosts
    cases hosts[0]? with
    | none => rfl
    | some _ => simp only [Bool.true_or, Bool.and_true, ↓reduceIte]
  unfold execPermanent
  dsimp only
  rw [h]
  dsimp only
  generalize ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects v)).filter (·.isOnBattlefield)) = hosts
  cases hosts[0]? with
  | none => rfl
  | some _ =>
    dsimp only
    generalize ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield)) = atts
    cases atts[0]? with
    | none => rfl
    | some att =>
      dsimp only
      generalize (hosts.filter (g.canAttachSourceTo att ·)) = legalHosts
      cases legalHosts[0]? with
      | none => rfl
      | some _ =>
        dsimp only
        generalize (legalHosts.size == 1) = isSingle
        cases isSingle with
        | true => rfl
        | false =>
          generalize (!g.stillInGame (if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller else ctx.controller)) = departed
          cases departed <;> rfl

/-- CR 301.5b / 301.6 / 701.3a–b / 702.6a / 702.67a: Exact unfolding of
`execPermanent g ctx (.attach .this (.target 0) false)` (used by Equip and Fortify resolution):
resolves live phased-in hosts from `.target 0` and source `.this`, and attaches each live source
to `host` via `Game.attachSourceToWithExpiry` when both remain phased in on the battlefield. -/
theorem execPermanent_attach_this_target0 (g : Game) (ctx : InterpCtx) :
    execPermanent g ctx (.attach .this (.target 0) false) =
      let env := interpEnv g ctx
      let hosts := (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
      match hosts[0]? with
      | none => (g, none, #[])
      | some host =>
        let atts := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        (atts.foldl (fun g att =>
          match g.findObject? att.id, g.findObject? host.id with
          | some liveAtt, some liveHost =>
            if liveAtt.isOnBattlefield && liveHost.isOnBattlefield then
              g.attachSourceToWithExpiry liveAtt liveHost
            else g
          | _, _ => g) g, none, #[]) := by
  have h : execPermanentAttach g ctx (interpEnv g ctx) .this (.target 0) false =
      let env := interpEnv g ctx
      let hosts := (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
      match hosts[0]? with
      | none => (g, #[])
      | some host =>
        let atts := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        (atts.foldl (fun g att =>
          match g.findObject? att.id, g.findObject? host.id with
          | some liveAtt, some liveHost =>
            if liveAtt.isOnBattlefield && liveHost.isOnBattlefield then
              g.attachSourceToWithExpiry liveAtt liveHost
            else g
          | _, _ => g) g, #[]) := by
    unfold execPermanentAttach
    dsimp only
    generalize ((resolveLiveObjects g (interpEnv g ctx) (.target 0)).filter (·.isOnBattlefield)) = hosts
    cases hosts[0]? <;> simp
  unfold execPermanent
  dsimp only
  rw [h]
  dsimp only
  generalize ((resolveLiveObjects g (interpEnv g ctx) (.target 0)).filter (·.isOnBattlefield)) = hosts
  cases hosts[0]? <;> rfl

end Game
end Mtg.Engine
