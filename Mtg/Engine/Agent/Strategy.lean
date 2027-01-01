import Mtg.Engine.Agent

/-!
# Pluggable Agent Strategies & General Decision Helpers (`Mtg.Engine.Agent.Strategy`)

Card-agnostic and deck-agnostic abstractions for custom agent strategies:
- `Strategy` pluggable policy wrapper with safe fallback to `Agent.choose`
  (`defaultStrategy`, `Strategy.bySeat`, `chooseWith`, `stepWithAction`,
  `stepWith`, `playWithStrategyAndRng`, `playWithStrategy`).
- Board, stack, life, and spell-history query helpers.
- Card-agnostic mana estimation and payment helpers supporting restricted
  multi-mana abilities, pay-life mana abilities, and tap-another-permanent mana
  abilities via `Game.manaAbilityDefs`.
- General castability, kicker, modal, targeting, London-mulligan bottoming,
  replacement-effect, resolution-choice, and combat-evaluation helpers.
-/

namespace Mtg.Engine.Agent

open Mtg.Engine
open Mtg.Engine.Game

/-! ### 1. Strategy Abstraction & Safe Stepping -/

/-- A pluggable decision policy for agent-controlled players. Returning `none`
(or an illegal action during `stepWith` / `stepWithAction`) falls back to the
default heuristic `Agent.choose`. -/
structure Strategy where
  choose : Game → PlayerId → Option Action

/-- The default heuristic strategy (`Agent.choose`). -/
def defaultStrategy : Strategy :=
  { choose := Agent.choose }

/-- Dispatch a per-seat policy function; seats mapped to `none` fall back to
`Agent.choose`. -/
def Strategy.bySeat (policyFor : PlayerId → Option (Game → PlayerId → Option Action)) : Strategy :=
  { choose := fun g p =>
      match policyFor p with
      | some fn => fn g p
      | none => none }

/-- Choose an action for `actor` under `strategy`, returning `none` when the
game is over or `actor` is not the active actor, and falling back to
`Agent.choose` when `strategy.choose` returns `none`. -/
def chooseWith (strategy : Strategy) (g : Game) (actor : PlayerId) : Option Action :=
  if g.over then none
  else if g.actor != some actor then none
  else
    match strategy.choose g actor with
    | some a => some a
    | none => choose g actor

/-- Apply `strategy` once for the current actor, falling back to `Agent.choose`
(or `.pass` if `choose` returns `none`) whenever `strategy.choose` declines or
proposes an illegal action. Returns the action actually applied along with the
resulting game state. -/
def stepWithAction (strategy : Strategy) (g : Game) : Except String (Action × Game) := do
  match g.actor with
  | none => throw "No player has an action"
  | some p =>
    let fallback : Except String (Action × Game) :=
      let fb := (choose g p).getD .pass
      (g.apply p fb).map (fb, ·)
    match strategy.choose g p with
    | some a =>
      match g.apply p a with
      | .ok g' => .ok (a, g')
      | .error _ => fallback
    | none => fallback

/-- Apply `strategy` once for the current actor with automatic fallback to
`Agent.choose`. -/
def stepWith (strategy : Strategy) (g : Game) : Except String Game :=
  (stepWithAction strategy g).map (·.2)

/-- Run `strategy` until the game ends or `fuel` actions have been taken,
threading a non-zero `rng`. -/
def playWithStrategyAndRng (strategy : Strategy) (g : Game) (fuel : Nat)
    (rng : Rng) (hrng : rng.state ≠ 0) : Game :=
  let resolved := g.resolvePendingRandom rng hrng
  let rng1 := resolved.1
  let hrng1 : rng1.state ≠ 0 := g.resolvePendingRandom_ne_zero rng hrng
  let g := resolved.2
  match fuel with
  | 0 => g.logMsg "Stopped: action limit reached"
  | n + 1 =>
    if g.over then g
    else if !g.playersReceivePriority && g.pending == .none then
      playWithStrategyAndRng strategy (g.advanceStep) n rng1 hrng1
    else
      match stepWith strategy g with
      | .ok g' =>
        let resolved' := g'.resolvePendingRandom rng1 hrng1
        playWithStrategyAndRng strategy resolved'.2 n resolved'.1
          (g'.resolvePendingRandom_ne_zero rng1 hrng1)
      | .error e => g.logMsg s!"Agent error: {e}"

/-- Run `strategy` until the game ends or `fuel` actions have been taken. -/
def playWithStrategy (strategy : Strategy) (g : Game)
    (fuel : Nat := 400) (seed : UInt64 := 1) : Game :=
  playWithStrategyAndRng strategy g fuel (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)

/-! ### 2. General Board, Stack & Player Queries -/

/-- True when `sub` occurs as a substring of `s`. -/
def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Current life total of `p` (default `20` if `p` is unknown). -/
def playerLife (g : Game) (p : PlayerId) : Int :=
  ((g.findPlayer? p).map (·.life)).getD 20

/-- Current life total of `p`'s primary opponent. -/
def opponentLife (g : Game) (p : PlayerId) : Int :=
  playerLife g (g.opponent p)

/-- Number of mulligans `p` has already taken (CR 103.5). -/
def playerMulligansTaken (g : Game) (p : PlayerId) : Nat :=
  ((g.findPlayer? p).map (·.mulligansTaken)).getD 0

/-- Lands currently controlled by `p`. -/
def playerLands (g : Game) (p : PlayerId) : Array GameObject :=
  (g.permanentsOf p).filter g.isLand

/-- Untapped lands currently controlled by `p`. -/
def untappedLands (g : Game) (p : PlayerId) : Array GameObject :=
  (playerLands g p).filter fun l => !l.status.tapped

/-- True when `p` controls a land with any of the land subtypes in `subs`. -/
def controlsAnyLandSubtype (g : Game) (p : PlayerId) (subs : Array CardSubtype) : Bool :=
  (playerLands g p).any fun l => subs.any (g.hasSubtype l)

/-- Resolved `GameObject`s in `p`'s graveyard. -/
def graveyardObjects (g : Game) (p : PlayerId) : Array GameObject :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).filterMap g.findObject?

/-- Cards in `p`'s graveyard for which `p` currently holds an explicit
`fromGraveyard` play permission (for example, "mill a card; you may play that
card this turn"). -/
def graveyardPermissionPlayable (g : Game) (p : PlayerId) : Array GameObject :=
  (graveyardObjects g p).filter fun o =>
    !((g.playPermissionsFor p o).filter (·.fromGraveyard)).isEmpty

/-- Cards currently playable from temporary non-hand zones (exile play
permissions and explicit graveyard play permissions). -/
def temporaryZonePlayable (g : Game) (p : PlayerId) : Array GameObject :=
  g.exiledPlayable p ++ graveyardPermissionPlayable g p

/-- All lands `p` may currently play across hand, exile, graveyard, and top of
library (mirroring `Agent.choose`). -/
def playableLands (g : Game) (p : PlayerId) : Array GameObject :=
  let libTopObjs :=
    match (g.findPlayer? p).bind (·.library.back?) |>.bind g.findObject? with
    | some o => #[o]
    | none => #[]
  (g.handObjects p ++ g.exiledPlayable p ++ graveyardObjects g p ++ libTopObjs).filter
    (g.mayPlayLand p)

/-- Sum of positive powers across `cs`. -/
def totalPower (g : Game) (cs : Array GameObject) : Int :=
  cs.foldl (fun acc c => acc + max 0 (g.power c)) 0

/-- True when `o` has a pending end-step Warp exile delayed trigger (CR 702.185). -/
def isWarpedPermanent (g : Game) (o : GameObject) : Bool :=
  g.delayedTriggers.any fun dt =>
    match dt.kind with
    | .warpExile wid => wid == o.id
    | _ => false

/-- True when stack spell `o` was cast for its Warp alternative cost (CR 702.185). -/
def isWarpedSpell (g : Game) (o : GameObject) : Bool :=
  GameEvent.castForWarp g.events o.id

/-- Resolve the originating card's printed name for a stack ability via its
`sourceId`, or return `o.printed.name` directly for spells and permanents. -/
def stackObjectSourceName (g : Game) (o : GameObject) : String :=
  if o.triggeredAbility.isSome || o.abilityEffect.isSome then
    (o.sourceId.bind g.findObject?).map (·.printed.name) |>.getD o.printed.name
  else
    o.printed.name

/-- Total mana value of Layer-6 mana-paying Ward costs currently on `o`
(CR 702.21a). Returns `0` if `o` has no Ward abilities or lost them in Layer 6. -/
def targetWardManaValue (g : Game) (o : GameObject) : Nat :=
  (g.wardCostsOn o).foldl (fun acc c => acc + c.mana.manaValue) 0

/-- True when `p` already controls a stack entry targeting stack object `oid`. -/
def isStackObjectTargetedBy (g : Game) (p : PlayerId) (oid : ObjectId) : Bool :=
  g.stack.any fun se =>
    se.controller == p && se.targets.contains (.card oid)

/-- Number of spells `p` has cast during the current turn. -/
def spellsCastThisTurn (g : Game) (p : PlayerId) : Nat :=
  GameEvent.spellsCast g.events g.turnNumber p

/-- Top entry on the stack paired with its `GameObject`, if any. -/
def topStackEntry? (g : Game) : Option (StackEntry × GameObject) :=
  g.stack.back?.bind fun se => (g.findObject? se.objectId).map fun o => (se, o)

/-- Topmost entry on the stack controlled by an opponent of `p`, if any. -/
def topOpponentStackEntry? (g : Game) (p : PlayerId) : Option (StackEntry × GameObject) :=
  g.stack.reverse.findSome? fun se =>
    if se.controller != p then
      (g.findObject? se.objectId).map fun o => (se, o)
    else none

/-- True when `p` controls a battlefield permanent satisfying `pred`. -/
def controlsPermanentMatching (g : Game) (p : PlayerId) (pred : GameObject → Bool) : Bool :=
  (g.permanentsOf p).any pred

/-- True when `p` has a card in hand satisfying `pred`. -/
def handHasMatching (g : Game) (p : PlayerId) (pred : GameObject → Bool) : Bool :=
  (g.handObjects p).any pred

/-! ### 3. Card-Agnostic Mana & Extra-Source Helpers -/

/-- Count exact colored mana symbols of color `c` in `mc`. -/
def countColoredInCost (mc : ManaCost) (c : Color) : Nat :=
  mc.symbols.foldl (fun acc s =>
    match s with
    | .colored col => if col == c then acc + 1 else acc
    | _ => acc) 0

/-- Current amount of color `c` in `pool`. -/
def poolCountColor (pool : ManaPool) (c : Color) : Nat :=
  match c with
  | .white => pool.white
  | .blue => pool.blue
  | .black => pool.black
  | .red => pool.red
  | .green => pool.green

/-- First colored mana requirement in `mc` not yet satisfied by `pool`. -/
def missingColorForCost (mc : ManaCost) (pool : ManaPool) : Option ManaType :=
  #[Color.white, .blue, .black, .red, .green].findSome? fun c =>
    if countColoredInCost mc c > poolCountColor pool c then some (.colored c) else none

/-- Number of mana units produced by a `ManaOutput`. -/
def manaOutputCount : ManaOutput → Nat
  | .fixed m => m.size
  | .oneOf _ n => n
  | .combination _ n => n
  | .distinctColors _ n => n
  | .colorAmong allowed _ => if allowed.isEmpty then 0 else 1

/-- Choose a legal output tuple for `d` prioritizing `wantMt` when allowed. -/
def preferredManaOutputFor (d : ManaAbilityDef) (wantMt : ManaType) : Option (Array ManaType) :=
  let single := #[wantMt]
  if d.output.allows single then some single
  else (d.output.allChoices)[0]?

/-- Generic `ManaSpend` context for estimating mana available for an instant/sorcery
versus an arbitrary spell. -/
def manaSpendForSpellKind (forInstSorc : Bool) : ManaSpend :=
  if forInstSorc then ManaSpend.forSpell #[.instant]
  else ManaSpend.forSpell #[]

/-- Exact `ManaSpend` context for casting `evalO`. -/
def spellManaSpend (g : Game) (evalO : GameObject) (fromHand : Bool := true)
    (castFromZone : Option ZoneKind := none) : ManaSpend :=
  ManaSpend.forSpell (g.types evalO) (g.supertypes evalO) (g.subtypes evalO)
    (fromHand := fromHand) (castFromZone := castFromZone)
    (manaValue := g.objectManaValue evalO)
    (isColorless := (g.colors evalO).isColorless)
    (colors := g.colors evalO)

/-- True when `o` is untapped and not blocked by summoning sickness from
activating a `{T}` mana ability. -/
private def tapManaReady (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  !o.status.tapped &&
    !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))

/-- Usable `{T}, Pay N life` mana abilities on untapped permanents controlled
by `p` whose spending restriction allows `spend` and whose life payment leaves
`p` at strictly positive life. -/
def untappedPayLifeManaAbilities (g : Game) (p : PlayerId) (spend : ManaSpend) :
    Array (GameObject × Nat × ManaAbilityDef) := Id.run do
  let life := playerLife g p
  let mut out : Array (GameObject × Nat × ManaAbilityDef) := #[]
  for o in g.permanentsOf p do
    if !tapManaReady g p o then continue
    let defs := g.manaAbilityDefs o
    for i in List.finRange defs.size do
      let d := defs[i.val]
      if d.tap && !d.untap && !d.removesSource && d.picks.isEmpty && !d.hasExtraInteractiveCost &&
          d.payLife > 0 && life > (d.payLife : Int) &&
          !(g.manaAbilityEffectiveCost p o d).includesManaPayment &&
          d.restriction.all (·.allows spend) &&
          g.manaAbilityDefUsable p o d then
        out := out.push (o, i.val, d)
  return out

/-- Usable `{T}, Tap one permanent` mana abilities (such as tap-a-creature
artifacts) on untapped permanents controlled by `p` whose spending restriction
allows `spend`. -/
def untappedTapPickManaAbilities (g : Game) (p : PlayerId) (spend : ManaSpend) :
    Array (GameObject × Nat × ManaAbilityDef × CostPick) := Id.run do
  let mut out : Array (GameObject × Nat × ManaAbilityDef × CostPick) := #[]
  for o in g.permanentsOf p do
    if !tapManaReady g p o then continue
    let defs := g.manaAbilityDefs o
    for i in List.finRange defs.size do
      let d := defs[i.val]
      if d.tap && !d.untap && !d.removesSource && d.payLife == 0 && !d.hasExtraInteractiveCost &&
          !(g.manaAbilityEffectiveCost p o d).includesManaPayment &&
          d.restriction.all (·.allows spend) then
        if h : d.picks.size = 1 then
          let pick := d.picks[0]'(by omega)
          if pick.isTapPick && pick.count == 1 && g.manaAbilityDefUsable p o d then
            out := out.push (o, i.val, d, pick)
  return out

/-- Choose the best unused candidate permanent to tap for `pick`, preferring
summoning-sick creatures first, then lowest power, then objects not matching
`preferLast`. -/
def orderedTapPickCandidate? (g : Game) (p : PlayerId) (src : GameObject) (pick : CostPick)
    (tapSource : Bool) (used : Array ObjectId)
    (preferLast : GameObject → Bool := fun _ => false) : Option ObjectId :=
  let cands :=
    (g.costPickCandidates p (some src.id) pick (tapSource := tapSource)).filter
      (fun id => !used.contains id) |>.filterMap g.findObject?
  let sorted := cands.qsort fun a b =>
    if a.status.summoningSick != b.status.summoningSick then a.status.summoningSick
    else if g.power a != g.power b then g.power a < g.power b
    else !preferLast a && preferLast b
  sorted[0]?.map (·.id)

/-- Maximum plain-tap mana output usable under `spend` from a single permanent `o`. -/
private def maxPlainTapOutputFor (g : Game) (p : PlayerId) (o : GameObject)
    (spend : ManaSpend) : Nat :=
  (g.manaAbilityDefs o).foldl (fun best d =>
    if g.isPlainTapManaAbilityDef p o d && g.manaAbilityDefUsable p o d &&
        d.restriction.all (·.allows spend) then
      max best (manaOutputCount d.output)
    else best) 0

/-- Estimate total open mana available to `p` across plain tap sources (including
restricted multi-mana sources matching `forInstSorc`) plus usable
tap-another-permanent mana sources. -/
def estimatedOpenMana (g : Game) (p : PlayerId) (forInstSorc : Bool := false) : Nat := Id.run do
  let spend := manaSpendForSpellKind forInstSorc
  let mut plainTotal : Nat := 0
  let mut plainIds : Array ObjectId := #[]
  for (o, ts) in g.manaSources p do
    if ts.isEmpty then continue
    let outN := max 1 (maxPlainTapOutputFor g p o spend)
    plainTotal := plainTotal + outN
    plainIds := plainIds.push o.id
  -- Count additional mana from tap-pick sources not already counted as plain tap sources,
  -- matching each source to a distinct tappable helper permanent.
  let tapPickSrcs := untappedTapPickManaAbilities g p spend
  let mut extraMana : Nat := 0
  let mut usedHelpers : Array ObjectId := #[]
  let mut usedSrcs : Array ObjectId := #[]
  for (src, _, d, pick) in tapPickSrcs do
    if plainIds.contains src.id || usedSrcs.contains src.id then continue
    if let some helperId := orderedTapPickCandidate? g p src pick d.tap usedHelpers then
      extraMana := extraMana + manaOutputCount d.output
      usedSrcs := usedSrcs.push src.id
      usedHelpers := usedHelpers.push helperId
  return plainTotal + extraMana

/-- True when `p` has an untapped plain-tap source producing `m`. -/
def hasPlainOpenManaColor (g : Game) (p : PlayerId) (m : ManaType) : Bool :=
  (g.manaSources p).any fun (_, ts) => ts.contains m

/-- True when `p` can produce `m` from a plain-tap source, a usable
tap-another-permanent mana ability, or a usable pay-life mana ability under
`forInstSorc`. -/
def hasOpenManaColor (g : Game) (p : PlayerId) (m : ManaType)
    (forInstSorc : Bool := false) : Bool :=
  if hasPlainOpenManaColor g p m then true
  else
    let spend := manaSpendForSpellKind forInstSorc
    (untappedTapPickManaAbilities g p spend).any (fun (_, _, d, _) => d.output.allows #[m]) ||
    (untappedPayLifeManaAbilities g p spend).any (fun (_, _, d) => d.output.allows #[m])

/-- Count lands controlled by `p` (tapped or untapped) that currently have a
usable plain-tap mana ability producing `m`. -/
def countLandManaColor (g : Game) (p : PlayerId) (m : ManaType) : Nat :=
  (playerLands g p).foldl (fun acc l =>
    let canProd := (g.manaAbilityDefs l).any fun d =>
      d.tap && !d.untap && !d.removesSource && d.picks.isEmpty &&
      d.payLife == 0 && !d.hasExtraInteractiveCost &&
      d.output.allows #[m] && g.manaAbilityDefUsable p l d
    if canProd then acc + 1 else acc) 0

/-- Count untapped plain-tap sources controlled by `p` producing `m`. -/
def countOpenManaColor (g : Game) (p : PlayerId) (m : ManaType) : Nat :=
  (g.manaSources p).foldl (fun acc (_, ts) => if ts.contains m then acc + 1 else acc) 0

/-- True when `p` can pay `mc` for `evalO` using plain tap sources plus up to
four activations of usable pay-life or tap-another-permanent mana abilities. -/
def canPaySpellWithExtraMana (g : Game) (p : PlayerId) (evalO : GameObject) (mc : ManaCost)
    (fromHand : Bool) (castFromZone : Option ZoneKind := none)
    (preferTapLast : GameObject → Bool := fun _ => false) : Bool :=
  let spend := spellManaSpend g evalO (fromHand := fromHand) (castFromZone := castFromZone)
  let isIS := g.isInstant evalO || g.isSorcery evalO
  let payLifeSrcs := untappedPayLifeManaAbilities g p spend
  let tapPickSrcs := untappedTapPickManaAbilities g p spend
  let pool0 := ((g.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
  let maxAvail := pool0.total + estimatedOpenMana g p isIS
  if mc.manaValue > maxAvail then false
  else if g.canPaySpellCostFromSources p evalO mc
      (fromHand := fromHand) (castFromZone := castFromZone) then true
  else if payLifeSrcs.isEmpty && tapPickSrcs.isEmpty then false
  else Id.run do
    let mut cur := g
    let mut usedPayLife : Array ObjectId := #[]
    let mut usedTapSrcs : Array ObjectId := #[]
    let mut usedHelpers : Array ObjectId := #[]
    for _ in [0:4] do
      let pool := ((cur.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
      let wantMt := (missingColorForCost mc pool).getD (.colored .white)
      let mut advanced := false
      for (src, idx, d) in untappedPayLifeManaAbilities cur p spend do
        if usedPayLife.contains src.id then continue
        if let some outMana := preferredManaOutputFor d wantMt then
          match cur.apply p (.activateManaAbility src.id idx outMana #[]) with
          | .ok g' =>
            cur := g'
            usedPayLife := usedPayLife.push src.id
            advanced := true
            break
          | .error _ => pure ()
      if !advanced then
        for (src, idx, d, pick) in untappedTapPickManaAbilities cur p spend do
          if usedTapSrcs.contains src.id then continue
          if let some helperId :=
              orderedTapPickCandidate? cur p src pick d.tap usedHelpers preferTapLast then
            if let some outMana := preferredManaOutputFor d wantMt then
              match cur.apply p (.activateManaAbility src.id idx outMana #[helperId]) with
              | .ok g' =>
                cur := g'
                usedTapSrcs := usedTapSrcs.push src.id
                usedHelpers := usedHelpers.push helperId
                advanced := true
                break
              | .error _ => pure ()
      if !advanced then break
      if cur.canPaySpellCostFromSources p evalO mc
          (fromHand := fromHand) (castFromZone := castFromZone) then
        return true
    return false

/-- Mana-payment handler for CR 601.2g that optionally maximizes distinct
colored mana in the pool (for Converge-style spells), optionally avoids tapping
sources matching `preserveSource` when another plain tap source still leaves the
proposed spell payable, delegates to `Agent.chooseManaPayment` whenever plain
tap sources suffice, and activates usable pay-life or tap-another-permanent mana
abilities when needed. -/
def chooseManaPaymentWithExtras (g : Game) (p : PlayerId)
    (maximizeColors : Bool := false)
    (preferTapLast : GameObject → Bool := fun _ => false)
    (preserveSource : GameObject → Bool := fun _ => false) : Option Action := Id.run do
  let some prop := g.proposedSpell | return chooseManaPayment g p
  let pool := ((g.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
  let spend := g.proposedManaSpend prop
  if pool.canPay prop.cost (spend := spend) then
    return some .pay
  if maximizeColors then
    let missing :=
      #[Color.white, .blue, .black, .red, .green].filter (fun c => poolCountColor pool c == 0)
        |>.map ManaType.colored
    let srcs := g.manaSources p
    if let some (sid, mt) := missing.findSome? (fun mt =>
        (srcs.find? (fun (_, ts) => ts.contains mt)).map fun (s, _) => (s.id, mt)) then
      return some (.tapForMana sid mt)
    if let some mt := missing[0]? then
      for (src, idx, d) in untappedPayLifeManaAbilities g p spend do
        if let some outMana := preferredManaOutputFor d mt then
          return some (.activateManaAbility src.id idx outMana #[])
  let plainOk :=
    g.canPayFromSources pool prop.cost (g.manaSources p).toList spend (prop? := some prop)
  if plainOk then
    let prefTap := g.preferredManaTapChoice p prop
    let needsAlt :=
      match prefTap with
      | some (src, _) => preserveSource src
      | none => false
    if needsAlt then
      let unmetColored := #[Color.white, .blue, .black, .red, .green].foldl (fun acc c =>
        acc + (countColoredInCost prop.cost c - poolCountColor pool c)) 0
      let needTotal := prop.cost.manaValue - pool.total
      let genericNeed := needTotal - unmetColored
      let helps (mt : ManaType) : Bool :=
        match mt with
        | .colored c => countColoredInCost prop.cost c > poolCountColor pool c || genericNeed > 0
        | .colorless => genericNeed > 0
      -- Try non-preserved plain tap sources first (preferring colorless / non-preserved),
      -- ensuring the source's plain-tap mana ability actually allows `spend` for `mt`.
      let allowsSpend (src : GameObject) (mt : ManaType) : Bool :=
        (g.manaAbilityDefs src).any fun d =>
          g.isPlainTapManaAbilityDef p src d && g.manaAbilityDefUsable p src d &&
          d.restriction.all (·.allows spend) &&
          d.output.allChoices.any (·.contains mt)
      let srcs := g.manaSources p
      for (src, ts) in srcs do
        if preserveSource src then continue
        let orderedTs :=
          if ts.contains .colorless && genericNeed > 0 then
            #[ManaType.colorless] ++ ts.filter (· != .colorless)
          else ts
        for mt in orderedTs do
          if !helps mt || !allowsSpend src mt then continue
          match g.apply p (.tapForMana src.id mt) with
          | .ok g' =>
            let pool' := ((g'.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
            if pool'.canPay prop.cost (spend := spend) ||
                g'.canPayFromSources pool' prop.cost (g'.manaSources p).toList spend
                  (prop? := some prop) then
              return some (.tapForMana src.id mt)
          | .error _ => pure ()
    return chooseManaPayment g p
  let wantMt := (missingColorForCost prop.cost pool).getD (.colored .white)
  for (src, idx, d) in untappedPayLifeManaAbilities g p spend do
    if let some outMana := preferredManaOutputFor d wantMt then
      return some (.activateManaAbility src.id idx outMana #[])
  for (src, idx, d, pick) in untappedTapPickManaAbilities g p spend do
    if let some helperId := orderedTapPickCandidate? g p src pick d.tap #[] preferTapLast then
      if let some outMana := preferredManaOutputFor d wantMt then
        return some (.activateManaAbility src.id idx outMana #[helperId])
  return chooseManaPayment g p

/-- Pay a standalone mana cost (such as Ward or an unless-pays prompt), falling
back to usable pay-life or tap-another-permanent mana abilities if plain tap
sources alone cannot cover `cost`. -/
def payManaOrTapWithExtras (g : Game) (p : PlayerId) (cost : ManaCost)
    (preferTapLast : GameObject → Bool := fun _ => false) : Option Action :=
  match payManaOrTapFirstSource g p cost with
  | some .decline => Id.run do
      let pool := ((g.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
      let spend := g.withSpendAsAnyColor p {}
      let wantMt := (missingColorForCost cost pool).getD (.colored .white)
      let mut cur := g
      let mut firstAct? : Option Action := none
      let mut usedPayLife : Array ObjectId := #[]
      let mut usedTapSrcs : Array ObjectId := #[]
      let mut usedHelpers : Array ObjectId := #[]
      for _ in [0:4] do
        let curPool := ((cur.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
        if curPool.canPay cost spend || (cur.planStandaloneManaPayment p cost).isSome then
          return firstAct? <|> some .payGeneric
        let curWant := (missingColorForCost cost curPool).getD wantMt
        let mut advanced := false
        for (src, idx, d, pick) in untappedTapPickManaAbilities cur p spend do
          if usedTapSrcs.contains src.id then continue
          if let some helperId :=
              orderedTapPickCandidate? cur p src pick d.tap usedHelpers preferTapLast then
            if let some outMana := preferredManaOutputFor d curWant then
              let act := Action.activateManaAbility src.id idx outMana #[helperId]
              match cur.apply p act with
              | .ok g' =>
                if firstAct?.isNone then firstAct? := some act
                cur := g'
                usedTapSrcs := usedTapSrcs.push src.id
                usedHelpers := usedHelpers.push helperId
                advanced := true
                break
              | .error _ => pure ()
        if !advanced then
          for (src, idx, d) in untappedPayLifeManaAbilities cur p spend do
            if usedPayLife.contains src.id then continue
            if let some outMana := preferredManaOutputFor d curWant then
              let act := Action.activateManaAbility src.id idx outMana #[]
              match cur.apply p act with
              | .ok g' =>
                if firstAct?.isNone then firstAct? := some act
                cur := g'
                usedPayLife := usedPayLife.push src.id
                advanced := true
                break
              | .error _ => pure ()
        if !advanced then break
      let finalPool := ((cur.findPlayer? p).map (·.manaPool)).getD ManaPool.empty
      if finalPool.canPay cost spend || (cur.planStandaloneManaPayment p cost).isSome then
        return firstAct? <|> some .payGeneric
      return some .decline
  | other => other

/-! ### 4. Spell Castability, Kicker, Modes & Activations -/

private def zoneKindForCast : Zone → Option ZoneKind
  | .hand _ => some .hand
  | .graveyard _ => some .graveyard
  | .exile => some .exile
  | .library _ => some .library
  | .battlefield => some .battlefield
  | .stack => some .stack
  | .command => some .command
  | _ => none

/-- True when `p` can legally cast `o`'s front face via its normal cost, or
optionally via Warp or Web-slinging alternative costs, accounting for extra
pay-life and tap-another-permanent mana sources. -/
def canPayFrontSpellWithExtras (g : Game) (p : PlayerId) (o : GameObject)
    (allowWarp : Bool := true) (allowWebSlinging : Bool := true) : Bool :=
  if (reversedProposalsInWindow g p).contains (.spell o.id) then false
  else if !g.canCastFrontFace p o then false
  else
    let evalO := Game.unmaskExiledForPlay o
    let rawFace := g.playBaseCard o
    let castZone := zoneKindForCast o.zone
    let perm? := g.selectPlayPermission? p o { face? := some rawFace, timingMode := .preferLegal }
    let normalOk :=
      (g.spellCandidateManaCosts p evalO rawFace
          (origPerm := perm?) (useImplicitPermissions := false)).any
        (fun mc => canPaySpellWithExtraMana g p evalO mc (o.zone == .hand p) castZone) &&
      g.canPayAnnouncedAdditionalFromSources p evalO
        (origPerm := perm?) (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
    if normalOk then true
    else if allowWarp && o.zone == .hand p &&
        (g.effectiveWarpCosts p o rawFace).any (fun cs =>
          g.canPayStaticAltCostNonMana p evalO.id cs &&
            let wFace := { rawFace with manaCost := cs.mana }
            (g.spellCandidateManaCosts p evalO wFace
              (flashback := some false) (explicitAltCost := true)
              (useImplicitPermissions := false)).any
              (fun mc => canPaySpellWithExtraMana g p evalO mc true (some .hand))) then
      true
    else if allowWebSlinging && o.zone == .hand p &&
        (g.creaturesControlledBy p).any (·.status.tapped) then
      match spellWebSlingingCost? rawFace with
      | some cs =>
        let wFace := { rawFace with manaCost := cs.mana }
        (g.spellCandidateManaCosts p evalO wFace
          (flashback := some false) (explicitAltCost := true)
          (useImplicitPermissions := false)).any
          (fun mc => canPaySpellWithExtraMana g p evalO mc true (some .hand))
      | none => false
    else false

/-- True when `p` can legally hardcast `o`'s front face (without alternative
Warp/Web-slinging costs), accounting for extra mana sources. -/
def canHardcastSpellWithExtras (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  if !g.canCastFrontFace p o then false
  else
    let evalO := Game.unmaskExiledForPlay o
    let rawFace := g.playBaseCard o
    let castZone := zoneKindForCast o.zone
    let perm? := g.selectPlayPermission? p o { face? := some rawFace, timingMode := .preferLegal }
    (g.spellCandidateManaCosts p evalO rawFace
        (origPerm := perm?) (useImplicitPermissions := false)).any
      (fun mc => canPaySpellWithExtraMana g p evalO mc (o.zone == .hand p) castZone)

/-- True when `p` can legally cast `o` from their graveyard via Flashback,
accounting for extra mana sources. -/
def canCastFlashbackWithExtras (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  if o.zone != .graveyard p then false
  else if (reversedProposalsInWindow g p).contains (.spell o.id) then false
  else if !g.canCastFrontFace p o then false
  else
    let rawFace := g.playBaseCard o
    let hadFb := g.flashbackUntilEot o
    let fbCosts := g.playableFlashbackCosts o rawFace hadFb
    fbCosts.any fun cs =>
      (!Game.flashbackRequiresDiscard cs || (g.discardableHandIds p).any (· != o.id)) &&
        let fbFace := { rawFace with manaCost := cs.mana }
        (g.spellCandidateManaCosts p o fbFace
          (flashback := some true) (explicitAltCost := true)
          (useImplicitPermissions := false)).any
          (fun mc => canPaySpellWithExtraMana g p o mc false (some .graveyard))

/-- True when announcing kicker (`true`) on the currently proposed spell leaves
a payable cost (including extra mana sources). -/
def canPayKickedWithExtras (g : Game) (p : PlayerId) : Bool :=
  match g.apply p (.announceKicker true) with
  | .error _ => false
  | .ok gK =>
    match gK.proposedSpell with
    | none => true
    | some propK =>
      let spK := (gK.findObject? propK.spellId).getD propK.original
      canPaySpellWithExtraMana gK p spK propK.cost (propK.original.zone == .hand p)

/-- True when selecting `modeIdx` on the currently proposed spell leaves a
payable cost (including extra mana sources). -/
def canPaySpellModeWithExtras (g : Game) (p : PlayerId) (modeIdx : Nat) : Bool :=
  match g.apply p (.chooseMode modeIdx) with
  | .error _ => false
  | .ok gM =>
    match gM.proposedSpell with
    | none => true
    | some propM =>
      let spM := (gM.findObject? propM.spellId).getD propM.original
      canPaySpellWithExtraMana gM p spM propM.cost (propM.original.zone == .hand p)

/-- True when `p` can legally activate ability `idx` on `o` and pay its mana
cost from current sources. -/
def canActivateAbilityAt (g : Game) (p : PlayerId) (o : GameObject) (idx : Nat) : Bool :=
  let reversed := reversedProposalsInWindow g p
  if reversed.contains (.activatedAbility o.id (some idx)) ||
      reversed.contains (.activatedAbility o.id none) then
    false
  else
    let abs := g.activatedAbilitiesOf o
    if h : idx < abs.size then
      let ab := abs[idx]
      g.canActivate p o ab (idx? := some idx) &&
        g.canPayAbilityCostFromSources p o ab (g.activationManaCost p ab (some o))
          (excludeIds := if ab.cost.tap then #[o.id] else #[])
    else false

/-- True when `p` currently has enough mana (including extra pay-life and
tap-another-permanent mana abilities) to pay a candidate front-face mana cost
of `o`, without checking timing or empty-stack restrictions. Useful for
hypothetical post-land and post-activation lookahead. -/
def canPayFrontSpellMana (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let evalO := Game.unmaskExiledForPlay o
  let rawFace := g.playBaseCard o
  let castZone := zoneKindForCast o.zone
  let perm? := g.selectPlayPermission? p o { face? := some rawFace, timingMode := .preferLegal }
  (g.spellCandidateManaCosts p evalO rawFace
      (origPerm := perm?) (useImplicitPermissions := false)).any
    (fun mc => canPaySpellWithExtraMana g p evalO mc (o.zone == .hand p) castZone)

/-- Simulate activating ability `idx` on `src` and paying its mana cost, then
check whether `p` still has enough mana (with exact colored pips and spending
restrictions) to pay `spell`'s front-face mana cost afterward. -/
def canPaySpellAfterActivation (g : Game) (p : PlayerId) (src : GameObject)
    (idx : Nat) (spell : GameObject)
    (preserveSource : GameObject → Bool := fun _ => false) : Bool := Id.run do
  if !canActivateAbilityAt g p src idx then return false
  let .ok g0 := g.apply p (.activate src.id idx) | return false
  let mut cur := g0
  for _ in [0:12] do
    match cur.pending with
    | .activateManaAbilities _ =>
      match chooseManaPaymentWithExtras cur p (preserveSource := preserveSource) with
      | some act =>
        match cur.apply p act with
        | .ok g' => cur := g'
        | .error _ => return false
      | none => return false
    | _ => break
  match cur.pending with
  | .none => return canPayFrontSpellMana cur p spell
  | _ => return false

/-- True when choosing `.entersUntappedPayLife` over `.entersTappedDeclinePayLife`
in `choices` unlocks paying the mana cost of at least one spell in `spells` that
could not be paid if the land entered tapped. -/
def shockReplacementUnlocksAnySpell (g : Game) (p : PlayerId)
    (choices : Array ReplacementId) (spells : Array GameObject) : Bool :=
  if spells.isEmpty then false
  else
    let payOpt := choices.find? fun c =>
      match c.kind with | .entersUntappedPayLife _ => true | _ => false
    let tapOpt := choices.find? fun c => c.kind == .entersTappedDeclinePayLife
    match payOpt, tapOpt with
    | some payId, some tapId =>
      match g.apply p (.chooseReplacement payId), g.apply p (.chooseReplacement tapId) with
      | .ok gPay, .ok gTap =>
        spells.any fun s =>
          canPayFrontSpellMana gPay p s && !canPayFrontSpellMana gTap p s
      | _, _ => false
    | _, _ => false

/-- Simulate playing `land` (resolving any basic-land-type and shockland
replacement choices) and return the highest weight among `weightedSpells` whose
front-face mana cost becomes newly payable after playing `land`, along with
whether `land` entered untapped without paying life. -/
def landPlayUnlockInfo (g : Game) (p : PlayerId) (land : GameObject)
    (weightedSpells : Array (GameObject × Int))
    (chooseBasicType : Game → PlayerId → CardSubtype)
    (allowPayLife : Bool := true) : Int × Bool := Id.run do
  let .ok g0 := g.apply p (.playLand land.id) | return (0, false)
  let mut cur := g0
  let mut paidLife := false
  let mut choseTapped := false
  for _ in [0:4] do
    match cur.pending with
    | .chooseReplacement _ rchoices =>
      let (act?, pLife, cTap) : Option Action × Bool × Bool :=
        if rchoices.any (fun c =>
            match c.kind with | .asEntersChooseBasicLandType _ => true | _ => false) then
          let want := chooseBasicType cur p
          let a? :=
            (rchoices.find? (fun c => c.kind == .asEntersChooseBasicLandType want) <|>
              cur.defaultReplacementId p rchoices (payLifeIfSafe := allowPayLife)).map
              Action.chooseReplacement
          (a?, false, false)
        else if rchoices.any (fun c =>
            match c.kind with | .entersUntappedPayLife _ => true | _ => false) &&
            rchoices.any (fun c => c.kind == .entersTappedDeclinePayLife) then
          if allowPayLife then
            let a? := (rchoices.find? (fun c =>
              match c.kind with | .entersUntappedPayLife _ => true | _ => false)).map
              Action.chooseReplacement
            (a?, true, false)
          else
            let a? := (rchoices.find? (fun c => c.kind == .entersTappedDeclinePayLife)).map
              Action.chooseReplacement
            (a?, false, true)
        else
          let a? := (cur.defaultReplacementId p rchoices (payLifeIfSafe := allowPayLife)).map
            Action.chooseReplacement
          (a?, false, false)
      if pLife then paidLife := true
      if cTap then choseTapped := true
      match act? with
      | some act =>
        match cur.apply p act with
        | .ok g' => cur := g'
        | .error _ => break
      | none => break
    | _ => break
  let enteredUntappedFree :=
    !paidLife && !choseTapped &&
      (cur.manaSources p).size > (g.manaSources p).size
  let mut bestUnlock : Int := 0
  for (sp, w) in weightedSpells do
    if w > bestUnlock && canPayFrontSpellMana cur p sp && !canPayFrontSpellMana g p sp then
      bestUnlock := w
  return (bestUnlock, enteredUntappedFree)

/-- First index in `g.activatedAbilitiesOf o` that satisfies `pred` and can
currently be legally activated and paid for by `p` (automatically skipping mana
abilities rejected by `Game.canActivate` under CR 605). -/
def findActivatableAbilityIdx (g : Game) (p : PlayerId) (o : GameObject)
    (pred : ActivatedAbility → Bool := fun _ => true) : Option Nat :=
  let abs := g.activatedAbilitiesOf o
  (List.finRange abs.size).findSome? fun i =>
    if pred abs[i.val] && canActivateAbilityAt g p o i.val then some i.val
    else none

/-! ### 5. Scoring, Targeting, Mulligan, Replacement & Combat Helpers -/

/-- Return the element of `xs` maximizing `score`, or `none` if `xs` is empty. -/
def bestByScore {α : Type} (xs : Array α) (score : α → Int) : Option α :=
  (xs.foldl (fun best? x =>
    let sc := score x
    match best? with
    | none => some (x, sc)
    | some (_, bsc) => if sc > bsc then some (x, sc) else best?) none).map (·.1)

/-- Highest-scoring `.permanent` target in `legal`. -/
def bestPermanentTarget (g : Game) (legal : Array Target)
    (score : GameObject → Int) : Option Target :=
  (legal.foldl (fun best? t =>
    match t with
    | .permanent oid =>
      match g.findObject? oid with
      | none => best?
      | some o =>
        let sc := score o
        match best? with
        | none => some (t, sc)
        | some (_, bsc) => if sc > bsc then some (t, sc) else best?
    | _ => best?) none).map (·.1)

/-- Highest-scoring `.permanent` target in `legal` with strictly positive score. -/
def bestPositivePermanentTarget (g : Game) (legal : Array Target)
    (score : GameObject → Int) : Option Target :=
  (legal.foldl (fun best? t =>
    match t with
    | .permanent oid =>
      match g.findObject? oid with
      | none => best?
      | some o =>
        let sc := score o
        if sc > 0 then
          match best? with
          | none => some (t, sc)
          | some (_, bsc) => if sc > bsc then some (t, sc) else best?
        else best?
    | _ => best?) none).map (·.1)

/-- Highest-scoring `.card` target in `legal`. -/
def bestCardTarget (g : Game) (legal : Array Target)
    (score : GameObject → Int) : Option Target :=
  (legal.foldl (fun best? t =>
    match t with
    | .card oid =>
      match g.findObject? oid with
      | none => best?
      | some o =>
        let sc := score o
        match best? with
        | none => some (t, sc)
        | some (_, bsc) => if sc > bsc then some (t, sc) else best?
    | _ => best?) none).map (·.1)

/-- Pick `n` lowest-scoring cards from `p`'s hand to put on the bottom of the
library for London mulligans (CR 103.5), threading `seenNames` so duplicate
copies can be scored lower. -/
def chooseBestBottomIds (g : Game) (p : PlayerId) (n : Nat)
    (keepScore : Array GameObject → GameObject → Array String → Int) : Array ObjectId := Id.run do
  let hand := g.handObjects p
  let mut scored : Array (ObjectId × Int) := #[]
  let mut seen : Array String := #[]
  for o in hand do
    scored := scored.push (o.id, keepScore hand o seen)
    seen := seen.push o.printed.name
  let sorted := scored.qsort fun a b => a.2 < b.2
  return (sorted.extract 0 n).map (·.1)

/-- Replacement-effect choice helper for "choose a basic land type" and
"pay life to enter untapped vs. enter tapped" replacement prompts, falling back
to `Game.defaultReplacementId`. -/
def chooseReplacementBasicOrShock (g : Game) (p : PlayerId) (choices : Array ReplacementId)
    (chooseBasicType : Game → PlayerId → CardSubtype)
    (shouldPayShockLife : Game → PlayerId → Bool) : Option Action :=
  if choices.any (fun c => match c.kind with | .asEntersChooseBasicLandType _ => true | _ => false) then
    let wantSub := chooseBasicType g p
    match choices.find? (fun c => c.kind == .asEntersChooseBasicLandType wantSub) with
    | some rid => some (.chooseReplacement rid)
    | none => (g.defaultReplacementId p choices (payLifeIfSafe := true)).map Action.chooseReplacement
  else if choices.any (fun c => match c.kind with | .entersUntappedPayLife _ => true | _ => false) &&
      choices.any (fun c => c.kind == .entersTappedDeclinePayLife) then
    if shouldPayShockLife g p then
      (choices.find? (fun c => match c.kind with | .entersUntappedPayLife _ => true | _ => false)).map
        Action.chooseReplacement
    else
      (choices.find? (fun c => c.kind == .entersTappedDeclinePayLife)).map Action.chooseReplacement
  else
    (g.defaultReplacementId p choices (payLifeIfSafe := true)).map Action.chooseReplacement

/-- General `.chooseObjects` resolution-choice handler classifying discard,
own-permanent sacrifice/exile, own-permanent return-to-hand, and card-selection
prompts using caller-supplied scoring functions. -/
def chooseScoredObjects (g : Game) (p : PlayerId) (spec : ObjectChoiceSpec)
    (discardScore : GameObject → Int)
    (sacrificeValue : GameObject → Int)
    (bounceScore : GameObject → Int)
    (pickScore : GameObject → Int)
    (preferSingleUnlessDiscard : Bool := false) : Option Action :=
  let live := g.liveObjectCandidates p spec
  if live.isEmpty then none
  else
    let pr := spec.prompt.map Char.toLower
    let isDiscard := spec.acceptDiscardAlias || hasSubstr pr "discard"
    let allOwnBf :=
      live.all fun id => (g.findObject? id).any (fun o => o.isOnBattlefield && g.controllerOf o == some p)
    let isSacOrExileOwn := (hasSubstr pr "exile" || hasSubstr pr "sacrifice") && allOwnBf
    let isBounceOwn := hasSubstr pr "return" && allOwnBf
    let isPickGood :=
      match spec.action with
      | .finishSearch .. | .toHand | .resumeInterp => !isDiscard && !isSacOrExileOwn && !isBounceOwn
      | _ => false
    let (minC, maxC) :=
      match spec.policy with
      | .range lo hi _ _ _ => (lo, hi)
      | .discardOrType cnt _ => (cnt, cnt)
      | .costPick pick _ _ => (pick.count, pick.count)
      | _ => (1, 1)
    if isDiscard then
      let objs := live.filterMap g.findObject?
      let sorted := objs.qsort fun a b => discardScore a > discardScore b
      let cnt :=
        if preferSingleUnlessDiscard && hasSubstr pr "unless" then 1
        else max minC (min 1 maxC)
      let picks := (sorted.extract 0 (min cnt sorted.size)).map (·.id)
      if picks.size == 1 && spec.acceptDiscardAlias then
        match picks[0]? with
        | some id => some (.discard id)
        | none => some (.choosePermanents picks)
      else some (.choosePermanents picks)
    else if isSacOrExileOwn then
      let objs := live.filterMap g.findObject?
      let sorted := objs.qsort fun a b => sacrificeValue a < sacrificeValue b
      let picks := (sorted.extract 0 (max 1 minC)).map (·.id)
      some (.choosePermanents picks)
    else if isBounceOwn then
      let objs := live.filterMap g.findObject?
      let sorted := objs.qsort fun a b => bounceScore a > bounceScore b
      let picks := (sorted.extract 0 (max 1 minC)).map (·.id)
      some (.choosePermanents picks)
    else if isPickGood && maxC >= 1 then
      let objs := live.filterMap g.findObject?
      let sorted := objs.qsort fun a b => pickScore a > pickScore b
      let takeN := min maxC sorted.size
      let picks := (sorted.extract 0 takeN).map (·.id)
      some (.choosePermanents picks)
    else none

/-- Combat-aware attacker selection for two-player games, honoring
`mustAttackIfAble`, flying evasion, safe/lethal pushes, an optional creature to
hold back (`holdBackId?`), and optional planeswalker focus. Falls back to
`Agent.choose` when attack taxes, goad, or special attack restrictions apply. -/
def chooseCombatAttackers (g : Game) (p : PlayerId)
    (holdBackId? : Option ObjectId := none)
    (attackPlaneswalker : Bool := false) : Option Action := Id.run do
  let opp := g.opponent p
  let cands := (g.creaturesControlledBy p).filter g.canAttack
  if cands.isEmpty then return some (.declareAttackers #[])
  let hasSpecialRestrictions :=
    g.attackTaxPerCreature opp > 0 ||
    g.playerCantAttackTarget p opp ||
    g.leftoverFlyingRestriction opp ||
    cands.any (fun c => !c.status.goadedBy.isEmpty || !(g.requiredAttackObjects c).isEmpty)
  if hasSpecialRestrictions then
    return choose g p
  let oppBlockers := (g.creaturesControlledBy opp).filter fun b => !b.status.tapped
  let oppFlyBlockers := oppBlockers.filter fun b => g.hasFlying b || g.hasReach b
  let oppMaxFlyPow := oppFlyBlockers.foldl (fun acc b => max acc (g.power b)) 0
  let oppMaxFlyTgh := oppFlyBlockers.foldl (fun acc b => max acc (g.toughness b)) 0
  let oppMaxGndPow := oppBlockers.foldl (fun acc b => max acc (g.power b)) 0
  let oppL := opponentLife g p
  let atkDmg (c : GameObject) : Int :=
    max 0 (g.power c) * (if g.hasDoubleStrike c then 2 else 1)
  let totalCandDmg : Int := cands.foldl (fun acc c => acc + atkDmg c) 0
  -- Check guaranteed unblocked lethal against opposing blockers (accounting for
  -- double strike, flying/reach, multi-block capacity, and opposing lifelink).
  let oppFlyCap := oppFlyBlockers.foldl (fun acc b => acc + 1 + g.additionalBlockCapacity b) 0
  let oppAllCap := oppBlockers.foldl (fun acc b => acc + 1 + g.additionalBlockCapacity b) 0
  let freeFlyers := cands.filter fun c => some c.id != holdBackId? && g.hasFlying c && atkDmg c > 0
  let minUnblockedFlyDmg : Int :=
    if !oppFlyBlockers.any g.hasLifelink && freeFlyers.size > oppFlyCap then
      let sorted := (freeFlyers.map atkDmg).qsort (· < ·)
      (sorted.extract 0 (freeFlyers.size - oppFlyCap)).foldl (· + ·) 0
    else 0
  let freeAll := cands.filter fun c => some c.id != holdBackId? && atkDmg c > 0
  let minUnblockedAllDmg : Int :=
    if !oppBlockers.any g.hasLifelink && freeAll.size > oppAllCap then
      let sorted := (freeAll.map atkDmg).qsort (· < ·)
      (sorted.extract 0 (freeAll.size - oppAllCap)).foldl (· + ·) 0
    else 0
  if minUnblockedFlyDmg > 0 && minUnblockedFlyDmg >= oppL then
    let ids := (cands.filter fun c =>
      g.mustAttackIfAble c || (some c.id != holdBackId? && g.hasFlying c && atkDmg c > 0)).map (·.id)
    return some (.declareAttackers ids)
  if minUnblockedAllDmg > 0 && minUnblockedAllDmg >= oppL then
    let ids := (cands.filter fun c =>
      g.mustAttackIfAble c || (some c.id != holdBackId? && atkDmg c > 0)).map (·.id)
    return some (.declareAttackers ids)
  let oppPw? :=
    (g.permanentsOf opp).find? fun o =>
      g.isPlaneswalker o && !g.cantAttackJace p o && !g.planeswalkerAttackedByOneAtMost o &&
        !g.playerCantAttackTarget p opp true
  let mut chosen : Array GameObject := #[]
  for c in cands do
    if g.mustAttackIfAble c then
      chosen := chosen.push c
    else if some c.id == holdBackId? then
      pure ()
    else
      let pow := g.power c
      let tgh := g.toughness c
      let dmg := atkDmg c
      if pow <= 0 then pure ()
      else if g.hasFlying c then
        if oppFlyBlockers.isEmpty then chosen := chosen.push c
        else if tgh > oppMaxFlyPow || dmg >= oppMaxFlyTgh ||
            totalCandDmg >= oppL + 5 then
          chosen := chosen.push c
        else pure ()
      else
        if oppBlockers.isEmpty then chosen := chosen.push c
        else if tgh > oppMaxGndPow || dmg >= 5 || (c.printed.isToken && oppPw?.isSome) then
          chosen := chosen.push c
        else pure ()
  if chosen.isEmpty then return some (.declareAttackers #[])
  match oppPw? with
  | some pw =>
    if attackPlaneswalker then
      let guaranteedLethal :=
        (oppBlockers.isEmpty && chosen.foldl (fun acc c => acc + atkDmg c) 0 >= oppL) ||
        (oppFlyBlockers.isEmpty &&
          (chosen.filter g.hasFlying).foldl (fun acc c => acc + atkDmg c) 0 >= oppL)
      if guaranteedLethal then
        return some (.declareAttackers (chosen.map (·.id)))
      else if oppBlockers.isEmpty then
        let need : Int := (pw.status.loyaltyCounters : Int)
        let mut dmgToPw : Int := 0
        let mut ids : Array ObjectId := #[]
        let mut pws : Array (Option ObjectId) := #[]
        for c in chosen do
          ids := ids.push c.id
          if dmgToPw < need then
            pws := pws.push (some pw.id)
            dmgToPw := dmgToPw + atkDmg c
          else
            pws := pws.push none
        return some (.declareAttackers ids (planeswalkers := pws))
      else
        let ids := chosen.map (·.id)
        let pws := chosen.map (fun _ => some pw.id)
        return some (.declareAttackers ids (planeswalkers := pws))
    else
      return some (.declareAttackers (chosen.map (·.id)))
  | none =>
    return some (.declareAttackers (chosen.map (·.id)))

/-- Combat-aware blocker selection satisfying `optimalMustBlockAssignments`
first, then assigning profitable eats, favorable trades, and lethal/large-damage
chump blocks using `creatureValue`. -/
def chooseCombatBlockers (g : Game) (p : PlayerId)
    (creatureValue : Game → GameObject → Int) : Option Action :=
  let baseMust := (g.optimalMustBlockAssignments p).2
  let attackers :=
    (g.creaturesControlledBy (g.opponent p)).filter fun c => c.status.attackingTarget.isSome
  let blockers := (g.creaturesControlledBy p).filter g.mayDeclareAsBlocker
  if attackers.isEmpty || blockers.isEmpty then
    some (.declareBlockers baseMust)
  else Id.run do
    let mut assigns : Array (ObjectId × ObjectId) := baseMust
    let mut usedBlockers : Array ObjectId := baseMust.map (·.1)
    let mut blockedAttackers : Array ObjectId := baseMust.map (·.2)
    let atkThreat (a : GameObject) : Int :=
      let mult : Int := if g.hasDoubleStrike a then 2 else 1
      g.power a * mult * 10 + (if g.hasLifelink a then 5 else 0)
    let sortedAtks := attackers.qsort fun a b => atkThreat a > atkThreat b
    let life := playerLife g p
    let incomingDmg : Int := sortedAtks.foldl (fun acc a =>
      acc + g.power a * (if g.hasDoubleStrike a then 2 else 1)) 0
    for atk in sortedAtks do
      if blockedAttackers.contains atk.id then continue
      let legalBs := blockers.filter fun b => !usedBlockers.contains b.id && g.canBlock b atk
      if legalBs.isEmpty then continue
      let atkPow := g.power atk
      let atkTgh := g.toughness atk
      let atkDs := g.hasDoubleStrike atk
      let eaters := legalBs.filter fun b =>
        g.power b >= atkTgh && g.toughness b > (if atkDs then atkPow * 2 else atkPow)
      if let some b := (eaters.qsort fun x y => g.power x < g.power y)[0]? then
        assigns := assigns.push (b.id, atk.id)
        usedBlockers := usedBlockers.push b.id
        blockedAttackers := blockedAttackers.push atk.id
        continue
      let trades := legalBs.filter fun b =>
        g.power b >= atkTgh && (if atkDs then g.toughness b > atkPow else true)
      if let some b := (trades.qsort fun x y => creatureValue g x < creatureValue g y)[0]? then
        if creatureValue g b <= creatureValue g atk + 15 ||
            (atkDs && atkPow * 2 >= 6) ||
            incomingDmg >= life - 6 then
          assigns := assigns.push (b.id, atk.id)
          usedBlockers := usedBlockers.push b.id
          blockedAttackers := blockedAttackers.push atk.id
          continue
      if incomingDmg >= life || (atkPow * (if atkDs then 2 else 1) >= 4 && life <= 12) then
        let chumps := legalBs.qsort fun x y => creatureValue g x < creatureValue g y
        if let some b := chumps[0]? then
          assigns := assigns.push (b.id, atk.id)
          usedBlockers := usedBlockers.push b.id
          blockedAttackers := blockedAttackers.push atk.id
    return some (.declareBlockers assigns)

end Mtg.Engine.Agent
