import Mtg.Engine.Game.Trampoline

/-!
# Player Decision Handlers

Top-level handlers for `Pending` decisions: announcements (kicker, gift,
teamwork, repeatable costs), scry/surveil, convoke/improvise, proliferate,
discard, generic/ward payment, optional/branching choices, permanent selection,
resolution exile casting, decline, mulligans, legend rule, trigger stacking,
external randomness (`--norandom`), and CR 616.1 replacement selection.
-/

namespace Mtg.Engine
namespace Game

private def withFreshTaskScopeM {α : Type} (g : Game) (f : Game → Except String (Game × α)) :
    Except String (Game × α) := do
  let prev := g.taskInsertBase
  let (g1, res) ← f { g with taskInsertBase := some g.tasks.size }
  return ({ g1 with taskInsertBase := prev.map (min · g1.tasks.size) }, res)

/-- Continue the proposal window after kicker / gift announcements. -/
def afterOptionalAdditionalCost (g : Game) (p : PlayerId) : Game :=
  match g.proposedSpell, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
  | some prop, some spell =>
    let kwFace := { g.baseCard spell with keywords := g.proposedSpellKeywords prop spell }
    if let some tag := nextRepeatableCostTag? kwFace prop then
      let g := g.change (.pending (.chooseRepeatableCost p tag))
      g.logMsg s!"{(g.player p).name} may announce how many times to pay the additional cost (CR 601.2b)"
    else if kwFace.hasGift && !prop.giftAnnounced then
      let g := g.change (.pending (.chooseGift p))
      g.logMsg s!"{(g.player p).name} may promise a gift (CR 702.174)"
    else if kwFace.teamwork.isSome && !prop.teamworkAnnounced then
      let g := g.change (.pending (.chooseTeamwork p))
      g.logMsg s!"{(g.player p).name} may pay a teamwork cost (CR 702.194)"
    else
      g.afterAdditionalCostAnnounced
  | _, _ => g

def announceRepeatableCost (g : Game) (p : PlayerId) (times : Nat) : Except String Game := do
  match g.pending with
  | .chooseRepeatableCost caster tag =>
    if caster != p then
      throw s!"Only {(g.player caster).name} may announce this additional cost"
    let g ← g.applyRepeatableCostToProposed tag times
    let label :=
      match tag with
      | .multikicker => "multikicker"
      | .squad => "squad"
      | .replicate => "replicate"
      | _ => "additional cost"
    let g :=
      if times == 0 then
        g.logMsg s!"{(g.player p).name} chooses not to pay {label}"
      else
        g.logMsg s!"{(g.player p).name} pays {label} {times} time(s)"
    return g.afterOptionalAdditionalCost p
  | _ => throw "Not time to announce a repeatable additional cost"

def announceKicker (g : Game) (p : PlayerId) (kick : Bool) : Except String Game := do
  match g.pending with
  | .chooseKicker caster =>
    if caster != p then
      throw s!"Only {(g.player caster).name} may announce kicker"
    let origFace? :=
      g.proposedSpell.bind fun prop =>
        (g.findObject? prop.spellId).map fun sp =>
          { g.baseCard sp with keywords := g.proposedSpellKeywords prop sp }
    let g ← g.applyKickerToProposed kick
    let g := g.logMsg
      (if kick && (origFace?.bind (·.kicker)).isNone && (origFace?.bind (·.morph)).isSome then s!"{(g.player p).name} casts the spell face down"
       else if kick && (origFace?.bind (·.kicker)).isNone && (origFace?.bind (·.impending)).isSome then s!"{(g.player p).name} casts the spell for its impending cost"
       else if kick then s!"{(g.player p).name} kicks the spell"
       else s!"{(g.player p).name} pays the printed cost")
    if !kick && origFace?.any (fun f => f.morph.isSome && f.kicker.isNone) then
      match g.proposedSpell, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
      | some prop, some spell =>
        let face := g.baseCard spell
        if prop.cost.containsX then
          return g.change (.pending (.chooseX p))
            |>.logMsg s!"{(g.player p).name} must choose a value for X (CR 107.3a / 601.2b)"
        else if isModalSpellFace face then
          if prop.resolutionCast &&
              !(g.evalSpellModes p spell).any (g.spellModeIsChoosable p · (some prop.spellId)) &&
              !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
            return g.reverseProposedSpell (resumeContinuation := true)
          else
            return g.change (.pending (.chooseMode p))
              |>.logMsg s!"{(g.player p).name} must choose a mode (CR 601.2b)"
        else if face.announcesAdditionalCost then
          return g.change (.pending (.chooseAdditionalCost p))
            |>.logMsg s!"{(g.player p).name} must choose an additional cost (CR 601.2b)"
        else
          return g.afterOptionalAdditionalCost p
      | _, _ => return g.afterOptionalAdditionalCost p
    else
      return g.afterOptionalAdditionalCost p
  | _ => throw "Not time to announce kicker"

def announceGift (g : Game) (p : PlayerId) (to : Option PlayerId) : Except String Game := do
  match g.pending with
  | .chooseGift caster =>
    if caster != p then
      throw s!"Only {(g.player caster).name} may promise a gift"
    if let some opp := to then
      if opp.idx >= g.players.size || opp == p || !g.stillInGame opp ||
          g.areTeammates p opp then
        throw "You must promise the gift to an opponent"
    let g ← g.applyGiftToProposed to
    let g :=
      match to with
      | some opp =>
        g.logMsg s!"{(g.player p).name} promises a gift to {(g.player opp).name}"
      | none =>
        g.logMsg s!"{(g.player p).name} does not promise a gift"
    return g.afterOptionalAdditionalCost p
  | _ => throw "Not time to promise a gift"

def announceTeamwork (g : Game) (p : PlayerId) (pay : Bool) : Except String Game := do
  match g.pending with
  | .chooseTeamwork caster =>
    if caster != p then
      throw s!"Only {(g.player caster).name} may announce teamwork"
    let some prop := g.proposedSpell | throw "No spell is waiting for teamwork"
    if !pay then
      let g := g.changeProposals #[.teamworkPaid false, .teamworkAnnounced true]
      let g := g.logMsg s!"{(g.player p).name} does not pay a teamwork cost"
      return g.afterOptionalAdditionalCost p
    match ((g.findObject? prop.spellId).bind fun o =>
        ({ g.baseCard o with keywords := g.proposedSpellKeywords prop o }).teamwork).orElse
        (fun () => (g.baseCard prop.original).teamwork) with
    | none => throw "That spell has no teamwork"
    | some need =>
      let g := g.change (.pending (.chooseTeamworkCreatures p need))
        |>.changeProposal (.teamworkAnnounced true)
      return g.logMsg
        s!"{(g.player p).name} chooses creatures to tap for teamwork {need}"
  | _ => throw "Not time to announce teamwork"

def payTeamworkCreatures (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .chooseTeamworkCreatures caster need =>
    if caster != p then
      throw s!"Only {(g.player caster).name} may tap creatures for teamwork"
    let some prop := g.proposedSpell | throw "No spell is waiting for teamwork"
    if !g.proposalCostPromptStillPayable p g.pending then
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    let mut total : Int := 0
    let mut seen : Array ObjectId := #[]
    for id in ids do
      if seen.contains id then
        throw "A creature cannot be tapped twice for the same teamwork cost"
      seen := seen.push id
      let some o := g.findObject? id | throw "no such object"
      if !(o.isOnBattlefield && g.isCreature o && g.controlledBy o p) then
        throw s!"{g.name o} is not a creature you control"
      if o.status.tapped then
        throw s!"{g.name o} is already tapped"
      total := total + g.power o
    if total < (need : Int) then
      throw s!"Tapped creatures must have total power {need} or more"
    let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
    let face := g.baseCard spell
    let mut g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.teamwork ids])
      (cause := some (.costPayment .teamwork p (some spell.id))))
    g := g.change (.pending .none)
      |>.changeProposals #[.teamworkPaid true, .teamworkAnnounced true, .teamworkCreatures ids, .teamworkNeed (some need)]
    g := g.logMsg s!"{(g.player p).name} announces teamwork"
    -- “If this spell was cast using teamwork, choose both instead.”
    let effModes := g.evalSpellModes p spell
    let teamworkBoth := face.modalSpec?.any fun ms =>
      match ms.altCountIf? with
      | some (.castPred (.teamworkPaid .this), _, _) => true
      | _ => false
    if teamworkBoth &&
        effModes.all (fun m => g.spellModeIsChoosable p m (some spell.id)) then
      let chosen := g.chosenModesOf spell
      for i in [0:effModes.size] do
        if !chosen.contains i then
          g := (if (g.chosenModesOf spell).isEmpty then g.setProposedMode i else g.addProposedExtraMode i)
      g := g.logMsg s!"{(g.player p).name} chooses both modes (teamwork)"
    return g.afterOptionalAdditionalCost p
  | _ => throw "Not time to tap creatures for teamwork"

def uniqueObjectIds (ids : Array ObjectId) : Bool :=
  Id.run do
    let mut seen : Array ObjectId := #[]
    for id in ids do
      if seen.contains id then
        return false
      seen := seen.push id
    return true

def isPermutation (a b : Array ObjectId) : Bool :=
  a.size == b.size && uniqueObjectIds a && a.all (fun x => b.contains x)

/-- Check that `top ++ rest` rearranges the `count` cards `p` is looking at
as `q`'s pending scry or surveil. -/
def checkLookedPiles (g : Game) (p q : PlayerId) (count : Nat)
    (top rest : Array ObjectId) (verb rule : String) : Except String Unit := do
  if p != q then
    throw s!"Only {(g.player q).name} may {verb}"
  if !uniqueObjectIds (top ++ rest) then
    throw "Duplicate card"
  if !isPermutation (top ++ rest) (g.scryLookedIds p count) then
    throw s!"{verb.capitalize} must rearrange the cards you looked at ({rule})"

/-- Log putting `top` back on top, unless they stay in the looked-at order. -/
def logPutOnTop (g : Game) (p : PlayerId) (looked top : Array ObjectId) : Game :=
  Id.run do
    let mut g := g
    if top != looked then
      for id in top do
        g := g.logMsg
          s!"{(g.player p).name} puts {g.name (g.object! id)} on top of their library"
    return g

/-- Finish scrying: put `bottom` on the bottom (first = new bottom) and `top`
on top (last = new top) of the library, each pile in the given order (CR 701.22). -/
def finishScry (g : Game) (p : PlayerId) (top bottom : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .scry q count asked =>
    g.checkLookedPiles p q count top bottom "scry" "CR 701.22"
    let (g, _) := g.withFreshTaskScope fun g => Id.run do
      let looked := g.scryLookedIds p count
      let cause := some (g.resolvingOrRuleCause p)
      let mut g := g.change (.pending .none)
      for id in bottom do
        g := g.logMsg
          s!"{(g.player p).name} puts {g.name (g.object! id)} on the bottom of their library"
      g := g.logPutOnTop p looked top
      let happened :=
        GameEvent.looked g.turnNumber p count false asked
          (top := top) (rest := bottom) (cause := cause)
      return ((g.record happened).finishLibraryLookCore, ())
    return g.finishAndGrantPriority
  | .surveil .. => throw "You are surveilling, not scrying; use surveil (CR 701.25)"
  | _ => throw "Not time to scry (CR 701.22)"

/-- Finish surveilling: put `graveyard` into the graveyard in that order and
`top` back on top (last = new top) of the library (CR 701.25). -/
def finishSurveil (g : Game) (p : PlayerId) (top graveyard : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .surveil q count asked =>
    g.checkLookedPiles p q count top graveyard "surveil" "CR 701.25"
    let (g, _) := g.withFreshTaskScope fun g =>
      let looked := g.scryLookedIds p count
      let cause := some (g.resolvingOrRuleCause p)
      let g := ((g.change (.pending .none)).logPutOnTop p looked top).withBatch cause fun g =>
        let happened :=
          GameEvent.looked g.turnNumber p count true asked
            (top := top) (rest := graveyard) (cause := cause)
        (g.record happened).surveilMoveLoop p graveyard cause
      (g.finishLibraryLookCore, ())
    return g.finishAndGrantPriority
  | .scry .. => throw "You are scrying, not surveilling; use scry (CR 701.22)"
  | _ => throw "Not time to surveil (CR 701.25)"

/-- Remove one symbol a convoking creature of `colors` can pay: a colored
(or hybrid) symbol of one of its colors, else one generic mana (ruling 865). -/
def convokePayOne (cost : ManaCost) (colors : ColorSet) : Option ManaCost :=
  let syms := cost.symbols
  let without (i : Nat) : Array ManaSymbol := syms.extract 0 i ++ syms.extract (i + 1) syms.size
  let colored := syms.findIdx? (fun s =>
    match s with
    | .colored c => colors.contains c
    | .hybrid a b => colors.contains a || colors.contains b
    | .twobrid c => colors.contains c
    | _ => false)
  match colored with
  | some i => some { symbols := without i }
  | none =>
    match syms.findIdx? (fun s => match s with | .generic n => n > 0 | _ => false) with
    | some i =>
      match syms[i]! with
      | .generic n =>
        if n == 1 then some { symbols := without i }
        else some { symbols := syms.set! i (.generic (n - 1)) }
      | _ => none
    | none => none

/-- Convoke (CR 702.51a) and improvise (CR 702.126a). -/
def convoke (g : Game) (p : PlayerId) (ids : Array ObjectId) : Except String Game := do
  match g.pending, g.proposedSpell with
  | .activateManaAbilities q, some prop =>
    if p != q then
      throw s!"Only {(g.player q).name} may pay"
    let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
    let hasConvoke := prop.kind == .spell && KeywordAbility.hasConvoke (g.currentKeywords spell)
    let hasImprovise := prop.kind == .spell && g.spellHasImprovise (g.baseCard spell) p (spellObj? := some spell)
    if !hasConvoke && !hasImprovise then
      throw s!"{g.name spell} doesn't have convoke or improvise (CR 702.51 / 702.126)"
    g.withProposalActionM .costAction fun g => do
      let (g, (cost, tapped)) ← g.withBatchExcept none fun g => do
        let mut g := g
        let mut cost := prop.cost
        let mut tapped := prop.tapped
        for id in ids do
          let some o := g.findObject? id | throw "no such object"
          if !(o.isOnBattlefield && g.controlledBy o p) then
            throw s!"You don't control {g.name o}"
          if o.status.tapped then
            throw s!"{g.name o} is already tapped (ruling 863)"
          if prop.teamworkCreatures.contains id then
            throw s!"{g.name o} was already chosen for teamwork"
          if hasConvoke && g.isCreature o then
            match convokePayOne cost (g.colors o) with
            | none => throw s!"{g.name o} can't pay for any of the remaining cost"
            | some c => cost := c
            g := g.becomeTapped o (cause := some (.costPayment .convoke p (some prop.spellId)))
            g := g.logMsg s!"{(g.player p).name} taps {g.name o} to convoke {g.name spell}"
          else if hasImprovise && g.isArtifact o then
            if cost.genericCount == 0 then
              throw s!"No generic mana is left for {g.name o} to pay (CR 702.126a)"
            cost := cost.reduceGeneric 1
            g := g.becomeTapped o (cause := some (.costPayment .tap p (some prop.spellId)))
            g := g.logMsg s!"{(g.player p).name} taps {g.name o} for improvise"
          else
            throw s!"{g.name o} can't help pay for {g.name spell}"
          tapped := tapped.push id
        return (g, (cost, tapped))
      return g.changeProposals #[.cost cost, .tapped tapped]
  | _, _ => throw "No spell is being paid for (CR 601.2h)"

/-- Proliferate once (CR 701.34a). -/
def finishProliferate (g : Game) (p : PlayerId) (chosen : Array Target) :
    Except String Game := do
  match g.pending with
  | .chooseProliferate q remaining =>
    if p != q then
      throw s!"Only {(g.player q).name} may proliferate"
    if chosen.toList.eraseDups.length != chosen.size then
      throw "Choose each permanent or player at most once"
    for t in chosen do
      match t with
      | .permanent id =>
        let some o := g.findObject? id | throw "no such object"
        if !o.isOnBattlefield then
          throw s!"{g.name o} is not a permanent on the battlefield (CR 701.34a)"
        if !o.status.hasCounters then
          throw s!"{g.name o} has no counters"
      | .player pid =>
        let pl := g.player pid
        if !g.stillInGame pid then
          throw s!"{pl.name} is no longer in the game (CR 701.34a / 800.4a)"
        if g.teamPoison pid == 0 && !pl.counters.any (fun (_, c) => c > 0) then
          throw s!"{pl.name} has no counters"
      | .card _ =>
        throw "Only permanents and players can be chosen (CR 701.34a)"
    let (g, _) := g.withFreshTaskScope fun g =>
      let cause := some (g.resolvingOrRuleCause p)
      let g := (g.change (.pending .none)).withBatch cause fun g =>
        g.finishProliferateLoop p chosen #[] #[] chosen.isEmpty 0 cause
      let g :=
        if let .chooseReplacement .. := g.pending then
          if remaining > 1 then
            g.chainWork (.restorePending (.chooseProliferate p (remaining - 1)))
          else g
        else if remaining > 1 then
          g.change (.pending (.chooseProliferate p (remaining - 1)))
        else g
      (g, ())
    if remaining > 1 then return g
    else return g.finishResolutionChoice
  | _ => throw "Not time to proliferate (CR 701.34)"

/-- Shared pending-discard core (CR 701.9). -/
def discardPendingCard (g : Game) (p q : PlayerId) (id : ObjectId)
    (logSuffix : String := "") (cause : Option EventCause := none) :
    Except String (Game × GameObject) := do
  if p != q then
    throw s!"Only {(g.player q).name} may discard"
  if !(g.player p).hand.contains id then
    throw "That card is not in your hand"
  let some card := g.findObject? id | throw "no such object"
  if !isDiscardableCard card then
    throw s!"{g.name card} is not a card and can't be discarded (CR 108.2b / 111.8)"
  let owner := card.owner
  let msg := s!"{(g.player p).name} discards {g.name card}{logSuffix}"
  let g := g.change (.pending .none)
  let (g, _) := g.move id (.graveyard owner) none (verb := some .discard)
    (actor := some p) (cause := cause)
  let g :=
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.logDiscardIfInGraveyard id owner msg))
    else if (g.followMovedToZone? id (· == .graveyard owner)).isSome then
      g.logMsg msg
    else g
  return (g, card)

/-- Discard `id` from hand (CR 701.9). -/
def discardForDraw (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  match g.pending with
  | .mayDiscardDraw q n =>
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let (g, _) ← g.discardPendingCard p q id
      let g :=
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishDiscardForDrawMay p n)
        else
          g.finishDiscardForDrawMay p n
      return (g, ())
    return g.finishAndGrantPriority
  | .maySacArtifactOrDiscard q n =>
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let (g, _) ← g.discardPendingCard p q id
      return (g.finishSacArtifactOrDiscardDraw p n, ())
    return g.finishAndGrantPriority
  | .chooseDiscardCard q remaining =>
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let (g, card) ← g.discardPendingCard p q id
      let g :=
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishChooseDiscardCard p card remaining)
        else
          g.finishChooseDiscardCard p card remaining
      return (g, ())
    return g.finishAndGrantPriority
  | .recruitDiscard q =>
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let (g, card) ← g.discardPendingCard p q id
      let isLand := g.isLand card
      let g :=
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishRecruitDiscard p isLand)
        else
          g.finishRecruitDiscard p isLand
      return (g, ())
    return g.finishAndGrantPriority
  | .discardForAdditionalCost q =>
    if q != p then
      throw s!"Only {(g.player q).name} may discard"
    let some prop := g.proposedSpell | throw "No spell is waiting for an additional cost"
    if !g.proposalCostPromptStillPayable p g.pending then
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    let isResCast := prop.resolutionCast
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let g ← g.withProposalActionM .costAction fun g => do
        let (g, _) ← g.discardPendingCard p q id
          (cause := some (.costPayment .discard p (some prop.spellId)))
        return g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.discard id])
          (cause := some (.costPayment .discard p (some prop.spellId))))
      return (g, ())
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    if prop.kind == .turnFaceUp then
      return g.completeTurnFaceUp prop.caster prop.spellId
    let some spellObj := g.findObject? prop.spellId |
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    if !paused && (!g.stillInGame prop.caster || spellObj.zone != .stack ||
        prop.maxCastManaValue?.any (fun mx => g.objectManaValue spellObj > mx)) then
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    let clearPending : Array EngineChange :=
      if paused then #[] else #[.pending .none]
    let g := g.changes (clearPending ++ #[EngineChange.consecutivePasses 0])
    let g := g.becomeCast prop.caster spellObj (grantPriority := !isResCast)
    if g.pending != .none || g.afterRandom != .none || g.over then
      return g
    else if isResCast then
      return g.finishResolutionChoice
    else
      return g.resumeAfterBecomeCast
  | .payWard q spellId cost _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may discard for ward"
    let env : EvalEnv := { controller := p }
    let itemAllowsDiscard : CostItem → Bool
      | .discard _ .hand => true
      | .discard _ (.matching pred) =>
        (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) pred
      | _ => false
    let legal :=
      cost.items.any fun
        | .or choices => choices.any fun ch => ch.items.any itemAllowsDiscard
        | item => itemAllowsDiscard item
    if !legal then
      throw "That card cannot pay this ward"
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let (g, _) ← g.discardPendingCard p q id (logSuffix := " (ward)")
        (cause := some (.costPayment .ward p (some spellId)))
      return (g, ())
    return g.finishWardAndDrain
  | _ => throw "Not time to discard a card (CR 701.9)"

/-- Pay a pending generic-mana “you may pay” or “unless pays” cost. -/
def payGeneric (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .mayPayGeneric q n =>
    if p != q then
      throw s!"Only {(g.player q).name} may pay \{{n}}"
    if !(g.player p).manaPool.canPay (ManaCost.ofGeneric n) then
      throw s!"{(g.player p).name} cannot pay \{{n}}"
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let forObj :=
        g.resolvingAbility <|> g.resolvingSpell <|> (g.currentResolvingContext?.bind Prod.fst)
      let g ← g.payCost p (ManaCost.ofGeneric n) (forObject := forObj)
      let g := g.logMsg s!"{(g.player p).name} pays \{{n}}"
      return ((g.change (.pending .none)).draw p 1, ())
    return g.finishAndGrantPriority
  | .payOrLetCounter q n _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may pay \{{n}}"
    if !(g.player p).manaPool.canPay (ManaCost.ofGeneric n) then
      throw s!"{(g.player p).name} cannot pay \{{n}}"
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let forObj :=
        g.resolvingAbility <|> g.resolvingSpell <|> (g.currentResolvingContext?.bind Prod.fst)
      let g ← g.payCost p (ManaCost.ofGeneric n) (forObject := forObj)
      let g := g.logMsg s!"{(g.player p).name} pays \{{n}}"
      let g := g.changes #[
        .pending .none,
        .bindStepOutcome interpChoiceVar { succeeded := true }]
      return (g, ())
    return g.finishAndGrantPriority
  | .payWard q _ cost _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may pay ward"
    let manaToPay? : Option ManaCost :=
      if cost.isManaOnly && cost.mana.includesManaPayment then some cost.mana
      else
        cost.items.findSome? fun
          | .or choices =>
            choices.findSome? fun ch =>
              if ch.isManaOnly && ch.mana.includesManaPayment then some ch.mana else none
          | _ => none
    let some mc := manaToPay? | throw "Not time to pay generic mana"
    if !(g.player p).manaPool.canPay mc then
      throw s!"{(g.player p).name} cannot pay {mc}"
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let forObj :=
        g.resolvingAbility <|> g.resolvingSpell <|> (g.currentResolvingContext?.bind Prod.fst)
      let g ← g.payCost p mc (forObject := forObj)
      return (g.logMsg s!"{(g.player p).name} pays {mc} (ward)", ())
    return g.finishWardAndDrain
  | _ => throw "Not time to pay generic mana"

/-- Accept an optional interpreter choice (`Pending.mayResolve`) and resume. -/
def acceptMay (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .mayResolve q =>
    if p != q then
      throw s!"Only {(g.player q).name} may accept"
    let g := g.changes #[
      .pending .none,
      .bindStepOutcome interpChoiceVar { succeeded := true }]
    return g.finishAndGrantPriority
  | _ => throw "Nothing to accept now"

/-- Apply alternative `idx` of a pending resolution-time `chooseModes` choice
(`Pending.chooseTriggerOr`), resuming the suspended `InterpCont.chooseBranch`. -/
def chooseTriggerOr (g : Game) (p : PlayerId) (idx : Nat) : Except String Game := do
  match g.pending with
  | .chooseTriggerOr q =>
    if p != q then throw s!"Only {(g.player q).name} may choose"
    let validIdx : Bool :=
      match g.topInterp? with
      | some st =>
        match st.stack.back? with
        | some (.chooseBranch branches _) => idx < branches.size
        | _ => false
      | none => false
    if !validIdx then throw "No such choice"
    let g := g.changes #[
      .pending .none,
      .bindStepOutcome interpChoiceVar { movedCount := idx, succeeded := true }]
    let g := g.record (GameEvent.facedDilemma g.turnNumber p
      (source? := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)))
    return g.finishAndGrantPriority
  | _ => throw "Not time to choose"

/-- Apply alternative `idx` of a pending `Pending.chooseLibraryPlacement` choice
(either an interpreter `chooseBranch` or direct top=0 / bottom=1 placement). -/
def chooseSpellOr (g : Game) (p : PlayerId) (idx : Nat) : Except String Game := do
  match g.pending with
  | .chooseTriggerOr _ => g.chooseTriggerOr p idx
  | .chooseLibraryPlacement q id? =>
    let branch? : Option (Array Instruction × Bool) :=
      g.topInterp?.bind fun st =>
        match st.stack.back? with
        | some (.chooseBranch branches isLib) => some (branches, isLib)
        | _ => none
    match branch? with
    | some (branches, isLib) =>
      if p != q then
        let what := if isLib then "top or bottom" else "an effect"
        throw s!"Only {(g.player q).name} may choose {what}"
      if idx >= branches.size then
        throw "No such choice"
      if isLib then
        let some id := id? | throw "no such object"
        let some o := g.findObject? id | throw "no such object"
        if !o.isOnBattlefield then
          throw s!"{g.name o} is no longer on the battlefield"
      let g := g.changes #[
        .pending .none,
        .bindStepOutcome interpChoiceVar { movedCount := idx, succeeded := true }]
      return g.finishAndGrantPriority
    | none =>
      if p != q then
        throw s!"Only {(g.player q).name} may choose top or bottom"
      if idx > 1 then throw "No such choice"
      let some id := id? | throw "no such object"
      let some o := g.findObject? id | throw "no such object"
      if !o.isOnBattlefield then
        throw s!"{g.name o} is no longer on the battlefield"
      let (g, _) := g.withFreshTaskScope fun g =>
        ((g.change (.pending .none)).putOnOwnerLibrary o (top := idx == 0), ())
      return g.finishAndGrantPriority
  | _ => throw "Not time to choose library placement"

/-- Put the pending card on top or bottom of its owner's library. -/
def chooseLibrarySide (g : Game) (p : PlayerId) (top : Bool) : Except String Game := do
  let hasBranch : Bool :=
    match g.topInterp? with
    | some st =>
      match st.stack.back? with
      | some (.chooseBranch _ _) => true
      | _ => false
    | none => false
  if hasBranch then
    g.chooseSpellOr p (if top then 0 else 1)
  else
    match g.pending with
    | .chooseLibraryPlacement q id? =>
      if p != q then
        throw s!"Only {(g.player q).name} may choose top or bottom"
      let some id := id? | throw "no such object"
      let some o := g.findObject? id | throw "no such object"
      if !o.isOnBattlefield then
        throw s!"{g.name o} is no longer on the battlefield"
      let (g, _) := g.withFreshTaskScope fun g =>
        ((g.change (.pending .none)).putOnOwnerLibrary o (top := top), ())
      return g.finishAndGrantPriority
    | _ => throw "Not time to choose library placement"

/-- Attach Equipment, tap Humans, pay teamwork, or batch-discard, depending on pending. -/
def choosePermanents (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .mayAttachEquipment q hostId sourceId =>
    if p != q then
      throw s!"Only {(g.player q).name} may attach Equipment"
    if ids.size != 1 then
      throw "Choose one Equipment to attach"
    let some eq := g.findObject? ids[0]! | throw "no such object"
    if !(eq.isOnBattlefield && g.isEquipment eq && g.controlledBy eq p) then
      throw s!"{g.name eq} is not an Equipment you control"
    let some host := g.findObject? hostId | throw "The creature is no longer in play"
    if !host.isOnBattlefield then
      throw s!"{g.name host} is no longer on the battlefield"
    if sourceId.isSome && !g.canBeTargetedBy p host sourceId then
      throw "The target is no longer legal"
    let (g, _) := g.withFreshTaskScope fun g =>
      (if g.canAttachEquipmentTo eq host then
        (g.change (.pending .none)).attachSourceTo eq host
      else
        g.change (.pending .none), ())
    return g.finishAndGrantPriority
  | .tapHumans q =>
    if p != q then
      throw s!"Only {(g.player q).name} may tap Humans"
    if !uniqueObjectIds ids then
      throw "Duplicate card"
    let (g, _) ← g.withFreshTaskScopeM fun g => do
      let (g, _) ← (g.change (.pending .none)).withBatchExcept none fun g => do
        let mut g := g
        let mut n : Nat := 0
        for id in ids do
          let some o := g.findObject? id | throw "no such object"
          if !(o.isOnBattlefield && g.controlledBy o p && g.hasSubtype o .human &&
              !o.status.tapped) then
            throw s!"{g.name o} is not an untapped Human you control"
          g := g.becomeTapped o
          n := n + 1
        return (g, n)
      return (g, ())
    return g.finishAndGrantPriority
  | .chooseTeamworkCreatures _ _ =>
    g.payTeamworkCreatures p ids
  | .chooseDiscardCard q remaining =>
    if p != q then
      throw s!"Only {(g.player q).name} may discard"
    if !uniqueObjectIds ids then
      throw "Duplicate card"
    let hand := g.discardableHandIds p
    if !ids.all hand.contains then
      throw "That card is not in your hand"
    if g.thirstDiscardsLeft > 0 then
      let nReq := Nat.min g.thirstDiscardsLeft hand.size
      let isSingleEscape :=
        ids.size == 1 && (g.findObject? ids[0]!).any (fun c => g.hasType c g.thirstDiscardType)
      let isFullDiscard := ids.size == nReq && ids.size > 0
      if !isSingleEscape && !isFullDiscard then
        throw s!"Choose one {g.thirstDiscardType.oracleWord} card or {nReq} card(s) from your hand"
    else
      let want := if g.pendingDiscardsLeft > 0 then g.pendingDiscardsLeft else 1
      let nReq := Nat.min want hand.size
      if ids.size != nReq || ids.isEmpty then
        throw s!"Choose {nReq} card(s) from your hand"
    let (g, _) := g.withFreshTaskScope fun g =>
      let g := g.changes #[.pending .none, .thirstDiscardsLeft 0, .pendingDiscardsLeft 0]
      let pairs := ids.map (fun cid => (p, cid))
      let g :=
        if g.discardBatch.isSome then
          let g := g.discardMultiHandIdsLoop pairs (logEach := true)
          if let .chooseReplacement .. := g.pending then
            let g := g.chainWork (.finishPostStep .closeDiscardBatchStep)
            if !remaining.isEmpty then
              g.chainWork
                (.finishPostStep (.continueAfterDiscardStep remaining false (max 1 g.discardCountPerPlayer)))
            else g
          else
            let g := g.closeCurrentDiscardBatch
            if !remaining.isEmpty then
              g.continueAfterDiscard remaining (samePlayer := false) (count := max 1 g.discardCountPerPlayer)
            else g
        else
          let g := g.withBatch none fun g =>
            g.discardMultiHandIdsLoop pairs (logEach := true)
          if !remaining.isEmpty then
            if let .chooseReplacement .. := g.pending then
              g.chainWork
                (.finishPostStep (.continueAfterDiscardStep remaining false (max 1 g.discardCountPerPlayer)))
            else
              g.continueAfterDiscard remaining (samePlayer := false) (count := max 1 g.discardCountPerPlayer)
          else g
      (g, ())
    return g.finishAndGrantPriority
  | _ => throw "Not time to choose permanents"

/-- Cast an exiled card as an ability resolves (CR 601.2 / 608.2g). -/
def castExiledAsAbilityResolves (g : Game) (p : PlayerId) (id : ObjectId) :
    Except String Game := do
  match g.pending with
  | .mayCastExiledElseDamage q cardId _ _ maxMv? =>
    if p != q then
      throw s!"Only {(g.player q).name} may cast that card"
    if id != cardId then
      throw "That isn't the exiled card"
    let some card := g.findObject? id | throw "no such object"
    let origSnap := g.snapshot card
    let face := g.baseCard card
    let perms := g.playPermissionsFor p card
    let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
    let hasNonPayLifePerm :=
      perms.any (fun pm => !pm.payLifeEqualManaValue) ||
        (card.zone == .exile && g.mayCastExiledBySource p card)
    let rawPerm := g.paidResolutionOrigPerm? p card (face? := some face)
    let payLifeOnlyUnpayable :=
      card.isCopy && rawPerm.isNone && hasPayLifePerm && !hasNonPayLifePerm &&
        !g.canPayLife p (g.objectManaValue card)
    let origPerm : Option PlayPermission :=
      some (rawPerm.getD { player := p, ignoreTiming := true })
    if g.cantCastSpellsThisTurn p then
      throw "You can't cast spells this turn (CR 101.2)"
    if g.splitSecondOnStack then
      throw "A spell with split second is on the stack (CR 702.61a)"
    if g.combatLocksNonManaAbilities then
      throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    if g.opponentsCantCastOnActiveTurn p then
      throw "Opponents can't cast spells during that player's turn"
    if !isCastableObject card then
      throw s!"{g.name card} can't be cast"
    if payLifeOnlyUnpayable then
      throw s!"{(g.player p).name} can't pay {g.objectManaValue card} life to cast {face.name} (CR 119.4)"
    let forcedPerm :=
      (card.isCopy && hasPayLifePerm && !hasNonPayLifePerm) ||
        rawPerm.any (fun pm =>
          pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
    let kwFace := { face with keywords := g.currentKeywords card }
    let canMorph :=
      !forcedPerm && kwFace.morph.isSome && kwFace.kicker.isNone &&
        !g.spellNameForbidden ""
    if g.isLand card && !canMorph then
      throw "An effect that lets you cast a card doesn't let you play a land (ruling 855)"
    if !canMorph then
      if let some mx := maxMv? then
        if g.actualCastManaValue card face > mx then
          throw s!"{face.name}'s mana value exceeds {mx} (CR 701.57a)"
      if g.spellNameForbidden face.name then
        throw s!"Spells named {face.name} can't be cast"
      if let some err := g.castRestrictionError? p card.id face then
        throw err
      let tcs := g.evalLayer3 card
      if isModalSpellFace face &&
          !(effectiveSpellModes face).any (fun e =>
            let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
            g.spellModeIsChoosable p m (some card.id)) &&
          !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
        throw s!"{face.name} has no mode with a legal target"
      if !isModalSpellFace face && (face.requiresTarget || face.isAura) &&
          !g.castFaceHasLegalTarget p face tcs (some card.id) && !face.allowsZeroTargets then
        throw s!"{face.name} requires a target"
      if let some err := g.mandatorySacrificeError? p card.id face then
        throw err
    let g := g.pushProposalScope p (.spell false)
    let (g', newId) ← g.withFreshTaskScopeM fun g => do
      let g := g.change (.pending .none)
      let (g, newId) := g.move id .stack (some p) (verb := some .cast) (actor := some p)
        (cause := some (.gameRule .spellCast))
      let some spellObj := (g.findObject? newId).filter (·.zone == .stack)
        | throw s!"{face.name} cannot be moved to the stack"
      let stackFace := g.baseCard spellObj
      let g := g.putStackEntry p newId
      let g := g.record (GameEvent.proposed g.turnNumber newId p card.zone
        (.alternative "permission"))
      let g := g.logMsg s!"{(g.player p).name} casts {stackFace.name} as the ability resolves"
      let preSpell := { spellObj with
        id := card.id
        zone := card.zone
        exiledBy := card.exiledBy
        controller := some p }
      let altCostUsed := origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue)
      let cost := g.playManaCost preSpell stackFace (origPerm := origPerm)
        (flashback := some false) (explicitAltCost := false)
        (useImplicitPermissions := false)
      let lifeInstead :=
        if origPerm.any (·.payLifeEqualManaValue) then g.objectManaValue spellObj else 0
      let needsSacrifice := (g.mandatorySacrificeFilterFor? spellObj stackFace).isSome
      let prop : ProposedSpell := {
        caster := p
        cost
        spellId := newId
        original := card
        originalSnapshot := origSnap
        origPerm
        needsSacrificeOther := needsSacrifice
        payLife := lifeInstead
        alternativeCost := altCostUsed
        resolutionCast := true
        resolutionIgnoreTiming := true
        maxCastManaValue? := maxMv?
      }
      return (g.beginResolutionCastTargets p prop, newId)
    return if g'.pending == .none && (g'.findObject? newId).any (·.zone == .stack) then
      g'.finishResolutionChoice
    else g'
  | _ => throw "No exiled card may be cast now"

/-- Decline an optional choice or choose no target for an “up to” ability. -/
def decline (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .chooseMode q =>
    if p != q then throw s!"Only {(g.player q).name} may choose modes"
    if let some prop := g.proposedSpell then
      if !g.sourceStillPayable prop then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
    match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | some spell =>
      if (g.chosenModesOf spell).isEmpty then
        if Game.minModesFor (g.baseCard spell) == 0 then
          let g := g.record (GameEvent.announced g.turnNumber spell.id (modes := #[]))
          return (g.logMsg s!"{(g.player p).name} chooses no modes (CR 700.2)").afterModesChosen p
        throw "Choose a mode (CR 700.2)"
      return (g.logMsg s!"{(g.player p).name} chooses no more modes").afterModesChosen p
    | none => throw "Choose a mode (CR 700.2)"
  | .mayCastExiledElseDamage q _ n sid _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to cast"
    let (g, _) := g.withFreshTaskScope fun g =>
      let src? := sid.bind g.damageSourceById?
      let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} doesn't cast the exiled card"
      (g.dealDamageToEachOpponent p n (source := src?), ())
    return g.finishAndGrantPriority
  | .mayDiscardDraw q _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to discard"
    let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} declines to discard a card"
    return g.finishAndGrantPriority
  | .chooseTargets caster =>
    if caster != p then
      throw s!"Only {(g.player caster).name} may choose targets (CR 601.2c)"
    let some obj := g.objectAwaitingTargets | throw "No spell is waiting for a target (CR 601.2c)"
    if g.canSkipCurrentOptionalSlot obj then
      let spec := g.targetSpecOf obj
      let curPos := g.currentTargetSlot obj
      let (_, grpEnd) := spec.instanceGroupBounds curPos
      let span := ((List.range grpEnd).drop curPos)
      if !span.all spec.isOptionalPos then
        let reqCount := span.filter (!spec.isOptionalPos ·) |>.length
        throw s!"Choose at least {reqCount} target(s) (CR 601.2c)"
      let g := span.foldl (fun acc _ => acc.skipOptionalTargetSlot obj.id) g
      let g := g.logMsg
        s!"{(g.player p).name} chooses no target (CR 603.3d / 601.2c)"
      if g.currentTargetSlot obj < spec.totalPositions then
        return g.change (.pending (.chooseTargets p))
      let g :=
        match g.stackEntry? obj.id with
        | some e => g.setStackEntryTargets obj.id e.targets e.dividedDamage
        | none => g
      if g.proposedSpell.any (·.spellId == obj.id) then
        return g.afterTargetsChosen
      return g.afterTriggerTargetsChosen
    else if g.canFinishOptionalTargets obj then
      let startPos := g.currentTargetSlot obj
      let totalPos := (g.targetSpecOf obj).totalPositions
      let g := (List.range (totalPos - startPos)).foldl
        (fun acc _ => acc.skipOptionalTargetSlot obj.id) g
      let g := g.logMsg
        s!"{(g.player p).name} finishes choosing targets (CR 601.2c)"
      let g :=
        match g.stackEntry? obj.id with
        | some e => g.setStackEntryTargets obj.id e.targets e.dividedDamage
        | none => g
      if g.proposedSpell.any (·.spellId == obj.id) then
        return g.afterTargetsChosen
      return g.afterTriggerTargetsChosen
    else
      match obj.triggeredAbility with
      | some ab =>
        if !(ab.allowsZeroTargets || ab.targetSpec.allowsZero ||
            obj.abilityEffect.any (fun e => e.allowsZeroTargets || e.effectiveTargetSpec.allowsZero)) then
          throw "That ability requires a target (CR 601.2c)"
        let g := g.setStackEntryTargets obj.id #[]
        let g := g.logMsg
          s!"{(g.player p).name} chooses no target (CR 603.3d / 601.2c)"
        return g.afterTriggerTargetsChosen
      | none =>
        let allowZero :=
          (g.targetSpecOf obj).allowsZero ||
          match g.currentSpellEffect obj with
          | some e => e.allowsZeroTargets
          | none =>
            match obj.abilityEffect with
            | some e => e.allowsZeroTargets
            | none => false
        if allowZero then
          let g := g.setStackEntryTargets obj.id #[]
          let g := g.logMsg
            s!"{(g.player p).name} chooses no target (CR 603.3d / 601.2c)"
          if g.proposedSpell.any (·.spellId == obj.id) then
            return g.afterTargetsChosen
          return g.afterTriggerTargetsChosen
        throw "That spell requires a target (CR 601.2c)"
  | .mayPayGeneric q _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to pay"
    let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} declines to pay"
    return g.finishAndGrantPriority
  | .payOrLetCounter q _ spellId =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to pay"
    let (g, _) := g.withFreshTaskScope fun g =>
      let g := g.logMsg s!"{(g.player p).name} does not pay"
      let caster := (g.currentResolvingContext?.bind Prod.snd).getD (g.opponent p)
      let g := g.changes #[
        .pending .none,
        .bindStepOutcome interpChoiceVar { succeeded := false }]
      let g :=
        match spellId with
        | some sid => g.counterStackSpell sid (controller := some caster)
        | none => g
      (g, ())
    return g.finishAndGrantPriority
  | .payWard q spellId _ chosen =>
    if !chosen.isEmpty then
      throw s!"{(g.player p).name} already began sacrificing permanents for ward and must finish"
    if p != q then
      throw s!"Only {(g.player q).name} may decline to pay ward"
    let (g, _) := g.withFreshTaskScope fun g =>
      let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} does not pay ward"
      let wardCtrl := (g.resolvingAbilityObject?.bind (·.controller)).getD (g.opponent p)
      (g.counterStackSpell spellId (controller := some wardCtrl), ())
    return g.finishWardAndDrain
  | .mayAttachEquipment q .. =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to attach Equipment"
    let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} declines to attach Equipment"
    return g.finishAndGrantPriority
  | .mayResolve q =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline"
    let g := g.logMsg s!"{(g.player p).name} declines"
    let g := g.changes #[
      .pending .none,
      .bindStepOutcome interpChoiceVar { succeeded := false }]
    return g.finishAndGrantPriority
  | .tapHumans q =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to tap Humans"
    let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} taps no Humans"
    return g.finishAndGrantPriority
  | .maySacrificeAnotherBolg q _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to sacrifice"
    let g := (g.change (.pending .none)).logMsg
      s!"{(g.player p).name} declines to sacrifice a creature to Bolg"
    return g.finishAndGrantPriority
  | .mayCastFromLooked q _ _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to cast a spell"
    g.chooseCastFromLooked p none
  | .mayPutLandFromHand q =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to put a land onto the battlefield"
    let g := (g.change (.pending .none)).logMsg
      s!"{(g.player p).name} declines to put a land onto the battlefield"
    return g.finishAndGrantPriority
  | .maySacArtifactOrDiscard q _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline"
    let g := (g.change (.pending .none)).logMsg
      s!"{(g.player p).name} declines to sacrifice an artifact or discard a card"
    return g.finishAndGrantPriority
  | .mayPutArtifactFromHand q _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to put an artifact onto the battlefield"
    let g := (g.change (.pending .none)).logMsg
      s!"{(g.player p).name} declines to put an artifact onto the battlefield"
    return g.finishAndGrantPriority
  | .mayHaveVillainConnive q _ _ =>
    if p != q then
      throw s!"Only {(g.player q).name} may decline to have the Villain connive"
    let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} declines to have the Villain connive"
    return g.finishAndGrantPriority
  | .sacrificePermanent q excludeId =>
    if p != q then
      throw s!"Only {(g.player q).name} may act on that cost"
    if (g.proposedSpell.isNone || g.proposalCostPromptStillPayable p g.pending) &&
        !(g.sacrificeCreatureOrArtifactChoices q excludeId).isEmpty then
      throw "You must sacrifice an artifact or creature"
    g.reverseProposedSpell? (resumeContinuation := true)
  | .discardForAdditionalCost q =>
    if p != q then
      throw s!"Only {(g.player q).name} may act on that cost"
    if (g.proposedSpell.isNone || g.proposalCostPromptStillPayable p g.pending) &&
        !(g.discardableHandIds q).isEmpty then
      throw "You must discard a card"
    g.reverseProposedSpell? (resumeContinuation := true)
  | .chooseDiscardCard q remaining =>
    if g.thirstDiscardsLeft == 0 then
      throw "Not time to decline"
    if p != q then
      throw s!"Only {(g.player q).name} may decline"
    let n := g.thirstDiscardsLeft
    let perPlayer := if n > 1 then n else 0
    let tyWord := g.thirstDiscardType.oracleWord
    let art :=
      match tyWord.toList[0]? with
      | some 'a' | some 'e' | some 'i' | some 'o' | some 'u' => "an"
      | _ => "a"
    let g := g.changes #[
      .thirstDiscardsLeft 0,
      .discardCountPerPlayer perPlayer,
      .pendingDiscardsLeft perPlayer]
    let g := g.logMsg
      s!"{(g.player p).name} declines to discard {art} {tyWord} card; {(g.player p).name} must discard {n} card(s)"
    if (g.discardableHandIds p).isEmpty then
      let (g, _) := g.withFreshTaskScope fun g =>
        (g.continueAfterDiscard (#[p] ++ remaining) (samePlayer := true) (count := max 1 n), ())
      return g.finishAndGrantPriority
    else
      return g
  | .chooseTeamworkCreatures q need =>
    if p != q then
      throw s!"Only {(g.player q).name} may act on that cost"
    if (g.proposedSpell.isNone || g.proposalCostPromptStillPayable p g.pending) &&
        ((g.creaturesControlledBy q).filter (fun c =>
          !c.status.tapped && g.power c > 0)).foldl
          (fun acc c => acc + g.power c) 0 ≥ (need : Int) then
      throw s!"You must tap creatures with total power {need} or more"
    g.reverseProposedSpell? (resumeContinuation := true)
  | _ => throw "Not time to decline"

def keepOpeningHand (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .declareMulligan q =>
    if p != q then
      throw "It's not your turn to declare a mulligan (CR 103.5)"
    let g := g.changePlayer p (.keptOpeningHand true)
    let g := g.logMsg
      s!"{g.player p |>.name} keeps their opening hand of {(g.player p).hand.size}"
    return g.afterDeclaration p
  | _ => throw "Not time to keep an opening hand (CR 103.5)"

/-- Choose which legendary permanent to keep; the rest go to their owners'
graveyards (CR 704.5j). Then resume the CR 704.3 loop on the trampoline. -/
def keepLegend (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  match g.pending with
  | .chooseLegend q name ids =>
    if p != q then
      throw s!"Only {(g.player q).name} may choose which {name} to keep (CR 704.5j)"
    let preBatchLegendIds := g.preBatchLegendChoiceIds p name ids
    let liveIds := g.validLegendChoiceIds p name ids
    if liveIds.size < 2 then
      return (g.change (.pending .none)).finishAndGrantPriority
    if !liveIds.contains id then
      throw s!"Choose one of the legendary permanents named {name} (CR 704.5j)"
    let some kept := g.findObject? id | throw "no such object"
    let others := liveIds.filter (· != id)
    let sweepPreBf? : Option (Array GameObject) :=
      g.tasks.findSomeRev? fun
        | .work (.finishSbaSweep _ pbf ..) => some pbf
        | _ => none
    let preBf :=
      sweepPreBf?.getD
        (if g.currentBatch.isSome then g.openBatch.objects.filter GameObject.isOnBattlefield
         else g.battlefield)
    let (g, _) := g.withFreshTaskScope fun g =>
      let g := g.change (.pending .none) |>.logMsg
        s!"{(g.player p).name} keeps {g.name kept} (legend rule, CR 704.5j)"
      let g := g.withBatch
        (some (.stateBased .legendRule)) fun g => Id.run do
          let mut g := g
          for i in [0:others.size] do
            let other := others[i]!
            match g.findObject? other with
            | some o =>
              if g.isMatchingLegendCandidate p name preBatchLegendIds o then
                g := g.moveToOwnerGraveyard o
                  s!"{g.name o} is put into its owner's graveyard (legend rule, CR 704.5j)"
                  (preBattlefield := some preBf)
                  (cause := some (.stateBased .legendRule))
                if let .chooseReplacement .. := g.pending then
                  let rem := (others.extract (i + 1) others.size).filter fun rid =>
                    (g.findObject? rid).any (g.isMatchingLegendCandidate p name preBatchLegendIds)
                  if !rem.isEmpty then
                    g := g.chainWork
                      (.moveSimultaneousToGraveyard rem (some preBf) (some (.stateBased .legendRule)))
                  return g
            | none => pure ()
          return g
      (g, ())
    return g.finishAndGrantPriority
  | _ => throw "Not time to apply the legend rule (CR 704.5j)"

/-- Put this player's waiting triggered abilities on the stack in the listed
0-based index order into `g.waitingTriggersOf p` (CR 603.3b). -/
def stackTriggers (g : Game) (p : PlayerId) (order : Array Nat) : Except String Game := do
  match g.pending with
  | .chooseTriggerToStack q =>
    if p != q then
      throw s!"Only {(g.player q).name} may choose the order of triggered abilities (CR 603.3b)"
    let mine := g.waitingTriggersOf p
    if order.size != mine.size then
      throw "List each waiting triggered ability index once (CR 603.3b)"
    let mut seen : Array Nat := #[]
    let mut ordered : Array WaitingTrigger := #[]
    for idx in order do
      if idx >= mine.size || seen.contains idx then
        throw "List each waiting triggered ability index once (CR 603.3b)"
      seen := seen.push idx
      ordered := ordered.push mine[idx]!
    let g := (g.change (.pending .none)).logMsg
      s!"{(g.player p).name} chooses the order of triggered abilities (CR 603.3b)"
    let g := g.putTriggerBatch ordered
    if g.over || g.pending != .none || g.afterRandom != .none then
      return g
    let g := g.popEmptyTopContinuationFrames
    let g :=
      if g.hasControlOwner then g
      else g.insertBottomDriver (.receivePriority (g.priorityInstead g.activePlayer) .stackingTriggers)
    return g.runUntilIdleOrPrompt 0
  | _ => throw "Not time to choose triggered-ability order (CR 603.3b)"

/-- Record that this player will mulligan (CR 103.5). -/
def takeMulligan (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .declareMulligan q =>
    if p != q then
      throw "It's not your turn to declare a mulligan (CR 103.5)"
    if (g.player p).keptOpeningHand then
      throw "You already kept your opening hand (CR 103.5)"
    if !g.canTakeMulligan p then
      throw "A player may not take further mulligans after their opening hand would be zero cards (CR 103.5)"
    let g := g.change (.pushWillMulligan p)
    let g := g.logMsg s!"{g.player p |>.name} will take a mulligan (CR 103.5)"
    return g.afterDeclaration p
  | _ => throw "Not time to take a mulligan (CR 103.5)"

/-- Place the listed cards on the bottom of `p`'s library. -/
def putCardsOnBottom (g : Game) (p : PlayerId) (ids : Array ObjectId) : Except String Game := do
  match g.pending with
  | .putOnBottom q n =>
    if p != q then
      throw "Only the player who took a mulligan may put cards on the bottom (CR 103.5)"
    if ids.size != n then
      throw s!"Put exactly {n} card(s) on the bottom of your library (CR 103.5)"
    if !uniqueObjectIds ids then
      throw "Duplicate card"
    let pl := g.player p
    for id in ids do
      match g.findObject? id with
      | none => throw "no such object"
      | some o =>
        if !pl.hand.contains id then
          throw "That card is not in your hand"
        if !isDiscardableCard o then
          throw "You can only put a card from your hand on the bottom of your library"
    let isInGame := g.mulliganToBottom.isEmpty
    let bottomCause : EventCause :=
      if isInGame then g.resolvingOrRuleCause p else .gameRule .mulligan
    let (g, _) := g.withFreshTaskScope fun g =>
      let g := if isInGame then g.change (.pending .none) else g
      let g := g.withBatch (some bottomCause) fun g => Id.run do
        let mut g := g
        let mut placed : Nat := 0
        for i in [0:ids.size] do
          let id := ids[i]!
          match g.findObject? id with
          | none => pure ()
          | some card =>
            let cardName := g.name card
            let ownerName := (g.player p).name
            let libSize := ((g.player p).library.filter (· != id)).size
            let pos : LibraryPosition :=
              if placed == 0 then .bottom else .fromTop (libSize - Nat.min placed libSize)
            let (g', newId) := g.move id (.library p) (libraryPosition := some pos)
              (cause := some bottomCause)
            g := g'
            if let .chooseReplacement .. := g.pending then
              let msg := s!"{ownerName} puts {cardName} on the bottom of their library"
              g := g.chainWork
                (.finishPostStep (.logPutOnOwnerLibrary id p cardName false (some msg)))
              let rem := ids.extract (i + 1) ids.size
              if !rem.isEmpty then
                g := g.chainWork
                  (.finishPostStep (.moveIdsInOrderLoop rem (.library p) "" (some bottomCause) placed (some (id, .library p))))
                for rid in rem do
                  if let some rcard := g.findObject? rid then
                    let rname := g.name rcard
                    let rmsg := s!"{ownerName} puts {rname} on the bottom of their library"
                    g := g.chainWork
                      (.finishPostStep (.logPutOnOwnerLibrary rid p rname false (some rmsg)))
              return g
            if (g.findObject? newId).any (·.zone == .library p) then
              placed := placed + 1
              g := g.logMsg s!"{ownerName} puts {cardName} on the bottom of their library"
        return g
      (g, ())
    let mut g := g
    if isInGame then
      return g.finishAndGrantPriority
    if !g.canTakeMulligan p then
      g := g.changePlayer p (.keptOpeningHand true)
      g := g.logMsg
        s!"{g.player p |>.name} keeps their opening hand of {(g.player p).hand.size}"
    return g.afterBottom p
  | _ => throw "Not time to put cards on the bottom (CR 103.5)"

/-- Apply a `--norandom` permutation or chosen object. -/
def supplyOrder (g : Game) (ids : Array ObjectId) : Except String Game := do
  match g.pending with
  | .resolveRandom req =>
    match req with
    | .shuffleLibrary p =>
      let pl := g.player p
      let ids := if ids.isEmpty then pl.library else ids
      if !isPermutation ids pl.library then
        throw "Shuffle must list each library card once (bottom first), or omit the ids to keep the current order"
      let isPregame := g.pregameRandom != .none
      let shuffleCause : EventCause :=
        match g.pregameRandom with
        | .openingShuffles _ => .gameRule .openingHandDraw
        | .mulliganDraw .. | .mulliganQueue .. => .gameRule .mulligan
        | _ => g.resolvingOrRuleCause p
      if isPregame then
        let g := g.change (.pending .none)
        let g := g.record (GameEvent.shuffled g.turnNumber p ids (cause := some shuffleCause))
        return g.finishAfterRandom true
      else
        let (g, _) := g.withFreshTaskScope fun g =>
          let g := g.change (.pending .none)
          let g := g.record (GameEvent.shuffled g.turnNumber p ids (cause := some shuffleCause))
          (g.finishAfterRandom false, ())
        return g.finishHostRandom
    | .orderInto expected dest cause =>
      let ids := if ids.isEmpty then expected else ids
      if !isPermutation ids expected then
        throw "Order must list each of those cards once, or omit the ids to keep their current order"
      let (g, _) := g.withFreshTaskScope fun g =>
        let g := g.change (.pending .none)
        let g := g.moveIdsInOrder ids dest (cause := cause)
        if let .chooseReplacement .. := g.pending then
          let after := g.afterRandom
          let g :=
            if after != .none then
              (g.change (.afterRandom .none)).chainWork (.finishPostStep (.runAfterRandom after))
            else g
          (g, ())
        else
          (g.finishAfterRandom false, ())
      return g.finishHostRandom
    | .chooseObject choices =>
      match ids[0]?, ids.size with
      | some id, 1 =>
        if !choices.contains id then
          throw "That is not one of the random choices"
        let (g, _) := g.withFreshTaskScope fun g => (g.autoResolveSingleChooseObject id, ())
        return g.finishHostRandom
      | _, _ => throw "Pick exactly one of the listed objects"
    | .chooseIndex _ =>
      throw "Supply an index (random <n> or flip heads/tails)"
  | _ => throw "No random event is waiting for a result"

/-- Apply a `--norandom` index (starting player, coin toss). -/
def supplyIndex (g : Game) (i : Nat) : Except String Game := do
  match g.pending with
  | .resolveRandom (.chooseIndex n) =>
    if i >= n then
      throw s!"Choose a number from 0 to {n - 1}"
    match g.pregameRandom with
    | .setStartingPlayer _ =>
      let g := g.change (.pending .none)
      return finishAfterRandom (g.change (.pregameRandom (.setStartingPlayer i))) true
    | _ =>
      let (g, _) := g.withFreshTaskScope fun g =>
        ((g.change (.pending .none)).finishAfterRandom false, ())
      return g.finishHostRandom
  | .resolveRandom _ =>
    throw "This random event needs an order or a chosen object, not an index"
  | _ => throw "No random event is waiting for a result"

/-- Supply one random answer from `rng` when `g` is waiting on `Pending.resolveRandom`. -/
def resolveOneRandom (g : Game) (rng : Rng) : Rng × Game :=
  match g.pending with
  | .resolveRandom (.shuffleLibrary p) =>
    let (rng, ordered) := rng.shuffle (g.player p).library
    match g.supplyOrder ordered with
    | .ok g' => (rng, g')
    | .error _ => (rng, g)
  | .resolveRandom (.orderInto ids _ _) =>
    let (rng, ordered) := rng.shuffle ids
    match g.supplyOrder ordered with
    | .ok g' => (rng, g')
    | .error _ => (rng, g)
  | .resolveRandom (.chooseObject choices) =>
    if choices.isEmpty then (rng, g)
    else
      let (rng, r) := rng.next
      let chosen := choices[(r.toNat % choices.size)]!
      match g.supplyOrder #[chosen] with
      | .ok g' => (rng, g')
      | .error _ => (rng, g)
  | .resolveRandom (.chooseIndex n) =>
    if n == 0 then (rng, g)
    else
      let (rng, r) := rng.next
      match g.supplyIndex (r.toNat % n) with
      | .ok g' => (rng, g')
      | .error _ => (rng, g)
  | _ => (rng, g)

/-- Resolve all chained `Pending.resolveRandom` requests using `rng`. -/
partial def resolvePendingRandom (g : Game) (rng : Rng) : Rng × Game :=
  match g.pending with
  | .resolveRandom _ =>
    let (rng', g') := g.resolveOneRandom rng
    if g'.pending == g.pending then (rng', g')
    else g'.resolvePendingRandom rng'
  | _ => (rng, g)

/-- Resolve all chained `Pending.resolveRandom` requests using `rng` (defaulting to seed 1). -/
def resolveRandom (g : Game) (rng : Rng := Rng.ofSeed 1) : Game :=
  (g.resolvePendingRandom rng).2

/-- Choose which applicable replacement or prevention effect to apply next (CR 616.1). -/
def chooseReplacement (g : Game) (p : PlayerId) (id : ReplacementId) : Except String Game := do
  match g.pending with
  | .chooseReplacement q choices =>
    if !g.decidesFor p q then
      throw s!"Only {(g.player q).name} may choose a replacement effect"
    let validOpenPrompt : Bool ←
      match id.kind with
      | .asEntersChooseCreatureTypePrompt =>
        throw "Name a creature type"
      | .asEntersChooseCardNamePrompt =>
        throw "Name a nonland card"
      | .asEntersChooseCreatureType sub =>
        if !sub.isCreatureType then
          throw s!"{sub.englishName} is not a creature type"
        pure (choices.contains { id with kind := .asEntersChooseCreatureTypePrompt })
      | .asEntersChooseCardName nm =>
        if !g.isNonlandCardName nm then
          throw s!"{nm} isn't the name of a nonland card (CR 201.4a)"
        pure (choices.contains { id with kind := .asEntersChooseCardNamePrompt })
      | _ => pure false
    let effectiveId :=
      if choices.contains id then id
      else if id.counterKind.isNone then
        (choices.find? (fun c => { c with counterKind := none } == id)).getD id
      else id
    if !choices.contains effectiveId && !validOpenPrompt then
      throw "Replacement effect is not among the applicable choices"
    let chooser := effectiveId.player.getD q
    let g ←
      match effectiveId.kind with
      | .entersUntappedPayLife n =>
        g.payLifeCost chooser n (forObject := effectiveId.object)
      | .entersUntappedBehold beholdId subtype =>
        let okPerm :=
          (g.findObject? beholdId).any (fun o =>
            o.isOnBattlefield && g.controlledBy o chooser && g.hasSubtype o subtype)
        let okHand :=
          (g.player chooser).hand.contains beholdId &&
            (g.findObject? beholdId).any (fun o => isDiscardableCard o && g.hasSubtype o subtype)
        if !okPerm && !okHand then
          throw s!"{(g.player chooser).name} cannot behold that {subtype}"
        let cause := EventCause.costPayment .behold chooser effectiveId.object
        let g := g.withBatch (some cause) fun g =>
          let g :=
            if okHand then
              g.record (GameEvent.revealed g.turnNumber chooser #[beholdId] (cause := some cause))
            else g
          g.record (GameEvent.beheld g.turnNumber chooser subtype (cause := cause))
        pure (g.logMsg s!"{(g.player chooser).name} beholds a {subtype}")
      | .entersUntappedRevealHand revId =>
        let okHand :=
          (g.player chooser).hand.contains revId &&
            (g.findObject? revId).any isDiscardableCard
        if !okHand then
          throw s!"{(g.player chooser).name} cannot reveal that card from hand"
        let cause := EventCause.costPayment .reveal chooser effectiveId.object
        let revName := (g.findObject? revId).map g.name |>.getD "a card"
        let g := g.record (GameEvent.revealed g.turnNumber chooser #[revId] (cause := some cause))
        pure (g.logMsg s!"{(g.player chooser).name} reveals {revName} from their hand")
      | .asEntersChooseColor col =>
        pure (g.logMsg s!"{(g.player chooser).name} chooses {col.englishName}")
      | .asEntersChooseCreatureType sub =>
        pure (g.logMsg s!"{(g.player chooser).name} chooses {sub.englishName}")
      | .asEntersChooseOdd odd =>
        let word := if odd then "odd" else "even"
        pure (g.logMsg s!"{(g.player chooser).name} chooses {word}")
      | .asEntersChooseCardName nm =>
        pure (g.logMsg s!"{(g.player chooser).name} chooses {nm}")
      | .asEntersChooseCardType ct =>
        pure (g.logMsg s!"{(g.player chooser).name} chooses {ct}")
      | .asEntersChooseAnchor anch =>
        pure (g.logMsg s!"{(g.player chooser).name} chooses {anch}")
      | .asEntersChooseNumber nv =>
        pure (g.logMsg s!"{(g.player chooser).name} chooses {nv}")
      | .entersAsCopyCreatureUntilEot tid =>
        let nm := ((g.findObject? tid).map g.name).getD "a creature"
        pure (g.logMsg s!"{(g.player chooser).name} chooses {nm}")
      | .asEntersAttachAura hid =>
        let nm := ((g.findObject? hid).map g.name).getD "a permanent"
        pure (g.logMsg s!"{(g.player chooser).name} attaches it to {nm}")
      | _ => pure g
    let order := (g.replacementOrder.filter (· != effectiveId)).push effectiveId
    let g := (g.changes #[.replacementOrder order, .pending .none]).popEmptyTopContinuationFrames
    let g := g.runUntilIdleOrPrompt 0
    let g :=
      if !g.over && g.pending == .none && g.afterRandom == .none &&
          g.proposedSpell.isNone &&
          (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
        let g := g.reopenDeferredExileCasts
        if g.over then g.completeActiveResolutions
        else if g.pending != .none || g.afterRandom != .none then
          g.ensureControlOwner g.activePlayer
        else g.finishResolutionChoice
      else g
    let g :=
      if g.over || (g.pending == .none && g.afterRandom == .none) then
        g.completeActiveResolutions
      else g
    return g
  | _ =>
    throw "No replacement effect choice is pending"

end Game
end Mtg.Engine
