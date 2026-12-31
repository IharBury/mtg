import Mtg.Engine.Rng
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

/-- Continue the proposal window after optional additional/alternative cost announcements. -/
def afterOptionalAdditionalCost (g : Game) (_p : PlayerId) : Game :=
  g.advanceProposalWindow .afterAdditionalCost

def announceRepeatableCost (g : Game) (p : PlayerId) (times : Nat) : Except String Game := do
  match g.pending with
  | .chooseRepeatableCost caster tag =>
    if caster != p then
      throw s!"Only {g.playerName caster} may announce this additional cost"
    let g ← g.applyRepeatableCostToProposed tag times
    let label :=
      match tag with
      | .multikicker => "multikicker"
      | .squad => "squad"
      | .replicate => "replicate"
      | _ => "additional cost"
    let g :=
      if times == 0 then
        g.logMsg s!"{g.playerName p} chooses not to pay {label}"
      else
        g.logMsg s!"{g.playerName p} pays {label} {times} time(s)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Not time to announce a repeatable additional cost"

def announceAlternativeCast (g : Game) (p : PlayerId) (pay : Bool) : Except String Game := do
  match g.pending with
  | .chooseAlternativeCast caster choice =>
    if caster != p then
      throw s!"Only {g.playerName caster} may announce this alternative cost"
    let g ← g.applyAlternativeCastToProposed choice pay
    let g := g.logMsg
      (match choice, pay with
       | .morph, true => s!"{g.playerName p} casts the spell face down"
       | .impending, true => s!"{g.playerName p} casts the spell for its impending cost"
       | .evoke, true => s!"{g.playerName p} casts the spell for its evoke cost"
       | .escape, true => s!"{g.playerName p} casts the spell for its escape cost"
       | .costSpec, true => s!"{g.playerName p} pays the spell's alternative cost"
       | .overload, true => s!"{g.playerName p} casts the spell for its overload cost"
       | .cleave, true => s!"{g.playerName p} casts the spell for its cleave cost"
       | .freeColorless, true => s!"{g.playerName p} casts the colorless spell for \{0}"
       | .webSlinging, true => s!"{g.playerName p} casts the spell for its web-slinging cost"
       | .mayhem, true => s!"{g.playerName p} casts the spell for its mayhem cost"
       | .bestow, true => s!"{g.playerName p} casts the spell for its bestow cost"
       | .mutate, true => s!"{g.playerName p} casts the spell for its mutate cost"
       | .warp, true => s!"{g.playerName p} casts the spell for its warp cost"
       | .blitz, true => s!"{g.playerName p} casts the spell for its blitz cost"
       | .dash, true => s!"{g.playerName p} casts the spell for its dash cost"
       | .spectacle, true => s!"{g.playerName p} casts the spell for its spectacle cost"
       | .freerunning, true => s!"{g.playerName p} casts the spell for its freerunning cost"
       | .surge, true => s!"{g.playerName p} casts the spell for its surge cost"
       | .prowl, true => s!"{g.playerName p} casts the spell for its prowl cost"
       | .emerge, true => s!"{g.playerName p} casts the spell for its emerge cost"
       | .disturb, true => s!"{g.playerName p} casts the spell for its disturb cost"
       | .moreThanMeetsTheEye, true => s!"{g.playerName p} casts the spell converted for its More Than Meets the Eye cost"
       | _, false => s!"{g.playerName p} pays the printed cost")
    if (choice == .morph && !pay) || choice == .moreThanMeetsTheEye then
      return g.advanceProposalWindow .afterMorph
    else
      return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Not time to announce an alternative cast cost"

def announceKicker (g : Game) (p : PlayerId) (kick : Bool) : Except String Game := do
  match g.pending with
  | .chooseKicker caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may announce kicker"
    let g ← g.applyKickerToProposed kick
    let g := g.logMsg
      (if kick then s!"{g.playerName p} kicks the spell"
       else s!"{g.playerName p} pays the printed cost")
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Not time to announce kicker"

def announceGift (g : Game) (p : PlayerId) (to : Option PlayerId) : Except String Game := do
  match g.pending with
  | .chooseGift caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may promise a gift"
    if let some opp := to then
      if opp.idx >= g.players.size || opp == p || !g.stillInGame opp ||
          g.areTeammates p opp then
        throw "You must promise the gift to an opponent"
    let g ← g.applyGiftToProposed to
    let g :=
      match to with
      | some opp =>
        g.logMsg s!"{g.playerName p} promises a gift to {g.playerName opp}"
      | none =>
        g.logMsg s!"{g.playerName p} does not promise a gift"
    return g.afterOptionalAdditionalCost p
  | _ => throw "Not time to promise a gift"

def announceTeamwork (g : Game) (p : PlayerId) (pay : Bool) : Except String Game := do
  match g.pending with
  | .chooseTeamwork caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may announce teamwork"
    let some prop := g.proposedSpell | throw "No spell is waiting for teamwork"
    if !pay then
      let g := g.changeProposals #[.teamworkPaid false, .teamworkAnnounced true]
      let g := g.logMsg s!"{g.playerName p} does not pay a teamwork cost"
      return g.afterOptionalAdditionalCost p
    match ((g.findObject? prop.spellId).bind fun o =>
        ({ g.baseCard o with keywords := g.proposedSpellKeywords prop o }).teamwork).orElse
        (fun () => (g.baseCard prop.original).teamwork) with
    | none => throw "That spell has no teamwork"
    | some need =>
      let g := g.change (.pending (.resolutionChoice p (.payProposalCost prop.spellId (.teamworkCreatures need))))
        |>.changeProposal (.teamworkAnnounced true)
      return g.logMsg
        s!"{g.playerName p} chooses creatures to tap for teamwork {need}"
  | _ => throw "Not time to announce teamwork"

def payTeamworkCreatures (g : Game) (p : PlayerId) (need : Nat) (ids : Array ObjectId) :
    Except String Game := do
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
  g := g.logMsg s!"{g.playerName p} announces teamwork"
  -- “If this spell was cast using teamwork, choose both instead.”
  let effModes := g.evalSpellModes p spell
  let teamworkBoth := face.modalSpec?.any fun ms =>
    match ms.altCountIf? with
    | some (.castPred (.teamworkPaid .this), _, _) => true
    | _ => false
  if teamworkBoth &&
      effModes.all (fun m => g.modeIsChoosable p m (some spell.id)) then
    let chosen := g.chosenModesOf spell
    for i in [0:effModes.size] do
      if !chosen.contains i then
        g := (if (g.chosenModesOf spell).isEmpty then g.setProposedMode i else g.addProposedExtraMode i)
    g := g.logMsg s!"{g.playerName p} chooses both modes (teamwork)"
  return g.afterOptionalAdditionalCost p

def uniqueObjectIdsList : List ObjectId → Bool
  | [] => true
  | id :: rest => !rest.contains id && uniqueObjectIdsList rest

def uniqueObjectIds (ids : Array ObjectId) : Bool :=
  uniqueObjectIdsList ids.toList

def isPermutation (a b : Array ObjectId) : Bool :=
  a.size == b.size && uniqueObjectIds a && a.all (fun x => b.contains x)

/-- Check that `top ++ rest` rearranges the `count` cards `p` is looking at
from `libraryOwner`'s library as `q`'s pending scry, surveil, or fateseal. -/
def checkLookedPiles (g : Game) (p q : PlayerId) (count : Nat)
    (top rest : Array ObjectId) (verb rule : String)
    (libraryOwner : PlayerId := p) : Except String Unit := do
  if p != q then
    throw s!"Only {g.playerName q} may {verb}"
  if !uniqueObjectIds (top ++ rest) then
    throw "Duplicate card"
  if !isPermutation (top ++ rest) (g.scryLookedIds libraryOwner count) then
    throw s!"{verb.capitalize} must rearrange the cards you looked at ({rule})"

private def logPutOnTopAux (g : Game) (pName : String) :
    (xs : List ObjectId) → (∀ id ∈ xs, g.HasObject id) → Game
  | [], _ => g
  | id :: rest, hids =>
    let h0 : g.HasObject id := hids id List.mem_cons_self
    let g' := g.logMsg s!"{pName} puts {g.name (g.object id h0)} on top of their library"
    logPutOnTopAux g' pName rest (fun x hx =>
      (g.logMsg_hasObject_iff _ x).mpr (hids x (List.mem_cons_of_mem id hx)))

private def logPutOnBottomAux (g : Game) (pName : String) :
    (xs : List ObjectId) → (∀ id ∈ xs, g.HasObject id) → Game
  | [], _ => g
  | id :: rest, hids =>
    let h0 : g.HasObject id := hids id List.mem_cons_self
    let g' := g.logMsg s!"{pName} puts {g.name (g.object id h0)} on the bottom of their library"
    logPutOnBottomAux g' pName rest (fun x hx =>
      (g.logMsg_hasObject_iff _ x).mpr (hids x (List.mem_cons_of_mem id hx)))

private theorem logPutOnBottomAux_hasObject_iff (g : Game) (pName : String)
    (xs : List ObjectId) (hids : ∀ id ∈ xs, g.HasObject id) (q : ObjectId) :
    (logPutOnBottomAux g pName xs hids).HasObject q ↔ g.HasObject q := by
  induction xs generalizing g with
  | nil => exact Iff.rfl
  | cons id rest ih =>
    unfold logPutOnBottomAux
    dsimp only
    rw [ih]
    exact g.logMsg_hasObject_iff _ q

private theorem logPutOnBottomAux_hasPlayer_iff (g : Game) (pName : String)
    (xs : List ObjectId) (hids : ∀ id ∈ xs, g.HasObject id) (p : PlayerId) :
    (logPutOnBottomAux g pName xs hids).HasPlayer p ↔ g.HasPlayer p := by
  induction xs generalizing g with
  | nil => exact Iff.rfl
  | cons id rest ih =>
    unfold logPutOnBottomAux
    dsimp only
    rw [ih]
    exact g.logMsg_hasPlayer_iff _ p

/-- Log putting `top` back on top, unless they stay in the looked-at order. -/
def logPutOnTop (g : Game) (p : PlayerId) (looked top : Array ObjectId)
    (hp : g.HasPlayer p) (hids : ∀ id ∈ top, g.HasObject id) : Game :=
  if top != looked then
    logPutOnTopAux g (g.playerOf p hp).name top.toList (fun id hid => hids id (Array.mem_def.mpr hid))
  else g

private theorem hasObject_of_all_isSome {g : Game} {xs : Array ObjectId}
    (hall : xs.all (fun id => (g.findObject? id).isSome) = true) :
    ∀ id ∈ xs, g.HasObject id := by
  intro id hid
  have hmem := Array.all_eq_true.mp hall
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hid
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hmem i hi)
  exact g.findObject?_some_hasObject ho

/-- Finish scrying: put `bottom` on the bottom (first = new bottom) and `top`
on top (last = new top) of the library, each pile in the given order (CR 701.22). -/
def finishScry (g : Game) (p : PlayerId) (top bottom : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .scry q count asked =>
    g.checkLookedPiles p q count top bottom "scry" "CR 701.22"
    if hp : g.HasPlayer p then
      if htopAll : top.all (fun id => (g.findObject? id).isSome) then
        if hbotAll : bottom.all (fun id => (g.findObject? id).isSome) then
          have htop : ∀ id ∈ top, g.HasObject id := hasObject_of_all_isSome htopAll
          have hbot : ∀ id ∈ bottom, g.HasObject id := hasObject_of_all_isSome hbotAll
          let looked := g.scryLookedIds p count
          let cause := some (g.resolvingOrRuleCause p)
          let g0 := g.change (.pending .none)
          have hp0 : g0.HasPlayer p := (g.change_pending_hasPlayer_iff .none p).mpr hp
          have htop0 : ∀ id ∈ top, g0.HasObject id := fun id hid =>
            (g.change_pending_hasObject_iff .none id).mpr (htop id hid)
          have hbot0 : ∀ id ∈ bottom, g0.HasObject id := fun id hid =>
            (g.change_pending_hasObject_iff .none id).mpr (hbot id hid)
          let g1 := logPutOnBottomAux g0 (g0.playerOf p hp0).name bottom.toList
            (fun id hid => hbot0 id (Array.mem_def.mpr hid))
          have hp1 : g1.HasPlayer p := (logPutOnBottomAux_hasPlayer_iff ..).mpr hp0
          have htop1 : ∀ id ∈ top, g1.HasObject id := fun id hid =>
            (logPutOnBottomAux_hasObject_iff ..).mpr (htop0 id hid)
          let g2 := g1.logPutOnTop p looked top hp1 htop1
          let (g, _) := g2.withFreshTaskScope fun g =>
            let happened :=
              GameEvent.looked g.turnNumber p count false asked
                (top := top) (rest := bottom) (cause := cause)
            ((g.record happened).finishLibraryLookCore, ())
          return g.finishAndGrantPriority
        else throw "no such object"
      else throw "no such object"
    else throw "no such player"
  | .surveil .. => throw "You are surveilling, not scrying; use surveil (CR 701.25)"
  | .fateseal .. => throw "You are fatesealing, not scrying; use fateseal (CR 701.29)"
  | _ => throw "Not time to scry (CR 701.22)"

/-- Finish surveilling: put `graveyard` into the graveyard in that order and
`top` back on top (last = new top) of the library (CR 701.25). -/
def finishSurveil (g : Game) (p : PlayerId) (top graveyard : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .surveil q count asked =>
    g.checkLookedPiles p q count top graveyard "surveil" "CR 701.25"
    if hp : g.HasPlayer p then
      if htopAll : top.all (fun id => (g.findObject? id).isSome) then
        have htop : ∀ id ∈ top, g.HasObject id := hasObject_of_all_isSome htopAll
        let looked := g.scryLookedIds p count
        let cause := some (g.resolvingOrRuleCause p)
        let g0 := g.change (.pending .none)
        have hp0 : g0.HasPlayer p := (g.change_pending_hasPlayer_iff .none p).mpr hp
        have htop0 : ∀ id ∈ top, g0.HasObject id := fun id hid =>
          (g.change_pending_hasObject_iff .none id).mpr (htop id hid)
        let g1 := g0.logPutOnTop p looked top hp0 htop0
        let (g, _) := g1.withFreshTaskScope fun g =>
          let g := g.withBatch cause fun g =>
            let happened :=
              GameEvent.looked g.turnNumber p count true asked
                (top := top) (rest := graveyard) (cause := cause)
            (g.record happened).surveilMoveLoop p graveyard cause
          (g.finishLibraryLookCore, ())
        return g.finishAndGrantPriority
      else throw "no such object"
    else throw "no such player"
  | .scry .. => throw "You are scrying, not surveilling; use scry (CR 701.22)"
  | .fateseal .. => throw "You are fatesealing, not surveilling; use fateseal (CR 701.29)"
  | _ => throw "Not time to surveil (CR 701.25)"

private def logPutOnOppTopAux (g : Game) (pName oppName : String) :
    (xs : List ObjectId) → (∀ id ∈ xs, g.HasObject id) → Game
  | [], _ => g
  | id :: rest, hids =>
    let h0 : g.HasObject id := hids id List.mem_cons_self
    let g' := g.logMsg s!"{pName} puts {g.name (g.object id h0)} on top of {oppName}'s library"
    logPutOnOppTopAux g' pName oppName rest (fun x hx =>
      (g.logMsg_hasObject_iff _ x).mpr (hids x (List.mem_cons_of_mem id hx)))

private def logPutOnOppBottomAux (g : Game) (pName oppName : String) :
    (xs : List ObjectId) → (∀ id ∈ xs, g.HasObject id) → Game
  | [], _ => g
  | id :: rest, hids =>
    let h0 : g.HasObject id := hids id List.mem_cons_self
    let g' := g.logMsg s!"{pName} puts {g.name (g.object id h0)} on the bottom of {oppName}'s library"
    logPutOnOppBottomAux g' pName oppName rest (fun x hx =>
      (g.logMsg_hasObject_iff _ x).mpr (hids x (List.mem_cons_of_mem id hx)))

private theorem logPutOnOppBottomAux_hasObject_iff (g : Game) (pName oppName : String)
    (xs : List ObjectId) (hids : ∀ id ∈ xs, g.HasObject id) (q : ObjectId) :
    (logPutOnOppBottomAux g pName oppName xs hids).HasObject q ↔ g.HasObject q := by
  induction xs generalizing g with
  | nil => exact Iff.rfl
  | cons id rest ih =>
    unfold logPutOnOppBottomAux
    dsimp only
    rw [ih]
    exact g.logMsg_hasObject_iff _ q

/-- Finish fatesealing: put `bottom` on the bottom (first = new bottom) and `top`
on top (last = new top) of the chosen opponent's library, each pile in the given
order (CR 701.29a). -/
def finishFateseal (g : Game) (p : PlayerId) (top bottom : Array ObjectId) :
    Except String Game := do
  match g.pending with
  | .fateseal q opp count asked =>
    g.checkLookedPiles p q count top bottom "fateseal" "CR 701.29" (libraryOwner := opp)
    if hp : g.HasPlayer p then
      if hopp : g.HasPlayer opp then
        if htopAll : top.all (fun id => (g.findObject? id).isSome) then
          if hbotAll : bottom.all (fun id => (g.findObject? id).isSome) then
            have htop : ∀ id ∈ top, g.HasObject id := hasObject_of_all_isSome htopAll
            have hbot : ∀ id ∈ bottom, g.HasObject id := hasObject_of_all_isSome hbotAll
            let looked := g.scryLookedIds opp count
            let cause := some (g.resolvingOrRuleCause p)
            let pName := (g.playerOf p hp).name
            let oppName := (g.playerOf opp hopp).name
            let g0 := g.change (.pending .none)
            have htop0 : ∀ id ∈ top, g0.HasObject id := fun id hid =>
              (g.change_pending_hasObject_iff .none id).mpr (htop id hid)
            have hbot0 : ∀ id ∈ bottom, g0.HasObject id := fun id hid =>
              (g.change_pending_hasObject_iff .none id).mpr (hbot id hid)
            let g1 := logPutOnOppBottomAux g0 pName oppName bottom.toList
              (fun id hid => hbot0 id (Array.mem_def.mpr hid))
            have htop1 : ∀ id ∈ top, g1.HasObject id := fun id hid =>
              (logPutOnOppBottomAux_hasObject_iff ..).mpr (htop0 id hid)
            let g2 :=
              if top != looked then
                logPutOnOppTopAux g1 pName oppName top.toList
                  (fun id hid => htop1 id (Array.mem_def.mpr hid))
              else g1
            let (g, _) := g2.withFreshTaskScope fun g =>
              let happened :=
                GameEvent.fatesealed g.turnNumber p opp count asked
                  (top := top) (bottom := bottom) (cause := cause)
              ((g.record happened).finishLibraryLookCore, ())
            return g.finishAndGrantPriority
          else throw "no such object"
        else throw "no such object"
      else throw "no such player"
    else throw "no such player"
  | .scry .. => throw "You are scrying, not fatesealing; use scry (CR 701.22)"
  | .surveil .. => throw "You are surveilling, not fatesealing; use surveil (CR 701.25)"
  | _ => throw "Not time to fateseal (CR 701.29)"

/-- Remove one symbol a convoking creature of `colors` can pay: a colored
(or hybrid) symbol of one of its colors, else one generic mana (ruling 865). -/
def convokePayOne (cost : ManaCost) (colors : ColorSet) : Option ManaCost :=
  cost.convokePayOne colors

/-- Convoke (CR 702.51a), improvise (CR 702.126a), and waterbend (CR 701.67a). -/
def convoke (g : Game) (p : PlayerId) (ids : Array ObjectId) : Except String Game := do
  match g.pending, g.proposedSpell with
  | .activateManaAbilities q, some prop =>
    if p != q then
      throw s!"Only {g.playerName q} may pay"
    let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
    let hasAbConvoke := prop.kind == .activatedAbility && prop.activation.any (·.convokeCreatures)
    let hasConvoke := (prop.kind == .spell && KeywordAbility.hasConvoke (g.currentKeywords spell)) || hasAbConvoke
    let hasImprovise := prop.kind == .spell && g.spellHasImprovise (g.baseCard spell) p (spellObj? := some spell)
    let hasWaterbend := prop.waterbendActive && prop.waterbendGenericCap > 0
    if !hasConvoke && !hasImprovise && !hasWaterbend then
      throw s!"{g.name spell} doesn't have convoke, improvise, or waterbend (CR 701.67 / 702.51 / 702.126)"
    g.withProposalActionM .costAction fun g => do
      let (g, (cost, tapped, wbCap, wbTaps)) ← g.withBatchExcept none fun g => do
        let mut g := g
        let mut cost := prop.cost
        let mut tapped := prop.tapped
        let mut wbCap := prop.waterbendGenericCap
        let mut wbTaps := prop.waterbendTapIds
        for id in ids do
          let some o := g.findObject? id | throw "no such object"
          if !(o.isOnBattlefield && g.controlledBy o p) then
            throw s!"You don't control {g.name o}"
          if o.status.tapped then
            throw s!"{g.name o} is already tapped (ruling 863)"
          if prop.teamworkCreatures.contains id then
            throw s!"{g.name o} was already chosen for teamwork"
          if hasConvoke && g.isCreature o then
            let cols := if hasAbConvoke then ColorSet.ofList Color.all else g.colors o
            match convokePayOne cost cols with
            | none => throw s!"{g.name o} can't pay for any of the remaining cost"
            | some c => cost := c
            g := g.becomeTapped o (cause := some (.costPayment .convoke p (some prop.spellId)))
            g := g.logMsg s!"{g.playerName p} taps {g.name o} to convoke {g.name spell}"
          else if hasImprovise && g.isArtifact o then
            if cost.genericCount == 0 then
              throw s!"No generic mana is left for {g.name o} to pay (CR 702.126a)"
            cost := cost.reduceGeneric 1
            g := g.becomeTapped o (cause := some (.costPayment .tap p (some prop.spellId)))
            g := g.logMsg s!"{g.playerName p} taps {g.name o} for improvise"
          else if hasWaterbend && (g.isArtifact o || g.isCreature o) then
            if prop.tapSource && prop.sourceId == some id then
              throw s!"{g.name o} is needed to pay \{T}"
            if wbCap == 0 then
              throw "Waterbend tap limit reached (CR 701.67a)"
            if cost.genericCount == 0 then
              throw s!"No generic mana is left for {g.name o} to pay (CR 701.67a)"
            cost := cost.reduceGeneric 1
            wbCap := wbCap - 1
            wbTaps := wbTaps.push id
            g := g.becomeTapped o (cause := some (.costPayment .waterbend p (some prop.spellId)))
            g := g.logMsg s!"{g.playerName p} taps {g.name o} for waterbend (CR 701.67a)"
          else
            throw s!"{g.name o} can't help pay for {g.name spell}"
          tapped := tapped.push id
        return (g, (cost, tapped, wbCap, wbTaps))
      return g.changeProposals #[.cost cost, .tapped tapped, .waterbendGenericCap wbCap, .waterbendTapIds wbTaps]
  | _, _ => throw "No spell is being paid for (CR 601.2h)"

/-- Proliferate once (CR 701.34a). -/
def finishProliferate (g : Game) (p : PlayerId) (chosen : Array Target) :
    Except String Game := do
  match g.pending with
  | .chooseProliferate q remaining =>
    if p != q then
      throw s!"Only {g.playerName q} may proliferate"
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
        let some pl := g.findPlayer? pid | throw "no such player"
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

/-- Validate each object in `addIds` for adding a time counter during CR 701.56a time travel. -/
def checkTimeTravelAddIds (g : Game) (p : PlayerId) : List ObjectId → Except String Unit
  | [] => pure ()
  | id :: rest => do
    let some o := g.findObject? id | throw "no such object"
    if !g.isTimeTravelEligible p o then
      throw s!"{g.name o} is not a permanent you control or suspended card you own with a time counter (CR 701.56a)"
    if g.cantPutCountersOn o .time 1 then
      throw s!"{g.name o} can't have time counters put on it (CR 101.2 / 122.4 / 608.2d)"
    g.checkTimeTravelAddIds p rest

/-- Validate each object in `removeIds` for removing a time counter during CR 701.56a time travel. -/
def checkTimeTravelRemoveIds (g : Game) (p : PlayerId) : List ObjectId → Except String Unit
  | [] => pure ()
  | id :: rest => do
    let some o := g.findObject? id | throw "no such object"
    if !g.isTimeTravelEligible p o then
      throw s!"{g.name o} is not a permanent you control or suspended card you own with a time counter (CR 701.56a)"
    if g.cantRemoveCounterFrom o .time then
      throw s!"Time counters can't be removed from {g.name o} (CR 101.2 / 608.2d)"
    g.checkTimeTravelRemoveIds p rest

/-- Validate a CR 701.56a time travel selection (`addIds`, `removeIds`) for `p`
against pending actor `q`. Every chosen object must appear at most once across
both arrays, be either a phased-in permanent `p` controls with ≥ 1 time counter
or a suspended card `p` owns in exile with ≥ 1 time counter (CR 702.62b), and
obey CR 101.2 / 608.2d counter-placement and counter-removal prohibitions. -/
def checkTimeTravelSelection (g : Game) (p q : PlayerId)
    (addIds removeIds : Array ObjectId) : Except String Unit := do
  if p != q then
    throw s!"Only {g.playerName q} may time travel"
  if !uniqueObjectIds addIds || !uniqueObjectIds removeIds then
    throw "Choose each permanent or suspended card at most once (CR 701.56a)"
  if addIds.any (removeIds.contains ·) then
    throw "Choose either to put or to remove a time counter on each object, not both (CR 701.56a)"
  g.checkTimeTravelAddIds p addIds.toList
  g.checkTimeTravelRemoveIds p removeIds.toList

/-- Finish one CR 701.56a time travel iteration: simultaneously put a time counter on
each object in `addIds` and remove a time counter from each object in `removeIds`,
then advance any remaining iterations. -/
def finishTimeTravel (g : Game) (p : PlayerId)
    (addIds removeIds : Array ObjectId) : Except String Game := do
  match g.pending with
  | .chooseTimeTravel q remaining =>
    g.checkTimeTravelSelection p q addIds removeIds
    let (g, _) := g.withFreshTaskScope fun g =>
      let cause := some (g.resolvingOrRuleCause p)
      let g := (g.change (.pending .none)).withBatch cause fun g =>
        g.finishTimeTravelLoop p addIds removeIds #[] #[]
          (addIds.isEmpty && removeIds.isEmpty) cause
      let g :=
        if remaining > 1 then
          if g.pending != .none || g.sbaPaused then
            g.chainWork (.continueTimeTravel p (remaining - 1) cause)
          else
            g.continueTimeTravel p (remaining - 1) cause
        else g
      (g, ())
    return g.finishResolutionChoice
  | _ => throw "Not time to time travel (CR 701.56)"

/-- Shared pending-discard core (CR 701.9). -/
def discardPendingCard (g : Game) (p q : PlayerId) (id : ObjectId)
    (logSuffix : String := "") (cause : Option EventCause := none) :
    Except String (Game × GameObject) := do
  if p != q then
    throw s!"Only {g.playerName q} may discard"
  let some pl := g.findPlayer? p | throw "no such player"
  if !pl.hand.contains id then
    throw "That card is not in your hand"
  let some card := g.findObject? id | throw "no such object"
  if !isDiscardableCard card then
    throw s!"{g.name card} is not a card and can't be discarded (CR 108.2b / 111.8)"
  let owner := card.owner
  let msg := s!"{pl.name} discards {g.name card}{logSuffix}"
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

/-- Discard `id` from hand for core `Pending.payWard` (CR 701.9 / 702.21). -/
def discardForDraw (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  match g.pending with
  | .payWard q spellId cost _ =>
    if p != q then
      throw s!"Only {g.playerName q} may discard for ward"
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
    let (g, _) ← g.withFreshTaskScopeReturnM fun g => do
      let (g, _) ← g.discardPendingCard p q id (logSuffix := " (ward)")
        (cause := some (.costPayment .ward p (some spellId)))
      return (g, ())
    return g.finishWardAndDrain
  | _ => throw "Not time to discard a card (CR 701.9)"

/-- Pay a pending mana or waterbend ward cost (CR 702.21 / 701.67). -/
def payGeneric (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .payWard q spellId cost _ =>
    if p != q then
      throw s!"Only {g.playerName q} may pay ward"
    if let some wbExpr := cost.waterbendExpr? then
      let wbN := (EvalExpr.evalValue g { controller := p } wbExpr).toNat
      let mc := ManaCost.ofGeneric wbN
      if mc.includesManaPayment &&
          !(g.findPlayer? p).any (fun pl => pl.manaPool.canPay mc (g.withSpendAsAnyColor p {})) then
        throw s!"{g.playerName p} cannot pay {mc}"
      let (g, _) ← g.withFreshTaskScopeReturnM fun g => do
        let forObj :=
          g.resolvingAbility <|> g.resolvingSpell <|> (g.currentResolvingContext?.bind Prod.fst)
        let g ← if mc.includesManaPayment then g.payCost p mc (forObject := forObj) else pure g
        let g := g.record (GameEvent.bent g.turnNumber p .waterbend (.costPayment .ward p (some spellId)))
        return (g.logMsg s!"{g.playerName p} waterbends {mc} (ward)", ())
      return g.finishWardAndDrain
    let manaToPay? : Option ManaCost :=
      if cost.isManaOnly && cost.mana.includesManaPayment then some cost.mana
      else
        cost.items.findSome? fun
          | .or choices =>
            choices.findSome? fun ch =>
              if ch.isManaOnly && ch.mana.includesManaPayment then some ch.mana else none
          | _ => none
    let some mc := manaToPay? | throw "Not time to pay generic mana"
    if !g.canPayCostNow p mc (allowLifeSub := true) then
      throw s!"{g.playerName p} cannot pay {mc}"
    let (g, _) ← g.withFreshTaskScopeReturnM fun g => do
      let forObj :=
        g.resolvingAbility <|> g.resolvingSpell <|> (g.currentResolvingContext?.bind Prod.fst)
      let g ← g.payCost p mc (forObject := forObj) (allowLifeSub := true)
      return (g.logMsg s!"{g.playerName p} pays {mc} (ward)", ())
    return g.finishWardAndDrain
  | _ => throw "Not time to pay generic mana"

/-- Pay a pending `Ward—Waterbend {N}` cost by tapping `ids` (0 to `N` untapped artifacts
and/or creatures) and paying the remaining generic mana from the pool (CR 701.67 / 702.21). -/
def payWardWaterbend (g : Game) (p : PlayerId) (ids : Array ObjectId) : Except String Game := do
  match g.pending with
  | .payWard q spellId cost _ =>
    if p != q then
      throw s!"Only {g.playerName q} may pay ward"
    let some wbExpr := cost.waterbendExpr? | throw "Not time to choose permanents"
    let wbN := (EvalExpr.evalValue g { controller := p } wbExpr).toNat
    if ids.toList.eraseDups.length != ids.size then
      throw "Choose each permanent at most once for waterbend"
    if ids.size > wbN then
      throw s!"Choose at most {wbN} untapped artifact(s)/creature(s) for waterbend"
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !(o.isOnBattlefield && g.controlledBy o p && !o.status.tapped &&
          (g.isArtifact o || g.isCreature o)) then
        throw s!"{g.name o} can't be tapped for waterbend (CR 701.67a)"
    let remMc := ManaCost.ofGeneric (wbN - ids.size)
    if remMc.includesManaPayment &&
        !(g.findPlayer? p).any (fun pl => pl.manaPool.canPay remMc (g.withSpendAsAnyColor p {})) then
      throw s!"{g.playerName p} cannot pay remaining {remMc}; add mana first"
    let wbCause := EventCause.costPayment .ward p (some spellId)
    let (g, _) ← g.withFreshTaskScopeReturnM fun g => do
      let mut g := g
      if !ids.isEmpty then
        g := g.withBatch (some wbCause) fun g0 =>
          ids.foldl (fun acc id =>
            match acc.findObject? id with
            | some o => acc.becomeTapped o (cause := some wbCause)
            | none => acc) g0
      if remMc.includesManaPayment then
        let forObj :=
          g.resolvingAbility <|> g.resolvingSpell <|> (g.currentResolvingContext?.bind Prod.fst)
        g ← g.payCost p remMc (forObject := forObj)
      g := g.record (GameEvent.bent g.turnNumber p .waterbend wbCause)
      return (g.logMsg s!"{g.playerName p} waterbends \{{wbN}} (ward)", ())
    return g.finishWardAndDrain
  | _ => throw "Not time to choose permanents"

/-- Pay a pending `Ward—Collect evidence N` cost by exiling graveyard cards `ids`
whose total mana value is at least `N` (CR 701.59a / 702.21). -/
def payWardCollectEvidence (g : Game) (p : PlayerId) (ids : Array ObjectId) : Except String Game := do
  match g.pending with
  | .payWard q spellId cost _ =>
    if p != q then
      throw s!"Only {g.playerName q} may pay ward"
    let ceExpr? : Option ValueExpr :=
      cost.collectEvidenceExpr?.orElse fun _ =>
        cost.items.findSome? fun
          | .or choices => choices.findSome? CostSpec.collectEvidenceExpr?
          | _ => none
    let some ceExpr := ceExpr? | throw "Not time to choose permanents"
    let minMv := (EvalExpr.evalValue g { controller := p } ceExpr).toNat
    if ids.toList.eraseDups.length != ids.size then
      throw "Choose each card at most once to collect evidence"
    let mut totalMv : Nat := 0
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !(o.zone == .graveyard p && isDiscardableCard o) then
        throw s!"{g.name o} can't be exiled from your graveyard to collect evidence (CR 701.59a)"
      totalMv := totalMv + g.objectManaValue o
    if totalMv < minMv then
      throw s!"Total mana value {totalMv} is less than {minMv} to collect evidence {minMv} (CR 701.59a)"
    let ceCause := EventCause.costPayment .ward p (some spellId)
    let (g, _) ← g.withFreshTaskScopeReturnM fun g => do
      let g1 :=
        if ids.isEmpty then g
        else g.withBatch (some ceCause) fun g0 => Id.run do
          let mut acc := g0
          for oid in ids do
            if (acc.findObject? oid).isSome then
              let (acc', _) := acc.move oid .exile none
                (verb := some .exile) (actor := some p) (cause := some ceCause)
              acc := acc'
          return acc
      let g2 := g1.record (GameEvent.collectedEvidence g1.turnNumber p (some ceCause))
      return (g2.logMsg s!"{g2.playerName p} collects evidence {minMv} (ward)", ())
    return g.finishWardAndDrain
  | _ => throw "Not time to choose permanents"

/-- Decline a core modal, optional-target, or ward prompt (CR 601.2b–c / 702.21). -/
def decline (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .chooseMode q =>
    if p != q then throw s!"Only {g.playerName q} may choose modes"
    if let some prop := g.proposedSpell then
      if !g.sourceStillPayable prop then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
    match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | some spell =>
      let chosen := g.chosenModesOf spell
      let minModes := g.minModesFor p (g.baseCard spell)
      if chosen.isEmpty then
        if minModes == 0 then
          let g := g.record (GameEvent.announced g.turnNumber spell.id (modes := #[]))
          return (g.logMsg s!"{g.playerName p} chooses no modes (CR 700.2)").afterModesChosen p
        throw "Choose a mode (CR 700.2)"
      if chosen.size < minModes then
        throw s!"Choose at least {minModes} modes (CR 700.2)"
      return (g.logMsg s!"{g.playerName p} chooses no more modes").afterModesChosen p
    | none => throw "Choose a mode (CR 700.2)"
  | .chooseTargets caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may choose targets (CR 601.2c)"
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
        s!"{g.playerName p} chooses no target (CR 603.3d / 601.2c)"
      if g.currentTargetSlot obj < spec.totalPositions then
        let abilityCtrl := (g.stackEntry? obj.id).map (·.controller) |>.getD p
        let (nextPend, nextMsg) := g.nextTargetPromptFor obj abilityCtrl
        let g := g.change (.pending nextPend)
        return if nextPend == .chooseTargets p then g else g.logMsg nextMsg
      let isTriggerCrime := !g.proposedSpell.any (·.spellId == obj.id) && !obj.isCopy
      let g :=
        match g.stackEntry? obj.id with
        | some e =>
          if isTriggerCrime && g.targetsCommitCrime e.controller e.targets then
            g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
              let g := g.setStackEntryTargets obj.id e.targets e.dividedDamage
              g.recordCrimeIfCommitted e.controller e.targets (.gameRule .triggeredAbility)
          else
            g.setStackEntryTargets obj.id e.targets e.dividedDamage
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
        s!"{g.playerName p} finishes choosing targets (CR 601.2c)"
      let isTriggerCrime := !g.proposedSpell.any (·.spellId == obj.id) && !obj.isCopy
      let g :=
        match g.stackEntry? obj.id with
        | some e =>
          if isTriggerCrime && g.targetsCommitCrime e.controller e.targets then
            g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
              let g := g.setStackEntryTargets obj.id e.targets e.dividedDamage
              g.recordCrimeIfCommitted e.controller e.targets (.gameRule .triggeredAbility)
          else
            g.setStackEntryTargets obj.id e.targets e.dividedDamage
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
          s!"{g.playerName p} chooses no target (CR 603.3d / 601.2c)"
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
            s!"{g.playerName p} chooses no target (CR 603.3d / 601.2c)"
          if g.proposedSpell.any (·.spellId == obj.id) then
            return g.afterTargetsChosen
          return g.afterTriggerTargetsChosen
        throw "That spell requires a target (CR 601.2c)"
  | .payWard q spellId _ chosen =>
    if !chosen.isEmpty then
      throw s!"{g.playerName p} already began sacrificing permanents for ward and must finish"
    if p != q then
      throw s!"Only {g.playerName q} may decline to pay ward"
    let (g, _) := g.withFreshTaskScope fun g =>
      let g := (g.change (.pending .none)).logMsg s!"{g.playerName p} does not pay ward"
      let wardCtrl := (g.resolvingAbilityObject?.bind (·.controller)).getD (g.opponent p)
      (g.counterStackSpell spellId (controller := some wardCtrl), ())
    return g.finishWardAndDrain
  | _ => throw "Not time to decline"

def keepOpeningHand (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .declareMulligan q =>
    if p != q then
      throw "It's not your turn to declare a mulligan (CR 103.5)"
    let g := g.changePlayer p (.keptOpeningHand true)
    let handSize := (g.findPlayer? p).map (·.hand.size) |>.getD 0
    let g := g.logMsg
      s!"{g.playerName p} keeps their opening hand of {handSize}"
    return g.afterDeclaration p
  | _ => throw "Not time to keep an opening hand (CR 103.5)"

/-- Choose which legendary permanent to keep; the rest go to their owners'
graveyards (CR 704.5j). Then resume the CR 704.3 loop on the trampoline. -/
def keepLegend (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  match g.pending with
  | .chooseLegend q name ids =>
    if p != q then
      throw s!"Only {g.playerName q} may choose which {name} to keep (CR 704.5j)"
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
        s!"{g.playerName p} keeps {g.name kept} (legend rule, CR 704.5j)"
      let g := g.withBatch
        (some (.stateBased .legendRule)) fun g => Id.run do
          let mut g := g
          for i in [0:others.size] do
            if let some other := others[i]? then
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
      throw s!"Only {g.playerName q} may choose the order of triggered abilities (CR 603.3b)"
    let mine := g.waitingTriggersOf p
    if order.size != mine.size then
      throw "List each waiting triggered ability index once (CR 603.3b)"
    let mut seen : Array Nat := #[]
    let mut ordered : Array WaitingTrigger := #[]
    for idx in order do
      if h : idx < mine.size then
        if seen.contains idx then
          throw "List each waiting triggered ability index once (CR 603.3b)"
        seen := seen.push idx
        ordered := ordered.push (mine[idx]'h)
      else
        throw "List each waiting triggered ability index once (CR 603.3b)"
    let g := (g.change (.pending .none)).logMsg
      s!"{g.playerName p} chooses the order of triggered abilities (CR 603.3b)"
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
    if (g.findPlayer? p).any (·.keptOpeningHand) then
      throw "You already kept your opening hand (CR 103.5)"
    if !g.canTakeMulligan p then
      throw "A player may not take further mulligans after their opening hand would be zero cards (CR 103.5)"
    let g := g.change (.pushWillMulligan p)
    let g := g.logMsg s!"{g.playerName p} will take a mulligan (CR 103.5)"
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
    let some pl := g.findPlayer? p | throw "no such player"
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
          if let some id := ids[i]? then
            match g.findObject? id with
            | none => pure ()
            | some card =>
              let cardName := g.name card
              let ownerName := g.playerName p
              let libSize := ((g.findPlayer? p).map (fun pl => (pl.library.filter (· != id)).size)).getD 0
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
      let handSize := (g.findPlayer? p).map (·.hand.size) |>.getD 0
      g := g.logMsg
        s!"{g.playerName p} keeps their opening hand of {handSize}"
    return g.afterBottom p
  | _ => throw "Not time to put cards on the bottom (CR 103.5)"

/-- Apply a `--norandom` permutation or chosen object. -/
def supplyOrder (g : Game) (ids : Array ObjectId) : Except String Game := do
  match g.pending with
  | .resolveRandom req =>
    match req with
    | .shuffleLibrary p =>
      let some pl := g.findPlayer? p | throw "no such player"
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
    | .orderInto expected dest cause cloak? =>
      let ids := if ids.isEmpty then expected else ids
      if !isPermutation ids expected then
        throw "Order must list each of those cards once, or omit the ids to keep their current order"
      let (g, _) := g.withFreshTaskScope fun g =>
        let g := g.change (.pending .none)
        let g :=
          match cloak? with
          | some (ctrl, enterTapped) => g.cloakIdsInOrder ctrl ids enterTapped (cause := cause)
          | none => g.moveIdsInOrder ids dest (cause := cause)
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
        (((g.change (.pending .none)).deliverRandomIndex i).finishAfterRandom false, ())
      return g.finishHostRandom
  | .resolveRandom _ =>
    throw "This random event needs an order or a chosen object, not an index"
  | _ => throw "No random event is waiting for a result"

/-- Supply one random answer from `rng` when `g` is waiting on `Pending.resolveRandom`. -/
def resolveOneRandom (g : Game) (rng : Rng) (hrng : rng.state ≠ 0) : Rng × Game :=
  match g.pending with
  | .resolveRandom (.shuffleLibrary p) =>
    let lib := (g.findPlayer? p).map (·.library) |>.getD #[]
    let sh := rng.shuffle hrng lib
    match g.supplyOrder sh.2 with
    | .ok g' => (sh.1, g')
    | .error _ => (sh.1, g)
  | .resolveRandom (.orderInto ids _ _ _) =>
    let sh := rng.shuffle hrng ids
    match g.supplyOrder sh.2 with
    | .ok g' => (sh.1, g')
    | .error _ => (sh.1, g)
  | .resolveRandom (.chooseObject choices) =>
    if hsz : choices.size = 0 then (rng, g)
    else
      let nxt := rng.next hrng
      let chosen := choices[nxt.2.toNat % choices.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hsz))
      match g.supplyOrder #[chosen] with
      | .ok g' => (nxt.1, g')
      | .error _ => (nxt.1, g)
  | .resolveRandom (.chooseIndex n) =>
    if n == 0 then (rng, g)
    else
      let nxt := rng.next hrng
      match g.supplyIndex (nxt.2.toNat % n) with
      | .ok g' => (nxt.1, g')
      | .error _ => (nxt.1, g)
  | _ => (rng, g)

theorem resolveOneRandom_ne_zero (g : Game) (rng : Rng) (hrng : rng.state ≠ 0) :
    (g.resolveOneRandom rng hrng).1.state ≠ 0 := by
  unfold resolveOneRandom
  cases g.pending with
  | resolveRandom req =>
    cases req with
    | shuffleLibrary p =>
      dsimp only
      cases g.supplyOrder _ <;> exact Rng.shuffle_ne_zero rng hrng _
    | orderInto ids _ _ _ =>
      dsimp only
      cases g.supplyOrder _ <;> exact Rng.shuffle_ne_zero rng hrng _
    | chooseObject choices =>
      dsimp only
      split
      · exact hrng
      · cases g.supplyOrder _ <;> exact Rng.next_ne_zero rng hrng
    | chooseIndex n =>
      dsimp only
      split
      · exact hrng
      · cases g.supplyIndex _ <;> exact Rng.next_ne_zero rng hrng
  | _ => exact hrng

private instance : Inhabited { r : Rng // r.state ≠ 0 } where
  default := ⟨Rng.ofSeed 1, Rng.ofSeed_ne_zero 1⟩

private partial def resolvePendingRandomAux (g : Game) (rng : Rng) (hrng : rng.state ≠ 0) :
    { r : Rng // r.state ≠ 0 } × Game :=
  match g.pending with
  | .resolveRandom _ =>
    let step := g.resolveOneRandom rng hrng
    let hrng' := g.resolveOneRandom_ne_zero rng hrng
    if step.2.pending == g.pending then (⟨step.1, hrng'⟩, step.2)
    else step.2.resolvePendingRandomAux step.1 hrng'
  | _ => (⟨rng, hrng⟩, g)

/-- Resolve all chained `Pending.resolveRandom` requests using `rng`. -/
def resolvePendingRandom (g : Game) (rng : Rng) (hrng : rng.state ≠ 0) : Rng × Game :=
  let res := g.resolvePendingRandomAux rng hrng
  (res.1.1, res.2)

theorem resolvePendingRandom_ne_zero (g : Game) (rng : Rng) (hrng : rng.state ≠ 0) :
    (g.resolvePendingRandom rng hrng).1.state ≠ 0 :=
  (g.resolvePendingRandomAux rng hrng).1.2

/-- Resolve all chained `Pending.resolveRandom` requests using a deterministic
RNG seeded from `seed` (defaulting to `1`). -/
def resolveRandom (g : Game) (seed : UInt64 := 1) : Game :=
  (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2

@[noinline] def resolveReplacementChoiceId (g : Game)
    (choices : Array ReplacementId) (id : ReplacementId) : Except String ReplacementId := do
  let validOpenPrompt : Bool ←
    match id.kind with
    | .asEntersChooseCreatureTypePrompt =>
      throw "Name a creature type"
    | .asEntersChoosePlaneswalkerTypePrompt =>
      throw "Name a planeswalker type"
    | .asEntersChooseCardNamePrompt =>
      throw "Name a nonland card"
    | .asEntersChooseAnyCardNamePrompt =>
      throw "Name a card"
    | .asEntersPayLifePrompt =>
      throw "Choose an amount of life to pay"
    | .asEntersPayLife _ =>
      pure (choices.contains { id with kind := .asEntersPayLifePrompt })
    | .asEntersChooseCreatureType sub =>
      if !sub.isCreatureType then
        throw s!"{sub.englishName} is not a creature type"
      pure (choices.contains { id with kind := .asEntersChooseCreatureTypePrompt })
    | .asEntersChoosePlaneswalkerType sub =>
      if !sub.isPlaneswalkerType then
        throw s!"{sub.englishName} is not a planeswalker type"
      pure (choices.contains { id with kind := .asEntersChoosePlaneswalkerTypePrompt })
    | .asEntersChooseCardName nm =>
      if choices.contains { id with kind := .asEntersChooseAnyCardNamePrompt } then
        if !g.isCardName nm then
          throw s!"{nm} isn't the name of a card (CR 201.4a)"
        pure true
      else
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
  return effectiveId

/-- Re-validate that `revId` is still a legal CR 702.38a Amplify reveal choice for `chooser`:
it must still be a discardable card in `chooser`'s hand, cannot be the entering card or any
other card entering the battlefield simultaneously, and must still share a creature type with
the entering object under live CR 614.12 / 400.7a lookahead. -/
private def validateAmplifyReveal (g : Game) (chooser : PlayerId)
    (effectiveId : ReplacementId) (revId : ObjectId) : Bool :=
  let okHand :=
    (g.findPlayer? chooser).any (·.hand.contains revId) &&
      (g.findObject? revId).any isDiscardableCard &&
      effectiveId.object != some revId
  if !okHand then false
  else
    let topEntering? : Option WorkStep := g.tasks.findSomeRev? fun
      | .work s@(.move _ .battlefield ..) => some s
      | .work s@(.createToken ..) => some s
      | .work s@(.conjureCards _ _ .battlefield ..) => some s
      | _ => none
    match topEntering? with
    | some (.move origId dest controller verb actor faceDown? tapped attacking attackingTarget
        nightBack returnedAsArtifact onlyFoodArtifact extraEntersWith libraryPosition
        fromStackTime applyHope preBattlefield isCopy overridePrinted adventurerCard
        summoningSick attachedTo enterMods cause lkiController? _ coEnteringIds etbResume? _) =>
      if revId == origId || coEnteringIds.contains revId then false
      else
        match g.enteringMoveAmplifyChoice? origId dest controller verb actor faceDown? tapped
            attacking attackingTarget nightBack returnedAsArtifact onlyFoodArtifact
            extraEntersWith libraryPosition fromStackTime applyHope preBattlefield isCopy
            overridePrinted adventurerCard summoningSick attachedTo enterMods cause
            lkiController? coEnteringIds etbResume? with
        | some (cP, cs) => cP == chooser && cs.contains effectiveId
        | none => false
    | some (.createToken ctrl card tapped attacking attackingTarget _ extraCounters _ cause _
        attachToPlayer attachToHost isEmbalmed etbResume?) =>
      let printed := { card with isToken := true }
      let newId := effectiveId.object.getD ⟨g.nextObjectId⟩
      let resolvedAtk := g.resolveEnteringAttackTarget? ctrl attacking attackingTarget
      let baseObj : GameObject := {
        id := newId
        printed := printed
        owner := ctrl
        controller := some ctrl
        defaultController := some ctrl
        zone := .battlefield
        attachedTo := attachToHost
        attachedToPlayer := attachToPlayer
        status := {
          tapped := tapped
          summoningSick := true
          attackingTarget := resolvedAtk
          prepared := printed.entersPrepared
          isEmbalmed := isEmbalmed
        }
        timestamp := g.timestamp + 1
      }
      let etb := g.applyEtbReplacements baseObj (asOf := g.timestamp)
        (extraCounters := extraCounters) (cause := cause) (nonCastBattlefield := true)
        (resumeState? := etbResume?)
      match etb.choice? with
      | some (cP, cs) => cP == chooser && cs.contains effectiveId
      | none => false
    | some (.conjureCards owner cards .battlefield enteringCtrl? tapped extraCounters
        attachToHost? attachToPlayer? cause etbResume?) =>
      match cards[0]? with
      | none => false
      | some card =>
        let printed := { card with isToken := false }
        let ctrl := enteringCtrl?.getD owner
        let newId := effectiveId.object.getD ⟨g.nextObjectId⟩
        let baseObj : GameObject := {
          id := newId
          printed := printed
          owner := owner
          controller := some ctrl
          defaultController := some ctrl
          zone := .battlefield
          attachedTo := attachToHost?
          attachedToPlayer := attachToPlayer?
          status := {
            tapped := tapped
            summoningSick := true
            prepared := printed.entersPrepared
          }
          timestamp := g.timestamp + 1
        }
        let etb := g.applyEtbReplacements baseObj (asOf := g.timestamp)
          (extraCounters := extraCounters) (cause := cause) (nonCastBattlefield := true)
          (resumeState? := etbResume?)
        match etb.choice? with
        | some (cP, cs) => cP == chooser && cs.contains effectiveId
        | none => false
    | _ =>
      match effectiveId.object, g.findObject? revId with
      | some oid, some revObj =>
        match g.findObject? oid with
        | some enterObj => g.sharesCreatureType enterObj revObj
        | none => true
      | _, _ => true

@[noinline] def applyReplacementChoiceCost (g : Game) (chooser : PlayerId)
    (choices : Array ReplacementId) (effectiveId : ReplacementId) : Except String Game := do
  match effectiveId.kind with
  | .entersUntappedPayLife n =>
    g.payLifeCost chooser n (forObject := effectiveId.object)
  | .asEntersPayLife n =>
    g.payLifeCost chooser n (forObject := effectiveId.object)
  | .devourSacrifice _ sacId =>
    match (g.findObject? sacId).filter (fun o =>
        o.isOnBattlefield && g.controlledBy o chooser &&
          (g.isCreature o || g.isLand o || g.hasSubtype o .food) && !g.cantSacrificeObject chooser o) with
    | some sacObj =>
      let sacCause := EventCause.costPayment .sacrifice chooser effectiveId.object
      let (g', _) := g.move sacObj.id (.graveyard sacObj.owner) (verb := some .sacrifice)
        (actor := some chooser) (cause := some sacCause)
      pure (g'.logMsg s!"{g'.playerName chooser} sacrifices {g.name sacObj} to devour")
    | none =>
      throw s!"{g.playerName chooser} cannot sacrifice that permanent to devour"
  | .entersUntappedBehold beholdId subtype =>
    let okPerm :=
      (g.findObject? beholdId).any (fun o =>
        o.isOnBattlefield && g.controlledBy o chooser && g.hasSubtype o subtype)
    let okHand :=
      (g.findPlayer? chooser).any (·.hand.contains beholdId) &&
        (g.findObject? beholdId).any (fun o => isDiscardableCard o && g.hasSubtype o subtype)
    if !okPerm && !okHand then
      throw s!"{g.playerName chooser} cannot behold that {subtype}"
    let cause := EventCause.costPayment .behold chooser effectiveId.object
    let g := g.withBatch (some cause) fun g =>
      let g :=
        if okHand then
          g.record (GameEvent.revealed g.turnNumber chooser #[beholdId] (cause := some cause))
        else g
      g.record (GameEvent.beheld g.turnNumber chooser subtype (cause := cause))
    pure (g.logMsg s!"{g.playerName chooser} beholds a {subtype}")
  | .entersUntappedRevealHand revId =>
    let okHand :=
      (g.findPlayer? chooser).any (·.hand.contains revId) &&
        (g.findObject? revId).any isDiscardableCard
    if !okHand then
      throw s!"{g.playerName chooser} cannot reveal that card from hand"
    let cause := EventCause.costPayment .reveal chooser effectiveId.object
    let revName := (g.findObject? revId).map g.name |>.getD "a card"
    let g := g.record (GameEvent.revealed g.turnNumber chooser #[revId] (cause := some cause))
    pure (g.logMsg s!"{g.playerName chooser} reveals {revName} from their hand")
  | .amplifyReveal instIdx revId =>
    if !g.validateAmplifyReveal chooser effectiveId revId then
      throw s!"{g.playerName chooser} cannot reveal that card for amplify"
    let hasMoreRevealForInst := choices.any fun c =>
      c.object == effectiveId.object &&
        match c.kind with
        | .amplifyReveal i cid => i == instIdx && cid != revId
        | _ => false
    if hasMoreRevealForInst then
      pure g
    else
      -- Last eligible reveal card for this Amplify instance: CR 702.38a–b / 701.20a
      -- reveal happens now as this Amplify replacement finishes applying (before the
      -- zone-change event and before any CR 616.1g contained counter-putting prompt).
      let prev := g.amplifyPickedInOrder effectiveId.object instIdx
      let batch := if prev.contains revId then prev else prev.push revId
      let doneId : ReplacementId := { effectiveId with kind := .amplifyDone instIdx }
      let cause := EventCause.replaced doneId (g.resolvingOrRuleCause chooser)
      pure (g.recordAmplifyRevealBatch chooser batch cause)
  | .amplifyDone instIdx =>
    -- Explicit finish of this Amplify instance: emit one CR 702.38a–b / 701.20a
    -- reveal batch for all cards picked for this instance (or none if 0 picked).
    let batch := g.amplifyPickedInOrder effectiveId.object instIdx
    if batch.isEmpty then
      pure g
    else
      let cause := EventCause.replaced effectiveId (g.resolvingOrRuleCause chooser)
      pure (g.recordAmplifyRevealBatch chooser batch cause)
  | .asEntersBounceForCounters bounceId =>
    match (g.findObject? bounceId).filter (fun o =>
        o.isOnBattlefield && g.controlledBy o chooser) with
    | some bounceObj =>
      let bounceCause := EventCause.replaced effectiveId (g.resolvingOrRuleCause chooser)
      -- Clear the outer `.chooseReplacement` pending state before invoking `g.move` so
      -- `g.sbaPaused` does not defer the bounce behind the entering permanent (Ruling 11742),
      -- and run inside `withFreshTaskScope` so any nested replacement work chained by the bounce
      -- sits ABOVE the outer entering permanent's `.move` frame on `g.tasks` and resolves first.
      let gCleared := g.change (.pending .none)
      let (g', _) := gCleared.withFreshTaskScope fun gCleared =>
        gCleared.move bounceObj.id (.hand bounceObj.owner) none (verb := some .returnToHand)
          (actor := some chooser) (cause := some bounceCause)
      let g' :=
        if g'.pending != .none then g'
        else if (g'.followMovedToZone? bounceObj.id (· == .hand bounceObj.owner)).isSome then
          g'.logMsg s!"{g'.playerName chooser} returns {g.name bounceObj} to its owner's hand"
        else g'
      pure g'
    | none =>
      throw s!"{g.playerName chooser} cannot return that permanent to its owner's hand"
  | _ => pure g

@[noinline] def logReplacementChoiceSelection (g : Game) (chooser : PlayerId)
    (effectiveId : ReplacementId) : Game :=
  match effectiveId.kind with
  | .asEntersChooseColor col =>
    g.logMsg s!"{g.playerName chooser} chooses {col.englishName}"
  | .asEntersChooseTwoColors c1 c2 =>
    g.logMsg s!"{g.playerName chooser} chooses {c1.englishName} and {c2.englishName}"
  | .asEntersBuddyList sub =>
    g.logMsg s!"{g.playerName chooser} chooses {sub.englishName} for their buddy list"
  | .asEntersChooseCreatureType sub =>
    g.logMsg s!"{g.playerName chooser} chooses {sub.englishName}"
  | .asEntersChoosePlaneswalkerType sub =>
    g.logMsg s!"{g.playerName chooser} chooses {sub.englishName}"
  | .asEntersChooseOdd odd =>
    let word := if odd then "odd" else "even"
    g.logMsg s!"{g.playerName chooser} chooses {word}"
  | .asEntersChooseCardName nm =>
    g.logMsg s!"{g.playerName chooser} chooses {nm}"
  | .asEntersChooseCardType ct =>
    g.logMsg s!"{g.playerName chooser} chooses {ct}"
  | .asEntersChooseBasicLandType sub =>
    g.logMsg s!"{g.playerName chooser} chooses {sub.englishName}"
  | .asEntersChooseAnchor anch =>
    g.logMsg s!"{g.playerName chooser} chooses {anch}"
  | .asEntersChooseNumber nv =>
    g.logMsg s!"{g.playerName chooser} chooses {nv}"
  | .asEntersPayLife amt =>
    if amt == 0 then g.logMsg s!"{g.playerName chooser} pays 0 life" else g
  | .asEntersChooseProtector prot =>
    g.logMsg s!"{g.playerName chooser} chooses {g.playerName prot} as protector"
  | .asEntersChoosePlayer chosenP =>
    g.logMsg s!"{g.playerName chooser} chooses {g.playerName chosenP}"
  | .entersWithSagaLoreChoice ch =>
    g.logMsg s!"{g.playerName chooser} chooses {ch} lore counter(s) (read ahead)"
  | .entersAsCopy =>
    match effectiveId.grantor with
    | some tid =>
      let nm := ((g.findObject? tid).map g.name).getD "a permanent"
      g.logMsg s!"{g.playerName chooser} chooses {nm}"
    | none => g
  | .entersAsCopyCreatureUntilEot tid =>
    let nm := ((g.findObject? tid).map g.name).getD "a creature"
    g.logMsg s!"{g.playerName chooser} chooses {nm}"
  | .mimeoplasmExileCopy copyId powerId =>
    let nm1 := ((g.findObject? copyId).map g.name).getD "a creature card"
    let nm2 := ((g.findObject? powerId).map g.name).getD "a creature card"
    g.logMsg s!"{g.playerName chooser} exiles {nm1} (copy) and {nm2} (counters)"
  | .entersTappedAndAttacking (some tgt) =>
    let tgtName :=
      match tgt with
      | .player pid => g.playerName pid
      | .planeswalker oid | .battle oid => ((g.findObject? oid).map g.name).getD "a permanent"
    g.logMsg s!"{g.playerName chooser} chooses to attack {tgtName}"
  | .asEntersAttachAura hid =>
    let nm := ((g.findObject? hid).map g.name).getD "a permanent"
    g.logMsg s!"{g.playerName chooser} attaches it to {nm}"
  | .riotPlusOneCounter _ =>
    g.logMsg s!"{g.playerName chooser} chooses a +1/+1 counter (riot)"
  | .riotHaste _ =>
    g.logMsg s!"{g.playerName chooser} chooses haste (riot)"
  | .entersWithChosenCounter _ kind isEsc =>
    let suffix := if isEsc then " (escape)" else ""
    g.logMsg s!"{g.playerName chooser} chooses {kind.countersPhrase 1}{suffix}"
  | .unleashPlusOneCounter _ =>
    g.logMsg s!"{g.playerName chooser} chooses a +1/+1 counter (unleash)"
  | .unleashDecline _ =>
    g.logMsg s!"{g.playerName chooser} declines a +1/+1 counter (unleash)"
  | .declineAsEntersBounceForCounters =>
    g.logMsg s!"{g.playerName chooser} declines returning a permanent to its owner's hand"
  | .entersRemovingAllCounters chosen =>
    if chosen.isEmpty then
      g.logMsg s!"{g.playerName chooser} finishes removing counters"
    else
      let names := chosen.map fun tid => ((g.findObject? tid).map g.name).getD "a permanent"
      g.logMsg s!"{g.playerName chooser} removes all counters from {String.intercalate ", " names.toList}"
  | .entersExilingCardsForCounters chosen =>
    if chosen.isEmpty then
      g.logMsg s!"{g.playerName chooser} finishes exiling cards"
    else
      let names := chosen.map fun tid => ((g.findObject? tid).map g.name).getD "a card"
      g.logMsg s!"{g.playerName chooser} chooses {String.intercalate ", " names.toList} to exile"
  | .entersDiscardingForKeywordCounters chosen =>
    if chosen.isEmpty then
      g.logMsg s!"{g.playerName chooser} finishes discarding cards"
    else
      let names := chosen.map fun tid => ((g.findObject? tid).map g.name).getD "a card"
      g.logMsg s!"{g.playerName chooser} chooses {String.intercalate ", " names.toList} to discard"
  | _ => g

/-- Choose which applicable replacement or prevention effect to apply next (CR 616.1). -/
def chooseReplacement (g : Game) (p : PlayerId) (id : ReplacementId) : Except String Game := do
  match g.pending with
  | .chooseReplacement q choices =>
    if !g.decidesFor p q then
      throw s!"Only {g.playerName q} may choose a replacement effect"
    let effectiveId ← resolveReplacementChoiceId g choices id
    let chooser := effectiveId.player.getD q
    let g ← applyReplacementChoiceCost g chooser choices effectiveId
    let g := logReplacementChoiceSelection g chooser effectiveId
    let baseOrder := (g.replacementOrder.filter (· != effectiveId)).push effectiveId
    let order :=
      match effectiveId.kind with
      | .amplifyReveal instIdx revId =>
        let hasMoreRevealForInst := choices.any fun c =>
          c.object == effectiveId.object &&
            match c.kind with
            | .amplifyReveal i cid => i == instIdx && cid != revId
            | _ => false
        if hasMoreRevealForInst then baseOrder
        else
          let doneId : ReplacementId := { effectiveId with kind := .amplifyDone instIdx }
          (baseOrder.filter (· != doneId)).push doneId
      | _ => baseOrder
    let openedNestedPending : Bool :=
      match effectiveId.kind with
      | .asEntersBounceForCounters _ => g.pending != .none
      | _ => false
    let g :=
      if openedNestedPending then
        (g.change (.replacementOrder order)).popEmptyTopContinuationFrames
      else
        (g.changes #[.replacementOrder order, .pending .none]).popEmptyTopContinuationFrames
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
