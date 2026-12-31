import Mtg.Engine.Game.Activation
import Mtg.Engine.Proofs.RulesFlashLayer6

/-!
# CR 702.8 Flash Land-Play, Suspend & Cast-Gate Proofs (`Mtg.Engine.Proofs.RulesFlash`)

Re-exports `Mtg.Engine.Proofs.RulesFlashLayer6` (AST, redundancy, keyword counters, printed
timing, and CR 613.1f Layer 6) and proves runtime `Game.timingAllowsCast` instant equivalence,
land-play restrictions, CR 702.62a suspend, and `Game.canCast*` / `Game.playLandWith` integration
(`Game/Timing.lean`, `Game/Activation.lean`, `Game/Casting.lean`, `Game/LandsAndMana.lean`).
-/

namespace Mtg.Engine
namespace Game

private theorem zone_beq_self_flash (z : Zone) : (z == z) = true := by
  cases z with
  | battlefield | stack | exile | command | ante => rfl
  | library p | hand p | graveyard p | outside p =>
    cases p with
    | mk idx => exact beq_self_eq_true idx

/-! ### 6. CR 702.8a — Runtime Cast Timing (`Game.timingAllowsCast`) & Instant Equivalence -/

/-- Exact `dummy` object constructed inside `Game.timingAllowsCast`. -/
def timingProbeDummy (p : PlayerId) (face : CardDef) (card? : Option GameObject) : GameObject :=
  card?.getD
    { id := noSourceSentinelId, owner := p, controller := some p, zone := .hand p,
      printed := face, status := if face.name == "" then { faceDown := true } else {} }

/-- Exact `actualFace` computed inside `Game.timingAllowsCast`. -/
def timingProbeActualFace (g : Game) (face : CardDef) (card? : Option GameObject) : CardDef :=
  match card?.bind (fun o => g.actualPrintedManaCost? o face) with
  | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
  | none =>
    if face.name == "" then { face with manaCost := { symbols := #[] } }
    else face

/-- Exact stack-zone spell probe `spellObj` evaluated inside `Game.timingAllowsCast`. -/
def timingProbeSpellObj (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject) : GameObject :=
  let dummy := timingProbeDummy p face card?
  { dummy with
    zone := .stack
    controller := some p
    printed := timingProbeActualFace g face card?
    status := { dummy.status with faceDown := (face.name == "") } }

/-- Exact `ObjectView` constructed for peer/next-spell flash predicates inside
`Game.timingAllowsCast`. -/
def timingProbeSpellView (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject) : ObjectView :=
  let dummy := timingProbeDummy p face card?
  EvalExpr.spellFaceView g dummy (timingProbeActualFace g face card?) p
    (g.actualCastManaValue dummy face)

/-- Exact origin-zone object probe `originFaceObj` evaluated inside `Game.timingAllowsCast`
when `card? = some card` (CR 702.8a: flash functioning in the card's origin zone). -/
def timingProbeOriginObj (g : Game) (face : CardDef) (card : GameObject) : GameObject :=
  { card with
    printed := timingProbeActualFace g face (some card)
    status := { card.status with faceDown := (face.name == "") } }

/-- Exact priority gate `prioOk` checked by `Game.timingAllowsCast`. -/
def timingPrioOk (g : Game) (p : PlayerId)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true) : Bool :=
  if !requirePriority then true
  else if excludeStackId.isSome || ignorePending then
    !g.over && g.priority == p && g.playersReceivePriority
  else g.hasPriority p

/-- Default-argument `timingPrioOk` (`excludeStackId = none`, `ignorePending = false`,
`requirePriority = true`) is `Game.hasPriority g p`. -/
theorem timingPrioOk_default (g : Game) (p : PlayerId) :
    timingPrioOk g p none false true = g.hasPriority p := rfl

/-- When `requirePriority = false`, `timingPrioOk` is unconditionally `true`. -/
theorem timingPrioOk_requirePriority_false (g : Game) (p : PlayerId)
    (excludeStackId : Option ObjectId) (ignorePending : Bool) :
    timingPrioOk g p excludeStackId ignorePending false = true := rfl

/-- CR 117.1a / 505: Having sorcery-speed timing (`Game.asSorcery? g p = true`) implies having
priority (`Game.hasPriority g p = true`), because players always receive priority during
main phases. -/
theorem hasPriority_of_asSorcery (g : Game) (p : PlayerId)
    (h : g.asSorcery? p = true) :
    g.hasPriority p = true := by
  unfold asSorcery? at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨hnotOver, hpend⟩, _⟩, hmain⟩, _⟩, hprio⟩
  have hrecv : g.playersReceivePriority = true := by
    unfold playersReceivePriority
    cases hst : g.step with
    | precombatMain | postcombatMain => rfl
    | untap | upkeep | draw | beginningOfCombat | declareAttackers | declareBlockers
      | combatDamage | endOfCombat | «end» | cleanup =>
      rw [hst] at hmain
      exact Bool.noConfusion hmain
  unfold hasPriority
  simp [hnotOver, hpend, hprio, hrecv]

/-- CR 117.1a / 702.8a: `Game.timingAllowsCast = true` always requires `timingPrioOk = true`. -/
theorem timingAllowsCast_implies_prioOk (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (h : g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority = true) :
    timingPrioOk g p excludeStackId ignorePending requirePriority = true := by
  unfold timingAllowsCast at h
  dsimp only at h
  exact (Bool.and_eq_true _ _).mp h |>.1

/-- CR 117.1a / 702.8a: Whenever `timingPrioOk = false`, `Game.timingAllowsCast` returns
`false`, even if the card is an instant or has flash. -/
theorem timingAllowsCast_false_of_prioOk_false (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (h : timingPrioOk g p excludeStackId ignorePending requirePriority = false) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority = false := by
  cases htc : g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority with
  | false => rfl
  | true =>
    have hok := timingAllowsCast_implies_prioOk g p face excludeStackId ignorePending card?
      requirePriority htc
    exact Bool.noConfusion (h.symm.trans hok)

/-- CR 117.1a / 702.8a: Under default arguments (`excludeStackId = none`, `ignorePending = false`,
`requirePriority = true`), `Game.timingAllowsCast = true` requires `Game.hasPriority g p = true`. -/
theorem timingAllowsCast_implies_hasPriority (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (h : g.timingAllowsCast p face none false card? true = true) :
    g.hasPriority p = true :=
  timingAllowsCast_implies_prioOk g p face none false card? true h

/-- CR 117.1a / 702.8a: Flash does not bypass priority — when `g.hasPriority p = false`,
`Game.timingAllowsCast` returns `false` under default arguments. -/
theorem timingAllowsCast_false_of_no_priority (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hnoPrio : g.hasPriority p = false) :
    g.timingAllowsCast p face none false card? true = false :=
  timingAllowsCast_false_of_prioOk_false g p face none false card? true hnoPrio

private theorem bool_timing_of_override (p0 f a b c d e o s : Bool)
    (hf : f = false)
    (h : a = false ∨ b = true ∨ c = true ∨ d = true ∨ e = true ∨ o = true) :
    (p0 && if (f || (a && !b && !c && !d && !e && !o)) = true then s else true) = p0 := by
  subst hf
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bool_timing_sorcery (p0 f a b c d e o s : Bool)
    (ha : a = true) (hb : b = false) (hc : c = false) (hd : d = false) (he : e = false)
    (ho : o = false) (hp : s = true → p0 = true) :
    (p0 && if (f || (a && !b && !c && !d && !e && !o)) = true then s else true) = s := by
  subst ha hb hc hd he ho
  cases hs : s with
  | false => simp
  | true => simp [hp hs]

private theorem battlefield_empty_of_battlefieldAndEmblems_empty (g : Game)
    (h : g.battlefieldAndEmblems = #[]) : g.battlefield = #[] := by
  unfold battlefieldAndEmblems at h
  dsimp only at h
  split at h
  · exact h
  · have hle : g.battlefield.size ≤
        ((g.zoneObjects .command).foldl
          (fun acc o => if isCommandActiveCard o (g.baseCard o) then acc.push o else acc)
          g.battlefield).size := by
      rw [← Array.foldl_toList]
      generalize (g.zoneObjects .command).toList = l
      generalize g.battlefield = acc
      induction l generalizing acc with
      | nil => exact Nat.le_refl _
      | cons x xs ih =>
        dsimp [List.foldl]
        split
        · exact Nat.le_trans (by simp) (ih _)
        · exact ih acc
    have hsz : g.battlefield.size = 0 := by rw [h] at hle; exact Nat.eq_zero_of_le_zero hle
    exact Array.eq_empty_of_size_eq_zero hsz

private theorem eligibleOfferingSacrifices_empty_of_battlefieldAndEmblems_empty (g : Game)
    (p : PlayerId) (spellId : ObjectId) (q : ObjectPred)
    (h : g.battlefieldAndEmblems = #[]) :
    g.eligibleOfferingSacrifices p spellId q = #[] := by
  have hbf := battlefield_empty_of_battlefieldAndEmblems_empty g h
  unfold eligibleOfferingSacrifices permanentsOf
  rw [hbf]
  rfl

/-- CR 702.8a: When the stack-zone spell probe `timingProbeSpellObj g p face card?` has flash
and no sorcery-speed cast restriction applies to `p` (`castSpellsOnlyAsSorcery p = false`),
`Game.timingAllowsCast` reduces directly to `timingPrioOk` (bypassing `sorceryOk`). -/
theorem timingAllowsCast_eq_prioOk_of_spell_flash (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hkw : KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face card?)) =
      true := hflash
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  · exact hnotForced
  · left
    change (!_ && !_ &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face card?)) && !_) =
      false
    rw [hkw]
    simp

/-- CR 702.8a: Under default arguments, when the stack-zone spell probe has flash and no
sorcery-speed cast restriction applies to `p`, `Game.timingAllowsCast` equals `Game.hasPriority g p`. -/
theorem timingAllowsCast_eq_hasPriority_of_spell_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face none false card? true = g.hasPriority p :=
  timingAllowsCast_eq_prioOk_of_spell_flash g p face none false card? true hnotForced hflash

/-- CR 702.8a: When the origin-zone card probe `timingProbeOriginObj g face card` has flash
(flash functioning in hand, graveyard, exile, command, or library) and no sorcery-speed cast
restriction applies to `p`, `Game.timingAllowsCast` reduces directly to `timingPrioOk`. -/
theorem timingAllowsCast_eq_prioOk_of_origin_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card : GameObject)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hkw : KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card)) =
      true := hflash
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  · exact hnotForced
  · left
    change (!_ && !_ && !_ &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card))) = false
    rw [hkw]
    simp

/-- CR 702.8a: Under default arguments, when the origin-zone card probe has flash and no
sorcery-speed cast restriction applies to `p`, `Game.timingAllowsCast` equals `Game.hasPriority g p`. -/
theorem timingAllowsCast_eq_hasPriority_of_origin_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card : GameObject)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face none false (some card) true = g.hasPriority p :=
  timingAllowsCast_eq_prioOk_of_origin_flash g p face card none false true hnotForced hflash

/-- CR 304.1 / 117.1a: When the evaluated spell face has card type `.instant` and no sorcery-speed
cast restriction applies to `p`, `Game.timingAllowsCast` reduces directly to `timingPrioOk`. -/
theorem timingAllowsCast_eq_prioOk_of_instant (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  · exact hnotForced
  · left
    change (!(g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
        (timingProbeActualFace g face card?)).1.contains .instant && !_ && !_ && !_) = false
    rw [hinst]
    simp

/-- CR 304.1 / 117.1a: Under default arguments, an instant spell's `Game.timingAllowsCast`
equals `Game.hasPriority g p` when no sorcery-speed cast restriction applies to `p`. -/
theorem timingAllowsCast_eq_hasPriority_of_instant (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant = true) :
    g.timingAllowsCast p face none false card? true = g.hasPriority p :=
  timingAllowsCast_eq_prioOk_of_instant g p face none false card? true hnotForced hinst

/-- CR 702.8a ("You may play this card any time you could cast an instant"): Under identical
game state and priority parameters (without a sorcery-speed cast restriction), a spell with flash
on its stack-zone probe has the exact same `Game.timingAllowsCast` result as any instant spell. -/
theorem timingAllowsCast_spell_flash_eq_instant (g : Game) (p : PlayerId)
    (face instFace : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? instCard? : Option GameObject := none) (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p instFace instCard?)
      (timingProbeActualFace g instFace instCard?)).1.contains .instant = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      g.timingAllowsCast p instFace excludeStackId ignorePending instCard? requirePriority := by
  rw [timingAllowsCast_eq_prioOk_of_spell_flash g p face excludeStackId ignorePending card?
        requirePriority hnotForced hflash,
      timingAllowsCast_eq_prioOk_of_instant g p instFace excludeStackId ignorePending instCard?
        requirePriority hnotForced hinst]

/-- CR 702.8a ("You may play this card any time you could cast an instant"): Under identical
game state and priority parameters (without a sorcery-speed cast restriction), a card with flash
on its origin-zone probe has the exact same `Game.timingAllowsCast` result as any instant spell. -/
theorem timingAllowsCast_origin_flash_eq_instant (g : Game) (p : PlayerId)
    (face instFace : CardDef) (card : GameObject)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (instCard? : Option GameObject := none) (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p instFace instCard?)
      (timingProbeActualFace g instFace instCard?)).1.contains .instant = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      g.timingAllowsCast p instFace excludeStackId ignorePending instCard? requirePriority := by
  rw [timingAllowsCast_eq_prioOk_of_origin_flash g p face card excludeStackId ignorePending
        requirePriority hnotForced hflash,
      timingAllowsCast_eq_prioOk_of_instant g p instFace excludeStackId ignorePending instCard?
        requirePriority hnotForced hinst]

/-- CR 702.8a / 117.1a: Whenever `p` has priority, no sorcery-speed cast restriction applies to
`p`, and the spell probe has flash, `Game.timingAllowsCast` returns `true` — regardless of whose
turn it is, what step or phase the turn is in, or whether the stack is empty. -/
theorem timingAllowsCast_of_spell_flash_and_hasPriority (g : Game) (p : PlayerId)
    (face : CardDef) (card? : Option GameObject := none)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hprio : g.hasPriority p = true)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face none false card? true = true := by
  rw [timingAllowsCast_eq_hasPriority_of_spell_flash g p face card? hnotForced hflash, hprio]

/-- CR 702.8a / 117.1a: Whenever `p` has priority, no sorcery-speed cast restriction applies to
`p`, and the origin-zone card probe has flash, `Game.timingAllowsCast` returns `true` — regardless
of whose turn it is, what step or phase the turn is in, or whether the stack is empty. -/
theorem timingAllowsCast_of_origin_flash_and_hasPriority (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hprio : g.hasPriority p = true)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face none false (some card) true = true := by
  rw [timingAllowsCast_eq_hasPriority_of_origin_flash g p face card hnotForced hflash, hprio]

/-- CR 702.8a: For play-permission ranking (`requirePriority = false`), spell-zone flash
yields `Game.timingAllowsCast = true` when no sorcery-speed cast restriction applies to `p`. -/
theorem timingAllowsCast_of_requirePriority_false_and_spell_flash (g : Game) (p : PlayerId)
    (face : CardDef) (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? false = true := by
  rw [timingAllowsCast_eq_prioOk_of_spell_flash g p face excludeStackId ignorePending card? false
    hnotForced hflash]
  rfl

/-- CR 702.8a: For play-permission ranking (`requirePriority = false`), origin-zone flash
yields `Game.timingAllowsCast = true` when no sorcery-speed cast restriction applies to `p`. -/
theorem timingAllowsCast_of_requirePriority_false_and_origin_flash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) false = true := by
  rw [timingAllowsCast_eq_prioOk_of_origin_flash g p face card excludeStackId ignorePending false
    hnotForced hflash]
  rfl

/-- CR 609.4 / 702.8a: An active play permission with `asFlash = true` in `g.playPermissionsFor`
reduces `Game.timingAllowsCast` directly to `timingPrioOk` when no sorcery-speed restriction
applies to `p`. -/
theorem timingAllowsCast_eq_prioOk_of_perm_asFlash (g : Game) (p : PlayerId) (face : CardDef)
    (card : GameObject) (pm : PlayPermission)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hmem : pm ∈ g.playPermissionsFor p card) (hasf : pm.asFlash = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hany : (g.playPermissionsFor p card).any (·.asFlash) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    exact ⟨pm, Array.mem_toList_iff.mpr hmem, hasf⟩
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  · exact hnotForced
  · right; right; right; right; left
    rw [hany]
    rfl

/-- CR 609.4 / 702.8a: An active exiled-by-source play permission with `asFlash = true` reduces
`Game.timingAllowsCast` directly to `timingPrioOk` when no sorcery-speed restriction applies. -/
theorem timingAllowsCast_eq_prioOk_of_exiled_perm_asFlash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject) (pm : PlayPermission)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hperm : g.exiledBySourcePlayPermission? p card = some pm) (hasf : pm.asFlash = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hany : (g.exiledBySourcePlayPermission? p card).any (·.asFlash) = true := by
    rw [hperm]; exact hasf
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  · exact hnotForced
  · right; right; right; right; left
    rw [hany]
    exact Bool.or_true _

/-- CR 609.4 / 702.8a: An active `.playerRule p (.nextSpellHasFlash .anyObject) d` continuous
effect reduces `Game.timingAllowsCast` directly to `timingPrioOk` when no sorcery-speed restriction
applies to `p`. -/
theorem timingAllowsCast_eq_prioOk_of_nextSpellHasFlash_anyObject (g : Game) (p : PlayerId)
    (face : CardDef) (eid : EffectId) (d : EffectDuration)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hmem : (eid, ContinuousEffectSpec.playerRule p (.nextSpellHasFlash .anyObject) d) ∈
      g.activeEffects)
    (hact : g.durationActive d = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hpeq : (p == p) = true := by cases p with | mk idx => exact beq_self_eq_true idx
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  · exact hnotForced
  · right; right; right; left
    rw [← Array.any_toList, List.any_eq_true]
    refine ⟨(eid, .playerRule p (.nextSpellHasFlash .anyObject) d),
      Array.mem_toList_iff.mpr hmem, ?_⟩
    dsimp only
    rw [hpeq, hact]
    rfl

/-- CR 708.2a / 702.37a: When timing-checking a face-down Morph cast (`morphSpellFace`, whose
`name` is `""`), the stack-zone probe `timingProbeSpellObj` is face-down masked. -/
theorem timingProbeSpellObj_morph_isFaceDownMasked (g : Game) (p : PlayerId)
    (card? : Option GameObject) :
    isFaceDownMasked (timingProbeSpellObj g p morphSpellFace card?) = true := by
  rfl

/-- CR 708.2a / 702.37a / 702.8a: Because `morphSpellFace` produces a face-down masked stack
probe, printed flash is stripped from `baseKeywordsWithCounters` on a face-down Morph cast
(for any non-LKI card). -/
theorem baseKeywordsWithCounters_timingProbeSpellObj_morph_hasFlash_false (g : Game)
    (p : PlayerId) (card? : Option GameObject)
    (hlki : ∀ card, card? = some card → card.isLkiSnapshot = false) :
    KeywordAbility.hasFlash
        (g.baseKeywordsWithCounters (timingProbeSpellObj g p morphSpellFace card?)) = false := by
  apply baseKeywordsWithCounters_faceDown_hasFlash g _ _ (timingProbeSpellObj_morph_isFaceDownMasked g p card?)
  cases card? with
  | none => rfl
  | some card => exact hlki card rfl

/-- CR 702.143a / 406.3 / 702.8a: When casting a named face (`face.name ≠ ""`), even from a
face-down exiled card (such as a foretold card), neither `timingProbeSpellObj` nor
`timingProbeOriginObj` is face-down masked, so the face's printed flash remains visible. -/
theorem timingProbeSpellObj_faceUp_not_faceDownMasked (g : Game) (p : PlayerId)
    (face : CardDef) (card? : Option GameObject) (hname : face.name ≠ "") :
    isFaceDownMasked (timingProbeSpellObj g p face card?) = false := by
  have hbeq : (face.name == "") = false := beq_false_of_ne hname
  unfold isFaceDownMasked timingProbeSpellObj
  simp [hbeq]

/-- CR 702.143a / 406.3 / 702.8a: When casting a named face (`face.name ≠ ""`),
`timingProbeOriginObj` has `faceDown = false`, so `isFaceDownMasked` is `false`. -/
theorem timingProbeOriginObj_faceUp_not_faceDownMasked (g : Game) (face : CardDef)
    (card : GameObject) (hname : face.name ≠ "") :
    isFaceDownMasked (timingProbeOriginObj g face card) = false := by
  have hbeq : (face.name == "") = false := beq_false_of_ne hname
  unfold isFaceDownMasked timingProbeOriginObj
  simp [hbeq]

/-- CR 307.5 / 117.1a / 702.8a: Under default arguments, a non-instant, non-land spell without
flash (on either its stack or origin probe) and without any self/peer/effect/permission
`"as though it had flash"` override is allowed by `Game.timingAllowsCast` if and only if
`Game.asSorcery? g p = true`. -/
theorem timingAllowsCast_eq_asSorcery_of_no_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hnotInst : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant = false)
    (hnotLand : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .land = false)
    (hnoSpellFlash : g.hasFlash (timingProbeSpellObj g p face card?) = false)
    (hnoOriginFlash : ∀ card, card? = some card →
      g.hasFlash (timingProbeOriginObj g face card) = false)
    (hnoSelf : g.staticAbilities (timingProbeSpellObj g p face card?) = #[])
    (hnoPeer : g.battlefieldAndEmblems = #[])
    (hnoEff : g.activeEffects = #[])
    (hnoPerm : ∀ card, card? = some card →
      ((g.playPermissionsFor p card).any (·.asFlash) ||
        (g.exiledBySourcePlayPermission? p card).any (·.asFlash)) = false) :
    g.timingAllowsCast p face none false card? true = g.asSorcery? p := by
  have hkw : KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face card?)) =
      false := hnoSpellFlash
  cases card? with
  | none =>
    unfold timingAllowsCast
    dsimp only
    apply bool_timing_sorcery
    · change (!(g.faceCdaCharacteristics (timingProbeSpellObj g p face none)
          (timingProbeActualFace g face none)).1.contains .instant &&
        !(g.faceCdaCharacteristics (timingProbeSpellObj g p face none)
          (timingProbeActualFace g face none)).1.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face none)) &&
        !false) = true
      rw [hnotInst, hnotLand, hkw]
      rfl
    · change (g.staticAbilities (timingProbeSpellObj g p face none)).any _ = false
      rw [hnoSelf, ← Array.any_toList]; rfl
    · rw [hnoPeer, ← Array.any_toList]; rfl
    · rw [hnoEff, ← Array.any_toList]; rfl
    · rfl
    · rfl
    · exact hasPriority_of_asSorcery g p
  | some card =>
    have horig : KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card)) =
        false := hnoOriginFlash card rfl
    have hperm :
        ((g.playPermissionsFor p card).any (·.asFlash) ||
          (g.exiledBySourcePlayPermission? p card).any (·.asFlash)) = false := hnoPerm card rfl
    unfold timingAllowsCast
    dsimp only
    apply bool_timing_sorcery
    · change (!(g.faceCdaCharacteristics (timingProbeSpellObj g p face (some card))
          (timingProbeActualFace g face (some card))).1.contains .instant &&
        !(g.faceCdaCharacteristics (timingProbeSpellObj g p face (some card))
          (timingProbeActualFace g face (some card))).1.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face (some card))) &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card))) = true
      rw [hnotInst, hnotLand, hkw, horig]
      rfl
    · change (g.staticAbilities (timingProbeSpellObj g p face (some card))).any _ = false
      rw [hnoSelf, ← Array.any_toList]; rfl
    · rw [hnoPeer, ← Array.any_toList]; rfl
    · rw [hnoEff, ← Array.any_toList]; rfl
    · exact hperm
    · rw [← Array.any_toList, List.any_eq_false]
      intro q _
      rw [eligibleOfferingSacrifices_empty_of_battlefieldAndEmblems_empty g p card.id q hnoPeer]
      decide
    · exact hasPriority_of_asSorcery g p

/-! ### 7. CR 305.2b/305.3/117.1a Land-Play Restrictions, CR 702.62a Suspend & CR 601.3 / 702.61a Cast Locks

Note on CR 702.8a / 701.18b / 305.9: “You may play this card any time you could cast an
instant” includes playing a land with flash on your own turn outside a main phase or with a
nonempty stack when you have priority and a land play remaining (`Game.canPlayLand` currently
checks the card-independent default `asSorcery?` window and does not inspect a card). The
theorems below cover strictly the land-play restrictions that hold even for a land with flash:
off-turn plays (CR 305.3), exhausted land plays (CR 305.2b), and missing priority
(CR 117.1a / 702.8a). -/

private theorem canPlayLand_implies_asSorcery (g : Game) (p : PlayerId)
    (h : g.canPlayLand p = true) :
    g.asSorcery? p = true := by
  unfold canPlayLand at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

private theorem canPlayLand_false_of_not_asSorcery (g : Game) (p : PlayerId)
    (h : g.asSorcery? p = false) :
    g.canPlayLand p = false := by
  unfold canPlayLand
  simp [h]

/-- CR 305.3: A player cannot play a land, for any reason, during another player's turn
(`g.activePlayer ≠ p`), even if the land has flash. -/
theorem canPlayLand_false_of_opponent_turn (g : Game) (p : PlayerId)
    (hne : g.activePlayer ≠ p) :
    g.canPlayLand p = false := by
  have hbeq : (g.activePlayer == p) = false := by
    cases ha : g.activePlayer with
    | mk i =>
      cases hp : p with
      | mk j =>
        have hneIdx : i ≠ j := fun heq => hne (by rw [ha, hp, heq])
        change (i == j) = false
        exact beq_false_of_ne hneIdx
  apply canPlayLand_false_of_not_asSorcery
  unfold asSorcery?
  simp [hbeq]

/-- CR 305.2b: A player cannot play a land, for any reason, if they have no land plays
remaining this turn (`g.landPlaysAllowed p ≤ g.loggedLandsPlayed p`), even if the land has
flash. -/
theorem canPlayLand_false_of_no_land_plays_remaining (g : Game) (p : PlayerId)
    (hlim : g.landPlaysAllowed p ≤ g.loggedLandsPlayed p) :
    g.canPlayLand p = false := by
  have hlt : decide (g.loggedLandsPlayed p < g.landPlaysAllowed p) = false :=
    decide_eq_false (by omega)
  unfold canPlayLand
  simp [hlt]

/-- CR 117.1a / 702.8a: Without priority (`g.hasPriority p = false`), a player could not cast
an instant and cannot play a land. -/
theorem canPlayLand_false_of_no_priority (g : Game) (p : PlayerId)
    (hnoPrio : g.hasPriority p = false) :
    g.canPlayLand p = false := by
  cases h : g.canPlayLand p with
  | false => rfl
  | true =>
    have hp := hasPriority_of_asSorcery g p (canPlayLand_implies_asSorcery g p h)
    exact Bool.noConfusion (hnoPrio.symm.trans hp)

/-- CR 305.3: `Game.playLandWith` rejects playing a land during another player's turn
(`g.activePlayer ≠ p`), even if the land has flash. -/
theorem playLandWith_err_of_opponent_turn (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (hne : g.activePlayer ≠ p) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_false_of_opponent_turn g p hne]
  rfl

/-- CR 305.2b: `Game.playLandWith` rejects playing a land when `p` has no land plays remaining
this turn (`g.landPlaysAllowed p ≤ g.loggedLandsPlayed p`), even if the land has flash. -/
theorem playLandWith_err_of_no_land_plays_remaining (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (hlim : g.landPlaysAllowed p ≤ g.loggedLandsPlayed p) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_false_of_no_land_plays_remaining g p hlim]
  rfl

/-- CR 117.1a / 702.8a: `Game.playLandWith` rejects playing a land when `p` does not have
priority (`g.hasPriority p = false`). -/
theorem playLandWith_err_of_no_priority (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (hnoPrio : g.hasPriority p = false) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_false_of_no_priority g p hnoPrio]
  rfl

/-- Extract `(n, costSpec)` from a `KeywordAbility.suspend` entry (CR 702.62a). -/
def suspendKeywordSpec? : KeywordAbility → Option (Nat × CostSpec)
  | .suspend n cs => some (n, cs)
  | _ => none

/-- CR 702.8a / 702.62a / 116.2f: Suspending a card with Suspend `n costSpec` (with a
non-Phyrexian payable mana cost) and spell-zone flash from hand succeeds via
`Game.suspendCard` whenever `p` has priority and no global casting lock applies — even when
`Game.asSorcery? g p = false` (e.g., on an opponent's turn or with spells on the stack). -/
theorem suspendCard_ok_of_spell_flash_nonPhyrexian (g : Game) (p : PlayerId) (id : ObjectId)
    (o : GameObject) (pl : Player) (n : Nat) (costSpec : CostSpec)
    (pool' : ManaPool) (spentUnits : Array ManaUnit)
    (hprio : g.hasPriority p = true)
    (hcant : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = false)
    (hlock : g.combatLocksNonManaAbilities = false)
    (hopp : g.opponentsCantCastOnActiveTurn p = false)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hfind : g.findObject? id = some o)
    (hzone : o.zone = .hand p)
    (hdisc : isDiscardableCard o = true)
    (hzoneRule : g.cantCastCardFromZone p o = false)
    (hsusp : (g.currentKeywords o).findSome? suspendKeywordSpec? = some (n, costSpec))
    (hname : g.spellNameForbidden (g.baseCard o).name = false)
    (hflash : g.hasFlash (timingProbeSpellObj g p (g.baseCard o) (some o)) = true)
    (hpl : g.findPlayer? p = some pl)
    (hnoLife : g.costHasLifePayableSymbol p costSpec.manaCost = false)
    (hpay : costSpec.manaCost.includesManaPayment = true →
      pl.manaPool.payUnits? costSpec.manaCost (g.withSpendAsAnyColor p {}) =
        some (pool', spentUnits)) :
    (g.suspendCard p id).isOk = true := by
  have hzne : (o.zone != .hand p) = false := by
    rw [hzone]
    unfold bne
    rw [zone_beq_self_flash]
    rfl
  have htim : g.timingAllowsCast p (g.baseCard o) none false (some o) true = true :=
    timingAllowsCast_of_spell_flash_and_hasPriority g p (g.baseCard o) (some o) hnotForced hprio hflash
  have hcongr : ∀ (f : KeywordAbility → Option (Nat × CostSpec)),
      (∀ k, f k = suspendKeywordSpec? k) →
      (g.currentKeywords o).findSome? f = some (n, costSpec) := by
    intro f hf
    rw [show f = suspendKeywordSpec? from funext hf]
    exact hsusp
  delta suspendCard
  simp only [hprio, hcant, hss, hlock, hopp, hfind, hzne, hdisc, hzoneRule,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hcongr _ (fun k => by cases k <;> rfl)]
  simp only [hname, htim, hpl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hinc : costSpec.manaCost.includesManaPayment with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.isOk, Except.toBool]
  | true =>
    simp only [↓reduceIte, hnoLife, Bool.not_false, hpay hinc, Except.isOk, Except.toBool]

/-- CR 702.8a / 702.62a / 116.2f: Suspending a card with Suspend `n costSpec` (with a
non-life-payable mana cost) and origin-zone flash in hand succeeds via `Game.suspendCard`
whenever `p` has priority and no global casting lock or sorcery-speed restriction applies —
even when `Game.asSorcery? g p = false`. -/
theorem suspendCard_ok_of_origin_flash_nonPhyrexian (g : Game) (p : PlayerId) (id : ObjectId)
    (o : GameObject) (pl : Player) (n : Nat) (costSpec : CostSpec)
    (pool' : ManaPool) (spentUnits : Array ManaUnit)
    (hprio : g.hasPriority p = true)
    (hcant : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = false)
    (hlock : g.combatLocksNonManaAbilities = false)
    (hopp : g.opponentsCantCastOnActiveTurn p = false)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hfind : g.findObject? id = some o)
    (hzone : o.zone = .hand p)
    (hdisc : isDiscardableCard o = true)
    (hzoneRule : g.cantCastCardFromZone p o = false)
    (hsusp : (g.currentKeywords o).findSome? suspendKeywordSpec? = some (n, costSpec))
    (hname : g.spellNameForbidden (g.baseCard o).name = false)
    (hflash : g.hasFlash (timingProbeOriginObj g (g.baseCard o) o) = true)
    (hpl : g.findPlayer? p = some pl)
    (hnoLife : g.costHasLifePayableSymbol p costSpec.manaCost = false)
    (hpay : costSpec.manaCost.includesManaPayment = true →
      pl.manaPool.payUnits? costSpec.manaCost (g.withSpendAsAnyColor p {}) =
        some (pool', spentUnits)) :
    (g.suspendCard p id).isOk = true := by
  have hzne : (o.zone != .hand p) = false := by
    rw [hzone]
    unfold bne
    rw [zone_beq_self_flash]
    rfl
  have htim : g.timingAllowsCast p (g.baseCard o) none false (some o) true = true :=
    timingAllowsCast_of_origin_flash_and_hasPriority g p (g.baseCard o) o hnotForced hprio hflash
  have hcongr : ∀ (f : KeywordAbility → Option (Nat × CostSpec)),
      (∀ k, f k = suspendKeywordSpec? k) →
      (g.currentKeywords o).findSome? f = some (n, costSpec) := by
    intro f hf
    rw [show f = suspendKeywordSpec? from funext hf]
    exact hsusp
  delta suspendCard
  simp only [hprio, hcant, hss, hlock, hopp, hfind, hzne, hdisc, hzoneRule,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hcongr _ (fun k => by cases k <;> rfl)]
  simp only [hname, htim, hpl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hinc : costSpec.manaCost.includesManaPayment with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.isOk, Except.toBool]
  | true =>
    simp only [↓reduceIte, hnoLife, Bool.not_false, hpay hinc, Except.isOk, Except.toBool]

/-- CR 702.8a / 601.3 / 702.61a: Flash ("any time you could cast an instant") does not override
global prohibitions that stop instant spells (`splitSecondOnStack`,
`combatLocksNonManaAbilities`, `opponentsCantCastOnActiveTurn`, `cantCastSpellsThisTurn`, or
`cantCastFromZoneByRule`) in `Game.canCastFrontFace`. -/
theorem canCastFrontFace_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastFrontFace p o = false := by
  unfold canCastFrontFace
  dsimp only
  rcases hlock with h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · have hz : ∀ x : GameObject, (unmaskExiledForPlay x).zone = x.zone := by
      intro x; unfold unmaskExiledForPlay; split <;> rfl
    cases (g.playBaseCard o).isSplitCard <;>
      simp [cantCastCardFromZone, hz, h]

/-- CR 702.8a / 601.3 / 702.37a / 702.61a: Global casting prohibitions that stop instants also
reject face-down Morph casting in `Game.canCastMorphFaceDown` regardless of flash. -/
theorem canCastMorphFaceDown_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastMorphFaceDown p o = false := by
  unfold canCastMorphFaceDown
  dsimp only
  rcases hlock with h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · cases hfd : isFaceDownExiled o <;>
      simp [cantCastCardFromZone, unmaskExiledForPlay, hfd, h]

/-- CR 702.8a / 601.3 / 702.162a / 702.61a: Global casting prohibitions that stop instants also
reject converted More Than Meets the Eye casting in `Game.canCastMoreThanMeetsTheEye` regardless of flash. -/
theorem canCastMoreThanMeetsTheEye_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastMoreThanMeetsTheEye p o = false := by
  unfold canCastMoreThanMeetsTheEye
  dsimp only
  cases (g.playBaseCard o).otherFace with
  | none => rfl
  | some _ =>
    dsimp only
    split
    · rfl
    · rcases hlock with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · cases hfd : isFaceDownExiled o <;>
          simp [cantCastCardFromZone, unmaskExiledForPlay, hfd, h]

/-- CR 702.8a / 601.3 / 702.61a: Global casting prohibitions that stop instants reject
`Game.canCast` (front-face, Morph face-down, and More Than Meets the Eye) regardless of flash. -/
theorem canCast_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCast p o = false := by
  unfold canCast
  rw [canCastFrontFace_false_of_global_cast_lock g p o hlock,
    canCastMorphFaceDown_false_of_global_cast_lock g p o hlock,
    canCastMoreThanMeetsTheEye_false_of_global_cast_lock g p o hlock]
  rfl

/-- CR 702.8a / 601.3 / 702.61a / 716.3: Global casting prohibitions that stop instants also
reject Adventure casting in `Game.canCastAdventure` regardless of flash. -/
theorem canCastAdventure_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastAdventure p o = false := by
  unfold canCastAdventure
  cases (g.playBaseCard o).adventure with
  | none => rfl
  | some adv =>
    dsimp only
    rcases hlock with h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [cantCastCardFromZone, h]

/-- CR 702.8a / 601.3: The timing guard inside `Game.validateCastSpellBase` (`timingAllowsCast ||
anyIgnoreTiming || sneakCost.isSome`) is unconditionally satisfied whenever `timingPrioOk`
holds and the spell probe has flash. -/
theorem validateCastSpellBase_timing_clause_of_spell_flash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject) (excludeIdOverride : Option ObjectId)
    (anyIgnoreTiming : Bool) (sneakCost : Option CostSpec)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hprio : timingPrioOk g p excludeIdOverride false true = true)
    (hflash : g.hasFlash (timingProbeSpellObj g p face (some card)) = true) :
    (g.timingAllowsCast p face (excludeStackId := excludeIdOverride) (card? := some card) ||
      anyIgnoreTiming || sneakCost.isSome) = true := by
  rw [timingAllowsCast_eq_prioOk_of_spell_flash g p face excludeIdOverride false (some card) true
    hnotForced hflash, hprio]
  rfl

/-- CR 702.8a / 601.3: The timing guard inside `Game.validateCastSpellBase` is satisfied whenever
`timingPrioOk` holds, no sorcery-speed restriction applies, and the origin-zone card probe has flash. -/
theorem validateCastSpellBase_timing_clause_of_origin_flash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject) (excludeIdOverride : Option ObjectId)
    (anyIgnoreTiming : Bool) (sneakCost : Option CostSpec)
    (hnotForced : g.castSpellsOnlyAsSorcery p = false)
    (hprio : timingPrioOk g p excludeIdOverride false true = true)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    (g.timingAllowsCast p face (excludeStackId := excludeIdOverride) (card? := some card) ||
      anyIgnoreTiming || sneakCost.isSome) = true := by
  rw [timingAllowsCast_eq_prioOk_of_origin_flash g p face card excludeIdOverride false true
    hnotForced hflash, hprio]
  rfl

end Game
end Mtg.Engine
