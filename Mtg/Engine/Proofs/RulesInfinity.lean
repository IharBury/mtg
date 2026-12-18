import Mtg.Engine.Card.PrintOracle.Abilities
import Mtg.Engine.Proofs.RulesInfinityCore
import Mtg.Engine.Proofs.RulesHarness

/-!
# CR 702.186 Infinity (`∞`) Rendering & End-to-End Harnessing Proofs (`Mtg.Engine.Proofs.RulesInfinity`)

Non-precompiled higher-tier Tier-B formal proof suite (compiling off
`Mtg.Engine.OracleParser`, re-exporting `Mtg.Engine.Proofs.RulesInfinityCore`
and composing with `Mtg.Engine.Proofs.RulesHarness`) covering **CR 702.186
(`∞` / Infinity)** (subrules **CR 702.186a–b** on the 6 November 2026
Comprehensive Rules) and its end-to-end composition with **CR 701.64 (Harness)**
and canonical `ToOracle` rendering:

- **Section 1 — CR 702.186a–b Canonical `ToOracle` Rendering (`PrintOracle/Abilities.lean`)**:
  - `renderContinuousCore` and `printStaticAbilityCore` render `infinityStatic mod`
    (`StaticAbility.continuous (some TriggeredAbility.condSourceHarnessed) StaticAbility.scopeSelf mod`)
    with the canonical `"∞ — [Ability]"` prefix for every self-granting ability kind:
    single keyword (inline or parameterized, `KeywordAbility.renderOracleLines`),
    single activated ability, single triggered ability, single static ability,
    paired keyword-granting static abilities, and the compound `"When that mana is spent ..."`
    activated+triggered mana-rider form.
  - Non-self scopes (`StaticAbility.isScopeSelf sc = false`) and non-self-granting
    modifications (such as P/T boosts, ability removal, or copy-only keyword grants)
    bypass `"∞ — "` and fall back to `renderContinuousRegularCore`.
- **Section 2 — End-to-End CR 701.64a → CR 702.186b Harnessing Transition
  (`Game.execPermanent` + `RulesHarness` + Layer 6)**:
  - State-transition preservation lemma (`execPermanent_harness_singleton_state`):
    executing `PermanentOp.setDesignation objs .harnessed true` on a single unharnessed
    battlefield permanent `o` in an open event batch preserves `activeEffects`, `players`,
    `zoneObjects .command`, `findObjectIdx?`, and cast-history queries (`castForBlitz`,
    `castForDash`, `castForEvoke`), updates `g'.battlefield` from `#[o]` to `#[o']`
    (with `o'.status.harnessed = true`), and leaves `o'` unchanged on any immediate
    second harness (**CR 701.64a** strict idempotence).
  - End-to-end before/after activation theorems for every CR 702.186b granted ability kind:
    keyword abilities (`execPermanent_harness_activates_infinity_keyword` and canonical
    `.this` specialization `execPermanent_harness_this_activates_infinity_keyword`),
    triggered abilities (`execPermanent_harness_activates_infinity_triggered`),
    non-mana activated abilities (`execPermanent_harness_activates_infinity_activated_nonMana`),
    fixed mana abilities (`execPermanent_harness_activates_infinity_fixedMana`),
    and static abilities (`execPermanent_harness_activates_infinity_static` plus the
    zero-side-condition `execPermanent_harness_activates_infinity_costModifier` corollary).
  - Non-battlefield / phased-out negative transition
    (`execPermanent_harness_nonBattlefield_infinity_inactive`, **CR 701.64b / CR 702.186b /
    CR 110.1 / CR 113.6 / CR 702.26b**): attempting to harness a non-battlefield card or
    phased-out permanent is a strict no-op and leaves its `∞` ability inactive in Layer 6.
-/

namespace Mtg.Engine
open PrintOracle

/-! ### 1. Canonical `ToOracle` Rendering of `∞ — [Ability]` (CR 702.186a–b) -/

private theorem array_forIn_singleton_id {α β : Type} (x : α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (#[x] : Array α) init f : Id β) =
      match (f x init).run with
      | .done b => pure b
      | .yield b => pure b := by
  change (forIn [x] init f : Id β) = _
  simp only [List.forIn_cons, List.forIn_nil, Id.run, bind, pure]
  cases f x init <;> rfl

private theorem array_singleton_isEmpty {α : Type} (x : α) : (#[x] : Array α).isEmpty = false := rfl

private theorem array_pair_isEmpty {α : Type} (x y : α) : (#[x, y] : Array α).isEmpty = false := rfl

private theorem array_singleton_all {α : Type} (x : α) (p : α → Bool) :
    (#[x] : Array α).all p = p x := by simp

private theorem array_pair_all {α : Type} (x y : α) (p : α → Bool) :
    (#[x, y] : Array α).all p = (p x && p y) := by simp

private theorem prefix_infinity_eq (s : String) :
    toString "∞" ++ toString " — " ++ toString s = s!"∞ — {s}" := by
  change ("∞" ++ " — ") ++ s = "∞ — " ++ s
  rfl

private theorem keywordAbility_renderOracleLines_singleton (kw : KeywordAbility) :
    KeywordAbility.renderOracleLines #[kw] =
      [if KeywordAbility.isInlineKeyword kw then
         capitalizeAscii (KeywordAbility.toOracleStr { capitalize := false } kw)
       else
         KeywordAbility.toOracleStr { capitalize := true } kw] := by
  unfold KeywordAbility.renderOracleLines
  dsimp only
  cases h : KeywordAbility.isInlineKeyword kw <;> (simp [h, Id.run]; rfl)

/-- CR 702.186a–b: A non-self scope (`StaticAbility.isScopeSelf sc = false`) never
renders with the `"∞ — "` shorthand, even when gated by
`TriggeredAbility.condSourceHarnessed`; `renderContinuousCore` delegates to
`renderContinuousRegularCore`. -/
theorem renderContinuousCore_infinity_nonSelf (h : PrintOracleHooks) (ctx : PrintCtx)
    (sc : ObjectFilter) (mod : ContinuousModification)
    (hnonSelf : StaticAbility.isScopeSelf sc = false) :
    renderContinuousCore h ctx (some TriggeredAbility.condSourceHarnessed) sc mod =
      renderContinuousRegularCore h ctx (some TriggeredAbility.condSourceHarnessed) sc mod := by
  unfold renderContinuousCore
  change (if StaticAbility.isScopeSelf sc = true then
      (renderPrefixedSelfGrant? h ctx "∞" mod).getD
        (renderContinuousRegularCore h ctx (some TriggeredAbility.condSourceHarnessed) sc mod)
    else renderContinuousRegularCore h ctx (some TriggeredAbility.condSourceHarnessed) sc mod) = _
  simp [hnonSelf]

/-- CR 702.186a–b: `renderPrefixedSelfGrant?` returns `none` for modifications that are
not self-granting abilities (such as base P/T setting, ability removal, or copy-only keyword
grants `grantKeywords ks true`), so `printStaticAbilityCore` falls back to
`renderContinuousRegularCore`. -/
theorem renderPrefixedSelfGrant?_infinity_setBasePT_none (h : PrintOracleHooks) (ctx : PrintCtx)
    (p? t? : Option ValueExpr) :
    renderPrefixedSelfGrant? h ctx "∞" (.setBasePT p? t?) = none := by
  have hflat : ContinuousModification.flatten (.setBasePT p? t?) = #[.setBasePT p? t?] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  rfl

theorem renderPrefixedSelfGrant?_infinity_loseAll_none (h : PrintOracleHooks) (ctx : PrintCtx) :
    renderPrefixedSelfGrant? h ctx "∞" .loseAllAbilities = none := by
  have hflat : ContinuousModification.flatten .loseAllAbilities = #[.loseAllAbilities] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  rfl

theorem renderPrefixedSelfGrant?_infinity_grantKeywords_copyOnly_none (h : PrintOracleHooks)
    (ctx : PrintCtx) (ks : Array KeywordAbility) :
    renderPrefixedSelfGrant? h ctx "∞" (.grantKeywords ks true) = none := by
  have hflat : ContinuousModification.flatten (.grantKeywords ks true) = #[.grantKeywords ks true] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  rfl

theorem printStaticAbilityCore_infinity_setBasePT_regular (h : PrintOracleHooks) (ctx : PrintCtx)
    (p? t? : Option ValueExpr) :
    printStaticAbilityCore h ctx (infinityStatic (.setBasePT p? t?)) =
      renderContinuousRegularCore h ctx (some TriggeredAbility.condSourceHarnessed)
        StaticAbility.scopeSelf (.setBasePT p? t?) := by
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.setBasePT p? t?)).getD _ else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf, renderPrefixedSelfGrant?_infinity_setBasePT_none]
  rfl

/-- CR 702.186a–b: Canonical `ToOracle` rendering of `∞ — [Keyword]` for any single
keyword ability `kw` (inline evergreen keywords or parameterized keywords). -/
theorem renderPrefixedSelfGrant?_infinity_grantKeyword (h : PrintOracleHooks) (ctx : PrintCtx)
    (kw : KeywordAbility) :
    renderPrefixedSelfGrant? h ctx "∞" (.grantKeywords #[kw] false) =
      some s!"∞ — {if KeywordAbility.isInlineKeyword kw then
        capitalizeAscii (KeywordAbility.toOracleStr { capitalize := false } kw)
      else
        KeywordAbility.toOracleStr { capitalize := true } kw}" := by
  have hflat : ContinuousModification.flatten (.grantKeywords #[kw] false) =
      #[.grantKeywords #[kw] false] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  dsimp only
  rw [array_forIn_singleton_id]
  dsimp only [Id.run, List.nil_append]
  rw [keywordAbility_renderOracleLines_singleton]
  rw [array_singleton_isEmpty]
  change some (toString "∞" ++ toString " — " ++ toString _) = _
  rw [prefix_infinity_eq]

theorem printStaticAbilityCore_infinity_grantKeyword (h : PrintOracleHooks) (ctx : PrintCtx)
    (kw : KeywordAbility) :
    printStaticAbilityCore h ctx (infinityStatic (.grantKeywords #[kw] false)) =
      s!"∞ — {if KeywordAbility.isInlineKeyword kw then
        capitalizeAscii (KeywordAbility.toOracleStr { capitalize := false } kw)
      else
        KeywordAbility.toOracleStr { capitalize := true } kw}" := by
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.grantKeywords #[kw] false)).getD _ else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf, renderPrefixedSelfGrant?_infinity_grantKeyword]
  rfl

/-- CR 702.186a–b: Canonical `ToOracle` rendering of `∞ — [Activated ability]`. -/
theorem renderPrefixedSelfGrant?_infinity_grantActivated (h : PrintOracleHooks) (ctx : PrintCtx)
    (ab : ActivatedAbility) :
    renderPrefixedSelfGrant? h ctx "∞" (.grantActivated #[ab]) =
      some s!"∞ — {printActivatedAbilityCore h ctx ab}" := by
  have hflat : ContinuousModification.flatten (.grantActivated #[ab]) =
      #[.grantActivated #[ab]] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  dsimp only
  rw [array_forIn_singleton_id]
  dsimp only [Id.run]
  rw [array_forIn_singleton_id]
  dsimp only [Id.run, List.nil_append, bind, pure]
  rw [prefix_infinity_eq]
  rfl

theorem printStaticAbilityCore_infinity_grantActivated (h : PrintOracleHooks) (ctx : PrintCtx)
    (ab : ActivatedAbility) :
    printStaticAbilityCore h ctx (infinityStatic (.grantActivated #[ab])) =
      s!"∞ — {printActivatedAbilityCore h ctx ab}" := by
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.grantActivated #[ab])).getD _ else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf, renderPrefixedSelfGrant?_infinity_grantActivated]
  rfl

/-- CR 702.186a–b: Canonical `ToOracle` rendering of `∞ — [Triggered ability]`. -/
theorem renderPrefixedSelfGrant?_infinity_grantTriggered (h : PrintOracleHooks) (ctx : PrintCtx)
    (tr : TriggeredAbility) :
    renderPrefixedSelfGrant? h ctx "∞" (.grantTriggered #[tr]) =
      some s!"∞ — {printTriggeredAbilityCore h tr}" := by
  have hflat : ContinuousModification.flatten (.grantTriggered #[tr]) =
      #[.grantTriggered #[tr]] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  dsimp only
  rw [array_forIn_singleton_id]
  dsimp only [Id.run]
  rw [array_forIn_singleton_id]
  dsimp only [Id.run, List.nil_append, bind, pure]
  rw [prefix_infinity_eq]
  rfl

theorem printStaticAbilityCore_infinity_grantTriggered (h : PrintOracleHooks) (ctx : PrintCtx)
    (tr : TriggeredAbility) :
    printStaticAbilityCore h ctx (infinityStatic (.grantTriggered #[tr])) =
      s!"∞ — {printTriggeredAbilityCore h tr}" := by
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.grantTriggered #[tr])).getD _ else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf, renderPrefixedSelfGrant?_infinity_grantTriggered]
  rfl

/-- CR 702.186a–b: Canonical `ToOracle` rendering of `∞ — [Static ability]` for any
single static ability `sa`. -/
theorem renderPrefixedSelfGrant?_infinity_grantStatic (h : PrintOracleHooks) (ctx : PrintCtx)
    (sa : StaticAbility) :
    renderPrefixedSelfGrant? h ctx "∞" (.grantStatic #[sa]) =
      some s!"∞ — {h.printStaticAbility ctx sa}" := by
  have hflat : ContinuousModification.flatten (.grantStatic #[sa]) =
      #[.grantStatic #[sa]] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  dsimp only
  rw [array_forIn_singleton_id]
  dsimp only [Id.run]
  rw [array_forIn_singleton_id]
  dsimp only [Id.run, List.nil_append, bind, pure]
  rw [prefix_infinity_eq]
  rfl

theorem printStaticAbilityCore_infinity_grantStatic (h : PrintOracleHooks) (ctx : PrintCtx)
    (sa : StaticAbility) :
    printStaticAbilityCore h ctx (infinityStatic (.grantStatic #[sa])) =
      s!"∞ — {h.printStaticAbility ctx sa}" := by
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.grantStatic #[sa])).getD _ else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf, renderPrefixedSelfGrant?_infinity_grantStatic]
  rfl

/-- CR 702.186a–b: Canonical `ToOracle` rendering of paired unconditional keyword-granting
static abilities under a single `∞ — ` line. -/
theorem printStaticAbilityCore_infinity_grantStatic_pairedKw (h : PrintOracleHooks) (ctx : PrintCtx)
    (sc1 sc2 : ObjectFilter) (ks1 ks2 : Array KeywordAbility) :
    let sa1 : StaticAbility := .continuous none sc1 (.grantKeywords ks1 false)
    let sa2 : StaticAbility := .continuous none sc2 (.grantKeywords ks2 false)
    let s1 := h.printStaticAbility ctx sa1
    let s2 := h.printStaticAbility ctx sa2
    let s1NoDot := if s1.endsWith "." then (s1.dropEnd 1).copy else s1
    printStaticAbilityCore h ctx (infinityStatic (.grantStatic #[sa1, sa2])) =
      s!"∞ — {s1NoDot} and {lowerFirstAscii s2}" := by
  intro sa1 sa2 s1 s2 s1NoDot
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.grantStatic #[sa1, sa2])).getD _ else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf]
  have hflat : ContinuousModification.flatten (.grantStatic #[sa1, sa2]) =
      #[.grantStatic #[sa1, sa2]] := by
    rw [ContinuousModification.flatten.eq_def]
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_singleton_isEmpty, array_singleton_all]
  change (some (toString "∞" ++ toString " — " ++ toString s1NoDot ++ toString " and " ++
      toString (lowerFirstAscii s2))).getD
      (renderContinuousRegularCore h ctx (some TriggeredAbility.condSourceHarnessed)
        StaticAbility.scopeSelf (.grantStatic #[sa1, sa2])) = _
  change toString "∞" ++ toString " — " ++ toString s1NoDot ++ toString " and " ++
      toString (lowerFirstAscii s2) = _
  rw [prefix_infinity_eq]

/-- CR 702.186a–b: Canonical `ToOracle` rendering of the compound activated-plus-triggered
mana-rider form (`∞ — <activated> When that mana is spent ...`). -/
theorem printStaticAbilityCore_infinity_grantActivated_whenManaSpent (h : PrintOracleHooks)
    (ctx : PrintCtx) (ab : ActivatedAbility) (tr : TriggeredAbility)
    (hstarts : (printTriggeredAbilityCore h tr).startsWith "When that mana is spent " = true) :
    printStaticAbilityCore h ctx
        (infinityStatic (.all #[.grantActivated #[ab], .grantTriggered #[tr]])) =
      s!"∞ — {printActivatedAbilityCore h ctx ab} {printTriggeredAbilityCore h tr}" := by
  unfold printStaticAbilityCore renderContinuousCore infinityStatic
  change (if StaticAbility.isScopeSelf StaticAbility.scopeSelf = true then
      (renderPrefixedSelfGrant? h ctx "∞" (.all #[.grantActivated #[ab], .grantTriggered #[tr]])).getD _
    else _) = _
  rw [StaticAbility.isScopeSelf_scopeSelf]
  have hf1 : ContinuousModification.flatten (.grantActivated #[ab]) = #[.grantActivated #[ab]] := by
    rw [ContinuousModification.flatten.eq_def]
  have hf2 : ContinuousModification.flatten (.grantTriggered #[tr]) = #[.grantTriggered #[tr]] := by
    rw [ContinuousModification.flatten.eq_def]
  have hflat : ContinuousModification.flatten (.all #[.grantActivated #[ab], .grantTriggered #[tr]]) =
      #[.grantActivated #[ab], .grantTriggered #[tr]] := by
    rw [ContinuousModification.flatten.eq_def]
    dsimp only
    rw [← Array.foldl_toList]
    have htl : (#[ContinuousModification.grantActivated #[ab], ContinuousModification.grantTriggered #[tr]]).attach.toList =
        [⟨.grantActivated #[ab], by simp⟩, ⟨.grantTriggered #[tr], by simp⟩] := rfl
    rw [htl]
    simp only [List.foldl_cons, List.foldl_nil, hf1, hf2]
    rfl
  unfold renderPrefixedSelfGrant?
  rw [hflat]
  dsimp only
  rw [array_pair_isEmpty, array_pair_all]
  change (match (if (printTriggeredAbilityCore h tr).startsWith "When that mana is spent " = true then
      some (toString "∞" ++ toString " — " ++ toString (printActivatedAbilityCore h ctx ab) ++
        toString " " ++ toString (printTriggeredAbilityCore h tr))
    else _) with | some s => some s | none => _).getD _ = _
  rw [hstarts]
  change toString "∞" ++ toString " — " ++ toString (printActivatedAbilityCore h ctx ab) ++
      toString " " ++ toString (printTriggeredAbilityCore h tr) = _
  rw [prefix_infinity_eq]

/-! ### 2. End-to-End CR 701.64a → CR 702.186b Harnessing Transitions -/

namespace Game

private theorem recordEventFlags_zoneIds? (ix : StateIndex) (e : GameEvent) (zk : ZoneKind) :
    (ix.recordEventFlags e).zoneIds? zk = ix.zoneIds? zk := by
  unfold StateIndex.recordEventFlags
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl

private theorem recordEvent_zoneIds? (ix : StateIndex) (e : GameEvent) (evIdx : Nat)
    (zk : ZoneKind) :
    (ix.recordEvent e evIdx).zoneIds? zk = ix.zoneIds? zk := by
  unfold StateIndex.recordEvent
  dsimp only
  have hf := recordEventFlags_zoneIds? ix e zk
  have h1 : ∀ (ix1 : StateIndex), ix1.zoneIds? zk = ix.zoneIds? zk →
      (if evIdx == 0 then
        { ix1 with
          turnRanges := (Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)
          turnsMonotonic := true, maxRecordedTurn := e.turn, indexedEventsSize := 1 }
      else if ix1.turnsMonotonic && e.turn >= ix1.maxRecordedTurn then
        if e.turn == ix1.maxRecordedTurn then
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                let (lo, _) := ix1.turnRanges[e.turn]
                ix1.turnRanges.set e.turn (lo, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            indexedEventsSize := evIdx + 1 }
        else
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                ix1.turnRanges.set e.turn (evIdx, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            maxRecordedTurn := e.turn, indexedEventsSize := evIdx + 1 }
      else
        { ix1 with turnsMonotonic := false, indexedEventsSize := evIdx + 1 }).zoneIds? zk =
      ix.zoneIds? zk := by
    intro ix1 hix1
    split
    · cases zk <;> exact hix1
    · split
      · split <;> (cases zk <;> exact hix1)
      · cases zk <;> exact hix1
  apply h1
  split
  · split <;> (cases zk <;> exact hf)
  · exact hf

private theorem rebuildEventsLoop_zoneIds? (cur : StateIndex) (evs : Array GameEvent)
    (i : Nat) (zk : ZoneKind) :
    (StateIndex.rebuildEventsLoop cur evs i).zoneIds? zk = cur.zoneIds? zk := by
  unfold StateIndex.rebuildEventsLoop
  split
  · have hstep := recordEvent_zoneIds? cur evs[i] i zk
    have ih := rebuildEventsLoop_zoneIds? (cur.recordEvent evs[i] i) evs (i + 1) zk
    exact ih.trans hstep
  · rfl
termination_by evs.size - i

private theorem rebuildEvents_zoneIds? (ix : StateIndex) (evs : Array GameEvent) (zk : ZoneKind) :
    (ix.rebuildEvents evs).zoneIds? zk = ix.zoneIds? zk := by
  unfold StateIndex.rebuildEvents
  have h := rebuildEventsLoop_zoneIds? ix.clearEventCaches evs 0 zk
  cases zk <;> exact h

private theorem pushEvent_objCount_and_zoneIds? (g : Game) (e : GameEvent) (zk : ZoneKind) :
    (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
    (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
    (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow ∧
    (g.pushEvent e).stateIndex.zoneIds? zk = g.stateIndex.zoneIds? zk := by
  unfold pushEvent
  dsimp only
  split
  · have h1 := StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    exact ⟨h1.1, h1.2.1, h1.2.2, recordEvent_zoneIds? g.stateIndex e g.events.size zk⟩
  · have h1 := StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
    exact ⟨h1.1, h1.2.1, h1.2.2, rebuildEvents_zoneIds? g.stateIndex (g.events.push e) zk⟩

private theorem list_filterMap_map_eq {α β γ : Type} (l : List α) (f1 : α → Option β)
    (f2 : α → Option γ) (swap : β → γ)
    (heq : ∀ a ∈ l, f2 a = (f1 a).map swap) :
    l.filterMap f2 = (l.filterMap f1).map swap := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons]
    have ha := heq a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => heq x (List.mem_cons_of_mem _ hx))
    rw [ha]
    cases f1 a <;> simp [hrest]

private theorem list_filter_map_eq {α : Type} (l : List α) (swap : α → α) (p : α → Bool)
    (hp : ∀ x ∈ l, p (swap x) = p x) :
    (l.map swap).filter p = (l.filter p).map swap := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.filter_cons]
    have hx := hp x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    rw [hx]
    cases p x <;> simp [hrest]

private theorem array_filterMap_map_eq {α β γ : Type} (xs : Array α) (f1 : α → Option β)
    (f2 : α → Option γ) (swap : β → γ)
    (heq : ∀ a ∈ xs, f2 a = (f1 a).map swap) :
    xs.filterMap f2 = (xs.filterMap f1).map swap := by
  apply Array.toList_inj.mp
  rw [Array.toList_filterMap, Array.toList_map, Array.toList_filterMap]
  exact list_filterMap_map_eq xs.toList f1 f2 swap (fun a ha => heq a (Array.mem_def.mpr ha))

private theorem array_filter_map_eq {α : Type} (xs : Array α) (swap : α → α) (p : α → Bool)
    (hp : ∀ x ∈ xs, p (swap x) = p x) :
    (xs.map swap).filter p = (xs.filter p).map swap := by
  apply Array.toList_inj.mp
  rw [Array.toList_filter, Array.toList_map, Array.toList_map, Array.toList_filter]
  exact list_filter_map_eq xs.toList swap p (fun x hx => hp x (Array.mem_def.mpr hx))

private theorem objectId_beq_refl (id : ObjectId) : (id == id) = true := by
  cases id; simp [BEq.beq, instBEqObjectId.beq]

private theorem objectId_beq_false_of_ne {a b : ObjectId} (h : a ≠ b) : (a == b) = false := by
  cases a with | mk x =>
  cases b with | mk y =>
  have hxy : x ≠ y := fun hEq => h (congrArg ObjectId.mk hEq)
  simp [BEq.beq, instBEqObjectId.beq, hxy]

private theorem isNonCastNonZoneEvent_preserves_stackSpellIdOf (evs : Array GameEvent)
    (e : GameEvent) (id : ObjectId)
    (he : (∃ eo d v, e.change = .rules (.permanent (.designation eo d v))) ∨
          (∃ msg, e.change = .engine (.logMsg msg))) :
    GameEvent.stackSpellIdOf (evs.push e) id = GameEvent.stackSpellIdOf evs id := by
  unfold GameEvent.stackSpellIdOf
  rw [← Array.foldr_toList, Array.toList_push, List.foldr_append, ← Array.foldr_toList]
  rcases he with ⟨eo, d, v, hch⟩ | ⟨msg, hch⟩ <;> simp [hch]

private theorem isNonCastNonZoneEvent_preserves_rootCopiedSpellId (evs : Array GameEvent)
    (e : GameEvent) (id : ObjectId)
    (he : (∃ eo d v, e.change = .rules (.permanent (.designation eo d v))) ∨
          (∃ msg, e.change = .engine (.logMsg msg))) :
    GameEvent.rootCopiedSpellId (evs.push e) id = GameEvent.rootCopiedSpellId evs id := by
  unfold GameEvent.rootCopiedSpellId
  rw [isNonCastNonZoneEvent_preserves_stackSpellIdOf evs e id he]
  rw [← Array.foldr_toList, Array.toList_push, List.foldr_append, ← Array.foldr_toList]
  rcases he with ⟨eo, d, v, hch⟩ | ⟨msg, hch⟩ <;> simp [hch]

private theorem array_any_push {α : Type} (xs : Array α) (x : α) (p : α → Bool) :
    (xs.push x).any p = (xs.any p || p x) := by
  simp

private theorem isNonCastNonZoneEvent_preserves_isUncastStackCopy (evs : Array GameEvent)
    (e : GameEvent) (id : ObjectId)
    (he : (∃ eo d v, e.change = .rules (.permanent (.designation eo d v))) ∨
          (∃ msg, e.change = .engine (.logMsg msg))) :
    GameEvent.isUncastStackCopy (evs.push e) id = GameEvent.isUncastStackCopy evs id := by
  unfold GameEvent.isUncastStackCopy
  rw [isNonCastNonZoneEvent_preserves_stackSpellIdOf evs e id he]
  dsimp only
  rw [array_any_push, array_any_push]
  rcases he with ⟨eo, d, v, hch⟩ | ⟨msg, hch⟩ <;> simp [hch]

private theorem isNonCastNonZoneEvent_preserves_castQueries (evs : Array GameEvent)
    (e : GameEvent) (id : ObjectId)
    (he : (∃ eo d v, e.change = .rules (.permanent (.designation eo d v))) ∨
          (∃ msg, e.change = .engine (.logMsg msg))) :
    GameEvent.castForBlitz (evs.push e) id = GameEvent.castForBlitz evs id ∧
    GameEvent.castForDash (evs.push e) id = GameEvent.castForDash evs id ∧
    GameEvent.castForEvoke (evs.push e) id = GameEvent.castForEvoke evs id := by
  have hsid := isNonCastNonZoneEvent_preserves_stackSpellIdOf evs e id he
  have hroot := isNonCastNonZoneEvent_preserves_rootCopiedSpellId evs e id he
  have huncast := isNonCastNonZoneEvent_preserves_isUncastStackCopy evs e id he
  refine ⟨?_, ?_, ?_⟩
  · unfold GameEvent.castForBlitz
    rw [huncast, hsid]
    split
    · rfl
    · rw [array_any_push]
      rcases he with ⟨eo, d, v, hch⟩ | ⟨msg, hch⟩ <;> simp [hch]
  · unfold GameEvent.castForDash
    rw [huncast, hsid]
    split
    · rfl
    · rw [array_any_push]
      rcases he with ⟨eo, d, v, hch⟩ | ⟨msg, hch⟩ <;> simp [hch]
  · unfold GameEvent.castForEvoke
    rw [hsid, hroot, array_any_push]
    rcases he with ⟨eo, d, v, hch⟩ | ⟨msg, hch⟩ <;> simp [hch]

/-- CR 701.64a–b: Full environment-preservation and battlefield-update lemma for
executing `PermanentOp.setDesignation objs .harnessed true` on a single unharnessed
phased-in battlefield permanent `o` at slot `i` in an open event batch. -/
theorem execPermanent_harness_singleton_state (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbfOn : o.isOnBattlefield = true)
    (hunhar : o.status.harnessed = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    g'.activeEffects = g.activeEffects ∧
    g'.players = g.players ∧
    g'.zoneObjects .command = g.zoneObjects .command ∧
    g'.battlefield = #[o'] ∧
    GameEvent.castForBlitz g'.events o'.id = GameEvent.castForBlitz g.events o.id ∧
    GameEvent.castForDash g'.events o'.id = GameEvent.castForDash g.events o.id ∧
    GameEvent.castForEvoke g'.events o'.id = GameEvent.castForEvoke g.events o.id ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' = o') := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
    simp [Array.filter, hbfOn]
  let cause := interpCause g ctx
  let snap := g.snapshot o
  have hsnapId : snap.id = some o.id := rfl
  let ev0 : GameEvent := GameEvent.designation g.turnNumber snap .harnessed true (cause := cause)
  let rc := g.resolveCauseInBatch bc? cause
  let e' : GameEvent := .rules g.turnNumber (.permanent (.designation snap .harnessed true)) rc.1 (some batchId)
  let evIdx := g.events.size
  let gPush := g.pushEvent e'
  let gMeta : Game :=
    { gPush with
      nextBatchId := max gPush.nextBatchId (batchId.raw + 1)
      currentBatch := gPush.currentBatch.map (fun (bid, _) => (bid, rc.2.2)) }
  let gApplied := gMeta.applyChange (.rules (.permanent (.designation snap .harnessed true))) (some evIdx)
  let g1 : Game :=
    match rc.2.1 with
    | some actualId => { gApplied with nextEffectId := max gApplied.nextEffectId (actualId.raw + 1) }
    | none => gApplied
  let logMsgStr : String := s!"{g1.name o} is harnessed"
  let logEv : GameEvent := GameEvent.engine g1.turnNumber (.logMsg logMsgStr)
  let g2 : Game := g1.logMsg logMsgStr
  have hrec : g.record ev0 = g1 := by
    unfold record applyEvent
    dsimp only [ev0, GameEvent.designation]
    rw [hbatch]
    unfold applySingleRulesEventInBatch
    simp only [hbatch, Option.map_some, Option.join_some]
    rfl
  have hexecG : (g.execPermanent ctx (.setDesignation objs .harnessed true)).1 = g2 := by
    rw [execPermanent_setDesignation_harnessed]
    dsimp only
    rw [hres, hfilt]
    have hfold : ((#[o]).foldl (fun g o =>
        if true == o.status.harnessed then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed true (cause := cause))
          if true then g.logMsg s!"{g.name o} is harnessed" else g) g) = g2 := by
      rw [← Array.foldl_toList]
      change ([o]).foldl _ g = g2
      simp only [List.foldl_cons, List.foldl_nil, hunhar, beq_false, ↓reduceIte]
      change (g.record ev0).logMsg s!"{(g.record ev0).name o} is harnessed" = g2
      rw [hrec]
    exact hfold
  have hpush1 := fun zk => pushEvent_objCount_and_zoneIds? g e' zk
  have hidxMeta : gMeta.findObjectIdx? o.id = some i := by
    have h1 : gMeta.findObjectIdx? o.id = gPush.findObjectIdx? o.id :=
      findObjectIdx?_eq_of_sameObjIds (g1 := gMeta) (g2 := gPush) rfl (fun _ _ => rfl) rfl rfl rfl o.id
    have h2 : gPush.findObjectIdx? o.id = g.findObjectIdx? o.id :=
      findObjectIdx?_eq_of_sameObjIds (g1 := gPush) (g2 := g) rfl (fun _ _ => rfl)
        (hpush1 .battlefield).1 (hpush1 .battlefield).2.1 (hpush1 .battlefield).2.2.1 o.id
    rw [h1, h2, hidx]
  have hidxMetaEv : findEventObjectIdx? gMeta snap.id = some i := by
    unfold findEventObjectIdx?; rw [hsnapId]; exact hidxMeta
  have hdesig : gApplied = gMeta.applyPermanentDesignationEvent snap .harnessed true (some evIdx) :=
    applyChange_permanent_designation_harnessed gMeta snap true (some evIdx)
  let o' : GameObject := { o with status := { o.status with harnessed := true } }
  have hAppliedEq : gApplied = gMeta.setObjectAt i o' hi
      (by change (g.objects[i]'hi).id = o'.id; rw [hslot])
      (by change (g.objects[i]'hi).zone = o'.zone; rw [hslot]) := by
    rw [hdesig, applyPermanentDesignationEvent_harnessed]
    split
    · rename_i i' hi'
      rw [hidxMetaEv] at hi'
      injection hi' with hiEq
      subst hiEq
      have hoEq : gMeta.objects[i]'hi = o := hslot
      change gMeta.setObjectAt i
          { gMeta.objects[i]'hi with status := { (gMeta.objects[i]'hi).status with harnessed := true } }
          hi rfl rfl = _
      congr 1
      simp only [hoEq, o']
    · rename_i hnone
      rw [hidxMetaEv] at hnone
      cases hnone
  -- Track preserved fields from `g` → `gApplied` → `g1` → `g2`.
  have h1Eff : g1.activeEffects = g.activeEffects := by
    have hA : gApplied.activeEffects = g.activeEffects := by rw [hAppliedEq]; rfl
    dsimp only [g1]; cases rc.2.1 <;> exact hA
  have h2Eff : g2.activeEffects = g.activeEffects := by
    have hL : g2.activeEffects = g1.activeEffects := by
      dsimp only [g2]; unfold logMsg change applyEngineEvent applyChange; rfl
    exact hL.trans h1Eff
  have h1Pl : g1.players = g.players := by
    have hA : gApplied.players = g.players := by rw [hAppliedEq]; rfl
    dsimp only [g1]; cases rc.2.1 <;> exact hA
  have h2Pl : g2.players = g.players := by
    have hL : g2.players = g1.players := by
      dsimp only [g2]; unfold logMsg change applyEngineEvent applyChange; rfl
    exact hL.trans h1Pl
  have h1Obj : g1.objects = g.objects.set i o' hi := by
    have hA : gApplied.objects = g.objects.set i o' hi := by rw [hAppliedEq]; rfl
    dsimp only [g1]; cases rc.2.1 <;> exact hA
  have h2Obj : g2.objects = g.objects.set i o' hi := by
    have hL : g2.objects = g1.objects := by
      dsimp only [g2]; unfold logMsg change applyEngineEvent
      exact applyChange_logMsg_objects (g1.pushEvent logEv) logMsgStr (some g1.events.size)
    exact hL.trans h1Obj
  have h2Sz : g2.objects.size = g.objects.size := by rw [h2Obj, Array.size_set]
  have h1Ev : g1.events = g.events.push e' := by
    have hA : gApplied.events = g.events.push e' := by rw [hAppliedEq]; rfl
    dsimp only [g1]; cases rc.2.1 <;> exact hA
  have h2Ev : g2.events = (g.events.push e').push logEv := by
    have hL : g2.events = g1.events.push logEv := by
      dsimp only [g2]; unfold logMsg change applyEngineEvent applyChange; rfl
    rw [hL, h1Ev]
  have h1Ix : ∀ zk,
      g1.stateIndex.objCount = g.stateIndex.objCount ∧
      g1.stateIndex.objSlots = g.stateIndex.objSlots ∧
      g1.stateIndex.objOverflow = g.stateIndex.objOverflow ∧
      g1.stateIndex.zoneIds? zk = g.stateIndex.zoneIds? zk := by
    intro zk
    have hA : gApplied.stateIndex = gPush.stateIndex := by rw [hAppliedEq]; rfl
    have h1s : g1.stateIndex = gApplied.stateIndex := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1s, hA]
    exact hpush1 zk
  have h2Ix : ∀ zk,
      g2.stateIndex.objCount = g.stateIndex.objCount ∧
      g2.stateIndex.objSlots = g.stateIndex.objSlots ∧
      g2.stateIndex.objOverflow = g.stateIndex.objOverflow ∧
      g2.stateIndex.zoneIds? zk = g.stateIndex.zoneIds? zk := by
    intro zk
    have hL : g2.stateIndex = (g1.pushEvent logEv).stateIndex := by
      dsimp only [g2]; unfold logMsg change applyEngineEvent applyChange; rfl
    rw [hL]
    have hp2 := pushEvent_objCount_and_zoneIds? g1 logEv zk
    have h1z := h1Ix zk
    exact ⟨hp2.1.trans h1z.1, hp2.2.1.trans h1z.2.1, hp2.2.2.1.trans h1z.2.2.1, hp2.2.2.2.trans h1z.2.2.2⟩
  -- `g2.objects = g.objects.map swap`, where `swap x = if x.id == o.id then o' else x`.
  let swap : GameObject → GameObject := fun x => if x.id == o.id then o' else x
  have hObjMap : g2.objects = g.objects.map swap := by
    apply Array.ext
    · rw [h2Sz, Array.size_map]
    · intro k hk2 hkMap
      have hk : k < g.objects.size := by rw [← h2Sz]; exact hk2
      rw [Array.getElem_map]
      simp only [h2Obj, Array.getElem_set, swap]
      by_cases hki : i = k
      · subst hki
        simp only [↓reduceIte, hslot, objectId_beq_refl]
      · have hneId : (g.objects[k]'hk).id ≠ o.id := by
          intro hEq
          have hki' : k = i := huniq k i hk hi (hEq.trans (congrArg GameObject.id hslot).symm)
          exact hki hki'.symm
        simp only [hki, ↓reduceIte, objectId_beq_false_of_ne hneId, Bool.false_eq_true]
  have hSwapPres : ∀ x ∈ g.objects,
      (swap x).zone = x.zone ∧ (swap x).status.phasedOut = x.status.phasedOut := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
    dsimp only [swap]
    by_cases hki : k = i
    · subst hki
      rw [hslot, objectId_beq_refl]
      exact ⟨rfl, rfl⟩
    · have hneId : (g.objects[k]'hk).id ≠ o.id := by
        intro hEq
        have := huniq k i hk hi (hEq.trans (congrArg GameObject.id hslot).symm)
        exact hki this
      rw [objectId_beq_false_of_ne hneId]
      exact ⟨rfl, rfl⟩
  have hFindIdxEq : ∀ id : ObjectId, g2.findObjectIdx? id = g.findObjectIdx? id := by
    intro id
    refine findObjectIdx?_eq_of_sameObjIds (g1 := g2) (g2 := g) h2Sz ?_
      (h2Ix .battlefield).1 (h2Ix .battlefield).2.1 (h2Ix .battlefield).2.2.1 id
    intro k hk
    have hk' : k < g.objects.size := by rw [← h2Sz]; exact hk
    simp only [h2Obj, Array.getElem_set]
    split
    · rename_i heq; subst heq; exact (congrArg GameObject.id hslot).symm
    · rfl
  have hFindObjMap : ∀ id : ObjectId, g2.findObject? id = (g.findObject? id).map swap := by
    intro id
    unfold findObject?
    rw [hFindIdxEq id]
    cases h : g.findObjectIdx? id with
    | none => rfl
    | some idx =>
      simp only [hObjMap, Array.getElem?_map]
  have hFindObjMem : ∀ id x, g.findObject? id = some x → x ∈ g.objects := by
    intro id x hx
    unfold findObject? at hx
    cases h : g.findObjectIdx? id with
    | none => rw [h] at hx; cases hx
    | some idx =>
      rw [h] at hx
      exact Array.mem_of_getElem? hx
  have hZoneObjMap : ∀ zk : ZoneKind, g2.zoneObjects zk = (g.zoneObjects zk).map swap := by
    intro zk
    unfold zoneObjects
    dsimp only
    rw [(h2Ix zk).1, h2Sz, (h2Ix zk).2.2.2]
    split
    · cases hids : g.stateIndex.zoneIds? zk with
      | none =>
        dsimp only
        rw [hObjMap]
        simpa [Array.size_map] using array_filter_map_eq g.objects swap (·.zone.kind == zk)
          (fun x hx => by rw [(hSwapPres x hx).1])
      | some ids =>
        dsimp only
        refine array_filterMap_map_eq ids _ _ swap (fun id _ => ?_)
        rw [hFindObjMap id]
        cases hf : g.findObject? id with
        | none => rfl
        | some x =>
          simp only [Option.map_some]
          rw [(hSwapPres x (hFindObjMem id x hf)).1]
          cases x.zone.kind == zk <;> rfl
    · rw [hObjMap]
      simpa [Array.size_map] using array_filter_map_eq g.objects swap (·.zone.kind == zk)
        (fun x hx => by rw [(hSwapPres x hx).1])
  have hZoneMem : ∀ (zk : ZoneKind) x, x ∈ g.zoneObjects zk → x ∈ g.objects ∧ x.zone.kind = zk := by
    have hzkBeq : ∀ {a b : ZoneKind}, (a == b) = true → a = b := by
      intro a b h; cases a <;> cases b <;> first | rfl | cases h
    intro zk x hx
    unfold zoneObjects at hx
    dsimp only at hx
    split at hx
    · cases hids : g.stateIndex.zoneIds? zk with
      | none =>
        rw [hids] at hx
        have hmem := Array.mem_filter.mp hx
        exact ⟨hmem.1, hzkBeq hmem.2⟩
      | some ids =>
        rw [hids] at hx
        have hmemL : x ∈ ids.toList.filterMap (fun id =>
            match g.findObject? id with
            | some o => if o.zone.kind == zk then some o else none
            | none => none) := by
          rw [← Array.toList_filterMap]
          exact Array.mem_toList_iff.mpr hx
        obtain ⟨id, _, hmap⟩ := List.mem_filterMap.mp hmemL
        cases hf : g.findObject? id with
        | none => rw [hf] at hmap; cases hmap
        | some y =>
          rw [hf] at hmap
          dsimp only at hmap
          cases hy : (y.zone.kind == zk) with
          | false => rw [hy] at hmap; cases hmap
          | true =>
            rw [hy] at hmap
            simp only [↓reduceIte, Option.some.injEq] at hmap
            subst hmap
            exact ⟨hFindObjMem id y hf, hzkBeq hy⟩
    · have hmem := Array.mem_filter.mp hx
      exact ⟨hmem.1, hzkBeq hmem.2⟩
  have hCmdEq : g2.zoneObjects .command = g.zoneObjects .command := by
    rw [hZoneObjMap .command]
    apply Array.ext
    · exact Array.size_map
    · intro k hk1 hk2
      rw [Array.getElem_map]
      have hmem : (g.zoneObjects .command)[k]'hk2 ∈ g.zoneObjects .command := Array.getElem_mem hk2
      have hinfo := hZoneMem .command _ hmem
      have hoBf : o.zone = .battlefield := by
        unfold GameObject.isOnBattlefield at hbfOn
        cases hz : o.zone <;> simp [hz, BEq.beq, instBEqZone.beq] at hbfOn ⊢
      have hneObj : (g.zoneObjects .command)[k]'hk2 ≠ o := by
        intro hEq
        have hzk := hinfo.2
        rw [hEq, hoBf] at hzk
        cases hzk
      obtain ⟨j, hj, hjEq⟩ := Array.mem_iff_getElem.mp hinfo.1
      have hji : j ≠ i := by
        intro hEq; subst hEq; rw [hslot] at hjEq; exact hneObj hjEq.symm
      have hneId : ((g.zoneObjects .command)[k]'hk2).id ≠ o.id := by
        rw [← hjEq]
        intro hIdEq
        exact hji (huniq j i hj hi (hIdEq.trans (congrArg GameObject.id hslot).symm))
      dsimp only [swap]
      rw [objectId_beq_false_of_ne hneId]
      rfl
  have hBfEq : g2.battlefield = #[o'] := by
    unfold battlefield
    rw [hZoneObjMap .battlefield]
    rw [array_filter_map_eq (g.zoneObjects .battlefield) swap (!·.status.phasedOut)
      (fun x hx => by rw [(hSwapPres x (hZoneMem .battlefield x hx).1).2])]
    change g.battlefield.map swap = #[o']
    rw [hbf]
    simp [swap, objectId_beq_refl]
  -- Cast-history queries are unchanged by pushing the designation and logMsg events.
  have hq1 := isNonCastNonZoneEvent_preserves_castQueries g.events e' o.id
    (Or.inl ⟨snap, .harnessed, true, rfl⟩)
  have hq2 := isNonCastNonZoneEvent_preserves_castQueries (g.events.push e') logEv o.id
    (Or.inr ⟨logMsgStr, rfl⟩)
  -- Assemble all post-state guarantees.
  dsimp only
  rw [hexecG]
  refine ⟨h2Eff, h2Pl, hCmdEq, hBfEq, ?_, ?_, ?_, h2Sz, ?_⟩
  · change GameEvent.castForBlitz g2.events o.id = _
    rw [h2Ev, hq2.1, hq1.1]
  · change GameEvent.castForDash g2.events o.id = _
    rw [h2Ev, hq2.2.1, hq1.2.1]
  · change GameEvent.castForEvoke g2.events o.id = _
    rw [h2Ev, hq2.2.2, hq1.2.2]
  · refine ⟨h2Sz ▸ hi, ?_⟩
    simp only [h2Obj, Array.getElem_set_self]
    rfl

/-- CR 701.64a–b / CR 702.186a–b / CR 613.1f: End-to-end harnessing transition for an
Infinity permanent granting a keyword ability (`∞ — [Keyword]`).
1. **Before harnessing (`g`, `o`)**: `o.status.harnessed = false`, `g.currentKeywords o`
   contains only `o`'s printed keywords (no `∞` keyword; if `o.printed.keywords = #[]`,
   `g.hasSimpleKeyword o sk = false`).
2. **After `execPermanent ctx (.setDesignation objs .harnessed true)` (`g'`, `o'`)**:
   `o'` is harnessed (`o'.status.harnessed = true`), `g'.hasSimpleKeyword o' sk = true`,
   `.simple sk ∈ g'.currentKeywords o'`, and `.simple sk ∈ (g'.evalLayer6 o').kw`.
3. **Strict idempotence (CR 701.64a)**: harnessing `o'` a second time returns `(g', none, #[])`
   with zero further events and leaves the granted keyword unchanged. -/
theorem execPermanent_harness_activates_infinity_keyword (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat) (sk : SimpleKeyword)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantKeywords #[.simple sk] false)])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    -- Before harnessing: `∞` keyword is inactive.
    g.currentKeywords o = resolveProtectionKeywords o o.printed.keywords false ∧
    (o.printed.keywords = #[] → g.hasSimpleKeyword o sk = false) ∧
    -- After harnessing: `o'` is harnessed and has `sk` through Layer 6.
    g'.battlefield = #[o'] ∧
    g'.hasSimpleKeyword o' sk = true ∧
    KeywordAbility.simple sk ∈ g'.currentKeywords o' ∧
    KeywordAbility.hasSimple (g'.evalLayer6 o').kw sk = true ∧
    -- Second harness is a strict CR 701.64a no-op.
    (∀ (ctx' : InterpCtx) (objs' : ObjectExpr),
      resolveLiveObjects g' (interpEnv g' ctx') objs' = #[o'] →
      g'.execPermanent ctx' (.setDesignation objs' .harnessed true) = (g', none, #[])) := by
  have hpre := evalLayer6_singleton_infinity_unharnessed g o (.grantKeywords #[.simple sk] false)
    hlki hbfOn hfd hunhar hnotRoom hostat
    (staticIsBasicLandSet_infinity_grantKeywords 3 #[.simple sk] false)
    (staticTransitivelyGrants_infinity_grantKeywords staticHasCantHaveKeywords 3 #[.simple sk] false)
    hcnts hsus hblitz hdash hbf hcmd hgy heff
  have hst := execPermanent_harness_singleton_state g ctx objs o i batchId bc?
    hbatch hres hbfOn hunhar hidx hslot huniq hbf
  dsimp only at hst ⊢
  rcases hst with ⟨heff', hpl', hcmd', hbf', hblitz', hdash', _, _, hi', hslot'⟩
  let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
  let o' : GameObject := { o with status := { o.status with harnessed := true } }
  have hpost := evalLayer6_singleton_infinity_harnessed_keyword g' o' sk
    hlki hbfOn hfd rfl hnotRoom hostat hcnts hsus
    (hblitz'.trans hblitz) (hdash'.trans hdash) hbf'
    (hcmd'.trans hcmd) (by rw [hpl']; exact hgy) (heff'.trans heff)
  refine ⟨hpre.1, ?_, hbf', hpost.1, hpost.2.1, hpost.2.2.2, ?_⟩
  · intro hkw0
    have hres0 : resolveProtectionKeywords o #[] false = #[] := rfl
    unfold hasSimpleKeyword
    rw [hpre.1, hkw0, hres0]
    simp [KeywordAbility.hasSimple]
  · intro ctx' objs' hres'
    exact execPermanent_harness_already_harnessed g' ctx' objs' o' hres' rfl

/-- CR 701.64a–b / CR 702.186a–b: Canonical `"Harness [this permanent]"` specialization
(`ObjectExpr.this`) of `execPermanent_harness_activates_infinity_keyword`. -/
theorem execPermanent_harness_this_activates_infinity_keyword (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject) (i : Nat) (sk : SimpleKeyword)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hsrc : ctx.sourceId = some sid)
    (hlkiTr : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantKeywords #[.simple sk] false)])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation .this .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    g.currentKeywords o = resolveProtectionKeywords o o.printed.keywords false ∧
    (o.printed.keywords = #[] → g.hasSimpleKeyword o sk = false) ∧
    g'.battlefield = #[o'] ∧
    g'.hasSimpleKeyword o' sk = true ∧
    KeywordAbility.simple sk ∈ g'.currentKeywords o' ∧
    KeywordAbility.hasSimple (g'.evalLayer6 o').kw sk = true ∧
    (∀ (ctx' : InterpCtx) (objs' : ObjectExpr),
      resolveLiveObjects g' (interpEnv g' ctx') objs' = #[o'] →
      g'.execPermanent ctx' (.setDesignation objs' .harnessed true) = (g', none, #[])) :=
  execPermanent_harness_activates_infinity_keyword g ctx .this o i sk batchId bc? hbatch
    (resolveLiveObjects_this_live_harness g ctx sid o hsrc hlkiTr hlive)
    hlki hbfOn hfd hunhar hnotRoom hostat hcnts hsus hblitz hdash hidx hslot huniq hbf hcmd hgy heff

/-- CR 701.64a–b / CR 702.186a–b / CR 613.1f: End-to-end harnessing transition for an
Infinity permanent granting a triggered ability (`∞ — [Triggered ability]`). -/
theorem execPermanent_harness_activates_infinity_triggered (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat) (tr : TriggeredAbility)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantTriggered #[tr])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    (o.printed.keywords = #[] → GameEvent.castForEvoke g.events o.id = false →
      g.triggeredAbilities o = o.printed.triggeredAbilities) ∧
    tr ∈ g'.triggeredAbilities o' ∧
    tr ∈ (g'.evalLayer6 o').triggers ∧
    (o.printed.keywords = #[] → GameEvent.castForEvoke g.events o.id = false →
      g'.triggeredAbilities o' = o.printed.triggeredAbilities ++ #[tr]) := by
  have hpre := evalLayer6_singleton_infinity_unharnessed g o (.grantTriggered #[tr])
    hlki hbfOn hfd hunhar hnotRoom hostat
    (staticIsBasicLandSet_infinity_grantTriggered 3 #[tr])
    (staticTransitivelyGrants_infinity_grantTriggered staticHasCantHaveKeywords 3 #[tr])
    hcnts hsus hblitz hdash hbf hcmd hgy heff
  have hst := execPermanent_harness_singleton_state g ctx objs o i batchId bc?
    hbatch hres hbfOn hunhar hidx hslot huniq hbf
  dsimp only at hst ⊢
  rcases hst with ⟨heff', hpl', hcmd', hbf', hblitz', hdash', hevoke', _, _, _⟩
  let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
  let o' : GameObject := { o with status := { o.status with harnessed := true } }
  have hpost := evalLayer6_singleton_infinity_harnessed_triggered g' o' tr
    hlki hbfOn hfd rfl hnotRoom hostat hcnts hsus
    (hblitz'.trans hblitz) (hdash'.trans hdash) hbf'
    (hcmd'.trans hcmd) (by rw [hpl']; exact hgy) (heff'.trans heff)
  exact ⟨hpre.2.2.2.1, hpost.1, hpost.2.1, fun hkw0 hev => hpost.2.2 hkw0 (hevoke'.trans hev)⟩

/-- CR 701.64a–b / CR 702.186a–b / CR 613.1f: End-to-end harnessing transition for an
Infinity permanent granting a non-mana activated ability (`∞ — [Activated ability]`). -/
theorem execPermanent_harness_activates_infinity_activated_nonMana (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat) (ab : ActivatedAbility)
    (hnoMana : ab.manaProduction? = none)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantActivated #[ab])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    (o.printed.keywords = #[] → (g.evalLayer4Full o (some {})).types.contains .land = false →
      (g.evalLayer6Fast o).activated = o.printed.activatedAbilities) ∧
    ab ∈ (g'.evalLayer6Fast o').activated ∧
    ab ∈ (g'.evalLayer6 o').activated ∧
    (o.printed.keywords = #[] → (g'.evalLayer4Full o' (some {})).types.contains .land = false →
      (g'.evalLayer6Fast o').activated = o.printed.activatedAbilities ++ #[ab]) := by
  have hpre := evalLayer6_singleton_infinity_unharnessed g o (.grantActivated #[ab])
    hlki hbfOn hfd hunhar hnotRoom hostat
    (staticIsBasicLandSet_infinity_grantActivated 3 #[ab])
    (staticTransitivelyGrants_infinity_grantActivated staticHasCantHaveKeywords 3 #[ab])
    hcnts hsus hblitz hdash hbf hcmd hgy heff
  have hst := execPermanent_harness_singleton_state g ctx objs o i batchId bc?
    hbatch hres hbfOn hunhar hidx hslot huniq hbf
  dsimp only at hst ⊢
  rcases hst with ⟨heff', hpl', hcmd', hbf', hblitz', hdash', _, _, _, _⟩
  let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
  let o' : GameObject := { o with status := { o.status with harnessed := true } }
  have hpost := evalLayer6_singleton_infinity_harnessed_activated_nonMana g' o' ab hnoMana
    hlki hbfOn hfd rfl hnotRoom hostat hcnts hsus
    (hblitz'.trans hblitz) (hdash'.trans hdash) hbf'
    (hcmd'.trans hcmd) (by rw [hpl']; exact hgy) (heff'.trans heff)
  exact ⟨hpre.2.2.2.2, hpost.1, hpost.2.1, hpost.2.2⟩

/-- CR 701.64a–b / CR 702.186a–b / CR 605.1a / CR 613.1f: End-to-end harnessing transition
for an Infinity permanent granting a fixed mana ability (`∞ — {T}: Add {c}.`).
Before harnessing, `g.grantedManaAbilities o = #[]`; after harnessing,
`g'.grantedManaAbilities o' = #[mt]` and `g'.objectHasManaAbility o' = true`. -/
theorem execPermanent_harness_activates_infinity_fixedMana (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat) (mt : ManaType)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities =
      #[infinityStatic (.grantActivated #[ActivatedAbility.manaAbility (.fixed #[mt])])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    g.grantedManaAbilities o = #[] ∧
    ActivatedAbility.manaAbility (.fixed #[mt]) ∈ (g'.evalLayer6Fast o').activated ∧
    g'.grantedManaAbilities o' = #[mt] ∧
    g'.objectHasManaAbility o' = true := by
  let ab := ActivatedAbility.manaAbility (.fixed #[mt])
  have hpre := evalLayer6_singleton_infinity_unharnessed g o (.grantActivated #[ab])
    hlki hbfOn hfd hunhar hnotRoom hostat
    (staticIsBasicLandSet_infinity_grantActivated 3 #[ab])
    (staticTransitivelyGrants_infinity_grantActivated staticHasCantHaveKeywords 3 #[ab])
    hcnts hsus hblitz hdash hbf hcmd hgy heff
  have hst := execPermanent_harness_singleton_state g ctx objs o i batchId bc?
    hbatch hres hbfOn hunhar hidx hslot huniq hbf
  dsimp only at hst ⊢
  rcases hst with ⟨heff', hpl', hcmd', hbf', hblitz', hdash', _, _, _, _⟩
  let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
  let o' : GameObject := { o with status := { o.status with harnessed := true } }
  have hpost := evalLayer6_singleton_infinity_harnessed_fixedMana g' o' mt
    hlki hbfOn hfd rfl hnotRoom hostat hcnts hsus
    (hblitz'.trans hblitz) (hdash'.trans hdash) hbf'
    (hcmd'.trans hcmd) (by rw [hpl']; exact hgy) (heff'.trans heff)
  exact ⟨hpre.2.2.1, hpost.1, hpost.2.1, hpost.2.2⟩

/-- CR 701.64a–b / CR 702.186a–b / CR 613.1f: End-to-end harnessing transition for an
Infinity permanent granting a static ability (`∞ — [Static ability]`).
Before harnessing, `g.staticAbilities o` contains only `infinityStatic (.grantStatic #[sa])`;
after harnessing, `g'.staticAbilities o' = #[infinityStatic (.grantStatic #[sa]), sa]`. -/
theorem execPermanent_harness_activates_infinity_static (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat) (sa : StaticAbility)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantStatic #[sa])])
    (hnoBasic : staticIsBasicLandSet 3 (infinityStatic (.grantStatic #[sa])) = false)
    (hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3
      (infinityStatic (.grantStatic #[sa])) = false)
    (hnoSelf : ∀ (trackKw : Bool) (peerKwOf : GameObject → Array KeywordAbility)
                 (peerHasKwExtra : GameObject → KeywordTag → Bool),
      let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
      let o' : GameObject := { o with status := { o.status with harnessed := true } }
      g'.extractContinuousL6 o' ((g'.controllerOf o').getD o'.owner) o' sa .statics trackKw
        (some peerKwOf) (some peerHasKwExtra) = none)
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    g.staticAbilities o = #[infinityStatic (.grantStatic #[sa])] ∧
    g'.staticAbilities o' = #[infinityStatic (.grantStatic #[sa]), sa] ∧
    sa ∈ g'.staticAbilities o' := by
  have hpre := evalLayer6_singleton_infinity_unharnessed g o (.grantStatic #[sa])
    hlki hbfOn hfd hunhar hnotRoom hostat hnoBasic hnoCant
    hcnts hsus hblitz hdash hbf hcmd hgy heff
  have hst := execPermanent_harness_singleton_state g ctx objs o i batchId bc?
    hbatch hres hbfOn hunhar hidx hslot huniq hbf
  dsimp only at hst ⊢
  rcases hst with ⟨heff', hpl', hcmd', hbf', hblitz', hdash', _, _, _, _⟩
  let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
  let o' : GameObject := { o with status := { o.status with harnessed := true } }
  have hpost := evalLayer6_singleton_infinity_harnessed_static g' o' sa
    hlki hbfOn hfd rfl hnotRoom hostat hnoBasic hnoCant hnoSelf
    hcnts hsus (hblitz'.trans hblitz) (hdash'.trans hdash) hbf'
    (hcmd'.trans hcmd) (by rw [hpl']; exact hgy) (heff'.trans heff)
  exact ⟨hpre.2.1, hpost.1, hpost.2⟩

/-- CR 701.64a–b / CR 702.186a–b / CR 613.1f: Zero-side-condition corollary of
`execPermanent_harness_activates_infinity_static` for a cost-modifying static ability
(such as `"Spells you cast cost {1} less to cast"`). -/
theorem execPermanent_harness_activates_infinity_costModifier (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (cond? : Option Condition) (tgt : CostTargetSpec) (cm : CostModification)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hunhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities =
      #[infinityStatic (.grantStatic #[.costModifier cond? tgt cm])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hslot : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o)
    (huniq : DistinctObjectIds g.objects)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    let o' : GameObject := { o with status := { o.status with harnessed := true } }
    g.staticAbilities o = #[infinityStatic (.grantStatic #[.costModifier cond? tgt cm])] ∧
    g'.staticAbilities o' =
      #[infinityStatic (.grantStatic #[.costModifier cond? tgt cm]), .costModifier cond? tgt cm] ∧
    StaticAbility.costModifier cond? tgt cm ∈ g'.staticAbilities o' :=
  execPermanent_harness_activates_infinity_static g ctx objs o i (.costModifier cond? tgt cm)
    batchId bc? hbatch hres hlki hbfOn hfd hunhar hnotRoom hostat
    (by
      rw [staticIsBasicLandSet.eq_def]
      dsimp only [infinityStatic]
      rw [modAnyLeaf.eq_def]
      have h0 : staticIsBasicLandSet 2 (.costModifier cond? tgt cm) = false := by
        rw [staticIsBasicLandSet.eq_def]
      simp [h0])
    (by
      rw [staticTransitivelyGrants.eq_def]
      dsimp only [infinityStatic]
      rw [modAnyLeaf.eq_def]
      have h0 : staticDirectlyOrTransitivelyMatches staticHasCantHaveKeywords 3
          (.costModifier cond? tgt cm) = false := by
        unfold staticDirectlyOrTransitivelyMatches staticHasCantHaveKeywords
        rfl
      simp [h0])
    (fun _ _ _ => by simp [extractContinuousL6])
    hcnts hsus hblitz hdash hidx hslot huniq hbf hcmd hgy heff

/-- CR 701.64b / CR 702.186b / CR 110.1 / CR 113.6 / CR 702.26b (Gatherer Rulings #671, #5034):
When an object `o` with `infinityStatic mod` is not a phased-in battlefield permanent
(`o.isOnBattlefield = false`—in hand, library, graveyard, exile, stack, command zone, or
phased out), attempting to harness it via `execPermanent` is a strict no-op `(g, none, #[])`
and its `∞` ability remains completely inactive in `evalLayer6Aux`. -/
theorem execPermanent_harness_nonBattlefield_infinity_inactive (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (mod : ContinuousModification)
    (needStaticsTs : Bool) (mode : Layer6Mode) (fuel : Nat)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hnotbf : o.isOnBattlefield = false)
    (hlki : o.isLkiSnapshot = false)
    (hfd : o.status.faceDown = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hcnts : o.status.counters = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.execPermanent ctx (.setDesignation objs .harnessed true) = (g, none, #[]) ∧
    let st := g.evalLayer6Aux needStaticsTs mode fuel o
    st.kw = (if mode == .statics then #[] else resolveProtectionKeywords o o.printed.keywords false) ∧
    st.staticsWithTs.map Prod.fst = (if mode == .keywords then #[] else #[infinityStatic mod]) :=
  ⟨execPermanent_harness_nonBattlefield g ctx objs true o hres hnotbf,
   evalLayer6Aux_infinity_notOnBattlefield g needStaticsTs mode fuel o mod
     hlki hnotbf hfd hnotRoom hostat hcnts hbf hcmd heff⟩

end Game
end Mtg.Engine
