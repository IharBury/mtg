import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Targeting
import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Game.Interpreter.OptionalStep
import Mtg.Engine.Game.Interpreter.InstrStep
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesChangeling
import Mtg.Engine.Proofs.RulesSoulshiftLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.46 Soulshift Rendering, Look-Back Dies Trigger, Doubling, Graveyard Spirit Targeting & Optional Resolution Proofs (`Mtg.Engine.Proofs.RulesSoulshift`)

Re-exports `Mtg.Engine.Proofs.RulesSoulshiftLayer6` (CR 702.46a AST / `CountedKeyword.soulshift`
& `ParamKeywordTag.counted .soulshift` metadata and parsing / `KeywordTag` matching /
`AstTransform` invariance / `KeywordAbility.expand` producing `soulshiftTrigger maxMv` /
`soulshiftTargetSpec maxMv` & `soulshiftTriggerVal?` exact injectivity / Layer-3 text-change
invariance including color-word & creature-type immunity, CR 702.46b cumulative keyword
multiplicity & `expandedKeywordTriggers` bijection with `soulshiftValues`, CR 122.1b absence of
soulshift keyword counters, and CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a
Layer-6 / LKI / face-down / snapshot consistency) and proves the full CR 702.46a–b runtime Oracle
rendering, Commander color identity, look-back dies trigger, zone-move exclusion, doubling,
departed-player filtering, graveyard Spirit-card targeting (including mana-value bounds,
`Soulshift 0`, token/copy exclusion, graveyard Hexproof/Shroud/Protection bypass, self-targeting,
per-player/2HG graveyard isolation, off-stack `{X}`/split/DFC/Adventurer mana value, non-crime,
and CR 603.3d / 608.2b mandatory targeting & fizzling), optional `"you may"` resolution prompt &
accept/decline continuations, `.moveZone (.target 0) (.hand .owner) .returnToHand {}` execution,
`returnToHand`, stack entry, and graveyard-to-hand zone-reducer semantics (`Card/CostManaPrint.lean`,
`Deck.lean`, `Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Targeting.lean`, `Game/SpellTargets.lean`, `Game/Costs.lean`, `Game/State/ZoneReducers.lean`,
`Game/Interpreter/Common.lean`, `Game/Interpreter/MoveZoneHelpers.lean`,
`Game/Interpreter/MoveZone.lean`, `Game/Interpreter/OptionalStep.lean`,
`Game/Interpreter/InstrStep.lean`, `Game/Interpreter/ContStep.lean`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdSs : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdSs : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqCardSubtypeSs : LawfulBEq CardSubtype where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg CardSubtype.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk id => exact beq_self_eq_true id

private local instance instLawfulBEqZoneSs : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a with
    | library p1 =>
      cases b with
      | library p2 => exact congrArg Zone.library (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | hand p1 =>
      cases b with
      | hand p2 => exact congrArg Zone.hand (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | battlefield =>
      cases b with
      | battlefield => rfl
      | _ => exact Bool.noConfusion h
    | graveyard p1 =>
      cases b with
      | graveyard p2 => exact congrArg Zone.graveyard (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | stack =>
      cases b with
      | stack => rfl
      | _ => exact Bool.noConfusion h
    | exile =>
      cases b with
      | exile => rfl
      | _ => exact Bool.noConfusion h
    | command =>
      cases b with
      | command => rfl
      | _ => exact Bool.noConfusion h
    | ante =>
      cases b with
      | ante => rfl
      | _ => exact Bool.noConfusion h
    | outside p1 =>
      cases b with
      | outside p2 => exact congrArg Zone.outside (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
  rfl {a} := by
    cases a with
    | library p | hand p | graveyard p | outside p =>
      change (p == p) = true
      exact beq_self_eq_true p
    | _ => rfl

private local instance instLawfulBEqTargetSs : LawfulBEq Target where
  eq_of_beq {a b} h := by
    cases a with
    | player p1 =>
      cases b with
      | player p2 => exact congrArg Target.player (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | permanent o1 =>
      cases b with
      | permanent o2 => exact congrArg Target.permanent (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | card o1 =>
      cases b with
      | card o2 => exact congrArg Target.card (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
  rfl {a} := by
    cases a with
    | player p => exact beq_self_eq_true p
    | permanent o => exact beq_self_eq_true o
    | card o => exact beq_self_eq_true o

private theorem forIn_list_foldl_id_ss {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

/-! ### 5. CR 702.46a / CR 903.4 — Canonical Oracle Rendering & Commander Color Identity -/

namespace KeywordAbility

/-- CR 702.46a: Lowercase canonical Oracle rendering of `Keyword.soulshift n` is
`"soulshift {n}"`. -/
theorem toOracleStr_soulshift_lower (ctx : PrintCtx) (n : Nat) :
    KeywordAbility.toOracleStr { ctx with capitalize := false } (Keyword.soulshift n) =
      s!"soulshift {n}" := rfl

/-- CR 702.46a: Capitalized canonical Oracle rendering of `Keyword.soulshift n` is
`capitalizeAscii s!"soulshift {n}"`, which starts with `'S'` and preserves `"oulshift {n}"`. -/
theorem toOracleStr_soulshift_cap (ctx : PrintCtx) (n : Nat) :
    KeywordAbility.toOracleStr { ctx with capitalize := true } (Keyword.soulshift n) =
      capitalizeAscii s!"soulshift {n}" := rfl

/-- CR 702.46a: Concrete capitalized rendering of `Keyword.soulshift 0` is `"Soulshift 0"`. -/
theorem toOracleStr_soulshift_zero_cap (ctx : PrintCtx) :
    KeywordAbility.toOracleStr { ctx with capitalize := true } (Keyword.soulshift 0) =
      "Soulshift 0" := by
  rw [toOracleStr_soulshift_cap]
  unfold capitalizeAscii
  apply String.toList_inj.mp
  decide

end KeywordAbility

/-- CR 903.4 / CR 702.46a: `Keyword.soulshift n` contributes no colored mana symbols to Commander
color identity. -/
theorem keywordColors_soulshift (n : Nat) :
    keywordColors (Keyword.soulshift n) = ColorSet.empty := rfl

private theorem colorSet_union_empty_right_ss (s : ColorSet) :
    s.union ColorSet.empty = s := by
  cases s; simp [ColorSet.union, ColorSet.empty]

/-- CR 903.4 / CR 702.46a: Adding `Keyword.soulshift n` to a card face leaves its face color
identity (`CardDef.faceColorIdentity`) unchanged. -/
theorem CardDef.faceColorIdentity_withKeyword_soulshift (c : CardDef) (n : Nat) :
    (c.withKeyword (Keyword.soulshift n)).faceColorIdentity = c.faceColorIdentity := rfl

/-- CR 903.4 / CR 702.46a: Adding `Keyword.soulshift n` to a card face leaves its full Commander
color identity (`faceFullColorIdentity`) unchanged. -/
theorem faceFullColorIdentity_withKeyword_soulshift (c : CardDef) (n : Nat) :
    faceFullColorIdentity (c.withKeyword (Keyword.soulshift n)) = faceFullColorIdentity c := by
  have hfold :
      (KeywordAbility.add c.keywords (Keyword.soulshift n)).foldl
        (fun acc kw => acc.union (keywordColors kw)) c.faceColorIdentity =
      c.keywords.foldl (fun acc kw => acc.union (keywordColors kw)) c.faceColorIdentity := by
    rw [Keyword.soulshift, KeywordAbility.add_soulshift, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← Keyword.soulshift, keywordColors_soulshift, colorSet_union_empty_right_ss]
  have hadd : (c.withKeyword (Keyword.soulshift n)).additionalCosts = c.additionalCosts := rfl
  have hsp : (c.withKeyword (Keyword.soulshift n)).spellEffect = c.spellEffect := rfl
  have hadv : (c.withKeyword (Keyword.soulshift n)).adventure = c.adventure := rfl
  have hprep : (c.withKeyword (Keyword.soulshift n)).prepareFace = c.prepareFace := rfl
  have hsplit : (c.withKeyword (Keyword.soulshift n)).splitFace = c.splitFace := rfl
  have homen : (c.withKeyword (Keyword.soulshift n)).omenFace = c.omenFace := rfl
  have hact : (c.withKeyword (Keyword.soulshift n)).activatedAbilities = c.activatedAbilities := rfl
  have htrig : (c.withKeyword (Keyword.soulshift n)).triggeredAbilities = c.triggeredAbilities := rfl
  have hstat : (c.withKeyword (Keyword.soulshift n)).staticAbilities = c.staticAbilities := rfl
  have hkws : (c.withKeyword (Keyword.soulshift n)).keywords =
      KeywordAbility.add c.keywords (Keyword.soulshift n) := rfl
  unfold faceFullColorIdentity
  rw [CardDef.faceColorIdentity_withKeyword_soulshift, hadd, hsp, hadv, hprep, hsplit, homen,
    hact, htrig, hstat, hkws]
  dsimp only
  rw [hfold]

/-- CR 903.4 / CR 702.46a: Adding `Keyword.soulshift n` to a card leaves its full two-face
Commander color identity (`cardFullColorIdentity`) unchanged. -/
theorem cardFullColorIdentity_withKeyword_soulshift (c : CardDef) (n : Nat) :
    cardFullColorIdentity (c.withKeyword (Keyword.soulshift n)) = cardFullColorIdentity c := by
  unfold cardFullColorIdentity
  have hof : (c.withKeyword (Keyword.soulshift n)).otherFace = c.otherFace := rfl
  rw [hof]
  cases c.otherFace with
  | none => exact faceFullColorIdentity_withKeyword_soulshift c n
  | some back => rw [faceFullColorIdentity_withKeyword_soulshift c n]

/-- CR 903.4 / CR 702.46a: Adding `Keyword.soulshift n` to every commander leaves
`commanderColorIdentity` unchanged. -/
theorem commanderColorIdentity_withKeyword_soulshift (commanders : Array CardDef) (n : Nat) :
    commanderColorIdentity (commanders.map (·.withKeyword (Keyword.soulshift n))) =
      commanderColorIdentity commanders := by
  unfold commanderColorIdentity
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have hstep :
      (fun (acc : ColorSet) (c : CardDef) =>
        acc.union (cardFullColorIdentity (c.withKeyword (Keyword.soulshift n)))) =
        fun (acc : ColorSet) (c : CardDef) => acc.union (cardFullColorIdentity c) := by
    funext acc c
    rw [cardFullColorIdentity_withKeyword_soulshift]
  have hnone : ∀ (a : ColorSet) (b : Bool),
      (have base := a; have hasChooseColor := b;
       match hasChooseColor, (none : Option Color) with
       | true, some c => base.insert c
       | _, _ => base) = a := by
    intro a b; cases b <;> rfl
  rw [hstep]
  exact (hnone _ _).trans (hnone _ _).symm

namespace Game

/-! ### 6. CR 702.46a / CR 400.3 / CR 603.2 / CR 603.2c / CR 603.6c / CR 603.10a / CR 700.4 / CR 702.26b,d / CR 713.8 — Look-Back Dies Trigger Pattern Matching & `BatchEventMask` -/

/-- CR 702.46a / CR 603.6c / CR 603.10a: `(soulshiftTrigger maxMv).pattern.flattenDisjuncts`
produces a single unconditional atomic dies disjunct whose `usesLookBack = true`. -/
theorem soulshiftTrigger_flattenDisjuncts (maxMv : Nat) :
    (KeywordAbility.soulshiftTrigger maxMv).pattern.flattenDisjuncts =
      #[(.zoneChange (.sameAs .this) .battlefield .graveyard, #[])] := rfl

/-- CR 702.46a / CR 603.6c / CR 603.10a: `patternCouldMatchMask` tests `m.hasZoneLeave` for
`Soulshift maxMv`'s trigger pattern. -/
theorem patternCouldMatchMask_soulshift (m : BatchEventMask) (maxMv : Nat) :
    patternCouldMatchMask m (KeywordAbility.soulshiftTrigger maxMv).pattern = m.hasZoneLeave := by
  have hbf : ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
    simp [ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  have hgy : ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
    simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  unfold patternCouldMatchMask
  dsimp only [KeywordAbility.soulshiftTrigger, TriggerPattern.thisDies, TriggerPattern.permanentDies]
  rw [hbf, hgy]
  rfl

private def maskAddZoneSpecSs (m : BatchEventMask) : ZoneEvent → BatchEventMask
  | .created obj _ =>
    if obj.zone == .battlefield && !obj.phasedOut then
      { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
               hasAttach := m.hasAttach || obj.attachedTo.isSome }
    else m
  | .moved before after fromZ toZ verb _ _ _ _ =>
    let isEnter := fromZ != .battlefield && toZ == .battlefield
    let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
    let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
    let isSac := isLeave && verb == .sacrifice
    let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
    let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
    let isCtr := fromZ == .stack && verb == .counter
    let isPlayLand := isEnter && verb == .playLand
    { m with
      hasZoneMove := true
      hasZoneEnter := m.hasZoneEnter || isEnter
      hasZoneLeave := m.hasZoneLeave || isLeave
      hasAttach := m.hasAttach || isAttach
      hasSacrifice := m.hasSacrifice || isSac
      hasDraw := m.hasDraw || isDraw
      hasDiscard := m.hasDiscard || isDisc
      hasCountered := m.hasCountered || isCtr
      hasPlayLand := m.hasPlayLand || isPlayLand }
  | .ceasedToExist snap =>
    if snap.zone == .battlefield && !snap.phasedOut then
      { m with hasZoneLeave := true, hasZoneMove := true }
    else m

private def maskAddPermanentSpecSs (m : BatchEventMask) : PermanentEvent → BatchEventMask
  | .tapped _ _ _ => { m with hasTap := true }
  | .untapped _ => { m with hasUntap := true }
  | .transformed _ _ => { m with hasTransform := true }
  | .exerted _ _ => { m with hasExert := true }
  | .connived _ _ => { m with hasConnive := true }
  | .explored .. => { m with hasExplore := true }
  | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
  | .evolved _ _ => { m with hasEvolve := true }
  | .trained _ _ => { m with hasTrain := true }
  | .mentored _ _ _ => { m with hasMentor := true }
  | .exploited _ _ _ => { m with hasExploit := true }
  | .phasedOut _ _ => { m with hasPhaseOut := true }
  | .phasedIn _ _ => { m with hasPhaseIn := true }
  | .unattached _ _ => { m with hasUnattach := true }
  | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
  | .attached _ _ none => { m with hasAttach := true }
  | .becamePlotted .. => { m with hasPlotted := true }
  | .designation .. => { m with hasDesignation := true }
  | .counters .. => { m with hasCounters := true }
  | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
  | .doorChanged .. => { m with hasDoorChange := true }
  | .mutated .. => { m with hasMutate := true }
  | _ => m

private def maskAddPlayerSpecSs (m : BatchEventMask) : PlayerEvent → BatchEventMask
  | .lost _ _ => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .scried .. | .surveilled .. | .proliferated .. | .timeTraveled ..
  | .ringTempted .. | .manaAdded .. | .facedDilemma ..
  | .randomAction .. | .searched .. | .bent ..
  | .committedCrime .. | .becameMonarch .. | .coinFlipped ..
  | .manifestedDread .. | .schemeSetInMotion .. | .schemeAbandoned ..
  | .expended .. | .foraged .. | .collectedEvidence .. | .gaveGift ..
  | .investigated .. | .wonClash .. | .discovered .. | .finishedVoting ..
  | .planeswalked .. | .chaosEnsued .. | .rolledPlanarDie .. | .encounteredPhenomenon .. =>
    { m with hasPlayerAction := true }
  | .manaSpent .. => { m with hasManaSpent := true }
  | .dieRolled .. => { m with hasDieRoll := true }
  | _ => m

private def maskAddRuleSpecSs (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z => maskAddZoneSpecSs m z
  | .permanent p => maskAddPermanentSpecSs m p
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player p => maskAddPlayerSpecSs m p
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecSs (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecSs m r

private theorem batchEventMask_ofBatch_eq_foldl_ss (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecSs { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  congr 1
  funext m e
  unfold maskStepSpecSs
  cases e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | zone z => cases z <;> rfl
    | permanent p =>
      cases p with
      | attached _ _ prev => cases prev <;> rfl
      | _ => rfl
    | combat c => cases c <;> rfl
    | damage d => cases d <;> rfl
    | life l => cases l <;> rfl
    | cast c => cases c <;> rfl
    | player p => cases p <;> rfl
    | turn t => cases t <;> rfl
    | stackObject s => cases s <;> rfl
    | triggerQueue t => cases t <;> rfl
    | continuousEffect _ => rfl
    | delayedTrigger _ => rfl

/-- Predicate on `RulesEvent` identifying events that activate `BatchEventMask.hasZoneLeave`. -/
def isSoulshiftZoneLeaveEvent : RulesEvent → Prop
  | .zone (.moved before _ fromZ toZ _ _ _ _ _) =>
    fromZ = .battlefield ∧ toZ ≠ .battlefield ∧ before.phasedOut = false
  | .zone (.ceasedToExist snap) =>
    snap.zone = .battlefield ∧ snap.phasedOut = false
  | _ => False

private theorem maskAddPermanentSpecSs_preserves_hasZoneLeave (m : BatchEventMask)
    (p : PermanentEvent) : (maskAddPermanentSpecSs m p).hasZoneLeave = m.hasZoneLeave := by
  cases p with
  | attached _ _ prev => cases prev <;> rfl
  | _ => rfl

private theorem maskAddPlayerSpecSs_preserves_hasZoneLeave (m : BatchEventMask)
    (p : PlayerEvent) : (maskAddPlayerSpecSs m p).hasZoneLeave = m.hasZoneLeave := by
  cases p <;> rfl

private theorem maskAddRuleSpecSs_hasZoneLeave_iff (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecSs m r).hasZoneLeave = true ↔
      m.hasZoneLeave = true ∨ isSoulshiftZoneLeaveEvent r := by
  cases r with
  | zone z =>
    cases z with
    | created obj ctrl =>
      unfold maskAddRuleSpecSs maskAddZoneSpecSs isSoulshiftZoneLeaveEvent
      dsimp only
      split
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
    | moved before after fromZ toZ verb actor ew lp meldSec =>
      unfold maskAddRuleSpecSs maskAddZoneSpecSs isSoulshiftZoneLeaveEvent
      dsimp only
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, Bool.not_eq_true', and_assoc]
    | ceasedToExist snap =>
      unfold maskAddRuleSpecSs maskAddZoneSpecSs isSoulshiftZoneLeaveEvent
      dsimp only
      split
      · rename_i hc
        have ⟨hz, hph⟩ := Bool.and_eq_true_iff.mp hc
        have hph' : snap.phasedOut = false := by
          cases h : snap.phasedOut with
          | false => rfl
          | true => simp [h] at hph
        exact ⟨fun _ => Or.inr ⟨beq_iff_eq.mp hz, hph'⟩, fun _ => rfl⟩
      · rename_i hc
        constructor
        · exact Or.inl
        · rintro (hm | ⟨hz, hph⟩)
          · exact hm
          · exact absurd (by simp [hz, hph]) hc
  | permanent p =>
    rw [show (maskAddRuleSpecSs m (.permanent p)).hasZoneLeave = m.hasZoneLeave from
      maskAddPermanentSpecSs_preserves_hasZoneLeave m p]
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | player p =>
    rw [show (maskAddRuleSpecSs m (.player p)).hasZoneLeave = m.hasZoneLeave from
      maskAddPlayerSpecSs_preserves_hasZoneLeave m p]
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | combat c => cases c <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | damage d => cases d <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | life l => cases l <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | cast c => cases c <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | turn t => cases t <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | stackObject s => cases s <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | triggerQueue t => cases t <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | continuousEffect _ => exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | delayedTrigger _ => exact ⟨Or.inl, fun h => h.elim id False.elim⟩

/-- CR 702.46a / CR 700.4 / CR 702.26b,d: Exact iff characterization of
`(BatchEventMask.ofBatch batch hcl).hasZoneLeave`. -/
theorem batchEventMask_ofBatch_hasZoneLeave_iff_ss (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasZoneLeave = true ↔
      ∃ e ∈ batch, ∃ r, e.change = .rules r ∧ isSoulshiftZoneLeaveEvent r := by
  rw [batchEventMask_ofBatch_eq_foldl_ss]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecSs m).hasZoneLeave = true ↔
        m.hasZoneLeave = true ∨ ∃ e ∈ xs, ∃ r, e.change = .rules r ∧ isSoulshiftZoneLeaveEvent r by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : (maskStepSpecSs m e).hasZoneLeave = true ↔
        m.hasZoneLeave = true ∨ ∃ r, e.change = .rules r ∧ isSoulshiftZoneLeaveEvent r := by
      unfold maskStepSpecSs
      have hm : (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasZoneLeave =
          m.hasZoneLeave := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hm]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h, _⟩ => nomatch h)⟩
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecSs_hasZoneLeave_iff, hm]
        constructor
        · rintro (h | hp)
          · exact Or.inl h
          · exact Or.inr ⟨r, rfl, hp⟩
        · rintro (h | ⟨r', hr', hp⟩)
          · exact Or.inl h
          · cases hr'; exact Or.inr hp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨r, hr, hp⟩) | ⟨e', he', r, hr, hp⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, r, hr, hp⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', r, hr, hp⟩
    · rintro (hm | ⟨e', he', r, hr, hp⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨r, hr, hp⟩)
        · exact Or.inr ⟨e', hmem', r, hr, hp⟩

/-- CR 702.46a / CR 700.4: A non-phased-out battlefield-to-graveyard `.moved` event activates
`BatchEventMask.hasZoneLeave` and satisfies `patternCouldMatchMask` for `soulshiftTrigger maxMv`. -/
theorem patternCouldMatchMask_soulshift_moved_bf_to_gy (turn : Nat) (before after : EventObject)
    (gOwner : PlayerId) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (hcl : Bool) (maxMv : Nat)
    (hph : before.phasedOut = false) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.soulshiftTrigger maxMv).pattern = true := by
  intro ev
  rw [patternCouldMatchMask_soulshift, batchEventMask_ofBatch_hasZoneLeave_iff_ss]
  refine ⟨ev, by simp, _, rfl, rfl, ?_, hph⟩
  intro h
  cases h

/-- CR 702.26b: A phased-out permanent leaving the battlefield does not activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_soulshift_moved_phasedOut_false (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (hcl : Bool) (maxMv : Nat) (hph : before.phasedOut = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.soulshiftTrigger maxMv).pattern = false := by
  intro ev
  rw [patternCouldMatchMask_soulshift]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff_ss] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  rcases hlv with ⟨_, _, hfalse⟩
  rw [hph] at hfalse
  exact Bool.noConfusion hfalse

/-- CR 702.26d: Phasing out (`PermanentEvent.phasedOut`) does not activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_soulshift_phasedOutEvent_false (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (hcl : Bool) (maxMv : Nat) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.phasedOut turn eo indirectly cause] hcl)
      (KeywordAbility.soulshiftTrigger maxMv).pattern = false := by
  rw [patternCouldMatchMask_soulshift]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff_ss] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = GameEvent.phasedOut turn eo indirectly cause := by simpa using he
  subst heq
  cases hch
  exact hlv

/-- CR 702.46a / CR 700.4: Moving a card from a non-battlefield zone (discard from hand, mill from
library, countered from stack, moved from exile) does not activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_soulshift_nonBattlefield_move_false (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (hcl : Bool) (maxMv : Nat) (hnotBf : fromZ ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after fromZ toZ evVerb evActor ew lp meldSec)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.soulshiftTrigger maxMv).pattern = false := by
  intro ev
  rw [patternCouldMatchMask_soulshift]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff_ss] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  exact hnotBf hlv.1

/-- CR 702.46a / CR 111.7 / CR 704.5d: A token ceasing to exist outside the battlefield does not
activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_soulshift_ceasedOffBattlefield_false (turn : Nat) (snap : EventObject)
    (cause : EventCause) (hcl : Bool) (maxMv : Nat) (hnotBf : snap.zone ≠ .battlefield) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.ceasedToExist turn snap cause] hcl)
      (KeywordAbility.soulshiftTrigger maxMv).pattern = false := by
  rw [patternCouldMatchMask_soulshift]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff_ss] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = GameEvent.ceasedToExist turn snap cause := by simpa using he
  subst heq
  cases hch
  exact hnotBf hlv.1

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.battlefield`. -/
theorem zoneEndpointMatches_battlefield_iff_ss (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .battlefield z matchCtx? = true ↔ z = .battlefield := by
  unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

/-- CR 400.3 / CR 702.46a: `zoneEndpointMatches` for `ZoneEndpointSpec.graveyard` matches any
player's graveyard `.graveyard gOwner` regardless of whether `gOwner` is the permanent's controller
(so a stolen permanent put into its owner's graveyard still triggers Soulshift for its controller). -/
theorem zoneEndpointMatches_graveyard_iff_ss (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .graveyard z matchCtx? = true ↔
      ∃ gOwner, z = .graveyard gOwner := by
  unfold zoneEndpointMatches ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone Array.contains
  cases z with
  | graveyard gOwner =>
    constructor
    · intro _; exact ⟨gOwner, rfl⟩
    · intro _; simp; decide
  | _ =>
    constructor
    · intro h
      simp at h
      exact absurd h (by decide)
    · rintro ⟨_, h⟩; cases h

private theorem array_singleton_contains_objId_ss (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.46a: Evaluating Soulshift's trigger subject predicate `.sameAs .this` in
`evalTriggerPred` checks `src.id == target.id` for both `matchCtx? = none` and `some mc`. -/
theorem evalTriggerPred_soulshift_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ss src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ss src.id target.id

/-- CR 603.2c / CR 702.46a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_ss (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.46a: `matchAtomicPattern` on `soulshiftTrigger maxMv` delegates directly to
`matchZoneAndResourcePattern` with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (maxMv : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? =
      matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        (KeywordAbility.soulshiftTrigger maxMv).pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.soulshiftTrigger, TriggerPattern.thisDies, TriggerPattern.permanentDies]
  exact applyBatchGrouping_perOccurrence_ss _

/-- Exact per-event matching specification for `soulshiftTrigger maxMv` on event `e` at index `eIdx`. -/
def soulshiftDiesHitAt (pre : GameSnapshot) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
    if !before.phasedOut then
      let subjObj := findTriggerEventObj pre before
      if src.id == subjObj.id then
        let subjCtrl :=
          (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
        some {
          eventIdx := eIdx
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := some (pre.snapshotPower subjObj)
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }
      else none
    else none
  | _ => none

private theorem soulshift_usesLookBack :
    (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack = true := by
  simp [TriggerPattern.usesLookBack, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard,
    ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  decide

private theorem matchZoneAndResourcePattern_soulshift_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat)
    (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        (KeywordAbility.soulshiftTrigger maxMv).pattern .unlimited matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (soulshiftDiesHitAt pre src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [KeywordAbility.soulshiftTrigger, TriggerPattern.thisDies, TriggerPattern.permanentDies,
    Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_ss (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (soulshiftDiesHitAt pre src i) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      rw [Option.bind_some]
      have hhit :
          (match e.change with
          | .rules (.zone (.created obj ctrl)) =>
            if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e (some src) then
              let enterCtrl := obj.controller.getD ctrl
              let zOk :=
                zoneEndpointMatches board src srcCtrl .battlefield (.outside ctrl) matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .graveyard .battlefield matchCtx?
              if zOk && true && true && true then
                let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
                if board.evalTriggerPred src srcCtrl entered (.sameAs .this) (matchCtx? := matchCtx?) then
                  some {
                    eventIdx := eIdx, cause := some entered, causeIds := #[],
                    causeController := some enterCtrl,
                    groupPlayer? := some enterCtrl, groupSourceId? := some entered.id }
                else none
              else none
            else none
          | .rules (.zone (.moved before after evFrom evTo evVerb evActor _ _ meldSec)) =>
            let isEnter := evFrom != .battlefield && evTo == .battlefield
            let isLeaveBf := evFrom == .battlefield && evTo != .battlefield
            let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn e (some src))
            let phasedLeave := isLeaveBf && before.phasedOut
            let skipMeldLookBack := meldSec &&
              (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack
            if !suppressed && !phasedLeave && !skipMeldLookBack then
              let zOk :=
                (ZoneEndpointSpec.battlefield != .any || evFrom != evTo) &&
                zoneEndpointMatches board src srcCtrl .battlefield evFrom matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .graveyard evTo matchCtx?
              if zOk && true && true && true then
                let subjObj :=
                  if (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack then
                    findTriggerEventObj pre before
                  else if isEnter then findTriggerEventObj post after
                  else findTriggerEventObj board after
                let subjCtrl :=
                  if (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack then
                    (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
                  else
                    (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
                if board.evalTriggerPred src srcCtrl subjObj (.sameAs .this) (matchCtx? := matchCtx?) then
                  let lkp := if isLeaveBf then some (pre.snapshotPower subjObj) else none
                  some {
                    eventIdx := eIdx, cause := some subjObj, causeIds := #[],
                    causeController := some subjCtrl,
                    lastKnownPower := lkp, groupPlayer? := some subjCtrl,
                    groupSourceId? := some subjObj.id }
                else none
              else none
            else none
          | .rules (.zone (.ceasedToExist snap)) =>
            if true && true && snap.zone == .battlefield && !snap.phasedOut then
              let zOk :=
                zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .graveyard (.outside snap.owner) matchCtx?
              if zOk && true then
                let beforeObj := findTriggerEventObj pre snap
                let ctrl := (snap.controller.orElse (fun _ => pre.controllerOf beforeObj)).getD snap.owner
                if board.evalTriggerPred src srcCtrl beforeObj (.sameAs .this) (matchCtx? := matchCtx?) then
                  some {
                    eventIdx := eIdx, cause := some beforeObj, causeIds := #[],
                    causeController := some ctrl,
                    lastKnownPower := some (pre.snapshotPower beforeObj),
                    groupPlayer? := some ctrl, groupSourceId? := some beforeObj.id }
                else none
              else none
            else none
          | _ => none) = soulshiftDiesHitAt pre src eIdx e := by
        unfold soulshiftDiesHitAt
        cases hch : e.change with
        | engine _ => rfl
        | rules r =>
          cases r with
          | zone z =>
            cases z with
            | created obj ctrl =>
              have hzo : zoneEndpointMatches board src srcCtrl .battlefield (.outside ctrl) matchCtx? = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                rw [zoneEndpointMatches_battlefield_iff_ss board src srcCtrl (.outside ctrl) matchCtx?] at h
                cases h
              simp [hzo]
            | moved before after evFrom evTo evVerb evActor ew lp meldSec =>
              rw [soulshift_usesLookBack]
              cases evFrom with
              | battlefield =>
                cases evTo with
                | graveyard gOwner =>
                  have hzBf : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                    (zoneEndpointMatches_battlefield_iff_ss board src srcCtrl .battlefield matchCtx?).mpr rfl
                  have hzGy : zoneEndpointMatches board src srcCtrl .graveyard (.graveyard gOwner) matchCtx? = true :=
                    (zoneEndpointMatches_graveyard_iff_ss board src srcCtrl (.graveyard gOwner) matchCtx?).mpr ⟨gOwner, rfl⟩
                  cases meldSec with
                  | true => simp
                  | false =>
                    cases hph : before.phasedOut with
                    | true => simp [hph]
                    | false =>
                      have hpred := evalTriggerPred_soulshift_sameAs_this board src srcCtrl
                        (findTriggerEventObj pre before) none matchCtx?
                      have hneAny : (ZoneEndpointSpec.battlefield != ZoneEndpointSpec.any) = true := by decide
                      simp [hzBf, hzGy, hpred, hneAny, hph]
                | _ =>
                  simp
                  intro _ _ _ hgy
                  rw [zoneEndpointMatches_graveyard_iff_ss board src srcCtrl _ matchCtx?] at hgy
                  rcases hgy with ⟨_, h⟩
                  cases h
              | _ =>
                simp
                intro _ _ _ hbf _
                rw [zoneEndpointMatches_battlefield_iff_ss board src srcCtrl _ matchCtx?] at hbf
                cases hbf
            | ceasedToExist snap =>
              have hnotGy : zoneEndpointMatches board src srcCtrl .graveyard (.outside snap.owner) matchCtx? = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                rw [zoneEndpointMatches_graveyard_iff_ss board src srcCtrl (.outside snap.owner) matchCtx?] at h
                rcases h with ⟨_, h⟩; cases h
              simp [hnotGy]
          | _ => rfl
      dsimp only
      have hyield : ∀ (a b : Option TriggerMatchPayload), a = b →
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match b with | some h => hits.push h | none => hits) := by
        intro a b hab
        subst hab
        cases a <;> rfl
      exact hyield _ _ hhit

/-- CR 702.46a / CR 400.3 / CR 603.6c / CR 603.10a / CR 700.4: A singleton battlefield-to-graveyard
`.moved` event for `src` (with `before.phasedOut = false` and `meldSec = false`) matches
`soulshiftTrigger maxMv` with an exact 1-element payload carrying `pre`-snapshot look-back cause
and controller, uniformly for ANY `maxMv : Nat` (including `Soulshift 0`), ANY `ZoneVerb`, ANY
graveyard owner `gOwner` (CR 400.3), and ANY permanent kind (creature, noncreature permanent, or
token per CR 702.46a / CR 111.7 / CR 704.5d). -/
theorem matchAtomicPattern_soulshift_dies_hit (pre : GameSnapshot) (post : Game) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat) (before after : EventObject)
    (gOwner : PlayerId) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hph : before.phasedOut = false)
    (hid : (findTriggerEventObj pre before).id = src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp false)) cause
    let subjObj := findTriggerEventObj pre before
    let subjCtrl := (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := some (pre.snapshotPower subjObj)
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }] := by
  dsimp only
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  simp [soulshiftDiesHitAt, GameEvent.change, hph, hid]

/-- CR 702.26b: A phased-out permanent (`before.phasedOut = true`) produces `#[]` under
`matchAtomicPattern` for `soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_phasedOut_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hph : before.phasedOut = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  cases meldSec <;> simp [soulshiftDiesHitAt, GameEvent.change, hph]

/-- CR 713.8: The secondary card event (`meldSec = true`) emitted when a melded permanent splits on
leaving the battlefield produces `#[]` under `matchAtomicPattern` for `soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_meldSecondary_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp true)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  simp [soulshiftDiesHitAt, GameEvent.change]

/-- CR 702.46a / CR 700.4: Moving a permanent from the battlefield to any non-graveyard zone
(exile, hand, library, stack, command, etc.—including exile replacements such as Rest in Peace or
finality counters) produces `#[]` for `soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_nonGraveyardDest_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (before after : EventObject) (evTo : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hnotGy : ∀ p, evTo ≠ .graveyard p) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield evTo evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  cases evTo with
  | graveyard p => exact absurd rfl (hnotGy p)
  | _ => simp [soulshiftDiesHitAt, GameEvent.change]

/-- CR 702.46a / CR 700.4: Moving an object into a graveyard from any non-battlefield zone
(discard from hand, mill from library, countered on stack, moved from exile) produces `#[]` for
`soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_nonBattlefieldOrigin_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hnotBf : evFrom ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  cases evFrom with
  | battlefield => exact absurd rfl hnotBf
  | _ => simp [soulshiftDiesHitAt, GameEvent.change]

/-- CR 702.46a: Another permanent dying (`(findTriggerEventObj pre before).id ≠ src.id`) produces
`#[]` for `soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_otherPermanent_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hne : (findTriggerEventObj pre before).id ≠ src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj pre before).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  cases meldSec <;> cases hph : before.phasedOut <;>
    simp [soulshiftDiesHitAt, GameEvent.change, hph, hbeq]

/-- CR 702.46a / CR 111.7 / CR 704.5d: A `.ceasedToExist` event produces `#[]` for
`soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_ceasedToExist_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (snap : EventObject) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.ceasedToExist turn snap cause] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  simp [soulshiftDiesHitAt, GameEvent.ceasedToExist, GameEvent.change]

/-- CR 702.26d: A `PermanentEvent.phasedOut` event produces `#[]` for `soulshiftTrigger maxMv`. -/
theorem matchAtomicPattern_soulshift_phasedOutEvent_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat) (turn : Nat)
    (eo : EventObject) (indirectly : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.phasedOut turn eo indirectly cause] board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  simp [soulshiftDiesHitAt, GameEvent.phasedOut, GameEvent.change]

/-- CR 702.46a / CR 603.2c: Across any event batch, the number of `soulshiftTrigger maxMv` hits
equals the exact number of matching non-phased-out, non-meld-secondary battlefield→graveyard
`.moved` events for `src.id`. -/
theorem matchAtomicPattern_soulshift_size (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (maxMv : Nat)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    (matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.soulshiftTrigger maxMv) (KeywordAbility.soulshiftTrigger maxMv).pattern
        controlLostList matchCtx?).size =
      (List.range' 0 batch.size 1).foldl (fun acc i =>
        if (batch[i]?.bind (soulshiftDiesHitAt pre src i)).isSome then acc + 1 else acc) 0 := by
  rw [matchAtomicPattern_soulshift_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_soulshift_eq_foldl]
  suffices ∀ (idxs : List Nat) (hits : Array TriggerMatchPayload),
      (idxs.foldl (fun hs i =>
        match batch[i]?.bind (soulshiftDiesHitAt pre src i) with
        | some h => hs.push h
        | none => hs) hits).size =
      idxs.foldl (fun acc i =>
        if (batch[i]?.bind (soulshiftDiesHitAt pre src i)).isSome then acc + 1 else acc)
        hits.size by
    exact this (List.range' 0 batch.size 1) #[]
  intro idxs
  induction idxs with
  | nil => intro hits; rfl
  | cons i rest ih =>
    intro hits
    simp only [List.foldl_cons]
    cases h : batch[i]?.bind (soulshiftDiesHitAt pre src i) with
    | none => simpa using ih hits
    | some p => simpa [Array.size_push] using ih (hits.push p)

/-! ### 7. CR 702.46a–b / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling & Departed-Player Filtering -/

/-- CR 113.6 / CR 702.46a: `soulshiftTrigger maxMv` is active exclusively on the battlefield. -/
theorem soulshiftTrigger_activeZones_contains_iff (maxMv : Nat) (zk : ZoneKind) :
    (KeywordAbility.soulshiftTrigger maxMv).activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.soulshiftTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.4 / CR 702.46a: `soulshiftTrigger maxMv` has no intervening-if clause, no outer
`whenCond`, and no optional-once-per-turn cap, so `triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_soulshift (g : Game) (controller : PlayerId) (maxMv : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.soulshiftTrigger maxMv) cause source
      causeController = true := by
  simp [triggerConditionHolds, KeywordAbility.soulshiftTrigger, TriggerPattern.thisDies,
    TriggerPattern.permanentDies, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.46a: `extraTriggerCopies` returns `0` for any non-battlefield, non-emblem,
non-spell source. -/
theorem extraTriggerCopies_nonBattlefield_zero_ss (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 603.2d / CR 702.46a: An attack-trigger-only doubler static contributes `0` extra copies on
a dies `.moved` event—Soulshift is not an attack trigger. -/
theorem extraTriggerCopies_soulshift_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool) (maxMv : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.soulshiftTrigger maxMv).pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.soulshiftTrigger maxMv).pattern)
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (by simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change])
    hnoEff

/-- CR 603.2d / CR 702.46a: A death-trigger doubler static (e.g. *Teysa Karlov*) adds at least
`extra` extra copies to Soulshift when `!before.phasedOut`, `pred` holds on
`lkiEventObjectAsGameObject before`, and `source` matches `sc`. -/
theorem extraTriggerCopies_soulshift_diedDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool) (maxMv : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentDied pred minCount)) incEmb))])
    (hph : before.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.soulshiftTrigger maxMv).pattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentDied pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
        cause))
      (some (KeywordAbility.soulshiftTrigger maxMv).pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, KeywordAbility.soulshiftTrigger,
      TriggerPattern.thisDies, TriggerPattern.permanentDies, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.soulshiftTrigger maxMv).pattern)
    sc extra (some (.permanentDied pred minCount)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.46a: When a death-trigger doubler's subject predicate `pred` does not hold
on the dying permanent (e.g. a creature-dies doubler when a noncreature permanent with Soulshift
dies), that doubler contributes `0` extra copies. -/
theorem extraTriggerCopies_soulshift_diedDoubler_predFalse_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool) (maxMv : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentDied pred minCount)) incEmb))])
    (hpredFalse : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = false)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.soulshiftTrigger maxMv).pattern) = 0 := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentDied pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
        cause))
      (some (KeywordAbility.soulshiftTrigger maxMv).pattern) = false := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, KeywordAbility.soulshiftTrigger,
      TriggerPattern.thisDies, TriggerPattern.permanentDies, hpredFalse]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.soulshiftTrigger maxMv).pattern)
    sc extra (some (.permanentDied pred minCount)) incEmb hsrcBf hperms hstat hev hnoEff

/-- CR 603.2d / CR 702.46a: A leaves-the-battlefield trigger doubler static adds at least `extra`
extra copies to Soulshift when `!before.phasedOut` and `pred` holds on `before`. -/
theorem extraTriggerCopies_soulshift_ltbDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (incEmb : Bool) (maxMv : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentLeftBattlefield pred)) incEmb))])
    (hph : before.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.soulshiftTrigger maxMv).pattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentLeftBattlefield pred))
      (some (GameEvent.rules turn
        (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
        cause))
      (some (KeywordAbility.soulshiftTrigger maxMv).pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.soulshiftTrigger maxMv).pattern)
    sc extra (some (.permanentLeftBattlefield pred)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.46a: An event-agnostic permanent trigger doubler static adds at least
`extra` extra copies for Soulshift. -/
theorem extraTriggerCopies_soulshift_unfilteredDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    causeEv? matchedPat? sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.46a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect adds at least `extra` copies to `g.extraTriggerCopies` for a battlefield permanent. -/
theorem extraTriggerCopies_soulshift_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.46a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game. -/
theorem enqueueWaitingTriggers_departed_noop_ss (g : Game) (wts : Array WaitingTrigger)
    (hdep : ∀ wt ∈ wts, g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers wts = g := by
  unfold enqueueWaitingTriggers
  have hemp : (wts.filter (fun wt => g.stillInGame wt.controller)).isEmpty = true := by
    rw [Array.isEmpty_iff]
    apply Array.ext'
    rw [Array.toList_filter]
    exact List.filter_eq_nil_iff.mpr fun wt hwt => by
      simp [hdep wt (Array.mem_toList_iff.mp hwt)]
  simp [hemp]

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` iff it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_ss (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_ss (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_ss]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-! ### 8. CR 702.46a / CR 108.2 / CR 108.2b / CR 111.6 / CR 115.1d / CR 202.3d–e / CR 205.3m / CR 308.2 / CR 404.1 / CR 603.3d / CR 604.3 / CR 608.2b / CR 700.13 / CR 702.11b,16b,18a,73a / CR 707.10 / CR 709.4b / CR 712.6a / CR 716.4 / CR 800.4a / CR 810.5 — Graveyard Spirit-Card Targeting, Off-Stack MV, Non-Crime & CR 608.2b Fizzle -/

/-- CR 702.46a: Evaluating `soulshiftTargetPred maxMv` on a live object `o` under any `env` with
`env.lookBackState? = none` reduces directly to
`g.hasSubtype o .spirit && decide (g.objectManaValue o ≤ maxMv)`. -/
theorem evalObjectPred_soulshiftTargetPred (g : Game) (env : EvalEnv) (o : GameObject)
    (maxMv : Nat) (hlb : env.lookBackState? = none) :
    EvalExpr.evalObjectPred g env (.live o) (KeywordAbility.soulshiftTargetPred maxMv) =
      (g.hasSubtype o .spirit && decide (g.objectManaValue o ≤ maxMv)) := by
  have hst : EvalExpr.boardState g env = g := by
    unfold EvalExpr.boardState
    simp [hlb]
  unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel
    KeywordAbility.soulshiftTargetPred
  rw [EvalExpr.evalObjectPredFuel.eq_def]
  change (#[ObjectPred.hasSubtype (.literal .spirit),
      ObjectPred.stat .manaValue .le (.const (Int.ofNat maxMv))].all
    (fun q => EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o) q {} 4095)) = _
  rw [Array.all_eq_not_any_not, ← Array.any_toList]
  have htoList : (#[ObjectPred.hasSubtype (.literal .spirit),
      ObjectPred.stat .manaValue .le (.const (Int.ofNat maxMv))]).toList =
      [ObjectPred.hasSubtype (.literal .spirit),
       ObjectPred.stat .manaValue .le (.const (Int.ofNat maxMv))] := rfl
  rw [htoList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or, Bool.not_not]
  have h1 : EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o)
      (.hasSubtype (.literal .spirit)) {} 4095 = g.hasSubtype o .spirit := by
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    change EvalExpr.evalObjectPredLeaf EvalExpr.fullOps g env (EvalExpr.boardState g env)
      (.live o) {} (.hasSubtype (.literal .spirit)) = _
    rw [hst]
    rfl
  have h2 : EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o)
      (.stat .manaValue .le (.const (Int.ofNat maxMv))) {} 4095 =
      decide (g.objectManaValue o ≤ maxMv) := by
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    change (match EvalExpr.viewStatWith? EvalExpr.fullOps (EvalExpr.boardState g env) (.live o) .manaValue with
      | some lhs => CmpOp.le.eval lhs
          (EvalExpr.evalValueFuel { EvalExpr.fullOps with candidateView? := some (.live o) } g env
            (.const (Int.ofNat maxMv)) 4094)
      | none => false) = _
    have hval : EvalExpr.evalValueFuel { EvalExpr.fullOps with candidateView? := some (.live o) } g env
        (.const (Int.ofNat maxMv)) 4094 = Int.ofNat maxMv := by
      rw [EvalExpr.evalValueFuel.eq_def]
      rfl
    rw [hst, hval]
    change decide (Int.ofNat (g.objectManaValue o) ≤ Int.ofNat maxMv) =
      decide (g.objectManaValue o ≤ maxMv)
    by_cases h : g.objectManaValue o ≤ maxMv
    · simp [h]
    · simp [h]
  rw [h1, h2]

/-- Exact membership characterization of `Game.legalGraveyardCardTargets`. -/
theorem mem_legalGraveyardCardTargets_iff_ss (g : Game) (p : PlayerId) (pred : GameObject → Bool)
    (t : Target) :
    t ∈ g.legalGraveyardCardTargets p pred ↔
      ∃ pl id o,
        g.findPlayer? p = some pl ∧
        id ∈ pl.graveyard ∧
        g.findObject? id = some o ∧
        isDiscardableCard o = true ∧
        pred o = true ∧
        t = Target.card o.id := by
  unfold legalGraveyardCardTargets
  cases hpl : g.findPlayer? p with
  | none =>
    simp only [Option.map_none, Option.getD_none, Array.filterMap_empty]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨_, _, _, hnone, _⟩; cases hnone
  | some pl =>
    simp only [Option.map_some, Option.getD_some]
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    constructor
    · rintro ⟨id, hid, hsome⟩
      cases hobj : g.findObject? id with
      | none => simp [hobj] at hsome
      | some o =>
        simp only [hobj] at hsome
        split at hsome
        · rename_i hc
          injection hsome with ht
          have ⟨hd, hp⟩ := Bool.and_eq_true_iff.mp hc
          exact ⟨pl, id, o, rfl, Array.mem_toList_iff.mp hid, hobj, hd, hp, ht.symm⟩
        · exact nomatch hsome
    · rintro ⟨pl', id, o, hpl', hid, hobj, hd, hp, rfl⟩
      injection hpl' with hEq
      subst hEq
      refine ⟨id, Array.mem_toList_iff.mpr hid, ?_⟩
      simp [hobj, hd, hp]

private theorem mem_foldl_pushUniqueTarget_iff (acc xs : Array Target) (t : Target) :
    t ∈ xs.foldl (fun a x => if a.contains x then a else a.push x) acc ↔
      t ∈ acc ∨ t ∈ xs := by
  rw [← Array.foldl_toList, ← Array.mem_toList_iff (xs := xs)]
  suffices ∀ (l : List Target) (a : Array Target),
      t ∈ l.foldl (fun a x => if a.contains x then a else a.push x) a ↔ t ∈ a ∨ t ∈ l from
    this xs.toList acc
  intro l
  induction l with
  | nil => intro a; simp
  | cons x rest ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hc : a.contains x = true
    · have hmem : x ∈ a := by
        rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true] at hc
        rcases hc with ⟨y, hy, hbeq⟩
        rw [beq_iff_eq] at hbeq
        subst hbeq
        exact Array.mem_toList_iff.mp hy
      simp only [hc, ↓reduceIte]
      constructor
      · rintro (ha | hr)
        · exact Or.inl ha
        · exact Or.inr (Or.inr hr)
      · rintro (ha | rfl | hr)
        · exact Or.inl ha
        · exact Or.inl hmem
        · exact Or.inr hr
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.mem_push]
      constructor
      · rintro ((ha | rfl) | hr)
        · exact Or.inl ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hr)
      · rintro (ha | rfl | hr)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hr

private theorem mem_foldl_append_gy_targets_iff (g : Game) (pred : GameObject → Bool)
    (owners : List PlayerId) (acc : Array Target) (t : Target) :
    t ∈ owners.foldl (fun a pid => a ++ g.legalGraveyardCardTargets pid pred) acc ↔
      t ∈ acc ∨ ∃ pid ∈ owners, t ∈ g.legalGraveyardCardTargets pid pred := by
  induction owners generalizing acc with
  | nil => simp
  | cons pid rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, Array.mem_append]
    constructor
    · rintro ((ha | hp) | ⟨q, hq, ht⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨pid, Or.inl rfl, hp⟩
      · exact Or.inr ⟨q, Or.inr hq, ht⟩
    · rintro (ha | ⟨q, rfl | hq, ht⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ht)
      · exact Or.inr ⟨q, hq, ht⟩

private theorem matchesPlayerFilter_you_eq (g : Game) (env : EvalEnv) (pid : PlayerId)
    (hlb : env.lookBackState? = none) :
    EvalExpr.matchesPlayerFilter g env .you pid = (g.stillInGame pid && (pid == env.controller)) := by
  have hst : EvalExpr.boardState g env = g := by
    unfold EvalExpr.boardState
    simp [hlb]
  unfold EvalExpr.matchesPlayerFilter EvalExpr.matchesPlayerFilterWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
  change ((false || (EvalExpr.boardState g env).stillInGame pid) &&
    EvalExpr.matchesPlayerRelation (EvalExpr.boardState g env) env .you pid false &&
    EvalExpr.evalPlayerPredFuel EvalExpr.fullOps g env pid .any false 4095) = _
  have hpred : EvalExpr.evalPlayerPredFuel EvalExpr.fullOps g env pid .any false 4095 =
      (if !false && !(EvalExpr.boardState g env).stillInGame pid then false else true) := by
    rw [EvalExpr.evalPlayerPredFuel.eq_def]
    rfl
  rw [hpred, hst]
  unfold EvalExpr.matchesPlayerRelation
  cases g.stillInGame pid <;> simp

/-- CR 702.46a / CR 108.2 / CR 108.2b / CR 111.6 / CR 115.1d / CR 404.1 / CR 603.3d / CR 707.10 /
CR 810.5: Exact membership characterization of `Game.legalTargetsForDomain` on
`soulshiftTargetDomain maxMv`. -/
theorem mem_legalTargetsForDomain_soulshift_iff (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) (t : Target) :
    t ∈ g.legalTargetsForDomain ctrl (KeywordAbility.soulshiftTargetDomain maxMv)
        sourceId stackSelfId priorTargetSlots chosenXOverride ↔
      g.stillInGame ctrl = true ∧
      (∃ pl ∈ g.livingPlayers, pl.id = ctrl) ∧
      ∃ pl id o,
        g.findPlayer? ctrl = some pl ∧
        id ∈ pl.graveyard ∧
        g.findObject? id = some o ∧
        isDiscardableCard o = true ∧
        g.hasSubtype o .spirit = true ∧
        g.objectManaValue o ≤ maxMv ∧
        g.cardCanBeTargetedBy ctrl o sourceId = true ∧
        t = Target.card o.id := by
  unfold legalTargetsForDomain
  dsimp only [KeywordAbility.soulshiftTargetDomain]
  have hfoldEq :
      ∀ (env : EvalEnv), env.controller = ctrl → env.lookBackState? = none →
        ((t ∈ ((#[ZoneKind.graveyard]).foldl (fun acc zk =>
          (match zk with
            | .graveyard =>
              ((g.livingPlayers.filter fun (pl : Player) =>
                  EvalExpr.matchesPlayerFilter g env .you pl.id).map (fun (pl : Player) => pl.id)).foldl
                (fun a pid =>
                  a ++ g.legalGraveyardCardTargets pid (fun o =>
                    EvalExpr.evalObjectPred g env (.live o) (KeywordAbility.soulshiftTargetPred maxMv) &&
                      g.cardCanBeTargetedBy ctrl o sourceId))
                #[]
            | _ => #[]).foldl (fun a x => if a.contains x then a else a.push x) acc) #[])) ↔
          (g.stillInGame ctrl = true ∧
           (∃ pl ∈ g.livingPlayers, pl.id = ctrl) ∧
           ∃ pl id o,
             g.findPlayer? ctrl = some pl ∧
             id ∈ pl.graveyard ∧
             g.findObject? id = some o ∧
             isDiscardableCard o = true ∧
             g.hasSubtype o .spirit = true ∧
             g.objectManaValue o ≤ maxMv ∧
             g.cardCanBeTargetedBy ctrl o sourceId = true ∧
             t = Target.card o.id)) := by
    intro env hctrl hlb
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mem_foldl_pushUniqueTarget_iff]
    simp only [Array.not_mem_empty, false_or]
    rw [← Array.foldl_toList, mem_foldl_append_gy_targets_iff]
    simp only [Array.not_mem_empty, false_or]
    constructor
    · rintro ⟨pid, hpid, hmem⟩
      rw [Array.toList_map, List.mem_map] at hpid
      rcases hpid with ⟨plLiv, hplFilt, rfl⟩
      rw [Array.toList_filter, List.mem_filter] at hplFilt
      have hpf := hplFilt.2
      rw [matchesPlayerFilter_you_eq g env plLiv.id hlb, hctrl, Bool.and_eq_true, beq_iff_eq] at hpf
      have hpidEq : plLiv.id = ctrl := hpf.2
      have hstill : g.stillInGame ctrl = true := by rw [← hpidEq]; exact hpf.1
      have hliv : ∃ pl ∈ g.livingPlayers, pl.id = ctrl :=
        ⟨plLiv, Array.mem_toList_iff.mp hplFilt.1, hpidEq⟩
      rw [hpidEq, mem_legalGraveyardCardTargets_iff_ss] at hmem
      rcases hmem with ⟨pl, id, o, hpl, hid, hobj, hd, hpred, ht⟩
      rw [Bool.and_eq_true, evalObjectPred_soulshiftTargetPred g env o maxMv hlb, Bool.and_eq_true,
        decide_eq_true_iff] at hpred
      exact ⟨hstill, hliv, pl, id, o, hpl, hid, hobj, hd, hpred.1.1, hpred.1.2, hpred.2, ht⟩
    · rintro ⟨hstill, ⟨plLiv, hliv, hpidEq⟩, pl, id, o, hpl, hid, hobj, hd, hsp, hmv, hcan, ht⟩
      refine ⟨ctrl, ?_, ?_⟩
      · rw [Array.toList_map, List.mem_map]
        refine ⟨plLiv, ?_, hpidEq⟩
        rw [Array.toList_filter, List.mem_filter]
        refine ⟨Array.mem_toList_iff.mpr hliv, ?_⟩
        rw [matchesPlayerFilter_you_eq g env plLiv.id hlb, hpidEq, hctrl, hstill]
        simp
      · rw [mem_legalGraveyardCardTargets_iff_ss]
        refine ⟨pl, id, o, hpl, hid, hobj, hd, ?_, ht⟩
        rw [Bool.and_eq_true, evalObjectPred_soulshiftTargetPred g env o maxMv hlb, Bool.and_eq_true,
          decide_eq_true_iff]
        exact ⟨⟨hsp, hmv⟩, hcan⟩
  exact hfoldEq _ rfl rfl

/-- `expandForEachSpec` is the identity on `soulshiftTargetSpec maxMv`. -/
theorem expandForEachSpec_soulshift (g : Game) (p : PlayerId) (maxMv : Nat)
    (allowsZero : Bool) (stackObjId sourceId : Option ObjectId) :
    g.expandForEachSpec p (KeywordAbility.soulshiftTargetSpec maxMv) allowsZero stackObjId sourceId =
      KeywordAbility.soulshiftTargetSpec maxMv := by
  unfold expandForEachSpec KeywordAbility.soulshiftTargetSpec TargetSpec.ofDomain TargetSpec.single
  simp

/-- `pruneInactiveOnlyIfSpec` is the identity on `soulshiftTargetSpec maxMv`. -/
theorem pruneInactiveOnlyIfSpec_soulshift (g : Game) (caster : PlayerId) (maxMv : Nat)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat) :
    g.pruneInactiveOnlyIfSpec caster (KeywordAbility.soulshiftTargetSpec maxMv)
        sourceId stackSelfId chosenXOverride =
      KeywordAbility.soulshiftTargetSpec maxMv := by
  unfold pruneInactiveOnlyIfSpec KeywordAbility.soulshiftTargetSpec TargetSpec.ofDomain
    TargetSpec.single
  simp

/-- CR 702.46a / CR 115.1d / CR 603.3d: `Game.legalTriggerTargets` for `soulshiftTrigger maxMv`
reduces directly to `Game.legalTargetsForDomain` on `soulshiftTargetDomain maxMv`. -/
theorem legalTriggerTargets_soulshift_eq_domain (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId stackSelfId : Option ObjectId) :
    g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId =
      g.legalTargetsForDomain ctrl (KeywordAbility.soulshiftTargetDomain maxMv)
        sourceId stackSelfId #[] none := by
  have hts : (KeywordAbility.soulshiftTrigger maxMv).targetSpec =
      KeywordAbility.soulshiftTargetSpec maxMv := rfl
  unfold legalTriggerTargets
  rw [hts]
  unfold legalTargetsForSpec
  dsimp only
  rw [expandForEachSpec_soulshift, pruneInactiveOnlyIfSpec_soulshift]
  dsimp only [KeywordAbility.soulshiftTargetSpec, TargetSpec.ofDomain, TargetSpec.single,
    TargetSlot.minCount, CountRange.minCount]
  have hslot : g.legalTargetsForSlot ctrl
      { domain := KeywordAbility.soulshiftTargetDomain maxMv, count := .exact 1 }
      sourceId stackSelfId #[] none =
      g.legalTargetsForDomain ctrl (KeywordAbility.soulshiftTargetDomain maxMv)
        sourceId stackSelfId #[] none := by
    unfold legalTargetsForSlot effectiveSlotDomain
    rfl
  rw [hslot]
  let cands := g.legalTargetsForDomain ctrl (KeywordAbility.soulshiftTargetDomain maxMv)
    sourceId stackSelfId #[] none
  change (if (1 : Nat) ≤ 1 then (if (1 == 0) || !cands.isEmpty then cands else #[]) else _) = cands
  cases hemp : cands.isEmpty with
  | false => simp
  | true =>
    simp [Array.isEmpty_iff.mp hemp]

/-- CR 702.46a / CR 108.2 / CR 108.2b / CR 111.6 / CR 115.1d / CR 404.1 / CR 603.3d / CR 707.10 /
CR 810.5: Exact membership characterization of `Game.legalTriggerTargets` for `soulshiftTrigger maxMv`
— a target `t` is legal iff `ctrl` is living (`g.stillInGame ctrl = true` and present in `g.livingPlayers`)
and `t = Target.card o.id` for a non-token (CR 108.2b / CR 111.6), non-copy (CR 108.2 / CR 707.10)
card `o` in `ctrl`'s own graveyard that has the `Spirit` subtype and mana value `≤ maxMv`. -/
theorem mem_legalTriggerTargets_soulshift_iff (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId stackSelfId : Option ObjectId) (t : Target) :
    t ∈ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId ↔
      g.stillInGame ctrl = true ∧
      (∃ pl ∈ g.livingPlayers, pl.id = ctrl) ∧
      ∃ pl id o,
        g.findPlayer? ctrl = some pl ∧
        id ∈ pl.graveyard ∧
        g.findObject? id = some o ∧
        isDiscardableCard o = true ∧
        g.hasSubtype o .spirit = true ∧
        g.objectManaValue o ≤ maxMv ∧
        g.cardCanBeTargetedBy ctrl o sourceId = true ∧
        t = Target.card o.id := by
  rw [legalTriggerTargets_soulshift_eq_domain]
  exact mem_legalTargetsForDomain_soulshift_iff g ctrl maxMv sourceId stackSelfId #[] none t

/-- CR 800.4a / CR 702.46a: A player who is no longer in the game (`g.stillInGame ctrl = false`)
has zero legal Soulshift targets. -/
theorem legalTriggerTargets_soulshift_departed_empty (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (hdep : g.stillInGame ctrl = false) :
    g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId = #[] := by
  apply Array.isEmpty_iff.mp
  cases h : (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
      sourceId stackSelfId).isEmpty with
  | true => rfl
  | false =>
    have hpos : 0 < (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
        sourceId stackSelfId).size := by
      have hne : (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
          sourceId stackSelfId).size ≠ 0 := fun hz => by
        rw [Array.isEmpty_iff_size_eq_zero.mpr hz] at h
        exact Bool.noConfusion h
      omega
    have hmem := Array.getElem_mem hpos
    rw [mem_legalTriggerTargets_soulshift_iff] at hmem
    rw [hdep] at hmem
    exact Bool.noConfusion hmem.1

/-- CR 702.46a: Soulshift never targets a battlefield permanent (`Target.permanent`) or a player
(`Target.player`). -/
theorem not_mem_legalTriggerTargets_soulshift_nonCard (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (oid : ObjectId) (pid : PlayerId) :
    Target.permanent oid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId ∧
    Target.player pid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  constructor
  · intro h
    rw [mem_legalTriggerTargets_soulshift_iff] at h
    rcases h.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, ht⟩
    cases ht
  · intro h
    rw [mem_legalTriggerTargets_soulshift_iff] at h
    rcases h.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, ht⟩
    cases ht

/-- CR 108.2b / CR 111.6 / CR 702.46a: A token (`o.printed.isToken = true`) in a graveyard is not a
card (`isDiscardableCard o = false`) and is excluded from Soulshift targets. -/
theorem not_mem_legalTriggerTargets_soulshift_token (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (htok : ∀ id o, g.findObject? id = some o → o.id = tid → o.printed.isToken = true) :
    Target.card tid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  intro h
  rw [mem_legalTriggerTargets_soulshift_iff] at h
  rcases h.2.2 with ⟨_, id, o, _, _, hobj, hdisc, _, _, _, ht⟩
  injection ht with hid
  have ht1 : o.printed.isToken = true := htok id o hobj hid.symm
  simp [isDiscardableCard, ht1] at hdisc

/-- CR 108.2 / CR 707.10 / CR 702.46a: A copy (`o.isCopy = true`) is not a card
(`isDiscardableCard o = false`) and is excluded from Soulshift targets. -/
theorem not_mem_legalTriggerTargets_soulshift_copy (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hcopy : ∀ id o, g.findObject? id = some o → o.id = tid → o.isCopy = true) :
    Target.card tid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  intro h
  rw [mem_legalTriggerTargets_soulshift_iff] at h
  rcases h.2.2 with ⟨_, id, o, _, _, hobj, hdisc, _, _, _, ht⟩
  injection ht with hid
  have hc1 : o.isCopy = true := hcopy id o hobj hid.symm
  simp [isDiscardableCard, hc1] at hdisc

/-- CR 702.46a: A graveyard card without the `Spirit` subtype (`g.hasSubtype o .spirit = false`)
cannot be targeted by Soulshift. -/
theorem not_mem_legalTriggerTargets_soulshift_nonSpirit (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hnonSp : ∀ id o, g.findObject? id = some o → o.id = tid → g.hasSubtype o .spirit = false) :
    Target.card tid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  intro h
  rw [mem_legalTriggerTargets_soulshift_iff] at h
  rcases h.2.2 with ⟨_, id, o, _, _, hobj, _, hsp, _, _, ht⟩
  injection ht with hid
  rw [hnonSp id o hobj hid.symm] at hsp
  exact Bool.noConfusion hsp

/-- CR 702.46a: A graveyard Spirit card whose mana value exceeds `maxMv` (`maxMv < g.objectManaValue o`)
cannot be targeted by `Soulshift maxMv` (in particular, `Soulshift 0` rejects every card with
mana value `≥ 1`). -/
theorem not_mem_legalTriggerTargets_soulshift_mv_gt (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hgt : ∀ id o, g.findObject? id = some o → o.id = tid → maxMv < g.objectManaValue o) :
    Target.card tid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  intro h
  rw [mem_legalTriggerTargets_soulshift_iff] at h
  rcases h.2.2 with ⟨_, id, o, _, _, hobj, _, _, hle, _, ht⟩
  injection ht with hid
  have hstrict := hgt id o hobj hid.symm
  omega

/-- CR 702.46a: Monotonicity of legal Soulshift targets in `maxMv`: if `m₁ ≤ m₂`, every legal
target for `Soulshift m₁` is also a legal target for `Soulshift m₂`. -/
theorem legalTriggerTargets_soulshift_mono (g : Game) (ctrl : PlayerId) {m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    {t : Target}
    (hmem : t ∈ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger m₁) sourceId stackSelfId) :
    t ∈ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger m₂) sourceId stackSelfId := by
  rw [mem_legalTriggerTargets_soulshift_iff] at hmem ⊢
  rcases hmem with ⟨hstill, hliv, pl, id, o, hpl, hid, hobj, hd, hsp, hmv, hcan, ht⟩
  exact ⟨hstill, hliv, pl, id, o, hpl, hid, hobj, hd, hsp, Nat.le_trans hmv hle, hcan, ht⟩

/-- CR 702.46a / CR 702.11b / CR 702.16b / CR 702.18a: Shroud, Hexproof, and Protection do not
prevent targeting a Spirit card in your graveyard (`legalGraveyardCardTargets` never invokes
`canBeTargetedBy`). Applies equally to self-targeting when the dying Spirit card itself is in
`ctrl`'s graveyard with mana value `≤ maxMv` (CR 603.3d) and to `Soulshift 0` on MV-0 Spirits. -/
theorem mem_legalTriggerTargets_soulshift_of_graveyard_spirit (g : Game) (ctrl : PlayerId)
    (maxMv : Nat) (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (plLiv pl : Player) (id : ObjectId) (o : GameObject)
    (hstill : g.stillInGame ctrl = true)
    (hliv : plLiv ∈ g.livingPlayers) (hlivId : plLiv.id = ctrl)
    (hpl : g.findPlayer? ctrl = some pl)
    (hgy : id ∈ pl.graveyard)
    (hobj : g.findObject? id = some o)
    (hdisc : isDiscardableCard o = true)
    (hsp : g.hasSubtype o .spirit = true)
    (hmv : g.objectManaValue o ≤ maxMv)
    (hcan : g.cardCanBeTargetedBy ctrl o sourceId = true) :
    Target.card o.id ∈
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  rw [mem_legalTriggerTargets_soulshift_iff]
  exact ⟨hstill, ⟨plLiv, hliv, hlivId⟩, pl, id, o, hpl, hgy, hobj, hdisc, hsp, hmv, hcan, rfl⟩

/-- CR 205.3m / CR 702.46a: `CardSubtype.spirit` is a valid `CardSubtype`. -/
theorem spirit_valid : CardSubtype.spirit.Valid :=
  CardSubtype.ofName_valid "Spirit" (by decide)

/-- CR 702.73a / CR 604.3 / CR 308.2 / CR 702.46a: Any face-up non-LKI Changeling creature or
Kindred card in `ctrl`'s graveyard with mana value `≤ maxMv` (and no active Layer-1 copy or
non-battlefield creature-type-overriding peer effect) has subtype `Spirit` in the graveyard and is a
legal Soulshift target. -/
theorem mem_legalTriggerTargets_soulshift_of_graveyard_changeling (g : Game) (ctrl : PlayerId)
    (maxMv : Nat) (sourceId stackSelfId : Option ObjectId)
    (plLiv pl : Player) (id : ObjectId) (o : GameObject) (gyOwner : PlayerId)
    (hstill : g.stillInGame ctrl = true)
    (hliv : plLiv ∈ g.livingPlayers) (hlivId : plLiv.id = ctrl)
    (hpl : g.findPlayer? ctrl = some pl)
    (hgy : id ∈ pl.graveyard)
    (hobj : g.findObject? id = some o)
    (hzone : o.zone = .graveyard gyOwner)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hdisc : isDiscardableCard o = true)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hch : o.printed.hasSimpleKeyword .changeling = true)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hnoSet : (g.nonBfPeerCreatureSubtypeEntries o).any (fun e => e.2.2.1) = false)
    (hspCr : CardSubtype.spirit.isCreatureType = true)
    (hmv : g.objectManaValue o ≤ maxMv)
    (hcan : g.cardCanBeTargetedBy ctrl o sourceId = true) :
    Target.card o.id ∈
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  have hnb : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    simp [hzone]
  have hnotBf : o.zone ≠ .battlefield := by
    rw [hzone]
    intro h
    cases h
  have hsp : g.hasSubtype o .spirit = true :=
    hasSubtype_nonBattlefield_of_printed_changeling g o .spirit hlki hnb hfd hnoCopy
      (Or.inl hnotBf) hch htype hnoSet spirit_valid hspCr
  exact mem_legalTriggerTargets_soulshift_of_graveyard_spirit g ctrl maxMv sourceId stackSelfId
    plLiv pl id o hstill hliv hlivId hpl hgy hobj hdisc hsp hmv hcan

private theorem mem_foldl_pushDedup_of_mem_acc_ss {α : Type} [BEq α] (x : α) (acc xs : Array α)
    (hx : x ∈ acc) :
    x ∈ xs.foldl (fun a y => if a.contains y then a else a.push y) acc := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing acc with
  | nil => exact hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hx
    · exact Array.mem_push.mpr (Or.inl hx)

/-- CR 308.2 / CR 205.3m / CR 702.46a: A face-up non-LKI noncreature Kindred Spirit card in a
graveyard (with no printed static abilities, no Layer-3 text changes, and no active Layer-1 copy
effects) retains its `Spirit` subtype under Layer 4 (`g.hasSubtype o .spirit = true`), independently
of battlefield creature-type peer modifiers. -/
theorem hasSubtype_graveyard_noncreature_kindred_spirit (g : Game) (o : GameObject)
    (gyOwner : PlayerId)
    (hzone : o.zone = .graveyard gyOwner)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoStat : o.printed.staticAbilities = #[])
    (hnoTc : g.evalLayer3 o = #[])
    (hkindred : o.printed.types.contains .kindred = true)
    (hnonCr : o.printed.types.contains .creature = false)
    (hspirit : o.printed.subtypes.contains .spirit = true) :
    g.hasSubtype o .spirit = true := by
  have hnb : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    simp [hzone]
  have hnotBf : (o.zone == .battlefield) = false := by
    rw [hzone]; rfl
  have hnotBestow : isBestowAura o = false := by
    unfold isBestowAura
    simp [hzone]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues isFaceDownExiled
    simp [hlki, hfd, hnoCopy, hzone]
  have hfb : g.fastBaseCard g.layerSummary.hasCopy o = o.printed := by
    rw [hnoCopy]
    unfold fastBaseCard
    simp [hnotBf, hbc]
  have hsubsNonEmpty : o.printed.subtypes.isEmpty = false := by
    cases h : o.printed.subtypes.isEmpty with
    | false => rfl
    | true =>
      have hemp := Array.isEmpty_iff.mp h
      rw [hemp] at hspirit
      simp at hspirit
  have hspMem : CardSubtype.spirit ∈ o.printed.subtypes := Array.contains_iff_mem.mp hspirit
  have hl4Types : (g.evalLayer4NonBattlefield o).types = o.printed.types := by
    unfold evalLayer4NonBattlefield
    simp [hbc, hnoTc, hnoStat, hnotBestow]
  have hl4Sp : CardSubtype.spirit ∈ (g.evalLayer4NonBattlefield o).subtypes := by
    unfold evalLayer4NonBattlefield
    simp only [hbc, hnoTc, hnoStat, hnotBestow, hkindred, hnonCr, Array.isEmpty_empty,
      Bool.or_true, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Array.foldl_empty, Array.any_empty]
    split
    · exact mem_foldl_pushDedup_of_mem_acc_ss .spirit o.printed.subtypes
        CardSubtype.allCreatureSubtypes hspMem
    · exact hspMem
  have hsubsCont : (g.subtypes o).contains .spirit = true := by
    have hnotSt : (o.zone == .stack) = false := by rw [hzone]; rfl
    unfold subtypes evalLayer4 evalLayer4Full evalLayer4NonBattlefieldWithPeers
      applyNonBfPeerCreatureSubtypeMods
    simp only [hlki, hnb, hnotSt, Bool.false_and, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hl4Types, hnonCr]
    apply Array.contains_iff_mem.mpr
    by_cases hland : ((if (g.nonBfPeerAddedNonCreatureTypes o o.printed.types).isEmpty then
        o.printed.types
      else
        (g.nonBfPeerAddedNonCreatureTypes o o.printed.types).foldl
          (fun a x => if a.contains x then a else a.push x) o.printed.types).contains .land) = true
    · simp only [hland, ↓reduceIte]
      split
      · exact hl4Sp
      · exact mem_foldl_pushDedup_of_mem_acc_ss CardSubtype.spirit _ _ hl4Sp
    · simp only [hland]
      exact hl4Sp
  unfold hasSubtype
  simp only [hlki, hnotBestow, hnb, hfb, hsubsNonEmpty, Bool.false_eq_true, Bool.not_false,
    Bool.false_and, ↓reduceIte, hsubsCont]

/-- CR 308.2 / CR 205.3m / CR 702.46a: A noncreature Kindred Spirit card in `ctrl`'s graveyard with
mana value `≤ maxMv` is a legal Soulshift target. -/
theorem mem_legalTriggerTargets_soulshift_of_graveyard_noncreature_kindred_spirit (g : Game)
    (ctrl : PlayerId) (maxMv : Nat) (sourceId stackSelfId : Option ObjectId)
    (plLiv pl : Player) (id : ObjectId) (o : GameObject) (gyOwner : PlayerId)
    (hstill : g.stillInGame ctrl = true)
    (hliv : plLiv ∈ g.livingPlayers) (hlivId : plLiv.id = ctrl)
    (hpl : g.findPlayer? ctrl = some pl)
    (hgy : id ∈ pl.graveyard)
    (hobj : g.findObject? id = some o)
    (hzone : o.zone = .graveyard gyOwner)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hdisc : isDiscardableCard o = true)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoStat : o.printed.staticAbilities = #[])
    (hnoTc : g.evalLayer3 o = #[])
    (hkindred : o.printed.types.contains .kindred = true)
    (hnonCr : o.printed.types.contains .creature = false)
    (hspirit : o.printed.subtypes.contains .spirit = true)
    (hmv : g.objectManaValue o ≤ maxMv)
    (hcan : g.cardCanBeTargetedBy ctrl o sourceId = true) :
    Target.card o.id ∈
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId :=
  mem_legalTriggerTargets_soulshift_of_graveyard_spirit g ctrl maxMv sourceId stackSelfId
    plLiv pl id o hstill hliv hlivId hpl hgy hobj hdisc
    (hasSubtype_graveyard_noncreature_kindred_spirit g o gyOwner hzone hlki hfd hnoCopy
      hnoStat hnoTc hkindred hnonCr hspirit)
    hmv hcan

/-- CR 404.1 / CR 810.5 / CR 702.46a: Soulshift checks ONLY `ctrl`'s own graveyard (`findPlayer? ctrl`);
a card not present in `ctrl`'s graveyard (for example, in an opponent's or Two-Headed Giant
teammate's graveyard) is never a legal Soulshift target. -/
theorem not_mem_legalTriggerTargets_soulshift_not_in_ctrl_graveyard (g : Game) (ctrl : PlayerId)
    (maxMv : Nat) (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (tid : ObjectId)
    (hnotGy : ∀ pl, g.findPlayer? ctrl = some pl →
      ∀ id ∈ pl.graveyard, ∀ o, g.findObject? id = some o → o.id ≠ tid) :
    Target.card tid ∉
      g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  intro h
  rw [mem_legalTriggerTargets_soulshift_iff] at h
  rcases h.2.2 with ⟨pl, id, o, hpl, hgy, hobj, _, _, _, _, ht⟩
  injection ht with hid
  exact hnotGy pl hpl id hgy o hobj hid.symm

/-- CR 700.13 / CR 702.46a: Targeting a card in your own graveyard with Soulshift does NOT commit a
crime (`Game.targetCommitsCrime ctrl (Target.card oid) = false`). -/
theorem targetCommitsCrime_soulshift_own_graveyard_false (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject)
    (hobj : g.findObject? oid = some o)
    (hzone : o.zone = .graveyard ctrl) :
    g.targetCommitsCrime ctrl (Target.card oid) = false := by
  unfold targetCommitsCrime
  simp [hobj, hzone]

/-- CR 202.3d–e / CR 702.46a / CR 709.4b / CR 712.6a / CR 716.4: In any graveyard (`o.zone = .graveyard p`),
`g.objectManaValue o` delegates to `g.nonStackManaValue o` with `X = 0` (CR 202.3e), and for a
standard non-transformed, non-token, non-LKI graveyard card equals
`(g.copiableValues o).manaCost.manaValue + ((g.copiableValues o).splitFace.map (·.manaCost.manaValue)).getD 0`
(combining split-card halves per CR 202.3d / 709.4b, using front-face characteristics of DFCs per
CR 712.6a, and ignoring Adventure faces per CR 716.4). -/
theorem objectManaValue_graveyard_card (g : Game) (o : GameObject) (p : PlayerId)
    (hzone : o.zone = .graveyard p)
    (hlki : o.isLkiSnapshot = false)
    (htr : o.status.transformed = false)
    (htok : o.printed.isToken = false) :
    g.objectManaValue o =
      (g.copiableValues o).manaCost.manaValue +
        ((g.copiableValues o).splitFace.map (·.manaCost.manaValue)).getD 0 := by
  unfold objectManaValue nonStackManaValue isFaceDownMasked isFaceDownExiled
  simp [hzone, hlki, htr, htok]

/-- CR 202.3e / CR 702.46a: Any `{X}` symbol in a graveyard card's mana cost contributes `0` to
`ManaCost.manaValue`. -/
theorem manaValue_x_symbol_zero :
    ({ symbols := #[ManaSymbol.x] } : ManaCost).manaValue = 0 := rfl

/-- CR 702.46a / CR 115.1d / CR 603.3d: `Game.effectHasEnoughTargets` for `soulshiftTrigger maxMv`
(with `allowFreeX = false`, as on trigger stack entry) is `true` iff `g.legalTriggerTargets` is
non-empty; when empty, the trigger has no legal target and is removed from the stack per CR 603.3d. -/
theorem effectHasEnoughTargets_soulshift_iff (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) :
    g.effectHasEnoughTargets ctrl (KeywordAbility.soulshiftTrigger maxMv).effect
        sourceId stackSelfId false = true ↔
      (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
        sourceId stackSelfId).isEmpty = false := by
  have hexp : g.expandEachOpponentEffect ctrl (KeywordAbility.soulshiftTrigger maxMv).effect
      stackSelfId sourceId = (KeywordAbility.soulshiftTrigger maxMv).effect := by
    unfold expandEachOpponentEffect
    simp [KeywordAbility.soulshiftTrigger, KeywordAbility.soulshiftTargetSpec,
      TargetSpec.ofDomain, TargetSpec.single]
  have hallow : (KeywordAbility.soulshiftTrigger maxMv).effect.allowsZeroTargets = false :=
    (KeywordAbility.soulshiftTargetSpec_properties maxMv).2.2.2.2.2.2
  have hspecAllow : (KeywordAbility.soulshiftTargetSpec maxMv).allowsZero = false :=
    (KeywordAbility.soulshiftTargetSpec_properties maxMv).2.2.2.1
  have hdiv : (KeywordAbility.soulshiftTargetSpec maxMv).dividedDamage? = none := rfl
  have heffSpec : (KeywordAbility.soulshiftTrigger maxMv).effect.effectiveTargetSpec =
      KeywordAbility.soulshiftTargetSpec maxMv := rfl
  have hspecEmpty : (KeywordAbility.soulshiftTargetSpec maxMv).isEmpty = false := rfl
  have hspecMax : (KeywordAbility.soulshiftTargetSpec maxMv).maxTargetCount = 1 := rfl
  unfold effectHasEnoughTargets
  rw [hexp]
  dsimp only
  rw [heffSpec, pruneInactiveOnlyIfSpec_soulshift, hspecEmpty, hspecMax, hdiv, hallow, hspecAllow]
  change (if !(g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId).isEmpty
    then true else false) = true ↔ _
  cases (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId).isEmpty <;>
    simp

private theorem array_filterMap_singleton_ss {α β : Type} (x : α) (f : α → Option β) :
    (#[x] : Array α).filterMap f =
      match f x with
      | some y => #[y]
      | none => #[] := by
  apply Array.ext'
  rw [Array.toList_filterMap]
  cases h : f x <;> simp [h]

/-- CR 702.46a / CR 608.2b: Exact resolution-time target-illegality check for a singleton announced
target `#[t]` on `soulshiftTargetSpec maxMv`: `targetsAllIllegalForSpec` is `true` iff `t` is no
longer in `legalTriggerTargets` (causing the Soulshift trigger to fizzle without offering the
`"you may"` prompt). -/
theorem targetsAllIllegalForSpec_soulshift_singleton_iff (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (t : Target) (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) :
    g.targetsAllIllegalForSpec ctrl (KeywordAbility.soulshiftTargetSpec maxMv) #[t]
        skippedOptionalSlots sourceId stackSelfId = true ↔
      t ∉ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId stackSelfId := by
  unfold targetsAllIllegalForSpec
  have hspecEmpty : (KeywordAbility.soulshiftTargetSpec maxMv).isEmpty = false := rfl
  have htgtsEmpty : (#[t] : Array Target).isEmpty = false := rfl
  have hmulti : (KeywordAbility.soulshiftTargetSpec maxMv).isMultiSlot = false := rfl
  have hgroups : (KeywordAbility.soulshiftTargetSpec maxMv).constraintPosGroups = #[] := by
    unfold KeywordAbility.soulshiftTargetSpec TargetSpec.ofDomain TargetSpec.single
      TargetSpec.constraintPosGroups
    dsimp only
    rw [TargetSpec.constraintPosGroups.goIntra.eq_def]
    simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton]
    rw [TargetSpec.constraintPosGroups.goIntra.eq_def]
    simp
  have hslotAt : ∀ pos, (KeywordAbility.soulshiftTargetSpec maxMv).slotAtPos pos =
      { domain := KeywordAbility.soulshiftTargetDomain maxMv, count := .exact 1 } := by
    intro pos
    have hmc : max 1 (CountRange.exact 1).maxCount = 1 := rfl
    unfold KeywordAbility.soulshiftTargetSpec TargetSpec.ofDomain TargetSpec.single
      TargetSpec.slotAtPos TargetSpec.slotAtPos?
    rw [TargetSpec.slotAtPos?.go.eq_def]
    cases pos with
    | zero =>
      simp [TargetSlot.width, hmc]
    | succ n =>
      have hgt : ¬(n + 1 < 1) := by omega
      simp only [Array.size_singleton, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton,
        TargetSlot.width, hmc, Nat.zero_add, hgt, ↓reduceIte]
      rw [TargetSpec.slotAtPos?.go.eq_def]
      simp
  have hlegalContains :
      ∀ (prior : Array (Array Target)) (x : Target),
        (g.legalTargetsForSlot ctrl
          { domain := KeywordAbility.soulshiftTargetDomain maxMv, count := .exact 1 }
          sourceId stackSelfId prior).contains x =
        (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
          sourceId stackSelfId).contains x := by
    intro prior x
    apply Bool.eq_iff_iff.mpr
    have hmemIff :
        x ∈ g.legalTargetsForSlot ctrl
          { domain := KeywordAbility.soulshiftTargetDomain maxMv, count := .exact 1 }
          sourceId stackSelfId prior ↔
        x ∈ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
          sourceId stackSelfId := by
      have hslot : g.legalTargetsForSlot ctrl
          { domain := KeywordAbility.soulshiftTargetDomain maxMv, count := .exact 1 }
          sourceId stackSelfId prior =
          g.legalTargetsForDomain ctrl (KeywordAbility.soulshiftTargetDomain maxMv)
            sourceId stackSelfId prior none := by
        unfold legalTargetsForSlot effectiveSlotDomain
        rfl
      rw [hslot, mem_legalTargetsForDomain_soulshift_iff, mem_legalTriggerTargets_soulshift_iff]
    simp only [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨y, hy, hEq⟩
      subst hEq
      exact ⟨x, Array.mem_toList_iff.mpr (hmemIff.mp (Array.mem_toList_iff.mp hy)), rfl⟩
    · rintro ⟨y, hy, hEq⟩
      subst hEq
      exact ⟨x, Array.mem_toList_iff.mpr (hmemIff.mpr (Array.mem_toList_iff.mp hy)), rfl⟩
  have hmap : ((#[t] : Array Target).mapIdx fun i x => (i, x)) = #[(0, t)] := rfl
  simp only [hspecEmpty, htgtsEmpty, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hgroups, hmulti, Bool.not_false, Bool.and_false, Bool.false_and,
    Array.foldl_empty, Array.isEmpty_empty, Bool.not_true]
  rw [hmap, array_filterMap_singleton_ss]
  dsimp only
  rw [hslotAt, hlegalContains]
  by_cases hc : (g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
      sourceId stackSelfId).contains t = true
  · have hmem : t ∈ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
        sourceId stackSelfId := by
      rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true] at hc
      rcases hc with ⟨y, hy, hbeq⟩
      rw [beq_iff_eq] at hbeq
      subst hbeq
      exact Array.mem_toList_iff.mp hy
    simp only [hc, ↓reduceIte]
    exact ⟨fun hf => Bool.noConfusion hf, fun hnm => absurd hmem hnm⟩
  · have hnotMem : t ∉ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv)
        sourceId stackSelfId := by
      intro hmem
      apply hc
      rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true]
      exact ⟨t, Array.mem_toList_iff.mpr hmem, beq_self_eq_true t⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty]
    exact ⟨fun _ => hnotMem, fun _ => trivial⟩

/-- CR 702.46a / CR 608.2b: `Game.sequenceAllTargetsIllegal` for `soulshiftTrigger maxMv` on a
singleton target `#[t]` is `true` iff `t` is no longer a legal Soulshift target (causing the
trigger to fizzle without resolving). -/
theorem sequenceAllTargetsIllegal_soulshift_singleton_iff (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (t : Target) (sourceId : Option ObjectId := none) :
    g.sequenceAllTargetsIllegal ctrl (KeywordAbility.soulshiftTrigger maxMv).effect #[t] sourceId =
        true ↔
      t ∉ g.legalTriggerTargets ctrl (KeywordAbility.soulshiftTrigger maxMv) sourceId
        (g.resolvingAbility.orElse (fun _ => g.resolvingSpell)) := by
  unfold sequenceAllTargetsIllegal
  have hreq : (KeywordAbility.soulshiftTrigger maxMv).effect.requiresTarget = true := rfl
  have hallow : (KeywordAbility.soulshiftTrigger maxMv).effect.allowsZeroTargets = false :=
    (KeywordAbility.soulshiftTargetSpec_properties maxMv).2.2.2.2.2.2
  have hspec : (KeywordAbility.soulshiftTrigger maxMv).effect.effectiveTargetSpec =
      KeywordAbility.soulshiftTargetSpec maxMv := rfl
  have hspecAllow : (KeywordAbility.soulshiftTargetSpec maxMv).allowsZero = false :=
    (KeywordAbility.soulshiftTargetSpec_properties maxMv).2.2.2.1
  have hne : (#[t] : Array Target).isEmpty = false := rfl
  simp only [hreq, hallow, hspec, hspecAllow, hne, Bool.or_false, Bool.false_and,
    Bool.not_false, Bool.true_and, Bool.false_or]
  exact targetsAllIllegalForSpec_soulshift_singleton_iff g ctrl maxMv t g.resolvingSkippedSlots
    sourceId (g.resolvingAbility.orElse (fun _ => g.resolvingSpell))

/-- CR 702.46a / CR 608.2b: `Game.sequenceAllTargetsIllegal` returns `true` when `targets = #[]`. -/
theorem sequenceAllTargetsIllegal_soulshift_empty (g : Game) (ctrl : PlayerId) (maxMv : Nat)
    (sourceId : Option ObjectId := none) :
    g.sequenceAllTargetsIllegal ctrl (KeywordAbility.soulshiftTrigger maxMv).effect #[] sourceId =
      true := by
  unfold sequenceAllTargetsIllegal
  have hreq : (KeywordAbility.soulshiftTrigger maxMv).effect.requiresTarget = true := rfl
  have hallow : (KeywordAbility.soulshiftTrigger maxMv).effect.allowsZeroTargets = false :=
    (KeywordAbility.soulshiftTargetSpec_properties maxMv).2.2.2.2.2.2
  have hspec : (KeywordAbility.soulshiftTrigger maxMv).effect.effectiveTargetSpec =
      KeywordAbility.soulshiftTargetSpec maxMv := rfl
  have hspecAllow : (KeywordAbility.soulshiftTargetSpec maxMv).allowsZero = false :=
    (KeywordAbility.soulshiftTargetSpec_properties maxMv).2.2.2.1
  simp [hreq, hallow, hspec, hspecAllow]

/-! ### 9. CR 702.46a / CR 113.7a / CR 400.3 / CR 400.7 / CR 603.3a / CR 603.5 / CR 608.2d / CR 800.4a — Optional `"You May"` Resolution, Accept/Decline Continuations, `execMoveZone`, `returnToHand`, Stack Entry & Zone Reducers -/

private theorem evalPlayer_you_interpEnv_ss (g : Game) (ctx : InterpCtx) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .you =
      if g.stillInGame ctx.controller then #[ctx.controller] else #[] := by
  unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalPlayerFuel.eq_def]
  change EvalExpr.evalPlayerLeaf EvalExpr.fullOps g (interpEnv g ctx)
    (EvalExpr.boardState g (interpEnv g ctx)) .you = _
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx
    rfl
  have hctrl : (interpEnv g ctx).controller = ctx.controller := by
    unfold interpEnv EvalEnv.ofInterpCtx
    rfl
  have hst : EvalExpr.boardState g (interpEnv g ctx) = g := by
    unfold EvalExpr.boardState
    simp [hlb]
  rw [hst]
  unfold EvalExpr.evalPlayerLeaf
  simp [hctrl]

/-- CR 800.4a / CR 702.46a: Executing `(soulshiftTrigger maxMv).effect.body` (`soulshiftBody`)
when `ctx.controller` is no longer in the game (`g.stillInGame ctx.controller = false`) leaves `g`
and the interpreter state unchanged without opening any prompt or moving any card. -/
theorem stepInterpInstr_soulshift_departed (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (maxMv : Nat)
    (hdep : g.stillInGame ctx.controller = false) :
    stepInterpInstr g ctx queue pc stack (KeywordAbility.soulshiftTrigger maxMv).effect.body =
      (g, { ctx, queue, pc, stack }, false) := by
  unfold stepInterpInstr KeywordAbility.soulshiftTrigger KeywordAbility.soulshiftBody
    stepInterpOptional
  dsimp only
  rw [evalPlayer_you_interpEnv_ss, hdep]
  rfl

/-- CR 702.46a / CR 113.7a / CR 603.5: Executing `(soulshiftTrigger maxMv).effect.body`
(`soulshiftBody`) for a living controller (`g.stillInGame ctx.controller = true`) opens a
`Pending.resolutionChoice ctx.controller (.chooseBool ...)` prompt and pushes
`.onBoolChoice soulshiftReturnInstr .noop none 1 none` onto the continuation stack, independently
of whether the dying source permanent is still on the battlefield or in any zone (CR 113.7a). -/
theorem stepInterpInstr_soulshift_live_prompts (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (maxMv : Nat)
    (hlive : g.stillInGame ctx.controller = true) :
    let (g1, st1, early) :=
      stepInterpInstr g ctx queue pc stack (KeywordAbility.soulshiftTrigger maxMv).effect.body
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    early = false ∧
    st1 = { ctx, queue := #[], pc := 0,
            stack := baseStack.push (.onBoolChoice KeywordAbility.soulshiftReturnInstr .noop none 1 none) } ∧
    (∃ guard, g1.pending = .resolutionChoice ctx.controller
      (.chooseBool "may choose whether to resolve the optional effect (accept), or decline"
        none 1 .acceptForAgentUnlessBad .interp ctx.sourceId guard)) := by
  have hfind : (EvalExpr.evalPlayer g (interpEnv g ctx) .you).find? g.stillInGame =
      some ctx.controller := by
    rw [evalPlayer_you_interpEnv_ss, hlive]
    simp [hlive]
  have hopt := stepInterpOptional_noCost_target_returnToHand_live g ctx queue pc stack .you
    ctx.controller 0 hfind
  exact ⟨rfl, hopt.1, hopt.2⟩

/-- CR 702.46a / CR 603.5: Accepting Soulshift's `"you may"` choice (`answer? = some true`) on
`.onBoolChoice soulshiftReturnInstr .noop (some true) 1 none` queues `#[soulshiftReturnInstr]`
without modifying `g`. -/
theorem stepInterpCont_soulshift_accept (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) :
    stepInterpCont g ctx queue pc stack
        (.onBoolChoice KeywordAbility.soulshiftReturnInstr .noop (some true) 1 none) =
      (g, { ctx, queue := #[KeywordAbility.soulshiftReturnInstr], pc := 0, stack }) := rfl

/-- CR 702.46a / CR 603.5: Declining Soulshift's `"you may"` choice (`answer? = some false` or
`none`) on `.onBoolChoice soulshiftReturnInstr .noop` leaves `g`, `queue`, `pc`, and `stack`
unchanged without returning the targeted Spirit card from the graveyard. -/
theorem stepInterpCont_soulshift_decline (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) :
    stepInterpCont g ctx queue pc stack
        (.onBoolChoice KeywordAbility.soulshiftReturnInstr .noop (some false) 1 none) =
      (g, { ctx, queue, pc, stack }) ∧
    stepInterpCont g ctx queue pc stack
        (.onBoolChoice KeywordAbility.soulshiftReturnInstr .noop none 1 none) =
      (g, { ctx, queue, pc, stack }) :=
  ⟨stepInterpCont_onBoolChoice_decline_noop g ctx queue pc stack _ (some false) 1 none rfl,
   stepInterpCont_onBoolChoice_decline_noop g ctx queue pc stack _ none 1 none rfl⟩

/-- CR 702.46a / CR 400.7: Executing `execMoveZone` for `soulshiftReturnInstr`
(`.moveZone (.target 0) (.hand .owner) .returnToHand {}`) performs no zone move and returns
zero continuations (logging `"The target is an illegal target"` only when slot 0 held an
announced target) whenever `resolveLiveObjects g (interpEnv g ctx) (.target 0) = #[]`. -/
theorem execMoveZone_soulshiftReturn_empty (g : Game) (ctx : InterpCtx)
    (hemp : resolveLiveObjects g (interpEnv g ctx) (.target 0) = #[]) :
    execMoveZone g ctx (.target 0) (.hand .owner) .returnToHand {} =
      (if ctx.targets[0]?.isSome then g.logMsg "The target is an illegal target" else g, #[]) :=
  execMoveZone_target_returnToHand_plain_empty g ctx 0 hemp

/-- CR 702.46a / CR 113.7a / CR 400.3: Executing `execMoveZone` for `soulshiftReturnInstr` when
`resolveLiveObjects g (interpEnv g ctx) (.target 0) = #[o]` runs a single batched `returnToHand`
moving `cur` to `cur.owner`'s hand (when `cur.zone ≠ .stack`, e.g. `cur.zone = .graveyard cur.owner`),
independently of `ctx.sourceId`. -/
theorem execMoveZone_soulshiftReturn_singleton (g : Game) (ctx : InterpCtx) (o : GameObject)
    (hsing : resolveLiveObjects g (interpEnv g ctx) (.target 0) = #[o]) :
    let cause := interpCause g ctx
    execMoveZone g ctx (.target 0) (.hand .owner) .returnToHand {} =
      let (g', cont?) := g.withBatchReturn (some cause) fun g =>
        match g.findObject? o.id with
        | some cur =>
          if cur.zone == .stack then (g.returnStackSpell cur.id, none)
          else (g.returnToHand cur.id cur.owner (cause := some cause), none)
        | none => (g, none)
      (g', cont?.toArray) := by
  rw [execMoveZone_target_returnToHand_plain_singleton g ctx 0 o hsing]
  have hm : ∀ (g0 : Game) (cur : GameObject),
      moveOneObject g0 (interpEnv g ctx) ctx cur (.hand .owner) .returnToHand {} (interpCause g ctx) =
        if cur.zone == .stack then (g0.returnStackSpell cur.id, none)
        else (g0.returnToHand cur.id cur.owner (cause := some (interpCause g ctx)), none) := by
    intro g0 cur
    unfold moveOneObject resolveDestPlayer
    rfl
  simp only [hm]
  rfl

/-- `Game.returnToHand` is a no-op when `id` is no longer present in `g`. -/
theorem returnToHand_missing_noop (g : Game) (id : ObjectId) (to : PlayerId)
    (cause : Option EventCause := none)
    (hmiss : g.findObject? id = none) :
    g.returnToHand id to cause = g := by
  unfold returnToHand
  simp [hmiss]

private theorem mem_putObject_objects_ss (g : Game) (o : GameObject) :
    o ∈ (g.putObject o).objects := by
  unfold Game.putObject
  let g0 : Game :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  change o ∈ (match h : g0.findObjectIdx? o.id with
    | some i =>
      have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
      ({ g0 with
        objects := g0.objects.set i o hi
        stateIndex := g0.stateIndex.recordReplace (g0.objects[i]'hi) o i } : Game)
    | none =>
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o g0.objects.size (by
          dsimp only [g0]; split
          · rename_i hc; exact (beq_iff_eq.mp hc).symm
          · exact (StateIndex.rebuildObjects_objCount _ _).symm) }).objects
  split
  · rename_i i h
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
    have hi' : i < (g0.objects.set i o hi).size := by simp [hi]
    have hmem : (g0.objects.set i o hi)[i]'hi' ∈ g0.objects.set i o hi := Array.getElem_mem hi'
    simpa [Array.getElem_set_self] using hmem
  · exact Array.mem_push_self

/-- CR 603.3a / CR 702.46a: Putting a Soulshift triggered ability onto the stack via
`applyTriggerQueueEvent` places a fresh stack object recording `controller = some controller`
(the permanent's controller when it died, not necessarily its owner when stolen). -/
theorem applyTriggerQueueEvent_putOnStack_soulshift_controller (g : Game)
    (stackObj : ObjectId) (source : EventObject) (controller : PlayerId)
    (spec : StackTriggerSpec) (evIdx? : Option Nat)
    (hfresh : g.findObjectIdx? stackObj = none) :
    let g' := g.applyTriggerQueueEvent (.putOnStack stackObj source controller spec) evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = stackObj ∧ obj.zone = .stack ∧ obj.controller = some controller := by
  intro g'
  dsimp only [g']
  unfold applyTriggerQueueEvent
  simp only [hfresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, mem_putObject_objects_ss g _, rfl, rfl, rfl⟩

/-- CR 702.46a / CR 400.3 / CR 400.7: `materializeMovedObject` for a graveyard-to-hand return
(`toZone = .hand owner`, `entersWith = #[]`, `after.counters = #[]`, `after.printed = none`)
produces a fresh hand object with `id = newId`, `zone = .hand owner`, `owner = after.owner`,
`controller = none`, `defaultController = none`, and clean default `Status` (`{}`). -/
theorem materializeMovedObject_soulshift_hand (before after : EventObject) (owner : PlayerId)
    (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat) (printed : CardDef)
    (existing? : Option GameObject)
    (howner : after.owner = owner)
    (hcnts : after.counters = #[])
    (hpr : after.printed = none) :
    let fresh := materializeMovedObject before after (.hand owner) #[] evIdx? newId ts printed existing?
    fresh.id = newId ∧
    fresh.zone = .hand owner ∧
    fresh.owner = after.owner ∧
    fresh.controller = none ∧
    fresh.defaultController = none ∧
    fresh.printed = printed ∧
    fresh.status = {} ∧
    fresh.attachedTo = none ∧
    fresh.attachedToPlayer = none ∧
    fresh.chosenX = none := by
  intro fresh
  dsimp only [fresh]
  unfold materializeMovedObject
  have hmc :
      (if (after.counters == #[]) ||
          (after.counters == (Status.withCounterBag {} #[]).toCounterBag) then
        after.counters
      else after.counters.merge #[]) = #[] := by
    simp [hcnts]
  simp only [Zone.toOwnerZone_hand, howner, hmc, hpr, Array.isEmpty_empty, ↓reduceIte]
  simp

private theorem mem_replaceObjectMoved_objects_ss (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    fresh ∈ (g.replaceObjectMoved oldId fresh).objects := by
  unfold Game.replaceObjectMoved
  exact mem_putObject_objects_ss (g.removeObjectById oldId) fresh

private theorem stripFromZoneList_preserves_objects_ss (g : Game) (id : ObjectId) (z : Zone) :
    (g.stripFromZoneList id z).objects = g.objects := by
  unfold stripFromZoneList modifyPlayer
  cases z <;> first | rfl | (dsimp only; split <;> rfl)

private theorem insertIntoZoneList_preserves_objects_ss (g : Game) (id : ObjectId) (z : Zone)
    (lp : Option LibraryPosition) :
    (g.insertIntoZoneList id z lp).objects = g.objects := by
  unfold insertIntoZoneList modifyPlayer
  cases z <;> first | rfl | (dsimp only; split <;> rfl)

private theorem remapPerpetualEffects_preserves_objects_ss (g : Game) (oldId newId : ObjectId) :
    (g.remapPerpetualEffects oldId newId).objects = g.objects := by
  unfold remapPerpetualEffects
  split
  · rfl
  · split <;> rfl

/-- CR 702.46a / CR 400.3 / CR 400.7: Applying `applyZoneMovedEvent` to return an existing
non-token graveyard card `existing` (`existing.zone = .graveyard owner`) to `owner`'s hand
(`.hand owner`, `entersWith = #[]`, `after.counters = #[]`, `after.printed = none`) materializes
the returned card in `g'.objects` with fresh object ID `after.id.getD ⟨g.nextObjectId⟩`,
`zone = .hand owner`, `owner = after.owner`, `controller = none`, clean `Status` (`{}`), and
`printed = existing.printed`. -/
theorem applyZoneMovedEvent_soulshift_graveyard_to_hand (g : Game) (before after : EventObject)
    (owner : PlayerId) (existing : GameObject) (evIdx? : Option Nat)
    (hbid : before.id = some existing.id)
    (hfind : g.findObject? existing.id = some existing)
    (hzone : existing.zone = .graveyard owner)
    (howner : after.owner = owner)
    (hcnts : after.counters = #[])
    (hpr : after.printed = none)
    (htok : after.token = false)
    (hexTok : existing.printed.isToken = false) :
    let g' := g.applyZoneMovedEvent before after (.graveyard owner) (.hand owner) #[] none evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = after.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.zone = .hand owner ∧
      fresh.owner = after.owner ∧
      fresh.controller = none ∧
      fresh.printed = existing.printed ∧
      fresh.status = {} := by
  intro g'
  dsimp only [g']
  unfold applyZoneMovedEvent
  have hex : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .graveyard owner)) =
      some existing := by
    simp [hbid, hfind, hzone]
  have hadj : adjustTokenCardDef false existing.printed = existing.printed := by
    unfold adjustTokenCardDef
    simp [hexTok]
  let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
  let fresh := materializeMovedObject before after (.hand owner) #[] evIdx? newId
    (g.timestamp + 1) (adjustTokenCardDef false existing.printed) (some existing)
  have hmat := materializeMovedObject_soulshift_hand before after owner evIdx?
    newId (g.timestamp + 1) (adjustTokenCardDef false existing.printed) (some existing) howner hcnts hpr
  dsimp only
  rw [Zone.toOwnerZone_hand, howner, hex]
  dsimp only
  rw [hpr, htok]
  have h3 : (Zone.graveyard owner == Zone.stack) = false := rfl
  simp only [h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fresh, ?_, hmat.1, hmat.2.1, hmat.2.2.1.trans howner, hmat.2.2.2.1,
    hmat.2.2.2.2.2.1.trans hadj, hmat.2.2.2.2.2.2.1⟩
  rw [insertIntoZoneList_preserves_objects_ss]
  dsimp only
  rw [remapPerpetualEffects_preserves_objects_ss]
  exact mem_replaceObjectMoved_objects_ss _ _ _

end Game
end Mtg.Engine
