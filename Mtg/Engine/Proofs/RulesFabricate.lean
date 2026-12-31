import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.InstrStep
import Mtg.Engine.Game.ResolutionChoices.BoolAndObjects
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesFabricateLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.123 Fabricate Rendering, ETB Trigger, Servo Token, CR 118.12/614.16 Resolution, Replacements & Layer-7 Proofs (`Mtg.Engine.Proofs.RulesFabricate`)

Re-exports `Mtg.Engine.Proofs.RulesFabricateLayer6` (CR 702.123a AST / `CountedKeyword.fabricate`
& `ParamKeywordTag.counted .fabricate` metadata and parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `fabricateTrigger n` with `usesLookBack = false`,
`isAttackTrigger = false`, `interveningIf? = none`, non-targeting `effect.targets = .none`,
CR 118.12 optional counter-placement cost `fabricateCounterCost n`, fallback Servo token creation
`fabricateCreateInstr n`, and `TokenSpec.fabricateServo` / Layer-3 text-change invariance,
CR 702.123b cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with
`fabricateValues`, CR 122.1b absence of fabricate keyword counters, and CR 113.6 / 113.7a /
305.7 / 613.1f / 702.178b / 708.2a Layer-6 / LKI / face-down / snapshot consistency) and proves
the complete runtime CR 702.123a–b semantics (`Card/CostManaPrint.lean`, `Deck.lean`,
`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Tokens.lean`,
`Game/ActivationCosts/Search.lean`, `Game/Interpreter/OptionalStep.lean`,
`Game/Interpreter/ContStep.lean`, `Game/Interpreter/Permanent.lean`,
`Game/Interpreter/InstrStep.lean`, `Game/ResolutionChoices/BoolAndObjects.lean`,
`Game/Entering.lean`, `Game/Expiry.lean`, `Game/Layers/Layer7.lean`,
`Game/State/PermanentReducers.lean`, `Game/State/ZoneReducers.lean`):

- **CR 702.123a / CR 903.4 (Canonical Oracle Rendering & Commander Color Identity)**:
  - `KeywordAbility.isInlineKeyword (Keyword.fabricate n) = false`, canonical lowercase
    `"fabricate N"` and capitalized `"Fabricate N"` rendering via `KeywordAbility.toOracleStr`,
    and empty Commander color identity (`keywordColors (Keyword.fabricate n) = ColorSet.empty`
    and invariance of `faceColorIdentity`, `faceFullColorIdentity`, `cardFullColorIdentity`,
    and `commanderColorIdentity`).
- **CR 702.123a / CR 101.2 / CR 603.2 / CR 603.2c / CR 603.6a / CR 603.10 / CR 702.26b,d
  (ETB Trigger Pattern Matching & `BatchEventMask`)**:
  - `(fabricateTrigger n).pattern.flattenDisjuncts` yields the single unconditional
    (`whenConds = #[]`), non-look-back (`usesLookBack = false`), non-attack
    (`isAttackTrigger = false`) ETB pattern `.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield`.
  - Exact iff characterization of `(BatchEventMask.ofBatch batch hcl).hasZoneEnter` and
    `patternCouldMatchMask`, exact `matchAtomicPattern` / `matchZoneAndResourcePattern` single-event
    hits for both `.moved` (from any non-battlefield zone under any `ZoneVerb`, including
    `Fabricate 0` and noncreature permanents) and `.created` (battlefield tokens with Fabricate),
    exact empty results for phased-out entry (CR 702.26b), `eventSuppressedByKarn` suppression
    (*Torpor Orb*, CR 101.2), non-battlefield destinations, battlefield→battlefield moves, other
    permanents, `.ceasedToExist`, `.phasedIn`, and `.phasedOut` (CR 702.26d), and exact
    arbitrary-batch hit count (CR 603.2c).
- **CR 702.123a–b / CR 110.1 / CR 113.6 / CR 603.2d / CR 603.3a / CR 603.4 / CR 702.26b / CR 800.4d
  (Zone Scope, Unconditional Firing, Trigger Doubling, Stack Controller & Departed Players)**:
  - Battlefield-only `activeZones`, unconditional `triggerConditionHolds = true` (CR 603.4),
    CR 603.2d `extraTriggerCopies` (excluding non-battlefield/non-emblem/non-spell sources,
    attack-only doublers, dies-only doublers, and non-matching `.permanentEntered pred` doublers;
    adding `≥ extra` for matching `.permanentEntered` on both `.moved` and `.created`, unfiltered
    permanent doublers, and active `.extraTrigger` effects), CR 800.4d departed-controller
    suppression (`enqueueWaitingTriggers`), CR 702.26b phased-out battlefield exclusion, and
    CR 603.3a `applyTriggerQueueEvent` stack controller attribution.
- **CR 702.123a / CR 105.2c / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a
  (Printed Servo Token Realization)**:
  - `fabricateServoPrinted` is the exact `CardDef` produced unconditionally by
    `buildCustomTokenPrinted`, `customTokenPrinted?`, `resolveCustomTokenPrinted`, and
    `resolveTokenPrinted?` for `TokenSpec.fabricateServo`: `name = "Servo"`
    (`buildCustomTokenPrinted`'s subtype-only default rather than CR 111.4's `"Servo Token"`),
    `types = #[.artifact, .creature]`, `subtypes = #[.servo]`, `1/1`, colorless
    (`colorIndicator = none`, `colors = ColorSet.empty`, `isColorless = true`, `count = 0`),
    `keywords = #[]`, `manaCost = ManaCost.empty` (`manaValue = 0`), `isToken = true`,
    `isInstantOrSorcery = false`, non-Aura, and non-Equipment.
- **CR 702.123a / CR 101.2 / CR 118.12 / CR 122.6 / CR 400.7 / CR 608.2d / CR 614.17b /
  CR 702.26b / CR 800.4b (Resolution Cost Payability, Optional Dispatch, Answering & Resumption)**:
  - Exact iff characterization of `canPayResolutionNonManaCost` on `fabricateCounterCost n`:
    payable iff `sourceId.bind g.findObject?` is `some o` with `o.isOnBattlefield = true`
    (phased-in on the battlefield) and `(n = 0 ∨ g.cantHaveCountersPutOn o .plusOnePlusOne = false)`,
    with corollaries for missing/blinked sources (CR 400.7), off-battlefield sources (CR 704.5f),
    phased-out sources (CR 702.26b), *Solemnity* with `n > 0` (CR 101.2), and `Fabricate 0`
    on the battlefield (CR 122.6).
  - Exact `stepInterpInstr` dispatch on `(fabricateTrigger n).effect.body`:
    departed controller queues `fabricateCreateInstr n` (which no-ops per CR 800.4b);
    live controller with unpayable cost automatically falls back to `fabricateCreateInstr n`
    with zero prompt (CR 614.17b / 608.2d / 101.2); live controller with payable cost opens
    `Pending.resolutionChoice ctx.controller (.chooseBool ...)` with `cost? = some (fabricateCounterCost n)`
    and pushes `.afterOptionalCost .you (fabricateCounterCost n) .noop (fabricateCreateInstr n) g.events.size 0 none 1`.
  - Exact `answerChooseBool` handling: declining logs and delivers `(false, 0)`; accepting
    `Fabricate 0` puts zero counters and delivers `(true, 1)`; accepting `Fabricate n` (`n > 0`)
    invokes `putCountersDeferredLog o.id .plusOnePlusOne n (some p) (.playerPutsOn p)` with
    `cause := some (.costPayment .putCounters p forObj)` (CR 118.12 / 614.16) and delivers `(true, 1)`;
    accepting when unpayable returns `.error`.
  - Exact `stepInterpCont` resumption of `.afterOptionalCost`: accepted (`some true`) queues
    `#[.noop]` (zero Servos created); declined (`some false` or `none`) queues
    `#[fabricateCreateInstr n]`.
- **CR 614.16 / CR 616.1 / CR 101.2 / CR 122.6 (Counter-Payment Replacement Pipeline)**:
  - `putCountersDeferredLog` is a no-op on `n = 0` and chains `.putCounters` when `sbaPaused`.
  - `replaceCountersPutChoice` on Fabricate's `.costPayment .putCounters` cause (`entersWith := false`):
    returns `0` on `n = 0` (CR 122.6) or `cantHaveCountersPutOn = true` (CR 101.2), preserves `n`
    on a clean board, **skips** effect-only counter replacements (`effOnly = true`, e.g.
    *Doubling Season*) directly per CR 614.16, **applies** non-effect-only counter replacements
    (`effOnly = false`, e.g. *Doc Samson* / *Hardened Scales*) wrapping `cause` in `some (.replaced ...)`,
    and when both are present applies the non-effect-only replacement first and then unlocks the
    effect-only replacement on step 2 (`(n * mult1 + add1) * mult2 + add2`, CR 614.16 / 616.1).
- **CR 702.123a–b / CR 111.1–111.3, 111.7 / CR 113.7a / CR 603.3a / CR 614.1a / CR 616.1 /
  CR 704.5d / CR 800.4b (Servo Token Creation Fallback, Replacements & Zone Reducers)**:
  - `execCreate` / `stepInterpInstr` no-op on `Fabricate 0` and departed controllers (CR 800.4b),
    live dispatch to `makeTokenSpecBatched` → `createKindTokens` → `createToken` honoring
    `count = 0`, CR 800.4b departed-player suppression, CR 616.1 `Pending.chooseReplacement` pauses,
    and CR 614.1a / 616.1 replaced token batches via `expandTokenBatches` (doubling declined Servos
    under *Doubling Season*), plus `applyZoneCreatedEvent` Servo materialization and
    `applyZoneCeasedEvent` off-battlefield token cessation (CR 111.7 / 704.5d).
- **CR 122.1a / CR 613.4c–d / CR 704.5q / CR 514.2 (Counter Reducers, Layer 7c–7d P/T,
  Counter Annihilation & Cleanup Persistence)**:
  - `applyPermanentCounterEvent` putting `n` `+1/+1` counters increments `status.plusOnePlusOne`
    by `n` while leaving all other counter kinds and other objects unchanged; `snapshotPT` /
    `power` / `toughness` apply `+1/+1` counters in Layer 7c BEFORE Layer 7d P/T switching;
    pairwise CR 704.5q `+1/+1` / `-1 / -1` counter annihilation preserves net Layer 7c P/T offset;
    and CR 514.2 cleanup expiration/designation clearing preserves `+1/+1` counters across turns.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFab : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdFab : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqZoneFab : LawfulBEq Zone where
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

private theorem forIn_list_foldl_id_fab {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

/-! ### 5. CR 702.123a / CR 903.4 — Canonical Oracle Rendering & Commander Color Identity -/

namespace KeywordAbility

/-- CR 702.123a: `Fabricate N` prints as a standalone parameterized keyword line
(`isInlineKeyword = false`). -/
theorem isInlineKeyword_fabricate (n : Nat) :
    (Keyword.fabricate n).isInlineKeyword = false := rfl

/-- CR 702.123a: Canonical lowercase Oracle rendering of `Keyword.fabricate n`. -/
theorem toOracleStr_fabricate_lower (n : Nat) :
    KeywordAbility.toOracleStr { capitalize := false } (Keyword.fabricate n) =
      s!"fabricate {n}" := by
  simp [KeywordAbility.toOracleStr, Keyword.fabricate, CountedKeyword.oracleName]
  rfl

/-- CR 702.123a: Canonical capitalized Oracle rendering of `Keyword.fabricate n`. -/
theorem toOracleStr_fabricate_title (n : Nat) :
    KeywordAbility.toOracleStr { capitalize := true } (Keyword.fabricate n) =
      s!"Fabricate {n}" := by
  have h1 : KeywordAbility.toOracleStr { capitalize := true } (Keyword.fabricate n) =
      capitalizeAscii ("fabricate " ++ toString n) := rfl
  have h2 : s!"Fabricate {n}" = "Fabricate " ++ toString n := rfl
  rw [h1, h2]
  unfold capitalizeAscii
  rw [String.toList_append]
  have hpre : "fabricate ".toList = ['f', 'a', 'b', 'r', 'i', 'c', 'a', 't', 'e', ' '] := by
    decide
  rw [hpre]
  simp only [List.cons_append]
  have hupper : 'f'.toUpper = 'F' := by decide
  rw [hupper]
  apply String.toList_inj.mp
  rw [String.toList_ofList, String.toList_append]
  have hpre2 : "Fabricate ".toList = ['F', 'a', 'b', 'r', 'i', 'c', 'a', 't', 'e', ' '] := by
    decide
  rw [hpre2]
  rfl

end KeywordAbility

/-- CR 903.4 / CR 702.123a: `Keyword.fabricate n` contributes no colored mana symbols to
Commander color identity. -/
theorem keywordColors_fabricate (n : Nat) :
    keywordColors (Keyword.fabricate n) = ColorSet.empty := rfl

private theorem colorSet_union_empty_right_fab (s : ColorSet) :
    s.union ColorSet.empty = s := by
  cases s; simp [ColorSet.union, ColorSet.empty]

/-- CR 903.4 / CR 702.123a: Adding `Keyword.fabricate n` to a card face leaves its face color
identity (`CardDef.faceColorIdentity`) unchanged. -/
theorem CardDef.faceColorIdentity_withKeyword_fabricate (c : CardDef) (n : Nat) :
    (c.withKeyword (Keyword.fabricate n)).faceColorIdentity = c.faceColorIdentity := rfl

/-- CR 903.4 / CR 702.123a: Adding `Keyword.fabricate n` to a card face leaves its full Commander
color identity (`faceFullColorIdentity`) unchanged. -/
theorem faceFullColorIdentity_withKeyword_fabricate (c : CardDef) (n : Nat) :
    faceFullColorIdentity (c.withKeyword (Keyword.fabricate n)) = faceFullColorIdentity c := by
  have hfold :
      (KeywordAbility.add c.keywords (Keyword.fabricate n)).foldl
        (fun acc kw => acc.union (keywordColors kw)) c.faceColorIdentity =
      c.keywords.foldl (fun acc kw => acc.union (keywordColors kw)) c.faceColorIdentity := by
    have hkc : keywordColors (.counted .fabricate n) = ColorSet.empty := keywordColors_fabricate n
    rw [show Keyword.fabricate n = .counted .fabricate n from rfl, KeywordAbility.add_fabricate,
      ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hkc, colorSet_union_empty_right_fab]
  have hadd : (c.withKeyword (Keyword.fabricate n)).additionalCosts = c.additionalCosts := rfl
  have hsp : (c.withKeyword (Keyword.fabricate n)).spellEffect = c.spellEffect := rfl
  have hadv : (c.withKeyword (Keyword.fabricate n)).adventure = c.adventure := rfl
  have hprep : (c.withKeyword (Keyword.fabricate n)).prepareFace = c.prepareFace := rfl
  have hsplit : (c.withKeyword (Keyword.fabricate n)).splitFace = c.splitFace := rfl
  have homen : (c.withKeyword (Keyword.fabricate n)).omenFace = c.omenFace := rfl
  have hact : (c.withKeyword (Keyword.fabricate n)).activatedAbilities = c.activatedAbilities := rfl
  have htrig : (c.withKeyword (Keyword.fabricate n)).triggeredAbilities = c.triggeredAbilities := rfl
  have hstat : (c.withKeyword (Keyword.fabricate n)).staticAbilities = c.staticAbilities := rfl
  have hkws : (c.withKeyword (Keyword.fabricate n)).keywords =
      KeywordAbility.add c.keywords (Keyword.fabricate n) := rfl
  unfold faceFullColorIdentity
  rw [CardDef.faceColorIdentity_withKeyword_fabricate, hadd, hsp, hadv, hprep, hsplit, homen,
    hact, htrig, hstat, hkws]
  dsimp only
  rw [hfold]

/-- CR 903.4 / CR 702.123a: Adding `Keyword.fabricate n` to a card leaves its full two-face
Commander color identity (`cardFullColorIdentity`) unchanged. -/
theorem cardFullColorIdentity_withKeyword_fabricate (c : CardDef) (n : Nat) :
    cardFullColorIdentity (c.withKeyword (Keyword.fabricate n)) = cardFullColorIdentity c := by
  unfold cardFullColorIdentity
  have hof : (c.withKeyword (Keyword.fabricate n)).otherFace = c.otherFace := rfl
  rw [hof]
  cases c.otherFace with
  | none => exact faceFullColorIdentity_withKeyword_fabricate c n
  | some back => rw [faceFullColorIdentity_withKeyword_fabricate c n]

/-- CR 903.4 / CR 702.123a: Adding `Keyword.fabricate n` to every commander leaves
`commanderColorIdentity` unchanged. -/
theorem commanderColorIdentity_withKeyword_fabricate (commanders : Array CardDef) (n : Nat) :
    commanderColorIdentity (commanders.map (·.withKeyword (Keyword.fabricate n))) =
      commanderColorIdentity commanders := by
  unfold commanderColorIdentity
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have hstep :
      (fun (acc : ColorSet) (c : CardDef) =>
        acc.union (cardFullColorIdentity (c.withKeyword (Keyword.fabricate n)))) =
      (fun (acc : ColorSet) (c : CardDef) =>
        acc.union (cardFullColorIdentity c)) := by
    funext acc c
    rw [cardFullColorIdentity_withKeyword_fabricate]
  have hnone : ∀ (a : ColorSet) (b : Bool),
      (have base := a; have hasChooseColor := b;
       match hasChooseColor, (none : Option Color) with
       | true, some c => base.insert c
       | _, _ => base) = a := by
    intro a b; cases b <;> rfl
  rw [hstep]
  exact (hnone _ _).trans (hnone _ _).symm

namespace Game

/-! ### 6. CR 702.123a / CR 101.2 / CR 603.2 / CR 603.2c / CR 603.6a / CR 603.10 / CR 702.26b,d — ETB Trigger Pattern Matching & `BatchEventMask` -/

/-- CR 702.123a / CR 603.6a / CR 603.10: `(fabricateTrigger n).pattern.flattenDisjuncts` produces a
single unconditional atomic enters-the-battlefield disjunct whose `usesLookBack = false`. -/
theorem fabricateTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.fabricateTrigger n).pattern.flattenDisjuncts =
      #[(.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield, #[])] := rfl

/-- CR 702.123a / CR 603.6a: `patternCouldMatchMask` tests `m.hasZoneEnter` for Fabricate's
trigger pattern (`TriggerPattern.thisEnters`). -/
theorem patternCouldMatchMask_fabricate (m : BatchEventMask) (n : Nat) :
    patternCouldMatchMask m (KeywordAbility.fabricateTrigger n).pattern = m.hasZoneEnter := by
  have hbf : (ZoneKind.battlefield == ZoneKind.battlefield) = true := rfl
  simp [patternCouldMatchMask, KeywordAbility.fabricateTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone,
    ZoneEndpointSpec.isBattlefieldOnly, hbf]

private def maskAddZoneSpecFab (m : BatchEventMask) : ZoneEvent → BatchEventMask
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

private def maskAddPermanentSpecFab (m : BatchEventMask) : PermanentEvent → BatchEventMask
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

private def maskAddPlayerSpecFab (m : BatchEventMask) : PlayerEvent → BatchEventMask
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

private def maskAddRuleSpecFab (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z => maskAddZoneSpecFab m z
  | .permanent p => maskAddPermanentSpecFab m p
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
  | .player p => maskAddPlayerSpecFab m p
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecFab (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecFab m r

private theorem batchEventMask_ofBatch_eq_foldl_fab (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecFab { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  congr 1
  funext m e
  unfold maskStepSpecFab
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

/-- Predicate on `RulesEvent` identifying events that activate `BatchEventMask.hasZoneEnter`. -/
def isZoneEnterRulesEventFab : RulesEvent → Prop
  | .zone (.created obj _) =>
    obj.zone = .battlefield ∧ obj.phasedOut = false
  | .zone (.moved _ _ fromZ toZ _ _ _ _ _) =>
    fromZ ≠ .battlefield ∧ toZ = .battlefield
  | _ => False

private theorem maskAddPermanentSpecFab_preserves_hasZoneEnter (m : BatchEventMask)
    (p : PermanentEvent) : (maskAddPermanentSpecFab m p).hasZoneEnter = m.hasZoneEnter := by
  cases p with
  | attached _ _ prev => cases prev <;> rfl
  | _ => rfl

private theorem maskAddPlayerSpecFab_preserves_hasZoneEnter (m : BatchEventMask)
    (p : PlayerEvent) : (maskAddPlayerSpecFab m p).hasZoneEnter = m.hasZoneEnter := by
  cases p <;> rfl

private theorem maskAddRuleSpecFab_hasZoneEnter_iff (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecFab m r).hasZoneEnter = true ↔
      m.hasZoneEnter = true ∨ isZoneEnterRulesEventFab r := by
  cases r with
  | zone z =>
    cases z with
    | created obj ctrl =>
      unfold maskAddRuleSpecFab maskAddZoneSpecFab isZoneEnterRulesEventFab
      dsimp only
      split
      · rename_i hc
        have ⟨hz, hph⟩ := Bool.and_eq_true_iff.mp hc
        have hph' : obj.phasedOut = false := by
          cases h : obj.phasedOut with
          | false => rfl
          | true => simp [h] at hph
        exact ⟨fun _ => Or.inr ⟨beq_iff_eq.mp hz, hph'⟩, fun _ => rfl⟩
      · rename_i hc
        constructor
        · exact Or.inl
        · rintro (hm | ⟨hz, hph⟩)
          · exact hm
          · exact absurd (by simp [hz, hph]) hc
    | moved before after fromZ toZ verb actor ew lp meldSec =>
      unfold maskAddRuleSpecFab maskAddZoneSpecFab isZoneEnterRulesEventFab
      dsimp only
      rw [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    | ceasedToExist snap =>
      unfold maskAddRuleSpecFab maskAddZoneSpecFab isZoneEnterRulesEventFab
      dsimp only
      split
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | permanent p =>
    rw [show (maskAddRuleSpecFab m (.permanent p)).hasZoneEnter = m.hasZoneEnter from
      maskAddPermanentSpecFab_preserves_hasZoneEnter m p]
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | player p =>
    rw [show (maskAddRuleSpecFab m (.player p)).hasZoneEnter = m.hasZoneEnter from
      maskAddPlayerSpecFab_preserves_hasZoneEnter m p]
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

/-- CR 702.123a / CR 603.6a / CR 702.26b,d: Exact iff characterization of
`(BatchEventMask.ofBatch batch hcl).hasZoneEnter` — true iff `batch` contains a non-phased-out
battlefield `.created` event or a non-battlefield→battlefield `.moved` event. -/
theorem batchEventMask_ofBatch_hasZoneEnter_iff_fab (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasZoneEnter = true ↔
      ∃ e ∈ batch, ∃ r, e.change = .rules r ∧ isZoneEnterRulesEventFab r := by
  rw [batchEventMask_ofBatch_eq_foldl_fab]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecFab m).hasZoneEnter = true ↔
        m.hasZoneEnter = true ∨ ∃ e ∈ xs, ∃ r, e.change = .rules r ∧ isZoneEnterRulesEventFab r by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : (maskStepSpecFab m e).hasZoneEnter = true ↔
        m.hasZoneEnter = true ∨ ∃ r, e.change = .rules r ∧ isZoneEnterRulesEventFab r := by
      unfold maskStepSpecFab
      have hm : (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasZoneEnter =
          m.hasZoneEnter := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hm]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h, _⟩ => nomatch h)⟩
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecFab_hasZoneEnter_iff, hm]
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

/-- CR 702.123a / CR 603.6a: A non-battlefield→battlefield `.moved` event activates
`BatchEventMask.hasZoneEnter` and satisfies `patternCouldMatchMask` for `fabricateTrigger n`. -/
theorem patternCouldMatchMask_fabricate_moved_enter (n turn : Nat) (before after : EventObject)
    (fromZ : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (hcl : Bool)
    (hnotBf : fromZ ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after fromZ .battlefield evVerb evActor ew lp meldSec)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.fabricateTrigger n).pattern = true := by
  intro ev
  rw [patternCouldMatchMask_fabricate, batchEventMask_ofBatch_hasZoneEnter_iff_fab]
  exact ⟨ev, by simp, _, rfl, hnotBf, rfl⟩

/-- CR 702.123a / CR 111.1 / CR 603.6a: A non-phased-out battlefield `.created` event activates
`BatchEventMask.hasZoneEnter` and satisfies `patternCouldMatchMask` for `fabricateTrigger n`. -/
theorem patternCouldMatchMask_fabricate_created_bf (n turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (hcl : Bool)
    (hbf : obj.zone = .battlefield) (hph : obj.phasedOut = false) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.fabricateTrigger n).pattern = true := by
  intro ev
  rw [patternCouldMatchMask_fabricate, batchEventMask_ofBatch_hasZoneEnter_iff_fab]
  exact ⟨ev, by simp, _, rfl, hbf, hph⟩

/-- CR 702.26b: A phased-out `.created` event does not activate `hasZoneEnter`. -/
theorem patternCouldMatchMask_fabricate_created_phasedOut_false (n turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (hcl : Bool) (hph : obj.phasedOut = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.fabricateTrigger n).pattern = false := by
  intro ev
  rw [patternCouldMatchMask_fabricate]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fab] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  dsimp only [isZoneEnterRulesEventFab] at hen
  rw [hph] at hen
  exact Bool.noConfusion hen.2

/-- CR 702.26d: Phasing in (`PermanentEvent.phasedIn`) does not activate `hasZoneEnter`. -/
theorem patternCouldMatchMask_fabricate_phasedInEvent_false (n turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (hcl : Bool) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.phasedIn turn eo indirectly cause] hcl)
      (KeywordAbility.fabricateTrigger n).pattern = false := by
  rw [patternCouldMatchMask_fabricate]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fab] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = GameEvent.phasedIn turn eo indirectly cause := by simpa using he
  subst heq
  cases hch
  exact hen

/-- CR 702.26d: Phasing out (`PermanentEvent.phasedOut`) does not activate `hasZoneEnter`. -/
theorem patternCouldMatchMask_fabricate_phasedOutEvent_false (n turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (hcl : Bool) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.phasedOut turn eo indirectly cause] hcl)
      (KeywordAbility.fabricateTrigger n).pattern = false := by
  rw [patternCouldMatchMask_fabricate]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fab] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = GameEvent.phasedOut turn eo indirectly cause := by simpa using he
  subst heq
  cases hch
  exact hen

/-- CR 702.123a / CR 603.6a: Moving an object to any non-battlefield destination (countered on
stack, discarded from hand, milled from library, exiled, bounced, or dying) does not activate
`hasZoneEnter`. -/
theorem patternCouldMatchMask_fabricate_nonBattlefieldDest_false (n turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (hcl : Bool) (hnotBf : toZ ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after fromZ toZ evVerb evActor ew lp meldSec)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.fabricateTrigger n).pattern = false := by
  intro ev
  rw [patternCouldMatchMask_fabricate]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fab] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  exact hnotBf hen.2

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.notIn .battlefield`. -/
theorem zoneEndpointMatches_notIn_battlefield_iff_fab (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl (.notIn .battlefield) z matchCtx? = true ↔
      z ≠ .battlefield := by
  unfold zoneEndpointMatches
  cases z <;> simp <;> decide

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.battlefield`. -/
theorem zoneEndpointMatches_battlefield_iff_fab (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .battlefield z matchCtx? = true ↔ z = .battlefield := by
  unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

private theorem array_singleton_contains_objId_fab (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.123a: Evaluating Fabricate's trigger subject predicate `.sameAs .this` in
`evalTriggerPred` checks `src.id == target.id` for both `matchCtx? = none` and `some mc`. -/
theorem evalTriggerPred_fabricate_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fab src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fab src.id target.id

/-- CR 603.2c / CR 702.123a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_fab (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.123a: `matchAtomicPattern` on `fabricateTrigger n` delegates directly to
`matchZoneAndResourcePattern` with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern (n : Nat) (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? =
      matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        (KeywordAbility.fabricateTrigger n).pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.fabricateTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters]
  exact applyBatchGrouping_perOccurrence_fab _

/-- Exact per-event matching specification for `fabricateTrigger n` on event `e` at index `eIdx`. -/
def fabricateEnterHitAt (post : Game) (board : Game) (src : GameObject) (eIdx : Nat)
    (e : GameEvent) : Option TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.created obj ctrl)) =>
    if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e (some src) then
      let enterCtrl := obj.controller.getD ctrl
      let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
      if src.id == entered.id then
        some {
          eventIdx := eIdx
          cause := some entered
          causeIds := #[]
          causeController := some enterCtrl
          groupPlayer? := some enterCtrl
          groupSourceId? := some entered.id }
      else none
    else none
  | .rules (.zone (.moved _ after evFrom .battlefield _ _ _ _ _)) =>
    if evFrom != .battlefield && !after.phasedOut && !post.eventSuppressedByKarn e (some src) then
      let subjObj := findTriggerEventObj post after
      let subjCtrl :=
        (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
      if src.id == subjObj.id then
        some {
          eventIdx := eIdx
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := none
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }
      else none
    else none
  | _ => none

private theorem fabricate_usesLookBack :
    (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack = false :=
  (KeywordAbility.fabricateTrigger_fields 0).2.2.2.1

private theorem matchZoneAndResourcePattern_fabricate_eq_foldl (n : Nat) (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        (KeywordAbility.fabricateTrigger n).pattern .unlimited matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (fabricateEnterHitAt post board src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [KeywordAbility.fabricateTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_fab (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (fabricateEnterHitAt post board src i) with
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
                zoneEndpointMatches board src srcCtrl (.notIn .battlefield) (.outside ctrl) matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx?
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
              (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack
            if !suppressed && !phasedLeave && !skipMeldLookBack then
              let zOk :=
                (ZoneEndpointSpec.notIn .battlefield != .any || evFrom != evTo) &&
                zoneEndpointMatches board src srcCtrl (.notIn .battlefield) evFrom matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .battlefield evTo matchCtx?
              if zOk && true && true && true then
                let subjObj :=
                  if (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack then
                    findTriggerEventObj pre before
                  else if isEnter then findTriggerEventObj post after
                  else findTriggerEventObj board after
                let subjCtrl :=
                  if (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack then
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
                zoneEndpointMatches board src srcCtrl (.notIn .battlefield) .battlefield matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .battlefield (.outside snap.owner) matchCtx?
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
          | _ => none) = fabricateEnterHitAt post board src eIdx e := by
        unfold fabricateEnterHitAt
        cases hch : e.change with
        | engine _ => rfl
        | rules r =>
          cases r with
          | zone z =>
            cases z with
            | created obj ctrl =>
              have hzOut : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) (.outside ctrl) matchCtx? = true :=
                (zoneEndpointMatches_notIn_battlefield_iff_fab board src srcCtrl (.outside ctrl) matchCtx?).mpr (by intro h; cases h)
              have hzBf : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                (zoneEndpointMatches_battlefield_iff_fab board src srcCtrl .battlefield matchCtx?).mpr rfl
              have hpred := evalTriggerPred_fabricate_sameAs_this board src srcCtrl
                (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }) none matchCtx?
              simp [hzOut, hzBf, hpred]
            | moved before after evFrom evTo evVerb evActor ew lp meldSec =>
              rw [fabricate_usesLookBack]
              by_cases hto : evTo = .battlefield
              · subst hto
                by_cases hfrom : evFrom = .battlefield
                · subst hfrom
                  have hzNot : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) .battlefield matchCtx? = false := by
                    apply Bool.eq_false_iff.mpr
                    intro h
                    exact ((zoneEndpointMatches_notIn_battlefield_iff_fab board src srcCtrl .battlefield matchCtx?).mp h) rfl
                  simp [hzNot]
                · have hneBf : (evFrom != .battlefield) = true := bne_iff_ne.mpr hfrom
                  have hnotEqBf : (evFrom == .battlefield) = false := beq_false_of_ne hfrom
                  have hzFrom : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) evFrom matchCtx? = true :=
                    (zoneEndpointMatches_notIn_battlefield_iff_fab board src srcCtrl evFrom matchCtx?).mpr hfrom
                  have hzTo : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                    (zoneEndpointMatches_battlefield_iff_fab board src srcCtrl .battlefield matchCtx?).mpr rfl
                  have hneAny : (ZoneEndpointSpec.notIn .battlefield != ZoneEndpointSpec.any) = true := by decide
                  have hpred := evalTriggerPred_fabricate_sameAs_this board src srcCtrl
                    (findTriggerEventObj post after) none matchCtx?
                  simp [hneBf, hnotEqBf, hzFrom, hzTo, hneAny, hpred]
              · have hzToFalse : zoneEndpointMatches board src srcCtrl .battlefield evTo matchCtx? = false := by
                  apply Bool.eq_false_iff.mpr
                  intro h
                  exact hto ((zoneEndpointMatches_battlefield_iff_fab board src srcCtrl evTo matchCtx?).mp h)
                simp only [hzToFalse, Bool.and_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, ite_self]
                cases evTo with
                | battlefield => exact absurd rfl hto
                | _ => rfl
            | ceasedToExist snap =>
              have hnotBf : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) .battlefield matchCtx? = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                exact ((zoneEndpointMatches_notIn_battlefield_iff_fab board src srcCtrl .battlefield matchCtx?).mp h) rfl
              simp [hnotBf]
          | _ => rfl
      dsimp only
      have hyield : ∀ (a b : Option TriggerMatchPayload), a = b →
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match b with | some h => hits.push h | none => hits) := by
        intro a b hab
        subst hab
        cases a <;> rfl
      exact hyield _ _ hhit

/-- CR 702.123a / CR 603.6a / CR 603.10: A singleton non-battlefield→battlefield `.moved` event
for `src` (with `after.phasedOut = false` and not suppressed by `eventSuppressedByKarn`) matches
`fabricateTrigger n` with an exact 1-element payload, uniformly across ANY `n : Nat` (including
`Fabricate 0`), ANY non-battlefield origin (stack, hand, graveyard, library, exile, command),
ANY `ZoneVerb`, and ANY creature or noncreature permanent. -/
theorem matchAtomicPattern_fabricate_moved_enter_hit (n : Nat) (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hnotBf : evFrom ≠ .battlefield)
    (hph : after.phasedOut = false)
    (hnotSup : post.eventSuppressedByKarn
      (GameEvent.rules turn (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause) (some src) = false)
    (hid : (findTriggerEventObj post after).id = src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    let subjObj := findTriggerEventObj post after
    let subjCtrl := (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := none
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  have hne : (evFrom != .battlefield) = true := bne_iff_ne.mpr hnotBf
  simp [fabricateEnterHitAt, GameEvent.change, hne, hph, hnotSup, hid]

/-- CR 702.123a / CR 111.1 / CR 603.6a: A singleton non-phased-out battlefield `.created` event
for `src` (such as a token copy with Fabricate entering the battlefield, when not suppressed by
`eventSuppressedByKarn`) matches `fabricateTrigger n` with an exact 1-element payload. -/
theorem matchAtomicPattern_fabricate_created_hit (n : Nat) (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hbf : obj.zone = .battlefield)
    (hph : obj.phasedOut = false)
    (hnotSup : post.eventSuppressedByKarn (GameEvent.rules turn (.zone (.created obj ctrl)) cause) (some src) = false)
    (hid : (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id = src.id) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    let enterCtrl := obj.controller.getD ctrl
    let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some entered
          causeIds := #[]
          causeController := some enterCtrl
          groupPlayer? := some enterCtrl
          groupSourceId? := some entered.id }] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id) = true :=
    beq_iff_eq.mpr hid.symm
  have hhit : fabricateEnterHitAt post board src 0 (GameEvent.rules turn (.zone (.created obj ctrl)) cause) =
      some {
        eventIdx := 0
        cause := some (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) })
        causeIds := #[]
        causeController := some (obj.controller.getD ctrl)
        groupPlayer? := some (obj.controller.getD ctrl)
        groupSourceId? := some (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id } := by
    unfold fabricateEnterHitAt
    dsimp only [GameEvent.change]
    have hcond : (obj.zone == .battlefield && !obj.phasedOut &&
        !post.eventSuppressedByKarn (GameEvent.rules turn (.zone (.created obj ctrl)) cause) (some src)) = true := by
      rw [hbf, hph, hnotSup]
      rfl
    rw [hcond]
    simp only [↓reduceIte]
    rw [hbeq]
    rfl
  simp [hhit]

/-- CR 702.26b: A `.moved` event where the permanent enters phased out (`after.phasedOut = true`)
produces `#[]` under `matchAtomicPattern` for `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_moved_phasedOut_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hph : after.phasedOut = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.change, hph]

/-- CR 702.26b: A phased-out `.created` event (`obj.phasedOut = true`) produces `#[]` under
`matchAtomicPattern` for `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_created_phasedOut_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hph : obj.phasedOut = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.change, hph]

/-- CR 101.2 / CR 603.6a: When a `"don't cause abilities to trigger"` effect (*Torpor Orb* /
*Elesh Norn*) suppresses an ETB `.moved` event (`post.eventSuppressedByKarn ev = true`),
`matchAtomicPattern` produces `#[]`. -/
theorem matchAtomicPattern_fabricate_moved_suppressed_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hsup : post.eventSuppressedByKarn
      (GameEvent.rules turn (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause) (some src) = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.change, hsup]

/-- CR 101.2 / CR 603.6a: When a `"don't cause abilities to trigger"` effect suppresses a `.created`
ETB event (`post.eventSuppressedByKarn ev = true`), `matchAtomicPattern` produces `#[]`. -/
theorem matchAtomicPattern_fabricate_created_suppressed_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hsup : post.eventSuppressedByKarn (GameEvent.rules turn (.zone (.created obj ctrl)) cause) (some src) = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.change, hsup]

/-- CR 702.123a / CR 603.6a: Moving an object to any non-battlefield destination produces `#[]`
for `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_nonBattlefieldDest_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hnotBf : evTo ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  cases evTo with
  | battlefield => exact absurd rfl hnotBf
  | _ => simp [fabricateEnterHitAt, GameEvent.change]

/-- CR 702.123a / CR 603.6a: A `.battlefield`→`.battlefield` `.moved` event does not trigger
`fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_battlefieldToBattlefield_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.change]

/-- CR 702.123a: Another permanent entering via `.moved` produces `#[]` for `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_otherPermanent_moved_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hne : (findTriggerEventObj post after).id ≠ src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj post after).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [fabricateEnterHitAt, GameEvent.change, hbeq]

/-- CR 702.123a: Another permanent entering via `.created` produces `#[]` for `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_otherPermanent_created_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hne : (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id ≠ src.id) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [fabricateEnterHitAt, GameEvent.change, hbeq]

/-- CR 702.123a: A `.ceasedToExist` event produces `#[]` for `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_ceasedToExist_empty (n : Nat) (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (snap : EventObject) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.ceasedToExist turn snap cause] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.ceasedToExist, GameEvent.change]

/-- CR 702.26d: Phasing in (`PermanentEvent.phasedIn`) does not trigger `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_phasedIn_empty (n : Nat) (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.phasedIn turn eo indirectly cause] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.phasedIn, GameEvent.change]

/-- CR 702.26d: Phasing out (`PermanentEvent.phasedOut`) does not trigger `fabricateTrigger n`. -/
theorem matchAtomicPattern_fabricate_phasedOut_empty (n : Nat) (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.phasedOut turn eo indirectly cause] board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  simp [fabricateEnterHitAt, GameEvent.phasedOut, GameEvent.change]

/-- CR 702.123a / CR 603.2c: Across any event batch, the number of `fabricateTrigger n` hits equals
the exact number of matching non-phased-out, unsuppressed ETB `.moved`/`.created` events for
`src.id`. -/
theorem matchAtomicPattern_fabricate_size (n : Nat) (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    (matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.fabricateTrigger n) (KeywordAbility.fabricateTrigger n).pattern
        controlLostList matchCtx?).size =
      (List.range' 0 batch.size 1).foldl (fun acc i =>
        if (batch[i]?.bind (fabricateEnterHitAt post board src i)).isSome then acc + 1 else acc) 0 := by
  rw [matchAtomicPattern_fabricate_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_fabricate_eq_foldl]
  suffices ∀ (idxs : List Nat) (hits : Array TriggerMatchPayload),
      (idxs.foldl (fun hs i =>
        match batch[i]?.bind (fabricateEnterHitAt post board src i) with
        | some h => hs.push h
        | none => hs) hits).size =
      idxs.foldl (fun acc i =>
        if (batch[i]?.bind (fabricateEnterHitAt post board src i)).isSome then acc + 1 else acc)
        hits.size by
    exact this (List.range' 0 batch.size 1) #[]
  intro idxs
  induction idxs with
  | nil => intro hits; rfl
  | cons i rest ih =>
    intro hits
    simp only [List.foldl_cons]
    cases h : batch[i]?.bind (fabricateEnterHitAt post board src i) with
    | none => simpa using ih hits
    | some p => simpa [Array.size_push] using ih (hits.push p)

/-! ### 7. CR 702.123a–b / CR 110.1 / CR 113.6 / CR 603.2d / CR 603.3a / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling & Departed Players -/

/-- CR 113.6 / CR 702.123a: `fabricateTrigger n` is active exclusively on the battlefield. -/
theorem fabricateTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.fabricateTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.fabricateTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.4 / CR 702.123a: `fabricateTrigger n` has no intervening-if clause, no outer `whenCond`,
and no optional-once-per-turn cap, so `triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_fabricate (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.fabricateTrigger n) cause source
      causeController = true := by
  simp [triggerConditionHolds, KeywordAbility.fabricateTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.123a: `extraTriggerCopies` returns `0` for any non-battlefield, non-emblem,
non-spell source. -/
theorem extraTriggerCopies_nonBattlefield_zero_fab (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 603.2d / CR 702.123a: An attack-trigger-only doubler static contributes `0` extra copies
on an ETB `.moved` event—Fabricate is not an attack trigger. -/
theorem extraTriggerCopies_fabricate_attackDoubler_zero (g : Game) (controller : PlayerId)
    (n : Nat) (source doubler : GameObject) (turn : Nat) (before after : EventObject)
    (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.fabricateTrigger n).pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some (KeywordAbility.fabricateTrigger n).pattern)
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (by simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change])
    hnoEff

/-- CR 603.2d / CR 702.123a: A death-trigger-only doubler static contributes `0` extra copies on
an ETB `.moved` event. -/
theorem extraTriggerCopies_fabricate_diedDoubler_zero (g : Game) (controller : PlayerId)
    (n : Nat) (source doubler : GameObject) (turn : Nat) (before after : EventObject)
    (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentDied pred minCount)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.fabricateTrigger n).pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some (KeywordAbility.fabricateTrigger n).pattern)
    sc extra (some (.permanentDied pred minCount)) incEmb hsrcBf hperms hstat
    (by
      cases evFrom <;> simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change])
    hnoEff

/-- CR 603.2d / CR 702.123a: An ETB trigger doubler static (*Panharmonicon* / *Elesh Norn*) adds
at least `extra` extra copies to Fabricate on a non-phased-out non-battlefield→battlefield `.moved`
event when `pred` holds on `after` and `source` matches `sc`. -/
theorem extraTriggerCopies_fabricate_enteredDoubler_moved_adds (g : Game) (controller : PlayerId)
    (n : Nat) (source doubler : GameObject) (turn : Nat) (before after : EventObject)
    (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentEntered pred minCount)) incEmb))])
    (hnotBf : evFrom ≠ .battlefield)
    (hph : after.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject after) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.fabricateTrigger n).pattern) ≥ extra := by
  have hne : (evFrom != .battlefield) = true := bne_iff_ne.mpr hnotBf
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentEntered pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
      (some (KeywordAbility.fabricateTrigger n).pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hne, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some (KeywordAbility.fabricateTrigger n).pattern)
    sc extra (some (.permanentEntered pred minCount)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.123a: An ETB trigger doubler static also adds at least `extra` extra copies
to Fabricate on a non-phased-out battlefield `.created` event (token copy with Fabricate) when
`pred` holds on `obj` and `source` matches `sc`. -/
theorem extraTriggerCopies_fabricate_enteredDoubler_created_adds (g : Game) (controller : PlayerId)
    (n : Nat) (source doubler : GameObject) (turn : Nat) (obj : EventObject) (ctrl : PlayerId)
    (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat)
    (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentEntered pred minCount)) incEmb))])
    (hbf : obj.zone = .battlefield)
    (hph : obj.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject obj) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.fabricateTrigger n).pattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentEntered pred minCount))
      (some (GameEvent.rules turn (.zone (.created obj ctrl)) cause))
      (some (KeywordAbility.fabricateTrigger n).pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hbf, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn (.zone (.created obj ctrl)) cause))
    (some (KeywordAbility.fabricateTrigger n).pattern)
    sc extra (some (.permanentEntered pred minCount)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.123a: When an ETB trigger doubler's subject predicate `pred` does not hold
on the entering permanent (for example, a creature-only ETB doubler when a noncreature artifact
permanent with Fabricate enters), that doubler contributes `0` extra copies. -/
theorem extraTriggerCopies_fabricate_enteredDoubler_predFalse_zero (g : Game)
    (controller : PlayerId) (n : Nat) (source doubler : GameObject) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentEntered pred minCount)) incEmb))])
    (hpredFalse : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject after) pred = false)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.fabricateTrigger n).pattern) = 0 := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentEntered pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
      (some (KeywordAbility.fabricateTrigger n).pattern) = false := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hpredFalse]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some (KeywordAbility.fabricateTrigger n).pattern)
    sc extra (some (.permanentEntered pred minCount)) incEmb hsrcBf hperms hstat hev hnoEff

/-- CR 603.2d / CR 702.123a: An event-agnostic permanent trigger doubler static adds at least
`extra` extra copies for Fabricate. -/
theorem extraTriggerCopies_fabricate_unfilteredDoubler_adds (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.123a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies for a battlefield permanent
`source`. -/
theorem extraTriggerCopies_fabricate_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.123a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when all
candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_fab (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_fab (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_fab (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_fab]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem mem_putObject_objects_fab (g : Game) (o : GameObject) :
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

/-- CR 603.3a / CR 702.123a: Putting a Fabricate triggered ability onto the stack via
`applyTriggerQueueEvent` places a fresh stack object recording `controller = some controller`
(the permanent's controller when it entered, independent of subsequent control changes). -/
theorem applyTriggerQueueEvent_putOnStack_fabricate_controller (g : Game)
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
  exact ⟨_, mem_putObject_objects_fab g _, rfl, rfl, rfl⟩

/-! ### 8. CR 702.123a / CR 105.2c / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a — Printed Servo Token Realization -/

/-- Exact `CustomTokenSpec` record underlying `TokenSpec.fabricateServo`. -/
def fabricateServoCustomSpec : CustomTokenSpec :=
  { name? := none
    supertypes := #[]
    types := #[.artifact, .creature]
    subtypes := #[.servo]
    colors := ColorSet.empty
    power? := some (.const 1)
    toughness? := some (.const 1)
    loyalty? := none
    keywords := #[]
    abilities := #[] }

/-- Exact printed `CardDef` produced when realizing `TokenSpec.fabricateServo`: a 1/1 colorless
Servo artifact creature token with no mana cost (`ManaCost.empty`, mana value 0), no color
indicator (`none`), no keywords, and `isToken = true` (CR 702.123a / CR 105.2c / CR 111.1–111.3 /
CR 202.1b / CR 202.2e / CR 202.3a). Note: `name = "Servo"` reflects `buildCustomTokenPrinted`'s
subtype-only default rather than CR 111.4's `"Servo Token"` naming rule. -/
def fabricateServoPrinted : CardDef :=
  { name := "Servo"
    supertypes := #[]
    types := #[.artifact, .creature]
    subtypes := #[.servo]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    loyalty := none
    colorIndicator := none
    keywords := #[]
    isToken := true }

private theorem aura_englishName_fab : CardSubtype.aura.englishName = "Aura" :=
  CardSubtype.ofName_englishName "Aura"
    ((CardSubtype.isCanonicalName_iff_mem_chunks "Aura").mpr
      ⟨_, List.mem_of_getElem? (i := 1) rfl, List.mem_of_getElem? (i := 0) rfl⟩)

private theorem servo_englishName_fab : CardSubtype.servo.englishName = "Servo" :=
  CardSubtype.ofName_englishName "Servo"
    ((CardSubtype.isCanonicalName_iff_mem_chunks "Servo").mpr
      ⟨_, List.mem_of_getElem? (i := 17) rfl, List.mem_of_getElem? (i := 15) rfl⟩)

/-- CR 702.123a / CR 105.2c / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a:
Exact characteristics of `fabricateServoPrinted` (`name = "Servo"` is `buildCustomTokenPrinted`'s
subtype-only default, not CR 111.4's `"Servo Token"`). -/
theorem fabricateServoPrinted_characteristics :
    fabricateServoPrinted.name = "Servo" ∧
    fabricateServoPrinted.supertypes = #[] ∧
    fabricateServoPrinted.types = #[.artifact, .creature] ∧
    fabricateServoPrinted.subtypes = #[.servo] ∧
    fabricateServoPrinted.power = some (.fixed 1) ∧
    fabricateServoPrinted.toughness = some (.fixed 1) ∧
    fabricateServoPrinted.loyalty = none ∧
    fabricateServoPrinted.colorIndicator = none ∧
    fabricateServoPrinted.colors = ColorSet.empty ∧
    fabricateServoPrinted.colors.isColorless = true ∧
    fabricateServoPrinted.colors.count = 0 ∧
    fabricateServoPrinted.keywords = #[] ∧
    fabricateServoPrinted.manaCost = ManaCost.empty ∧
    fabricateServoPrinted.manaCost.manaValue = 0 ∧
    fabricateServoPrinted.isToken = true ∧
    fabricateServoPrinted.isInstantOrSorcery = false ∧
    fabricateServoPrinted.subtypes.contains .aura = false := by
  have hcols : fabricateServoPrinted.colors = ColorSet.empty := by
    unfold CardDef.colors fabricateServoPrinted KeywordAbility.hasDevoid KeywordAbility.hasSimple
    simp
    rfl
  have hcless : fabricateServoPrinted.colors.isColorless = true := by rw [hcols]; decide
  have hcnt : fabricateServoPrinted.colors.count = 0 := by rw [hcols]; decide
  have his : fabricateServoPrinted.isInstantOrSorcery = false := by
    unfold CardDef.isInstantOrSorcery fabricateServoPrinted
    simp [CardType.isInstantOrSorcery]
  have haura : fabricateServoPrinted.subtypes.contains .aura = false := by
    unfold fabricateServoPrinted Array.contains
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases h : (CardSubtype.aura == CardSubtype.servo) with
    | false => rfl
    | true =>
      have heq : CardSubtype.aura = CardSubtype.servo := by
        cases ha : CardSubtype.aura with
        | mk ia =>
          cases hs : CardSubtype.servo with
          | mk is_ =>
            rw [ha, hs] at h
            exact congrArg CardSubtype.mk (eq_of_beq h)
      have hna : CardSubtype.aura.englishName = "Aura" := aura_englishName_fab
      have hns : CardSubtype.servo.englishName = "Servo" := servo_englishName_fab
      rw [heq, hns] at hna
      exact absurd hna (by decide)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcols, hcless, hcnt, rfl, rfl, rfl, rfl, his, haura⟩

/-- `buildCustomTokenPrinted fabricateServoCustomSpec (some 1) (some 1)` equals
`fabricateServoPrinted`. -/
theorem buildCustomTokenPrinted_fabricateServo :
    buildCustomTokenPrinted fabricateServoCustomSpec (some 1) (some 1) =
      fabricateServoPrinted := by
  unfold buildCustomTokenPrinted fabricateServoCustomSpec fabricateServoPrinted
  have hneq : (#[CardSubtype.servo] == #[CardSubtype.sculpture, CardSubtype.treasure]) = false := by
    change Array.isEqv #[CardSubtype.servo] #[CardSubtype.sculpture, CardSubtype.treasure] (· == ·) = false
    unfold Array.isEqv
    have hsz : ¬ (#[CardSubtype.servo].size = #[CardSubtype.sculpture, CardSubtype.treasure].size) := by
      simp
    simp only [hsz, ↓reduceDIte]
  have hname : CardSubtype.servo.englishName = "Servo" := servo_englishName_fab
  have hcol : ColorSet.empty.isColorless = true := by decide
  simp [hneq, hname, hcol]

/-- Context-independent `customTokenPrinted?` realizes `fabricateServoCustomSpec` to
`some fabricateServoPrinted` for any `x`. -/
theorem customTokenPrinted?_fabricateServo (x : Nat) :
    customTokenPrinted? fabricateServoCustomSpec x = some fabricateServoPrinted := by
  unfold customTokenPrinted?
  exact congrArg some buildCustomTokenPrinted_fabricateServo

/-- `EvalExpr.evalValue` evaluates any constant `.const k` directly to `k`. -/
theorem evalValue_const_fab (g : Game) (env : EvalEnv) (k : Int) :
    EvalExpr.evalValue g env (.const k) = k := by
  unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  rfl

/-- `resolveCustomTokenPrinted` realizes `fabricateServoCustomSpec` to `fabricateServoPrinted`
independently of `g` and `env`. -/
theorem resolveCustomTokenPrinted_fabricateServo (g : Game) (env : EvalEnv) :
    resolveCustomTokenPrinted g env fabricateServoCustomSpec = fabricateServoPrinted := by
  unfold resolveCustomTokenPrinted
  have h1 : (fabricateServoCustomSpec.power?.map (EvalExpr.evalValue g env)) = some 1 := by
    simp [fabricateServoCustomSpec, evalValue_const_fab]
  have h2 : (fabricateServoCustomSpec.toughness?.map (EvalExpr.evalValue g env)) = some 1 := by
    simp [fabricateServoCustomSpec, evalValue_const_fab]
  rw [h1, h2]
  exact buildCustomTokenPrinted_fabricateServo

/-- CR 702.123a / CR 111.5: `Game.resolveTokenPrinted?` unconditionally resolves
`TokenSpec.fabricateServo` to `some fabricateServoPrinted` for any game state `g`, `x`,
`copyEnv`, and `controller`. -/
theorem resolveTokenPrinted?_fabricateServo (g : Game) (x : Nat) (copyEnv : StoredEvalEnv)
    (controller : PlayerId) :
    g.resolveTokenPrinted? TokenSpec.fabricateServo x copyEnv controller =
      some fabricateServoPrinted := by
  unfold Game.resolveTokenPrinted?
  dsimp only [TokenSpec.fabricateServo, TokenSpec.creature]
  change (let printed := resolveCustomTokenPrinted g _ fabricateServoCustomSpec
    if cardFaceIsInstantOrSorcery printed then none else some printed) = some fabricateServoPrinted
  rw [resolveCustomTokenPrinted_fabricateServo]
  simp [cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery, CardDef.splitFaces,
    CardType.isInstantOrSorcery, fabricateServoPrinted]

/-! ### 9. CR 702.123a / CR 101.2 / CR 118.12 / CR 122.6 / CR 400.7 / CR 608.2d / CR 614.17b / CR 702.26b / CR 800.4b — Resolution Cost Payability, Optional Dispatch, Answering & Continuation Resumption -/

/-- CR 118.12 / CR 702.123a: `splitResolutionNonManaCost` classifies `fabricateCounterCost n` as
a single direct counter-placement cost with zero interactive object picks. -/
theorem splitResolutionNonManaCost_fabricateCounterCost (n : Nat) :
    splitResolutionNonManaCost (KeywordAbility.fabricateCounterCost n) =
      some (#[.putCounters (.const (Int.ofNat n)) .plusOnePlusOne .self], #[]) := by
  unfold splitResolutionNonManaCost KeywordAbility.fabricateCounterCost CostSpec.ofItem
  dsimp only [Id.run]
  rw [← Array.forIn_toList]
  rfl

/-- CR 702.123a / CR 101.2 / CR 118.12 / CR 122.6 / CR 400.7 / CR 614.17b / CR 702.26b: Exact
evaluation of `canPayResolutionNonManaCost` for `fabricateCounterCost n` (`times = 1`). -/
theorem canPayResolutionNonManaCost_fabricate_eq (g : Game) (p : PlayerId) (n : Nat)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n) sourceId guard 1 =
      (sourceId.bind g.findObject?).any fun o =>
        o.isOnBattlefield && (n == 0 || !g.cantPutCountersOn o .plusOnePlusOne n) := by
  unfold canPayResolutionNonManaCost
  rw [splitResolutionNonManaCost_fabricateCounterCost]
  dsimp only [KeywordAbility.fabricateCounterCost, CostSpec.ofItem, Id.run]
  rw [ite_eq_right (by intro h; cases h)]
  rw [← Array.forIn_toList]
  dsimp only [ForIn.forIn, ForIn'.forIn', List.forIn', List.forIn'.loop, Bind.bind, Pure.pure, Id.instMonad]
  rw [evalValue_const_fab]
  have hmul : (Int.ofNat n).toNat * 1 = n := Nat.mul_one n
  rw [hmul]
  cases h : (sourceId.bind g.findObject?).any fun o =>
      o.isOnBattlefield && (n == 0 || !g.cantPutCountersOn o .plusOnePlusOne n) with
  | false => rfl
  | true =>
    simp; rfl

/-- CR 702.123a / CR 101.2 / CR 118.12 / CR 122.4 / CR 122.6 / CR 400.7 / CR 614.17b / CR 702.26b:
Exact iff characterization of when Fabricate's CR 118.12 counter-placement cost is payable during
resolution: iff `sourceId.bind g.findObject?` resolves to a phased-in battlefield permanent `o` and
either `n = 0` or `g.cantPutCountersOn o .plusOnePlusOne n = false`. -/
theorem canPayResolutionNonManaCost_fabricate_iff (g : Game) (p : PlayerId) (n : Nat)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n) sourceId guard 1 = true ↔
      ∃ o, sourceId.bind g.findObject? = some o ∧
        o.isOnBattlefield = true ∧
        (n = 0 ∨ g.cantPutCountersOn o .plusOnePlusOne n = false) := by
  rw [canPayResolutionNonManaCost_fabricate_eq]
  cases hsrc : sourceId.bind g.findObject? with
  | none =>
    simp
  | some o =>
    simp only [Option.any_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', Option.some.injEq, exists_eq_left']

/-- CR 400.7 / CR 608.2d / CR 702.123a: When the Fabricate permanent no longer exists under its
triggering `ObjectId` (e.g. blinked into a new object), the counter-placement cost is unpayable. -/
theorem canPayResolutionNonManaCost_fabricate_missing_false (g : Game) (p : PlayerId) (n : Nat)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (hmiss : sourceId.bind g.findObject? = none) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n) sourceId guard 1 =
      false := by
  rw [canPayResolutionNonManaCost_fabricate_eq, hmiss]
  rfl

/-- CR 608.2d / CR 704.5f / CR 702.123a: When the Fabricate permanent has left the battlefield
(e.g. died to 0-toughness SBA, bounced, or exiled before resolution), the counter-placement cost
is unpayable. -/
theorem canPayResolutionNonManaCost_fabricate_offBattlefield_false (g : Game) (p : PlayerId)
    (n : Nat) (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hzone : o.zone ≠ .battlefield) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n) sourceId guard 1 =
      false := by
  rw [canPayResolutionNonManaCost_fabricate_eq, hsrc]
  have hbf : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    have hneq : (o.zone == .battlefield) = false := beq_false_of_ne hzone
    simp [hneq]
  simp [hbf]

/-- CR 702.26b / CR 608.2d / CR 702.123a: When the Fabricate permanent is phased out on the
battlefield (`o.status.phasedOut = true`), the counter-placement cost is unpayable. -/
theorem canPayResolutionNonManaCost_fabricate_phasedOut_false (g : Game) (p : PlayerId)
    (n : Nat) (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hph : o.status.phasedOut = true) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n) sourceId guard 1 =
      false := by
  rw [canPayResolutionNonManaCost_fabricate_eq, hsrc]
  have hbf : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    simp [hph]
  simp [hbf]

/-- CR 101.2 / CR 614.17b / CR 702.123a: For `n > 0`, when `+1/+1` counters can't be put on the
Fabricate permanent (*Solemnity*, `g.cantHaveCountersPutOn o .plusOnePlusOne = true`), the
counter-placement cost is unpayable—triggering the automatic Servo-token fallback. -/
theorem canPayResolutionNonManaCost_fabricate_cantHave_pos_false (g : Game) (p : PlayerId)
    (n : Nat) (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (hpos : 0 < n)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hcant : g.cantHaveCountersPutOn o .plusOnePlusOne = true) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n) sourceId guard 1 =
      false := by
  rw [canPayResolutionNonManaCost_fabricate_eq, hsrc]
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hcp : g.cantPutCountersOn o .plusOnePlusOne n = true := by
    unfold Game.cantPutCountersOn
    simp [hpos, hcant]
  simp [hne, hcp]

/-- CR 122.6 / CR 702.123a: For `Fabricate 0` (`n = 0`), a phased-in battlefield permanent
satisfies `canPayResolutionNonManaCost = true` even when `cantHaveCountersPutOn` is `true`
(putting 0 counters is vacuously legal and emits no counter event). -/
theorem canPayResolutionNonManaCost_fabricate_zero_onBattlefield_true (g : Game) (p : PlayerId)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hbf : o.isOnBattlefield = true) :
    g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost 0) sourceId guard 1 =
      true := by
  rw [canPayResolutionNonManaCost_fabricate_eq, hsrc]
  simp [hbf]

/-- CR 113.7a / CR 603.3a / CR 800.4b: Evaluating `PlayerExpr.you` under `interpEnv g ctx`
returns `#[ctx.controller]` when `ctx.controller` is still in the game and `#[]` otherwise,
independently of `ctx.sourceId`. -/
theorem evalPlayer_you_interpEnv_fab (g : Game) (ctx : InterpCtx) :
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
    simp [EvalExpr.boardState, hlb]
  rw [hst]
  unfold EvalExpr.evalPlayerLeaf
  simp [hctrl]

private theorem find_evalPlayer_you_live_fab (g : Game) (ctx : InterpCtx)
    (hlive : g.stillInGame ctx.controller = true) :
    (EvalExpr.evalPlayer g (interpEnv g ctx) .you).find? g.stillInGame = some ctx.controller := by
  simp only [evalPlayer_you_interpEnv_fab, hlive, ↓reduceIte]
  rw [Array.find?_eq_some_iff_getElem]
  exact ⟨hlive, 0, Nat.zero_lt_one, rfl, fun j hj => by omega⟩

private theorem find_evalPlayer_you_departed_fab (g : Game) (ctx : InterpCtx)
    (hdep : g.stillInGame ctx.controller = false) :
    (EvalExpr.evalPlayer g (interpEnv g ctx) .you).find? g.stillInGame = none := by
  simp only [evalPlayer_you_interpEnv_fab, hdep, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 800.4b / CR 702.123a: Stepping `(fabricateTrigger n).effect.body` in `stepInterpInstr` when
`ctx.controller` has already left the game skips the prompt and queues `#[fabricateCreateInstr n]`
(which then no-ops in `execCreate_fabricate_departed`), leaving `g` unchanged. -/
theorem stepInterpInstr_fabricate_departed (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (n : Nat)
    (hdep : g.stillInGame ctx.controller = false) :
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    stepInterpInstr g ctx queue pc stack (KeywordAbility.fabricateTrigger n).effect.body =
      (g, { ctx, queue := #[KeywordAbility.fabricateCreateInstr n], pc := 0, stack := baseStack }, false) := by
  intro baseStack
  have hopt : stepInterpOptional g ctx queue pc stack .you
      (some (KeywordAbility.fabricateCounterCost n)) .noop (KeywordAbility.fabricateCreateInstr n) 1 =
      (g, { ctx, queue := #[KeywordAbility.fabricateCreateInstr n], pc := 0, stack := baseStack }) := by
    unfold stepInterpOptional
    dsimp only
    rw [find_evalPlayer_you_departed_fab g ctx hdep]
    rfl
  show (let p := (stepInterpOptional g ctx queue pc stack .you (some (KeywordAbility.fabricateCounterCost n)) .noop (KeywordAbility.fabricateCreateInstr n) 1); (p.1, p.2, false)) = _
  rw [hopt]

/-- CR 702.123a / CR 101.2 / CR 400.7 / CR 608.2d / CR 614.17b / CR 702.26b: Stepping
`(fabricateTrigger n).effect.body` in `stepInterpInstr` for a live controller when
`fabricateCounterCost n` is unpayable (`canPayResolutionNonManaCost = false`—permanent left the
battlefield, died to 0-toughness SBA, blinked, phased out, or blocked by *Solemnity* with `n > 0`)
skips the prompt and automatically queues `#[fabricateCreateInstr n]` (creating `n` Servos) with
`g` unchanged. -/
theorem stepInterpInstr_fabricate_unpayable_fallback (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (n : Nat)
    (hlive : g.stillInGame ctx.controller = true)
    (hcant : g.canPayResolutionNonManaCost ctx.controller (KeywordAbility.fabricateCounterCost n)
      ctx.sourceId = false) :
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    stepInterpInstr g ctx queue pc stack (KeywordAbility.fabricateTrigger n).effect.body =
      (g, { ctx, queue := #[KeywordAbility.fabricateCreateInstr n], pc := 0, stack := baseStack }, false) := by
  intro baseStack
  have hne : KeywordAbility.fabricateCreateInstr n ≠ .noop := by
    intro h; cases h
  have hopt := stepInterpOptional_putCountersSelf_unpayable g ctx queue pc stack .you ctx.controller n
    .plusOnePlusOne .noop (KeywordAbility.fabricateCreateInstr n)
    (find_evalPlayer_you_live_fab g ctx hlive) hne hcant
  show (let p := (stepInterpOptional g ctx queue pc stack .you (some (KeywordAbility.fabricateCounterCost n)) .noop (KeywordAbility.fabricateCreateInstr n) 1); (p.1, p.2, false)) = _
  dsimp only [KeywordAbility.fabricateCounterCost]
  rw [hopt]

/-- CR 702.123a / CR 118.12 / CR 608.2d: Stepping `(fabricateTrigger n).effect.body` in
`stepInterpInstr` for a live controller when `fabricateCounterCost n` is payable opens a
`Pending.resolutionChoice ctx.controller (.chooseBool ...)` prompt carrying
`cost? = some (fabricateCounterCost n)`, `maxTimes = 1`, `defaultAns = .decline`, `kind = .interp`,
and `sourceId = ctx.sourceId`, and pushes
`.afterOptionalCost .you (fabricateCounterCost n) .noop (fabricateCreateInstr n) g.events.size 0 none 1`
onto the continuation stack. -/
theorem stepInterpInstr_fabricate_payable_prompt (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (n : Nat)
    (hlive : g.stillInGame ctx.controller = true)
    (hcan : g.canPayResolutionNonManaCost ctx.controller (KeywordAbility.fabricateCounterCost n)
      ctx.sourceId = true) :
    let cost := KeywordAbility.fabricateCounterCost n
    let createInstr := KeywordAbility.fabricateCreateInstr n
    let (g1, st1, done) := stepInterpInstr g ctx queue pc stack (KeywordAbility.fabricateTrigger n).effect.body
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    st1 = { ctx, queue := #[], pc := 0,
            stack := baseStack.push (.afterOptionalCost .you cost .noop createInstr g.events.size 0 none 1) } ∧
    done = false ∧
    (∃ guard, g1.pending = .resolutionChoice ctx.controller
      (.chooseBool s!"may pay {cost.toNotation} (accept), or decline"
        (some cost) 1 .decline .interp ctx.sourceId guard)) := by
  have hstep := stepInterpOptional_putCountersSelf_payable g ctx queue pc stack .you ctx.controller
    n .plusOnePlusOne .noop (KeywordAbility.fabricateCreateInstr n)
    (find_evalPlayer_you_live_fab g ctx hlive) hcan
  exact ⟨hstep.1, rfl, hstep.2⟩

/-- CR 702.123a / CR 118.12 / CR 608.2d: Declining the Fabricate resolution prompt logs
`"{player} declines"`, delivers `(false, 0)` to the `.afterOptionalCost` continuation frame, and
finishes the resolution choice (leading to Servo token creation). -/
theorem answerChooseBool_fabricate_decline (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (n : Nat)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (st : InterpState) (startIdx : Nat) (accepted? : Option Bool) (paidTimes : Nat)
    (hdeclLog : guard.declineLog? = none)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.afterOptionalCost .you
      (KeywordAbility.fabricateCounterCost n) .noop (KeywordAbility.fabricateCreateInstr n)
      startIdx 0 accepted? paidTimes)) :
    answerChooseBool g p resolvingForObj prompt (some (KeywordAbility.fabricateCounterCost n))
      1 .interp sourceId guard .decline =
      .ok (((g.logMsg s!"{g.playerName p} declines").deliverBoolChoice false 0).finishResolutionChoice) :=
  answerChooseBool_interp_afterOptionalCost_decline g p resolvingForObj prompt
    (some (KeywordAbility.fabricateCounterCost n)) 1 sourceId guard st .you
    (KeywordAbility.fabricateCounterCost n) .noop (KeywordAbility.fabricateCreateInstr n)
    startIdx 0 accepted? paidTimes hdeclLog htop hback

/-- CR 702.123a / CR 118.12 / CR 122.6: Accepting a `Fabricate 0` resolution prompt while the
permanent is phased-in on the battlefield puts zero counters (emitting no counter event) and
delivers `(true, 1)` to the interpreter. -/
theorem answerChooseBool_fabricate_accept_zero (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (honce : guard.optionalOnceSource? = none)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hbf : o.isOnBattlefield = true) :
    answerChooseBool g p resolvingForObj prompt (some (KeywordAbility.fabricateCounterCost 0))
      1 .interp sourceId guard .accept =
      .ok ((g.deliverBoolChoice true 1).finishResolutionChoice) :=
  answerChooseBool_interp_putCountersSelf_accept_zero g p resolvingForObj prompt .plusOnePlusOne
    sourceId guard o honce hsrc hbf
    (canPayResolutionNonManaCost_fabricate_zero_onBattlefield_true g p sourceId guard o hsrc hbf)

/-- CR 702.123a / CR 118.12 / CR 614.16: Accepting a `Fabricate n` (`n > 0`) resolution prompt
while the permanent `o` is phased-in on the battlefield and can receive `+1/+1` counters invokes
`putCountersDeferredLog o.id .plusOnePlusOne n (some p) (.playerPutsOn p)` with
`cause := some (.costPayment .putCounters p forObj)` (the CR 614.16 cost-payment cause) and
delivers `(true, 1)` to the interpreter. -/
theorem answerChooseBool_fabricate_accept_pos (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (n : Nat)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (hpos : 0 < n)
    (honce : guard.optionalOnceSource? = none)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hbf : o.isOnBattlefield = true)
    (hnotCant : g.cantPutCountersOn o .plusOnePlusOne n = false) :
    let forObj :=
      if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
      else g.resolvingAbility <|> g.resolvingSpell
    let g1 := g.putCountersDeferredLog o.id .plusOnePlusOne n (some p) (.playerPutsOn p)
      (cause := some (.costPayment .putCounters p forObj))
    answerChooseBool g p resolvingForObj prompt (some (KeywordAbility.fabricateCounterCost n))
      1 .interp sourceId guard .accept =
      .ok ((g1.deliverBoolChoice true 1).finishResolutionChoice) :=
  answerChooseBool_interp_putCountersSelf_accept_pos g p resolvingForObj prompt n .plusOnePlusOne
    sourceId guard o hpos honce hsrc hbf hnotCant
    ((canPayResolutionNonManaCost_fabricate_iff g p n sourceId guard).mpr
      ⟨o, hsrc, hbf, Or.inr hnotCant⟩)

/-- CR 702.123a / CR 118.12 / CR 614.17b: Attempting to accept the Fabricate counter-placement
prompt when `canPayResolutionNonManaCost = false` is rejected with an error. -/
theorem answerChooseBool_fabricate_accept_unpayable_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (n : Nat)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (hcant : g.canPayResolutionNonManaCost p (KeywordAbility.fabricateCounterCost n)
      sourceId guard 1 = false) :
    answerChooseBool g p resolvingForObj prompt (some (KeywordAbility.fabricateCounterCost n))
      1 .interp sourceId guard .accept =
      .error s!"{g.playerName p} cannot pay {(KeywordAbility.fabricateCounterCost n).toNotation}" :=
  answerChooseBool_interp_putCountersSelf_unpayable_error g p resolvingForObj prompt n
    .plusOnePlusOne sourceId guard hcant

/-- CR 702.123a / CR 118.12: Resuming Fabricate's `.afterOptionalCost` continuation after
accepting (`some true`, `paidTimes = 1`) leaves `g`, `ctx`, and `stack` unchanged and queues
`#[.noop]`—creating zero Servo tokens. -/
theorem stepInterpCont_fabricate_accepted (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (n startIdx : Nat) :
    stepInterpCont g ctx queue pc stack
      (.afterOptionalCost .you (KeywordAbility.fabricateCounterCost n) .noop
        (KeywordAbility.fabricateCreateInstr n) startIdx 0 (some true) 1) =
      (g, { ctx, queue := #[.noop], pc := 0, stack }) :=
  stepInterpCont_afterOptionalCost_accepted_putCounters_noop g ctx queue pc stack .you n
    .plusOnePlusOne (KeywordAbility.fabricateCreateInstr n) startIdx

/-- CR 702.123a / CR 118.12: Resuming Fabricate's `.afterOptionalCost` continuation after
declining (`accepted?.getD false = false`) leaves `g`, `ctx`, and `stack` unchanged and queues
`#[fabricateCreateInstr n]` to create `n` Servo tokens. -/
theorem stepInterpCont_fabricate_declined (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (n startIdx : Nat)
    (accepted? : Option Bool) (paidTimes : Nat)
    (hdec : accepted?.getD false = false) :
    stepInterpCont g ctx queue pc stack
      (.afterOptionalCost .you (KeywordAbility.fabricateCounterCost n) .noop
        (KeywordAbility.fabricateCreateInstr n) startIdx 0 accepted? paidTimes) =
      (g, { ctx, queue := #[KeywordAbility.fabricateCreateInstr n], pc := 0, stack }) :=
  stepInterpCont_afterOptionalCost_declined g ctx queue pc stack .you
    (KeywordAbility.fabricateCounterCost n) .noop (KeywordAbility.fabricateCreateInstr n)
    startIdx 0 accepted? paidTimes hdec (by intro h; cases h)

/-! ### 10. CR 614.16 / CR 616.1 / CR 101.2 / CR 122.6 — Counter-Payment Pipeline & Replacement Semantics -/

/-- CR 122.6 / CR 702.123a: `putCountersDeferredLog` with `n = 0` is an exact no-op. -/
theorem putCountersDeferredLog_fabricate_zero (g : Game) (oid : ObjectId) (p : PlayerId)
    (cause : Option EventCause) :
    g.putCountersDeferredLog oid .plusOnePlusOne 0 (some p) (.playerPutsOn p) (cause := cause) =
      g := rfl

/-- When `g.sbaPaused = true`, `putCountersDeferredLog` with `n > 0` chains a `.putCounters` work
step without prematurely modifying counters. -/
theorem putCountersDeferredLog_fabricate_sbaPaused (g : Game) (oid : ObjectId) (n : Nat)
    (p : PlayerId) (cause : Option EventCause)
    (hpos : 0 < n) (hpaused : g.sbaPaused = true) :
    g.putCountersDeferredLog oid .plusOnePlusOne n (some p) (.playerPutsOn p) (cause := cause) =
      g.chainWork (.putCounters oid .plusOnePlusOne n (some p) cause (some (.playerPutsOn p)) false false) := by
  unfold putCountersDeferredLog putCountersCore
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [hne, hpaused]

private local instance instReflBEqEffectIdFab : ReflBEq EffectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqCounterKindFab : ReflBEq CounterKind where
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact Nat.beq_refl a.ctorIdx

private local instance instReflBEqColorFab : ReflBEq Color where
  rfl {a} := by cases a <;> rfl

private local instance instReflBEqCardTypeFab : ReflBEq CardType where
  rfl {a} := Nat.beq_refl a.ctorIdx

private local instance instReflBEqCardSubtypeFab : ReflBEq CardSubtype where
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

private local instance instReflBEqAttackTargetFab : ReflBEq AttackTarget where
  rfl {a} := by
    change instBEqAttackTarget.beq a a = true
    cases a <;> unfold instBEqAttackTarget.beq <;> simp

private local instance instReflBEqReplacementEffectKindFab : ReflBEq ReplacementEffectKind where
  rfl {a} := by
    change instBEqReplacementEffectKind.beq a a = true
    cases a <;> first | rfl | (unfold instBEqReplacementEffectKind.beq; dsimp only [ReplacementEffectKind.ctorIdx]; simp)

private local instance instReflBEqReplacementIdFab : ReflBEq ReplacementId where
  rfl {a} := by
    change instBEqReplacementId.beq a a = true
    cases a
    unfold instBEqReplacementId.beq
    simp

private theorem runReplacementLoopPure_empty_fab {α β : Type} (g : Game) (init : α)
    (collect : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied order : Array ReplacementId) (steps : Nat)
    (hemp : collect init = #[]) :
    g.runReplacementLoopPure init collect applyChosen applied order (steps + 1) =
      { state := init, applied := applied, choice? := none, remainingOrder := order } := by
  unfold Game.runReplacementLoopPure Game.runReplacementLoop Game.runReplacementLoopGo
  simp [hemp, Game.selectNextReplacementStep]

private theorem selectReplacementFromPool_singleton_fab (c : ReplacementCandidate)
    (chooser : PlayerId)
    (hnotPrompt : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false) :
    Game.selectReplacementFromPool #[c] chooser #[] = .chosen c #[] := by
  simp only [Bool.or_eq_false_iff] at hnotPrompt
  unfold Game.selectReplacementFromPool
  simp [hnotPrompt]

private theorem selectNextReplacementStep_singleton_unapplied_fab (g : Game)
    (c : ReplacementCandidate) (applied : Array ReplacementId)
    (hnotApp : applied.contains c.id = false)
    (hnotPrompt : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false) :
    g.selectNextReplacementStep #[c] applied #[] = .chosen c #[] := by
  unfold Game.selectNextReplacementStep
  have hunapp : (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[c] := by
    apply Array.ext'; rw [Array.toList_filter]; simp [hnotApp]
  have hmin : (#[c] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = c.tier.rank := by
    rw [← Array.foldl_toList]; simp only [List.foldl_cons, List.foldl_nil]
    cases c.tier <;> decide
  have hinTier : (#[c] : Array ReplacementCandidate).filter
      (fun x => x.tier.rank == (#[c] : Array ReplacementCandidate).foldl (fun m y => min m y.tier.rank) 100) = #[c] := by
    rw [hmin]
    apply Array.ext'; rw [Array.toList_filter]; simp
  have hsz : 0 < (#[c] : Array ReplacementCandidate).size := Nat.zero_lt_one
  dsimp only
  rw [hunapp]
  simp only [hsz, ↓reduceDIte]
  have hstep : ∀ (pool : Array ReplacementCandidate) (chooser : PlayerId),
      pool = #[c] → Game.selectReplacementFromPool pool chooser #[] = .chosen c #[] := by
    intro pool chooser hp; subst hp; exact selectReplacementFromPool_singleton_fab c chooser hnotPrompt
  apply hstep
  rw [hinTier]
  cases hf : g.apnapPlayers.find? (fun p => (#[c] : Array ReplacementCandidate).any (fun x =>
      (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
  | none => rfl
  | some p =>
    have hpred := Array.find?_some hf
    rw [← Array.any_toList] at hpred
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hpred
    apply Array.ext'; rw [Array.toList_filter]; simp [hpred]

private theorem selectNextReplacementStep_singleton_applied_fab (g : Game)
    (c : ReplacementCandidate) (applied order : Array ReplacementId)
    (happ : applied.contains c.id = true) :
    g.selectNextReplacementStep #[c] applied order = .none := by
  unfold Game.selectNextReplacementStep
  have hunapp : (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[] := by
    apply Array.ext'; rw [Array.toList_filter]; simp [happ]
  dsimp only
  rw [hunapp]
  rfl

private theorem selectNextReplacementStep_pair_firstApplied_secondUnapplied_fab (g : Game)
    (c1 c2 : ReplacementCandidate) (applied : Array ReplacementId)
    (happ1 : applied.contains c1.id = true)
    (hnotApp2 : applied.contains c2.id = false)
    (hnotPrompt2 : (c2.id.kind == .asEntersChooseCreatureTypePrompt ||
      c2.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c2.id.kind == .asEntersChooseCardNamePrompt ||
      c2.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c2.id.kind == .asEntersPayLifePrompt) = false) :
    g.selectNextReplacementStep #[c1, c2] applied #[] = .chosen c2 #[] := by
  unfold Game.selectNextReplacementStep
  have hunapp : (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[c2] := by
    apply Array.ext'; rw [Array.toList_filter]; simp [happ1, hnotApp2]
  have hmin : (#[c2] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = c2.tier.rank := by
    rw [← Array.foldl_toList]; simp only [List.foldl_cons, List.foldl_nil]
    cases c2.tier <;> decide
  have hinTier : (#[c2] : Array ReplacementCandidate).filter
      (fun x => x.tier.rank == (#[c2] : Array ReplacementCandidate).foldl (fun m y => min m y.tier.rank) 100) = #[c2] := by
    rw [hmin]
    apply Array.ext'; rw [Array.toList_filter]; simp
  have hsz : 0 < (#[c2] : Array ReplacementCandidate).size := Nat.zero_lt_one
  dsimp only
  rw [hunapp]
  simp only [hsz, ↓reduceDIte]
  have hstep : ∀ (pool : Array ReplacementCandidate) (chooser : PlayerId),
      pool = #[c2] → Game.selectReplacementFromPool pool chooser #[] = .chosen c2 #[] := by
    intro pool chooser hp; subst hp; exact selectReplacementFromPool_singleton_fab c2 chooser hnotPrompt2
  apply hstep
  rw [hinTier]
  cases hf : g.apnapPlayers.find? (fun p => (#[c2] : Array ReplacementCandidate).any (fun x =>
      (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
  | none => rfl
  | some p =>
    have hpred := Array.find?_some hf
    rw [← Array.any_toList] at hpred
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hpred
    apply Array.ext'; rw [Array.toList_filter]; simp [hpred]

private theorem selectNextReplacementStep_pair_bothApplied_fab (g : Game)
    (c1 c2 : ReplacementCandidate) (applied order : Array ReplacementId)
    (happ1 : applied.contains c1.id = true)
    (happ2 : applied.contains c2.id = true) :
    g.selectNextReplacementStep #[c1, c2] applied order = .none := by
  unfold Game.selectNextReplacementStep
  have hunapp : (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[] := by
    apply Array.ext'; rw [Array.toList_filter]; simp [happ1, happ2]
  dsimp only
  rw [hunapp]
  rfl

private theorem runReplacementLoopPure_singleton_fab {α β : Type} (g : Game) (init : α)
    (collect : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied : Array ReplacementId) (steps : Nat)
    (c : ReplacementCandidate) (payload : β)
    (hnotApp : applied.contains c.id = false)
    (hnotPrompt : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false)
    (hstep0 : collect init = #[(c, payload)])
    (hstep1 : collect (applyChosen init c payload) = #[(c, payload)]) :
    g.runReplacementLoopPure init collect applyChosen applied #[] (steps + 2) =
      { state := applyChosen init c payload, applied := applied.push c.id, choice? := none, remainingOrder := #[] } := by
  unfold Game.runReplacementLoopPure Game.runReplacementLoop Game.runReplacementLoopGo
  have hmap : (#[(c, payload)] : Array (ReplacementCandidate × β)).map Prod.fst = #[c] := by simp
  have hfind : (#[(c, payload)] : Array (ReplacementCandidate × β)).find? (fun p => p.1.id == c.id) = some (c, payload) := by
    rw [Array.find?_eq_some_iff_getElem]
    exact ⟨beq_self_eq_true c.id, 0, Nat.zero_lt_one, rfl, fun j hj => by omega⟩
  have hpushEx : Game.pushExtraApplied (applied.push c.id) #[] = applied.push c.id := rfl
  have hcont : (applied.push c.id).contains c.id = true := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_push, List.any_append]
    simp
  simp only [hstep0, hmap, selectNextReplacementStep_singleton_unapplied_fab g c applied hnotApp hnotPrompt,
    hfind, hpushEx, Bool.false_eq_true, ↓reduceIte]
  unfold Game.runReplacementLoopGo
  simp only [hstep1, hmap, selectNextReplacementStep_singleton_applied_fab g c (applied.push c.id) #[] hcont]

private theorem runReplacementLoopPure_twoStep_fab {α β : Type} (g : Game) (init : α)
    (collect : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied : Array ReplacementId) (steps : Nat)
    (c1 c2 : ReplacementCandidate) (p1 p2 : β)
    (hne12 : (c1.id == c2.id) = false)
    (hne21 : (c2.id == c1.id) = false)
    (hnotApp1 : applied.contains c1.id = false)
    (hnotApp2 : applied.contains c2.id = false)
    (hnotPrompt1 : (c1.id.kind == .asEntersChooseCreatureTypePrompt ||
      c1.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c1.id.kind == .asEntersChooseCardNamePrompt ||
      c1.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c1.id.kind == .asEntersPayLifePrompt) = false)
    (hnotPrompt2 : (c2.id.kind == .asEntersChooseCreatureTypePrompt ||
      c2.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c2.id.kind == .asEntersChooseCardNamePrompt ||
      c2.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c2.id.kind == .asEntersPayLifePrompt) = false)
    (hstep0 : collect init = #[(c1, p1)])
    (hstep1 : collect (applyChosen init c1 p1) = #[(c1, p1), (c2, p2)])
    (hstep2 : collect (applyChosen (applyChosen init c1 p1) c2 p2) = #[(c1, p1), (c2, p2)]) :
    g.runReplacementLoopPure init collect applyChosen applied #[] (steps + 3) =
      { state := applyChosen (applyChosen init c1 p1) c2 p2
        applied := (applied.push c1.id).push c2.id
        choice? := none
        remainingOrder := #[] } := by
  unfold Game.runReplacementLoopPure Game.runReplacementLoop Game.runReplacementLoopGo
  have hmap1 : (#[(c1, p1)] : Array (ReplacementCandidate × β)).map Prod.fst = #[c1] := by simp
  have hmap2 : (#[(c1, p1), (c2, p2)] : Array (ReplacementCandidate × β)).map Prod.fst = #[c1, c2] := by simp
  have hfind1 : (#[(c1, p1)] : Array (ReplacementCandidate × β)).find? (fun p => p.1.id == c1.id) = some (c1, p1) := by
    rw [Array.find?_eq_some_iff_getElem]
    exact ⟨beq_self_eq_true c1.id, 0, Nat.zero_lt_one, rfl, fun j hj => by omega⟩
  have hfind2 : (#[(c1, p1), (c2, p2)] : Array (ReplacementCandidate × β)).find? (fun p => p.1.id == c2.id) = some (c2, p2) := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨beq_self_eq_true c2.id, 1, by simp, rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [hne12]
  have hpushEx1 : Game.pushExtraApplied (applied.push c1.id) #[] = applied.push c1.id := rfl
  have hpushEx2 : Game.pushExtraApplied ((applied.push c1.id).push c2.id) #[] =
      (applied.push c1.id).push c2.id := rfl
  have hcont1_1 : (applied.push c1.id).contains c1.id = true := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_push, List.any_append]
    simp
  have hnotCont1_2 : (applied.push c1.id).contains c2.id = false := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_push, List.any_append]
    have ha : applied.toList.any (c2.id == ·) = false := by
      rw [Array.contains_eq_any_beq, ← Array.any_toList] at hnotApp2
      exact hnotApp2
    simp [ha, hne21]
  have hcont2_1 : ((applied.push c1.id).push c2.id).contains c1.id = true := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_push, List.any_append]
    simp
  have hcont2_2 : ((applied.push c1.id).push c2.id).contains c2.id = true := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_push, List.any_append]
    simp
  simp only [hstep0, hmap1, selectNextReplacementStep_singleton_unapplied_fab g c1 applied hnotApp1 hnotPrompt1,
    hfind1, hpushEx1, Bool.false_eq_true, ↓reduceIte]
  unfold Game.runReplacementLoopGo
  simp only [hstep1, hmap2,
    selectNextReplacementStep_pair_firstApplied_secondUnapplied_fab g c1 c2 (applied.push c1.id)
      hcont1_1 hnotCont1_2 hnotPrompt2,
    hfind2, hpushEx2, Bool.false_eq_true, ↓reduceIte]
  unfold Game.runReplacementLoopGo
  simp only [hstep2, hmap2,
    selectNextReplacementStep_pair_bothApplied_fab g c1 c2 ((applied.push c1.id).push c2.id) #[]
      hcont2_1 hcont2_2]

/-- CR 122.6 / CR 702.123a: `replaceCountersPutChoice` returns `0` with no pause when `n = 0`. -/
theorem replaceCountersPutChoice_fabricate_zero (g : Game) (target : GameObject)
    (putter : Option PlayerId) (applied : Array ReplacementId) (cause : Option EventCause)
    (order : Array ReplacementId) :
    g.replaceCountersPutChoice target .plusOnePlusOne 0
      (putter := putter) (entersWith := false) (applied := applied) (cause := cause)
      (order := order) = (0, applied, cause, none, order) := by
  unfold Game.replaceCountersPutChoice
  simp

/-- CR 101.2 / CR 616.1g / CR 702.123a: When `+1/+1` counters can't be put on `target`
(*Solemnity*, `cantHaveCountersPutOn target .plusOnePlusOne = true`), `replaceCountersPutChoice`
returns `0` counters with no pause. -/
theorem replaceCountersPutChoice_fabricate_cantHave (g : Game) (target : GameObject) (n : Nat)
    (putter : Option PlayerId) (applied : Array ReplacementId) (cause : Option EventCause)
    (order : Array ReplacementId)
    (hcant : g.cantHaveCountersPutOn target .plusOnePlusOne = true) :
    g.replaceCountersPutChoice target .plusOnePlusOne n
      (putter := putter) (entersWith := false) (applied := applied) (cause := cause)
      (order := order) = (0, applied, cause, none, order) := by
  unfold Game.replaceCountersPutChoice
  simp [hcant]

/-- CR 616.1 / CR 702.123a: On a clean board (`g.battlefield = #[]`, `g.activeEffects = #[]`),
`replaceCountersPutChoice` preserves Fabricate's counter count `n` unchanged with no pause. -/
theorem replaceCountersPutChoice_fabricate_clean (g : Game) (target : GameObject) (n : Nat)
    (putter : Option PlayerId) (applied : Array ReplacementId) (cause : Option EventCause)
    (order : Array ReplacementId)
    (hn : n > 0)
    (hcan : g.cantHaveCountersPutOn target .plusOnePlusOne = false)
    (hnoLim : g.maxCountersLimit target .plusOnePlusOne none = none)
    (hnoBf : g.battlefield = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hnoEff : g.activeEffects = #[]) :
    g.replaceCountersPutChoice target .plusOnePlusOne n
      (putter := putter) (entersWith := false) (applied := applied) (cause := cause)
      (order := order) = (n, applied, cause, none, order) := by
  unfold Game.replaceCountersPutChoice
  have hne0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hhr : g.maxCountersHeadroom target .plusOnePlusOne none = none := by
    simp [Game.maxCountersHeadroom, hnoLim]
  have hnone0 : ((none : Option Nat) == some 0) = false := rfl
  simp only [hne0, hcan, hhr, hnone0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self]
  rw [runReplacementLoopPure_empty_fab g (n, cause) _ _ applied order 31]
  simp [hne0, hnoBf, hnoCmd, hnoEff]

/-- CR 614.16 / CR 118.12 / CR 702.123a: Effect-only counter replacements (`effOnly = true`,
e.g. *Doubling Season*'s `"If an effect would put one or more counters on a permanent you control"`)
do NOT apply directly to Fabricate's CR 118.12 counter-payment cost
(`entersWith := false`, `cause := some (.costPayment .putCounters p forObj)`), leaving the exact
count `n` unchanged with zero applied replacements. -/
theorem replaceCountersPutChoice_fabricate_cost_effectOnly_skipped (g : Game)
    (target : GameObject) (n : Nat) (p : PlayerId) (forObj : Option ObjectId)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration) (add mult : Nat)
    (applied : Array ReplacementId) (order : Array ReplacementId)
    (hn : n > 0)
    (hcan : g.cantHaveCountersPutOn target .plusOnePlusOne = false)
    (hnoLim : g.maxCountersLimit target .plusOnePlusOne none = none)
    (hnoBf : g.battlefield = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hdur : g.durationActive dur = true)
    (hspecKind : spec.kind =
      .modifyCountersPut (some target.id) (some .plusOnePlusOne) add mult none none true)
    (heffs : g.activeEffects = #[(eid, .replacement spec dur)]) :
    let cause := some (EventCause.costPayment .putCounters p forObj)
    g.replaceCountersPutChoice target .plusOnePlusOne n
      (putter := some p) (entersWith := false) (applied := applied) (cause := cause)
      (order := order) = (n, applied, cause, none, order) := by
  intro cause
  unfold Game.replaceCountersPutChoice
  have hne0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hhr : g.maxCountersHeadroom target .plusOnePlusOne none = none := by
    simp [Game.maxCountersHeadroom, hnoLim]
  have hnone0 : ((none : Option Nat) == some 0) = false := rfl
  simp only [hne0, hcan, hhr, hnone0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self]
  rw [runReplacementLoopPure_empty_fab g (n, cause) _ _ applied order 31]
  simp [cause, hne0, hnoBf, hnoCmd, heffs, hdur, hspecKind]

/-- CR 614.16 / CR 118.12 / CR 616.1 / CR 702.123a: A non-effect-only counter replacement
(`effOnly = false`, e.g. *Doc Samson* / *Hardened Scales*) DOES apply directly to Fabricate's
CR 118.12 counter-payment cost (`entersWith := false`,
`cause := some (.costPayment .putCounters p forObj)`), producing `n * mult + add` counters and
wrapping `cause` via `wrapReplacedCause` into `some (.replaced spec.id ...)`. -/
theorem replaceCountersPutChoice_fabricate_cost_nonEffectOnly_applies (g : Game)
    (target : GameObject) (n : Nat) (p : PlayerId) (forObj : Option ObjectId)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration) (add mult : Nat)
    (applied : Array ReplacementId)
    (hn : n > 0) (hposRes : n * mult + add > 0)
    (hcan : g.cantHaveCountersPutOn target .plusOnePlusOne = false)
    (hnoLim : g.maxCountersLimit target .plusOnePlusOne none = none)
    (hnoBf : g.battlefield = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hdur : g.durationActive dur = true)
    (hnotApp : applied.contains spec.id = false)
    (hnotPrompt : (spec.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec.id.kind == .asEntersChooseCardNamePrompt ||
      spec.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec.id.kind == .asEntersPayLifePrompt) = false)
    (hspecKind : spec.kind =
      .modifyCountersPut (some target.id) (some .plusOnePlusOne) add mult none none false)
    (heffs : g.activeEffects = #[(eid, .replacement spec dur)]) :
    let cause := some (EventCause.costPayment .putCounters p forObj)
    let expectedCause := g.wrapReplacedCause spec.id cause (some p)
    let (cnt, app', cause', choice?, ord') :=
      g.replaceCountersPutChoice target .plusOnePlusOne n
        (putter := some p) (entersWith := false) (applied := applied) (cause := cause)
        (order := #[])
    cnt = n * mult + add ∧
    app' = applied.push spec.id ∧
    cause' = expectedCause ∧
    choice? = none ∧
    ord' = #[] := by
  intro cause expectedCause
  unfold Game.replaceCountersPutChoice
  have hne0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hneRes : (n * mult + add == 0) = false := beq_false_of_ne (Nat.ne_of_gt hposRes)
  have hwho : (some p : Option PlayerId).orElse (fun _ => g.counterPutter (g.controllerOf target)) = some p := rfl
  have hhr : g.maxCountersHeadroom target .plusOnePlusOne none = none := by
    simp [Game.maxCountersHeadroom, hnoLim]
  have hnone0 : ((none : Option Nat) == some 0) = false := rfl
  simp only [hne0, hcan, hhr, hnone0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self, hwho]
  let affected := ((g.controllerOf target).orElse (fun _ => some p)).getD target.owner
  let spec' : ReplacementSpec := { spec with affectedPlayer := affected }
  let cand : ReplacementCandidate := (ReplacementOrPrevention.replacement spec').toCandidate
  have hcandId : cand.id = spec.id := rfl
  have hmulEq : Int.ofNat n * Int.ofNat mult + Int.ofNat add = Int.ofNat (n * mult + add) := rfl
  have hvalPos : Int.ofNat (n * mult + add) > 0 := Int.ofNat_lt.mpr hposRes
  have htoNat : (Int.ofNat (n * mult + add)).toNat = n * mult + add := rfl
  rw [runReplacementLoopPure_singleton_fab g (n, cause) _ _ applied 30
    cand (Int.ofNat add, mult) hnotApp hnotPrompt]
  · dsimp only
    rw [hmulEq]
    simp only [hvalPos, ↓reduceIte, htoNat, hcandId]
    exact ⟨trivial, trivial, rfl, trivial, trivial⟩
  · simp [cause, hne0, hnoBf, hnoCmd, heffs, hdur, hspecKind, cand, spec', affected]
  · dsimp only
    rw [hmulEq]
    simp only [hvalPos, ↓reduceIte, htoNat]
    simp [cause, hneRes, hnoBf, hnoCmd, heffs, hdur, hspecKind, cand, spec', affected]

/-- CR 614.16 / CR 118.12 / CR 616.1 / CR 702.123a: When BOTH a non-effect-only counter
replacement (`spec1`, `effOnly = false`, e.g. *Doc Samson* with `add1 = 1, mult1 = 1`) and an
effect-only counter replacement (`spec2`, `effOnly = true`, e.g. *Doubling Season* with
`add2 = 0, mult2 = 2`) are active on Fabricate's `.costPayment .putCounters` event:
1. Only `spec1` is eligible on step 1 (since `isEffectPut (some (.costPayment ..)) = false`),
   modifying `n` to `n * mult1 + add1` and wrapping the cause via `wrapReplacedCause` into
   `some (.replaced spec1.id ...)`;
2. On step 2, `isEffectPut (some (.replaced ..)) = true` unlocks `spec2`, modifying the count
   further to `(n * mult1 + add1) * mult2 + add2` with zero interactive pause (`choice? = none`). -/
theorem replaceCountersPutChoice_fabricate_cost_nonEffectOnly_then_effectOnly (g : Game)
    (target : GameObject) (n : Nat) (p : PlayerId) (forObj : Option ObjectId)
    (eid1 eid2 : EffectId) (spec1 spec2 : ReplacementSpec) (dur1 dur2 : EffectDuration)
    (add1 mult1 add2 mult2 : Nat) (applied : Array ReplacementId)
    (hn : n > 0)
    (hpos1 : n * mult1 + add1 > 0)
    (hpos2 : (n * mult1 + add1) * mult2 + add2 > 0)
    (hcan : g.cantHaveCountersPutOn target .plusOnePlusOne = false)
    (hnoLim : g.maxCountersLimit target .plusOnePlusOne none = none)
    (hnoBf : g.battlefield = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hdur1 : g.durationActive dur1 = true)
    (hdur2 : g.durationActive dur2 = true)
    (hneIds12 : (spec1.id == spec2.id) = false)
    (hneIds21 : (spec2.id == spec1.id) = false)
    (hnotApp1 : applied.contains spec1.id = false)
    (hnotApp2 : applied.contains spec2.id = false)
    (hnotPrompt1 : (spec1.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec1.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec1.id.kind == .asEntersChooseCardNamePrompt ||
      spec1.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec1.id.kind == .asEntersPayLifePrompt) = false)
    (hnotPrompt2 : (spec2.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec2.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec2.id.kind == .asEntersChooseCardNamePrompt ||
      spec2.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec2.id.kind == .asEntersPayLifePrompt) = false)
    (hspecKind1 : spec1.kind =
      .modifyCountersPut (some target.id) (some .plusOnePlusOne) add1 mult1 none none false)
    (hspecKind2 : spec2.kind =
      .modifyCountersPut (some target.id) (some .plusOnePlusOne) add2 mult2 none none true)
    (heffs : g.activeEffects = #[(eid1, .replacement spec1 dur1), (eid2, .replacement spec2 dur2)]) :
    let cause := some (EventCause.costPayment .putCounters p forObj)
    let cause1 := g.wrapReplacedCause spec1.id cause (some p)
    let cause2 := g.wrapReplacedCause spec2.id cause1 (some p)
    let (cnt, app', cause', choice?, ord') :=
      g.replaceCountersPutChoice target .plusOnePlusOne n
        (putter := some p) (entersWith := false) (applied := applied) (cause := cause)
        (order := #[])
    cnt = (n * mult1 + add1) * mult2 + add2 ∧
    app' = (applied.push spec1.id).push spec2.id ∧
    cause' = cause2 ∧
    choice? = none ∧
    ord' = #[] := by
  intro cause cause1 cause2
  unfold Game.replaceCountersPutChoice
  have hne0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hne1 : (n * mult1 + add1 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos1)
  have hne2 : ((n * mult1 + add1) * mult2 + add2 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos2)
  have hwho : (some p : Option PlayerId).orElse (fun _ => g.counterPutter (g.controllerOf target)) = some p := rfl
  have hhr : g.maxCountersHeadroom target .plusOnePlusOne none = none := by
    simp [Game.maxCountersHeadroom, hnoLim]
  have hnone0 : ((none : Option Nat) == some 0) = false := rfl
  simp only [hne0, hcan, hhr, hnone0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self, hwho]
  let affected := ((g.controllerOf target).orElse (fun _ => some p)).getD target.owner
  let spec1' : ReplacementSpec := { spec1 with affectedPlayer := affected }
  let spec2' : ReplacementSpec := { spec2 with affectedPlayer := affected }
  let cand1 : ReplacementCandidate := (ReplacementOrPrevention.replacement spec1').toCandidate
  let cand2 : ReplacementCandidate := (ReplacementOrPrevention.replacement spec2').toCandidate
  have hcand1Id : cand1.id = spec1.id := rfl
  have hcand2Id : cand2.id = spec2.id := rfl
  have hmul1 : Int.ofNat n * Int.ofNat mult1 + Int.ofNat add1 = Int.ofNat (n * mult1 + add1) := rfl
  have hval1 : Int.ofNat (n * mult1 + add1) > 0 := Int.ofNat_lt.mpr hpos1
  have hto1 : (Int.ofNat (n * mult1 + add1)).toNat = n * mult1 + add1 := rfl
  have hmul2 : Int.ofNat (n * mult1 + add1) * Int.ofNat mult2 + Int.ofNat add2 =
      Int.ofNat ((n * mult1 + add1) * mult2 + add2) := rfl
  have hval2 : Int.ofNat ((n * mult1 + add1) * mult2 + add2) > 0 := Int.ofNat_lt.mpr hpos2
  have hto2 : (Int.ofNat ((n * mult1 + add1) * mult2 + add2)).toNat =
      (n * mult1 + add1) * mult2 + add2 := rfl
  rw [runReplacementLoopPure_twoStep_fab g (n, cause) _ _ applied 29
    cand1 cand2 (Int.ofNat add1, mult1) (Int.ofNat add2, mult2)
    hneIds12 hneIds21 hnotApp1 hnotApp2 hnotPrompt1 hnotPrompt2]
  · dsimp only
    rw [hmul1]
    simp only [hval1, ↓reduceIte, hto1]
    rw [hmul2]
    simp only [hval2, ↓reduceIte, hto2, hcand1Id, hcand2Id]
    exact ⟨trivial, trivial, rfl, trivial, trivial⟩
  · simp [cause, hne0, hnoBf, hnoCmd, heffs, hdur1, hdur2, hspecKind1, hspecKind2, cand1, spec1', affected]
  · dsimp only
    rw [hmul1]
    simp only [hval1, ↓reduceIte, hto1, hcand1Id]
    unfold wrapReplacedCause
    simp [hne1, hnoBf, hnoCmd, heffs, hdur1, hdur2, hspecKind1, hspecKind2, cand1, cand2, spec1', spec2', affected]
  · dsimp only
    rw [hmul1]
    simp only [hval1, ↓reduceIte, hto1, hcand1Id]
    rw [hmul2]
    simp only [hval2, ↓reduceIte, hto2, hcand2Id]
    unfold wrapReplacedCause
    simp [hne2, hnoBf, hnoCmd, heffs, hdur1, hdur2, hspecKind1, hspecKind2, cand1, cand2, spec1', spec2', affected]

/-! ### 11. CR 702.123a–b / CR 111.1–111.3, 111.7 / CR 113.7a / CR 603.3a / CR 614.1a / CR 616.1 / CR 704.5d / CR 800.4b — Servo Token Creation Fallback, Replacements & Zone Reducers -/

/-- CR 702.123a: Resolving `Fabricate 0`'s fallback (`n = 0`) in `execCreate` creates zero tokens
and leaves `g` completely unchanged (no events, no replacement prompts, no continuations). -/
theorem execCreate_fabricate_zero (g : Game) (ctx : InterpCtx) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat 0)) TokenSpec.fabricateServo {}) =
      (g, #[]) := by
  unfold execCreate
  simp [evalValue_const_fab]

/-- CR 702.123a: Stepping `fabricateCreateInstr 0` in `stepInterpInstr` leaves `g` unchanged and
advances with no continuations. -/
theorem stepInterpInstr_fabricateCreate_zero (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) :
    stepInterpInstr g ctx queue pc stack (KeywordAbility.fabricateCreateInstr 0) =
      (g, { ctx, queue, pc, stack }, false) := by
  change (let (g1, conts) :=
      execCreate g ctx (.tokens .you (.const (Int.ofNat 0)) TokenSpec.fabricateServo {})
    if !conts.isEmpty then
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g1, ({ ctx, queue := #[], pc := 0, stack } : InterpState), false)
    else (g1, ({ ctx, queue, pc, stack } : InterpState), false)) = _
  rw [execCreate_fabricate_zero]
  rfl

/-- CR 800.4b / CR 702.123a: When `ctx.controller` has already left the game
(`g.stillInGame ctx.controller = false`), resolving `fabricateCreateInstr n` in `execCreate`
creates zero tokens and leaves `g` completely unchanged. -/
theorem execCreate_fabricate_departed (g : Game) (ctx : InterpCtx) (n : Nat)
    (hdep : g.stillInGame ctx.controller = false) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat n)) TokenSpec.fabricateServo {}) =
      (g, #[]) := by
  cases n with
  | zero => exact execCreate_fabricate_zero g ctx
  | succ k =>
    unfold execCreate
    dsimp only
    have hval : (EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat (k + 1)))).toNat = k + 1 := by
      rw [evalValue_const_fab]; rfl
    have hne : (k + 1 == 0) = false := by simp
    rw [hval]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, evalPlayer_you_interpEnv_fab, hdep]
    unfold execCreateTokensLoop
    dsimp only [Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl

private theorem execCreateTokensLoop_fabricate_singleton (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (p : PlayerId) (n : Nat) (copyEnv : StoredEvalEnv) (cause : EventCause)
    (hlive : g.stillInGame p = true) :
    execCreateTokensLoop g env ctx #[p] n TokenSpec.fabricateServo {} #[] copyEnv cause =
      let g1 := g.makeTokenSpecBatched p TokenSpec.fabricateServo n ctx.chosenX #[] (some cause)
        copyEnv none none (isEmbalmed := false)
      if g1.sbaPaused || g1.pending != .none then
        (g1, #[])
      else
        (applyAfterTokensEnter g1 env ctx g.events.size p {} cause, #[]) := by
  unfold execCreateTokensLoop
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hrem : (#[p] : Array PlayerId).extract 1 1 = #[] := rfl
  have hget0 : (#[p] : Array PlayerId)[0]? = some p := rfl
  have hsz : (#[p] : Array PlayerId).size = 1 := rfl
  have hr1 : List.range' 0 1 1 = [0] := rfl
  rw [hsz, hr1]
  simp only [List.forIn_cons, List.forIn_nil, hget0, hlive, hrem,
    Option.isSome_none, Option.bind_none, ite_self,
    Array.isEmpty_empty, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, bind]
  generalize g.makeTokenSpecBatched p TokenSpec.fabricateServo n ctx.chosenX #[] (some cause)
    copyEnv none none false = g1
  by_cases hp : (g1.sbaPaused || g1.pending != .none) = true <;> simp [hp]

/-- CR 702.123a / CR 113.7a / CR 603.3a: For a live controller `ctx.controller` and any `n > 0`,
`execCreate` on `fabricateCreateInstr n` delegates directly to `makeTokenSpecBatched` with
`TokenSpec.fabricateServo`, `count = n`, empty `EnterMods`, and empty `extraCounters`, followed
(when not paused) by `applyAfterTokensEnter` with empty `EnterMods`. -/
theorem execCreate_fabricate_live (g : Game) (ctx : InterpCtx) (n : Nat)
    (hpos : 0 < n) (hlive : g.stillInGame ctx.controller = true) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat n)) TokenSpec.fabricateServo {}) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let g1 := g.makeTokenSpecBatched ctx.controller TokenSpec.fabricateServo n ctx.chosenX #[]
        (some cause) env.toStored none none (isEmbalmed := false)
      if g1.sbaPaused || g1.pending != .none then
        (g1, #[])
      else
        (applyAfterTokensEnter g1 env ctx g.events.size ctx.controller {} cause, #[]) := by
  unfold execCreate
  dsimp only
  have hval : (EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat n))).toNat = n := by
    rw [evalValue_const_fab]; rfl
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  rw [hval]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, evalPlayer_you_interpEnv_fab, hlive]
  exact execCreateTokensLoop_fabricate_singleton g (interpEnv g ctx) ctx ctx.controller n
    (interpEnv g ctx).toStored (interpCause g ctx) hlive

/-- CR 702.123a / CR 113.7a / CR 603.3a: For a live controller `ctx.controller` and `n > 1`,
`execCreate` on `fabricateCreateInstr n` reduces directly to `makeTokenSpecBatched`
followed by `applyAfterTokensEnter` when unpaused. -/
theorem execCreate_fabricate_live_gt_one (g : Game) (ctx : InterpCtx) (n : Nat)
    (hgt : 1 < n) (hlive : g.stillInGame ctx.controller = true) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat n)) TokenSpec.fabricateServo {}) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let g1 := g.makeTokenSpecBatched ctx.controller TokenSpec.fabricateServo n ctx.chosenX #[]
        (some cause) env.toStored none none (isEmbalmed := false)
      if g1.sbaPaused || g1.pending != .none then
        (g1, #[])
      else
        (applyAfterTokensEnter g1 env ctx g.events.size ctx.controller {} cause, #[]) :=
  execCreate_fabricate_live g ctx n (Nat.lt_trans Nat.zero_lt_one hgt) hlive

private theorem foldl_fst_preserved_fab {α β γ : Type} (xs : Array α) (init : β × γ)
    (f : β × γ → α → β × γ) (hpres : ∀ acc x, (f acc x).1 = acc.1) :
    (xs.foldl f init).1 = init.1 := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List α) (acc : β × γ), (l.foldl f acc).1 = acc.1 from this xs.toList init
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, hpres]

/-- With empty `EnterMods` (`{}`), `applyAfterTokensEnter` performs no post-entry mutations; when
a batch is still open or `pending ≠ .none`, it is the exact identity on `g`. -/
theorem applyAfterTokensEnter_emptyMods_of_batch_or_pending_fab (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (startEventIdx : Nat) (p : PlayerId) (cause : EventCause)
    (hguard : g.currentBatch.isSome = true ∨ g.pending ≠ .none) :
    applyAfterTokensEnter g env ctx startEventIdx p {} cause = g := by
  unfold applyAfterTokensEnter
  dsimp only
  rw [foldl_fst_preserved_fab (g.tokensCreatedSince startEventIdx) (g, false) _ (fun ⟨g0, b0⟩ tid => by
    dsimp only
    cases g0.findObject? tid with
    | none => rfl
    | some tok =>
      dsimp only
      simp only [Bool.false_eq_true, Bool.or_self, Array.isEmpty_empty, Bool.not_true, ↓reduceIte]
      split <;> rfl)]
  have hdel : (({} : EnterMods).delayedAction? == some .exileWhenSourceLeaves) = false := rfl
  simp only [hdel, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases hguard with hbatch | hpend
  · have hnone : g.currentBatch.isNone = false := by
      cases hb : g.currentBatch with
      | none => simp [hb] at hbatch
      | some _ => rfl
    simp [hnone]
  · have hpeq : (g.pending == .none) = false := by
      cases hp : g.pending with
      | none => exact absurd hp hpend
      | _ => rfl
    simp [hpeq]

/-- CR 702.123a: `makeTokenSpecBatched` with `n = 0` clears `recentTokenIds` and creates no
tokens when not `sbaPaused` (and is a no-op when `sbaPaused`). -/
theorem makeTokenSpecBatched_fabricate_zero (g : Game) (p : PlayerId) (x : Nat)
    (cause : Option EventCause) (copyEnv : StoredEvalEnv) :
    g.makeTokenSpecBatched p TokenSpec.fabricateServo 0 x #[] cause copyEnv none none false =
      if g.sbaPaused then g else g.change (.recentTokenIds #[]) := by
  unfold makeTokenSpecBatched
  cases g.sbaPaused <;> simp

/-- CR 800.4b / CR 702.123a: `makeTokenSpecBatched` creates no tokens when `p` has left the game
(`g.stillInGame p = false`). -/
theorem makeTokenSpecBatched_fabricate_departed (g : Game) (p : PlayerId) (n x : Nat)
    (cause : Option EventCause) (copyEnv : StoredEvalEnv) (hdep : g.stillInGame p = false) :
    g.makeTokenSpecBatched p TokenSpec.fabricateServo n x #[] cause copyEnv none none false =
      if g.sbaPaused then g else g.change (.recentTokenIds #[]) := by
  unfold makeTokenSpecBatched
  cases g.sbaPaused <;> simp [hdep]

/-- CR 702.123a / CR 111.5: For a live controller `p`, `n > 0`, and `sbaPaused = false`,
`createKindTokens` on `TokenSpec.fabricateServo` unconditionally resolves `fabricateServoPrinted`
and delegates directly to `createToken` with `count := n`, `tapped := false`, `attacking := false`,
and `extraCounters := #[]`. -/
theorem createKindTokens_fabricate_live (g : Game) (p : PlayerId) (n x : Nat)
    (resetRecent : Bool) (cause : Option EventCause) (copyEnv : StoredEvalEnv)
    (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true) (hpos : 0 < n) :
    g.createKindTokens p TokenSpec.fabricateServo n (tapped := false) (attacking := false)
        (attackingTarget := none) (resetRecent := resetRecent) (cause := cause)
        (copyEnv := copyEnv) (x := x) (extraCounters := #[]) (attachToPlayer := none)
        (attachToHost := none) (isEmbalmed := false) =
      let g0 := if resetRecent then g.change (.recentTokenIds #[]) else g
      (g0.createToken p fabricateServoPrinted (tapped := false) (attacking := false)
        (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
        (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
        (isEmbalmed := false)).1 := by
  unfold createKindTokens
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [hnotPaused, hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne]
  have hres := resolveTokenPrinted?_fabricateServo
    (if resetRecent then g.change (.recentTokenIds #[]) else g) x
    (if x > 0 then { copyEnv with chosenX := x } else copyEnv) p
  change (match (if resetRecent then g.change (.recentTokenIds #[]) else g).resolveTokenPrinted?
      TokenSpec.fabricateServo x (if x > 0 then { copyEnv with chosenX := x } else copyEnv)
      (controller := p) with
    | none => _
    | some printed => _) = _
  rw [hres]
  rfl

/-- CR 702.123a: `createToken` with `count = 0` leaves `g` unchanged. -/
theorem createToken_fabricate_zero (g : Game) (p : PlayerId) (cause : Option EventCause) :
    (g.createToken p fabricateServoPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := 0) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 = g := by
  unfold createToken
  rfl

/-- CR 800.4b / CR 702.123a: `createToken` with `g.stillInGame p = false` creates no tokens (only
logs the CR 800.4b message, leaving `g.objects` unchanged). -/
theorem createToken_fabricate_departed (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (hpos : 0 < n) (hnotPaused : g.sbaPaused = false)
    (hdep : g.stillInGame p = false) :
    (g.createToken p fabricateServoPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 = g.logMsg "no token is created (CR 800.4b)" := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [hne, hnotPaused, hdep]

/-- Initial `ProposedTokenBatch` constructed by `createToken` for `Fabricate n`. -/
def fabricateProposedBatch (p : PlayerId) (n : Nat) (cause : Option EventCause) :
    ProposedTokenBatch :=
  { controller := p
    printed := fabricateServoPrinted
    count := n
    tapped := false
    attacking := false
    attackingTarget := none
    extraCounters := #[]
    attachToPlayer := none
    attachToHost := none
    cause := cause
    isEmbalmed := false }

/-- CR 616.1 / CR 702.123a: When non-commuting token-creation replacements require an affected-player
choice (`replaceTokenBatchesChoice` returns `some (chooser, choices)`), `createToken` pauses via
`promptChooseReplacement` without prematurely creating tokens. -/
theorem createToken_fabricate_replacement_pause (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (batches : Array ProposedTokenBatch)
    (applied : Array ReplacementId) (chooser : PlayerId) (choices : Array ReplacementId)
    (hpos : 0 < n) (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true)
    (hrep : g.replaceTokenBatchesChoice #[fabricateProposedBatch p n cause] (applyFoodBonus := true) =
      (batches, applied, some (chooser, choices))) :
    (g.createToken p fabricateServoPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 =
      g.promptChooseReplacement chooser choices
        (.createToken p fabricateServoPrinted false false none true #[] true cause n none none false) := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hproh : g.tokenProhibited p fabricateServoPrinted = false := by
    simp [tokenProhibited, effectiveEnteringFace, enteringBackFaceUpTarget?,
      canEnterTransformedFace, cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery,
      CardDef.splitFaces, CardType.isInstantOrSorcery, fabricateServoPrinted]
  simp only [hne, hnotPaused, hlive, hproh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold fabricateProposedBatch at hrep
  simp only [hrep]

/-- CR 614.1a / CR 616.1 / CR 702.123a: When `replaceTokenBatchesChoice` resolves without pausing
(returning `(batches, applied, none)`—covering both unmodified `#[fabricateProposedBatch p n cause]`
and token-doubling / replacement-modified `batches` such as *Doubling Season* doubling declined
Servos), `createToken` consumes `applied` and delegates to
`createTokenBatches (expandTokenBatches batches)`. -/
theorem createToken_fabricate_replacement_applied (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (batches : Array ProposedTokenBatch)
    (applied : Array ReplacementId)
    (hpos : 0 < n) (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true)
    (hrep : g.replaceTokenBatchesChoice #[fabricateProposedBatch p n cause] (applyFoodBonus := true) =
      (batches, applied, none)) :
    (g.createToken p fabricateServoPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)) =
      ((g.consumeReplacementOrder applied).recordTokenReplacementUses p applied cause).createTokenBatches (expandTokenBatches batches)
        (attacking := false) (attackingTarget := none) (extraCounters := #[])
        (recordRecent := true) (cause := cause) := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hproh : g.tokenProhibited p fabricateServoPrinted = false := by
    simp [tokenProhibited, effectiveEnteringFace, enteringBackFaceUpTarget?,
      canEnterTransformedFace, cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery,
      CardDef.splitFaces, CardType.isInstantOrSorcery, fabricateServoPrinted]
  simp only [hne, hnotPaused, hlive, hproh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold fabricateProposedBatch at hrep
  simp only [hrep]

/-- CR 702.123a / CR 614.1a / CR 616.1: Expanding a singleton `ProposedTokenBatch` `#[b]` via
`expandTokenBatches` yields `Array.replicate b.count { b with count := 1 }` — so an unreplaced
`Fabricate n` batch expands to exactly `n` unit Servo batches, and a doubled batch (`2 * n`)
expands to `2 * n` unit Servo batches. -/
theorem expandTokenBatches_singleton_fab (b : ProposedTokenBatch) :
    expandTokenBatches #[b] = Array.replicate b.count { b with count := 1 } := by
  unfold expandTokenBatches
  dsimp only [Id.run]
  rw [← Array.forIn_toList]
  have htoList : (#[b] : Array ProposedTokenBatch).toList = [b] := rfl
  rw [htoList]
  simp only [List.forIn_cons, List.forIn_nil, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure, bind]
  have hfold := forIn_list_foldl_id_fab (List.range' 0 b.count 1) (#[] : Array ProposedTokenBatch)
    (fun out _ => out.push { b with count := 1 })
  dsimp only [pure] at hfold
  rw [hfold]
  suffices ∀ (k s : Nat) (acc : Array ProposedTokenBatch),
      (List.range' s k 1).foldl (fun out _ => out.push { b with count := 1 }) acc =
        acc ++ Array.replicate k { b with count := 1 } by
    simpa using this b.count 0 #[]
  intro k
  induction k with
  | zero => intro s acc; simp [List.range']
  | succ k ih =>
    intro s acc
    simp only [List.range', List.foldl_cons]
    rw [ih (s + 1) (acc.push { b with count := 1 })]
    apply Array.ext'
    simp [List.replicate_succ]

/-- CR 702.123a / CR 614.1a: Expanding an empty replaced token batch list yields `#[]`. -/
theorem expandTokenBatches_empty_fab : expandTokenBatches #[] = #[] := rfl

private theorem insertIntoZoneList_battlefield_fab (g : Game) (id : ObjectId)
    (libPos : Option LibraryPosition) :
    g.insertIntoZoneList id .battlefield libPos = g := rfl

/-- CR 702.123a / CR 111.1–111.3: Applying `applyZoneCreatedEvent` for a Fabricate Servo token
snapshot (`printed = some fabricateServoPrinted`, `zone = .battlefield`, `token = true`, untapped,
face up, phased in, not attacking) materializes a battlefield `GameObject` owned and controlled by
`p` with `printed = fabricateServoPrinted` (1/1 colorless Servo artifact creature token,
`isToken = true`, mana value 0), untapped and summoning sick. -/
theorem applyZoneCreatedEvent_fabricateServo (g : Game) (eo : EventObject) (p : PlayerId)
    (evIdx? : Option Nat)
    (hprinted : eo.printed = some fabricateServoPrinted)
    (hzone : eo.zone = .battlefield)
    (howner : eo.owner = p)
    (hctrl : eo.controller = some p)
    (hdefCtrl : eo.defaultController = some p)
    (htok : eo.token = true)
    (htapped : eo.tapped = false)
    (hphased : eo.phasedOut = false)
    (hfd : eo.faceDown = false)
    (hatk : eo.attackingTarget = none)
    (hcnts : eo.counters = #[]) :
    let g' := g.applyZoneCreatedEvent eo p evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = eo.id.getD ⟨g.nextObjectId⟩ ∧
      obj.zone = .battlefield ∧
      obj.owner = p ∧
      obj.controller = some p ∧
      obj.defaultController = some p ∧
      obj.printed = fabricateServoPrinted ∧
      obj.status.tapped = false ∧
      obj.status.summoningSick = true ∧
      obj.status.phasedOut = false ∧
      obj.status.faceDown = false ∧
      obj.status.attackingTarget = none := by
  intro g'
  dsimp only [g']
  unfold applyZoneCreatedEvent
  have hcard : adjustTokenCardDef true eo.toCardDef = fabricateServoPrinted := by
    simp [EventObject.toCardDef, hprinted, adjustTokenCardDef, fabricateServoPrinted]
  simp only [hzone, howner, hctrl, hdefCtrl, htok, htapped, hphased, hfd, hatk, hcnts,
    Zone.toOwnerZone_battlefield, Array.isEmpty_empty, ↓reduceIte, insertIntoZoneList_battlefield_fab]
  exact ⟨_, mem_putObject_objects_fab g _, rfl, rfl, rfl, rfl, rfl, hcard, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 111.7 / CR 704.5d: Applying `applyZoneCeasedEvent` for an off-battlefield Servo token with
`eo.id = some tid` on a valid game state with distinct object IDs removes every object with id
`tid` from `g.objects`. -/
theorem applyZoneCeasedEvent_removes_token_fab (g : Game) (eo : EventObject) (tid : ObjectId)
    (hid : eo.id = some tid)
    (hval : g.stateIndex.ObjectsValid g.objects)
    (hdist : DistinctObjectIds g.objects) :
    ∀ o ∈ (g.applyZoneCeasedEvent eo).objects, o.id ≠ tid := by
  unfold applyZoneCeasedEvent
  rw [hid]
  dsimp only
  let g1 : Game :=
    ((match g.findObject? tid with
      | some cur => g.stripFromZoneList tid cur.zone
      | none => g).stripFromZoneList tid eo.zone).prunePerpetualEffects tid
  have hstrip : ∀ (s : Game) (z : Zone),
      (s.stripFromZoneList tid z).objects = s.objects ∧
      (s.stripFromZoneList tid z).stateIndex = s.stateIndex := by
    intro s z
    unfold stripFromZoneList modifyPlayer
    cases z <;> first | exact ⟨rfl, rfl⟩ | (dsimp only; split <;> exact ⟨rfl, rfl⟩)
  have hprune : ∀ (s : Game),
      (s.prunePerpetualEffects tid).objects = s.objects ∧
      (s.prunePerpetualEffects tid).stateIndex = s.stateIndex := by
    intro s
    unfold prunePerpetualEffects
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hg1 : g1.objects = g.objects ∧ g1.stateIndex = g.stateIndex := by
    dsimp only [g1]
    have hp := hprune ((match g.findObject? tid with
      | some cur => g.stripFromZoneList tid cur.zone
      | none => g).stripFromZoneList tid eo.zone)
    have hs2 := hstrip (match g.findObject? tid with
      | some cur => g.stripFromZoneList tid cur.zone
      | none => g) eo.zone
    rw [hp.1, hp.2, hs2.1, hs2.2]
    cases g.findObject? tid with
    | none => exact ⟨rfl, rfl⟩
    | some cur => exact hstrip g cur.zone
  have hval1 : g1.stateIndex.ObjectsValid g1.objects := by
    rw [hg1.1, hg1.2]; exact hval
  have hdist1 : DistinctObjectIds g1.objects := by
    rw [hg1.1]; exact hdist
  have hnot := removeObjectById_not_hasObject (g := g1) tid hval1 hdist1
  rw [hasObject_iff_mem (removeObjectById_preserves_objectsValid tid hval1 hdist1)
    (removeObjectById_preserves_distinctIds tid hdist1)] at hnot
  intro o ho hoid
  exact hnot ⟨o, ho, hoid⟩

/-! ### 12. CR 122.1a / CR 613.4c–d / CR 704.5q / CR 514.2 — Counter Reducers, Layer 7c–7d P/T, Annihilation & Cleanup Persistence -/

/-- CR 122.1a / CR 702.123a: Applying `applyPermanentCounterEvent` for putting `n` `+1/+1` counters
on `eo` adds `n` to `status.plusOnePlusOne` on the matching object, leaves every other counter kind
on that object unchanged, and leaves every other object in `g.objects` untouched. -/
theorem applyPermanentCounterEvent_put_plusOnePlusOne_fab (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
    ∃ hi' : i < g'.objects.size,
      g'.objects.size = g.objects.size ∧
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + n ∧
      (∀ ck : CounterKind, ck ≠ .plusOnePlusOne →
        (g'.objects[i]'hi').status.counterCount ck = (g.objects[i]'hi).status.counterCount ck) ∧
      (∀ (j : Nat) (hj : j < g.objects.size), j ≠ i →
        ∃ hj' : j < g'.objects.size, g'.objects[j]'hj' = g.objects[j]'hj) := by
  intro g' hi
  have hsetIdx_status : ∀ (o : GameObject) (ck : CounterKind) (idx : Nat),
      (o.setCounterEventIdx ck idx).status = o.status := by
    intro o ck idx
    unfold GameObject.setCounterEventIdx
    split <;> rfl
  have hg' : ∃ o'' : GameObject, o''.status = (g.objects[i]'hi).status.applyCounterDelta .plusOnePlusOne (.put n) ∧
      g'.objects = g.objects.set i o'' hi := by
    dsimp only [g']
    unfold applyPermanentCounterEvent
    dsimp only
    split
    · rename_i i' hEq
      rw [hfind] at hEq
      injection hEq with hEq
      subst hEq
      cases evIdx? with
      | none =>
        exact ⟨_, rfl, rfl⟩
      | some idx =>
        by_cases hn : n > 0
        · simp only [hn, ↓reduceIte]
          exact ⟨_, hsetIdx_status _ _ _, rfl⟩
        · simp only [hn, ↓reduceIte]
          exact ⟨_, rfl, rfl⟩
    · rename_i hEq
      rw [hfind] at hEq
      cases hEq
  rcases hg' with ⟨o'', hst, hobjs⟩
  have hsz : g'.objects.size = g.objects.size := by rw [hobjs]; simp
  have hi' : i < g'.objects.size := by omega
  refine ⟨hi', hsz, ?_, ?_, ?_⟩
  · have hget : g'.objects[i]'hi' = o'' := by simp [hobjs]
    rw [hget, hst]
    dsimp only [Status.plusOnePlusOne, Status.applyCounterDelta]
    rw [CounterBag.add_count]
    simp
  · intro ck hne
    have hget : g'.objects[i]'hi' = o'' := by simp [hobjs]
    rw [hget, hst]
    dsimp only [Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.add_count]
    simp [hne]
  · intro j hj hji
    have hj' : j < g'.objects.size := by omega
    refine ⟨hj', ?_⟩
    simp only [hobjs]
    exact Array.getElem_set_ne hi hj (Ne.symm hji)

/-- CR 702.123a / CR 122.1a / CR 613.4c–d: `+1/+1` counters placed by Fabricate contribute
`+1/+1` each in Layer 7c BEFORE any Layer 7d P/T-switching effect (`snapshotPT`, `power`,
`toughness`). -/
theorem snapshotPT_fabricate_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧ src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, TriggerCombatShared.isEotObjectPtOrSwitchEffect p.2 = true) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt :=
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0
    g.snapshotPT o = (if switchCnt % 2 == 1 then (preT, preP) else (preP, preT)) ∧
    g.power o = (if switchCnt % 2 == 1 then preT else preP) ∧
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) :=
  TriggerCombatShared.snapshotPT_eotObjectPtOrSwitch_layer7c_7d g o hnotLki hfaceUp hnoCopy
    hnoPtSet hnoGrantStat hnoCda hnotRoom hnoOffBfPt hnoBfStatic honly

/-- CR 704.5q / CR 122.1a / CR 702.123a: Pairwise CR 704.5q counter annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters, leaving at least one count at `0`, preserving the exact net Layer 7c P/T offset, and
leaving every other counter kind untouched. -/
theorem status_counterAnnihilation_704_5q_fab (s : Status) :
    let k := Nat.min s.plusOnePlusOne s.minusOneMinusOne
    let s' := (s.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
      .minusOneMinusOne (.removed k)
    s'.plusOnePlusOne = s.plusOnePlusOne - k ∧
    s'.minusOneMinusOne = s.minusOneMinusOne - k ∧
    (s'.plusOnePlusOne = 0 ∨ s'.minusOneMinusOne = 0) ∧
    (s'.plusOnePlusOne : Int) - (s'.minusOneMinusOne : Int) =
      (s.plusOnePlusOne : Int) - (s.minusOneMinusOne : Int) ∧
    (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
      s'.counterCount ck = s.counterCount ck) := by
  intro k s'
  have hne : CounterKind.plusOnePlusOne ≠ CounterKind.minusOneMinusOne := by decide
  have hp : s'.plusOnePlusOne = s.plusOnePlusOne - k := by
    dsimp only [s', Status.plusOnePlusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [hne, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp
  have hm : s'.minusOneMinusOne = s.minusOneMinusOne - k := by
    dsimp only [s', Status.minusOneMinusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [↓reduceIte]
    rw [CounterBag.sub_count]
    simp [Ne.symm hne]
  refine ⟨hp, hm, ?_, ?_, ?_⟩
  · rw [hp, hm]
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · left
      have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk, Nat.sub_self]
    · right
      have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk, Nat.sub_self]
  · rw [hp, hm]
    have hle1 : k ≤ s.plusOnePlusOne := Nat.min_le_left _ _
    have hle2 : k ≤ s.minusOneMinusOne := Nat.min_le_right _ _
    omega
  · intro ck h1 h2
    dsimp only [s', Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [h2, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp only [h1, ↓reduceIte]

/-- CR 514.2 / CR 702.123a: Expiring continuous effects at cleanup does not modify `g.objects`,
so Fabricate `+1/+1` counters persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_fabricate_counters (g : Game)
    (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 514.2 / CR 702.123a: Clearing end-of-turn permanent designations (such as `.saddled`) at
cleanup preserves `status.plusOnePlusOne` on every object. -/
theorem applyPermanentEvent_clearSaddled_preserves_fabricate_counters (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.designation eo .saddled false) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  unfold applyPermanentEvent applyPermanentDesignationEvent
  dsimp only
  split
  next i h =>
    have hi : i < g.objects.size := by
      unfold Game.findEventObjectIdx? at h
      cases hid : eo.id with
      | none => simp [hid] at h
      | some oid =>
        simp only [hid] at h
        exact g.findObjectIdx?_lt oid i h
    let o := g.objects[i]'hi
    let o' : GameObject := { o with status := { o.status with saddled := false } }
    have hj' : j < (g.setObjectAt i o' hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_⟩
    by_cases hji : j = i
    · subst hji
      change ((g.setObjectAt j o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt, Array.getElem_set_self]
      rfl
    · change ((g.setObjectAt i o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt]
      rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next =>
    exact ⟨hj, rfl⟩

end Game

end Mtg.Engine
