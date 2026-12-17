import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting

/-!
# CR 702.117 Surge Contracts (`Mtg.Engine.Proofs.RulesSurge`)

Non-precompiled Tier-B kernel-checked theorem suite covering CR 702.117a (Surge),
CR 118.9a (alternative-cost exclusivity), CR 102.2 / 102.3 / 810.5 (teammate spell-cast
qualification vs. opponent exclusion), CR 305.1 / 602.2 / 707.10 (land plays, activated
abilities, and uncast stack copies never satisfying Surge), CR 612.2 / 613.1c (Layer-3
text-change functoriality), CR 613.1f (Layer-6 keyword removal), CR 113.6 / 702.178b
(zone scope), and CR 903.4 (Commander color identity):

- **AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity**:
  - `surge_applyTextChanges`, `surge_applyTextChanges_empty`,
    `mapKeywordAbility_surge`, `surgePaid_objRef`, `surgePaid_mapObjRef`
  - `surge_not_cumulative`, `merge_surge_dedup`
  - `keywordFunctionsInZone_surge_iff`
  - `applyLayer6Removal_loseKeywords_surge_wildcard`,
    `applyLayer6Removal_loseKeywords_surge_exact`,
    `applyLayer6Removal_loseKeywords_surge_other_preserves`
  - `keywordColors_surge`
- **CR 702.117a Event Qualification Contracts (`satisfiesSurgeOnEvent`,
  `teamCastAnotherSpellThisTurn`, `castForSurge`)**:
  - `satisfiesSurgeOnEvent_iff`: exact biconditional characterizing when a `GameEvent`
    satisfies CR 702.117a for `team` and `excludeSpellId?`.
  - `satisfiesSurgeOnEvent_spellCast_member`: a `spellCast` event cast by `caster ∈ team`
    with a spell ID distinct from `excludeSpellId?` qualifies (covering both self and
    Two-Headed Giant teammates per CR 102.3 / 810.5).
  - `satisfiesSurgeOnEvent_spellCast_nonmember`: a `spellCast` event cast by a player not in
    `team` (an opponent) never qualifies.
  - `satisfiesSurgeOnEvent_spellCast_excluded_self`: a `spellCast` event matching
    `excludeSpellId?` never qualifies ("another spell", CR 702.117a).
  - `satisfiesSurgeOnEvent_stackCopy`: uncast stack copies never qualify (CR 707.10).
  - `satisfiesSurgeOnEvent_playLand`: playing a land never qualifies (CR 305.1).
  - `satisfiesSurgeOnEvent_abilityActivated`: activating an ability never qualifies (CR 602.2).
  - `satisfiesSurgeOnEvent_engine`: engine events never qualify.
  - `teamCastAnotherSpellThisTurn_empty`: empty event logs never satisfy Surge.
  - `castForSurge_empty`: empty event logs yield `castForSurge = false`.
- **CR 702.117a / CR 118.9a Proposal & Cost-Option Contracts**:
  - `spellSurgeCosts_empty`: cards without Surge yield `#[]`.
  - `spellSurgeCosts_dedup_pair`: identical duplicate Surge costs deduplicate to a single option.
  - `proposalSurgeCosts_of_not_conditionMet`: no Surge costs when condition is unmet.
  - `proposalCanChooseSurge_of_not_conditionMet`: Surge prompt never offered when condition is unmet.
  - `proposalCanChooseSurge_of_chosenAltCast`: CR 118.9a exclusivity when another alternative
    cost is already chosen.
  - `proposalCanChooseSurge_of_forcedWithoutManaCost`: CR 118.9a exclusivity under forced
    `"without paying its mana cost"` casts.
  - `proposalCanChooseSurge_of_announced`: not re-offered after already announced.
  - `proposalCanChooseSurge_of_flashback`: CR 118.9a exclusivity when casting via Flashback.
  - `proposalCanChooseSurge_of_harmonize`: CR 118.9a exclusivity when casting via Harmonize.
-/

namespace Mtg.Engine

/-! ### AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity -/

theorem surge_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.surge c) =
      KeywordAbility.surge (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.surge c
          else KeywordAbility.surge (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem surge_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.surge c) =
      KeywordAbility.surge c := rfl

theorem mapKeywordAbility_surge (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.surge c) = .surge (tr.mapCostSpec c) := rfl

theorem surgePaid_objRef (obj : ObjectRef) :
    (CastContextPred.surgePaid obj).objRef = obj := rfl

theorem surgePaid_mapObjRef (f : ObjectRef → ObjectRef) (obj : ObjectRef) :
    (CastContextPred.surgePaid obj).mapObjRef f = .surgePaid (f obj) := rfl

theorem surge_not_cumulative (c : CostSpec) :
    (KeywordAbility.surge c).isCumulative = false := rfl

theorem merge_surge_dedup (c : CostSpec)
    (hbeq : (KeywordAbility.surge c == KeywordAbility.surge c) = true) :
    KeywordAbility.merge #[.surge c] #[.surge c] = #[.surge c] := by
  have hmem : (#[KeywordAbility.surge c]).contains (.surge c) = true := by
    simp [Array.contains, hbeq]
  simp [KeywordAbility.merge, KeywordAbility.add, KeywordAbility.isCumulative, hmem]

/-- CR 113.6 / 702.117a / 702.178b: `Surge [cost]` functions in battlefield and all castable
zones (`.hand`, `.graveyard`, `.exile`, `.command`, `.library`, `.stack`), and never in
`.ante` or `.outside`. -/
theorem keywordFunctionsInZone_surge_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.surge c) =
      (zk == .battlefield || Game.isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 613.1f / 702.117a: Layer-6 wildcard `.loseKeywords #[.surge {}]` strips every `Surge`
instance from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_surge_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.surge {}])
      { st with kw := #[.surge c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / 702.117a: Layer-6 exact `.loseKeywords #[.surge c]` strips a matching
`Surge` instance when `c == c`. -/
theorem applyLayer6Removal_loseKeywords_surge_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hbeq : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.surge c])
      { st with kw := #[.surge c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hbeq]

/-- CR 613.1f / 702.117a: Layer-6 `.loseKeywords #[.surge c₁]` with a non-empty `c₁` preserves
a distinct `Surge c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_surge_other_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.surge c₁])
      { st with kw := #[.surge c₂] }).kw = #[.surge c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 903.4: Mana symbols inside `Surge [cost]` contribute to Commander color identity
via `keywordColors`. -/
theorem keywordColors_surge (c : CostSpec) :
    keywordColors (.surge c) = costSpecColors c := rfl

/-! ### CR 702.117a Spell-Cast Qualification Contracts -/

namespace GameEvent

theorem satisfiesSurgeOnEvent_iff (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (e : GameEvent) :
    satisfiesSurgeOnEvent team excludeSpellId? e = true ↔
      ∃ spellSnap caster fromZone,
        e.change = .rules (.cast (.spellCast spellSnap caster fromZone)) ∧
        team.contains caster = true ∧
        (match excludeSpellId? with
         | some ex => (spellSnap.id != some ex) = true
         | none => True) := by
  unfold satisfiesSurgeOnEvent
  cases hch : e.change with
  | engine _ =>
    simp
  | rules re =>
    cases re with
    | cast ce =>
      cases ce with
      | spellCast spellSnap caster fromZone =>
        cases excludeSpellId? with
        | none =>
          dsimp only
          rw [Bool.and_true]
          constructor
          · intro hmem
            exact ⟨spellSnap, caster, fromZone, rfl, hmem, trivial⟩
          · rintro ⟨s', c', f', h, hmem, _⟩
            cases h
            exact hmem
        | some ex =>
          dsimp only
          constructor
          · intro h
            rw [Bool.and_eq_true] at h
            exact ⟨spellSnap, caster, fromZone, rfl, h.1, h.2⟩
          · rintro ⟨s', c', f', h, hmem, hdiff⟩
            cases h
            exact (Bool.and_eq_true _ _).mpr ⟨hmem, hdiff⟩
      | _ =>
        simp
    | _ =>
      simp

theorem satisfiesSurgeOnEvent_spellCast_member (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (turn : Nat) (spellSnap : EventObject)
    (caster : PlayerId) (fromZone : Zone) (cause : EventCause) (batch : Option BatchId)
    (hmem : team.contains caster = true)
    (hdiff : match excludeSpellId? with | some ex => (spellSnap.id != some ex) = true | none => True) :
    satisfiesSurgeOnEvent team excludeSpellId?
      (.rules turn (.cast (.spellCast spellSnap caster fromZone)) cause batch) = true :=
  (satisfiesSurgeOnEvent_iff team excludeSpellId? _).mpr
    ⟨spellSnap, caster, fromZone, rfl, hmem, hdiff⟩

theorem satisfiesSurgeOnEvent_spellCast_nonmember (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (turn : Nat) (spellSnap : EventObject)
    (caster : PlayerId) (fromZone : Zone) (cause : EventCause) (batch : Option BatchId)
    (hnot : team.contains caster = false) :
    satisfiesSurgeOnEvent team excludeSpellId?
      (.rules turn (.cast (.spellCast spellSnap caster fromZone)) cause batch) = false := by
  simp [satisfiesSurgeOnEvent, GameEvent.change, hnot]

theorem satisfiesSurgeOnEvent_spellCast_excluded_self (team : Array PlayerId)
    (ex : ObjectId) (turn : Nat) (spellSnap : EventObject)
    (caster : PlayerId) (fromZone : Zone) (cause : EventCause) (batch : Option BatchId)
    (hid : spellSnap.id = some ex) :
    satisfiesSurgeOnEvent team (some ex)
      (.rules turn (.cast (.spellCast spellSnap caster fromZone)) cause batch) = false := by
  have hneq : (some ex != some ex) = false := by
    cases ex with
    | mk n =>
      change (!(n == n)) = false
      simp
  simp [satisfiesSurgeOnEvent, GameEvent.change, hid, hneq]

/-- CR 707.10 / 702.117a: Uncast stack copies are never cast spells and never satisfy Surge. -/
theorem satisfiesSurgeOnEvent_stackCopy (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (turn : Nat)
    (original : ObjectId) (copy : EventObject) (ctrl : PlayerId)
    (cause : EventCause) (batch : Option BatchId) :
    satisfiesSurgeOnEvent team excludeSpellId?
      (.rules turn (.stackObject (.copied original copy ctrl)) cause batch) = false := rfl

/-- CR 305.1 / 702.117a: Playing a land is a special action, not casting a spell, so it never
satisfies Surge. -/
theorem satisfiesSurgeOnEvent_playLand (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (actor? : Option PlayerId)
    (entersWith : CounterBag) (libPos? : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (batch : Option BatchId) :
    satisfiesSurgeOnEvent team excludeSpellId?
      (.rules turn
        (.zone (.moved before after fromZ toZ .playLand actor? entersWith libPos? meldSec))
        cause batch) = false := rfl

/-- CR 602.2 / 702.117a: Activating an ability is not casting a spell and never satisfies Surge. -/
theorem satisfiesSurgeOnEvent_abilityActivated (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (turn : Nat)
    (abId : ObjectId) (src : EventObject) (activator : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (batch : Option BatchId) :
    satisfiesSurgeOnEvent team excludeSpellId?
      (.rules turn (.cast (.abilityActivated abId src activator kind)) cause batch) =
      false := rfl

theorem satisfiesSurgeOnEvent_engine (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) (turn : Nat) (ec : EngineChange)
    (b : Option BatchId) :
    satisfiesSurgeOnEvent team excludeSpellId? (.engine turn ec b) = false := rfl

theorem teamCastAnotherSpellThisTurn_empty (turn : Nat) (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId) :
    teamCastAnotherSpellThisTurn #[] turn team excludeSpellId? = false := by
  simp [teamCastAnotherSpellThisTurn, anyTurnRange]

theorem castForSurge_empty (spell : ObjectId) :
    castForSurge #[] spell = false := by
  simp [castForSurge]

end GameEvent

/-! ### CR 702.117a / CR 118.9a Proposal & Cost-Option Contracts -/

theorem spellSurgeCosts_empty (c : CardDef) (h : c.keywords = #[]) :
    Game.spellSurgeCosts c = #[] := by
  simp [Game.spellSurgeCosts, h]

theorem spellSurgeCosts_dedup_pair (c : CardDef) (cs : CostSpec)
    (h : c.keywords = #[.surge cs, .surge cs])
    (hbeq : (cs == cs) = true) :
    Game.spellSurgeCosts c = #[cs] := by
  have hmem : (#[cs]).contains cs = true := by simp [Array.contains, hbeq]
  simp [Game.spellSurgeCosts, h, hmem]

namespace Game

theorem proposalSurgeCosts_of_not_conditionMet (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef)
    (h : g.surgeConditionMet prop.caster (some prop.spellId) = false) :
    g.proposalSurgeCosts prop spell rawFace = #[] := by
  simp [proposalSurgeCosts, h]

theorem proposalCanChooseSurge_of_not_conditionMet (g : Game) (prop : ProposedSpell)
    (h : g.surgeConditionMet prop.caster (some prop.spellId) = false) :
    g.proposalCanChooseSurge prop = false := by
  simp [proposalCanChooseSurge, h]

theorem proposalCanChooseSurge_of_chosenAltCast (g : Game) (prop : ProposedSpell)
    (alt : AlternativeCastChoice) (h : prop.chosenAltCast = some alt) :
    g.proposalCanChooseSurge prop = false := by
  simp [proposalCanChooseSurge, h]

theorem proposalCanChooseSurge_of_forcedWithoutManaCost (g : Game) (prop : ProposedSpell)
    (h : g.isForcedWithoutManaCostProposal prop = true) :
    g.proposalCanChooseSurge prop = false := by
  simp [proposalCanChooseSurge, h]

theorem proposalCanChooseSurge_of_announced (g : Game) (prop : ProposedSpell)
    (h : prop.surgeAnnounced = true) :
    g.proposalCanChooseSurge prop = false := by
  simp [proposalCanChooseSurge, h]

theorem proposalCanChooseSurge_of_flashback (g : Game) (prop : ProposedSpell)
    (h : GameEvent.castWithFlashback g.events prop.spellId = true) :
    g.proposalCanChooseSurge prop = false := by
  simp [proposalCanChooseSurge, h]

theorem proposalCanChooseSurge_of_harmonize (g : Game) (prop : ProposedSpell)
    (h : GameEvent.castWithHarmonize g.events prop.spellId = true) :
    g.proposalCanChooseSurge prop = false := by
  simp [proposalCanChooseSurge, h]

end Game

end Mtg.Engine
