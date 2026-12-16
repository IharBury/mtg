import Mtg.Engine.Card.CardDef
import Mtg.Engine.Card.SpellResolution
import Mtg.Engine.Card.AbilityResolution

/-!
# Structural `Repr` Instances & Round-Trip Diff Diagnostics (`CardRepr`)

Standalone cross-module `deriving instance Repr` definitions for all `Card/*`
AST types up through `CardDef`, plus `firstDiff` and `oracleRoundtripDiff`.
Built in a dedicated non-precompiled `-O0` Lake library (`Mtg.Engine.CardRepr`)
imported only by `Mtg.OracleRoundtrip` (`oracle-roundtrip`) and non-precompiled
`Mtg.Engine.Proofs.ParserText`, keeping AST `Repr` off `CardModel`, `CardPrint`,
`ParseOracle`, `Card`, `Catalog`, `Fixture`, `GameCore`, and all `#guard` test
suites.
-/

namespace Mtg.Engine

/-! ### Primitives, Counters & Layer-0 Mana Types -/

deriving instance Repr for
  ZoneKind, ZoneVerb, LibraryPosition, PermanentDesignationTag,
  PermanentDesignation, PlayerDesignation, CostKind, ReplacementTier,
  SetOrAdd, TypeSetMod, ColorSetMod, TextChange, BendingKind

deriving instance Repr for CounterKind

deriving instance Repr for
  ManaType, ManaOutput, ManaObjectPred, SpellRiderSpec, ManaSpend,
  ManaAbilityPred, ManaSpendRestriction

/-! ### Layer-1 Expression Algebra (`Expr.lean`) -/

deriving instance Repr for
  VarId, CmpOp, ArithOp, AggOp, StatKind, ObjectMetric, PlayerMetric, TurnEventCountKind,
  CastCountKind, StepMetric, TriggerPlayerRole, PlayerRelation, CountRange,
  SubtypeRef, ColorRef, NameRef, ParityRef, MechanicKeyword, PlaytestSimpleKeyword, SimpleKeyword,
  CountedKeyword, PlaytestParamKeywordTag, ParamKeywordTag,
  KeywordTag, ObjectRef, SharedCharacteristic, ExtremumDir, ManaSpentPred,
  CastContextPred, ObjectCategory

-- Derive the 13-way mutual `Repr` instance ONCE and project per-type instances.
deriving instance Repr for PlayerFilter

instance : Repr PlayerPred := ⟨instReprPlayerFilter.repr_2⟩
instance : Repr PlayerExpr := ⟨instReprPlayerFilter.repr_3⟩
instance : Repr CombatRolePred := ⟨instReprPlayerFilter.repr_4⟩
instance : Repr ObjectOrPlayerExpr := ⟨instReprPlayerFilter.repr_5⟩
instance : Repr RecipientFilter := ⟨instReprPlayerFilter.repr_6⟩
instance : Repr ZoneOwnerSpec := ⟨instReprPlayerFilter.repr_7⟩
instance : Repr ZoneSetSpec := ⟨instReprPlayerFilter.repr_8⟩
instance : Repr ObjectHistoryPred := ⟨instReprPlayerFilter.repr_9⟩
instance : Repr ObjectPred := ⟨instReprPlayerFilter.repr_10⟩
instance : Repr ObjectFilter := ⟨instReprPlayerFilter.repr_11⟩
instance : Repr ObjectExpr := ⟨instReprPlayerFilter.repr_12⟩
instance : Repr ValueExpr := ⟨instReprPlayerFilter.repr_13⟩

deriving instance Repr for
  LibraryPosSpec, EventPattern, EventHistoryPred, Condition, DurationExpr

/-! ### Layer-2 ManaSpec, Targeting, Cost, TriggerPattern & Keywords -/

deriving instance Repr for ManaPoolPalette, ManaSpec, ManaProductionSpec

deriving instance Repr for
  DivisionKind, GroupTargetConstraint, RecipientPred, StackAbilityTargetKind, TargetDomain,
  TargetSlot, CrossSlotRelation, CrossSlotConstraint, TargetSpec,
  TargetPreference

deriving instance Repr for
  LoyaltySymbol, CostCountSpec, SelfOrFilter, DiscardCostTarget, CounterCostTarget

-- Derive the 2-way mutual `Repr` instance once.
deriving instance Repr for CostItem

instance : Repr CostSpec := ⟨instReprCostItem.repr_2⟩

deriving instance Repr for AdditionalCostSpec, AlternativeCostSpec

deriving instance Repr for
  TriggerWord, BatchGrouping, TriggerLimit, TurnOwnerSpec, ZoneEndpointSpec,
  AttackTargetFilter, PlayerActionTrigger, ActivatedTriggerKind,
  TargetingSourceKind, TargetSubjectFilter, TriggerPattern

deriving instance Repr for GiftKind, QualityFilter, ProtectionQuality, CompanionRequirement, PlaytestParamKeyword, KeywordAbility

deriving instance Repr for SpellCastKind, AbilityCastKind

/-! ### Layer-3 & Layer-4 Ability Types (`AbilityTypes.lean`, `Ability.lean`) -/

deriving instance Repr for
  ActivationTiming, ActivationMechanicTag, ActivationCostReduction, CdaSpec,
  StaticSubject, StaticPlayerRule, MulliganActionKind, RulebreakerSpec, StaticPlayRule, StaticCombatRule,
  StaticTriggerRule, StaticGameRule, CostTargetSpec, CostModification,
  NamedCopyCard, PlaytestRuleMod,
  RuleModification, AsEntersChoiceKind, PredefinedToken, NamedCardToken,
  NamedConjuredCard, ConjureSpec, NamedMeldCard, DestOwnerSpec,
  DestZoneSpec, GrantPlayPermSpec, DelayedReturnSpec, ExprCountRange,
  MoveChoiceSpec, MoveMods, DelayedTokenAction, EnterMods, RecipientExpr,
  DamageFlags, DamageOp, LifeOp, CounterModifyMode, DoorChangeMode, PermanentOp,
  InspectSource, RestPlacement, InspectAction, InspectLibrarySpec,
  SearchLibrarySpec, PlayerStatusKind, ResolutionChoiceKind, PlayerOp,
  TurnOp, StackOp, ForEachSpec

-- Derive the 16-way mutual `Repr` instance ONCE and project per-type instances.
deriving instance Repr for GrantedAbility

instance : Repr CustomTokenSpec := ⟨instReprGrantedAbility.repr_2⟩
instance : Repr CopyModification := ⟨instReprGrantedAbility.repr_3⟩
instance : Repr TokenSpec := ⟨instReprGrantedAbility.repr_4⟩
instance : Repr StaticReplacementSpec := ⟨instReprGrantedAbility.repr_5⟩
instance : Repr EmblemSpec := ⟨instReprGrantedAbility.repr_6⟩
instance : Repr CreateOp := ⟨instReprGrantedAbility.repr_7⟩
instance : Repr DelayedTriggerSpec := ⟨instReprGrantedAbility.repr_8⟩
instance : Repr ModalSpec := ⟨instReprGrantedAbility.repr_9⟩
instance : Repr InstallEffectOp := ⟨instReprGrantedAbility.repr_10⟩
instance : Repr Instruction := ⟨instReprGrantedAbility.repr_11⟩
instance : Repr Effect := ⟨instReprGrantedAbility.repr_12⟩
instance : Repr ActivatedAbility := ⟨instReprGrantedAbility.repr_13⟩
instance : Repr TriggeredAbility := ⟨instReprGrantedAbility.repr_14⟩
instance : Repr ContinuousModification := ⟨instReprGrantedAbility.repr_15⟩
instance : Repr PlaytestStaticSpec := ⟨instReprGrantedAbility.repr_16⟩
instance : Repr StaticAbility := ⟨instReprGrantedAbility.repr_17⟩

deriving instance Repr for SpellAbility

/-! ### Keyword Expansion & `CardDef` -/

deriving instance Repr for SpecialActionSpec, ExpandedKeyword

deriving instance Repr for
  PrintedStat, DeckLimit, SubFaceKind, SubFace, CardDef,
  StaticManaSpentInterest, CardManaSpentInterest

def firstDiff (a b : String) : String :=
  let rec go : List Char → List Char → Nat → String
    | [], [], _ => "equal"
    | [], _, i => s!"at {i}, parsed ended"
    | _, [], i => s!"at {i}, source ended"
    | x :: xs, y :: ys, i =>
      if x == y then go xs ys (i + 1)
      else
        let preview (cs : List Char) := String.ofList (cs.take 80)
        s!"at {i}: «{preview (x :: xs)}» vs «{preview (y :: ys)}»"
  go a.toList b.toList 0

/-- Structural `BEq CardDef` difference between `source` and round-tripped `parsed`. -/
def oracleRoundtripDiff (source parsed : CardDef) : Option String :=
  if source == parsed then none
  else some s!"{source.name}: {firstDiff (reprStr source) (reprStr parsed)}"

end Mtg.Engine
