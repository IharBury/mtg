import Mtg.Engine.Game.Designations
import Mtg.Engine.Card.ManaSpec

/-!
# Full Post-Layer-7 Pure Expression Evaluator (CR 109.3, 400.7, 603.10, 608.2h, 611.2, 613)

Thin public specialization of the unified `CharacteristicOps`-parameterized
evaluator (`EvalExpr.*With`) onto full CR 613 Layers 1–7d live characteristics
(`fullOps`) and shared face CDA evaluation (`Game.faceCdaBase`).
-/

namespace Mtg.Engine
namespace EvalExpr

/-- Full post-Layer-7 characteristic callbacks (Layers 1–7d) for runtime pure
expression evaluation (CR 613). -/
def fullOps : CharacteristicOps :=
  { colorOf := Game.colors
    ptOf? := some Game.snapshotPT
    kwOf? := some Game.currentKeywords
    hasKwExtra? := some Game.liveObjectHasExtraKeyword }

/-- Resolve an `ObjectRef` to its `ObjectView`s under full Layers 1–7d. -/
@[inline] def resolveRefViews (g : Game) (env : EvalEnv) (ref : ObjectRef) : Array ObjectView :=
  resolveRefViewsWith fullOps g env ref

/-- Resolve the `ObjectId`s associated with an `ObjectRef`. -/
@[inline] def resolveRefIds (g : Game) (env : EvalEnv) (ref : ObjectRef) : Array ObjectId :=
  resolveRefIdsWith fullOps g env ref

@[inline] def viewColors (st : Game) (v : ObjectView) : ColorSet :=
  viewColorsWith fullOps st v

@[inline] def viewStat? (st : Game) (v : ObjectView) (kind : StatKind) : Option Int :=
  viewStatWith? fullOps st v kind

@[inline] def viewHasKeyword (st : Game) (v : ObjectView) (kw : KeywordTag) : Bool :=
  viewHasKeywordWith fullOps st v kw

/-- Evaluate a `PlayerMetric` for a single player `p`. -/
@[inline] def evalPlayerMetricSingle (g : Game) (env : EvalEnv) (m : PlayerMetric) (p : PlayerId) :
    Int :=
  evalPlayerMetricSingleWith fullOps g env m p

/-- Evaluate `PlayerPred` on a specific player `p`. -/
@[inline] def evalPlayerPred (g : Game) (env : EvalEnv) (p : PlayerId) (pred : PlayerPred) : Bool :=
  evalPlayerPredWith fullOps g env p pred

/-- Whether living player `p` satisfies `pf` under `env`. -/
@[inline] def matchesPlayerFilter (g : Game) (env : EvalEnv) (pf : PlayerFilter) (p : PlayerId) :
    Bool :=
  matchesPlayerFilterWith fullOps g env pf p

/-- Evaluate a `PlayerFilter` to living players in APNAP turn order (CR 101.4 / 800.4). -/
@[inline] def evalPlayerFilter (g : Game) (env : EvalEnv) (pf : PlayerFilter) : Array PlayerId :=
  evalPlayerFilterWith fullOps g env pf

/-- Evaluate a `PlayerExpr` to zero, one, or more `PlayerId`s. -/
@[inline] def evalPlayer (g : Game) (env : EvalEnv) (expr : PlayerExpr) : Array PlayerId :=
  evalPlayerWith fullOps g env expr

/-- Evaluate `ObjectPred` on an `ObjectView` (live or LKI). -/
@[inline] def evalObjectPred (g : Game) (env : EvalEnv) (v : ObjectView) (pred : ObjectPred) :
    Bool :=
  evalObjectPredWith fullOps g env v pred

/-- Evaluate an `ObjectExpr` to an ordered array of `ObjectView`s (live or LKI). -/
@[inline] def evalObjects (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Array ObjectView :=
  evalObjectsWith fullOps g env expr

/-- Evaluate a `ValueExpr` to an `Int` (CR 107.1–2 / 608.2h). -/
@[inline] def evalValue (g : Game) (env : EvalEnv) (expr : ValueExpr) : Int :=
  evalValueWith fullOps g env expr

/-- First `ObjectView` matching `expr`, if any. -/
@[inline] def evalObjectView? (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Option ObjectView :=
  evalObjectViewWith? fullOps g env expr

/-- First `ObjectId` matching `expr`, if any. -/
@[inline] def evalObjectId? (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Option ObjectId :=
  evalObjectIdWith? fullOps g env expr

/-- Evaluate a `CastContextPred` against `boardState g env` (CR 400.7d / 707.10). -/
@[inline] def evalCastPred (g : Game) (env : EvalEnv) (pred : CastContextPred) : Bool :=
  evalCastPredWith fullOps g env pred

/-- Evaluate an `EventPattern` for players `who` on a specific `targetTurn`. -/
@[inline] def evalEventPatternOnTurn (g : Game) (env : EvalEnv) (targetTurn : Nat)
    (who : PlayerFilter) (pat : EventPattern) : Bool :=
  evalEventPatternOnTurnWith fullOps g env targetTurn who pat

/-- Evaluate an `EventHistoryPred` against `st.events` (`boardState g env`). -/
@[inline] def evalEventHistory (g : Game) (env : EvalEnv) (hp : EventHistoryPred) : Bool :=
  evalEventHistoryWith fullOps g env hp

/-- Evaluate a pure `Condition` over `(g, env)` (CR 603.4 / 608.2 / 611). -/
@[inline] def evalCondition (g : Game) (env : EvalEnv) (cond : Condition) : Bool :=
  evalConditionWith fullOps g env cond

/-- Evaluate a symbolic `DurationExpr` into a concrete `EffectDuration` (CR 611.2a–b). -/
@[inline] def evalDuration (g : Game) (env : EvalEnv) (dur : DurationExpr) :
    Option EffectDuration :=
  evalDurationWith fullOps g env dur

/-- Evaluate a symbolic `LibraryPosSpec` into a concrete `LibraryPosition` (CR 401). -/
@[inline] def evalLibraryPos (g : Game) (env : EvalEnv) (pos : LibraryPosSpec) : LibraryPosition :=
  evalLibraryPosWith fullOps g env pos

/-- Evaluate a symbolic `ManaPoolPalette` to its concrete array of `ManaType`s
(CR 106.1 / 106.7 / 903.4). `landsCouldProduce` computes the mana types that
matching lands could produce (supplied by `Game.landsCouldProduce` in `ManaAbilities.lean`). -/
@[inline] def evalManaPalette (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType := fun _ _ => #[])
    (palette : ManaPoolPalette) : Array ManaType :=
  evalManaPaletteWith fullOps g env landsCouldProduce palette

/-- Evaluate a symbolic `ManaSpec` into a concrete `ManaOutput` (CR 106.1 / 605). -/
@[inline] def evalManaSpec (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType := fun _ _ => #[])
    (spec : ManaSpec) : ManaOutput :=
  evalManaSpecWith fullOps g env landsCouldProduce spec

/-- Evaluate an `ActivatedAbility`'s optional `Condition` (CR 602.5b / 605.3b). -/
def evalActivationCondition (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (cond? : Option Condition) : Bool :=
  match cond? with
  | none => true
  | some cond =>
    let env : EvalEnv := { controller := p, sourceId := some sourceId }
    evalCondition g env cond

/-- Total generic-mana cost reduction across an `ActivatedAbility`'s
`costReductions` (CR 602.2b / 601.2f). Target-dependent entries evaluate against
`targets` when non-empty and contribute 0 before targets are chosen. -/
def evalActivationCostReductions (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (reductions : Array ActivationCostReduction) (targets : Array Target := #[]) : Nat :=
  let env : EvalEnv :=
    { controller := p
      sourceId := sourceId
      targetSlots := targets.map fun t => #[t] }
  reductions.foldl (fun acc red =>
    if targets.isEmpty && red.mentionsTarget then acc
    else
      let ok := match red.condition? with
        | none => true
        | some cond => evalCondition g env cond
      if ok then acc + (evalValue g env red.amount).toNat
      else acc) 0

/-- Synthesize an `ObjectView` for evaluating spell predicates against a card face
(`face`, which may be an Adventure, MDFC back face, or prepare face) with its
Layer-3 text changes, CR 604.3 / 613.3 CDAs (`.setTypes`, `.setColors`, `.setPT`,
`.allCreatureTypes`), and computed `manaValue` (CR 601.2f / 613.1c–e). -/
def spellFaceView (g : Game) (card : GameObject) (face : CardDef) (caster : PlayerId)
    (manaValue : Nat) : ObjectView :=
  let base := g.faceCdaBase card face (some caster)
  let effColors := g.colors base.spellObj
  let kws := g.currentKeywords base.spellObj
  let evalSas := g.staticAbilities base.spellObj
  if base.isFaceDown then
    .lki {
      id := some card.id
      controller := some caster
      owner := card.owner
      name := ""
      colors := effColors
      manaValue := manaValue
      supertypes := #[]
      types := #[.creature]
      subtypes := #[]
      power := some 2
      toughness := some 2
      loyalty := none
      keywords := kws
      toxic := KeywordAbility.toxicTotal kws
      staticAbilities := evalSas
      zone := .stack
      faceDown := true
      token := face.isToken
      isCopy := card.isCopy
      isCommander := card.isCommander
      changeling := false
      printed := some face
      copiable := some face
      chosenX := card.chosenX
    }
  else
    let selfEnv : EvalEnv :=
      { controller := caster
        sourceId := if card.id == noSourceSentinelId then none else some card.id }
    let (cdaP, cdaT) :=
      base.textChangedStatics.foldl (fun (pw, tg) ab =>
        match ab with
        | .characteristicDefining (.setPT p? t?) =>
          let pw' := match p? with | some v => some (evalValue g selfEnv v) | none => pw
          let tg' := match t? with | some v => some (evalValue g selfEnv v) | none => tg
          (pw', tg')
        | _ => (pw, tg)) (face.powerValue, face.toughnessValue)
    .lki {
      id := some card.id
      controller := some caster
      owner := card.owner
      name := face.name
      colors := effColors
      manaValue := manaValue
      supertypes := base.supertypes
      types := base.types
      subtypes := base.subtypes
      power := cdaP
      toughness := cdaT
      loyalty := face.loyalty.map Int.toNat
      keywords := kws
      toxic := KeywordAbility.toxicTotal kws
      staticAbilities := evalSas
      zone := .stack
      faceDown := false
      token := face.isToken
      isCopy := card.isCopy
      isCommander := card.isCommander
      changeling := base.isChangeling
      printed := some face
      copiable := some face
      chosenX := card.chosenX
    }

end EvalExpr
end Mtg.Engine
