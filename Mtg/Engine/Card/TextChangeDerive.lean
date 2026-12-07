import Lean.Elab.Deriving.Basic
import Lean.Elab.Deriving.Util
import Mtg.Engine.Card.Primitives

/-!
# `deriving HasTextChange` Handler (CR 612.2 / 613.1c)

Derives functorial Layer-3 `HasTextChange` instances for non-recursive and
recursive `structure`s, `inductive`s, and `mutual` blocks across
`Mtg.Engine.Card`, transforming every field whose type (or nested
`Option`/`Array`/`List`/`Prod` element) belongs to the current mutual clique or
implements `HasTextChange`, while leaving unaffected fields untouched.
-/

namespace Mtg.Engine.Deriving.HasTextChange

open Lean Elab Command Term Meta

private structure FieldTransformResult where
  term? : Option Term
  usesMutual : Bool

/-- Recursively build a Layer-3 text-change expression for `val : ty`,
returning `term? := none` when `ty` carries no text-changeable data (avoiding
redundant container allocations and leaving non-word fields such as `ManaType`
untouched per CR 612.2). -/
private partial def mkFieldTransform (tcsId : Ident) (allNames : Array Name)
    (auxNames : Array Name) (haux : auxNames.size = allNames.size) (val : Term) (ty : Expr) :
    TermElabM FieldTransformResult := do
  let ty ← whnf ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  match fn with
  | .const declName _ =>
    match hfind : allNames.findIdx? (· == declName) with
    | some idx =>
      have hidx : idx < allNames.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
      have hidxAux : idx < auxNames.size := haux ▸ hidx
      return { term? := some (← `($(mkIdent auxNames[idx]) $tcsId $val)), usesMutual := true }
    | none =>
      if h1 : declName == ``Option ∧ args.size = 1 then
        let elemVar := mkIdent (← mkFreshUserName `x)
        let res ← mkFieldTransform tcsId allNames auxNames haux elemVar (args[0]'(by omega))
        match res.term? with
        | some body =>
          let t ←
            if res.usesMutual then
              `(match $val:term with | none => none | some $elemVar => some $body)
            else
              `(Option.map (fun $elemVar => $body) $val)
          return { term? := some t, usesMutual := res.usesMutual }
        | none => return { term? := none, usesMutual := false }
      if h1 : declName == ``Array ∧ args.size = 1 then
        let elemVar := mkIdent (← mkFreshUserName `x)
        let res ← mkFieldTransform tcsId allNames auxNames haux elemVar (args[0]'(by omega))
        match res.term? with
        | some body =>
          let t ←
            if res.usesMutual then
              `(Array.map (fun ⟨$elemVar, _⟩ => $body) ($val).attach)
            else
              `(Array.map (fun $elemVar => $body) $val)
          return { term? := some t, usesMutual := res.usesMutual }
        | none => return { term? := none, usesMutual := false }
      if h1 : declName == ``List ∧ args.size = 1 then
        let elemVar := mkIdent (← mkFreshUserName `x)
        let res ← mkFieldTransform tcsId allNames auxNames haux elemVar (args[0]'(by omega))
        match res.term? with
        | some body =>
          let t ←
            if res.usesMutual then
              `(List.map (fun ⟨$elemVar, _⟩ => $body) ($val).attach)
            else
              `(List.map (fun $elemVar => $body) $val)
          return { term? := some t, usesMutual := res.usesMutual }
        | none => return { term? := none, usesMutual := false }
      if h2 : declName == ``Prod ∧ args.size = 2 then
        let v1 := mkIdent (← mkFreshUserName `p1)
        let v2 := mkIdent (← mkFreshUserName `p2)
        let r1 ← mkFieldTransform tcsId allNames auxNames haux v1 (args[0]'(by omega))
        let r2 ← mkFieldTransform tcsId allNames auxNames haux v2 (args[1]'(by omega))
        let usesMut := r1.usesMutual || r2.usesMutual
        match r1.term?, r2.term? with
        | none, none => return { term? := none, usesMutual := false }
        | some b1, none =>
          return { term? := some (← `(let ($v1, $v2) := $val; ($b1, $v2))), usesMutual := usesMut }
        | none, some b2 =>
          return { term? := some (← `(let ($v1, $v2) := $val; ($v1, $b2))), usesMutual := usesMut }
        | some b1, some b2 =>
          return { term? := some (← `(let ($v1, $v2) := $val; ($b1, $b2))), usesMutual := usesMut }
      let instTy := mkApp (mkConst ``Mtg.Engine.HasTextChange) ty
      match (← trySynthInstance instTy) with
      | .some _ =>
        return { term? := some (← `(Mtg.Engine.HasTextChange.applyTextChanges $tcsId $val)), usesMutual := false }
      | _ => return { term? := none, usesMutual := false }
  | _ => return { term? := none, usesMutual := false }

private def mkAuxDef (tcsId : Ident) (allNames : Array Name) (auxNames : Array Name)
    (haux : auxNames.size = allNames.size) (idx : Nat) (hidx : idx < allNames.size) :
    TermElabM (Bool × Bool × TSyntax `command) := do
  let declName := allNames[idx]
  let auxName := auxNames[idx]'(haux ▸ hidx)
  let indVal ← getConstInfoInduct declName
  if indVal.numParams != 0 || indVal.numIndices != 0 then
    throwError "deriving HasTextChange only supports non-parametric types, got `{.ofConstName declName}`"
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut anyChanged := false
  let mut anyRecursive := false
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let (alt, ctorChanged, ctorRec) ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      let mut patArgs : Array Term := #[]
      let mut rhsArgs : Array Term := #[]
      let mut changed := false
      let mut isRec := false
      for i in [:ctorInfo.numFields] do
        if hi : i < xs.size then
          let x := xs[i]
          let varId := mkIdent (← mkFreshUserName `f)
          patArgs := patArgs.push varId
          let xTy ← inferType x
          let res ← mkFieldTransform tcsId allNames auxNames haux varId xTy
          if res.usesMutual then isRec := true
          match res.term? with
          | some t =>
            changed := true
            rhsArgs := rhsArgs.push t
          | none =>
            rhsArgs := rhsArgs.push varId
      let alt ←
        if changed then
          let pat ← `(@$(mkIdent ctorName):ident $patArgs:term*)
          let rhs ← `(@$(mkIdent ctorName):ident $rhsArgs:term*)
          `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs)
        else
          let mut wilds : Array Term := #[]
          for _ in [:ctorInfo.numFields] do
            wilds := wilds.push (← `(_))
          let wholeId := mkIdent (← mkFreshUserName `orig)
          let pat ← `($wholeId:ident@(@$(mkIdent ctorName):ident $wilds:term*))
          `(Lean.Parser.Term.matchAltExpr| | $pat => $wholeId:ident)
      return (alt, changed, isRec)
    if ctorChanged then anyChanged := true
    if ctorRec then anyRecursive := true
    alts := alts.push alt
  let typeId := mkIdent declName
  let auxId := mkIdent auxName
  let xId := mkIdent (← mkFreshUserName `x)
  let body ←
    if anyChanged then
      `(match $xId:ident with $alts:matchAlt*)
    else
      `($xId:ident)
  let needsTerm := allNames.size > 1 || anyRecursive
  let cmd ←
    if anyChanged then
      if needsTerm then
        `(private def $auxId:ident ($tcsId : Array Mtg.Engine.TextChange) ($xId : $typeId) : $typeId := $body
          termination_by sizeOf $xId)
      else
        `(private def $auxId:ident ($tcsId : Array Mtg.Engine.TextChange) ($xId : $typeId) : $typeId := $body)
    else
      if needsTerm then
        `(private def $auxId:ident (_ : Array Mtg.Engine.TextChange) ($xId : $typeId) : $typeId := $body
          termination_by sizeOf $xId)
      else
        `(private def $auxId:ident (_ : Array Mtg.Engine.TextChange) ($xId : $typeId) : $typeId := $body)
  return (anyChanged, anyRecursive, cmd)

private def deriveClique (allNames : Array Name) : TermElabM (Array Command) := do
  let tcsId := mkIdent (← mkFreshUserName `tcs)
  let auxNames ← allNames.mapM fun n => mkFreshUserName (.mkSimple s!"applyTc_{n.getString!}")
  if haux : auxNames.size = allNames.size then
    let mut auxCmds : Array (TSyntax `command) := #[]
    let mut changedFlags : Array Bool := #[]
    for i in [:allNames.size] do
      if hi : i < allNames.size then
        let (changed, _, cmd) ← mkAuxDef tcsId allNames auxNames haux i hi
        auxCmds := auxCmds.push cmd
        changedFlags := changedFlags.push changed
    let mut cmds : Array Command := #[]
    if allNames.size > 1 then
      cmds := cmds.push (← `(mutual $auxCmds:command* end))
    else
      cmds := cmds ++ auxCmds
    for i in [:allNames.size] do
      if hi : i < allNames.size then
        let typeId := mkIdent allNames[i]
        let auxId := mkIdent (auxNames[i]'(haux ▸ hi))
        let instCmd ←
          if changedFlags.getD i false then
            `(instance : Mtg.Engine.HasTextChange $typeId where
                applyTextChanges tcs x := if tcs.isEmpty then x else $auxId tcs x)
          else
            `(instance : Mtg.Engine.HasTextChange $typeId where
                applyTextChanges _ x := x)
        cmds := cmds.push instCmd
    return cmds
  else
    throwError "internal error: deriving HasTextChange auxNames size mismatch"

def mkHasTextChangeHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.isEmpty then return false
  if !(← declNames.allM isInductive) then return false
  let mut processed : Array Name := #[]
  for declName in declNames do
    if processed.contains declName then continue
    let indVal ← getConstInfoInduct declName
    let allNames := indVal.all.toArray
    for n in allNames do
      processed := processed.push n
    let cmds ← liftTermElabM <| deriveClique allNames
    for cmd in cmds do
      elabCommand cmd
  return true

initialize
  registerDerivingHandler ``Mtg.Engine.HasTextChange mkHasTextChangeHandler

end Mtg.Engine.Deriving.HasTextChange
