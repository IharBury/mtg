import Mtg.Engine.Game.Layers.EvalExpr

/-!
# CR 613 Layer 5 Color-Changing & Pre-Layer-6 Static Evaluators (`Layers.Layer5`)

`TriggerMatchCtx`, Layer 5 color-changing evaluation (`evalLayer5Aux`, `colors`,
`isColorlessNonland`), and Layer-5-specialized static evaluators
(`evalStatic*L5`, `matchStaticPlayerFilterL5`, `matchesStaticScopeL5`).
-/

namespace Mtg.Engine

/-- Optional frozen target and `stepEnv` bindings carried by a CR 603.7 generic
delayed trigger during pattern and intervening-if matching. -/
structure TriggerMatchCtx where
  targets : Array Target := #[]
  targetSlots : Array (Array Target) := #[]
  stepEnv : Array (VarId × StepOutcome) := #[]
deriving Inhabited, BEq

namespace Game

-- Layer 5: Full color-changing effect evaluation (CR 613.1e / 613.3 / 613.7 / 613.8)

private structure Layer5Entry where
  idx : Nat
  ts : Nat × Nat
  applies : ColorSet → Bool
  mod : ColorSetMod
deriving Inhabited

private def staticHasColorMod (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    mod.flatten.any fun
      | .modifyColors _ => true
      | _ => false
  | _ => false

private def evalLayer5Aux (g : Game) : Nat → GameObject → ColorSet
  | peerFuel, o =>
    if o.isLkiSnapshot then o.printed.colors
    else
      let initCols := g.baseColorsL5 o
      let ls := g.layerSummary
      let hasCopy := ls.hasCopy
      let hasActiveCol := ls.hasColor
      let bf := g.battlefield
      let cmds := g.zoneObjects .command
      let hasStaticCol :=
        bf.any (fun src =>
          !src.status.faceDown &&
            let bc := if hasCopy then g.baseCard src else src.printed
            !bc.staticAbilities.isEmpty && bc.staticAbilities.any fun ab =>
              let hostOnly := match ab with
                | .continuous _ sc _ => StaticAbility.isAttachedHostScope sc
                | _ => false
              (!hostOnly || src.attachedTo == some o.id) && staticHasColorMod ab) ||
        cmds.any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
            src.printed.staticAbilities.any staticHasColorMod)
      if !hasActiveCol && !hasStaticCol then initCols
      else
        let bc := g.baseCard o
        let peerColorOf (x : GameObject) : ColorSet :=
          if x.isLkiSnapshot then x.printed.colors
          else match peerFuel with
            | fuel' + 1 => evalLayer5Aux g fuel' x
            | 0 => g.baseColorsL5 x
        let scopeMatchesObjScope (sc : ObjectScope) : Bool :=
          match sc with
          | .objects ids => ids.contains o.id
          | .creaturesControlledBy p => o.isOnBattlefield && g.controlledBy o p && g.isCreature o
          | .creaturesWithout kw =>
            o.isOnBattlefield && g.isCreature o && kw.any (fun k => o.status.faceDown || !bc.keywords.contains k)
          | .permanentsOfSubtype p s => o.isOnBattlefield && g.controlledBy o p && g.hasSubtype o s
        let isStrippedL4 (x : GameObject) : Bool :=
          x.isOnBattlefield && (g.evalLayer4Full x).strippedRulesTextByBasicLandSet
        let applyStep (cur : ColorSet) (e : Layer5Entry) : ColorSet :=
          e.mod.apply cur
        Id.run do
          let mut raw : Array Layer5Entry := #[]
          let pushStaticEntries (accIn : Array Layer5Entry) (src : GameObject)
              (srcCtrl : PlayerId) (srcTs : Nat × Nat) (sas : Array StaticAbility) :
              Array Layer5Entry := Id.run do
            let mut acc := accIn
            for ab in sas do
              match ab with
              | .continuous cond? sc mod =>
                if sc.zones.zones.contains o.zone.kind then
                  let validObjForAllZones :=
                    sc.zones != ZoneSetSpec.allZones ||
                      match o.zone with
                      | .battlefield => true
                      | .stack => !(g.baseCard o).types.isEmpty || o.status.faceDown
                      | .command => !(g.baseCard o).types.isEmpty
                      | _ => isDiscardableCard o
                  if validObjForAllZones then
                    for m in mod.flatten do
                      match m with
                      | .modifyColors cm =>
                        let resolvedCm? : Option ColorSetMod :=
                          if cm.useChosenColorOnSource then
                            src.status.chosenColor.map fun ch =>
                              { cm with colors := ColorSet.singleton ch, useChosenColorOnSource := false }
                          else some cm
                        if let some resolvedCm := resolvedCm? then
                          acc := acc.push {
                            idx := acc.size
                            ts := srcTs
                            applies := fun cur =>
                              let colorFn : GameObject → ColorSet := fun x =>
                                if x.id == o.id then cur else peerColorOf x
                              g.matchesStaticScopeCore src srcCtrl o sc colorFn &&
                                cond?.all (fun c => g.evalStaticCondCore src srcCtrl c colorFn)
                            mod := resolvedCm
                          }
                      | _ => pure ()
              | _ => pure ()
            return acc
          if hasStaticCol then
            if o.isOnBattlefield && !o.status.faceDown && !isStrippedL4 o then
              let (oBc, oTs) := g.baseCardWithTs o
              if oBc.staticAbilities.any staticHasColorMod then
                let oTcs := g.evalLayer3 o
                let sas :=
                  if oTcs.isEmpty then oBc.staticAbilities
                  else oBc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
                let oCtrl := (g.controllerOf o).getD o.owner
                raw := pushStaticEntries raw o oCtrl oTs sas
            for src in bf do
              if src.id != o.id && !src.status.faceDown then
                let srcBc := if hasCopy then g.baseCard src else src.printed
                if !srcBc.staticAbilities.isEmpty && srcBc.staticAbilities.any staticHasColorMod && !isStrippedL4 src then
                  let srcTcs := g.evalLayer3 src
                  let sas :=
                    if srcTcs.isEmpty then srcBc.staticAbilities
                    else srcBc.staticAbilities.map (TextChange.applyStaticAbility srcTcs)
                  let srcCtrl := (g.controllerOf src).getD src.owner
                  let (_, baseTs) := g.baseCardWithTs src
                  let srcTs :=
                    if o.isOnBattlefield && src.attachedTo == some o.id then
                      maxTs (g.attachmentTimestamp src o.id) baseTs
                    else baseTs
                  raw := pushStaticEntries raw src srcCtrl srcTs sas
            for src in cmds do
              if !src.printed.staticAbilities.isEmpty &&
                  (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
                  src.printed.staticAbilities.any staticHasColorMod then
                let srcCtrl := (g.controllerOf src).getD src.owner
                raw := pushStaticEntries raw src srcCtrl (g.objectEntryTimestamp src)
                  src.printed.staticAbilities
          if hasActiveCol then
            for h : pos in [0:g.activeEffects.size] do
              let (eid, s) := g.activeEffects[pos]'h.upper
              match s with
              | .layered sc (.colors mode cols remCols) d =>
                if g.durationActive d && g.effectPhasingAllows o eid sc d then
                  raw := raw.push {
                    idx := raw.size
                    ts := g.effectTimestamp eid pos
                    applies := fun _ => scopeMatchesObjScope sc
                    mod := { mode := mode, colors := cols, removeColors := remCols }
                  }
              | _ => pure ()
          if raw.isEmpty then return initCols
          let sorted := raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
          let mut rem := sorted
          let mut cur := initCols
          for _ in [0:sorted.size] do
            let applicable := rem.filter (fun e => e.applies cur)
            if hne : 0 < applicable.size then
              let dependsOn (a b : Layer5Entry) : Bool :=
                a.idx != b.idx &&
                  a.applies cur != a.applies (applyStep cur b)
              let chosen :=
                (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
              cur := applyStep cur chosen
              rem := rem.filter (fun e => e.idx != chosen.idx)
            else break
          return cur

/-- Evaluated colors of `o` in Layer 5 across active effects and static `.modifyColors`
abilities in CR 613.7 timestamp and CR 613.8 dependency order, after Layer 1 copy/face-down
and Layer 4 CR 305.7 basic-land stripping (CR 202.2 / 305.7 / 612.1 / 613.1e / 613.3 / 708.2a). -/
def colors (g : Game) (o : GameObject) : ColorSet :=
  g.evalLayer5Aux 1 o

/-- Colorless nonland permanent evaluated through Layer 4 and Layer 5 (CR 613.1d–e). -/
def isColorlessNonland (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && !g.isLand o && (g.colors o).isColorless

def matchStaticPlayerFilterL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  g.matchStaticPlayerFilterCore src srcCtrl pf p g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

def evalStaticPlayerExprL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pe : PlayerExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Array PlayerId :=
  g.evalStaticPlayerExprCore src srcCtrl pe g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

def evalStaticPredL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  g.evalStaticPredCore src srcCtrl target pred g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

def evalStaticObjsL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Array GameObject :=
  g.evalStaticObjsCore src srcCtrl expr g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

def evalStaticValL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none)
    (candidateView? : Option ObjectView := none) : Int :=
  g.evalStaticValCore src srcCtrl v g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? candidateView?

def evalStaticCondL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  g.evalStaticCondCore src srcCtrl c g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

def matchesStaticScopeL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) : Bool :=
  g.matchesStaticScopeCore src srcCtrl target sc g.colors ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility?


end Game
end Mtg.Engine
