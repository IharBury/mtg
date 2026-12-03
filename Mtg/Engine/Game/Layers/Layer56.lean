import Mtg.Engine.Game.Layers.EvalExpr

/-!
# CR 613 Layers 5 & 6 (Color-Changing & Ability Adding/Removing)

Layer 5 color-changing evaluation (`evalLayer5Aux`, `colors`), pre-Layer-6 static
evaluators, and authoritative single-path Layer 6 ability adding/removing
(`evalLayer6Aux`, `evalLayer6Fast`, `evalLayer6`, keyword/trigger/activated queries,
and Layer-6 mana grants).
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
                  for m in mod.flatten do
                    match m with
                    | .modifyColors cm =>
                      acc := acc.push {
                        idx := acc.size
                        ts := srcTs
                        applies := fun cur =>
                          let colorFn : GameObject → ColorSet := fun x =>
                            if x.id == o.id then cur else peerColorOf x
                          g.matchesStaticScopeCore src srcCtrl o sc colorFn &&
                            cond?.all (fun c => g.evalStaticCondCore src srcCtrl c colorFn)
                        mod := cm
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
            for pos in [0:g.activeEffects.size] do
              let (eid, s) := g.activeEffects[pos]!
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
            if applicable.isEmpty then break
            let dependsOn (a b : Layer5Entry) : Bool :=
              a.idx != b.idx &&
                a.applies cur != a.applies (applyStep cur b)
            let chosen :=
              (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
            cur := applyStep cur chosen
            rem := rem.filter (fun e => e.idx != chosen.idx)
          return cur

/-- Evaluated colors of `o` in Layer 5 across active effects and static `.modifyColors`
abilities in CR 613.7 timestamp and CR 613.8 dependency order, after Layer 1 copy/face-down
and Layer 4 CR 305.7 basic-land stripping (CR 202.2 / 305.7 / 612.1 / 613.1e / 613.3 / 708.2a). -/
def colors (g : Game) (o : GameObject) : ColorSet :=
  g.evalLayer5Aux 1 o

/-- Colorless nonland permanent evaluated through Layer 4 and Layer 5 (CR 613.1d–e). -/
def isColorlessNonland (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && !g.isLand o && (g.colors o).isColorless

private def evalStaticPlayerPredL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (p : PlayerId) (pred : PlayerPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.evalStaticPlayerPredCore src srcCtrl p pred g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def matchStaticPlayerFilterL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.matchStaticPlayerFilterCore src srcCtrl pf p g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def evalStaticPlayerExprL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pe : PlayerExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Array PlayerId :=
  g.evalStaticPlayerExprCore src srcCtrl pe g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def evalStaticPredL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.evalStaticPredCore src srcCtrl target pred g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def evalStaticObjsL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Array GameObject :=
  g.evalStaticObjsCore src srcCtrl expr g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def evalStaticValL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Int :=
  g.evalStaticValCore src srcCtrl v g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def evalStaticCondL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.evalStaticCondCore src srcCtrl c g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def matchesStaticScopeL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Bool :=
  g.matchesStaticScopeCore src srcCtrl target sc g.colors ptOf? kwOf? hasKwExtra?

/-- Three-valued pre-filter for Layer 6 scope predicates: returns `some true` when
`pred` definitely matches `target` regardless of `target`'s Layer 6 keywords,
`some false` when it definitely cannot match, and `none` when it depends on
`target`'s in-progress Layer 6 keywords (including `.hasKeyword` under `.not` / `.any`). -/
private partial def evalStaticPredMaybeTargetKw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Option Bool :=
  match pred with
  | .hasKeyword kw =>
    if target.isLkiSnapshot then some (staticLkiHasKeyword target kw)
    else none
  | .all ps =>
    ps.foldl (fun acc q =>
      match acc with
      | some false => some false
      | _ =>
        match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
        | some false => some false
        | some true => acc
        | none => none) (some true)
  | .any ps =>
    ps.foldl (fun acc q =>
      match acc with
      | some true => some true
      | _ =>
        match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
        | some true => some true
        | some false => acc
        | none => none) (some false)
  | .not inner =>
    (g.evalStaticPredMaybeTargetKw src srcCtrl target inner ok ptOf? peerKwOf? peerHasKwExtra?).map (!·)
  | other =>
    if predMentionsKeyword other then none
    else some (g.evalStaticPredL5 src srcCtrl target other ok ptOf? peerKwOf? none peerHasKwExtra?)

/-- Complete Layer 6 state of a game object (CR 613.1f / 613.7 / 613.8). -/
structure Layer6State where
  retainsBase : Bool := false
  activeGrantedIdx : Array Nat := #[]
  kw : Array KeywordAbility := #[]
  staticsWithTs : Array (StaticAbility × (Nat × Nat)) := #[]
  triggers : Array TriggeredAbility := #[]
  activated : Array ActivatedAbility := #[]
  wards : Array CostSpec := #[]
  prowessCount : Nat := 0
  ironFistCount : Nat := 0
  manaGrants : Array ManaType := #[]
  lanternGrant : Bool := false
  colorlessGrant : Bool := false
deriving Inhabited

private def layer6StateHasExtraKeyword (g : Game) (x : GameObject) (st : Layer6State)
    (kw : KeywordTag) : Bool :=
  match kw with
  | .param .ward => !st.wards.isEmpty || !(KeywordAbility.wardCosts st.kw).isEmpty
  | .param .equip =>
    (st.retainsBase && !isFaceDownMasked x && (g.baseCard x).allActivatedAbilities.any (·.isEquip)) ||
      st.activated.any (·.isEquip)
  | _ => false

private def isSourceBoundProtection : KeywordAbility → Bool
  | .protection .chosenCardType
  | .protection (.color .chosenOnSource)
  | .protection (.subtype .chosenOnSource)
  | .hexproof (some (.color .chosenOnSource))
  | .hexproof (some (.subtype .chosenOnSource)) => true
  | _ => false

/-- Expand keyword-defined triggered abilities (`exalted`, `decayed`, `myriad`, `undying`)
that do not have separate dedicated trigger pipelines, preserving multiplicity for
cumulative keywords (CR 702.83 / 702.93 / 702.116 / 702.147). -/
private def expandedKeywordTriggers (ks : Array KeywordAbility) : Array TriggeredAbility :=
  ks.foldl (fun acc k =>
    match k with
    | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
    | .simple .battleCry | .simple .melee
    | .squad _ | .hideaway _ | .suspend _ _ | .replicate _ =>
      acc ++ (KeywordAbility.expand k).triggeredAbilities
    | _ => acc) #[]

private def oneShotCauseSourceId? : EventCause → Option ObjectId
  | .oneShotEffect _ src _ => src
  | .replaced _ orig => oneShotCauseSourceId? orig
  | _ => none

private structure Layer6Delta where
  kwDepCheck? : Option (Layer6State → Bool) := none
  rem : AbilityRemoval := .none
  addKw : Array KeywordAbility := #[]
  addStatics : Array StaticAbility := #[]
  addTriggers : Array TriggeredAbility := #[]
  addActivated : Array ActivatedAbility := #[]
  addWards : Array CostSpec := #[]
  addProwess : Nat := 0
  addMana : Array ManaType := #[]
  addLantern : Bool := false
deriving Inhabited

private def Layer6Delta.isEmpty (d : Layer6Delta) : Bool :=
  d.rem == .none && d.addKw.isEmpty && d.addStatics.isEmpty && d.addTriggers.isEmpty &&
    d.addActivated.isEmpty && d.addWards.isEmpty && d.addProwess == 0 &&
    d.addMana.isEmpty && !d.addLantern

private inductive Layer6Mode where
  | full
  | keywords
  | statics
deriving BEq

/-- Extract Layer 6 deltas (keywords, wards, prowess, granted static/triggered/activated/mana
abilities, graveyard-copied abilities, and ability removal) from a single stratified
`StaticAbility` `ab` on `src` (controlled by `srcCtrl`) as it applies to `target`. -/
private def extractContinuousL6 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ab : StaticAbility) (mode : Layer6Mode := .full)
    (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Option Layer6Delta :=
  match ab with
  | .continuous cond? sc mod =>
    let isFastScope :=
      StaticAbility.isScopeSelf sc || StaticAbility.isScopeEquippedCreature sc ||
        StaticAbility.isScopeEnchantedCreature sc || StaticAbility.isScopeEnchantedPermanent sc
    let scopeMayMatch : Option Bool :=
      if isFastScope then
        some (g.matchesStaticScopeL5 src srcCtrl target sc none peerKwOf? peerHasKwExtra?)
      else if !(sc.zones.zones.contains target.zone.kind &&
          (target.zone != .battlefield || !target.status.phasedOut || EvalExpr.predMentionsPhasedOut sc.pred)) then
        some false
      else
        let ownerMayMatch : Option Bool :=
          match sc.zones.owner with
          | .any => some true
          | .matching pf =>
            if playerPredMentionsKeyword pf.pred then none
            else some (g.matchStaticPlayerFilterL5 src srcCtrl pf target.owner (fun _ => true) none peerKwOf? none peerHasKwExtra?)
          | .ofPlayer pe =>
            if playerExprMentionsKeyword pe then none
            else some ((g.evalStaticPlayerExprL5 src srcCtrl pe (fun _ => true) none peerKwOf? none peerHasKwExtra?).contains target.owner)
        match ownerMayMatch with
        | some false => some false
        | some true =>
          if predMentionsKeyword sc.pred then
            g.evalStaticPredMaybeTargetKw src srcCtrl target sc.pred (fun _ => true) none peerKwOf? peerHasKwExtra?
          else
            some (g.evalStaticPredL5 src srcCtrl target sc.pred (fun _ => true) none peerKwOf? none peerHasKwExtra?)
        | none =>
          match g.evalStaticPredMaybeTargetKw src srcCtrl target sc.pred (fun _ => true) none peerKwOf? peerHasKwExtra? with
          | some false => some false
          | _ => none
    match scopeMayMatch with
    | some false => none
    | _ =>
      let scopeNeedsDep := scopeMayMatch.isNone
      let condNeedsDep := cond?.any condMentionsKeyword
      let condOkNow :=
        condNeedsDep || cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none peerKwOf? none peerHasKwExtra?)
      if !condOkNow then none
      else
        let kwDep : Option (Layer6State → Bool) :=
          if !scopeNeedsDep && !condNeedsDep then none
          else
            let peerFn := peerKwOf?.getD g.baseKeywordsWithCounters
            let peerExtraFn : GameObject → KeywordTag → Bool :=
              peerHasKwExtra?.getD fun x kw =>
                match kw with
                | .param .ward => !(KeywordAbility.wardCosts (peerFn x)).isEmpty
                | .param .equip => !isFaceDownMasked x && (g.baseCard x).allActivatedAbilities.any (·.isEquip)
                | _ => false
            some fun curSt =>
              let kwFn : GameObject → Array KeywordAbility := fun x =>
                if x.id == target.id then curSt.kw else peerFn x
              let extraFn : GameObject → KeywordTag → Bool := fun x kw =>
                if x.id == target.id then g.layer6StateHasExtraKeyword target curSt kw
                else peerExtraFn x kw
              (!scopeNeedsDep || g.matchesStaticScopeL5 src srcCtrl target sc none (some kwFn) (some extraFn)) &&
                (!condNeedsDep ||
                  cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none (some kwFn) none (some extraFn)))
        let isFull := mode == .full
        let isLanternScope := isFull && sc == StaticAbility.scopeLandsYouControl
        let d := mod.flatten.foldl (fun (acc : Layer6Delta) m =>
          match m with
          | .loseAllAbilities => { acc with rem := .all }
          | .loseKeywords ks =>
            if !trackKw || ks.isEmpty then acc
            else
              let nextRem : AbilityRemoval :=
                match acc.rem with
                | .all => .all
                | .none =>
                  if ks == #[Keyword.indestructible] then .loseIndestructible
                  else .loseKeywords ks
                | .loseIndestructible =>
                  if ks == #[Keyword.indestructible] then .loseIndestructible
                  else .loseKeywords (#[Keyword.indestructible] ++ ks)
                | .loseKeywords prev => .loseKeywords (prev ++ ks)
              { acc with rem := nextRem }
          | .grantKeywords ks =>
            if !trackKw then acc
            else
              let effKs := resolveProtectionKeywords src ks (dropUnchosen := true)
              if effKs.isEmpty then acc
              else
                let expAct := (KeywordAbility.expandAll effKs).activatedAbilities
                { acc with
                  addKw := KeywordAbility.merge acc.addKw effKs
                  addTriggers :=
                    if isFull then acc.addTriggers ++ expandedKeywordTriggers effKs
                    else acc.addTriggers
                  addActivated :=
                    if isFull then acc.addActivated ++ expAct
                    else acc.addActivated ++ expAct.filter (·.isEquip)
                  addWards := acc.addWards ++ KeywordAbility.wardCosts effKs
                  addProwess := if isFull then acc.addProwess + KeywordAbility.prowessCount effKs else acc.addProwess }
          | .grantStatic sas =>
            if sas.isEmpty then acc
            else { acc with addStatics := acc.addStatics ++ sas }
          | .grantTriggered trs =>
            if !isFull || trs.isEmpty then acc
            else { acc with addTriggers := acc.addTriggers ++ trs }
          | .grantActivated abs =>
            if abs.isEmpty || (!isFull && !trackKw) then acc
            else if !isFull then
              let eqAbs := abs.filter (·.isEquip)
              if eqAbs.isEmpty then acc
              else { acc with addActivated := acc.addActivated ++ eqAbs }
            else
              let (mAdd, lAdd) := abs.foldl (fun (ms, lt) act =>
                match act.manaProduction? with
                | some mp =>
                  match mp.spec with
                  | .oneOf .anyColor (.const 1) =>
                    if isLanternScope then (ms, true)
                    else (ms ++ anyColorMana, lt)
                  | .oneOf (.explicit ts) (.const 1) => (ms ++ ts, lt)
                  | .sequence items =>
                    let fixedTs := items.filterMap fun (t, v) =>
                      match v with | .const 1 => some t | _ => none
                    (ms ++ fixedTs, lt)
                  | _ => (ms, lt)
                | none => (ms, lt)) (#[], false)
              { acc with
                addActivated := acc.addActivated ++ abs
                addMana := acc.addMana ++ mAdd
                addLantern := acc.addLantern || lAdd }
          | .copyActivatedFrom filter =>
            if !target.isOnBattlefield || (!isFull && !trackKw) then acc
            else
              let copied := (g.evalStaticObjsL5 src srcCtrl filter.toExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?).foldl
                (fun a card =>
                  let acts := (g.baseCard card).allActivatedAbilities
                  a ++ (if isFull then acts else acts.filter (·.isEquip))) #[]
              if copied.isEmpty then acc
              else { acc with addActivated := acc.addActivated ++ copied }
          | _ => acc) ({ kwDepCheck? := kwDep } : Layer6Delta)
        if d.isEmpty then none else some d
  | _ => none

/-- True when `ab` either strips abilities or grants a static ability (CR 613.1f). -/
private def staticGrantsOrStripsStatic (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .grantStatic sas => !sas.isEmpty
      | _ => false) mod
  | _ => false

/-- True when `ab` grants or removes keywords, wards, Equip abilities, or grants/strips statics in Layer 6. -/
private def staticAffectsKeywordsL6 (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .loseKeywords ks => !ks.isEmpty
      | .grantKeywords ks => !ks.isEmpty
      | .grantStatic sas => !sas.isEmpty
      | .grantActivated abs => abs.any (·.isEquip)
      | .copyActivatedFrom _ => true
      | _ => false) mod
  | _ => false

/-- True when `ab` can affect any Layer 6 characteristic (CR 613.1f). -/
private def staticAffectsAnyL6 (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .loseKeywords ks => !ks.isEmpty
      | .grantKeywords ks => !ks.isEmpty
      | .grantStatic sas => !sas.isEmpty
      | .grantTriggered trs => !trs.isEmpty
      | .grantActivated abs => !abs.isEmpty
      | .copyActivatedFrom _ => true
      | _ => false) mod
  | _ => false

/-- True when `ab` is a `.continuous` static ability scoped solely to the
permanent `src` is attached to (CR 301.5 / 303.4 / 613.1f). -/
private def isAttachedHostStatic : StaticAbility → Bool
  | .continuous _ sc _ => StaticAbility.isAttachedHostScope sc
  | _ => false

/-- True when `o` is a stacked activated or triggered ability (not a spell or permanent). -/
private def isStackAbilityObj (o : GameObject) : Bool :=
  o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome)

/-- True when `ab` is a `.continuous` static ability whose zone scope includes `zk`. -/
private def staticMayAffectZone (zk : ZoneKind) : StaticAbility → Bool
  | .continuous _ sc _ => sc.zones.zones.contains zk
  | _ => false

/-- True when `ab` directly satisfies `pred` or transitively grants (via `.grantStatic`)
a static ability satisfying `pred`. -/
private def staticDirectlyOrTransitivelyMatches (pred : StaticAbility → Bool) :
    Nat → StaticAbility → Bool
  | 0, ab => pred ab
  | fuel + 1, ab =>
    pred ab ||
      match ab with
      | .continuous _ _ mod =>
        modAnyLeaf (fun
          | .grantStatic sas => sas.any (staticDirectlyOrTransitivelyMatches pred fuel)
          | _ => false) mod
      | _ => false

/-- True when `ab` transitively grants (via `.grantStatic`) a static ability matching `pred`. -/
private def staticTransitivelyGrants (pred : StaticAbility → Bool) (fuel : Nat) :
    StaticAbility → Bool
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .grantStatic sas => sas.any (staticDirectlyOrTransitivelyMatches pred fuel)
      | _ => false) mod
  | _ => false

/-- True when `ab` on `src` directly matches `pred` for `target` (respecting attached-host
or non-battlefield zone scope) or transitively grants a static ability matching `pred`. -/
private def staticMayAffectTargetLayer6 (src target : GameObject) (pred : StaticAbility → Bool)
    (ab : StaticAbility) : Bool :=
  if target.isOnBattlefield then
    ((src.attachedTo == some target.id || !isAttachedHostStatic ab) && pred ab) ||
      staticTransitivelyGrants pred 3 ab
  else if !isStackAbilityObj target then
    let zk := target.zone.kind
    (staticMayAffectZone zk ab && pred ab) ||
      staticTransitivelyGrants (fun s => staticMayAffectZone zk s && pred s) 3 ab
  else false

private def isKwDepL6Static : Nat → StaticAbility → Bool
  | 0, _ => false
  | fuel + 1, .continuous cond? sc mod =>
    let mentionsKw :=
      objFilterMentionsKeyword sc || cond?.any condMentionsKeyword
    let affectsL6 :=
      modAnyLeaf (fun
        | .loseAllAbilities => true
        | .grantStatic sas => !sas.isEmpty
        | _ => false) mod
    (mentionsKw && affectsL6) ||
      modAnyLeaf (fun
        | .grantStatic sas => sas.any (isKwDepL6Static fuel)
        | _ => false) mod
  | _, _ => false

/-- True when any battlefield permanent (including `target` itself) or command-zone
emblem has a static ability satisfying `pred` (directly or transitively via `.grantStatic`)
that could apply to `target` in any non-stack-ability zone (CR 114.4 / 613.1f). -/
def hasPeerOrEmblemStaticLayer6 (g : Game) (target : GameObject)
    (pred : StaticAbility → Bool) (hasCopy? : Option Bool := none) : Bool :=
  if isStackAbilityObj target then false
  else
    let zk := target.zone.kind
    let hasCopy := hasCopy?.getD g.layerSummary.hasCopy
    g.battlefield.any (fun src =>
      !src.status.faceDown &&
        let bc := if hasCopy then g.baseCard src else src.printed
        !bc.staticAbilities.isEmpty &&
          bc.staticAbilities.any (staticMayAffectTargetLayer6 src target pred)) ||
    (g.zoneObjects .command).any (fun src =>
      !src.printed.staticAbilities.isEmpty &&
        (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
        src.printed.staticAbilities.any fun ab =>
          if target.isOnBattlefield then
            pred ab || staticTransitivelyGrants pred 3 ab
          else
            (staticMayAffectZone zk ab && pred ab) ||
              staticTransitivelyGrants (fun s => staticMayAffectZone zk s && pred s) 3 ab)

private inductive L6TsSource where
  | fixed (ts : Nat × Nat)
  | base
  | counter (k : CounterKind)
  | attachBase (att : GameObject)
  | peerBase (src : GameObject)
  | objEntry (emb : GameObject)
  | eff (eid : EffectId) (pos : Nat)
  | grantedOnTarget (inner : L6TsSource)
deriving Inhabited

private structure Layer6UnifiedEntry where
  idx : Nat
  ts : Nat × Nat := (0, 0)
  scope : ObjectScope := .objects #[]
  kwDepCheck? : Option (Layer6State → Bool) := none
  requiresRetainsBase : Bool := false
  requiresGrantedIdx? : Option Nat := none
  setsGrantedIdx : Bool := false
  rem : AbilityRemoval := .none
  addKw : Array KeywordAbility := #[]
  addStaticsRaw : Array StaticAbility := #[]
  addStatics : Array (StaticAbility × (Nat × Nat)) := #[]
  addTriggers : Array TriggeredAbility := #[]
  addActivated : Array ActivatedAbility := #[]
  addWards : Array CostSpec := #[]
  addProwess : Nat := 0
  addIronFist : Nat := 0
  addMana : Array ManaType := #[]
  addLantern : Bool := false
  addColorlessGrant : Bool := false
deriving Inhabited

/-- Authoritative single Layer 6 evaluator across keywords, static abilities,
triggered abilities, prowess, Iron Fist tap grants, ward costs, graveyard-copied /
loyalty activated abilities, and mana grants, ordered by CR 613.7 / 613.7a / 613.7e
timestamps and CR 613.8 dependencies. Guarded by `g.layerSummary` and a single pass
over `g.battlefield` + `g.zoneObjects .command`. -/
private def evalLayer6Aux (g : Game) (needStaticsTs : Bool) (mode : Layer6Mode) :
    Nat → GameObject → Layer6State
  | peerFuel, o =>
    if o.isLkiSnapshot then
      let ts := if needStaticsTs then g.objectEntryTimestamp o else (0, 0)
      let retains := (o.lkiLayer6.map (·.retainsPrintedAbilities)).getD (!isFaceDownMasked o)
      let acts :=
        match o.lkiLayer6 with
        | some l6 => l6.activatedAbilities
        | none => if isFaceDownMasked o then #[] else o.printed.allActivatedAbilities
      { retainsBase := retains
        kw := if mode == .statics then #[] else resolveProtectionKeywords o o.printed.keywords (dropUnchosen := false)
        staticsWithTs := if mode == .keywords then #[] else o.printed.staticAbilities.map (·, ts)
        triggers := if mode != .full then #[] else o.printed.triggeredAbilities
        activated :=
          if mode == .full then acts
          else if mode == .keywords then acts.filter (·.isEquip)
          else #[]
        wards := if mode == .statics then #[] else (o.lkiLayer6.map (·.wardCosts)).getD #[]
        prowessCount := if mode != .full then 0 else (o.lkiLayer6.map (·.prowessCount)).getD 0
        ironFistCount := if mode != .full then 0 else (o.lkiLayer6.map (·.ironFistTapGrants)).getD 0
        manaGrants := #[]
        lanternGrant := false
        colorlessGrant := false }
    else
    let ls := g.layerSummary
    let hasCopy := ls.hasCopy
    let bf := g.battlefield
    let cmds := g.zoneObjects .command
    let isStackAb := isStackAbilityObj o
    let isFull : Bool := mode == .full
    let isKwMode : Bool := mode == .keywords
    -- Single pass over battlefield + command zone to collect attachments, emblems,
    -- basic-land-set presence, Layer-6 static grant/strip presence, and kw-dependent L6 statics.
    let (attachedHostIds, hasBoardBasicLandSet, hasBoardStaticGrant, hasPeerStaticOrStrip,
         hasBoardStripOrGrant, hasBoardKwDepL6, hasBoardAnyL6, hasBoardKwL6, oAttachments, emblems) := Id.run do
      if isStackAb then
        return (#[], false, false, false, false, false, false, false, #[], #[])
      let mut hostIds : Array ObjectId := #[]
      let mut boardBasic := ls.hasBasicLandSet
      let mut boardGrant := false
      let mut peerGrantOrStrip := false
      let mut boardStripOrGrant := false
      let mut boardKwDep := ls.hasCwAbilities
      let mut boardAnyL6 := false
      let mut boardKwL6 := false
      let mut oAtts : Array GameObject := #[]
      let mut embs : Array GameObject := #[]
      let checkBasic := !boardBasic
      let checkKwDep := mode == .statics && !boardKwDep
      if checkKwDep && ls.hasGrantedStaticAbilities then
        for (_, s) in g.activeEffects do
          match s with
          | .layered _ (.abilities add _) d =>
            if !boardKwDep && g.durationActive d && add.staticAbilities.any (isKwDepL6Static 3) then
              boardKwDep := true
          | _ => pure ()
      for src in bf do
        if let some hid := src.attachedTo then
          if !hostIds.contains hid then hostIds := hostIds.push hid
          if o.isOnBattlefield && hid == o.id && src.id != o.id then
            oAtts := oAtts.push src
        if !src.status.faceDown then
          let srcBc := if hasCopy then g.baseCard src else src.printed
          if !srcBc.staticAbilities.isEmpty then
            for ab in srcBc.staticAbilities do
              if let .continuous .. := ab then
                if checkBasic && !boardBasic && staticIsBasicLandSet 3 ab then
                  boardBasic := true
                if !boardAnyL6 && staticAffectsAnyL6 ab then
                  boardAnyL6 := true
                if !boardKwL6 && staticAffectsKeywordsL6 ab then
                  boardKwL6 := true
                if !boardGrant && staticTransitivelyGrants staticAffectsAnyL6 3 ab then
                  boardGrant := true
                if !boardStripOrGrant && staticGrantsOrStripsStatic ab then
                  boardStripOrGrant := true
                if !peerGrantOrStrip &&
                    ((!isAttachedHostStatic ab && staticGrantsOrStripsStatic ab) ||
                      staticTransitivelyGrants staticGrantsOrStripsStatic 3 ab) then
                  peerGrantOrStrip := true
                if checkKwDep && !boardKwDep && isKwDepL6Static 3 ab then
                  boardKwDep := true
      for emb in cmds do
        if !emb.printed.staticAbilities.isEmpty &&
            (if hasCopy then g.baseCard emb else emb.printed).types.isEmpty then
          embs := embs.push emb
          for ab in emb.printed.staticAbilities do
            if let .continuous .. := ab then
              if checkBasic && !boardBasic && staticIsBasicLandSet 3 ab then
                boardBasic := true
              if !boardAnyL6 && staticAffectsAnyL6 ab then
                boardAnyL6 := true
              if !boardKwL6 && staticAffectsKeywordsL6 ab then
                boardKwL6 := true
              if !boardGrant && staticTransitivelyGrants staticAffectsAnyL6 3 ab then
                boardGrant := true
              if !boardStripOrGrant && staticGrantsOrStripsStatic ab then
                boardStripOrGrant := true
              if !peerGrantOrStrip &&
                  (staticGrantsOrStripsStatic ab ||
                    staticTransitivelyGrants staticGrantsOrStripsStatic 3 ab) then
                peerGrantOrStrip := true
              if checkKwDep && !boardKwDep && isKwDepL6Static 3 ab then
                boardKwDep := true
      return (hostIds, boardBasic, boardGrant, peerGrantOrStrip, boardStripOrGrant,
        boardKwDep, boardAnyL6, boardKwL6, oAtts, embs)
    let hasBasicLandSet := o.isOnBattlefield && hasBoardBasicLandSet
    let trackKw : Bool := mode != .statics || hasBoardKwDepL6
    let srcRelPred : StaticAbility → Bool :=
      if isFull then staticAffectsAnyL6
      else if trackKw then staticAffectsKeywordsL6
      else staticGrantsOrStripsStatic
    let effGrantsRelStatic : Bool :=
      ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          !add.staticAbilities.isEmpty && g.durationActive d &&
            add.staticAbilities.any (fun ab => srcRelPred ab || staticTransitivelyGrants srcRelPred 3 ab)
        | _ => false
    let hasStaticEff := ls.hasAbilityRemovalAll || effGrantsRelStatic
    let hasAnyStaticGrant := effGrantsRelStatic || hasBoardStaticGrant
    let hasBoardRelL6 : Bool :=
      if isFull then hasBoardAnyL6
      else if trackKw then hasBoardKwL6
      else hasBoardStripOrGrant
    let pushUniqMana (acc xs : Array ManaType) : Array ManaType :=
      xs.foldl (fun a t => if a.contains t then a else a.push t) acc
    let peerL6Of (x : GameObject) : Layer6State :=
      match peerFuel with
      | fuel' + 1 => evalLayer6Aux g false .keywords fuel' x
      | 0 =>
        let stripped := x.isOnBattlefield && hasBoardBasicLandSet &&
          (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
        if isFaceDownMasked x || stripped then
          let ckws := keywordCounterAbilities x
          { kw := ckws, wards := KeywordAbility.wardCosts ckws }
        else
          let kws := g.baseKeywordsWithCounters x
          { retainsBase := true
            kw := kws
            wards := KeywordAbility.wardCosts kws
            activated := (g.baseCard x).allActivatedAbilities.filter (·.isEquip) }
    let peerKwOf (x : GameObject) : Array KeywordAbility :=
      if x.isLkiSnapshot then resolveProtectionKeywords x x.printed.keywords (dropUnchosen := false)
      else match peerFuel with
        | fuel' + 1 => (evalLayer6Aux g false .keywords fuel' x).kw
        | 0 => (peerL6Of x).kw
    let peerHasKwExtra (x : GameObject) (kw : KeywordTag) : Bool :=
      match kw with
      | .param .ward | .param .equip =>
        if x.isLkiSnapshot then staticLkiHasKeyword x kw
        else g.layer6StateHasExtraKeyword x (peerL6Of x) kw
      | _ => false
    let peerStaticsWithTs (x : GameObject) : Array (StaticAbility × (Nat × Nat)) :=
      match peerFuel with
      | fuel' + 1 => (evalLayer6Aux g true .statics fuel' x).staticsWithTs
      | 0 =>
        let xStripped := x.isOnBattlefield && hasBoardBasicLandSet &&
          (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
        if isFaceDownMasked x || xStripped then #[]
        else
          let (xBc, xTs) := g.baseCardWithTs x
          if xBc.staticAbilities.isEmpty then #[]
          else
            let xTcs := g.evalLayer3 x
            let sas := if xTcs.isEmpty then xBc.staticAbilities
              else xBc.staticAbilities.map (TextChange.applyStaticAbility xTcs)
            sas.map (·, xTs)
    let grantedColorlessTwoAct : ActivatedAbility :=
      ActivatedAbility.manaAbility (.fixed #[.colorless, .colorless])
    let (bc, initBaseTs) :=
      if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))
    let oTcs := g.evalLayer3 o
    let ctrl? := g.controllerOf o
    let oCtrl := ctrl?.getD o.owner
    let needL4 := hasBasicLandSet || (isFull && o.isOnBattlefield) || ls.hasAbilities
    let l4 : Layer4Result :=
      if !needL4 then { types := #[], subtypes := #[], supertypes := #[] }
      else if o.isOnBattlefield then g.evalLayer4Full o (some ls)
      else
        let (ts, subs, sups) := g.evalLayer4 o
        { types := ts, subtypes := subs, supertypes := sups }
    let oIsCreature := o.isOnBattlefield && l4.types.contains .creature
    let oIsLand := isFull && o.isOnBattlefield && l4.types.contains .land
    let strippedByL4 := hasBasicLandSet && l4.strippedRulesTextByBasicLandSet
    -- CR 305.6: A land on the battlefield with a basic land type has the intrinsic
    -- mana ability `{T}: Add {color}` for each of its basic land types.
    let intrinsicLandMana : Array ActivatedAbility :=
      if oIsLand then
        l4.subtypes.filterMap fun sub =>
          sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
      else #[]
    let mappedOwnStatics : Array StaticAbility :=
      if isFaceDownMasked o || strippedByL4 || bc.staticAbilities.isEmpty then #[]
      else if oTcs.isEmpty then bc.staticAbilities
      else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
    let ownSelfDeltas : Array Layer6Delta :=
      if !o.isOnBattlefield || mappedOwnStatics.isEmpty then #[]
      else
        mappedOwnStatics.filterMap fun ab =>
          if srcRelPred ab then
            g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
          else none
    let initState : Layer6State :=
      if isFaceDownMasked o || strippedByL4 then
        if isFull then { activated := intrinsicLandMana }
        else {}
      else if mode == .statics && !trackKw then
        { retainsBase := true
          staticsWithTs :=
            if mappedOwnStatics.isEmpty then #[] else mappedOwnStatics.map (·, initBaseTs) }
      else
        let printedKw : Array KeywordAbility :=
          let rawKw :=
            if oTcs.isEmpty then bc.keywords
            else HasTextChange.applyTextChanges oTcs bc.keywords
          resolveProtectionKeywords o rawKw (dropUnchosen := false)
        if !isFull then
          { retainsBase := true
            kw := printedKw
            staticsWithTs :=
              if isKwMode || mappedOwnStatics.isEmpty then #[]
              else mappedOwnStatics.map (·, initBaseTs)
            wards := KeywordAbility.wardCosts printedKw }
        else
          let ownAct : Array ActivatedAbility :=
            if oTcs.isEmpty then bc.activatedAbilities
            else bc.activatedAbilities.map (TextChange.applyActivatedAbility oTcs)
          let expandedKwAct : Array ActivatedAbility :=
            (KeywordAbility.expandAll printedKw).activatedAbilities.filter fun ab =>
              !ownAct.contains ab
          let dedupIntrinsicLandMana : Array ActivatedAbility :=
            intrinsicLandMana.filter fun ab => !ownAct.contains ab
          let impTrig : Array TriggeredAbility :=
            if bc.impending.isSome then #[TriggeredAbility.impendingEndStep]
            else #[]
          { retainsBase := true
            kw := printedKw
            staticsWithTs :=
              if mappedOwnStatics.isEmpty then #[] else mappedOwnStatics.map (·, initBaseTs)
            triggers :=
              let rawPrintedTrigs :=
                if bc.isMarduOrJeskaiChoice && o.status.chosenAnchor != some "Jeskai" then
                  bc.triggeredAbilities.filter fun ab =>
                    match ab.effect.body with
                    | .ifCond (.exists (.filter .this (.chosenAnchorIs "Jeskai"))) _ _ => false
                    | _ => true
                else bc.triggeredAbilities
              (if oTcs.isEmpty then rawPrintedTrigs
               else rawPrintedTrigs.map (TextChange.applyTriggeredAbility oTcs)) ++
                impTrig ++ expandedKeywordTriggers printedKw
            activated :=
              ownAct ++
                expandedKwAct ++
                dedupIntrinsicLandMana
            wards := KeywordAbility.wardCosts printedKw
            prowessCount := KeywordAbility.prowessCount printedKw }
    let scopeMatchesL6 (cur : Layer6State) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains o.id
      | .creaturesControlledBy p => oIsCreature && g.controlledBy o p
      | .creaturesWithout kw =>
        oIsCreature && kw.any (fun k => !cur.kw.contains k)
      | .permanentsOfSubtype p s => o.isOnBattlefield && g.controlledBy o p && l4.subtypes.contains s
    let entryApplies (cur : Layer6State) (e : Layer6UnifiedEntry) : Bool :=
      (!e.requiresRetainsBase || cur.retainsBase) &&
      (match e.requiresGrantedIdx? with
       | some gi => cur.activeGrantedIdx.contains gi
       | none => true) &&
      (match e.kwDepCheck? with | some f => f cur | none => true) &&
      scopeMatchesL6 cur e.scope
    let applyStep (cur : Layer6State) (e : Layer6UnifiedEntry) : Layer6State :=
      let base : Layer6State :=
        match e.rem with
        | .none => cur
        | .loseIndestructible =>
          if o.isOnBattlefield && trackKw then
            { cur with kw := cur.kw.filter (· != Keyword.indestructible) }
          else cur
        | .loseKeywords ks =>
          if trackKw then
            let kwMatchesRemoved (removed k : KeywordAbility) : Bool :=
              match removed, k with
              | .hexproof none, .hexproof _ => true
              | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
              | a, b => a == b
            let (keptKw, removedKw) :=
              cur.kw.foldl (fun (kept, rem) k =>
                if ks.any (fun r => kwMatchesRemoved r k) then (kept, rem.push k)
                else (kept.push k, rem)) (#[], #[])
            if removedKw.isEmpty then cur
            else
              let dropDerived {α : Type} [BEq α] (xs removed kept : Array α) : Array α :=
                if removed.isEmpty then xs
                else
                  let dropAll := removed.filter (!kept.contains ·)
                  let dropSome := removed.filter (kept.contains ·)
                  let xs' := if dropAll.isEmpty then xs else xs.filter (!dropAll.contains ·)
                  dropSome.foldl (fun acc r =>
                    match acc.findIdx? (· == r) with
                    | some idx => acc.eraseIdx! idx
                    | none => acc) xs'
              let expandAct (arr : Array KeywordAbility) : Array ActivatedAbility :=
                let all := (KeywordAbility.expandAll arr).activatedAbilities
                if isFull then all else all.filter (·.isEquip)
              let expandTrigs (arr : Array KeywordAbility) : Array TriggeredAbility :=
                if !isFull then #[]
                else
                  expandedKeywordTriggers arr ++
                    (if arr.any (fun | .impending .. => true | _ => false) then
                      #[TriggeredAbility.impendingEndStep]
                     else #[])
              { cur with
                kw := keptKw
                triggers := dropDerived cur.triggers (expandTrigs removedKw) (expandTrigs keptKw)
                activated := dropDerived cur.activated (expandAct removedKw) (expandAct keptKw)
                wards := dropDerived cur.wards
                  (KeywordAbility.wardCosts removedKw) (KeywordAbility.wardCosts keptKw)
                prowessCount :=
                  if isFull && removedKw.contains Keyword.prowess then 0 else cur.prowessCount }
          else cur
        | .all => {}
      let nextGranted :=
        if e.setsGrantedIdx then base.activeGrantedIdx.push e.idx else base.activeGrantedIdx
      if isKwMode then
        { retainsBase := base.retainsBase
          activeGrantedIdx := nextGranted
          kw := KeywordAbility.merge base.kw e.addKw
          activated := base.activated ++ e.addActivated
          wards := base.wards ++ e.addWards }
      else if mode == .statics then
        { retainsBase := base.retainsBase
          activeGrantedIdx := nextGranted
          kw := if trackKw then KeywordAbility.merge base.kw e.addKw else base.kw
          staticsWithTs := base.staticsWithTs ++ e.addStatics
          activated := if trackKw then base.activated ++ e.addActivated else base.activated
          wards := if trackKw then base.wards ++ e.addWards else base.wards }
      else
        { retainsBase := base.retainsBase
          activeGrantedIdx := nextGranted
          kw := KeywordAbility.merge base.kw e.addKw
          staticsWithTs := base.staticsWithTs ++ e.addStatics
          triggers := base.triggers ++ e.addTriggers
          activated := base.activated ++ e.addActivated
          wards := base.wards ++ e.addWards
          prowessCount := base.prowessCount + e.addProwess
          ironFistCount := base.ironFistCount + e.addIronFist
          manaGrants := pushUniqMana base.manaGrants e.addMana
          lanternGrant := base.lanternGrant || e.addLantern
          colorlessGrant := base.colorlessGrant || e.addColorlessGrant }
    let rec pushDeltaAux : Nat → Array (L6TsSource × Layer6UnifiedEntry) →
        L6TsSource → Layer6Delta → ObjectScope → Bool → Option Nat →
        Array (L6TsSource × Layer6UnifiedEntry)
      | depth, pending, tsSrc, d, sc, requiresRetainsBase, requiresGrantedIdx? =>
        let grantedDeltas : Array Layer6Delta :=
          match depth with
          | 0 => #[]
          | _ + 1 =>
            if !o.isOnBattlefield || d.addStatics.isEmpty then #[]
            else
              d.addStatics.filterMap fun ab =>
                if srcRelPred ab then
                  g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
                else none
        let hasSelf := !grantedDeltas.isEmpty
        let hasDirect :=
          d.rem != .none || !d.addKw.isEmpty || (!isKwMode && !d.addStatics.isEmpty) ||
            !d.addTriggers.isEmpty || !d.addActivated.isEmpty || !d.addWards.isEmpty ||
            d.addProwess > 0 || !d.addMana.isEmpty || d.addLantern
        if !hasDirect && !hasSelf then pending
        else
          let gi := pending.size
          let pending := pending.push (tsSrc, {
            idx := gi
            scope := sc
            kwDepCheck? := d.kwDepCheck?
            requiresRetainsBase := requiresRetainsBase
            requiresGrantedIdx? := requiresGrantedIdx?
            setsGrantedIdx := hasSelf
            rem := d.rem
            addKw := d.addKw
            addStaticsRaw := if !isKwMode && needStaticsTs then d.addStatics else #[]
            addStatics :=
              if isKwMode || needStaticsTs || d.addStatics.isEmpty then #[]
              else d.addStatics.map (·, (0, 0))
            addTriggers := d.addTriggers
            addActivated := d.addActivated
            addWards := d.addWards
            addProwess := d.addProwess
            addMana := d.addMana
            addLantern := d.addLantern
          })
          match depth with
          | 0 => pending
          | depth' + 1 =>
            if hasSelf then
              grantedDeltas.foldl (fun p dl =>
                pushDeltaAux depth' p (.grantedOnTarget tsSrc) dl (.objects #[o.id]) false (some gi)) pending
            else pending
    let pushDelta (pending : Array (L6TsSource × Layer6UnifiedEntry)) (tsSrc : L6TsSource)
        (d : Layer6Delta) (sc : ObjectScope := .objects #[o.id])
        (requiresRetainsBase : Bool := false) (requiresGrantedIdx? : Option Nat := none) :
        Array (L6TsSource × Layer6UnifiedEntry) :=
      pushDeltaAux 3 pending tsSrc d sc requiresRetainsBase requiresGrantedIdx?
    Id.run do
      let mut pending : Array (L6TsSource × Layer6UnifiedEntry) := #[]
      -- 0. Own printed self statics gated on `retainsBase` in CR 613.7 / 613.8 order.
      for d in ownSelfDeltas do
        pending := pushDelta pending .base d (requiresRetainsBase := true)
      -- 1. All 15 CR 122.1b keyword counters (CR 613.7c), replicating cumulative counters.
      if trackKw && !o.status.counters.isEmpty then
        for (k, kw) in CounterKind.keywordCounters do
          let cnt := o.status.counterCount k
          if cnt > 0 then
            let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
            pending := pending.push (.counter k, {
              idx := pending.size
              scope := .objects #[o.id]
              addKw := kwArr
              addTriggers := if isFull then expandedKeywordTriggers kwArr else #[]
              addProwess := if isFull then KeywordAbility.prowessCount kwArr else 0
            })
      if !isStackAb && (hasAnyStaticGrant || hasBoardRelL6) then
        let globalSimple := !hasStaticEff && !hasBoardBasicLandSet && !hasPeerStaticOrStrip
        if o.isOnBattlefield then
          -- 2. Attached Auras and Equipment at CR 613.7a / 613.7e timestamp (`max(attachmentTs, abTs)`).
          for att in oAttachments do
            let attBc := if hasCopy then g.baseCard att else att.printed
            let attSkip :=
              !hasAnyStaticGrant &&
                (att.status.faceDown || attBc.staticAbilities.isEmpty ||
                  !attBc.staticAbilities.any srcRelPred)
            if !attSkip then
              let attCtrl := g.controllerOf att |>.getD att.owner
              let attSimple := globalSimple && !att.status.faceDown && !attachedHostIds.contains att.id
              if attSimple then
                let attTcs := g.evalLayer3 att
                for ab0 in attBc.staticAbilities do
                  if srcRelPred ab0 then
                    let ab := if attTcs.isEmpty then ab0 else TextChange.applyStaticAbility attTcs ab0
                    if let some d := g.extractContinuousL6 att attCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                      pending := pushDelta pending (.attachBase att) d
              else
                let attStatics := peerStaticsWithTs att
                if !attStatics.isEmpty then
                  let attAttachTs := g.attachmentTimestamp att o.id
                  for (ab, abTs) in attStatics do
                    if srcRelPred ab then
                      if let some d := g.extractContinuousL6 att attCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                        pending := pushDelta pending (.fixed (maxTs attAttachTs abTs)) d
          -- 3. Peer battlefield permanents and command-zone emblems (CR 114.4 / 613.7a / 613.7d).
          for src in bf do
            if src.id != o.id && src.attachedTo != some o.id then
              let srcBc := if hasCopy then g.baseCard src else src.printed
              let srcSkip :=
                !hasAnyStaticGrant &&
                  (src.status.faceDown || srcBc.staticAbilities.isEmpty ||
                    !srcBc.staticAbilities.any (fun ab => !isAttachedHostStatic ab && srcRelPred ab))
              if !srcSkip then
                let srcCtrl := g.controllerOf src |>.getD src.owner
                let srcSimple := globalSimple && !src.status.faceDown && !attachedHostIds.contains src.id
                if srcSimple then
                  let srcTcs := g.evalLayer3 src
                  for ab0 in srcBc.staticAbilities do
                    if !isAttachedHostStatic ab0 && srcRelPred ab0 then
                      let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
                      if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                        pending := pushDelta pending (.peerBase src) d
                else
                  let srcStatics := peerStaticsWithTs src
                  for (ab, abTs) in srcStatics do
                    if srcRelPred ab then
                      if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                        pending := pushDelta pending (.fixed abTs) d
          for emb in emblems do
            if emb.printed.staticAbilities.any srcRelPred then
              let srcCtrl := g.controllerOf emb |>.getD emb.owner
              for ab in emb.printed.staticAbilities do
                if srcRelPred ab then
                  if let some d := g.extractContinuousL6 emb srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                    pending := pushDelta pending (.objEntry emb) d
        else
          -- 3b. Non-battlefield non-stack-ability objects receiving abilities from battlefield
          -- statics and command-zone emblems, preserving granted timestamps (CR 114.4 / 613.7a).
          let zk := o.zone.kind
          for src in bf do
            let srcBc := if hasCopy then g.baseCard src else src.printed
            let srcSkip :=
              !hasAnyStaticGrant &&
                (src.status.faceDown || srcBc.staticAbilities.isEmpty ||
                  !srcBc.staticAbilities.any (fun ab => staticMayAffectZone zk ab && srcRelPred ab))
            if !srcSkip then
              let srcCtrl := g.controllerOf src |>.getD src.owner
              let srcSimple := globalSimple && !src.status.faceDown && !attachedHostIds.contains src.id
              if srcSimple then
                let srcTcs := g.evalLayer3 src
                for ab0 in srcBc.staticAbilities do
                  if staticMayAffectZone zk ab0 && srcRelPred ab0 then
                    let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
                    if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                      pending := pushDelta pending (.peerBase src) d
              else
                let srcStatics := peerStaticsWithTs src
                for (ab, abTs) in srcStatics do
                  if staticMayAffectZone zk ab && srcRelPred ab then
                    if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                      pending := pushDelta pending (.fixed abTs) d
          for emb in emblems do
            if emb.printed.staticAbilities.any (fun ab => staticMayAffectZone zk ab && srcRelPred ab) then
              let srcCtrl := g.controllerOf emb |>.getD emb.owner
              for ab in emb.printed.staticAbilities do
                if staticMayAffectZone zk ab && srcRelPred ab then
                  if let some d := g.extractContinuousL6 emb srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                    pending := pushDelta pending (.objEntry emb) d
      -- 4. Active Layer 6 continuous effects and Emrakul colorless mana grants (CR 613.7b).
      if ls.hasAbilities || (isFull && ls.hasColorlessGrant) then
        for pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]!
          match s with
          | .layered sc (.abilities add rem) d =>
            if (isFull || trackKw || rem == .all || !add.staticAbilities.isEmpty ||
                  !add.activatedAbilities.isEmpty) &&
                g.durationActive d && g.effectPhasingAllows o eid sc d then
              let grantedStatics := add.staticAbilities
              let fsKw : Array KeywordAbility :=
                if trackKw && add.firstStrikeOnYourTurn && ctrl?.any g.isOnActiveTeam then
                  #[Keyword.firstStrike]
                else #[]
              let grantedDeltas : Array Layer6Delta :=
                if !o.isOnBattlefield || grantedStatics.isEmpty then #[]
                else
                  grantedStatics.filterMap fun ab =>
                    if srcRelPred ab then
                      g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
                    else none
              let splitGrantedDeltas := !grantedDeltas.isEmpty
              let resolvedAddKw : Array KeywordAbility :=
                if !trackKw || add.keywords.isEmpty then #[]
                else if add.keywords.any isSourceBoundProtection then
                  let durSrcId? : Option ObjectId :=
                    match d with
                    | .whileSourceOnBattlefield sid
                    | .whileTapped sid
                    | .untilSourceLeaves sid
                    | .whileSourceHasCounter sid _
                    | .whileInZone sid _ => some sid
                    | _ => none
                  let grantorId? : Option ObjectId :=
                    ((g.effectCreatedInfo? eid).bind (fun (_, c) => oneShotCauseSourceId? c)).orElse
                      (fun _ => durSrcId?)
                  match grantorId?.bind g.damageSourceById? with
                  | some grantor => resolveProtectionKeywords grantor add.keywords (dropUnchosen := true)
                  | none => add.keywords.filter (!isSourceBoundProtection ·)
                else add.keywords
              let addKw := KeywordAbility.merge resolvedAddKw fsKw
              let mut grantIdx? : Option Nat := none
              if !isFull then
                let addAct :=
                  (if trackKw then
                    (KeywordAbility.expandAll resolvedAddKw).activatedAbilities.filter (·.isEquip)
                   else #[]) ++ add.activatedAbilities.filter (·.isEquip)
                let addWards := if trackKw then KeywordAbility.wardCosts resolvedAddKw else #[]
                let keepStatics := !isKwMode && !grantedStatics.isEmpty
                if rem != .none || !addKw.isEmpty || keepStatics || !addAct.isEmpty ||
                    !addWards.isEmpty || splitGrantedDeltas then
                  let gi := pending.size
                  if splitGrantedDeltas then grantIdx? := some gi
                  pending := pending.push (.eff eid pos, {
                    idx := gi
                    scope := sc
                    setsGrantedIdx := splitGrantedDeltas
                    rem := rem
                    addKw := addKw
                    addStaticsRaw := if keepStatics && needStaticsTs then grantedStatics else #[]
                    addStatics :=
                      if !keepStatics || needStaticsTs then #[]
                      else grantedStatics.map (·, (0, 0))
                    addActivated := addAct
                    addWards := addWards
                  })
              else
                let grantedTrigs := add.triggeredAbilities ++ expandedKeywordTriggers resolvedAddKw
                let addAct := (KeywordAbility.expandAll resolvedAddKw).activatedAbilities ++ add.activatedAbilities
                let addManaFromAct : Array ManaType :=
                  add.activatedAbilities.foldl (fun ms act =>
                    match act.manaProduction? with
                    | some mp =>
                      match mp.spec with
                      | .oneOf .anyColor (.const 1) => ms ++ anyColorMana
                      | .oneOf (.explicit ts) (.const 1) => ms ++ ts
                      | .sequence items =>
                        let fixedTs := items.filterMap fun (t, v) =>
                          match v with | .const 1 => some t | _ => none
                        ms ++ fixedTs
                      | _ => ms
                    | none => ms) #[]
                let addWards := KeywordAbility.wardCosts resolvedAddKw
                let addProw := KeywordAbility.prowessCount resolvedAddKw
                if rem != .none || !addKw.isEmpty || !grantedStatics.isEmpty ||
                    !grantedTrigs.isEmpty || !addAct.isEmpty || !addWards.isEmpty ||
                    addProw > 0 || add.ironFistTapGrants > 0 || splitGrantedDeltas then
                  let gi := pending.size
                  if splitGrantedDeltas then grantIdx? := some gi
                  pending := pending.push (.eff eid pos, {
                    idx := gi
                    scope := sc
                    setsGrantedIdx := splitGrantedDeltas
                    rem := rem
                    addKw := addKw
                    addStaticsRaw := if needStaticsTs then grantedStatics else #[]
                    addStatics :=
                      if needStaticsTs || grantedStatics.isEmpty then #[]
                      else grantedStatics.map (·, (0, 0))
                    addTriggers := grantedTrigs
                    addActivated := addAct
                    addWards := addWards
                    addProwess := addProw
                    addIronFist := add.ironFistTapGrants
                    addMana := addManaFromAct
                  })
              if let some gi := grantIdx? then
                for dl in grantedDeltas do
                  pending := pushDelta pending (.grantedOnTarget (.eff eid pos)) dl (requiresGrantedIdx? := some gi)
          | .permission _ (.colorlessGrant landId _) d =>
            if isFull && o.isOnBattlefield && landId == o.id && g.durationActive d then
              pending := pending.push (.eff eid pos, {
                idx := pending.size
                scope := .objects #[o.id]
                addActivated := #[grantedColorlessTwoAct]
                addColorlessGrant := true
              })
          | _ => pure ()
      if pending.isEmpty then return initState
      if pending.size == 1 && !needStaticsTs then
        let e := pending[0]!.2
        if entryApplies initState e then return applyStep initState e
        else return initState
      let oObjTs := g.objectEntryTimestamp o
      let baseTs := if needStaticsTs then initBaseTs else (g.baseCardWithTs o).2
      let rec resolveTs : L6TsSource → Nat × Nat
        | .fixed t => t
        | .base => baseTs
        | .counter k => g.counterTimestamp o.id k
        | .attachBase att => maxTs (g.attachmentTimestamp att o.id) (g.baseCardWithTs att).2
        | .peerBase peer => (g.baseCardWithTs peer).2
        | .objEntry emb => g.objectEntryTimestamp emb
        | .eff eid pos => g.effectTimestamp eid pos
        | .grantedOnTarget inner => maxTs oObjTs (resolveTs inner)
      let raw : Array Layer6UnifiedEntry := pending.map fun (src, e) =>
        let ts := resolveTs src
        let statics :=
          if e.addStaticsRaw.isEmpty then e.addStatics
          else
            let grantTs := maxTs oObjTs ts
            e.addStaticsRaw.map (·, grantTs)
        { e with ts := ts, addStatics := statics }
      let sorted := raw.qsort fun a b =>
        if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
        else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
        else a.idx < b.idx
      let mut rem := sorted
      let mut cur := initState
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => entryApplies cur e)
        if applicable.isEmpty then break
        let dependsOn (a b : Layer6UnifiedEntry) : Bool :=
          a.idx != b.idx &&
            entryApplies cur a != entryApplies (applyStep cur b) a
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
        cur := applyStep cur chosen
        rem := rem.filter (fun e => e.idx != chosen.idx)
      return cur

/-- Evaluate `o`'s Layer 6 state without computing static-ability timestamps when
only triggers, activated abilities, wards, or flags are needed. -/
def evalLayer6Fast (g : Game) (o : GameObject) : Layer6State :=
  evalLayer6Aux g false .full 2 o

/-- Evaluate `o`'s complete Layer 6 state including CR 613.7a static-ability
timestamps (CR 613.1f / 613.7 / 613.8). -/
def evalLayer6 (g : Game) (o : GameObject) : Layer6State :=
  evalLayer6Aux g true .full 2 o

/-- Evaluated static abilities of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def staticAbilities (g : Game) (o : GameObject) : Array StaticAbility :=
  (evalLayer6Aux g false .statics 2 o).staticsWithTs.map Prod.fst

/-- Whether `o` currently has hexproof and indestructible from a Saga lore-threshold
static ability (Tom Bombadil, CR 604.2 / 613.1f). -/
def loreThresholdProtection (g : Game) (o : GameObject) : Bool :=
  match g.controllerOf o with
  | none => false
  | some p =>
    (g.staticAbilities o).any fun
      | .continuous (some (.cmp .ge (.aggregate .sum (.counterCount (some .lore))
            (.inZones .battlefield (.all #[.hasSubtype (.literal s), .controlledBy .you]))) (.const n))) sc _ =>
        s == .saga && StaticAbility.isScopeSelf sc && g.loreAmongSagas p ≥ n.toNat
      | _ => false

/-- Whether `o`'s base/printed abilities still apply after Layer 6 ability
removals in CR 613.7 / 613.8 order (CR 613.1f). -/
def retainsPrintedAbilities (g : Game) (o : GameObject) : Bool :=
  (evalLayer6Aux g false .statics 2 o).retainsBase

/-- Evaluated keywords of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def currentKeywords (g : Game) (o : GameObject) : Array KeywordAbility :=
  (evalLayer6Aux g false .keywords 2 o).kw

@[inline] def effectiveKeywords (g : Game) (o : GameObject) : Array KeywordAbility :=
  g.currentKeywords o

/-- Whether `o` matches `scope` using evaluated Layer 2, Layer 4, and Layer 6
characteristics (CR 611.2b–c / 611.3 / 613.8). -/
def scopeMatches (g : Game) (scope : ObjectScope) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) : Bool :=
  let phasingOk : Bool :=
    match eid?, dur? with
    | some eid, some d => g.effectPhasingAllows o eid scope d
    | _, _ => true
  match scope with
  | .objects ids => ids.contains o.id
  | .creaturesControlledBy p =>
    phasingOk && o.isOnBattlefield && g.controlledBy o p && g.isCreature o
  | .creaturesWithout kw =>
    phasingOk && o.isOnBattlefield && g.isCreature o &&
      let curKw := g.currentKeywords o
      kw.any (fun k => !curKw.contains k)
  | .permanentsOfSubtype p s =>
    phasingOk && o.isOnBattlefield && g.controlledBy o p && g.hasSubtype o s

/-- True when `o` currently has `SimpleKeyword` `sk` in Layer 6 (CR 613.1f). -/
def hasSimpleKeyword (g : Game) (o : GameObject) (sk : SimpleKeyword) : Bool :=
  KeywordAbility.hasSimple (g.currentKeywords o) sk

/-- True when any current keyword on `o` in Layer 6 satisfies `pred` (CR 613.1f). -/
def hasKeyword (g : Game) (o : GameObject) (pred : KeywordAbility → Bool) : Bool :=
  (g.currentKeywords o).any pred

def hasHaste (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .haste

def hasShadow (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .shadow

def hasVigilance (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .vigilance

def hasFlying (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .flying

def hasFirstStrike (g : Game) (o : GameObject) : Bool :=
  let kw := g.currentKeywords o
  KeywordAbility.hasSimple kw .firstStrike || KeywordAbility.hasSimple kw .doubleStrike

def hasDoubleStrike (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .doubleStrike

def hasIslandwalk (g : Game) (o : GameObject) : Bool :=
  (g.currentKeywords o).any (· == Keyword.islandwalk)

def hasHexproof (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasHexproof (g.currentKeywords o)

def hasShroud (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .shroud

def hasFear (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .fear

def hasRebound (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .rebound

def hasDeathtouch (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .deathtouch

def hasIndestructible (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .indestructible

def hasTrample (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .trample

def hasLifelink (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .lifelink

def hasMenace (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .menace

def hasReach (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .reach

def hasDefender (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .defender

def hasDecayed (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .decayed

def hasExalted (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .exalted

def hasFlash (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .flash

def hasChangeling (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .changeling

def hasStoried (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .storied

def hasAscend (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .ascend

def hasSplitSecond (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .splitSecond

def hasConvoke (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .convoke

/-- True when summoning sickness currently prevents `o` from attacking or
paying a `{T}` cost (CR 302.6), using Layer 4 `isCreature`, authoritative
`o.status.summoningSick` maintained across Layer 2 control changes, and Layer 6 `hasHaste`. -/
def hasSummoningSickness (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.isCreature o && !g.hasHaste o && o.status.summoningSick

/-- Evaluated triggered abilities of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def triggeredAbilities (g : Game) (o : GameObject) : Array TriggeredAbility :=
  (g.evalLayer6Fast o).triggers

/-- Greatest chapter number among the Layer-6 chapter abilities currently on `o`
(CR 715.2d / 613.1f). Returns `0` when `o` has no chapter abilities (including
after Layer-6 ability removal or while face down). -/
def finalChapterNumber (g : Game) (o : GameObject) : Nat :=
  TriggeredAbility.finalChapterNumberOf (g.triggeredAbilities o)

/-- Prowess triggers of `o`, one for each instance evaluated in Layer 6
timestamp order (CR 613.1f / 613.7 / 702.108). -/
def prowessTriggers (g : Game) (o : GameObject) : Array TriggeredAbility :=
  if !o.isOnBattlefield && !o.isLkiSnapshot then #[]
  else
    let cnt := (g.evalLayer6Fast o).prowessCount
    if cnt == 0 then #[]
    else
      Array.replicate cnt (TriggeredAbility.ofPattern .youCastNoncreature
        (Instruction.pumpFixed .this 1 1))

/-- Number of Iron Fist tap abilities currently granted to `o` in Layer 6. -/
def ironFistTapGrants (g : Game) (o : GameObject) : Nat :=
  if o.isLkiSnapshot then
    (o.lkiLayer6.map (·.ironFistTapGrants)).getD 0
  else if !g.layerSummary.hasIronFist then 0
  else (g.evalLayer6Fast o).ironFistCount

/-- Printed and granted ward costs currently on `o` in Layer 6 (CR 613.1f / 702.21). -/
def wardCostsOn (g : Game) (o : GameObject) : Array CostSpec :=
  (evalLayer6Aux g false .keywords 2 o).wards

/-- Append face-down turn-face-up special actions (morph / manifest, CR 702.37e / 701.40b)
and normalize Equip target effects on Layer-6 activated abilities `l6Activated`. -/
def finishActivatedAbilities (g : Game) (o : GameObject)
    (l6Activated : Array ActivatedAbility) : Array ActivatedAbility :=
  let normalizeEquip (ab : ActivatedAbility) : ActivatedAbility :=
    if ab.effect == Effect.attachToTargetCreatureYouControl &&
        (ab.equipSubtype?.isSome || ab.isEquipWorthy) then
      { ab with effect := Effect.equipEffect ab.equipSubtype? ab.isEquipWorthy }
    else ab
  let raw :=
    if o.isLkiSnapshot || !isFaceDownMasked o then l6Activated
    else
      let faceUpAbs : Array ActivatedAbility :=
        if o.isOnBattlefield then
          let unmasked := g.unmaskedCopiableValues o
          let morphAb :=
            match unmasked.morphCost? with
            | some cost =>
              #[{ effect := { body := .permanent (.turnFaceUp .this) }
                  cost := cost }]
            | none => #[]
          -- CR 701.40b: A manifested creature card can be turned face up by paying its mana cost.
          let manifestAb :=
            if o.status.manifested && unmasked.types.contains .creature && !unmasked.manaCost.symbols.isEmpty then
              #[{ effect := { body := .permanent (.turnFaceUp .this) }
                  cost := CostSpec.ofMana unmasked.manaCost }]
            else #[]
          morphAb ++ manifestAb
        else #[]
      faceUpAbs ++ l6Activated
  if raw.any (fun ab => ab.effect == Effect.attachToTargetCreatureYouControl &&
      (ab.equipSubtype?.isSome || ab.isEquipWorthy)) then
    raw.map normalizeEquip
  else raw

/-- Activated abilities of `o` evaluated in Layer 6 (plus special-action morph
turn-face-up when `o.status.faceDown`, CR 613.1f / 702.37e). Includes CR 305.6
intrinsic basic-land mana abilities and Layer-6 granted mana abilities. -/
def activatedAbilitiesOf (g : Game) (o : GameObject) : Array ActivatedAbility :=
  g.finishActivatedAbilities o (g.evalLayer6Fast o).activated

/-- Mana types granted to `o` (`{T}: Add`) evaluated in Layer 6 (CR 605.1a / 613.1f). -/
def grantedManaAbilities (g : Game) (o : GameObject) : Array ManaType :=
  if !o.isOnBattlefield || o.isLkiSnapshot then #[] else (g.evalLayer6Fast o).manaGrants

/-- Whether `o` is a battlefield land with an active Chromatic Lantern mana grant in Layer 6. -/
def landHasLanternGrant (g : Game) (o : GameObject) : Bool :=
  if !o.isOnBattlefield || o.isLkiSnapshot || !g.isLand o then false
  else
    let isLanternStatic : StaticAbility → Bool
      | .continuous _ sc mod =>
        sc == StaticAbility.scopeLandsYouControl &&
          mod.flatten.any (fun | .grantActivated abs => abs.any (·.isManaAbility) | _ => false)
      | _ => false
    let ls := g.layerSummary
    let hasGrantedLantern :=
      ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          g.durationActive d && add.staticAbilities.any isLanternStatic
        | _ => false
    if !hasGrantedLantern && !g.hasPeerOrEmblemStaticLayer6 o isLanternStatic (some ls.hasCopy) then
      false
    else (g.evalLayer6Fast o).lanternGrant

/-- Whether `p` controls a permanent with storied in Layer 6. -/
def controlsStoried (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (fun o => g.hasStoried o)

/-- Whether `p` controls a permanent with ascend in Layer 6 (CR 702.131b). -/
def controlsAscend (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (fun o => g.hasAscend o)

/-- Whether `srcId` has (or last had on the battlefield before leaving or phasing
out, CR 106.6 / 608.2h / 702.26b / 707.2) Path of Ancestry's mana-spent
commander creature-type scry trigger. -/
def isAncestrySourceId (g : Game) (srcId : ObjectId) : Bool :=
  let fromBattlefieldLki : Bool :=
    (g.lastKnownBefore? srcId).any (fun snap =>
      snap.zone == .battlefield && snap.triggeredAbilities.any (·.isManaSpentCastScry))
  match g.findLiveSourceObject? srcId with
  | some l =>
    if l.isOnBattlefield then
      (g.triggeredAbilities l).any (·.isManaSpentCastScry)
    else
      fromBattlefieldLki
  | none =>
    fromBattlefieldLki

/-- Whether mana produced by a permanent with Path of Ancestry's
mana-spent commander creature-type scry trigger was spent to cast `spellId`,
resolving `ManaUnit.source` on the battlefield or via its pre-departure /
pre-phase-out battlefield LKI (CR 106.6 / 608.2h / 702.26b / 707.2). -/
def ancestryManaSpentOn (g : Game) (spellId : ObjectId) : Bool :=
  let preCast := g.events.extract 0 (GameEvent.castEventBound g.events spellId)
  preCast.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      (forObj == some spellId || oid? == some spellId) &&
        units.any (fun u => u.source.any g.isAncestrySourceId)
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      forObj == some spellId && units.any (fun u => u.source.any g.isAncestrySourceId)
    | _, _ => false

end Game
end Mtg.Engine
