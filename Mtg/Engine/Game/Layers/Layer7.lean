import Mtg.Engine.Game.Layers.ReplacementLoop
import Mtg.Engine.Game.Layers.Layer56

/-!
# CR 613 Layer 7a–7d Power/Toughness & Post-Layer-7 Static/Trigger Evaluators

Cycle-guarded two-pass Layer 7a–7d power/toughness evaluation (`cdaBasePT`,
`evalLayer7b`, `characteristicBasePT`, `snapshotPT`, `power`, `toughness`), full
post-Layer-7 static/trigger evaluators (`evalStatic*Full`, `evalTrigger*`), counter
replacement queries, and Aura combat restriction queries.
-/

namespace Mtg.Engine
namespace Game

/-- Mana value of other spells `p` has cast this turn. Copies that were not
cast are not recorded. -/
def otherCastManaValueThisTurn (g : Game) (p : PlayerId) : Nat :=
  (g.loggedCastManaValues p).foldl (· + ·) 0

-- Layer 7a–7d: Power and toughness evaluation (CR 613.4a–d / 613.7 / 613.8)

/-- Lands `p` currently controls after Layer 4 (CR 305.1 / 613.1d). -/
def landsYouControl (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).filter (g.isLand ·) |>.size

/-- Number of card types among cards in all graveyards (Tarmogoyf). Card
types, not cards, are counted, and supertypes are not card types (rulings
797 / 800). -/
def graveyardCardTypeCount (g : Game) : Nat :=
  let types := g.players.foldl (fun acc pl =>
    pl.graveyard.foldl (fun acc id =>
      match g.findObject? id with
      | some o =>
        if isDiscardableCard o then
          (g.types o).foldl (fun acc t =>
            if acc.contains t then acc else acc.push t) acc
        else acc
      | none => acc) acc) (#[] : Array CardType)
  types.size

/-- Componentwise sum of two power/toughness bonuses. -/
def addStats (a b : Int × Int) : Int × Int :=
  (a.1 + b.1, a.2 + b.2)

def pumpOf (g : Game) (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot || !g.layerSummary.hasPtModify then (0, 0)
  else
    g.activeEffects.foldl (fun (ap, atg) (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) d =>
        let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
        if !isUntilTurn && g.scopeMatches scope o (eid? := some eid) (dur? := some d) &&
            g.durationActive d then
          (ap + pw, atg + tg)
        else (ap, atg)
      | _ => (ap, atg)) (0, 0)

def untilTurnOfPump (g : Game) (o : GameObject) : Array (PlayerId × Int × Int) :=
  if o.isLkiSnapshot || !g.layerSummary.hasPtModify then #[]
  else
    g.activeEffects.filterMap fun (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          some (p, pw, tg)
        else none
      | _ => none

/-- Instant and sorcery cards in `p`'s graveyard (Glamdring). -/
def instantSorceryInGraveyard (g : Game) (p : PlayerId) : Nat :=
  match g.findPlayer? p with
  | none => 0
  | some pl =>
  pl.graveyard.filter (fun id =>
    match g.findObject? id with
    | some c => isDiscardableCard c && g.isInstantOrSorcery c
    | none => false) |>.size

/-- Layer 7c `+1/+1` for each artifact you control from active
`.ptCda .pumpPerArtifact` effects (Iron Man Armor, CR 613.4c). -/
def artifactCountPump (g : Game) (o : GameObject) : Int × Int :=
  if !o.isOnBattlefield || o.isLkiSnapshot || !g.layerSummary.hasPtModify then (0, 0)
  else
    let mult : Nat :=
      g.activeEffects.foldl (fun cnt (eid, s) =>
        match s with
        | .layered sc (.ptCda .pumpPerArtifact) d =>
          if g.scopeMatches sc o (eid? := some eid) (dur? := some d) && g.durationActive d then
            cnt + 1
          else cnt
        | _ => cnt) 0
    if mult == 0 then (0, 0)
    else
      let arts := (g.permanentsOf (g.you o)).filter (g.isArtifact ·) |>.size
      let bonus : Int := Int.ofNat (mult * arts)
      (bonus, bonus)

private structure Layer7bEntry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  setP : Option Int
  setT : Option Int
deriving Inhabited

private structure Layer7cDepEntry where
  idx : Nat
  ts : Nat × Nat
  src : GameObject
  srcCtrl : PlayerId
  cond? : Option Condition
  sc : ObjectFilter
  ptExprs : Array (ValueExpr × ValueExpr)
deriving Inhabited

/-- Layer-6 keyword checks beyond `currentKeywords` for live objects (ward costs
and Equip activated abilities; CR 702.6a / 702.21). -/
def liveObjectHasExtraKeyword (g : Game) (target : GameObject) (kw : KeywordTag) : Bool :=
  match kw with
  | .param .ward => !(g.wardCostsOn target).isEmpty
  | .param .equip => (g.activatedAbilitiesOf target).any (·.isEquip)
  | _ => false

/-- Cycle-guarded Layer 7a power and toughness of `o` (CR 604.3 / 613.4a). -/
private def cdaBasePTAux (g : Game)
    (snapshotRec : Array (ObjectId × (Int × Int)) → GameObject → Int × Int)
    (visited : Array (ObjectId × (Int × Int))) (o : GameObject) : Int × Int :=
  if o.status.faceDown && o.isOnBattlefield then
    if o.status.faceDownForest then (0, 0) else (2, 2)
  else
    let bc := g.baseCard o
    let baseBox0 := (bc.powerValue.getD 0, bc.toughnessValue.getD 0)
    let baseBox :=
      if o.isOnBattlefield || isFaceDownMasked o || bc.staticAbilities.isEmpty then baseBox0
      else
        bc.staticAbilities.foldl (fun (pw, tg) ab =>
          match ab with
          | .continuous (some (.not (.exists (.inZones z (.sameAs .this))))) sc mod =>
            if z == .battlefield && sc.pred == .sameAs .this && sc.zones.zones.contains o.zone.kind then
              mod.flatten.foldl (fun (p0, t0) m =>
                match m with
                | .setBasePT p? t? =>
                  (match p? with | some (.const v) => v | _ => p0,
                   match t? with | some (.const v) => v | _ => t0)
                | _ => (p0, t0)) (pw, tg)
            else (pw, tg)
          | _ => (pw, tg)) baseBox0
    if !bc.staticAbilities.any StaticAbility.isPTDefiningCDA || visited.any (·.1 == o.id) ||
        !g.retainsPrintedAbilities o then
      baseBox
    else
      let youP := g.you o
      let oTcs := g.evalLayer3 o
      let printedStatics :=
        if oTcs.isEmpty then bc.staticAbilities
        else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
      let nextVis := visited.push (o.id, baseBox)
      let ptOf := some (fun x => snapshotRec nextVis x)
      let kwOf := some g.currentKeywords
      let kwExtra := some g.liveObjectHasExtraKeyword
      printedStatics.foldl (fun (pw, tg) ab =>
        match ab with
        | .characteristicDefining (.setPT p? t?) =>
          let pw' := match p? with | some v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra) | none => pw
          let tg' := match t? with | some v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra) | none => tg
          (pw', tg')
        | _ => (pw, tg)) baseBox

/-- Cycle-guarded Layer 7b base P/T-setting evaluation on `o` (CR 613.4b / 613.7 / 613.8). -/
private def evalLayer7bAux (g : Game)
    (snapshotRec : Array (ObjectId × (Int × Int)) → GameObject → Int × Int)
    (visited : Array (ObjectId × (Int × Int)))
    (o : GameObject) (base7a : Int × Int) : Option Int × Option Int :=
  if !o.isOnBattlefield || visited.any (·.1 == o.id) then (none, none)
  else
    let ls := g.layerSummary
    let has7bEff := ls.hasPtSet
    let modSetsBasePT (mod : ContinuousModification) : Bool :=
      mod.flatten.any fun
        | .setBasePT p? t? => p?.isSome || t?.isSome
        | .copyLinkedCreatureStatsAndTypes _ => true
        | _ => false
    let isBasePtStatic : StaticAbility → Bool
      | .continuous _ _ mod => modSetsBasePT mod
      | _ => false
    let hasStaticBasePt :=
      (ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          g.durationActive d &&
            add.staticAbilities.any (staticDirectlyOrTransitivelyMatches isBasePtStatic 3)
        | _ => false) ||
      g.hasPeerOrEmblemStaticLayer6 o isBasePtStatic (some ls.hasCopy)
    let hasCdaGrantEff :=
      (ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          g.durationActive d &&
            add.staticAbilities.any (staticDirectlyOrTransitivelyMatches StaticAbility.isPTDefiningCDA 3)
        | _ => false) ||
      g.hasPeerOrEmblemStaticLayer6 o StaticAbility.isPTDefiningCDA (some ls.hasCopy)
    if !has7bEff && !hasStaticBasePt && !hasCdaGrantEff then (none, none)
    else
      let (bc, baseTs) := g.baseCardWithTs o
      let youP := g.you o
      let handP : Int :=
        match g.findPlayer? youP with
        | some pl => Int.ofNat (pl.hand.filter (fun id => (g.findObject? id).any isDiscardableCard)).size
        | none => 0
      let l6 := g.evalLayer6 o
      let hasPrintedPtCda :=
        l6.retainsBase && bc.staticAbilities.any StaticAbility.isPTDefiningCDA
      let nextVis := visited.push (o.id, base7a)
      let ptOf := some (fun x => snapshotRec nextVis x)
      let kwOf := some g.currentKeywords
      let kwExtra := some g.liveObjectHasExtraKeyword
      let applyStep (cur : Option Int × Option Int) (e : Layer7bEntry) : Option Int × Option Int :=
        (e.setP.orElse (fun _ => cur.1), e.setT.orElse (fun _ => cur.2))
      Id.run do
        let mut raw : Array Layer7bEntry := #[]
        -- 1. Attached Auras/Equipment, peer battlefield permanents, and command-zone emblems
        -- setting base P/T at CR 613.7a / 613.7e timestamp (CR 114.4 / 613.4b).
        if hasStaticBasePt then
          let l4AppliedPeers : Array (ObjectId × StaticAbility) :=
            if g.battlefieldAndEmblems.any (fun src =>
                src.id != o.id && !src.status.faceDown &&
                  (g.baseCard src).staticAbilities.any (fun ab =>
                    staticAbilityStartsBeforeLayer6 ab && isBasePtStatic ab)) then
              g.evalLayer4AppliedPeerStatics o (some ls)
            else #[]
          for src in g.battlefieldAndEmblems do
            if src.id != o.id then
              let isEmblem := src.zone == .command
              let embUsesEval :=
                isEmblem && src.printed.staticAbilities.any (staticTransitivelyGrants isBasePtStatic 3)
              let srcHasCr613_6BasePt :=
                !isEmblem && src.isOnBattlefield && !isFaceDownMasked src &&
                  (g.baseCard src).staticAbilities.any (fun ab =>
                    staticAbilityStartsBeforeLayer6 ab && isBasePtStatic ab)
              let srcHasBasePt :=
                if isEmblem && !embUsesEval then src.printed.staticAbilities.any isBasePtStatic
                else (g.staticAbilities src).any isBasePtStatic || srcHasCr613_6BasePt
              if srcHasBasePt then
                let srcStaticsWithTs : Array (StaticAbility × (Nat × Nat)) :=
                  if isEmblem && !embUsesEval then
                    let embTs := g.objectEntryTimestamp src
                    src.printed.staticAbilities.map (·, embTs)
                  else
                    let l6s := g.evalLayer6 src
                    if l6s.retainsBase then l6s.staticsWithTs
                    else l6s.staticsWithTs ++ g.cr613_6ContinuationStaticsWithTs ls.hasBasicLandSet ls src
                let srcCtrl := g.controllerOf src |>.getD src.owner
                let attAttachTs? :=
                  if src.isOnBattlefield && src.attachedTo == some o.id then
                    some (g.attachmentTimestamp src o.id)
                  else none
                for (ab, abTs) in srcStaticsWithTs do
                  match ab with
                  | .continuous cond? sc mod =>
                    let scopeOk :=
                      l4AppliedPeers.contains (src.id, ab) ||
                        g.matchesStaticScopeL5 src srcCtrl o sc ptOf kwOf (hasKwExtra? := kwExtra)
                          (hasNoAbilities? := some Game.objectHasNoAbilities)
                          (hasManaAbility? := some Game.objectHasManaAbility)
                    if modSetsBasePT mod && scopeOk &&
                        cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                          (hasNoAbilities? := some Game.objectHasNoAbilities)
                          (hasManaAbility? := some Game.objectHasManaAbility)) then
                      let entryTs :=
                        match attAttachTs? with
                        | some ats => if StaticAbility.isAttachedHostScope sc then maxTs ats abTs else abTs
                        | none => abTs
                      for m in mod.flatten do
                        match m with
                        | .setBasePT p? t? =>
                          if p?.isSome || t?.isSome then
                            raw := raw.push {
                              idx := raw.size
                              ts := entryTs
                              scope := .objects #[o.id]
                              setP := p?.map (fun v => g.evalStaticValL5 src srcCtrl v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                                (hasNoAbilities? := some Game.objectHasNoAbilities)
                                (hasManaAbility? := some Game.objectHasManaAbility)
                                (candidateView? := some (.live o)))
                              setT := t?.map (fun v => g.evalStaticValL5 src srcCtrl v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                                (hasNoAbilities? := some Game.objectHasNoAbilities)
                                (hasManaAbility? := some Game.objectHasManaAbility)
                                (candidateView? := some (.live o)))
                            }
                        | .copyLinkedCreatureStatsAndTypes _ =>
                          let lastEx? : Option GameObject :=
                            (g.allLinkedExilesOf src.id).findSomeRev? fun eid =>
                              match g.findObject? eid with
                              | some eo =>
                                if eo.zone == .exile &&
                                    (g.evalLayer4NonBattlefield eo).types.contains .creature then
                                  some eo
                                else none
                              | none => none
                          if let some exCard := lastEx? then
                            let (pw, tg) := g.cdaBasePTAux snapshotRec nextVis exCard
                            raw := raw.push {
                              idx := raw.size
                              ts := entryTs
                              scope := .objects #[o.id]
                              setP := some pw
                              setT := some tg
                            }
                        | _ => pure ()
                  | _ => pure ()
        -- 2. Non-base Layer 6 granted P/T CDAs and self/global base-P/T continuous abilities on `o`
        -- (e.g. CR 722.2 Station, and CR 613.6 self-animating permanents like Gideon Blackblade whose
        -- Layer 4 + 7b ability continues into Layer 7b even after losing abilities in Layer 6).
        let mut skippedPrintedCda : Nat := 0
        let printedCdaCount := if hasPrintedPtCda then (bc.staticAbilities.filter StaticAbility.isPTDefiningCDA).size else 0
        let selfStaticsWithTs :=
          if l6.retainsBase then l6.staticsWithTs
          else l6.staticsWithTs ++ g.cr613_6ContinuationStaticsWithTs ls.hasBasicLandSet ls o
        for (ab, abTs) in selfStaticsWithTs do
          match ab with
          | .characteristicDefining (.setPT p? t?) =>
            if hasPrintedPtCda && skippedPrintedCda < printedCdaCount && abTs == baseTs then
              skippedPrintedCda := skippedPrintedCda + 1
            else
              raw := raw.push {
                idx := raw.size
                ts := abTs
                scope := .objects #[o.id]
                setP := p?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                  (hasNoAbilities? := some Game.objectHasNoAbilities)
                  (hasManaAbility? := some Game.objectHasManaAbility))
                setT := t?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                  (hasNoAbilities? := some Game.objectHasNoAbilities)
                  (hasManaAbility? := some Game.objectHasManaAbility))
              }
          | .continuous cond? sc mod =>
            if hasStaticBasePt && modSetsBasePT mod &&
                g.matchesStaticScopeL5 o youP o sc ptOf kwOf (hasKwExtra? := kwExtra)
                  (hasNoAbilities? := some Game.objectHasNoAbilities)
                  (hasManaAbility? := some Game.objectHasManaAbility) &&
                cond?.all (fun c => g.evalStaticCondL5 o youP c (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                  (hasNoAbilities? := some Game.objectHasNoAbilities)
                  (hasManaAbility? := some Game.objectHasManaAbility)) then
              for m in mod.flatten do
                match m with
                | .setBasePT p? t? =>
                  if p?.isSome || t?.isSome then
                    raw := raw.push {
                      idx := raw.size
                      ts := abTs
                      scope := .objects #[o.id]
                      setP := p?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                        (hasNoAbilities? := some Game.objectHasNoAbilities)
                        (hasManaAbility? := some Game.objectHasManaAbility))
                      setT := t?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                        (hasNoAbilities? := some Game.objectHasNoAbilities)
                        (hasManaAbility? := some Game.objectHasManaAbility))
                    }
                | .copyLinkedCreatureStatsAndTypes _ =>
                  let lastEx? : Option GameObject :=
                    (g.allLinkedExilesOf o.id).findSomeRev? fun eid =>
                      match g.findObject? eid with
                      | some eo =>
                        if eo.zone == .exile &&
                            (g.evalLayer4NonBattlefield eo).types.contains .creature then
                          some eo
                        else none
                      | none => none
                  if let some exCard := lastEx? then
                    let (pw, tg) := g.cdaBasePTAux snapshotRec nextVis exCard
                    raw := raw.push {
                      idx := raw.size
                      ts := abTs
                      scope := .objects #[o.id]
                      setP := some pw
                      setT := some tg
                    }
                | _ => pure ()
          | _ => pure ()
        -- 3. Active `.ptSet` and `.ptCda .cardsInHandPower` effects.
        if has7bEff then
          for h : pos in [0:g.activeEffects.size] do
            let (eid, s) := g.activeEffects[pos]'h.upper
            match s with
            | .layered sc (.ptSet pw tg) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d then
                raw := raw.push {
                  idx := raw.size
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  setP := some pw
                  setT := some tg
                }
            | .layered sc (.powerSet pw) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d then
                raw := raw.push {
                  idx := raw.size
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  setP := some pw
                  setT := none
                }
            | .layered sc (.toughnessSet tg) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d then
                raw := raw.push {
                  idx := raw.size
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  setP := none
                  setT := some tg
                }
            | .layered sc (.ptCda .cardsInHandPower) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d then
                raw := raw.push {
                  idx := raw.size
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  setP := some handP
                  setT := none
                }
            | _ => pure ()
        if raw.isEmpty then return (none, none)
        let sorted :=
          if raw.size < 2 then raw
          else raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
        let mut rem := sorted
        let mut cur : Option Int × Option Int := (none, none)
        for _ in [0:sorted.size] do
          let applicable := rem.filter (fun e => g.scopeMatches e.scope o)
          if hne : 0 < applicable.size then
            let chosen := applicable[0]'hne
            cur := applyStep cur chosen
            rem := rem.filter (fun e => e.idx != chosen.idx)
          else break
        return cur

/-- Cycle-guarded characteristic P/T after Layers 7a and 7b (CR 613.4a–b). -/
private def characteristicBasePTAux (g : Game)
    (snapshotRec : Array (ObjectId × (Int × Int)) → GameObject → Int × Int)
    (visited : Array (ObjectId × (Int × Int))) (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
  else
    let (cdaP, cdaT) := g.cdaBasePTAux snapshotRec visited o
    let (setP, setT) := g.evalLayer7bAux snapshotRec visited o (cdaP, cdaT)
    (setP.getD cdaP, setT.getD cdaT)

/-- Cycle-guarded Layer 7c continuous P/T bonus on `o` (CR 114.4 / 604.2 / 613.4c / 613.7 / 613.8).
Applies non-P/T-dependent static pumps before P/T-dependent static pumps so that any
static ability reading `o`'s power/toughness sees `baseBeforeStatics` (Layers 7a–7b,
P/T counters, active pumps) plus all independent static pumps before
resolving P/T-dependent statics in CR 613.8 dependency and CR 613.7 timestamp order. -/
private def staticContinuousPTBonusAux (g : Game)
    (snapshotRec : Array (ObjectId × (Int × Int)) → GameObject → Int × Int)
    (visited : Array (ObjectId × (Int × Int))) (o : GameObject)
    (baseBeforeStatics : Int × Int) : Int × Int :=
  if (o.zone == .battlefield && o.status.phasedOut) || visited.any (·.1 == o.id) then (0, 0)
  else
    let onBf := o.isOnBattlefield
    let kwOf := some g.currentKeywords
    let kwExtra := some g.liveObjectHasExtraKeyword
    let noAb := some Game.objectHasNoAbilities
    let hasMana := some Game.objectHasManaAbility
    let ls := g.layerSummary
    let untilTurn :=
      if !onBf || !ls.hasPtModify then (0, 0)
      else
        g.activeEffects.foldl (fun acc (eid, s) =>
          match s with
          | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
              addStats acc (pw, tg)
            else acc
          | _ => acc) (0, 0)
    let honeBonus : Int :=
      if onBf && g.anyBattlefield (fun src => src.attachedTo == some o.id && src.status.hone > 0) then
        g.battlefield.foldl (fun acc src =>
          if src.attachedTo == some o.id && src.status.hone > 0 then
            acc + (src.status.hone : Int)
          else acc) 0
      else 0
    Id.run do
      let mut indepBonus := if honeBonus == 0 then untilTurn else addStats untilTurn (honeBonus, 0)
      let mut depEntries : Array Layer7cDepEntry := #[]
      for src in g.boardStaticsCandidates staticHasModifyPT ls do
        let isEmblem := src.zone == .command
        let embUsesEval :=
          isEmblem && src.printed.staticAbilities.any (staticTransitivelyGrants (fun _ => true) 3)
        let sas : Array StaticAbility :=
          if isEmblem && !embUsesEval then src.printed.staticAbilities
          else
            let curSas := g.staticAbilities src
            if !isEmblem && src.isOnBattlefield && !isFaceDownMasked src &&
                (ls.hasCopy || src.printed.staticAbilities.any staticAbilityStartsBeforeLayer6) then
              let l6s := g.evalLayer6 src
              if l6s.retainsBase then curSas
              else curSas ++ (g.cr613_6ContinuationStaticsWithTs ls.hasBasicLandSet ls src).map Prod.fst
            else curSas
        if !sas.isEmpty then
          let srcCtrl := g.controllerOf src |>.getD src.owner
          let hasReadsPT :=
            !isEmblem && sas.any fun
              | .continuous cond? sc mod =>
                sc.zones.zones.contains o.zone.kind &&
                  let ptExprs := mod.flatten.filterMap fun
                    | .modifyPT pExpr tExpr => some (pExpr, tExpr)
                    | _ => none
                  !ptExprs.isEmpty &&
                    (objFilterReadsPT sc || cond?.any condReadsPT ||
                      ptExprs.any (fun (p, t) => valExprReadsPT p || valExprReadsPT t))
              | _ => false
          let sasWithTs : Array (StaticAbility × (Nat × Nat)) :=
            if isEmblem then
              let embTs := g.objectEntryTimestamp src
              sas.map (·, embTs)
            else if hasReadsPT then
              let l6s := g.evalLayer6 src
              if l6s.retainsBase then l6s.staticsWithTs
              else l6s.staticsWithTs ++ g.cr613_6ContinuationStaticsWithTs ls.hasBasicLandSet ls src
            else
              sas.map (·, (0, 0))
          for (ab, abTs) in sasWithTs do
            match ab with
            | .continuous cond? sc mod =>
              if sc.zones.zones.contains o.zone.kind then
                let ptExprs : Array (ValueExpr × ValueExpr) := mod.flatten.filterMap fun
                  | .modifyPT pExpr tExpr => some (pExpr, tExpr)
                  | _ => none
                if !ptExprs.isEmpty then
                  let readsPT :=
                    objFilterReadsPT sc || cond?.any condReadsPT ||
                      ptExprs.any (fun (p, t) => valExprReadsPT p || valExprReadsPT t)
                  if !readsPT then
                    if g.matchesStaticScopeL5 src srcCtrl o sc none kwOf (hasKwExtra? := kwExtra)
                          (hasNoAbilities? := noAb) (hasManaAbility? := hasMana) &&
                        cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none kwOf
                          (hasKwExtra? := kwExtra) (hasNoAbilities? := noAb) (hasManaAbility? := hasMana)) then
                      for (pExpr, tExpr) in ptExprs do
                        indepBonus := addStats indepBonus
                          (g.evalStaticValL5 src srcCtrl pExpr (fun _ => true) none kwOf (hasKwExtra? := kwExtra)
                            (hasNoAbilities? := noAb) (hasManaAbility? := hasMana) (candidateView? := some (.live o)),
                           g.evalStaticValL5 src srcCtrl tExpr (fun _ => true) none kwOf (hasKwExtra? := kwExtra)
                            (hasNoAbilities? := noAb) (hasManaAbility? := hasMana) (candidateView? := some (.live o)))
                  else
                    let ts : Nat × Nat :=
                      if onBf && !isEmblem && src.attachedTo == some o.id then
                        maxTs (g.attachmentTimestamp src o.id) abTs
                      else abTs
                    depEntries := depEntries.push {
                    idx := depEntries.size
                    ts := ts
                    src := src
                    srcCtrl := srcCtrl
                    cond? := cond?
                    sc := sc
                    ptExprs := ptExprs
                  }
            | _ => pure ()
      if depEntries.isEmpty then
        return indepBonus
      let evalEntry (pt : Int × Int) (e : Layer7cDepEntry) : Int × Int :=
        let vis := visited.push (o.id, pt)
        let ptOf := some (fun x => snapshotRec vis x)
        if g.matchesStaticScopeL5 e.src e.srcCtrl o e.sc ptOf kwOf (hasKwExtra? := kwExtra)
              (hasNoAbilities? := noAb) (hasManaAbility? := hasMana) &&
            e.cond?.all (fun c => g.evalStaticCondL5 e.src e.srcCtrl c (fun _ => true) ptOf kwOf
              (hasKwExtra? := kwExtra) (hasNoAbilities? := noAb) (hasManaAbility? := hasMana)) then
          e.ptExprs.foldl (fun a (pExpr, tExpr) =>
            addStats a
              (g.evalStaticValL5 e.src e.srcCtrl pExpr (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                (hasNoAbilities? := noAb) (hasManaAbility? := hasMana) (candidateView? := some (.live o)),
               g.evalStaticValL5 e.src e.srcCtrl tExpr (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)
                (hasNoAbilities? := noAb) (hasManaAbility? := hasMana) (candidateView? := some (.live o)))) (0, 0)
        else (0, 0)
      let mut curBonus := indepBonus
      let mut curPT := addStats baseBeforeStatics indepBonus
      if h1 : depEntries.size == 1 then
        have h0 : 0 < depEntries.size := by simp only [beq_iff_eq] at h1; omega
        let delta := evalEntry curPT (depEntries[0]'h0)
        return addStats curBonus delta
      let sorted := depEntries.qsort fun a b =>
        if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
        else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
        else a.idx < b.idx
      let mut rem := sorted
      for _ in [0:sorted.size] do
        if hne : 0 < rem.size then
          let dependsOn (a b : Layer7cDepEntry) : Bool :=
            a.idx != b.idx &&
              evalEntry curPT a != evalEntry (addStats curPT (evalEntry curPT b)) a
          let chosen :=
            (rem.find? (fun a => !rem.any (fun b => dependsOn a b))).getD (rem[0]'hne)
          let delta := evalEntry curPT chosen
          curPT := addStats curPT delta
          curBonus := addStats curBonus delta
          rem := rem.filter (fun e => e.idx != chosen.idx)
        else break
      return curBonus

/-- Fueled, cycle-guarded full Layer 7a–7d P/T snapshot of `o` (CR 613.4).
When `o.id` is already in `visited`, returns `o`'s accumulated P/T from layers and
effects that do not depend on the static ability currently being evaluated. -/
private def snapshotPTAux (g : Game) :
    Nat → Array (ObjectId × (Int × Int)) → GameObject → Int × Int
  | 0, visited, o =>
    if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
    else
      match visited.find? (·.1 == o.id) with
      | some (_, curPT) => curPT
      | none =>
        let bc := g.baseCard o
        (bc.powerValue.getD 0, bc.toughnessValue.getD 0)
  | fuel' + 1, visited, o =>
    if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
    else
      match visited.find? (·.1 == o.id) with
      | some (_, curPT) => curPT
      | none =>
        let recFn := g.snapshotPTAux fuel'
        let n : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
        let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
        let s0 := addStats (g.characteristicBasePTAux recFn visited o) (g.pumpOf o)
        let s1 := addStats (addStats s0 (n, n - m01)) (g.artifactCountPump o)
        let (pw, tg) := addStats s1 (g.staticContinuousPTBonusAux recFn visited o s1)
        let switchCnt : Nat :=
          if !g.layerSummary.hasPtSwitch then 0
          else
            g.activeEffects.foldl (fun cnt (eid, s) =>
              match s with
              | .layered scope .ptSwitch d =>
                if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
                  cnt + 1
                else cnt
              | _ => cnt) 0
        if switchCnt % 2 == 1 then (tg, pw) else (pw, tg)

/-- Layer 7a power and toughness of `o` from Layer 1 base characteristics and
printed CR 604.3 / 613.4a characteristic-defining abilities. Layer-6-granted
P/T CDAs apply in Layer 7b at their grant timestamp (`evalLayer7b`). -/
def cdaBasePT (g : Game) (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
  else g.cdaBasePTAux (g.snapshotPTAux (g.objects.size + 1)) #[] o

/-- Layer 7b base P/T-setting evaluation on `o` across `.ptSet` effects,
attached Auras/Equipment setting base P/T (`.setBasePT`, e.g. Puppet Crafting),
and Layer-6-granted P/T CDAs (`.characteristicDefining (.setPT ..)` and
`.ptCda .cardsInHandPower`) in CR 613.7 timestamp and CR 613.8 dependency
order (CR 613.4b). -/
def evalLayer7b (g : Game) (o : GameObject) : Option Int × Option Int :=
  if o.isLkiSnapshot then (none, none)
  else
    let recFn := g.snapshotPTAux (g.objects.size + 1)
    g.evalLayer7bAux recFn #[] o (g.cdaBasePTAux recFn #[] o)

def setBasePT (g : Game) (o : GameObject) : Option (Int × Int) :=
  if o.isLkiSnapshot then none
  else
    let (bp, bt) := g.evalLayer7b o
    if bp.isNone && bt.isNone then none
    else
      let (cdaP, cdaT) := g.cdaBasePT o
      some (bp.getD cdaP, bt.getD cdaT)

def setBasePower (g : Game) (o : GameObject) : Option Int :=
  if o.isLkiSnapshot then none
  else (g.evalLayer7b o).1

/-- Characteristic power and toughness after Layer 7a CDAs and Layer 7b
base-setting effects, before Layer 7c pumps/counters/bonuses and Layer 7d
switches (CR 613.4a–b). -/
def characteristicBasePT (g : Game) (o : GameObject) : Int × Int :=
  g.characteristicBasePTAux (g.snapshotPTAux (g.objects.size + 1)) #[] o

/-- Characteristic power before pumps, counters, and attached bonuses. -/
def characteristicBasePower (g : Game) (o : GameObject) : Int :=
  (g.characteristicBasePT o).1

/-- Characteristic toughness before pumps, counters, and attached bonuses. -/
def characteristicBaseToughness (g : Game) (o : GameObject) : Int :=
  (g.characteristicBasePT o).2

def snapshotPT (g : Game) (o : GameObject) : Int × Int :=
  g.snapshotPTAux (g.objects.size + 1) #[] o

/-- Power of `o` as last known information (CR 113.7a / 208.2). -/
def snapshotPower (g : Game) (o : GameObject) : Int :=
  (g.snapshotPT o).1

/-- Toughness of `o` as last known information (CR 113.7a / 208.2). -/
def snapshotToughness (g : Game) (o : GameObject) : Int :=
  (g.snapshotPT o).2

/-! ### Full Post-Layer-7 Static Expression Evaluators (CR 604 / 613 / 614) -/

def matchStaticPlayerFilterFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (ok : GameObject → Bool := fun _ => true) : Bool :=
  g.matchStaticPlayerFilterL5 src srcCtrl pf p ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword) none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)

def evalStaticPredFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool := fun _ => true) : Bool :=
  g.evalStaticPredL5 src srcCtrl target pred ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword) none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)

private def triggerEvalEnv (src : GameObject) (srcCtrl : PlayerId)
    (triggerSubject? : Option GameObject) (mc : TriggerMatchCtx) : EvalEnv :=
  let slots :=
    if !mc.targetSlots.isEmpty then mc.targetSlots
    else mc.targets.map fun t => #[t]
  { controller := srcCtrl
    sourceId := if src.id == noSourceSentinelId then none else some src.id
    triggerSubjectId := triggerSubject?.map (·.id)
    targetSlots := slots
    stepEnv := mc.stepEnv }

private def triggerOps (src : GameObject)
    (ok : GameObject → Bool := fun _ => true)
    (triggerSubject? : Option GameObject := none) : EvalExpr.CharacteristicOps :=
  { colorOf := fun st o => st.colors o
    ptOf? := some (fun st o => st.snapshotPT o)
    kwOf? := some (fun st o => st.currentKeywords o)
    hasKwExtra? := some (fun st o kw => st.liveObjectHasExtraKeyword o kw)
    hasNoAbilities? := some Game.objectHasNoAbilities
    hasManaAbility? := some Game.objectHasManaAbility
    ok := ok
    sourceObj? := some src
    triggerSubjectObj? := triggerSubject?
    lazyChosenX := true
    allRandomPlayers := true }

def evalStaticObjsFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (ok : GameObject → Bool := fun _ => true)
    (matchCtx? : Option TriggerMatchCtx := none) : Array GameObject :=
  match matchCtx? with
  | none =>
    g.evalStaticObjsL5 src srcCtrl expr ok (some g.snapshotPT) (some g.currentKeywords)
      none (some g.liveObjectHasExtraKeyword) none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)
  | some mc =>
    (EvalExpr.evalObjectsWith (triggerOps src ok) g (triggerEvalEnv src srcCtrl none mc) expr).map fun
      | .live o => o
      | .lki eo => lkiEventObjectAsGameObject eo

def evalStaticValFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (ok : GameObject → Bool := fun _ => true) : Int :=
  g.evalStaticValL5 src srcCtrl v ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword) none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)

def evalStaticCondFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (ok : GameObject → Bool := fun _ => true) : Bool :=
  g.evalStaticCondL5 src srcCtrl c ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword) none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)

def matchesStaticScopeFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter) : Bool :=
  g.matchesStaticScopeL5 src srcCtrl target sc (some g.snapshotPT) (some g.currentKeywords)
    (some g.liveObjectHasExtraKeyword) (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)

/-- Evaluate a trigger `PlayerFilter` against player `p` using full Layer 1–7 state. -/
def matchTriggerPlayerFilter (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  match matchCtx? with
  | none =>
    g.matchStaticPlayerFilterL5 src srcCtrl pf p (fun _ => true)
      (some g.snapshotPT) (some g.currentKeywords) triggerSubject? (some g.liveObjectHasExtraKeyword)
      none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)
  | some mc =>
    EvalExpr.matchesPlayerFilterWith (triggerOps src (fun _ => true) triggerSubject?) g
      (triggerEvalEnv src srcCtrl triggerSubject? mc) pf p

/-- Evaluate a trigger `PlayerExpr` using full Layer 1–7 state. -/
def evalTriggerPlayerExpr (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pe : PlayerExpr) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) : Array PlayerId :=
  match matchCtx? with
  | none =>
    g.evalStaticPlayerExprL5 src srcCtrl pe (fun _ => true)
      (some g.snapshotPT) (some g.currentKeywords) triggerSubject? (some g.liveObjectHasExtraKeyword)
      none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)
  | some mc =>
    EvalExpr.evalPlayerWith (triggerOps src (fun _ => true) triggerSubject?) g
      (triggerEvalEnv src srcCtrl triggerSubject? mc) pe

/-- Resolve an `ObjectRef` in trigger matching context (CR 603.2 / 603.7). -/
def evalTriggerRefIds (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ref : ObjectRef) (matchCtx? : Option TriggerMatchCtx := none) : Array ObjectId :=
  match matchCtx? with
  | none => #[]
  | some mc =>
    EvalExpr.resolveRefIdsWith (triggerOps src (fun _ => true) none) g
      (triggerEvalEnv src srcCtrl none mc) ref

/-- Evaluate a trigger `ObjectPred` against `target` using full Layer 1–7 state. -/
def evalTriggerPred (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred)
    (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  match matchCtx? with
  | none =>
    g.evalStaticPredL5 src srcCtrl target pred (fun _ => true)
      (some g.snapshotPT) (some g.currentKeywords) triggerSubject? (some g.liveObjectHasExtraKeyword)
      none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)
  | some mc =>
    EvalExpr.evalObjectPredWith (triggerOps src (fun _ => true) triggerSubject?) g
      (triggerEvalEnv src srcCtrl triggerSubject? mc) (.live target) pred

/-- Evaluate a trigger `Condition` (CR 603.2 / 603.4), resolving `.this` to `source`
(live on battlefield or LKI when departed) and `.triggerSubject` to `cause`. -/
def evalTriggerCond (g : Game) (controller : PlayerId) (source : Option GameObject)
    (cause : Option GameObject) (cond : Condition)
    (matchCtx? : Option TriggerMatchCtx := none)
    (causeController : Option PlayerId := none) : Bool :=
  match cond with
  | .exists .this =>
    match source with
    | some o => !o.isLkiSnapshot && (g.findObject? o.id).any (·.isOnBattlefield)
    | none => false
  | _ =>
  let srcObj : GameObject :=
    match source with
    | some o =>
      if o.isLkiSnapshot then o
      else
        match g.findLiveSourceObject? o.id with
        | some cur => cur
        | none =>
          ((g.lastKnownBefore? o.id).map (fun eo =>
            lkiEventObjectAsGameObject eo
              (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? o.id))).getD o
    | none =>
      { printed := { name := "", types := #[] }, id := noSourceSentinelId, owner := controller,
        controller := some controller, zone := .command }
  match matchCtx? with
  | none =>
    match causeController with
    | some actor =>
      let env : EvalEnv := {
        controller := controller
        sourceId := if srcObj.id == noSourceSentinelId then none else some srcObj.id
        triggerSubjectId := cause.map (·.id)
        triggerPlayers := #[(.actor, actor)]
      }
      EvalExpr.evalConditionWith (triggerOps srcObj (fun _ => true) cause) g env cond
    | none =>
      g.evalStaticCondL5 srcObj controller cond (fun _ => true)
        (some g.snapshotPT) (some g.currentKeywords) cause (some g.liveObjectHasExtraKeyword)
        none (some Game.objectHasNoAbilities) (some Game.objectHasManaAbility)
  | some mc =>
    let baseEnv := triggerEvalEnv srcObj controller cause mc
    let env :=
      match causeController with
      | some actor => { baseEnv with triggerPlayers := baseEnv.triggerPlayers.push (.actor, actor) }
      | none => baseEnv
    EvalExpr.evalConditionWith (triggerOps srcObj (fun _ => true) cause) g env cond

private def objPredMentionsTriggerSpellTarget : Nat → ObjectPred → Bool
  | 0, _ => false
  | n + 1, p =>
    match p with
    | .couldBeTargetedByTriggerSpell _ => true
    | .all inner | .any inner => inner.toList.any (objPredMentionsTriggerSpellTarget n)
    | .not inner => objPredMentionsTriggerSpellTarget n inner
    | _ => false

private def objExprMentionsTriggerSpellTarget : Nat → ObjectExpr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .inZones _ p => objPredMentionsTriggerSpellTarget n p
    | .filter inner p =>
      objExprMentionsTriggerSpellTarget n inner || objPredMentionsTriggerSpellTarget n p
    | .union inner => inner.toList.any (objExprMentionsTriggerSpellTarget n)
    | .diff a b =>
      objExprMentionsTriggerSpellTarget n a || objExprMentionsTriggerSpellTarget n b
    | .extremum _ _ inner => objExprMentionsTriggerSpellTarget n inner
    | _ => false

private def condMentionsTriggerSpellTargetGo : Nat → Condition → Bool
  | 0, _ => false
  | n + 1, c =>
    match c with
    | .all inner | .any inner => inner.toList.any (condMentionsTriggerSpellTargetGo n)
    | .not inner => condMentionsTriggerSpellTargetGo n inner
    | .exists objs | .allShare objs _ | .sameColorSet objs
    | .sameCardTypeSet objs | .matchesUncrossedDigit objs =>
      objExprMentionsTriggerSpellTarget n objs
    | .forAll objs p =>
      objExprMentionsTriggerSpellTarget n objs || objPredMentionsTriggerSpellTarget n p
    | _ => false

/-- Whether `cond` mentions `ObjectPred.couldBeTargetedByTriggerSpell` anywhere in its
condition / object-expression / object-predicate tree. Pure structural `Nat` recursion
so kernel evaluation reduces concrete conditions by `rfl`. -/
def condMentionsTriggerSpellTarget (cond : Condition) : Bool :=
  condMentionsTriggerSpellTargetGo 16 cond

/-- Variant of `evalTriggerCond` parameterized by a post-targeting callback
(`Game.spellCouldTargetPerm` from `SpellTargets.lean`) so CR 603.4 intervening-`"if"`
and `"when"` checks involving `.couldBeTargetedByTriggerSpell` delegate directly to
`Game.targetSpecOf` / `Game.legalTargetsForSlot` / `Game.validTargetArrayForEntry`.
For all other conditions, delegates identically to `Game.evalTriggerCond`. -/
def evalTriggerCondWithTargeting (g : Game) (controller : PlayerId) (source : Option GameObject)
    (cause : Option GameObject) (cond : Condition)
    (spellCouldTargetPerm? : Option (Game → EvalEnv → ObjectView → GameObject → Bool → Bool))
    (matchCtx? : Option TriggerMatchCtx := none)
    (causeController : Option PlayerId := none) : Bool :=
  if !condMentionsTriggerSpellTarget cond then
    g.evalTriggerCond controller source cause cond (matchCtx? := matchCtx?) (causeController := causeController)
  else
  match cond with
  | .exists .this =>
    match source with
    | some o => !o.isLkiSnapshot && (g.findObject? o.id).any (·.isOnBattlefield)
    | none => false
  | _ =>
  let srcObj : GameObject :=
    match source with
    | some o =>
      if o.isLkiSnapshot then o
      else
        match g.findLiveSourceObject? o.id with
        | some cur => cur
        | none =>
          ((g.lastKnownBefore? o.id).map (fun eo =>
            lkiEventObjectAsGameObject eo
              (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? o.id))).getD o
    | none =>
      { printed := { name := "", types := #[] }, id := noSourceSentinelId, owner := controller,
        controller := some controller, zone := .command }
  let ops : EvalExpr.CharacteristicOps :=
    { triggerOps srcObj (fun _ => true) cause with spellCouldTargetPerm? := spellCouldTargetPerm? }
  let env : EvalEnv :=
    match matchCtx? with
    | some mc =>
      let baseEnv := triggerEvalEnv srcObj controller cause mc
      match causeController with
      | some actor => { baseEnv with triggerPlayers := baseEnv.triggerPlayers.push (.actor, actor) }
      | none => baseEnv
    | none =>
      { controller := controller
        sourceId := if srcObj.id == noSourceSentinelId then none else some srcObj.id
        triggerSubjectId := cause.map (·.id)
        triggerSubjectSnapshot := cause.bind (fun c => g.lastKnownBefore? c.id)
        triggerPlayers := match causeController with | some actor => #[(.actor, actor)] | none => #[] }
  EvalExpr.evalConditionWith ops g env cond

theorem evalTriggerCondWithTargeting_eq_of_not_mentions (g : Game) (controller : PlayerId)
    (source : Option GameObject) (cause : Option GameObject) (cond : Condition)
    (cb? : Option (Game → EvalEnv → ObjectView → GameObject → Bool → Bool))
    (matchCtx? : Option TriggerMatchCtx := none) (causeController : Option PlayerId := none)
    (h : condMentionsTriggerSpellTarget cond = false) :
    g.evalTriggerCondWithTargeting controller source cause cond cb? matchCtx? causeController =
      g.evalTriggerCond controller source cause cond matchCtx? causeController := by
  unfold evalTriggerCondWithTargeting
  rw [h]
  rfl

/-- Generic mana each creature must pay to attack `defender` (flat taxes such as Dáin / Ghostly Prison, CR 508.1d / 508.1h). -/
def attackTaxPerCreature (g : Game) (defender : PlayerId) : Nat :=
  (g.permanentsOf defender).foldl (fun acc src =>
    (g.staticAbilities src).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src defender c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.attackTax _ df cost _ false dyn?) =>
              if g.matchStaticPlayerFilterFull src defender df defender then
                let amt := match dyn? with
                  | some vExpr => (g.evalStaticValFull src defender vExpr).toNat
                  | none => cost.manaCost.manaValue
                a + amt
              else a
            | _ => a) acc
        else acc
      | _ => acc) acc) 0

/-- Generic mana `attacker` must pay to attack `defender` (or a planeswalker `defender` controls
when `isPlaneswalker := true`), including per-counter taxes such as Nils, Discipline Enforcer
and planeswalker-specific attack taxes (CR 508.1d / 508.1h). -/
def attackTaxForCreature (g : Game) (attacker : GameObject) (defender : PlayerId)
    (isPlaneswalker : Bool := false) (pwObj? : Option GameObject := none) : Nat :=
  let counterCnt := attacker.status.toCounterBag.foldl (fun s (_, n) => s + n) 0
  g.battlefield.foldl (fun acc src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.attackTax atkPred df cost inclPw perCounter dyn?) =>
              if (!isPlaneswalker || inclPw) &&
                  g.matchStaticPlayerFilterFull src srcCtrl df defender &&
                  g.evalStaticPredFull src srcCtrl attacker atkPred then
                let baseAmt := match dyn? with
                  | some vExpr => (g.evalStaticValFull src srcCtrl vExpr).toNat
                  | none => cost.manaCost.manaValue
                if perCounter then a + counterCnt * max 1 baseAmt
                else a + baseAmt
              else a
            | .combat (.attackPlaneswalkerTax atkPred pwPred cost) =>
              if isPlaneswalker &&
                  g.evalStaticPredFull src srcCtrl attacker atkPred &&
                  pwObj?.all (fun pw => g.evalStaticPredFull src srcCtrl pw pwPred) then
                a + cost.manaCost.manaValue
              else a
            | _ => a) acc
        else acc
      | _ => acc) acc) 0

/-- True when `p` faces any attack tax (flat or creature-specific) against any living opponent
or their planeswalkers (CR 508.1h / 605.3a). -/
def hasAnyAttackTaxFor (g : Game) (p : PlayerId) : Bool :=
  (g.livingOpponents p).any fun opp =>
    g.attackTaxPerCreature opp.id > 0 ||
      (g.permanentsOf p).any fun o =>
        g.isCreature o &&
          (g.attackTaxForCreature o opp.id false > 0 ||
            (g.permanentsOf opp.id).any fun pw =>
              g.isPlaneswalker pw && g.attackTaxForCreature o opp.id true (some pw) > 0)

/-- Generic mana `blocker`'s controller must pay for `blocker` to block
(CR 509.1c / 509.1d, e.g. Archangel of Tithes). -/
def blockTaxForCreature (g : Game) (blocker : GameObject) : Nat :=
  g.battlefield.foldl (fun acc src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.blockTax blkPred cost) =>
              if g.evalStaticPredFull src srcCtrl blocker blkPred then
                a + cost.manaCost.manaValue
              else a
            | _ => a) acc
        else acc
      | _ => acc) acc) 0

/-- True when defending player `p` (or a teammate whose creatures `p` declares blockers for)
controls any untapped creature facing a block tax (CR 509.1d / 605.3a). -/
def hasAnyBlockTaxFor (g : Game) (p : PlayerId) : Bool :=
  g.battlefield.any fun o =>
    g.isCreature o && !o.status.tapped &&
      (g.controlledBy o p ||
        g.livingPlayers.any (fun m => g.areTeammates p m.id && g.controlledBy o m.id)) &&
      g.blockTaxForCreature o > 0

/-- True when a static `StaticSubject` on `src` (controlled by `srcCtrl`), with optional
enclosing `.continuous` scope `outerScope?`, applies to `target`.
For `.ruleModifying` (`outerScope? = none`), `.self` matches `src` itself;
for `.continuous _ sc (.applyRule _)` (`outerScope? = some sc`), `.self` matches
objects in `sc` rather than `src` (CR 604.2 / 611.3). -/
def ruleScopeMatches (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (outerScope? : Option ObjectFilter) (rs : StaticSubject) : Bool :=
  match rs with
  | .self =>
    match outerScope? with
    | none => target.id == src.id
    | some sc => g.matchesStaticScopeFull src srcCtrl target sc
  | .matching sc => g.matchesStaticScopeFull src srcCtrl target sc

/-- Insert `(k, lim)` into a deduplicated `(CounterKind × Nat)` array, combining duplicate
kinds with `min` (CR 101.2 / 122.4 / 704.5r). -/
def mergeCounterLimit (acc : Array (CounterKind × Nat)) (k : CounterKind) (lim : Nat) :
    Array (CounterKind × Nat) :=
  match h : acc.findIdx? (·.1 == k) with
  | some i =>
    have hi : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    acc.set i (k, min (acc[i]'hi).2 lim) hi
  | none => acc.push (k, lim)

/-- Fold active `StaticGameRule.maxCounters` rules from a single source `src` onto `acc`
for `(target, kind)` (CR 122.4 / 704.5r). -/
def maxCountersLimitFromSource (g : Game) (src : GameObject) (target : GameObject)
    (kind : CounterKind) (acc : Option Nat) : Option Nat :=
  let srcCtrl := (g.controllerOf src).getD src.owner
  (g.staticAbilities src).foldl (fun a ab =>
    ab.foldRulesWithScope a fun cur cond? outerScope? r =>
      match r with
      | .game (.maxCounters rs k lim) =>
        if k == kind &&
            cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            g.ruleScopeMatches src srcCtrl target outerScope? rs then
          match cur with
          | none => some lim
          | some prev => some (min prev lim)
        else cur
      | _ => cur) acc

/-- Fold all active `StaticGameRule.maxCounters` rules from a single source `src` onto
`acc` for `target` (CR 122.4 / 704.5r). -/
def maxCountersLimitsFromSource (g : Game) (src : GameObject) (target : GameObject)
    (acc : Array (CounterKind × Nat)) : Array (CounterKind × Nat) :=
  let srcCtrl := (g.controllerOf src).getD src.owner
  (g.staticAbilities src).foldl (fun a ab =>
    ab.foldRulesWithScope a fun cur cond? outerScope? r =>
      match r with
      | .game (.maxCounters rs k lim) =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            g.ruleScopeMatches src srcCtrl target outerScope? rs then
          mergeCounterLimit cur k lim
        else cur
      | _ => cur) acc

/-- Minimum active counter limit for `(target, kind)` from phased-in battlefield permanents,
optional CR 614.12 entering permanent `entering`, and active command-zone objects (CR 114.4 / 122.4 / 704.5r).
Returns `none` when `target` is not a phased-in permanent on the battlefield or no limit applies. -/
def maxCountersLimit (g : Game) (target : GameObject) (kind : CounterKind)
    (entering : Option GameObject := none) : Option Nat :=
  if !target.isOnBattlefield then none
  else
    let limBf := (g.boardStaticsCandidates staticHasMaxCountersLimit).foldl
      (fun acc src => g.maxCountersLimitFromSource src target kind acc) none
    match entering with
    | some ent =>
      if ent.isOnBattlefield && !g.anyBattlefield (·.id == ent.id) then
        g.maxCountersLimitFromSource ent target kind limBf
      else limBf
    | none => limBf

/-- All active `(CounterKind, minLimit)` counter limits on phased-in battlefield permanent
`target` (CR 122.4 / 704.5r). -/
def maxCountersLimitsOf (g : Game) (target : GameObject) : Array (CounterKind × Nat) :=
  if !target.isOnBattlefield then #[]
  else
    (g.boardStaticsCandidates staticHasMaxCountersLimit).foldl
      (fun acc src => g.maxCountersLimitsFromSource src target acc) #[]

/-- Remaining capacity for putting `kind` counters on `target` under CR 122.4 / 101.2,
or `none` when no counter limit applies. -/
def maxCountersHeadroom (g : Game) (target : GameObject) (kind : CounterKind)
    (entering : Option GameObject := none) : Option Nat :=
  (g.maxCountersLimit target kind entering).map (fun lim => lim - target.status.counterCount kind)

/-- True when a static `StaticGameRule.cantHaveCountersPutOn` forbids putting `kind`
counters on `target` (CR 101.2 / 122.1, e.g. Solemnity, Blightbeetle). -/
def cantHaveCountersPutOn (g : Game) (target : GameObject) (kind : CounterKind) : Bool :=
  (g.boardStaticsCandidates staticHasCantHaveCountersPutOn).any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.cantHaveCountersPutOn sc k?) =>
            k?.all (· == kind) && g.matchesStaticScopeFull src srcCtrl target sc
          | _ => false

/-- True when `target` cannot have `n` counters of `kind` put on it under CR 101.2 / 118.3 / 122.4,
either due to `cantHaveCountersPutOn` or because adding `n` would exceed `maxCountersLimit`. -/
def cantPutCountersOn (g : Game) (target : GameObject) (kind : CounterKind)
    (n : Nat := 1) (entering : Option GameObject := none) : Bool :=
  n > 0 &&
    (g.cantHaveCountersPutOn target kind ||
      match g.maxCountersLimit target kind entering with
      | some lim => target.status.counterCount kind + n > lim
      | none => false)

/-- CR 616.1 replacement loop for putting `n` counters of `kind` on `target`
(CR 122.6 / 614.1a / 614.12), returning `(count, applied, cause, choice?, remainingOrder)`. -/
def replaceCountersPutChoice (g : Game) (target : GameObject) (kind : CounterKind) (n : Nat)
    (putter : Option PlayerId := none) (entersWith : Bool := false)
    (entering : Option GameObject := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (order : Array ReplacementId := g.replacementOrder)
    (preBattlefield : Option (Array GameObject) := none)
    (originStackId? : Option ObjectId := none) :
    Nat × Array ReplacementId × Option EventCause × Option (PlayerId × Array ReplacementId) × Array ReplacementId :=
  let headroom? := g.maxCountersHeadroom target kind entering
  if n == 0 || g.cantHaveCountersPutOn target kind || headroom? == some 0 then
    (0, applied, cause, none, order)
  else
    let tCtrl := g.controllerOf target
    let who :=
      if entersWith then tCtrl
      else putter.orElse (fun _ => g.counterPutter tCtrl)
    let affected := tCtrl.orElse (fun _ => who) |>.getD target.owner
    let preBfOk (pObj : GameObject) : Bool :=
      pObj.id != target.id && (entering.all (fun ent => pObj.id != ent.id)) &&
        match preBattlefield with
        | some pb => pb.any (fun pre => pre.id == pObj.id && pre.isOnBattlefield)
        | none =>
          g.currentBatch.isNone ||
            g.openBatch.objects.any (fun pre => pre.id == pObj.id && pre.isOnBattlefield)
    -- CR 614.16: effect-only counter replacements ("if an effect would put one or more counters on
    -- a permanent") do not apply directly to a cost payment or turn-based action, but DO apply
    -- once another replacement or prevention effect puts or modifies those counters (`.replaced ..`),
    -- even if the original event being modified wasn't itself an effect.
    let isEffectPut (curCause : Option EventCause) : Bool :=
      if entersWith then true
      else
        match curCause with
        | some (.costPayment ..) => false
        | some (.turnBased ..) => false
        | _ => true
    let res :=
      g.runReplacementLoopPure (n, cause)
        (fun (curN, curCause) =>
          if curN == 0 then #[]
          else Id.run do
            let mut pairs : Array (ReplacementCandidate × (Int × Nat)) := #[]
            -- CR 702.150a Compleated: planeswalker enters with two fewer loyalty counters for
            -- each Phyrexian mana symbol paid with 2 life while casting it (CR 616.1 orderable).
            if entersWith && kind == .loyalty then
              let hasCompleated :=
                target.printed.keywords.any (· == .simple (.mechanic .compleated)) ||
                g.hasSimpleKeyword target (.mechanic .compleated)
              if hasCompleated then
                let pLife :=
                  let fromOrig :=
                    match originStackId? with
                    | some oid => GameEvent.phyrexianLifePaidCount g.events oid
                    | none => 0
                  if fromOrig > 0 then fromOrig
                  else GameEvent.phyrexianLifePaidCount g.events target.id
                if pLife > 0 then
                  let rid : ReplacementId := { kind := .compleatedMinusLoyalty, object := some target.id }
                  let spec : ReplacementSpec :=
                    { id := rid
                      source := some target.id
                      controller := tCtrl
                      affectedPlayer := affected
                      kind := .modifyCountersPut (some target.id) (some .loyalty) (2 * pLife) 1 none none false }
                  pairs := pairs.push ((ReplacementOrPrevention.replacement spec).toCandidate, (-(Int.ofNat (2 * pLife)), 1))
            -- Battlefield permanents and active command-zone cards (e.g. Selesnya Loft Gardens;
            -- all controllers, so symmetric effects like Primal Vigor apply to every creature)
            let cmdActive := (g.zoneObjects .command).filter fun o => isCommandActiveCard o (g.baseCard o)
            let perms :=
              (if entersWith then g.battlefield.filter preBfOk
               else g.battlefield) ++ cmdActive
            let allPerms :=
              match entering with
              | some ent =>
                if !ent.status.faceDown && !perms.any (·.id == ent.id) then
                  perms.push ent
                else perms
              | none => perms
            let notSelfEntering (o : GameObject) : Bool :=
              match entering with
              | some ent => o.id != ent.id
              | none => true
            for o in allPerms do
              if notSelfEntering o && !o.status.faceDown then
                let oCtrl := (g.controllerOf o).getD o.owner
                for ab in g.staticAbilities o do
                  match ab with
                  | .replacement cond? spec =>
                    if cond?.all (fun cd => g.evalStaticCondFull o oCtrl cd) then
                      for sp in spec.flatten do
                        match sp with
                        | .modifyCountersPut sc k? byPl? addCnt multFactor effOnly _divFactor _incPlayers =>
                          let kindOk := match k? with | none => true | some k => k == kind
                          let putterOk :=
                            match byPl? with
                            | none => true
                            | some pf => who.any (fun p => g.matchStaticPlayerFilterFull o oCtrl pf p)
                          let scopeOk := g.matchesStaticScopeFull o oCtrl target sc
                          let effOk := !effOnly || isEffectPut curCause
                          if kindOk && putterOk && scopeOk && effOk && (addCnt > 0 || multFactor > 1) then
                            let rid : ReplacementId :=
                              if multFactor > 1 then
                                { kind := .multiplyCountersPut, object := some o.id, counterKind := some kind }
                              else if k?.isNone then
                                { kind := .extraCounterOnPermanents, object := some o.id, counterKind := some kind }
                              else
                                { kind := .extraPlusOneCounter, object := some o.id }
                            let spec : ReplacementSpec :=
                              { id := rid
                                source := some o.id
                                controller := some oCtrl
                                affectedPlayer := affected
                                kind := .modifyCountersPut (some target.id) (some kind) addCnt multFactor none none effOnly }
                            pairs := pairs.push ((ReplacementOrPrevention.replacement spec).toCandidate, (Int.ofNat addCnt, multFactor))
                        | _ => pure ()
                  | _ => pure ()
            -- Active `ContinuousEffect.replacement` effects matching `modifyCountersPut`
            for (_, eff) in g.activeEffects do
              match eff with
              | .replacement spec d =>
                if g.durationActive d then
                  match spec.kind with
                  | .modifyCountersPut tid k? add mult scope? byPl? effOnly _incPlayers =>
                    let srcCtrl := spec.controller.getD affected
                    let srcObj :=
                      spec.source.bind g.findObject?
                        |>.orElse (fun _ => spec.source.bind g.damageSourceById?)
                        |>.getD { (default : GameObject) with id := noSourceSentinelId, owner := srcCtrl, controller := some srcCtrl }
                    let scopeOk :=
                      match scope? with
                      | none => true
                      | some sc => g.matchesStaticScopeFull srcObj srcCtrl target sc
                    let putterOk :=
                      match byPl? with
                      | none => true
                      | some pf => who.any (fun p => g.matchStaticPlayerFilterFull srcObj srcCtrl pf p)
                    let effOk := !effOnly || isEffectPut curCause
                    if (tid.isNone || tid == some target.id) && scopeOk && putterOk && effOk && (k?.isNone || k? == some kind) then
                      let spec' :=
                        if k?.isNone then
                          { spec with id := { spec.id with counterKind := some kind }, affectedPlayer := affected }
                        else { spec with affectedPlayer := affected }
                      pairs := pairs.push ((ReplacementOrPrevention.replacement spec').toCandidate, (Int.ofNat add, mult))
                  | _ => pure ()
              | _ => pure ()
            return pairs)
        (fun (curN, curCause) chosen (add, mult) =>
          let nextVal : Int := Int.ofNat curN * Int.ofNat mult + add
          ((if nextVal > 0 then nextVal.toNat else 0), g.wrapReplacedCause chosen.id curCause who))
        (applied := applied) (order := order) (maxSteps := 32)
    let finalN :=
      if res.choice?.isSome then res.state.1
      else
        match headroom? with
        | some room => min res.state.1 room
        | none => res.state.1
    (finalN, res.applied, res.state.2, res.choice?, res.remainingOrder)

/-- True when `p` currently can't get counters of `kind` due to an active player rule
(e.g. Melira, the Living Cure's rest-of-turn restriction, CR 122.1 / 101.2) or a
battlefield/emblem static `StaticPlayerRule.cantGetCounters` ability (e.g. Solemnity). -/
def playerCantGetCounters (g : Game) (p : PlayerId) (kind : CounterKind) : Bool :=
  g.activeEffects.any (fun (_, eff) =>
    match eff with
    | .playerRule q (.cantGetCounters k?) d =>
      q == p && g.durationActive d && k?.all (· == kind)
    | _ => false) ||
  g.battlefieldAndEmblems.any (fun o =>
    !o.status.faceDown &&
      let oCtrl := (g.controllerOf o).getD o.owner
      (g.staticAbilities o).any fun ab =>
        match ab with
        | .ruleModifying cond? rm =>
          cond?.all (fun cd => g.evalStaticCondFull o oCtrl cd) &&
            rm.flatten.any fun
              | .player (.cantGetCounters whoPf k?) =>
                g.matchStaticPlayerFilterFull o oCtrl whoPf p && k?.all (· == kind)
              | _ => false
        | _ => false)

/-- True when any battlefield/emblem permanent carries an active
`capPlayerCountersOncePerTurn` replacement effect (e.g. Melira, the Living Cure)
matching `targetPlayer` and `kind`. -/
def hasCapPlayerCountersOncePerTurn (g : Game) (targetPlayer : PlayerId)
    (kind : CounterKind) : Bool :=
  g.battlefieldAndEmblems.any fun o =>
    !o.status.faceDown &&
      let oCtrl := (g.controllerOf o).getD o.owner
      (g.staticAbilities o).any fun ab =>
        match ab with
        | .replacement cond? spec =>
          cond?.all (fun cd => g.evalStaticCondFull o oCtrl cd) &&
            spec.flatten.any fun
              | .capPlayerCountersOncePerTurn whoPf k cap =>
                k == kind && cap > 0 && g.matchStaticPlayerFilterFull o oCtrl whoPf targetPlayer
              | _ => false
        | _ => false

/-- CR 614.1a / 616.1 orderable player-counter replacement resolution (handling
Melira, the Living Cure's cap alongside Vorinclex, Monstrous Raider and Innkeeper's
Talent; Gatherer rulings 15379, 15384). Returns `(finalCount, applied, choice?, capApplied)`. -/
def resolvePlayerCounterReplacements (g : Game) (targetPlayer : PlayerId) (kind : CounterKind)
    (count : Nat) (who : Option PlayerId := none) (cause : EventCause)
    (order : Array ReplacementId := #[]) :
    Nat × Array ReplacementId × Option (PlayerId × Array ReplacementId) × Bool :=
  if count == 0 || g.playerCantGetCounters targetPlayer kind then
    (0, #[], none, false)
  else
    let isEffectPut (c : EventCause) : Bool :=
      match c with
      | .costPayment .. | .turnBased .. => false
      | _ => true
    -- Payload: `(add, mult, div, cap?)`
    let res :=
      g.runReplacementLoopPure (count, false)
        (fun (curN, _capped) =>
          if curN == 0 then #[]
          else Id.run do
            let mut pairs : Array (ReplacementCandidate × (Nat × Nat × Nat × Option Nat)) := #[]
            for o in g.battlefieldAndEmblems do
              if !o.status.faceDown then
                let oCtrl := (g.controllerOf o).getD o.owner
                for ab in g.staticAbilities o do
                  match ab with
                  | .replacement cond? spec =>
                    if cond?.all (fun cd => g.evalStaticCondFull o oCtrl cd) then
                      for sp in spec.flatten do
                        match sp with
                        | .modifyCountersPut _sc k? byPl? addCnt multFactor effOnly divFactor true =>
                          let kindOk := match k? with | none => true | some k => k == kind
                          let putterOk :=
                            match byPl? with
                            | none => true
                            | some pf => who.any (fun p => g.matchStaticPlayerFilterFull o oCtrl pf p)
                          let effOk := !effOnly || isEffectPut cause
                          if kindOk && putterOk && effOk && (addCnt > 0 || multFactor > 1 || divFactor > 1) then
                            let rid : ReplacementId :=
                              if multFactor > 1 || divFactor > 1 then
                                { kind := .multiplyCountersPut, object := some o.id,
                                  player := some targetPlayer, counterKind := some kind }
                              else
                                { kind := .extraCounterOnPermanents, object := some o.id,
                                  player := some targetPlayer, counterKind := some kind }
                            let rspec : ReplacementSpec := {
                              id := rid, source := some o.id, controller := some oCtrl,
                              affectedPlayer := targetPlayer,
                              kind :=
                                if divFactor > 1 then .divideCountersPut (some kind) divFactor
                                else .modifyCountersPut none (some kind) addCnt multFactor none byPl? effOnly true
                            }
                            pairs := pairs.push ((ReplacementOrPrevention.replacement rspec).toCandidate,
                              (addCnt, multFactor, divFactor, none))
                        | .modifyPlayerCounters whoPf k? addCnt multFactor =>
                          let whoOk := g.matchStaticPlayerFilterFull o oCtrl whoPf targetPlayer
                          let kindOk := match k? with | none => true | some k => k == kind
                          if whoOk && kindOk && (addCnt > 0 || multFactor > 1) then
                            let rid : ReplacementId :=
                              if multFactor > 1 then
                                { kind := .multiplyCountersPut, object := some o.id,
                                  player := some targetPlayer, counterKind := some kind }
                              else
                                { kind := .extraCounterOnPermanents, object := some o.id,
                                  player := some targetPlayer, counterKind := some kind }
                            let rspec : ReplacementSpec := {
                              id := rid, source := some o.id, controller := some oCtrl,
                              affectedPlayer := targetPlayer,
                              kind := .modifyCountersPut none (some kind) addCnt multFactor none none false true
                            }
                            pairs := pairs.push ((ReplacementOrPrevention.replacement rspec).toCandidate,
                              (addCnt, multFactor, 1, none))
                        | .capPlayerCountersOncePerTurn whoPf k cap =>
                          if k == kind && cap > 0 && g.matchStaticPlayerFilterFull o oCtrl whoPf targetPlayer then
                            let rid : ReplacementId :=
                              { kind := .capPlayerCountersOncePerTurn, object := some o.id,
                                player := some targetPlayer, counterKind := some kind }
                            let rspec : ReplacementSpec := {
                              id := rid, source := some o.id, controller := some oCtrl,
                              affectedPlayer := targetPlayer,
                              kind := .capPlayerCountersOncePerTurn kind cap
                            }
                            pairs := pairs.push ((ReplacementOrPrevention.replacement rspec).toCandidate,
                              (0, 1, 1, some cap))
                        | _ => pure ()
                  | _ => pure ()
            for (_, eff) in g.activeEffects do
              match eff with
              | .replacement spec d =>
                if g.durationActive d then
                  match spec.kind with
                  | .modifyCountersPut none k? add mult _scope? byPl? effOnly true =>
                    let srcCtrl := spec.controller.getD targetPlayer
                    let srcObj :=
                      spec.source.bind g.findObject?
                        |>.orElse (fun _ => spec.source.bind g.damageSourceById?)
                        |>.getD { (default : GameObject) with id := noSourceSentinelId, owner := srcCtrl, controller := some srcCtrl }
                    let putterOk :=
                      match byPl? with
                      | none => true
                      | some pf => who.any (fun p => g.matchStaticPlayerFilterFull srcObj srcCtrl pf p)
                    let effOk := !effOnly || isEffectPut cause
                    if (k?.isNone || k? == some kind) && putterOk && effOk && (add > 0 || mult > 1) then
                      let spec' :=
                        { spec with
                          id := { spec.id with player := some targetPlayer, counterKind := some kind }
                          affectedPlayer := targetPlayer }
                      pairs := pairs.push ((ReplacementOrPrevention.replacement spec').toCandidate,
                        (add, mult, 1, none))
                  | _ => pure ()
              | _ => pure ()
            return pairs)
        (fun (curN, capped) _ (add, mult, div, cap?) =>
          match cap? with
          | some cap => (min curN cap, true)
          | none =>
            let nextN := if div > 1 then curN / div else curN * mult + add
            (nextN, capped))
        (applied := #[]) (order := order) (maxSteps := 16)
    (res.state.1, res.applied, res.choice?, res.state.2)

/-- Deterministically resolve any non-commuting player-counter replacement tie when
interactive prompts are suppressed (`openBatchSuppressInteractive`, `over`, or
`suppressInteractiveReplay`) so applicable replacements are still applied instead of
being discarded at the first tie. -/
def resolvePlayerCounterReplacementsSuppressed (g : Game) (targetPlayer : PlayerId)
    (kind : CounterKind) (count : Nat) (who : Option PlayerId := none) (cause : EventCause)
    (order : Array ReplacementId := #[]) : Nat × Array ReplacementId × Bool :=
  let rec go : Nat → Array ReplacementId → Nat × Array ReplacementId × Bool
    | 0, ord =>
      let (effN, applied, _, capApplied) :=
        g.resolvePlayerCounterReplacements targetPlayer kind count who cause (order := ord)
      (effN, applied, capApplied)
    | fuel + 1, ord =>
      let (effN, applied, ch?, capApplied) :=
        g.resolvePlayerCounterReplacements targetPlayer kind count who cause (order := ord)
      match ch? with
      | some (_, choices) =>
        match choices[0]? with
        | some first => go fuel (ord.push first)
        | none => (effN, applied, capApplied)
      | none => (effN, applied, capApplied)
  go 16 order

/-- Apply battlefield static and active replacement effects that modify counters put on
a player (`includePlayers := true`, e.g. *Innkeeper's Talent* Level 3, *Vorinclex,
Monstrous Raider*, *Melira, the Living Cure*, CR 122.6 / 614.1a). -/
def modifyPlayerCountersToPut (g : Game) (targetPlayer : PlayerId) (kind : CounterKind)
    (count : Nat) (who : Option PlayerId := none)
    (cause : EventCause) : Nat :=
  if count == 0 then 0
  else if g.playerCantGetCounters targetPlayer kind then 0
  else if g.hasCapPlayerCountersOncePerTurn targetPlayer kind then
    (g.resolvePlayerCounterReplacements targetPlayer kind count who cause (order := g.replacementOrder)).1
  else Id.run do
    let isEffectPut (c : EventCause) : Bool :=
      match c with
      | .costPayment .. | .turnBased .. => false
      | _ => true
    let mut cur : Nat := count
    for o in g.battlefieldAndEmblems do
      if !o.status.faceDown then
        let oCtrl := (g.controllerOf o).getD o.owner
        for ab in g.staticAbilities o do
          match ab with
          | .replacement cond? spec =>
            if cond?.all (fun cd => g.evalStaticCondFull o oCtrl cd) then
              for sp in spec.flatten do
                match sp with
                | .modifyCountersPut _sc k? byPl? addCnt multFactor effOnly divFactor true =>
                  let kindOk := match k? with | none => true | some k => k == kind
                  let putterOk :=
                    match byPl? with
                    | none => true
                    | some pf => who.any (fun p => g.matchStaticPlayerFilterFull o oCtrl pf p)
                  let effOk := !effOnly || isEffectPut cause
                  if kindOk && putterOk && effOk then
                    if divFactor > 1 then
                      cur := cur / divFactor
                    else if addCnt > 0 || multFactor > 1 then
                      cur := cur * multFactor + addCnt
                | .modifyPlayerCounters whoPf k? addCnt multFactor =>
                  let whoOk := g.matchStaticPlayerFilterFull o oCtrl whoPf targetPlayer
                  let kindOk := match k? with | none => true | some k => k == kind
                  if whoOk && kindOk && (addCnt > 0 || multFactor > 1) then
                    cur := cur * multFactor + addCnt
                | _ => pure ()
          | _ => pure ()
    for (_, eff) in g.activeEffects do
      match eff with
      | .replacement spec d =>
        if g.durationActive d then
          match spec.kind with
          | .modifyCountersPut none k? add mult _scope? byPl? effOnly true =>
            let srcCtrl := spec.controller.getD targetPlayer
            let srcObj :=
              spec.source.bind g.findObject?
                |>.orElse (fun _ => spec.source.bind g.damageSourceById?)
                |>.getD { (default : GameObject) with id := noSourceSentinelId, owner := srcCtrl, controller := some srcCtrl }
            let putterOk :=
              match byPl? with
              | none => true
              | some pf => who.any (fun p => g.matchStaticPlayerFilterFull srcObj srcCtrl pf p)
            let effOk := !effOnly || isEffectPut cause
            if (k?.isNone || k? == some kind) && putterOk && effOk && (add > 0 || mult > 1) then
              cur := cur * mult + add
          | _ => pure ()
      | _ => pure ()
    return cur

/-- True when any battlefield permanent `src` has an active static ability containing
a `RuleModification` satisfying `p src srcCtrl outerScope? r`. -/
def anyBattlefieldStaticRule (g : Game)
    (p : GameObject → PlayerId → Option ObjectFilter → RuleModification → Bool) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRuleWithScope fun cond? outerScope? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          p src srcCtrl outerScope? r

/-- True when any active static rule on `o` itself (when `o` is off-battlefield) or on
any battlefield permanent or active command-zone card satisfies `p src srcCtrl outerScope? r`. -/
def anyStaticRuleFor (g : Game) (o : GameObject)
    (p : GameObject → PlayerId → Option ObjectFilter → RuleModification → Bool) : Bool :=
  let checkSrc (src : GameObject) : Bool :=
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRuleWithScope fun cond? outerScope? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          p src srcCtrl outerScope? r
  (if o.zone != .battlefield then checkSrc o else false) ||
    g.battlefieldAndEmblems.any checkSrc

/-- Fast pre-filtered variant of `anyBattlefieldStaticRule` using `boardStaticsCandidates`. -/
def anyBattlefieldStaticRuleMatching (g : Game) (pred : StaticAbility → Bool)
    (p : GameObject → PlayerId → Option ObjectFilter → RuleModification → Bool) : Bool :=
  (g.boardStaticsCandidates pred).any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRuleWithScope fun cond? outerScope? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          p src srcCtrl outerScope? r

/-- Fast pre-filtered variant of `anyStaticRuleFor` using `boardStaticsCandidates`. -/
def anyStaticRuleForMatching (g : Game) (o : GameObject) (pred : StaticAbility → Bool)
    (p : GameObject → PlayerId → Option ObjectFilter → RuleModification → Bool) : Bool :=
  let checkSrc (src : GameObject) : Bool :=
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRuleWithScope fun cond? outerScope? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          p src srcCtrl outerScope? r
  let selfMatches : Bool :=
    if o.zone == .battlefield then false
    else
      let ls := g.layerSummary
      let bc := g.fastBaseCard ls.hasCopy o
      let mayHave :=
        bc.staticAbilities.any (staticDirectlyOrTransitivelyMatches pred 3) ||
          ls.hasGrantedStaticAbilities ||
          g.hasPeerOrEmblemStaticLayer6 o pred (some ls.hasCopy)
      mayHave && checkSrc o
  selfMatches || (g.boardStaticsCandidates pred).any checkSrc

/-- Whether an active static `ignoreHexproofAndWard` rule (e.g. Nowhere to Run)
allows `target` to be targeted as though it didn't have hexproof or ward
(without removing those keywords from `target`). -/
def ignoresHexproofAndWard (g : Game) (target : GameObject) : Bool :=
  target.isOnBattlefield &&
    g.anyBattlefieldStaticRuleMatching staticHasIgnoreHexproofAndWard fun src srcCtrl outerScope? r =>
      match r with
      | .game (.ignoreHexproofAndWard sc) =>
        g.ruleScopeMatches src srcCtrl target outerScope? (.matching sc)
      | _ => false

/-- Whether an active static `cantBeTurnedFaceUp` rule (e.g. Unable to Scream)
forbids `target` from being turned face up (CR 101.2 / 708.7). -/
def cantBeTurnedFaceUp (g : Game) (target : GameObject) : Bool :=
  target.isOnBattlefield &&
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .game (.cantBeTurnedFaceUp rs) =>
        g.ruleScopeMatches src srcCtrl target outerScope? rs
      | _ => false

/-- Whether an active static or continuous `cantBecomeSuspected` rule (e.g. Airtight Alibi)
forbids `target` from becoming suspected (CR 101.2 / 701.60). -/
def cantBecomeSuspected (g : Game) (target : GameObject) : Bool :=
  target.isOnBattlefield && (
    g.activeEffects.any (fun (_, s) =>
      match s with
      | .gameRule (.cantBecomeSuspected oid) d => oid == target.id && g.durationActive d
      | _ => false) ||
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .game (.cantBecomeSuspected rs) =>
        g.ruleScopeMatches src srcCtrl target outerScope? rs
      | _ => false)

/-- Whether an active static `cantRemoveCounters` rule (e.g. Fear of Sleep Paralysis)
forbids removing counters of kind `kind` from `target` (CR 101.2 / 122.1d). -/
def cantRemoveCounterFrom (g : Game) (target : GameObject) (kind : CounterKind) : Bool :=
  target.isOnBattlefield &&
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .game (.cantRemoveCounters sc kind?) =>
        kind?.all (· == kind) &&
          g.ruleScopeMatches src srcCtrl target outerScope? (.matching sc)
      | _ => false

/-- Excess `(CounterKind, excessCount)` removals required on `o` by the CR 122.4 / 704.5r
counter-limit state-based action, excluding counter kinds blocked by CR 101.2
`cantRemoveCounterFrom`. -/
def counterLimitRemovalsOf (g : Game) (o : GameObject) : Array (CounterKind × Nat) :=
  if !o.isOnBattlefield || !o.status.hasCounters then #[]
  else
    (g.maxCountersLimitsOf o).filterMap fun (k, lim) =>
      let cur := o.status.counterCount k
      if cur > lim && !g.cantRemoveCounterFrom o k then
        some (k, cur - lim)
      else none

/-- Whether `o` is a suspended card in exile (CR 702.62b): a face-up card in the exile
zone that has suspend (printed or granted in Layer 6) and at least one time counter on it. -/
def isSuspendedCard (g : Game) (o : GameObject) : Bool :=
  o.zone == .exile && !o.status.faceDown && !o.printed.isToken && !o.isCopy &&
    o.abilityEffect.isNone && o.triggeredAbility.isNone &&
    o.status.time > 0 &&
    (g.evalLayer6Fast o).kw.any (fun | .suspend _ _ => true | _ => false)

/-- Whether `o` is eligible for `p` to choose while time traveling (CR 701.56a): either a
phased-in permanent `p` controls with one or more time counters on it, or a suspended card
`p` owns in exile with one or more time counters on it (CR 702.62b). -/
def isTimeTravelEligible (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  (o.isOnBattlefield && g.controlledBy o p && o.status.time > 0) ||
    (o.owner == p && g.isSuspendedCard o)

/-- Whether `p` may choose to put a time counter on `o` while time traveling
(CR 701.56a / 101.2 / 122.4 / 608.2d). -/
def canTimeTravelAdd (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.isTimeTravelEligible p o && !g.cantPutCountersOn o .time 1

/-- Whether `p` may choose to remove a time counter from `o` while time traveling
(CR 701.56a / 101.2 / 608.2d). -/
def canTimeTravelRemove (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.isTimeTravelEligible p o && !g.cantRemoveCounterFrom o .time

/-- All objects eligible for `p` to choose while time traveling (CR 701.56a): phased-in
permanents `p` controls with time counters, followed by suspended cards `p` owns in exile. -/
def timeTravelEligibleIds (g : Game) (p : PlayerId) : Array ObjectId :=
  let perms := (g.permanentsOf p).filter (fun o => o.status.time > 0) |>.map (·.id)
  let suspended := (g.zoneObjects .exile).filter (fun o => o.owner == p && g.isSuspendedCard o)
    |>.map (·.id)
  perms ++ suspended

/-- Eligible time-travel objects for `p` that have at least one legal choice (put or remove a
time counter, CR 701.56a / 101.2 / 608.2d). -/
def timeTravelActionableIds (g : Game) (p : PlayerId) : Array ObjectId :=
  (g.timeTravelEligibleIds p).filter fun id =>
    (g.findObject? id).any fun o => g.canTimeTravelAdd p o || g.canTimeTravelRemove p o

/-- Whether `o` may attack any target as though it didn't have defender (CR 702.3b;
Surveillance Phantasm; Ghalta the Immovable; High Alert). -/
def mayAttackDespiteDefenderUnconditionally (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.attackDespiteDefender rs false) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` may attack as though it didn't have defender (CR 702.3b), including
conditional permissions such as Weathered Sentinels ("can attack players who attacked you
during their last turn as though it didn't have defender"). -/
def mayAttackDespiteDefender (g : Game) (o : GameObject) : Bool :=
  let oCtrl := (g.controllerOf o).getD o.owner
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.attackDespiteDefender rs false) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | .combat (.attackDespiteDefender rs true) =>
      g.ruleScopeMatches src srcCtrl o outerScope? rs &&
        (g.livingOpponents oCtrl).any fun opp =>
          g.playerAttackedTargetDuringLastTurn opp.id oCtrl
    | _ => false

/-- Whether `p` currently controls a permanent with any of these subtypes. -/
def controlsAnySubtype (g : Game) (p : PlayerId) (subtypes : Array CardSubtype)
    (ok : GameObject → Bool := fun _ => true) : Bool :=
  (g.permanentsOf p).any (fun o => ok o && subtypes.any (g.hasSubtype o))

/-- True when `p`'s (or a teammate's, CR 810.9) life total can't change via active rules or
static abilities (CR 101.2 / 119.7–119.8 / 810.9). -/
def playerLifeTotalCantChange (g : Game) (p : PlayerId) : Bool :=
  g.lifeLocked p || g.lifeCantChange p ||
    let team := g.teamMembers p
    g.battlefieldAndEmblems.any fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.lifeTotalCantChange who) =>
              cond?.all (fun c => g.evalStaticCondFull o srcCtrl c) &&
                team.any (fun m => g.matchStaticPlayerFilterFull o srcCtrl who m)
            | _ => false

/-- True when `p` (or a teammate, CR 810.9g) currently can't gain life or their life total
can't change (CR 119.7 / 810.9g / Invigorate Ruling 2449). -/
def playerCantGainLife (g : Game) (p : PlayerId) : Bool :=
  g.playerLifeTotalCantChange p || g.cantGainLifeByRule p ||
    let team := g.teamMembers p
    g.battlefieldAndEmblems.any fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.cantGainLife who) =>
              cond?.all (fun c => g.evalStaticCondFull o srcCtrl c) &&
                team.any (fun m => g.matchStaticPlayerFilterFull o srcCtrl who m)
            | _ => false

/-- True when `p` (or a teammate, CR 810.9h) currently can't lose life or their life total
can't change (CR 119.8 / 810.9h). -/
def playerCantLoseLife (g : Game) (p : PlayerId) : Bool :=
  g.playerLifeTotalCantChange p || g.cantLoseLifeByRule p ||
    let team := g.teamMembers p
    g.battlefieldAndEmblems.any fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.cantLoseLife who) =>
              cond?.all (fun c => g.evalStaticCondFull o srcCtrl c) &&
                team.any (fun m => g.matchStaticPlayerFilterFull o srcCtrl who m)
            | _ => false

/-- True when damage that would reduce `p`'s (or a teammate's) life total to less than 1
reduces it to 1 instead (Angel's Grace / Worship, CR 120.4c / 614.1a). Checks both active
continuous player rules and static `.ruleModifying` abilities on battlefield permanents/emblems. -/
def damageReducesLifeToAtLeastOne (g : Game) (p : PlayerId) : Bool :=
  g.damageReducesLifeToAtLeastOneByRule p ||
    let team := g.teamMembers p
    g.battlefieldAndEmblems.any fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.damageReducesLifeToAtLeastOne who) =>
              cond?.all (fun c => g.evalStaticCondFull o srcCtrl c) &&
                team.any (fun m => g.matchStaticPlayerFilterFull o srcCtrl who m)
            | _ => false

/-- True when `p` currently gains life rather than loses life from radiation
(CR 729.1 / Strong, the Brutish Thespian). -/
def playerGainsLifeFromRadiation (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q .gainLifeFromRadiation d => q == p && g.durationActive d
    | _ => false) ||
  g.battlefieldAndEmblems.any fun o =>
    let srcCtrl := (g.controllerOf o).getD o.owner
    g.stillInGame srcCtrl &&
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.gainLifeFromRadiation who) =>
            cond?.all (fun c => g.evalStaticCondFull o srcCtrl c) &&
              g.matchStaticPlayerFilterFull o srcCtrl who p
          | _ => false

/-- Whether `p` can pay `n` life (CR 119.4 / 119.8 / 800.4a). Paying 0 life is always legal for a player in the game. -/
def canPayLife (g : Game) (p : PlayerId) (n : Nat) : Bool :=
  if h : g.stillInGame p then
    let pl := g.playerOf p (stillInGame_hasPlayer h)
    n == 0 || (pl.life ≥ (n : Int) && !g.playerCantLoseLife p)
  else false

/-- Whether `p` can pay `n` counters of `kind` (CR 107.14 / 118.3 / 122.1).
Paying 0 counters is always legal for a player in the game (Confiscation Coup). -/
def canPayPlayerCounters (g : Game) (p : PlayerId) (kind : CounterKind) (n : Nat) : Bool :=
  if h : g.stillInGame p then
    let pl := g.playerOf p (stillInGame_hasPlayer h)
    n == 0 || pl.counterCount kind ≥ n
  else false

/-- Characteristic power before pumps, counters, and attached bonuses. -/
def basePower (g : Game) (o : GameObject) : Int :=
  g.characteristicBasePower o

/-- Characteristic toughness before pumps, counters, and attached bonuses. -/
def baseToughness (g : Game) (o : GameObject) : Int :=
  g.characteristicBaseToughness o

/-- Current power, including until-end-of-turn pumps, counters, land-count and
until-EOT base setting effects, attached bonuses, and lord bonuses (CR 208.2). -/
def power (g : Game) (o : GameObject) : Int :=
  g.snapshotPower o

/-- Current toughness, including until-end-of-turn pumps, counters, land-count and
until-EOT base setting effects, attached bonuses, and lord bonuses (CR 208.2). -/
def toughness (g : Game) (o : GameObject) : Int :=
  g.snapshotToughness o

/-- Greatest power among creatures `p` controls; `0` if they control none. -/
def greatestPowerAmongCreatures (g : Game) (p : PlayerId) : Int :=
  let creatures := g.creaturesControlledBy p
  match creatures[0]? with
  | none => 0
  | some first =>
    creatures.foldl (fun acc o => max acc (g.power o)) (g.power first)

/-- Creatures `p` controls on the battlefield that have the least toughness (or are
tied for least toughness) among creatures `p` controls (CR 701.39a). Uses full Layer 7
signed toughness (`Game.toughness`, CR 107.1b / 208.2 / 613.4), excludes phased-out
permanents (CR 702.26b), noncreature permanents, and non-battlefield zones, does not
treat marked damage as reducing toughness (CR 120.3e / 208.2 / 613.4), and does not
exclude Shroud/Hexproof/Protection (CR 115.10a) or counter-prevention permanents
(CR 101.2). -/
def leastToughnessCreatures (g : Game) (p : PlayerId) : Array GameObject :=
  let creatures := g.creaturesControlledBy p
  match creatures[0]? with
  | none => #[]
  | some first =>
    let minT := creatures.foldl (fun acc o => min acc (g.toughness o)) (g.toughness first)
    creatures.filter (fun o => g.toughness o == minT)

private theorem forIn_array_noop_id_l7 {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (hnoop : ∀ x ∈ xs, f x init = pure (ForInStep.yield init)) :
    (forIn xs init f : Id β) = pure init := by
  rw [← Array.forIn_toList]
  suffices ∀ (l : List α), (∀ x ∈ l, f x init = pure (ForInStep.yield init)) →
      (forIn l init f : Id β) = pure init from
    this xs.toList (fun x hx => hnoop x (Array.mem_toList_iff.mp hx))
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hl
    simp only [List.forIn_cons, hl x List.mem_cons_self, bind, pure]
    exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- Tier-A Layer 7a–7d contract for `snapshotPT` on a clean face-up non-LKI permanent `o` with no
copy effects, no printed P/T CDA, no Layer 7b base-setting effects, no battlefield/emblem static
P/T modifiers or hone bonuses, no `.ptCda .pumpPerArtifact` effects, and no `.untilNextTurnOf`
pumps (CR 613.4a–d): Layer 7c adds `g.pumpOf o` and P/T counters before Layer 7d switches P/T on
odd `switchCnt`. -/
theorem snapshotPT_of_clean_layer7 (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnoPeerBase : ∀ pred, g.hasPeerOrEmblemStaticLayer6 o pred (some false) = false)
    (hart : g.artifactCountPump o = (0, 0))
    (huntilTurn : g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          addStats acc (pw, tg)
        else acc
      | _ => acc) (0, 0) = (0, 0))
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0))
    (hnotRoom : o.printed.isRoomCard = false := by decide)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[]) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt : Nat :=
      if !g.layerSummary.hasPtSwitch then 0
      else
        g.activeEffects.foldl (fun cnt (eid, s) =>
          match s with
          | .layered scope .ptSwitch d =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0
    g.snapshotPT o = if switchCnt % 2 == 1 then (preT, preP) else (preP, preT) := by
  have hbc : g.baseCard o = o.printed := by
    unfold Game.baseCard Game.copiableValues Game.unmaskedCopiableValues Game.isFaceDownMasked Game.isFaceDownExiled
    simp [hnoCopy, hfaceUp, hnotLki, hnotRoom]
  have hcda : ∀ recFn, g.cdaBasePTAux recFn #[] o =
      (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0) := by
    intro recFn
    unfold cdaBasePTAux
    rcases hnoOffBfPt with honBf | hnoStat
    · simp [hfaceUp, hbc, hnoCda, honBf]
    · simp [hfaceUp, hbc, hnoStat]
  have h7b : ∀ recFn b7a, g.evalLayer7bAux recFn #[] o b7a = (none, none) := by
    intro recFn b7a
    unfold evalLayer7bAux
    simp [hnoPtSet, hnoGrantStat, hnoCopy, hnoPeerBase]
  have hchar : ∀ recFn, g.characteristicBasePTAux recFn #[] o =
      (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0) := by
    intro recFn
    unfold characteristicBasePTAux
    simp [hnotLki, hcda, h7b]
  have hstat : ∀ recFn s1, g.staticContinuousPTBonusAux recFn #[] o s1 = (0, 0) := by
    intro recFn s1
    unfold staticContinuousPTBonusAux
    by_cases hph : (o.zone == .battlefield && o.status.phasedOut) = true
    · simp [hph]
    · have hhoneAny : g.anyBattlefield (fun src => src.attachedTo == some o.id && src.status.hone > 0) = false := by
        rw [anyBattlefield_eq_battlefield_any]
        cases h : g.battlefield.any (fun src => src.attachedTo == some o.id && src.status.hone > 0) with
        | false => rfl
        | true =>
          rw [← Array.any_toList, List.any_eq_true] at h
          rcases h with ⟨src, hmem, hcond⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hmemBae : src ∈ g.battlefieldAndEmblems := by
            have hfold : ∀ (l : List GameObject) (acc : Array GameObject),
                src ∈ acc →
                src ∈ l.foldl (fun a o => if isCommandActiveCard o (g.baseCard o) then a.push o else a) acc := by
              intro l
              induction l with
              | nil => intro acc ha; exact ha
              | cons c rest ih =>
                intro acc ha
                apply ih
                dsimp only
                split
                · exact Array.mem_push.mpr (Or.inl ha)
                · exact ha
            unfold battlefieldAndEmblems
            have hsrcBf : src ∈ g.battlefield := Array.mem_toList_iff.mp hmem
            by_cases hc : (g.zoneObjects .command).isEmpty = true
            · simp only [hc, ↓reduceIte]; exact hsrcBf
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              rw [← Array.foldl_toList]
              exact hfold (g.zoneObjects .command).toList g.battlefield hsrcBf
          have hz := (hnoBfStatic src hmemBae).2.2 hcond.1
          omega
      simp only [hph, Array.any_empty, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        huntilTurn, hhoneAny, Bool.and_false, beq_self_eq_true, ite_self, Id.run, bind, pure]
      have hif : ∀ (r : (Int × Int) × Array Layer7cDepEntry)
          (f : (Int × Int) × Array Layer7cDepEntry → Int × Int),
          r = ((0, 0), #[]) → (if r.2.isEmpty then r.1 else f r) = (0, 0) := by
        rintro r f rfl; rfl
      refine hif _ (fun _ => _) ?_
      exact forIn_array_noop_id_l7 (g.boardStaticsCandidates staticHasModifyPT g.layerSummary)
        (((0 : Int), (0 : Int)), (#[] : Array Layer7cDepEntry)) _ (fun src hsrc => by
          have ⟨hpr, hst, _⟩ := hnoBfStatic src (boardStaticsCandidates_mem hsrc)
          simp only [hpr, hst, hnoCopy, Array.any_empty, Bool.or_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, ite_self, Array.isEmpty_empty, Bool.not_true]
          rfl)
  unfold snapshotPT snapshotPTAux
  simp only [hnotLki, Bool.false_eq_true, ↓reduceIte, Array.find?_empty, hchar, hart, hstat, addStats,
    Int.add_zero]

end Game
end Mtg.Engine
