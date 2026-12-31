import Mtg.Engine.Game.Layers.Layer6Helpers

/-!
# CR 613 Layer 6 Core Evaluator (`Layers.Layer6`)

Authoritative single-path Layer 6 evaluator (`evalLayer6Aux`, `evalLayer6Fast`,
`evalLayer6`) across keywords, static abilities, triggered abilities, ward costs,
activated abilities, and mana grants.
-/

namespace Mtg.Engine
namespace Game

inductive L6TsSource where
  | fixed (ts : Nat × Nat)
  | base
  | counter (k : CounterKind)
  | suspected
  | attachBase (att : GameObject)
  | peerBase (src : GameObject)
  | objEntry (emb : GameObject)
  | eff (eid : EffectId) (pos : Nat)
  | grantedOnTarget (inner : L6TsSource)
deriving Inhabited

structure Layer6BoardScan where
  attachedHostIds : Array ObjectId := #[]
  hasBoardBasicLandSet : Bool := false
  hasBoardStaticGrant : Bool := false
  hasPeerStaticOrStrip : Bool := false
  hasBoardStripOrGrant : Bool := false
  hasBoardKwDepL6 : Bool := false
  hasBoardAnyL6 : Bool := false
  hasBoardKwL6 : Bool := false
  oAttachments : Array GameObject := #[]
  emblems : Array GameObject := #[]
  gySources : Array GameObject := #[]

@[inline] def pushUniqMana (acc xs : Array ManaType) : Array ManaType :=
  xs.foldl (fun a t => if a.contains t then a else a.push t) acc

@[noinline] def evalLayer6LkiSnapshot (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (o : GameObject) : Layer6State :=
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

@[noinline] def scanLayer6Board (g : Game) (ls : LayerSummary)
    (bf cmds : Array GameObject) (mode : Layer6Mode) (o : GameObject)
    (isStackAb : Bool) : Layer6BoardScan := Id.run do
  if isStackAb then return {}
  let hasCopy := ls.hasCopy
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
  let mut gySrcs : Array GameObject := #[]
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
      let srcBc := g.fastBaseCard hasCopy src
      if !srcBc.staticAbilities.isEmpty then
        for ab in srcBc.staticAbilities do
          if let .continuous .. := ab then
            boardBasic := boardBasic || (checkBasic && staticIsExternalBasicLandSet 3 ab)
            boardAnyL6 := boardAnyL6 || staticAffectsAnyL6 ab
            boardKwL6 := boardKwL6 || staticAffectsKeywordsL6 ab
            boardGrant := boardGrant || staticTransitivelyGrants staticAffectsAnyL6 3 ab
            boardStripOrGrant := boardStripOrGrant || staticGrantsOrStripsStatic ab
            peerGrantOrStrip := peerGrantOrStrip ||
              ((!isAttachedHostStatic ab && staticGrantsOrStripsStatic ab) ||
                staticTransitivelyGrants staticGrantsOrStripsStatic 3 ab)
            boardKwDep := boardKwDep || (checkKwDep && isKwDepL6Static 3 ab)
          else if !o.isOnBattlefield && staticAffectsKeywordsL6 ab then
            boardAnyL6 := true
            boardKwL6 := true
  for emb in cmds do
    if !emb.printed.staticAbilities.isEmpty &&
        isCommandActiveCard emb (if hasCopy then g.baseCard emb else emb.printed) then
      embs := embs.push emb
      for ab in emb.printed.staticAbilities do
        if let .continuous .. := ab then
          boardBasic := boardBasic || (checkBasic && staticIsExternalBasicLandSet 3 ab)
          boardAnyL6 := boardAnyL6 || staticAffectsAnyL6 ab
          boardKwL6 := boardKwL6 || staticAffectsKeywordsL6 ab
          boardGrant := boardGrant || staticTransitivelyGrants staticAffectsAnyL6 3 ab
          boardStripOrGrant := boardStripOrGrant || staticGrantsOrStripsStatic ab
          peerGrantOrStrip := peerGrantOrStrip ||
            (staticGrantsOrStripsStatic ab ||
              staticTransitivelyGrants staticGrantsOrStripsStatic 3 ab)
          boardKwDep := boardKwDep || (checkKwDep && isKwDepL6Static 3 ab)
        else if !o.isOnBattlefield && staticAffectsKeywordsL6 ab then
          boardAnyL6 := true
          boardKwL6 := true
  -- Graveyard-active continuous Layer 6 static abilities (e.g. Anger, Ruling 2412,
  -- including CR 702.178b `Max speed —` graveyard-active grants).
  if o.isOnBattlefield then
    for pl in g.players do
      for oid in pl.graveyard do
        if let some gyObj := g.findObject? oid then
          if !gyObj.printed.staticAbilities.isEmpty then
            let mut added := false
            for ab in gyObj.printed.staticAbilities do
              if staticDirectlyOrTransitivelyMatches isGraveyardActiveL6Static 3 ab then
                if !added then
                  gySrcs := gySrcs.push gyObj
                  added := true
                if !boardAnyL6 && staticAffectsAnyL6 ab then
                  boardAnyL6 := true
                if !boardKwL6 && staticAffectsKeywordsL6 ab then
                  boardKwL6 := true
                if !boardStripOrGrant && staticGrantsOrStripsStatic ab then
                  boardStripOrGrant := true
  return {
    attachedHostIds := hostIds
    hasBoardBasicLandSet := boardBasic
    hasBoardStaticGrant := boardGrant
    hasPeerStaticOrStrip := peerGrantOrStrip
    hasBoardStripOrGrant := boardStripOrGrant
    hasBoardKwDepL6 := boardKwDep
    hasBoardAnyL6 := boardAnyL6
    hasBoardKwL6 := boardKwL6
    oAttachments := oAtts
    emblems := embs
    gySources := gySrcs
  }

def applyLayer6Removal (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (cur : Layer6State) : Layer6State :=
  match rem with
  | .none => cur
  | .loseIndestructible =>
    if isOnBf && trackKw then
      { cur with kw := cur.kw.filter (· != Keyword.indestructible) }
    else cur
  | .loseKeywords ks =>
    if trackKw then
      let kwMatchesRemoved (removed k : KeywordAbility) : Bool :=
        match removed, k with
        | .hexproof none, .hexproof _ => true
        | .protection .any, .protection _ => true
        | .landwalk p1, .landwalk p2 => p1 == .all #[] || p1 == p2
        | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
        | .disguise c1, .disguise c2 => c1.items.isEmpty || c1 == c2
        | .outlast c1, .outlast c2 => c1.items.isEmpty || c1 == c2
        | .blitz c1, .blitz c2 => c1.items.isEmpty || c1 == c2
        | .reinforce n1? c1, .reinforce n2? c2 =>
          (n1?.isNone && c1.items.isEmpty) || (n1? == n2? && (c1.items.isEmpty || c1 == c2))
        | .transfigure c1, .transfigure c2 => c1.items.isEmpty || c1 == c2
        | .transmute c1, .transmute c2 => c1.items.isEmpty || c1 == c2
        | .scavenge c1, .scavenge c2 => c1.items.isEmpty || c1 == c2
        | .entwine c1, .entwine c2 => c1.items.isEmpty || c1 == c2
        | .escalate c1, .escalate c2 => c1.items.isEmpty || c1 == c2
        | .buyback c1, .buyback c2 => c1.items.isEmpty || c1 == c2
        | .recover c1, .recover c2 => c1.items.isEmpty || c1 == c2
        | .fortify c1, .fortify c2 => c1.items.isEmpty || c1 == c2
        | .auraSwap c1, .auraSwap c2 => c1.items.isEmpty || c1 == c2
        | .freerunning c1, .freerunning c2 => c1.items.isEmpty || c1 == c2
        | .surge c1, .surge c2 => c1.items.isEmpty || c1 == c2
        | .offspring c1, .offspring c2 => c1.items.isEmpty || c1 == c2
        | .prowl c1, .prowl c2 => c1.items.isEmpty || c1 == c2
        | .emerge c1 q1?, .emerge c2 q2? =>
          (c1.items.isEmpty && q1?.isNone) || (q1? == q2? && (c1.items.isEmpty || c1 == c2))
        | a, b => a == b
      { cur with
        kw := cur.kw.filter (fun k => !ks.any (fun r => kwMatchesRemoved r k))
        wards :=
          cur.wards.filter (fun cs =>
            !ks.any (fun r => kwMatchesRemoved r (.ward cs)))
        offspringInstances :=
          cur.offspringInstances.filter (fun (_, cs) =>
            !ks.any (fun r => kwMatchesRemoved r (.offspring cs))) }
    else cur
  | .all => { strippedAllAbilities := true }

@[noinline] def applyLayer6Entry (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (staticTsOf : Layer6UnifiedEntry → Nat × Nat)
    (cur : Layer6State) (e : Layer6UnifiedEntry) : Layer6State :=
  let base : Layer6State := applyLayer6Removal trackKw isOnBf e.rem cur
  let nextGranted :=
    if e.setsGrantedIdx then base.activeGrantedIdx.push e.idx else base.activeGrantedIdx
  let nextEnch := e.enchantRestrictionOverride?.orElse (fun _ => base.enchantRestrictionOverride?)
  let nextKeepProt :=
    match e.keepProtSrc? with
    | some pair => base.keepProtectionSourceAuras.push pair
    | none => base.keepProtectionSourceAuras
  let addedStatics : Array (StaticAbility × (Nat × Nat)) :=
    if mode == .keywords || e.addStaticsRaw.isEmpty then #[]
    else e.addStaticsRaw.map (·, staticTsOf e)
  if mode == .keywords then
    { retainsBase := base.retainsBase
      activeGrantedIdx := nextGranted
      kw := KeywordAbility.merge base.kw e.addKw
      activated := base.activated ++ e.addActivated
      enchantRestrictionOverride? := nextEnch
      keepProtectionSourceAuras := nextKeepProt
      offspringInstances := base.offspringInstances ++ e.addOffspringInstances
      strippedAllAbilities := base.strippedAllAbilities }
  else if mode == .statics then
    { retainsBase := base.retainsBase
      activeGrantedIdx := nextGranted
      kw := if trackKw then KeywordAbility.merge base.kw e.addKw else base.kw
      staticsWithTs := base.staticsWithTs ++ addedStatics
      activated := if trackKw then base.activated ++ e.addActivated else base.activated
      enchantRestrictionOverride? := nextEnch
      keepProtectionSourceAuras := nextKeepProt
      offspringInstances :=
        if trackKw then base.offspringInstances ++ e.addOffspringInstances else base.offspringInstances
      strippedAllAbilities := base.strippedAllAbilities }
  else
    let nextTrigEnvs : Array (Array (VarId × StepOutcome)) :=
      if base.triggerEnvs.isEmpty && e.addTriggerEnvs.isEmpty then #[]
      else
        let padBase :=
          if base.triggerEnvs.size == base.triggers.size then base.triggerEnvs
          else Array.replicate base.triggers.size #[]
        let padAdd :=
          if e.addTriggerEnvs.size == e.addTriggers.size then e.addTriggerEnvs
          else Array.replicate e.addTriggers.size #[]
        padBase ++ padAdd
    let nextTrigGrantors : Array (Option ObjectId) :=
      if base.triggerGrantors.isEmpty && e.addTriggerGrantors.isEmpty then #[]
      else
        let padBase :=
          if base.triggerGrantors.size == base.triggers.size then base.triggerGrantors
          else Array.replicate base.triggers.size none
        let padAdd :=
          if e.addTriggerGrantors.size == e.addTriggers.size then e.addTriggerGrantors
          else Array.replicate e.addTriggers.size none
        padBase ++ padAdd
    let nextActGrantors : Array (Option ObjectId) :=
      if base.activatedGrantors.isEmpty && e.addActivatedGrantors.isEmpty then #[]
      else
        let padBase :=
          if base.activatedGrantors.size == base.activated.size then base.activatedGrantors
          else Array.replicate base.activated.size none
        let padAdd :=
          if e.addActivatedGrantors.size == e.addActivated.size then e.addActivatedGrantors
          else Array.replicate e.addActivated.size none
        padBase ++ padAdd
    { retainsBase := base.retainsBase
      retainsLandMana := base.retainsLandMana
      activeGrantedIdx := nextGranted
      kw := KeywordAbility.merge base.kw e.addKw
      staticsWithTs := base.staticsWithTs ++ addedStatics
      triggers := base.triggers ++ e.addTriggers
      triggerEnvs := nextTrigEnvs
      triggerGrantors := nextTrigGrantors
      activated := base.activated ++ e.addActivated
      activatedGrantors := nextActGrantors
      ironFistCount := base.ironFistCount + e.addIronFist
      manaGrants := pushUniqMana base.manaGrants e.addMana
      lanternGrant := base.lanternGrant || e.addLantern
      colorlessGrant := base.colorlessGrant || e.addColorlessGrant
      enchantRestrictionOverride? := nextEnch
      keepProtectionSourceAuras := nextKeepProt
      offspringInstances := base.offspringInstances ++ e.addOffspringInstances
      strippedAllAbilities := base.strippedAllAbilities }

@[noinline] private def resolveGrantedProtectionKw (g : Game) (eid : EffectId)
    (d : EffectDuration) (kws : Array KeywordAbility) : Array KeywordAbility :=
  if kws.any isSourceBoundProtection then
    let durSrcId? : Option ObjectId :=
      match d with
      | .whileSourceOnBattlefield sid
      | .whileTapped sid
      | .whileAttached sid _
      | .untilSourceLeaves sid
      | .whileSourceHasCounter sid _
      | .whileControlledBy sid _
      | .whileInZone sid _ => some sid
      | _ => none
    let grantorId? : Option ObjectId :=
      ((g.effectCreatedInfo? eid).bind (fun (_, c) => oneShotCauseSourceId? c)).orElse
        (fun _ => durSrcId?)
    match grantorId?.bind g.damageSourceById? with
    | some grantor =>
      let grantorCmdId? : Option ColorSet :=
        (g.controllerOf grantor |>.getD grantor.owner |> g.findPlayer?).bind fun pl =>
          if pl.hasCommander then some pl.commanderColorIdentity else none
      resolveProtectionKeywords grantor kws (dropUnchosen := true) (cmdId? := grantorCmdId?)
    | none => kws.filter (!isSourceBoundProtection ·)
  else kws

@[noinline] def extractManaTypesFromActivated (acts : Array ActivatedAbility) :
    Array ManaType :=
  acts.foldl (fun ms act =>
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

/-- Build a `ContinuousModification` granting all printed abilities following `Backup`
(CR 702.165a; only printed abilities per CR 702.165c). -/
private def backupGrantedMod (abs : Array GrantedAbility) : ContinuousModification :=
  let kws := abs.filterMap fun | .keyword k => some k | _ => none
  let acts := abs.filterMap fun | .activated a => some a | _ => none
  let trigs := abs.filterMap fun | .triggered t => some t | _ => none
  let stats := abs.filterMap fun | .static s => some s | _ => none
  let mods : Array ContinuousModification := #[]
  let mods := if kws.isEmpty then mods else mods.push (.grantKeywords kws)
  let mods := if acts.isEmpty then mods else mods.push (.grantActivated acts)
  let mods := if trigs.isEmpty then mods else mods.push (.grantTriggered trigs)
  let mods := if stats.isEmpty then mods else mods.push (.grantStatic stats)
  match mods.toList with
  | [] => .all #[]
  | [m] => m
  | _ => .all mods

/-- Synthesize CR 702.165a Backup ETB triggered abilities for each `.counted .backup n` keyword on `o`. -/
def backupTriggersFor (bc : CardDef) (oTcs : Array TextChange)
    (ks : Array KeywordAbility) : Array TriggeredAbility :=
  let counts := ks.filterMap fun | .counted .backup n => some n | _ => none
  if counts.isEmpty then #[]
  else
    let rawFollow := bc.backupFollowingAbilities
    let follow :=
      if oTcs.isEmpty then rawFollow
      else rawFollow.map (HasTextChange.applyTextChanges oTcs)
    let grantInstr : Instruction :=
      if follow.isEmpty then .noop
      else
        .ifCond (.exists (.filter (.target 0) (.otherThan .this)))
          (.installEffect (.applyContinuous .untilEndOfTurn (.target 0) (backupGrantedMod follow)))
          .noop
    counts.map fun n => {
      word := .when
      pattern := .thisEnters
      isBackup := true
      effect := {
        targets := TargetSpec.single { domain := .object .battlefield (.hasType .creature) }
        body := .seq #[
          .permanent (.modifyCounters (.put .plusOnePlusOne (.const n)) (.target 0)),
          grantInstr
        ]
      }
    }

def staticHasCantHaveKeywords (ab : StaticAbility) : Bool :=
  match ab with
  | .ruleModifying _ rule =>
    rule.flatten.any fun
      | .game (.cantHaveKeywords _ kws) => !kws.isEmpty
      | _ => false
  | _ => false

@[inline] def castForEvokeFast (g : Game) (id : ObjectId) : Bool :=
  let ix := g.stateIndex
  if ix.indexedEventsSize == g.events.size && !ix.hasEvokeCast then false
  else GameEvent.castForEvoke g.events id

@[inline] def castForBlitzFast (g : Game) (id : ObjectId) : Bool :=
  let ix := g.stateIndex
  if ix.indexedEventsSize == g.events.size && !ix.hasBlitzCast then false
  else GameEvent.castForBlitz g.events id

@[inline] def castForDashFast (g : Game) (id : ObjectId) : Bool :=
  let ix := g.stateIndex
  if ix.indexedEventsSize == g.events.size && !ix.hasDashCast then false
  else GameEvent.castForDash g.events id

/-- Keywords forbidden on `o` by active `GameRule.cantHaveKeywords` or battlefield/emblem
static `StaticGameRule.cantHaveKeywords` rules (CR 101.2 / 114.4 / 613.1f, e.g. Arcane Lighthouse
or Layer-6 granted static rules such as CR 702.186 `∞`). -/
def cantHaveForbiddenKeywords (g : Game)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (o : GameObject) : Array KeywordAbility := Id.run do
  if !o.isOnBattlefield then return #[]
  let ls := g.layerSummary
  let mut out : Array KeywordAbility := #[]
  if ls.hasCantHaveKeywords then
    for (_, s) in g.activeEffects do
      match s with
      | .gameRule (.cantHaveKeywords ctrl sc kws) d =>
        if !kws.isEmpty && g.durationActive d then
          let dummySrc : GameObject :=
            { (default : GameObject) with id := noSourceSentinelId, owner := ctrl, controller := some ctrl }
          if g.matchesStaticScopeL5 dummySrc ctrl o sc then
            out := out ++ kws
      | _ => pure ()
  let hasGranted := ls.hasGrantedStaticAbilities
  let hasCopy := ls.hasCopy
  let bf := g.battlefield
  let cmds := g.zoneObjects .command
  let mut boardMayGrantCantHave := hasGranted
  let mut directBfSrcs : Array GameObject := #[]
  for p in bf do
    if !p.status.faceDown then
      let pBc := g.fastBaseCard hasCopy p
      if !pBc.staticAbilities.isEmpty then
        if !boardMayGrantCantHave &&
            pBc.staticAbilities.any (staticTransitivelyGrants staticHasCantHaveKeywords 3) then
          boardMayGrantCantHave := true
        else if !boardMayGrantCantHave && pBc.staticAbilities.any staticHasCantHaveKeywords then
          directBfSrcs := directBfSrcs.push p
  let mut embSrcs : Array GameObject := #[]
  for emb in cmds do
    if !emb.printed.staticAbilities.isEmpty &&
        isCommandActiveCard emb (if hasCopy then g.baseCard emb else emb.printed) then
      embSrcs := embSrcs.push emb
      if !boardMayGrantCantHave &&
          emb.printed.staticAbilities.any (staticTransitivelyGrants staticHasCantHaveKeywords 3) then
        boardMayGrantCantHave := true
  let bfToScan := if boardMayGrantCantHave then bf else directBfSrcs
  for src in bfToScan do
    let sas :=
      match peerStaticsOf? with
      | some f => f src
      | none =>
        if src.status.faceDown then #[]
        else (g.fastBaseCard hasCopy src).staticAbilities
    if !sas.isEmpty then
      let srcCtrl := (g.controllerOf src).getD src.owner
      for ab in sas do
        match ab with
        | .ruleModifying cond? rule =>
          for r in rule.flatten do
            match r with
            | .game (.cantHaveKeywords sc kws) =>
              if !kws.isEmpty && cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c) &&
                  g.matchesStaticScopeL5 src srcCtrl o sc then
                out := out ++ kws
            | _ => pure ()
        | _ => pure ()
  for emb in embSrcs do
    let embStatics :=
      if emb.printed.staticAbilities.any (staticTransitivelyGrants staticHasCantHaveKeywords 3) then
        match peerStaticsOf? with
        | some f => f emb
        | none => emb.printed.staticAbilities
      else emb.printed.staticAbilities
    let srcCtrl := (g.controllerOf emb).getD emb.owner
    for ab in embStatics do
      match ab with
      | .ruleModifying cond? rule =>
        for r in rule.flatten do
          match r with
          | .game (.cantHaveKeywords sc kws) =>
            if !kws.isEmpty && cond?.all (fun c => g.evalStaticCondL5 emb srcCtrl c) &&
                g.matchesStaticScopeL5 emb srcCtrl o sc then
              out := out ++ kws
          | _ => pure ()
      | _ => pure ()
  return out

/-- Compute the CR 702.175a–b Offspring ETB triggered abilities for battlefield permanent `o`
by pairing and consuming each paid cast-time `OffspringOrigin` against a distinct surviving
`(origin, cost)` pair in `st.offspringInstances` (CR 702.175b / Ruling 9371: each instance
triggers only from payments made for that exact printed occurrence or grant source, never
from a distinct unpaid instance — even one with an identical cost — or a battlefield grant). -/
@[noinline] def offspringTriggersFor (g : Game) (o : GameObject)
    (surviving : Array (OffspringOrigin × CostSpec)) : Array TriggeredAbility :=
  if o.isOnBattlefield && !o.isLkiSnapshot && !surviving.isEmpty then
    let paid := GameEvent.paidOffspringOrigins g.events o.id
    if paid.isEmpty then #[]
    else
      let (_, matched) := paid.foldl (fun (pool, cnt) orig =>
        match pool.findIdx? (fun (oOrig, _) => oOrig == orig) with
        | some i => (pool.eraseIdxIfInBounds i, cnt + 1)
        | none => (pool, cnt)) (surviving, 0)
      if matched == 0 then #[]
      else match (KeywordAbility.expand (.offspring {})).triggeredAbilities[0]? with
        | some tr => Array.replicate matched tr
        | none => #[]
  else #[]

@[noinline] def finalizeLayer6State (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility) := none)
    (st : Layer6State) : Layer6State :=
  let st :=
    if trackKw && o.isOnBattlefield && !st.kw.isEmpty then
      let forbidden := cantHaveForbiddenKeywords g peerStaticsOf? o
      if forbidden.isEmpty then st
      else applyLayer6Removal true true (.loseKeywords forbidden) st
    else st
  if mode == .statics && !trackKw then st
  else if mode != .full then
    let kwEq :=
      if st.kw.any (fun | .equip .. => true | _ => false) then
        (KeywordAbility.expandAll st.kw).activatedAbilities.filter (·.isEquip)
      else #[]
    { st with
      activated := if kwEq.isEmpty then st.activated else st.activated ++ kwEq
      wards := KeywordAbility.wardCosts st.kw }
  else
    let baseTrigs : Array TriggeredAbility :=
      if !st.retainsBase || bc.triggeredAbilities.isEmpty then #[]
      else
        let hasAnchorChoice :=
          bc.staticAbilities.any fun ab =>
            ab.anyReplacement fun _ spec =>
              match spec with
              | .asEntersChoose (.namedAnchors _) => true
              | _ => false
        let rawPrintedTrigs :=
          if hasAnchorChoice then
            bc.triggeredAbilities.filter fun ab =>
              match ab.effect.body with
              | .ifCond (.exists (.filter .this (.chosenAnchorIs anchor))) _ _ =>
                o.status.chosenAnchor == some anchor
              | _ => true
          else bc.triggeredAbilities
        if oTcs.isEmpty then rawPrintedTrigs
        else rawPrintedTrigs.map (TextChange.applyTriggeredAbility oTcs)
    let impTrig : Array TriggeredAbility :=
      if st.kw.any (fun | .impending .. => true | _ => false) then
        #[TriggeredAbility.impendingEndStep]
      else #[]
    let grantedEvokeTrig : Array TriggeredAbility :=
      if o.isOnBattlefield && !o.isLkiSnapshot && st.retainsBase &&
          !st.kw.any (fun | .evoke _ => true | _ => false) &&
          castForEvokeFast g o.id then
        (KeywordAbility.expand (.evoke {})).triggeredAbilities
      else #[]
    let offspringTrigs : Array TriggeredAbility :=
      offspringTriggersFor g o st.offspringInstances
    let kwTrigs := expandedKeywordTriggers st.kw ++ backupTriggersFor bc oTcs st.kw ++ grantedEvokeTrig ++ offspringTrigs
    let baseOwnAct : Array ActivatedAbility :=
      if !st.retainsBase || bc.activatedAbilities.isEmpty then #[]
      else if oTcs.isEmpty then bc.activatedAbilities
      else bc.activatedAbilities.map (TextChange.applyActivatedAbility oTcs)
    let kwActRaw :=
      if st.kw.isEmpty then #[]
      else (KeywordAbility.expandAll st.kw).activatedAbilities
    let kwAct :=
      if baseOwnAct.isEmpty then kwActRaw
      else kwActRaw.filter fun ab => !baseOwnAct.contains ab
    let baseLandMana : Array ActivatedAbility :=
      if !st.retainsLandMana then #[]
      else if baseOwnAct.isEmpty then intrinsicLandMana
      else intrinsicLandMana.filter fun ab => !baseOwnAct.contains ab
    let prefixTrigs := baseTrigs ++ impTrig ++ kwTrigs
    let finalTrigEnvs : Array (Array (VarId × StepOutcome)) :=
      if st.triggerEnvs.isEmpty then #[]
      else Array.replicate prefixTrigs.size #[] ++ st.triggerEnvs
    let finalTrigGrantors : Array (Option ObjectId) :=
      if st.triggerGrantors.isEmpty then #[]
      else Array.replicate prefixTrigs.size none ++ st.triggerGrantors
    let prefixActs := baseOwnAct ++ kwAct ++ baseLandMana
    let finalActGrantors : Array (Option ObjectId) :=
      if st.activatedGrantors.isEmpty then #[]
      else Array.replicate prefixActs.size none ++ st.activatedGrantors
    { st with
      triggers := prefixTrigs ++ st.triggers
      triggerEnvs := finalTrigEnvs
      triggerGrantors := finalTrigGrantors
      activated := prefixActs ++ st.activated
      activatedGrantors := finalActGrantors
      wards := KeywordAbility.wardCosts st.kw
      prowessCount := KeywordAbility.prowessCount st.kw }

def evalLayer6Loop
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (applyStep : Layer6State → Layer6UnifiedEntry → Layer6State) :
    Nat → Array Layer6UnifiedEntry → Layer6State → Layer6State
  | 0, _, cur => cur
  | fuel + 1, rem, cur =>
    let applicable := rem.filter (fun e => entryApplies cur e)
    if hne : 0 < applicable.size then
      let dependsOn (a b : Layer6UnifiedEntry) : Bool :=
        a.idx != b.idx &&
          entryApplies cur a != entryApplies (applyStep cur b) a
      let chosen :=
        (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
      evalLayer6Loop entryApplies applyStep fuel
        (rem.filter (fun e => e.idx != chosen.idx)) (applyStep cur chosen)
    else cur

def resolveL6Ts (g : Game) (o : GameObject) (oObjTs baseTs : Nat × Nat) :
    L6TsSource → Nat × Nat
  | .fixed t => t
  | .base => baseTs
  | .counter k => g.counterTimestamp o.id k
  | .suspected => g.suspectedTimestamp o.id
  | .attachBase att => maxTs (g.attachmentTimestamp att o.id) (g.baseCardWithTs att).2
  | .peerBase peer => (g.baseCardWithTs peer).2
  | .objEntry emb => g.objectEntryTimestamp emb
  | .eff eid pos => g.effectTimestamp eid pos
  | .grantedOnTarget inner => maxTs oObjTs (resolveL6Ts g o oObjTs baseTs inner)

def runLayer6Entries (needStaticsTs : Bool) (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (oObjTs : Unit → Nat × Nat) (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (pending : Array (L6TsSource × Layer6UnifiedEntry))
    (initState : Layer6State) : Layer6State :=
  if pending.isEmpty then finalize initState
  else if h1 : pending.size == 1 && !needStaticsTs then
    have h0 : 0 < pending.size := by
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      omega
    let e := (pending[0]'h0).2
    let applyFast := applyLayer6Entry mode trackKw isOnBf (fun _ => (0, 0))
    if entryApplies initState e then finalize (applyFast initState e)
    else finalize initState
  else
    let objTs := oObjTs ()
    let resolveTs := mkResolveTs objTs
    let raw : Array Layer6UnifiedEntry := pending.map fun (src, e) =>
      { e with ts := resolveTs src }
    let entryLt (a b : Layer6UnifiedEntry) : Bool :=
      if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
      else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
      else a.idx < b.idx
    let sorted :=
      if raw.size < 2 then raw
      else if raw.size == 2 then
        match raw[0]?, raw[1]? with
        | some a, some b => if entryLt b a then #[b, a] else #[a, b]
        | _, _ => raw
      else raw.qsort entryLt
    let staticTsOf : Layer6UnifiedEntry → Nat × Nat :=
      if needStaticsTs then fun e => maxTs objTs e.ts else fun _ => (0, 0)
    let applyStep := applyLayer6Entry mode trackKw isOnBf staticTsOf
    finalize (evalLayer6Loop entryApplies applyStep sorted.size sorted initState)

structure Layer6Prepared where
  trackKw : Bool
  oTcs : Array TextChange
  oIsCreature : Bool
  l4Subtypes : Array CardSubtype
  isMaskedOrStripped : Bool
  intrinsicLandMana : Array ActivatedAbility
  mappedOwnStatics : Array StaticAbility
  peerStaticsOf : GameObject → Array StaticAbility
  pending : Array (L6TsSource × Layer6UnifiedEntry)

def layer6EntryApplies (g : Game) (o : GameObject) (oIsCreature : Bool)
    (l4Subtypes : Array CardSubtype) (cur : Layer6State) (e : Layer6UnifiedEntry) : Bool :=
  let scopeMatches : Bool :=
    match e.scope with
    | .objects ids => ids.contains o.id
    | .creaturesControlledBy p => oIsCreature && g.controlledBy o p
    | .creaturesWithout kw =>
      oIsCreature && kw.any (fun k => !cur.kw.contains k)
    | .permanentsOfSubtype p s => o.isOnBattlefield && g.controlledBy o p && l4Subtypes.contains s
    | .chooseColorCommander _ => false
  (!e.requiresRetainsBase || cur.retainsBase) &&
  (match e.requiresGrantedIdx? with
   | some gi => cur.activeGrantedIdx.contains gi
   | none => true) &&
  (match e.kwDepCheck? with | some f => f cur.kw cur.retainsBase cur.activated cur.wards | none => true) &&
  scopeMatches

def mkLayer6InitState (mode : Layer6Mode) (trackKw : Bool) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (isMaskedOrStripped : Bool)
    (initBaseTs : Nat × Nat) : Layer6State :=
  let isFull := mode == .full
  let isKwMode := mode == .keywords
  if isMaskedOrStripped then
    -- CR 702.168b / 708.2: A face-down Disguise spell on the stack has `ward {2}` among its
    -- Layer-6 characteristics (and copiable values). On the battlefield, `evalLayer6SelfPending`
    -- adds `ward {2}` at `.base` so later Layer-6 ability removal strips it cleanly.
    let stackWard : Array KeywordAbility :=
      if o.zone == .stack && isFaceDownMasked o && o.status.faceDownWard && trackKw then
        #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))]
      else #[]
    { retainsLandMana := isFull && !intrinsicLandMana.isEmpty
      kw := stackWard }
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
    { retainsBase := true
      retainsLandMana := isFull && !intrinsicLandMana.isEmpty
      kw := printedKw
      staticsWithTs :=
        if isKwMode || mappedOwnStatics.isEmpty then #[]
        else mappedOwnStatics.map (·, initBaseTs)
      offspringInstances := extractOffspringInstances OffspringOrigin.printed printedKw }

@[noinline] def appendLayer6BoardPending (g : Game) (hasCopy : Bool)
    (bf : Array GameObject) (mode : Layer6Mode) (o : GameObject) (trackKw : Bool)
    (scan : Layer6BoardScan) (srcRelPred : StaticAbility → Bool)
    (hasStaticEff hasAnyStaticGrant : Bool)
    (peerKwOf : GameObject → Array KeywordAbility)
    (peerHasKwExtra : GameObject → KeywordTag → Bool)
    (peerStaticsWithTs : GameObject → Array (StaticAbility × (Nat × Nat)))
    (peerStaticsOf : GameObject → Array StaticAbility)
    (pushDeltaObj : Array (L6TsSource × Layer6UnifiedEntry) → L6TsSource → Layer6Delta →
      Array (L6TsSource × Layer6UnifiedEntry))
    (pending0 : Array (L6TsSource × Layer6UnifiedEntry))
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false)
    (l4AppliedPeerStatics : Array (ObjectId × StaticAbility) := #[]) :
    Array (L6TsSource × Layer6UnifiedEntry) := Id.run do
  let mut pending := pending0
  let attachedHostIds := scan.attachedHostIds
  let hasBoardBasicLandSet := scan.hasBoardBasicLandSet
  let hasPeerStaticOrStrip := scan.hasPeerStaticOrStrip
  let oAttachments := scan.oAttachments
  let emblems := scan.emblems
  let globalSimple := !hasStaticEff && !hasBoardBasicLandSet && !hasPeerStaticOrStrip
  if o.isOnBattlefield then
    -- 2. Attached Auras and Equipment at CR 613.7a / 613.7e timestamp (`max(attachmentTs, abTs)`).
    for att in oAttachments do
      let attBc := g.fastBaseCard hasCopy att
      let attSkip :=
        !hasAnyStaticGrant &&
          (att.status.faceDown || attBc.staticAbilities.isEmpty ||
            !attBc.staticAbilities.any srcRelPred)
      if !attSkip then
        let attCtrl := g.controllerOf att |>.getD att.owner
        let attIsRoom := (if hasCopy then g.copiableValues att else att.printed).isRoomCard
        let attSimple := globalSimple && !att.status.faceDown && !attIsRoom &&
          !attachedHostIds.contains att.id && !attBc.staticAbilities.any (staticIsBasicLandSet 3)
        if attSimple then
          let attTcs := g.evalLayer3 att
          let mut abIdx : Nat := 0
          for ab0 in attBc.staticAbilities do
            if srcRelPred ab0 then
              let ab := if attTcs.isEmpty then ab0 else TextChange.applyStaticAbility attTcs ab0
              if let some d := g.extractContinuousL6 att attCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy then
                pending := pushDeltaObj pending (.attachBase att) { d with staticAbIdx := abIdx }
            abIdx := abIdx + 1
        else
          let attStatics := peerStaticsWithTs att
          if !attStatics.isEmpty then
            let attAttachTs := g.attachmentTimestamp att o.id
            let mut abIdx : Nat := 0
            for (ab, abTs) in attStatics do
              if srcRelPred ab then
                if let some d := g.extractContinuousL6 att attCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy then
                  pending := pushDeltaObj pending (.fixed (maxTs attAttachTs abTs)) { d with staticAbIdx := abIdx }
              abIdx := abIdx + 1
    -- 3. Peer battlefield permanents and command-zone emblems (CR 114.4 / 613.7a / 613.7d).
    for src in bf do
      if src.id != o.id && src.attachedTo != some o.id then
        let srcBc := g.fastBaseCard hasCopy src
        let srcSkip :=
          !hasAnyStaticGrant &&
            (src.status.faceDown || srcBc.staticAbilities.isEmpty ||
              !srcBc.staticAbilities.any (fun ab => !isAttachedHostStatic ab && srcRelPred ab))
        if !srcSkip then
          let srcCtrl := g.controllerOf src |>.getD src.owner
          let srcIsRoom := (if hasCopy then g.copiableValues src else src.printed).isRoomCard
          let srcSimple := globalSimple && !src.status.faceDown && !srcIsRoom &&
            !attachedHostIds.contains src.id && !srcBc.staticAbilities.any (staticIsBasicLandSet 3)
          if srcSimple then
            let srcTcs := g.evalLayer3 src
            let mut abIdx : Nat := 0
            for ab0 in srcBc.staticAbilities do
              if !isAttachedHostStatic ab0 && srcRelPred ab0 then
                let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
                let forceL4 := l4AppliedPeerStatics.contains (src.id, ab)
                if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy forceL4 then
                  pending := pushDeltaObj pending (.peerBase src) { d with staticAbIdx := abIdx }
              abIdx := abIdx + 1
          else
            let srcStatics := peerStaticsWithTs src
            let mut abIdx : Nat := 0
            for (ab, abTs) in srcStatics do
              if srcRelPred ab then
                let forceL4 := l4AppliedPeerStatics.contains (src.id, ab)
                if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy forceL4 then
                  pending := pushDeltaObj pending (.fixed abTs) { d with staticAbIdx := abIdx }
              abIdx := abIdx + 1
    for emb in emblems do
      let embStatics :=
        if emb.printed.staticAbilities.any (staticTransitivelyGrants srcRelPred 3) then
          peerStaticsOf emb
        else emb.printed.staticAbilities
      if embStatics.any srcRelPred then
        let srcCtrl := g.controllerOf emb |>.getD emb.owner
        let mut abIdx : Nat := 0
        for ab in embStatics do
          if srcRelPred ab then
            let forceL4 := l4AppliedPeerStatics.contains (emb.id, ab)
            if let some d := g.extractContinuousL6 emb srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy forceL4 then
              pending := pushDeltaObj pending (.objEntry emb) { d with staticAbIdx := abIdx }
          abIdx := abIdx + 1
    -- 3a. Graveyard-active continuous Layer 6 statics (e.g. Anger, Ruling 2412,
    -- plus CR 702.178b `Max speed —` graveyard-active grants) at graveyard-entry timestamp.
    for gyObj in scan.gySources do
      let gyStatics :=
        if gyObj.printed.staticAbilities.any (staticTransitivelyGrants isGraveyardActiveL6Static 3) then
          peerStaticsOf gyObj
        else gyObj.printed.staticAbilities
      if gyStatics.any (fun ab => isGraveyardActiveL6Static ab && srcRelPred ab) then
        let srcCtrl := gyObj.owner
        let mut abIdx : Nat := 0
        for ab in gyStatics do
          if isGraveyardActiveL6Static ab && srcRelPred ab then
            if let some d := g.extractContinuousL6 gyObj srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy then
              pending := pushDeltaObj pending (.objEntry gyObj) { d with staticAbIdx := abIdx }
          abIdx := abIdx + 1
  else
    -- 3b. Non-battlefield non-stack-ability objects receiving abilities from battlefield
    -- statics and command-zone emblems, preserving granted timestamps (CR 114.4 / 613.7a).
    let zk := o.zone.kind
    for src in bf do
      let srcBc := g.fastBaseCard hasCopy src
      let srcSkip :=
        !hasAnyStaticGrant &&
          (src.status.faceDown || srcBc.staticAbilities.isEmpty ||
            !srcBc.staticAbilities.any (fun ab => staticMayAffectZone zk ab && srcRelPred ab))
      if !srcSkip then
        let srcCtrl := g.controllerOf src |>.getD src.owner
        let srcIsRoom := (if hasCopy then g.copiableValues src else src.printed).isRoomCard
        let srcSimple := globalSimple && !src.status.faceDown && !srcIsRoom &&
          !attachedHostIds.contains src.id && !srcBc.staticAbilities.any (staticIsBasicLandSet 3)
        if srcSimple then
          let srcTcs := g.evalLayer3 src
          let mut abIdx : Nat := 0
          for ab0 in srcBc.staticAbilities do
            if staticMayAffectZone zk ab0 && srcRelPred ab0 then
              let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
              if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                pending := pushDeltaObj pending (.peerBase src) { d with staticAbIdx := abIdx }
            abIdx := abIdx + 1
        else
          let srcStatics := peerStaticsWithTs src
          let mut abIdx : Nat := 0
          for (ab, abTs) in srcStatics do
            if staticMayAffectZone zk ab && srcRelPred ab then
              if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                pending := pushDeltaObj pending (.fixed abTs) { d with staticAbIdx := abIdx }
            abIdx := abIdx + 1
    for emb in emblems do
      let embStatics :=
        if emb.printed.staticAbilities.any (staticTransitivelyGrants (fun ab => staticMayAffectZone zk ab && srcRelPred ab) 3) then
          peerStaticsOf emb
        else emb.printed.staticAbilities
      if embStatics.any (fun ab => staticMayAffectZone zk ab && srcRelPred ab) then
        let srcCtrl := g.controllerOf emb |>.getD emb.owner
        let mut abIdx : Nat := 0
        for ab in embStatics do
          if staticMayAffectZone zk ab && srcRelPred ab then
            if let some d := g.extractContinuousL6 emb srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
              pending := pushDeltaObj pending (.objEntry emb) { d with staticAbIdx := abIdx }
          abIdx := abIdx + 1
  return pending

@[noinline] def appendLayer6EffectsPending (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (ctrl? : Option PlayerId) (mode : Layer6Mode)
    (isFull isKwMode trackKw isStackAb : Bool)
    (srcRelPred : StaticAbility → Bool)
    (peerKwOf : GameObject → Array KeywordAbility)
    (peerHasKwExtra : GameObject → KeywordTag → Bool)
    (peerStaticsOf : GameObject → Array StaticAbility)
    (grantedColorlessTwoAct : ActivatedAbility)
    (pushDeltaGranted : Array (L6TsSource × Layer6UnifiedEntry) → L6TsSource → Layer6Delta →
      Nat → Array (L6TsSource × Layer6UnifiedEntry))
    (pending0 : Array (L6TsSource × Layer6UnifiedEntry))
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    Array (L6TsSource × Layer6UnifiedEntry) := Id.run do
  let mut pending := pending0
  for h : pos in [0:g.activeEffects.size] do
    let (eid, s) := g.activeEffects[pos]'h.upper
    match s with
    | .layered sc (.abilities add rem) d =>
      let staticGrantActive : Bool :=
        add.staticGrantPersist ||
        match add.staticGrantSource? with
        | none => true
        | some (srcId, caster) =>
          match g.findObject? srcId with
          | none => false
          | some src =>
            src.isOnBattlefield &&
              let srcCtrl := g.controllerOf src |>.getD src.owner
              (peerStaticsOf src).any fun ab =>
                match ab with
                | .ruleModifying cond? rule =>
                  cond?.all (fun c =>
                    g.evalStaticCondL5 src srcCtrl c (fun _ => true) none (some peerKwOf) none (some peerHasKwExtra)) &&
                    rule.flatten.any fun
                      | .play (.grantKeywordToSpells who _ kw false _ duringYourTurnOnly _ _ _ _ costEqualManaCost _) =>
                        (!duringYourTurnOnly || g.isOnActiveTeam srcCtrl) &&
                          g.matchStaticPlayerFilterL5 src srcCtrl who caster (fun _ => true) none (some peerKwOf) none (some peerHasKwExtra) &&
                          (add.keywords.contains kw ||
                            (costEqualManaCost &&
                              match kw with
                              | .replicate _ => add.keywords.any (fun | .replicate _ => true | _ => false)
                              | _ => false))
                      | _ => false
                | _ => false
      if (isFull || trackKw || rem == .all || !add.staticAbilities.isEmpty ||
            !add.activatedAbilities.isEmpty || add.enchantRestrictionOverride?.isSome) &&
          staticGrantActive && g.durationActive d && g.effectPhasingAllows o eid sc d then
        let grantedStatics := add.staticAbilities
        let fsKw : Array KeywordAbility :=
          if trackKw && add.firstStrikeOnYourTurn && ctrl?.any g.isOnActiveTeam then
            #[Keyword.firstStrike]
          else #[]
        let grantedDeltas : Array Layer6Delta :=
          if isStackAb || grantedStatics.isEmpty then #[]
          else if o.isOnBattlefield then
            grantedStatics.filterMap fun ab =>
              if srcRelPred ab then
                g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy
              else none
          else
            grantedStatics.filterMap fun ab =>
              if srcRelPred ab then
                g.extractNonBattlefieldSelfL6 o oCtrl ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
              else none
        let splitGrantedDeltas := !grantedDeltas.isEmpty
        let resolvedAddKw : Array KeywordAbility :=
          if !trackKw || add.keywords.isEmpty then #[]
          else resolveGrantedProtectionKw g eid d add.keywords
        let addKw := KeywordAbility.merge resolvedAddKw fsKw
        let addOffInsts : Array (OffspringOrigin × CostSpec) :=
          if !trackKw || addKw.isEmpty then #[]
          else
            match add.staticGrantSource? with
            | some (srcId, _) =>
              extractOffspringInstances (fun i => .staticSpellGrant srcId (add.staticGrantIdx + i)) addKw
            | none =>
              let origEid := add.sourceEffectId?.getD eid
              extractOffspringInstances (.effectGrant origEid) addKw
        let effTsSrc : L6TsSource :=
          match add.timestampOverride? with
          | some ts => .fixed ts
          | none => .eff eid pos
        let mut grantIdx? : Option Nat := none
        if !isFull then
          let addAct := add.activatedAbilities.filter (·.isEquip)
          let keepStatics := !isKwMode && !grantedStatics.isEmpty
          if rem != .none || !addKw.isEmpty || keepStatics || !addAct.isEmpty ||
              splitGrantedDeltas || add.enchantRestrictionOverride?.isSome then
            let gi := pending.size
            if splitGrantedDeltas then grantIdx? := some gi
            pending := pending.push (effTsSrc, {
              idx := gi
              scope := sc
              setsGrantedIdx := splitGrantedDeltas
              rem := rem
              addKw := addKw
              addStaticsRaw := if keepStatics then grantedStatics else #[]
              addActivated := addAct
              enchantRestrictionOverride? := add.enchantRestrictionOverride?
              keepProtSrc? := add.keepSourceAuraId?.map fun aid =>
                (aid, addKw.filter fun | .protection _ => true | _ => false)
              addOffspringInstances := addOffInsts
            })
        else
          let grantedTrigs := add.triggeredAbilities
          let addAct := add.activatedAbilities
          let addManaFromAct := extractManaTypesFromActivated add.activatedAbilities
          if rem != .none || !addKw.isEmpty || !grantedStatics.isEmpty ||
              !grantedTrigs.isEmpty || !addAct.isEmpty ||
              add.ironFistTapGrants > 0 || splitGrantedDeltas ||
              add.enchantRestrictionOverride?.isSome then
            let gi := pending.size
            if splitGrantedDeltas then grantIdx? := some gi
            pending := pending.push (effTsSrc, {
              idx := gi
              scope := sc
              setsGrantedIdx := splitGrantedDeltas
              rem := rem
              addKw := addKw
              addStaticsRaw := grantedStatics
              addTriggers := grantedTrigs
              addTriggerEnvs :=
                if add.boundStepEnv.isEmpty then #[]
                else Array.replicate grantedTrigs.size add.boundStepEnv
              addTriggerGrantors :=
                if add.grantorId?.isNone || grantedTrigs.isEmpty then #[]
                else Array.replicate grantedTrigs.size add.grantorId?
              addActivated := addAct
              addActivatedGrantors :=
                if add.grantorId?.isNone || addAct.isEmpty then #[]
                else Array.replicate addAct.size add.grantorId?
              addIronFist := add.ironFistTapGrants
              addMana := addManaFromAct
              enchantRestrictionOverride? := add.enchantRestrictionOverride?
              keepProtSrc? := add.keepSourceAuraId?.map fun aid =>
                (aid, addKw.filter fun | .protection _ => true | _ => false)
              addOffspringInstances := addOffInsts
            })
        if let some gi := grantIdx? then
          for dl in grantedDeltas do
            pending := pushDeltaGranted pending (.grantedOnTarget effTsSrc) dl gi
    | .permission _ (.colorlessGrant landId _) d =>
      if isFull && o.isOnBattlefield && landId == o.id && g.durationActive d then
        pending := pending.push (.eff eid pos, {
          idx := pending.size
          scope := .objects #[o.id]
          addActivated := #[grantedColorlessTwoAct]
          addColorlessGrant := true
        })
    | _ => pure ()
  return pending

def evalLayer6SelfPending (g : Game) (o : GameObject)
    (isFull isKwMode trackKw isStackAb isMaskedOrStripped : Bool)
    (pending0 : Array (L6TsSource × Layer6UnifiedEntry)) :
    Array (L6TsSource × Layer6UnifiedEntry) :=
  -- 0a. CR 702.168 / 701.58: Disguised/cloaked face-down permanents carry `ward {2}` at `.base`
  -- timestamp so later Layer-6 ability removal (Dress Down, Shay Cormac) strips it cleanly.
  let pending0 :=
    if o.isOnBattlefield && isFaceDownMasked o && o.status.faceDownWard && trackKw then
      pending0.push (.base, {
        idx := pending0.size
        scope := .objects #[o.id]
        addKw := #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))]
      })
    else pending0
  -- 0b. CR 702.152a Blitz battlefield static: "As long as this permanent's blitz cost was paid,
  -- it has haste and 'When this permanent is put into a graveyard from the battlefield, draw a
  -- card.'" Evaluated at `.base` and gated on retaining `.blitz _` in Layer 6 (CR 613.7 / 613.8),
  -- so earlier or later ability-removal effects suppress both haste and the dies-draw trigger
  -- while the CR 608.3g end-step sacrifice delayed trigger remains independent.
  let pending :=
    if o.isOnBattlefield && !isStackAb && !isMaskedOrStripped &&
        castForBlitzFast g o.id then
      let addKw := if trackKw then #[Keyword.haste] else #[]
      let addTrigs := if isFull then #[KeywordAbility.blitzDiesDrawTrigger] else #[]
      if !addKw.isEmpty || !addTrigs.isEmpty then
        pending0.push (.base, {
          idx := pending0.size
          scope := .objects #[o.id]
          kwDepCheck? := some fun kws _ _ _ => kws.any fun | .blitz _ => true | _ => false
          addKw := addKw
          addTriggers := addTrigs
        })
      else pending0
    else pending0
  -- 0c. CR 702.109a Dash battlefield static: "As long as this permanent's dash cost was paid,
  -- it has haste." Evaluated at `.base` and gated on retaining `.dash _` in Layer 6
  -- (CR 613.7 / 613.8), so ability-removal effects suppress haste while the CR 608.3g
  -- end-step return-to-hand delayed trigger remains independent.
  let pending :=
    if o.isOnBattlefield && !isStackAb && !isMaskedOrStripped && trackKw &&
        castForDashFast g o.id then
      pending.push (.base, {
        idx := pending.size
        scope := .objects #[o.id]
        kwDepCheck? := some fun kws _ _ _ => kws.any fun | .dash _ => true | _ => false
        addKw := #[Keyword.haste]
      })
    else pending
  -- 1. All 15 CR 122.1b keyword counters (CR 613.7c), replicating cumulative counters.
  let pending :=
    if trackKw && !o.status.counters.isEmpty then
      CounterKind.keywordCounters.foldl (fun p (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          p.push (.counter k, {
            idx := p.size
            scope := .objects #[o.id]
            addKw := kwArr
          })
        else p) pending
    else pending
  -- 1b. Suspected designation (CR 701.60c): grants menace and "This creature can't block"
  -- in Layer 6 at the timestamp the permanent became suspected.
  if o.isOnBattlefield && o.status.suspected then
    let cantBlockStatic : StaticAbility :=
      .ruleModifying none (.combat (.cantBlock .self none))
    pending.push (.suspected, {
      idx := pending.size
      scope := .objects #[o.id]
      addKw := if trackKw then #[Keyword.menace] else #[]
      addStaticsRaw := if !isKwMode then #[cantBlockStatic] else #[]
    })
  else pending

/-- CR 613.6: Whether a `.continuous` static ability begins applying in Layers 1–5 (copy,
control, name, type, or color change), so its Layer 6 / Layer 7 parts continue to apply even
if the source permanent loses its abilities in Layer 6 (e.g. Bello, Bard of the Brambles +
Kenrith's Transformation / Dress Down, BLC ruling 9548). -/
def staticAbilityStartsBeforeLayer6 : StaticAbility → Bool
  | .continuous _ _ mod =>
    mod.flatten.any fun
      | .becomeCopyOf _ _ | .copyLinkedCreatureStatsAndTypes _
      | .gainControl _ | .exchangeControl _
      | .setName _
      | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType
      | .setCreatureTypeFromStep _ | .setBasicLandTypeFromStep _ | .setChosenBasicLandType | .loseAllLandTypes
      | .modifyColors _ => true
      | _ => false
  | _ => false

/-- CR 613.6: Base (Layer 1–3) static abilities on battlefield permanent `x` that already
began applying before Layer 6 and therefore continue into Layers 6 and 7 even when `x`
lost its abilities in Layer 6 (provided `x` is neither face-down nor stripped in Layer 4
by a basic-land-type override). -/
def cr613_6ContinuationStaticsWithTs (g : Game) (hasBoardBasicLandSet : Bool)
    (ls : LayerSummary) (x : GameObject) : Array (StaticAbility × (Nat × Nat)) :=
  if !x.isOnBattlefield || isFaceDownMasked x then #[]
  else
    let xStripped := hasBoardBasicLandSet &&
      (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
    if xStripped then #[]
    else
      let (xBc, xTs) := g.baseCardWithTs x
      if xBc.staticAbilities.isEmpty || !xBc.staticAbilities.any staticAbilityStartsBeforeLayer6 then #[]
      else
        let xTcs := g.evalLayer3 x
        let sas := if xTcs.isEmpty then xBc.staticAbilities
          else xBc.staticAbilities.map (TextChange.applyStaticAbility xTcs)
        if !x.status.faceDown && !x.isLkiSnapshot && (g.copiableValues x).isRoomCard then
          let full := g.copiableValues x
          Id.run do
            let mut out : Array (StaticAbility × (Nat × Nat)) := #[]
            for h : idx in [0:sas.size] do
              let ab := sas[idx]
              if staticAbilityStartsBeforeLayer6 ab then
                let ts :=
                  match x.status.leftDoorUnlocked, x.status.rightDoorUnlocked with
                  | true, false => maxTs xTs (g.doorUnlockTimestamp x false)
                  | false, true => maxTs xTs (g.doorUnlockTimestamp x true)
                  | true, true => maxTs xTs (g.doorUnlockTimestamp x (idx >= full.staticAbilities.size))
                  | false, false => xTs
                out := out.push (ab, ts)
            return out
        else
          sas.filterMap fun ab =>
            if staticAbilityStartsBeforeLayer6 ab then some (ab, xTs) else none

/-- Timestamp of a battlefield Room's `idx`-th active static ability, incorporating the
door's unlock timestamp (matching *Porcelain Gallery*'s Gatherer ruling). -/
def roomStaticTsAt (g : Game) (o : GameObject) (initBaseTs : Nat × Nat) (idx : Nat) : Nat × Nat :=
  let full := g.copiableValues o
  match o.status.leftDoorUnlocked, o.status.rightDoorUnlocked with
  | true, false => maxTs initBaseTs (g.doorUnlockTimestamp o false)
  | false, true => maxTs initBaseTs (g.doorUnlockTimestamp o true)
  | true, true => maxTs initBaseTs (g.doorUnlockTimestamp o (idx >= full.staticAbilities.size))
  | false, false => initBaseTs

def evalLayer6FromPrepared (g : Game) (needStaticsTs : Bool) (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (initBaseTs : Nat × Nat)
    (baseTsThunk : Unit → Nat × Nat) (prep : Layer6Prepared) : Layer6State :=
  let initState0 := mkLayer6InitState mode prep.trackKw o bc prep.oTcs prep.intrinsicLandMana
    prep.mappedOwnStatics prep.isMaskedOrStripped initBaseTs
  let initState : Layer6State :=
    if needStaticsTs && !initState0.staticsWithTs.isEmpty &&
        o.zone == .battlefield && !o.status.faceDown && !o.isLkiSnapshot && (g.copiableValues o).isRoomCard then
      { initState0 with
        staticsWithTs := initState0.staticsWithTs.mapIdx fun idx (ab, ts) =>
          (ab, roomStaticTsAt g o ts idx) }
    else initState0
  let finalize := finalizeLayer6State g mode prep.trackKw o bc prep.oTcs prep.intrinsicLandMana
    (some prep.peerStaticsOf)
  let entryApplies := layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes
  let mkResolveTs (objTs : Nat × Nat) : L6TsSource → Nat × Nat :=
    resolveL6Ts g o objTs (baseTsThunk ())
  runLayer6Entries needStaticsTs mode prep.trackKw o.isOnBattlefield
    (fun () => g.objectEntryTimestamp o) mkResolveTs entryApplies finalize prep.pending initState

@[noinline] def evalLayer6PrepareCore (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (bc : CardDef)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) : Layer6Prepared :=
  let ls := g.layerSummary
  let hasCopy := ls.hasCopy
  let bf := g.battlefield
  let cmds := g.zoneObjects .command
  let isStackAb := isStackAbilityObj o
  let isFull : Bool := mode == .full
  let isKwMode : Bool := mode == .keywords
  let scan := scanLayer6Board g ls bf cmds mode o isStackAb
  let hasBoardBasicLandSet := scan.hasBoardBasicLandSet
  let hasBoardStaticGrant := scan.hasBoardStaticGrant
  let hasBoardStripOrGrant := scan.hasBoardStripOrGrant
  let hasBoardKwDepL6 := scan.hasBoardKwDepL6
  let hasBoardAnyL6 := scan.hasBoardAnyL6
  let hasBoardKwL6 := scan.hasBoardKwL6
  let oHasSelfBasicLandSet :=
    !bf.isEmpty && o.isOnBattlefield && !o.status.faceDown && !bc.staticAbilities.isEmpty &&
      bc.staticAbilities.any (staticIsBasicLandSet 3) &&
      bf.any (·.id == o.id)
  let hasBasicLandSet := o.isOnBattlefield && (hasBoardBasicLandSet || oHasSelfBasicLandSet)
  let peerHasBasicLandSet (x : GameObject) : Bool :=
    hasBoardBasicLandSet ||
      (!bf.isEmpty && !x.status.faceDown &&
        let xBc := g.fastBaseCard hasCopy x
        !xBc.staticAbilities.isEmpty && xBc.staticAbilities.any (staticIsBasicLandSet 3))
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
  let peerL6Of (x : GameObject) : Layer6State :=
    match evalPeer? with
    | some evalPeer => evalPeer false .keywords x
    | none =>
      let stripped := x.isOnBattlefield && peerHasBasicLandSet x &&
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
    else match evalPeer? with
      | some evalPeer => (evalPeer false .keywords x).kw
      | none => (peerL6Of x).kw
  let peerHasKwExtra (x : GameObject) (kw : KeywordTag) : Bool :=
    match kw with
    | .param .ward | .param .equip =>
      if x.isLkiSnapshot then staticLkiHasKeyword x kw
      else g.layer6StateHasExtraKeyword x (peerL6Of x) kw
    | _ => false
  let peerStaticsWithTs (x : GameObject) : Array (StaticAbility × (Nat × Nat)) :=
    match evalPeer? with
    | some evalPeer =>
      let l6x := evalPeer true .statics x
      if l6x.retainsBase then l6x.staticsWithTs
      else
        let cont := g.cr613_6ContinuationStaticsWithTs (peerHasBasicLandSet x) ls x
        if cont.isEmpty then l6x.staticsWithTs
        else l6x.staticsWithTs ++ cont
    | none =>
      let xStripped := x.isOnBattlefield && peerHasBasicLandSet x &&
        (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
      if isFaceDownMasked x || xStripped then #[]
      else
        let (xBc, xTs) := g.baseCardWithTs x
        if xBc.staticAbilities.isEmpty then #[]
        else
          let xTcs := g.evalLayer3 x
          let sas := if xTcs.isEmpty then xBc.staticAbilities
            else xBc.staticAbilities.map (TextChange.applyStaticAbility xTcs)
          if x.zone == .battlefield && !x.status.faceDown && !x.isLkiSnapshot && (g.copiableValues x).isRoomCard then
            let full := g.copiableValues x
            sas.mapIdx fun idx ab =>
              let ts :=
                match x.status.leftDoorUnlocked, x.status.rightDoorUnlocked with
                | true, false => maxTs xTs (g.doorUnlockTimestamp x false)
                | false, true => maxTs xTs (g.doorUnlockTimestamp x true)
                | true, true => maxTs xTs (g.doorUnlockTimestamp x (idx >= full.staticAbilities.size))
                | false, false => xTs
              (ab, ts)
          else sas.map (·, xTs)
  let peerStaticsOf (x : GameObject) : Array StaticAbility :=
    match evalPeer? with
    | some evalPeer => (evalPeer false .statics x).staticsWithTs.map Prod.fst
    | none =>
      let xStripped := x.isOnBattlefield && peerHasBasicLandSet x &&
        (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
      if isFaceDownMasked x || xStripped then #[]
      else
        let xBc := g.baseCard x
        if xBc.staticAbilities.isEmpty then #[]
        else
          let xTcs := g.evalLayer3 x
          if xTcs.isEmpty then xBc.staticAbilities
          else xBc.staticAbilities.map (TextChange.applyStaticAbility xTcs)
  let grantedColorlessTwoAct : ActivatedAbility :=
    ActivatedAbility.manaAbility (.fixed #[.colorless, .colorless])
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
  let isMaskedOrStripped := isFaceDownMasked o || strippedByL4
  -- CR 305.6: A land on the battlefield with a basic land type has the intrinsic
  -- mana ability `{T}: Add {color}` for each of its basic land types.
  let intrinsicLandMana : Array ActivatedAbility :=
    if oIsLand then
      l4.subtypes.filterMap fun sub =>
        sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
    else #[]
  let mappedOwnStatics : Array StaticAbility :=
    if isMaskedOrStripped || bc.staticAbilities.isEmpty then #[]
    else if oTcs.isEmpty then bc.staticAbilities
    else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
  let ownSelfDeltas : Array (Layer6Delta × Bool) :=
    if isStackAb || mappedOwnStatics.isEmpty then #[]
    else if o.isOnBattlefield then
      (mappedOwnStatics.foldl (fun (acc, abIdx) ab =>
        let acc' :=
          if srcRelPred ab then
            match g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy with
            | some d => acc.push ({ d with staticAbIdx := abIdx }, !staticAbilityStartsBeforeLayer6 ab)
            | none => acc
          else acc
        (acc', abIdx + 1)) (#[], 0)).1
    else
      -- CR 702.178b / 113.6c: Non-battlefield `Max speed — [Ability]` grants function in
      -- zones where the granted ability states it functions.
      (mappedOwnStatics.foldl (fun (acc, abIdx) ab =>
        let acc' :=
          if srcRelPred ab then
            match g.extractNonBattlefieldSelfL6 o oCtrl ab mode trackKw (some peerKwOf) (some peerHasKwExtra) with
            | some d => acc.push ({ d with staticAbIdx := abIdx }, true)
            | none => acc
          else acc
        (acc', abIdx + 1)) (#[], 0)).1
  let rec pushDeltaAux : Nat → Array (L6TsSource × Layer6UnifiedEntry) →
      L6TsSource → Layer6Delta → ObjectScope → Bool → Option Nat →
      Array (L6TsSource × Layer6UnifiedEntry)
    | depth, pending, tsSrc, d, sc, requiresRetainsBase, requiresGrantedIdx? =>
      let grantedDeltas : Array Layer6Delta :=
        match depth with
        | 0 => #[]
        | _ + 1 =>
          if isStackAb || d.addStatics.isEmpty then #[]
          else if o.isOnBattlefield then
            d.addStatics.filterMap fun ab =>
              if srcRelPred ab then
                g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? skipLoyaltyCopy
              else none
          else
            d.addStatics.filterMap fun ab =>
              if srcRelPred ab then
                g.extractNonBattlefieldSelfL6 o oCtrl ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
              else none
      let hasSelf := !grantedDeltas.isEmpty
      let hasDirect :=
        d.rem != .none || !d.addKw.isEmpty || (!isKwMode && !d.addStatics.isEmpty) ||
          !d.addTriggers.isEmpty || !d.addActivated.isEmpty || !d.addMana.isEmpty ||
          d.addLantern || d.enchantRestrictionOverride?.isSome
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
          addStaticsRaw := if !isKwMode then d.addStatics else #[]
          addTriggers := d.addTriggers
          addTriggerGrantors :=
            if d.grantorId?.isNone || d.addTriggers.isEmpty then #[]
            else Array.replicate d.addTriggers.size d.grantorId?
          addActivated := d.addActivated
          addActivatedGrantors :=
            if d.grantorId?.isNone || d.addActivated.isEmpty then #[]
            else Array.replicate d.addActivated.size d.grantorId?
          addMana := d.addMana
          addLantern := d.addLantern
          enchantRestrictionOverride? := d.enchantRestrictionOverride?
          keepProtSrc? := d.keepProtSrc?
          addOffspringInstances :=
            if !trackKw || d.addKw.isEmpty then #[]
            else
              match d.grantorId? with
              | some srcId =>
                extractOffspringInstances (.staticContinuousGrant srcId d.staticAbIdx) d.addKw
              | none =>
                extractOffspringInstances (.selfStatic d.staticAbIdx) d.addKw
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
  -- 0. Own printed self statics gated on `retainsBase` in CR 613.7 / 613.8 order
  -- (except CR 613.6 abilities that already started applying in Layers 1–5).
  let pending0 : Array (L6TsSource × Layer6UnifiedEntry) :=
    ownSelfDeltas.foldl (fun p (d, reqBase) => pushDelta p .base d (requiresRetainsBase := reqBase)) #[]
  let pending1 :=
    evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped pending0
  let l4AppliedPeers : Array (ObjectId × StaticAbility) :=
    if !isStackAb && o.isOnBattlefield && (hasAnyStaticGrant || hasBoardRelL6) &&
        (bf.any (fun src => src.id != o.id && !src.status.faceDown &&
          (g.fastBaseCard hasCopy src).staticAbilities.any (fun ab =>
            staticAbilityStartsBeforeLayer6 ab && srcRelPred ab)) ||
         scan.emblems.any (fun emb =>
          emb.printed.staticAbilities.any (fun ab =>
            staticAbilityStartsBeforeLayer6 ab && srcRelPred ab))) then
      g.evalLayer4AppliedPeerStatics o (some ls)
    else #[]
  let pending2 :=
    if !isStackAb && (hasAnyStaticGrant || hasBoardRelL6) then
      appendLayer6BoardPending g hasCopy bf mode o trackKw scan srcRelPred
        hasStaticEff hasAnyStaticGrant peerKwOf peerHasKwExtra peerStaticsWithTs peerStaticsOf
        (fun p ts d => pushDelta p ts d) pending1 peerLoyaltyActsOf? skipLoyaltyCopy l4AppliedPeers
    else pending1
  -- 4. Active Layer 6 continuous effects and Emrakul colorless mana grants (CR 613.7b).
  let pending :=
    if ls.hasAbilities || (isFull && ls.hasColorlessGrant) then
      appendLayer6EffectsPending g o oCtrl ctrl? mode isFull isKwMode trackKw isStackAb
        srcRelPred peerKwOf peerHasKwExtra peerStaticsOf grantedColorlessTwoAct
        (fun p ts d gi => pushDelta p ts d (requiresGrantedIdx? := some gi)) pending2
        peerLoyaltyActsOf? skipLoyaltyCopy
    else pending2
  { trackKw := trackKw
    oTcs := oTcs
    oIsCreature := oIsCreature
    l4Subtypes := l4.subtypes
    isMaskedOrStripped := isMaskedOrStripped
    intrinsicLandMana := intrinsicLandMana
    mappedOwnStatics := mappedOwnStatics
    peerStaticsOf := peerStaticsOf
    pending := pending }

/-- Evaluate `o`'s full Layer 6 state while skipping loyalty-ability-copy statics
(`.copyActivatedFrom ... loyaltyOnly := true`) so Nicol Bolas, Dragon-God copies each
other battlefield planeswalker's live Layer 6 loyalty abilities (respecting Dress Down,
Humility, Layer 3 text changes, and granted loyalty abilities) without mutual recursion
between multiple Bolas copies. -/
private def evalLayer6NoLoyaltyCopy (g : Game)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) : Layer6State :=
  if o.isLkiSnapshot then
    evalLayer6LkiSnapshot g false .full o
  else
    let bc := g.baseCard o
    let prep := evalLayer6PrepareCore g .full evalPeer? o bc none true
    evalLayer6FromPrepared g false .full o bc (0, 0) (fun () => (g.baseCardWithTs o).2) prep

@[noinline] def evalLayer6Prepare (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (bc : CardDef) : Layer6Prepared :=
  let peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) :=
    if mode == .full then some (fun x => (evalLayer6NoLoyaltyCopy g evalPeer? x).activated)
    else none
  evalLayer6PrepareCore g mode evalPeer? o bc peerLoyaltyActsOf? false

def evalLayer6Step (g : Game) (needStaticsTs : Bool) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) : Layer6State :=
  if o.isLkiSnapshot then
    evalLayer6LkiSnapshot g needStaticsTs mode o
  else
    let (bc, initBaseTs) :=
      if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))
    let prep := evalLayer6Prepare g mode evalPeer? o bc
    let baseTsThunk : Unit → Nat × Nat :=
      if needStaticsTs then fun () => initBaseTs else fun () => (g.baseCardWithTs o).2
    evalLayer6FromPrepared g needStaticsTs mode o bc initBaseTs baseTsThunk prep

/-- Authoritative single Layer 6 evaluator across keywords, static abilities,
triggered abilities, prowess, Iron Fist tap grants, ward costs, graveyard-copied /
loyalty activated abilities, and mana grants, ordered by CR 613.7 / 613.7a / 613.7e
timestamps and CR 613.8 dependencies. Guarded by `g.layerSummary` and a single pass
over `g.battlefield` + `g.zoneObjects .command`. -/
def evalLayer6Aux (g : Game) (needStaticsTs : Bool) (mode : Layer6Mode) :
    Nat → GameObject → Layer6State
  | 0, o => evalLayer6Step g needStaticsTs mode none o
  | fuel' + 1, o =>
    evalLayer6Step g needStaticsTs mode
      (some (fun need m x => evalLayer6Aux g need m fuel' x)) o

/-- Evaluate `o`'s Layer 6 state without computing static-ability timestamps when
only triggers, activated abilities, wards, or flags are needed. -/
def evalLayer6Fast (g : Game) (o : GameObject) : Layer6State :=
  evalLayer6Aux g false .full 2 o

/-- Evaluate `o`'s complete Layer 6 state including CR 613.7a static-ability
timestamps (CR 613.1f / 613.7 / 613.8). -/
def evalLayer6 (g : Game) (o : GameObject) : Layer6State :=
  evalLayer6Aux g true .full 2 o

end Game
end Mtg.Engine
