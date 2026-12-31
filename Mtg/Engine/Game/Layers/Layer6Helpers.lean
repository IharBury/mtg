import Mtg.Engine.Game.Layers.Layer5

/-!
# CR 613 Layer 6 State, Continuous Extraction & Pre-Filter Helpers (`Layers.Layer6Helpers`)

`Layer6State`, `Layer6Delta`, `Layer6Mode`, `Layer6UnifiedEntry`, continuous
Layer-6 extraction (`extractContinuousL6`), and static pre-filter / dependency
predicates built over `Layers.Layer5`.
-/

namespace Mtg.Engine
namespace Game

/-- Three-valued pre-filter for Layer 6 scope predicates: returns `some true` when
`pred` definitely matches `target` regardless of `target`'s Layer 6 keywords,
`some false` when it definitely cannot match, and `none` when it depends on
`target`'s in-progress Layer 6 keywords (including `.hasKeyword` under `.not` / `.any`). -/
def evalStaticPredMaybeTargetKw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Option Bool :=
  match pred with
  | .hasKeyword kw =>
    if target.isLkiSnapshot then some (staticLkiHasKeyword target kw)
    else none
  | .all ps =>
    ps.attach.foldl (fun acc ⟨q, _⟩ =>
      match acc with
      | some false => some false
      | _ =>
        match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
        | some false => some false
        | some true => acc
        | none => none) (some true)
  | .any ps =>
    ps.attach.foldl (fun acc ⟨q, _⟩ =>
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
termination_by sizeOf pred

/-- Complete Layer 6 state of a game object (CR 613.1f / 613.7 / 613.8). -/
structure Layer6State where
  retainsBase : Bool := false
  retainsLandMana : Bool := false
  activeGrantedIdx : Array Nat := #[]
  kw : Array KeywordAbility := #[]
  staticsWithTs : Array (StaticAbility × (Nat × Nat)) := #[]
  triggers : Array TriggeredAbility := #[]
  triggerEnvs : Array (Array (VarId × StepOutcome)) := #[]
  triggerGrantors : Array (Option ObjectId) := #[]
  activated : Array ActivatedAbility := #[]
  activatedGrantors : Array (Option ObjectId) := #[]
  wards : Array CostSpec := #[]
  prowessCount : Nat := 0
  ironFistCount : Nat := 0
  manaGrants : Array ManaType := #[]
  lanternGrant : Bool := false
  colorlessGrant : Bool := false
  enchantRestrictionOverride? : Option TargetSlot := none
  /-- Source Aura IDs whose granted protection keywords do not detach those Auras (Flickering Ward, CR 702.16c). -/
  keepProtectionSourceAuras : Array (ObjectId × Array KeywordAbility) := #[]
  /-- Surviving `(OffspringOrigin, CostSpec)` pairs for `.offspring` keywords on this object in Layer 6,
  tracked through timestamp-ordered `loseKeywords`, `loseAllAbilities`, and `cantHaveKeywords` so
  CR 702.175b pairs each cast-time payment only with the exact surviving instance that was paid. -/
  offspringInstances : Array (OffspringOrigin × CostSpec) := #[]
  /-- True when an active Layer-6 `.all` ability-removal effect (e.g. Dress Down, Humility)
  applied to this object, suppressing CR 702.37e / 702.168d morph/disguise turn-face-up while
  still permitting CR 701.40b / 701.58b manifest/cloak creature-card turn-face-up. -/
  strippedAllAbilities : Bool := false
deriving Inhabited

/-- Extract `(OffspringOrigin, CostSpec)` pairs for all `.offspring` keywords in `kws`. -/
def extractOffspringInstances (mkOrigin : Nat → OffspringOrigin) (kws : Array KeywordAbility) :
    Array (OffspringOrigin × CostSpec) :=
  (kws.foldl (fun (acc, idx) k =>
    match k with
    | .offspring cs => (acc.push (mkOrigin idx, cs), idx + 1)
    | _ => (acc, idx)) (#[], 0)).1

def layer6KwFieldsHasExtraKeyword (g : Game) (x : GameObject)
    (kw : Array KeywordAbility) (retainsBase : Bool)
    (activated : Array ActivatedAbility) (wards : Array CostSpec)
    (tag : KeywordTag) : Bool :=
  match tag with
  | .param .ward => !wards.isEmpty || !(KeywordAbility.wardCosts kw).isEmpty
  | .param .equip =>
    kw.any (fun | .equip .. => true | _ => false) ||
      (retainsBase && !isFaceDownMasked x && (g.baseCard x).activatedAbilities.any (·.isEquip)) ||
      activated.any (·.isEquip)
  | .param .fortify =>
    kw.any (fun | .fortify _ => true | _ => false) ||
      (retainsBase && !isFaceDownMasked x && (g.baseCard x).activatedAbilities.any (·.isFortify)) ||
      activated.any (·.isFortify)
  | .param .auraSwap =>
    kw.any (fun | .auraSwap _ => true | _ => false) ||
      (retainsBase && !isFaceDownMasked x && (g.baseCard x).activatedAbilities.any (·.isAuraSwap)) ||
      activated.any (·.isAuraSwap)
  | _ => false

def layer6StateHasExtraKeyword (g : Game) (x : GameObject) (st : Layer6State)
    (kw : KeywordTag) : Bool :=
  g.layer6KwFieldsHasExtraKeyword x st.kw st.retainsBase st.activated st.wards kw

def isSourceBoundProtection : KeywordAbility → Bool
  | .protection .chosenCardType
  | .protection (.color .chosenOnSource)
  | .protection (.subtype .chosenOnSource)
  | .protection .notInCommanderIdentity
  | .hexproof (some (.color .chosenOnSource))
  | .hexproof (some (.subtype .chosenOnSource)) => true
  | _ => false

/-- Expand keyword-defined triggered abilities (`exalted`, `decayed`, `myriad`, `undying`,
`battleCry`, `melee`, `demonstrate`, `squad`, `hideaway`, `suspend`, `replicate`, `storm`,
`evolve`, `increment`, `gravestorm`, `afterlife`, `bushido`, `frenzy`, `poisonous`, `ingest`,
`afflict`, `rampage`, `soulshift`, `fading`, `fabricate`, `dethrone`, `flanking`, `provoke`,
`training`, `ravenous`, `jobSelect`, `forMirrodin`, `renown`, etc.) that do not have separate
dedicated trigger pipelines, preserving multiplicity for cumulative keywords (CR 113.2c / 702.23 /
702.25 / 702.32 / 702.39 / 702.40 / 702.45 / 702.46 / 702.68 / 702.70 / 702.83 / 702.92 / 702.93 /
702.100 / 702.105 / 702.112 / 702.115 / 702.116 / 702.123 / 702.130 / 702.135 / 702.144 / 702.147 /
702.149 / 702.156 / 702.163 / 702.182). -/
def expandedKeywordTriggers (ks : Array KeywordAbility) : Array TriggeredAbility :=
  ks.foldl (fun acc k =>
    match k with
    | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
    | .simple (.mechanic .persist)
    | .simple (.mechanic .battleCry) | .simple (.mechanic .melee)
    | .simple (.mechanic .storm) | .simple (.mechanic .increment)
    | .simple (.mechanic .gravestorm) | .simple (.mechanic .evolve)
    | .simple (.mechanic .ingest) | .simple (.mechanic .mentor)
    | .simple (.mechanic .jobSelect) | .simple (.mechanic .forMirrodin)
    | .simple (.mechanic .dethrone) | .simple (.mechanic .flanking)
    | .simple (.mechanic .provoke)
    | .simple (.mechanic .training) | .simple (.mechanic .ravenous)
    | .simple (.mechanic .soulbond) | .simple (.mechanic .exploit)
    | .simple (.mechanic .haunt)
    | .demonstrate | .livingWeapon
    | .squad _ | .suspend _ _ | .replicate _ | .cumulativeUpkeep _
    | .evoke _ | .champion _ | .echo _ | .partnerWith _ | .recover _
    | .counted .hideaway _ | .counted .vanishing _ | .counted .firebending _
    | .firebendingX _
    | .counted .annihilator _ | .annihilatorX _ | .counted .graft _ | .counted .modular _
    | .counted .afterlife _ | .counted .bushido _ | .counted .poisonous _
    | .counted .frenzy _ | .counted .afflict _ | .counted .rampage _
    | .counted .soulshift _ | .counted .fading _ | .counted .fabricate _
    | .counted .renown _ | .counted .mobilize _ | .mobilizeX _ | .gift _ =>
      acc ++ (KeywordAbility.expand k).triggeredAbilities
    | _ => acc) #[]

def oneShotCauseSourceId? : EventCause → Option ObjectId
  | .oneShotEffect _ src _ => src
  | .replaced _ orig => oneShotCauseSourceId? orig
  | _ => none

structure Layer6Delta where
  kwDepCheck? : Option (Array KeywordAbility → Bool → Array ActivatedAbility → Array CostSpec → Bool) := none
  rem : AbilityRemoval := .none
  addKw : Array KeywordAbility := #[]
  addStatics : Array StaticAbility := #[]
  addTriggers : Array TriggeredAbility := #[]
  addActivated : Array ActivatedAbility := #[]
  addMana : Array ManaType := #[]
  addLantern : Bool := false
  enchantRestrictionOverride? : Option TargetSlot := none
  keepProtSrc? : Option (ObjectId × Array KeywordAbility) := none
  grantorId? : Option ObjectId := none
  staticAbIdx : Nat := 0
deriving Inhabited

def Layer6Delta.isEmpty (d : Layer6Delta) : Bool :=
  d.rem == .none && d.addKw.isEmpty && d.addStatics.isEmpty && d.addTriggers.isEmpty &&
    d.addActivated.isEmpty && d.addMana.isEmpty && !d.addLantern && d.enchantRestrictionOverride?.isNone &&
    d.keepProtSrc?.isNone

inductive Layer6Mode where
  | full
  | keywords
  | statics
deriving BEq

/-- Extract Layer 6 deltas (keywords, wards, prowess, granted static/triggered/activated/mana
abilities, graveyard-copied abilities, and ability removal) from a single stratified
`StaticAbility` `ab` on `src` (controlled by `srcCtrl`) as it applies to `target`. -/
def extractContinuousL6 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ab : StaticAbility) (mode : Layer6Mode := .full)
    (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false)
    (forceScopeMatch : Bool := false) : Option Layer6Delta :=
  match ab with
  | .continuous cond? sc mod =>
    let isFastScope :=
      StaticAbility.isScopeSelf sc || StaticAbility.isScopeEquippedCreature sc ||
        StaticAbility.isScopeFortifiedLand sc ||
        StaticAbility.isScopeEnchantedCreature sc || StaticAbility.isScopeEnchantedPermanent sc
    let scopeMayMatch : Option Bool :=
      if forceScopeMatch then some true
      else if isFastScope then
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
        let kwDep : Option (Array KeywordAbility → Bool → Array ActivatedAbility → Array CostSpec → Bool) :=
          if !scopeNeedsDep && !condNeedsDep then none
          else
            let peerFn := peerKwOf?.getD g.baseKeywordsWithCounters
            let peerExtraFn : GameObject → KeywordTag → Bool :=
              peerHasKwExtra?.getD fun x kw =>
                match kw with
                | .param .ward => !(KeywordAbility.wardCosts (peerFn x)).isEmpty
                | .param .equip =>
                  (peerFn x).any (fun | .equip .. => true | _ => false) ||
                    (!isFaceDownMasked x && (g.baseCard x).activatedAbilities.any (·.isEquip))
                | _ => false
            some fun curKw curRetainsBase curActivated curWards =>
              let kwFn : GameObject → Array KeywordAbility := fun x =>
                if x.id == target.id then curKw else peerFn x
              let extraFn : GameObject → KeywordTag → Bool := fun x kw =>
                if x.id == target.id then
                  g.layer6KwFieldsHasExtraKeyword target curKw curRetainsBase curActivated curWards kw
                else peerExtraFn x kw
              (!scopeNeedsDep || g.matchesStaticScopeL5 src srcCtrl target sc none (some kwFn) (some extraFn)) &&
                (!condNeedsDep ||
                  cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none (some kwFn) none (some extraFn)))
        let isFull := mode == .full
        let isLanternScope := isFull &&
          match sc.pred with
          | .all ps =>
            match sc.zones.owner, sc.zones.zones.toList, ps.toList with
            | .any, [.battlefield], [.hasType .land, .controlledBy { relation := .you, pred := .any }] => true
            | _, _, _ => false
          | _ => false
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
          | .grantKeywords ks keepSourceAura =>
            if !trackKw then acc
            else
              let srcCmdId? : Option ColorSet :=
                (g.findPlayer? srcCtrl).bind fun pl =>
                  if pl.hasCommander then some pl.commanderColorIdentity else none
              let effKs := resolveProtectionKeywords src ks (dropUnchosen := true) (cmdId? := srcCmdId?)
              if effKs.isEmpty then acc
              else
                let keep? :=
                  if keepSourceAura then
                    let protKs := effKs.filter fun | .protection _ => true | _ => false
                    if protKs.isEmpty then acc.keepProtSrc?
                    else some (src.id, protKs)
                  else acc.keepProtSrc?
                { acc with addKw := KeywordAbility.merge acc.addKw effKs, keepProtSrc? := keep? }
          | .grantEmbalmEqualManaCost =>
            if !trackKw then acc
            else
              let mc := (g.copiableValues target).manaCost
              if mc.symbols.isEmpty then acc
              else
                let kw := KeywordAbility.embalm (CostSpec.ofMana mc)
                { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
          | .grantScavengeEqualManaCost =>
            if !trackKw then acc
            else
              let mc := (g.copiableValues target).manaCost
              if mc.symbols.isEmpty then acc
              else
                -- CR 107.3g–h / 702.97a (Varolz, the Scar-Striped): `{X}` in a graveyard card's
                -- mana cost is treated as 0; all-`{X}` costs become `{0}` (`ManaCost.zero`), while
                -- cards with no mana cost (`mc.symbols.isEmpty`, CR 118.6 / 202.1b) are unpayable.
                let scavengeMc :=
                  if mc.containsX then
                    let sub := mc.substituteX 0
                    if sub.symbols.isEmpty then ManaCost.zero else sub
                  else mc
                let kw := KeywordAbility.scavenge (CostSpec.ofMana scavengeMc)
                { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
          | .grantEncoreEqualManaValue =>
            if !trackKw then acc
            else
              -- CR 702.141a / 202.3 (Graywater's Fixer): encore cost is `{X}` where X is the card's
              -- mana value in the graveyard (so `{X}` in its mana cost is 0; MV 0 gives `{0}`).
              let mv := (g.copiableValues target).manaValue
              let encoreMc := if mv == 0 then ManaCost.zero else ManaCost.ofGeneric mv
              let kw := KeywordAbility.encore (CostSpec.ofMana encoreMc)
              { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
          | .grantEncoreEqualManaCost =>
            if !trackKw then acc
            else
              -- CR 702.141a / 107.3f / 118.6 (Wire Surgeons): encore cost equals the card's mana cost;
              -- cards with no mana cost (`mc.symbols.isEmpty`) have an unpayable encore cost.
              let mc := (g.copiableValues target).manaCost
              if mc.symbols.isEmpty then acc
              else
                let kw := KeywordAbility.encore (CostSpec.ofMana mc)
                { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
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
          | .copyActivatedFrom filter includeTriggered loyaltyOnly excludeMana spendAnyColor =>
            let usePeerLayered := loyaltyOnly || (!includeTriggered && (excludeMana || filter.zones == .battlefield))
            if (skipLoyaltyCopy && usePeerLayered) || (usePeerLayered && !isFull) ||
                !target.isOnBattlefield || (!isFull && !trackKw) then acc
            else
              let objs := g.evalStaticObjsL5 src srcCtrl filter.toExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?
              let (copiedAct, copiedMana, copiedTrig, copiedTrigKw) := objs.foldl
                (fun (aAct, aMana, aTrig, aKw) card =>
                  if loyaltyOnly then
                    -- CR 613.1f / 613.8: Copy the loyalty abilities each matching battlefield
                    -- planeswalker actually has in Layer 6 (respecting ability removal such as
                    -- Dress Down on an animated planeswalker and granted loyalty abilities),
                    -- skipping recursive loyalty-copy evaluation between Nicol Bolas copies.
                    let acts :=
                      match (if card.isOnBattlefield then peerLoyaltyActsOf? else none) with
                      | some peerFn => (peerFn card).filter (·.isLoyaltyAbility)
                      | none => (g.baseCard card).allActivatedAbilities.filter (·.isLoyaltyAbility)
                    (aAct ++ acts, aMana, aTrig, aKw)
                  else if !includeTriggered && (excludeMana || filter.zones == .battlefield) then
                    -- CR 613.1f / 613.8 (*Sharkey, Tyrant of the Shire*, *Drana and Linvala*):
                    -- Copy the activated abilities each matching battlefield permanent actually
                    -- has in Layer 6 (respecting Layer 4 overrides, Layer 6 ability removal, and
                    -- granted abilities), skipping recursive copy evaluation via `skipLoyaltyCopy`.
                    let rawActs :=
                      match (if card.isOnBattlefield then peerLoyaltyActsOf? else none) with
                      | some peerFn => peerFn card
                      | none => (g.baseCard card).allActivatedAbilities
                    let acts := if excludeMana then rawActs.filter (!·.isManaAbility) else rawActs
                    let aMana' :=
                      if !isFull || excludeMana then aMana
                      else
                        acts.foldl (fun ms act =>
                          if act.cost.items != #[.tapSelf] then ms
                          else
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
                            | none => ms) aMana
                    (aAct ++ acts, aMana', aTrig, aKw)
                  else
                    let bc := g.baseCard card
                    let baseActs0 := bc.allActivatedAbilities
                    let baseActs :=
                      if excludeMana then baseActs0.filter (!·.isManaAbility) else baseActs0
                    let intrinsicLandMana : Array ActivatedAbility :=
                      if excludeMana then #[]
                      else
                        bc.subtypes.filterMap fun sub =>
                          sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
                    let acts := baseActs ++ intrinsicLandMana.filter fun ab => !baseActs.contains ab
                    let aAct' := aAct ++ (if isFull then acts else acts.filter (·.isEquip))
                    let aMana' :=
                      if !isFull || excludeMana then aMana
                      else
                        acts.foldl (fun ms act =>
                          if act.cost.items != #[.tapSelf] then ms
                          else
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
                            | none => ms) aMana
                    let aTrig' :=
                      if isFull && includeTriggered then
                        aTrig ++ bc.triggeredAbilities ++ expandedKeywordTriggers bc.keywords
                      else aTrig
                    let aKw' :=
                      if includeTriggered then
                        aKw ++ bc.keywords.filter (fun | .simple .prowess | .ward _ => true | _ => false)
                      else aKw
                    (aAct', aMana', aTrig', aKw')) (#[], #[], #[], #[])
              let copiedAct := copiedAct.map fun ab => { ab with spendManaAsAnyColor := spendAnyColor }
              let acc1 :=
                if copiedAct.isEmpty && copiedMana.isEmpty then acc
                else { acc with addActivated := acc.addActivated ++ copiedAct, addMana := acc.addMana ++ copiedMana }
              let acc2 := if copiedTrig.isEmpty then acc1 else { acc1 with addTriggers := acc1.addTriggers ++ copiedTrig }
              if copiedTrigKw.isEmpty then acc2 else { acc2 with addKw := KeywordAbility.merge acc2.addKw copiedTrigKw }
          | .copyActivatedFromExpr srcExpr onceEachTurn =>
            if !target.isOnBattlefield || (!isFull && !trackKw) then acc
            else
              let objs := g.evalStaticObjsL5 src srcCtrl srcExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?
              let (copiedAct, copiedMana) := objs.foldl
                (fun (aAct, aMana) card =>
                  let bc := g.baseCard card
                  let baseActs := bc.allActivatedAbilities
                  let intrinsicLandMana : Array ActivatedAbility :=
                    bc.subtypes.filterMap fun sub =>
                      sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
                  let rawActs := baseActs ++ intrinsicLandMana.filter fun ab => !baseActs.contains ab
                  let acts :=
                    if onceEachTurn then
                      rawActs.map fun ab => { ab with turnLimit? := some (min (ab.turnLimit?.getD 1) 1) }
                    else rawActs
                  let aAct' := aAct ++ (if isFull then acts else acts.filter (·.isEquip))
                  let aMana' :=
                    if !isFull || onceEachTurn then aMana
                    else
                      acts.foldl (fun ms act =>
                        if act.cost.items != #[.tapSelf] then ms
                        else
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
                          | none => ms) aMana
                  (aAct', aMana')) (#[], #[])
              if copiedAct.isEmpty && copiedMana.isEmpty then acc
              else { acc with addActivated := acc.addActivated ++ copiedAct, addMana := acc.addMana ++ copiedMana }
          | .setEnchantRestriction slot =>
            { acc with enchantRestrictionOverride? := some slot }
          | .shareKeywordsFrom srcExpr tags =>
            if !trackKw || tags.isEmpty then acc
            else
              let objs := g.evalStaticObjsL5 src srcCtrl srcExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?
              let shared : Array KeywordAbility := objs.foldl (fun kAcc card =>
                (g.baseCard card).keywords.foldl (fun a kw =>
                  if tags.any kw.matchesTag then KeywordAbility.merge a #[kw] else a) kAcc) #[]
              if shared.isEmpty then acc
              else { acc with addKw := KeywordAbility.merge acc.addKw shared }
          | _ => acc) ({ kwDepCheck? := kwDep, grantorId? := if src.id != target.id then some src.id else none } : Layer6Delta)
        if d.isEmpty then none else some d
  | .ruleModifying cond? rule =>
    if !trackKw || target.isOnBattlefield || !isDiscardableCard target then none
    else
      let grantsFlash := rule.flatten.any fun
        | .play (.cardsNotOnBattlefieldHaveFlash who cardPred) =>
          cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none peerKwOf? none peerHasKwExtra?) &&
            g.matchStaticPlayerFilterL5 src srcCtrl who target.owner (fun _ => true) none peerKwOf? none peerHasKwExtra? &&
            g.evalStaticPredL5 src srcCtrl target cardPred (fun _ => true) none peerKwOf? none peerHasKwExtra?
        | _ => false
      if grantsFlash then
        some { addKw := #[Keyword.flash], grantorId? := if src.id != target.id then some src.id else none }
      else none
  | _ => none

/-- True when `ab` either strips abilities or grants a static ability (CR 613.1f). -/
def staticGrantsOrStripsStatic (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .grantStatic sas => !sas.isEmpty
      | _ => false) mod
  | _ => false

/-- True when `ab` grants or removes keywords, wards, Equip abilities, or grants/strips statics in Layer 6. -/
def staticAffectsKeywordsL6 (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .loseKeywords ks => !ks.isEmpty
      | .grantKeywords ks _ => !ks.isEmpty
      | .grantEmbalmEqualManaCost | .grantScavengeEqualManaCost | .grantEncoreEqualManaValue | .grantEncoreEqualManaCost => true
      | .grantStatic sas => !sas.isEmpty
      | .grantActivated abs => abs.any (·.isEquip)
      | .copyActivatedFrom _ _ _ _ _ | .copyActivatedFromExpr _ _ => true
      | .shareKeywordsFrom _ tags => !tags.isEmpty
      | _ => false) mod
  | .ruleModifying _ rule =>
    rule.flatten.any fun
      | .play (.cardsNotOnBattlefieldHaveFlash _ _) => true
      | _ => false
  | _ => false

/-- True when `ab` can affect any Layer 6 characteristic (CR 613.1f). -/
def staticAffectsAnyL6 (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .loseKeywords ks => !ks.isEmpty
      | .grantKeywords ks _ => !ks.isEmpty
      | .grantEmbalmEqualManaCost | .grantScavengeEqualManaCost | .grantEncoreEqualManaValue | .grantEncoreEqualManaCost => true
      | .grantStatic sas => !sas.isEmpty
      | .grantTriggered trs => !trs.isEmpty
      | .grantActivated abs => !abs.isEmpty
      | .copyActivatedFrom _ _ _ _ _ | .copyActivatedFromExpr _ _ => true
      | .setEnchantRestriction _ => true
      | .shareKeywordsFrom _ tags => !tags.isEmpty
      | _ => false) mod
  | .ruleModifying _ rule =>
    rule.flatten.any fun
      | .play (.cardsNotOnBattlefieldHaveFlash _ _) => true
      | _ => false
  | _ => false

/-- True when `ab` is a `.continuous` static ability scoped solely to the
permanent `src` is attached to (CR 301.5 / 303.4 / 613.1f). -/
def isAttachedHostStatic : StaticAbility → Bool
  | .continuous _ sc _ => StaticAbility.isAttachedHostScope sc
  | _ => false

/-- True when `o` is a stacked activated or triggered ability (not a spell or permanent). -/
def isStackAbilityObj (o : GameObject) : Bool :=
  o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome)

/-- True when `ab` is a `.continuous` static ability whose zone scope includes `zk`. -/
def staticMayAffectZone (zk : ZoneKind) : StaticAbility → Bool
  | .continuous _ sc _ => sc.zones.zones.contains zk
  | .ruleModifying _ rule =>
    zk != .battlefield && rule.flatten.any fun
      | .play (.cardsNotOnBattlefieldHaveFlash _ _) => true
      | _ => false
  | _ => false

/-- Whether a static ability has a condition explicitly referencing a graveyard (e.g., Anger). -/
def condMentionsGraveyard : Condition → Bool
  | .exists (.inZones zs _) => zs.zones.contains .graveyard
  | .not c => condMentionsGraveyard c
  | .all cs | .any cs => cs.attach.any fun ⟨c, _⟩ => condMentionsGraveyard c
  | _ => false
termination_by c => sizeOf c

/-- Whether a continuous static ability functions from a graveyard (e.g., Anger, Ruling 2412). -/
def isGraveyardActiveL6Static : StaticAbility → Bool
  | .continuous (some c) sc _ =>
    condMentionsGraveyard c && (sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield)
  | _ => false

/-- Zones from which a card/spell may be cast or played (CR 113.6c / 113.6f), plus `.stack`
where spell cost, uncounterability, and timing evaluators inspect the spell object. -/
def isCastableZoneKind : ZoneKind → Bool
  | .hand | .graveyard | .exile | .command | .library | .stack => true
  | _ => false

/-- Whether keyword `kw` functions in zone `zk` per CR 113.6 / CR 702.178b.
Battlefield-only keywords (e.g., Flying, Deathtouch, Ward, Equip, Prowess) return `false`
in non-battlefield zones so off-battlefield cards do not gain them from `Max speed —`. -/
def keywordFunctionsInZone (zk : ZoneKind) (kw : KeywordAbility) : Bool :=
  if zk == .battlefield then true
  else
    match kw with
    | .simple .changeling | .simple (.mechanic .devoid) => true
    | .simple .flash | .simple .convoke | .simple .improvise | .simple (.mechanic .delve)
    | .simple (.mechanic .undaunted) | .simple (.mechanic .spree) | .simple (.mechanic .tiered)
    | .affinity _ | .kicker _ _ | .multikicker _ | .buyback _
    | .entwine _ | .escalate _ | .replicate _ | .counted .casualty _ | .squad _ | .offspring _ | .teamwork _
    | .assist | .gift _ | .overload _ | .cleave _ | .evoke _ | .impending _ _ | .bestow _
    | .warp _ | .blitz _ | .dash _ | .spectacle _ | .freerunning _ | .surge _ | .prowl _ | .emerge _ _
    | .sneak _ | .webSlinging _ | .morph _ | .megamorph _ | .disguise _ | .moreThanMeetsTheEye _ => isCastableZoneKind zk
    | .simple (.mechanic .storm) | .simple (.mechanic .gravestorm) | .simple .cascade | .simple .splitSecond
    | .simple (.mechanic .rebound) | .simple (.mechanic .paradigm) | .simple .ascend | .simple .storied
    | .simple (.mechanic .haunt)
    | .demonstrate => zk == .stack
    | .cycling _ _ | .reinforce _ _ | .transmute _ | .ninjutsu _ => zk == .hand
    | .commanderNinjutsu _ => zk == .hand || zk == .command
    | .suspend _ _ | .foretell _ | .plot _ => zk == .hand || zk == .exile || zk == .library
    | .miracle _ => zk == .hand || zk == .stack
    | .flashback _ | .harmonize _ | .escape _ | .mayhem _ | .beamMeUp _
    | .simple (.mechanic .retrace) | .simple (.mechanic .aftermath)
    | .simple (.mechanic .jumpStart) =>
      zk == .graveyard || zk == .stack
    | .unearth _ | .encore _ | .eternalize _ | .embalm _ | .scavenge _ | .recover _ | .counted .dredge _ => zk == .graveyard
    | _ => false

/-- Whether activated ability `ab` states that it functions from zone `zk` (CR 113.6b / 702.178b). -/
def activatedFunctionsInZone (zk : ZoneKind) (ab : ActivatedAbility) : Bool :=
  match zk with
  | .battlefield => true
  | .graveyard => ab.isFromGraveyard
  | .hand => ab.isFromHand
  | .exile => ab.isFromExile
  | .command => ab.activeZones.contains .command
  | .stack => ab.activeZones.contains .stack
  | .library => ab.activeZones.contains .library
  | .ante | .outside => false

/-- Whether triggered ability `tr` functions in zone `zk` (CR 113.6b / 702.178b). -/
def triggeredFunctionsInZone (zk : ZoneKind) (tr : TriggeredAbility) : Bool :=
  if zk == .battlefield then true
  else tr.activeZones.contains zk

/-- Whether static replacement spec `spec` functions in non-battlefield zone `zk`. -/
private def replFunctionsInZone (zk : ZoneKind) : StaticReplacementSpec → Bool
  | .exileOnLeaveStack => zk == .stack
  | .shuffleIntoLibraryInsteadOfGraveyard .self _ => true
  | .all xs => xs.attach.any fun ⟨x, _⟩ => replFunctionsInZone zk x
  | _ => false

/-- Whether static ability `sa` states that it functions from non-battlefield zone `zk`
(CR 113.6a–c,f / CR 702.178b). Battlefield-only statics return `false` off the battlefield. -/
def staticFunctionsInZone (zk : ZoneKind) : Nat → StaticAbility → Bool
  | 0, _ => zk == .battlefield
  | fuel + 1, sa =>
    if zk == .battlefield then true
    else
      match sa with
      | .characteristicDefining _ => true
      | .enchantRestriction _ => isCastableZoneKind zk
      | .costModifier _ tgt _ =>
        match tgt with
        | .thisSpell => isCastableZoneKind zk
        | .spells _ _ _ _ activeZones .. => activeZones.contains zk
        | .abilities .. | .unlockDoors .. | .plotFromHand _ | .thisDisguise => false
      | .ruleModifying _ rule =>
        rule.flatten.any fun
          | .play (.mayPlayFrom (fromZone := z) (pred := pred) (secondZone? := z2?)
              (thisCardOnly := thisCardOnly) ..) =>
            (thisCardOnly || pred == .sameAs .this) && (z == zk || z2? == some zk)
          | .play (.castOnlyFromZone z) => z == zk
          | .play (.spellCantBeCountered none _) | .play (.spellCantBeCopied none) =>
            zk == .stack
          | .play (.castAsThoughFlash _ _ true _ _ _ _) | .play (.castRestriction _)
          | .play (.maxXValue _) => isCastableZoneKind zk
          | .play (.mayBeginOnBattlefield ..) => zk == .hand
          | _ => false
      | .replacement _ spec => replFunctionsInZone zk spec
      | .playtest _ => zk == .command || zk == .hand || zk == .library
      | .continuous _ sc mod =>
        if zk == .graveyard && isGraveyardActiveL6Static sa then true
        else if StaticAbility.isScopeSelf sc then
          mod.flatten.any fun
            | .grantKeywords ks _ => ks.any (keywordFunctionsInZone zk)
            | .grantActivated abs => abs.any (activatedFunctionsInZone zk)
            | .grantTriggered trs => trs.any (triggeredFunctionsInZone zk)
            | .grantStatic sas => sas.any (staticFunctionsInZone zk fuel)
            | _ => false
        else false

private def filterModForNonBattlefieldZone (zk : ZoneKind) :
    ContinuousModification → Option ContinuousModification
  | .grantKeywords ks keepSourceAura =>
    let ks' := ks.filter (keywordFunctionsInZone zk)
    if ks'.isEmpty then none else some (.grantKeywords ks' keepSourceAura)
  | .grantActivated abs =>
    let abs' := abs.filter (activatedFunctionsInZone zk)
    if abs'.isEmpty then none else some (.grantActivated abs')
  | .grantTriggered trs =>
    let trs' := trs.filter (triggeredFunctionsInZone zk)
    if trs'.isEmpty then none else some (.grantTriggered trs')
  | .grantStatic sas =>
    let sas' := sas.filter (staticFunctionsInZone zk 3)
    if sas'.isEmpty then none else some (.grantStatic sas')
  | .all ms =>
    let ms' := ms.attach.filterMap fun ⟨m, _⟩ => filterModForNonBattlefieldZone zk m
    if ms'.isEmpty then none else some (ContinuousModification.ofArray ms')
  | _ => none

/-- CR 702.178b / 113.6c / 114.4: Extract Layer 6 deltas for a non-battlefield object `o`
from one of its own `Max speed — [Ability]` static abilities whose granted abilities state
they function in `o.zone.kind` (or any ability on a command-zone emblem per CR 114.4).
Battlefield-only granted abilities are excluded on non-emblems, and face-down
off-battlefield objects (e.g. face-down exiled cards, CR 406.3a) never qualify. -/
def extractNonBattlefieldSelfL6 (g : Game) (o : GameObject) (oCtrl : PlayerId)
    (ab : StaticAbility) (mode : Layer6Mode := .full)
    (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Option Layer6Delta :=
  if o.status.faceDown then none
  else
    match ab with
    | .continuous (some cond) sc mod =>
      let isMaxSpeedCond : Bool :=
        match cond with
        | .cmp .ge (.playerMetric .speed .you) (.const 4) => true
        | _ => false
      if isMaxSpeedCond && StaticAbility.isScopeSelf sc then
        let zk := o.zone.kind
        let isEmblem := zk == .command && isCommandActiveCard o (g.baseCard o)
        let filteredMod? : Option ContinuousModification :=
          if isEmblem then some mod
          else filterModForNonBattlefieldZone zk mod
        match filteredMod? with
        | none => none
        | some filteredMod =>
          let scZone : ObjectFilter :=
            { zones := { zones := #[zk], owner := .any }, pred := .sameAs .this }
          g.extractContinuousL6 o oCtrl o (.continuous (some cond) scZone filteredMod)
            mode trackKw peerKwOf? peerHasKwExtra?
      else none
    | _ => none

/-- True when `ab` directly satisfies `pred` or transitively grants (via `.grantStatic`)
a static ability satisfying `pred`. -/
def staticDirectlyOrTransitivelyMatches (pred : StaticAbility → Bool) :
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
def staticTransitivelyGrants (pred : StaticAbility → Bool) (fuel : Nat) :
    StaticAbility → Bool
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .grantStatic sas => sas.any (staticDirectlyOrTransitivelyMatches pred fuel)
      | _ => false) mod
  | _ => false

/-- True when `ab` on `src` directly matches `pred` for `target` (respecting attached-host
or non-battlefield zone scope) or transitively grants a static ability matching `pred`. -/
def staticMayAffectTargetLayer6 (src target : GameObject) (pred : StaticAbility → Bool)
    (ab : StaticAbility) : Bool :=
  if target.isOnBattlefield then
    ((src.attachedTo == some target.id || !isAttachedHostStatic ab) && pred ab) ||
      staticTransitivelyGrants pred 3 ab
  else if !isStackAbilityObj target then
    let zk := target.zone.kind
    (staticMayAffectZone zk ab && pred ab) ||
      staticTransitivelyGrants (fun s => staticMayAffectZone zk s && pred s) 3 ab
  else false

def isKwDepL6Static : Nat → StaticAbility → Bool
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
        let bc := g.fastBaseCard hasCopy src
        !bc.staticAbilities.isEmpty &&
          bc.staticAbilities.any (staticMayAffectTargetLayer6 src target pred)) ||
    (g.zoneObjects .command).any (fun src =>
      !src.printed.staticAbilities.isEmpty &&
        isCommandActiveCard src (if hasCopy then g.baseCard src else src.printed) &&
        src.printed.staticAbilities.any fun ab =>
          if target.isOnBattlefield then
            pred ab || staticTransitivelyGrants pred 3 ab
          else
            (staticMayAffectZone zk ab && pred ab) ||
              staticTransitivelyGrants (fun s => staticMayAffectZone zk s && pred s) 3 ab)

structure Layer6UnifiedEntry where
  idx : Nat
  ts : Nat × Nat := (0, 0)
  scope : ObjectScope := .objects #[]
  kwDepCheck? : Option (Array KeywordAbility → Bool → Array ActivatedAbility → Array CostSpec → Bool) := none
  requiresRetainsBase : Bool := false
  requiresGrantedIdx? : Option Nat := none
  setsGrantedIdx : Bool := false
  rem : AbilityRemoval := .none
  addKw : Array KeywordAbility := #[]
  addStaticsRaw : Array StaticAbility := #[]
  addTriggers : Array TriggeredAbility := #[]
  addTriggerEnvs : Array (Array (VarId × StepOutcome)) := #[]
  addTriggerGrantors : Array (Option ObjectId) := #[]
  addActivated : Array ActivatedAbility := #[]
  addActivatedGrantors : Array (Option ObjectId) := #[]
  addIronFist : Nat := 0
  addMana : Array ManaType := #[]
  addLantern : Bool := false
  addColorlessGrant : Bool := false
  enchantRestrictionOverride? : Option TargetSlot := none
  keepProtSrc? : Option (ObjectId × Array KeywordAbility) := none
  grantorId? : Option ObjectId := none
  addOffspringInstances : Array (OffspringOrigin × CostSpec) := #[]
deriving Inhabited

end Game
end Mtg.Engine
