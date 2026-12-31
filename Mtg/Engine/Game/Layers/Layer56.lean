import Mtg.Engine.Game.Layers.Layer6

/-!
# CR 613 Post-Layer-6 Accessors & Barrel (`Layers.Layer56`)

Post-Layer-6 keyword, Saga, trigger, activated-ability, mana-grant, and ancestry
accessors, re-exporting `Layers.Layer5`, `Layers.Layer6Helpers`, and `Layers.Layer6`.
-/

namespace Mtg.Engine
namespace Game

/-- Evaluated static abilities of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def staticAbilities (g : Game) (o : GameObject) : Array StaticAbility :=
  (evalLayer6Aux g false .statics 2 o).staticsWithTs.map Prod.fst

/-- Fast, rules-exact pre-filter for `g.battlefieldAndEmblems` static-ability scans.
Returns every battlefield permanent and active command-zone card that can possibly carry
a Layer-6 static ability satisfying `pred` (for top-level AST predicates preserved by
Layer-3 `TextChange`). When no active continuous effect, board static, emblem static, or
graveyard-active static transitively grants a static matching `pred`, only sources whose
own Layer-1 `staticAbilities` directly match `pred` (plus suspected permanents when `pred`
matches the CR 701.60c cant-block static) are returned. -/
def boardStaticsCandidates (g : Game) (pred : StaticAbility → Bool)
    (ls : LayerSummary := g.layerSummary) : Array GameObject :=
  let bae := g.battlefieldAndEmblems
  if bae.isEmpty then #[]
  else
    let hasCopy := ls.hasCopy
    let hasGrant :=
      (ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          !add.staticAbilities.isEmpty && g.durationActive d &&
            add.staticAbilities.any (staticDirectlyOrTransitivelyMatches pred 3)
        | _ => false) ||
      bae.any (fun src =>
        !src.status.faceDown &&
          let bc := g.fastBaseCard hasCopy src
          !bc.staticAbilities.isEmpty && bc.staticAbilities.any (staticTransitivelyGrants pred 3)) ||
      g.players.any (fun pl =>
        pl.graveyard.any fun oid =>
          match g.findObject? oid with
          | some gyObj =>
            !gyObj.printed.staticAbilities.isEmpty &&
              gyObj.printed.staticAbilities.any (fun ab =>
                staticDirectlyOrTransitivelyMatches isGraveyardActiveL6Static 3 ab &&
                  staticTransitivelyGrants pred 3 ab)
          | none => false)
    if hasGrant then bae
    else
      let susMatches := pred (.ruleModifying none (.combat (.cantBlock .self none)))
      bae.filter fun src =>
        if src.status.faceDown then
          susMatches && src.status.suspected
        else
          let bc := g.fastBaseCard hasCopy src
          (!bc.staticAbilities.isEmpty && bc.staticAbilities.any pred) ||
            (susMatches && src.status.suspected)

theorem boardStaticsCandidates_mem {g : Game} {pred : StaticAbility → Bool}
    {ls : LayerSummary} {src : GameObject}
    (h : src ∈ g.boardStaticsCandidates pred ls) :
    src ∈ g.battlefieldAndEmblems := by
  have hmem : ∀ (c : Bool) (xs : Array GameObject) (p : GameObject → Bool),
      src ∈ (if c then xs else xs.filter p) → src ∈ xs := fun c xs p hm => by
    cases c with
    | true => exact hm
    | false => exact (Array.mem_filter.mp hm).1
  unfold boardStaticsCandidates at h
  by_cases hemp : g.battlefieldAndEmblems.isEmpty = true
  · simp [hemp] at h
  · simp only [hemp] at h
    exact hmem _ _ _ h

@[simp] theorem boardStaticsCandidates_empty (g : Game) (pred : StaticAbility → Bool)
    (ls : LayerSummary) (h : g.battlefieldAndEmblems = #[]) :
    g.boardStaticsCandidates pred ls = #[] := by
  unfold boardStaticsCandidates
  simp [h]

theorem mem_permanentsOf_of_mem_boardStaticsCandidates {g : Game} {pred : StaticAbility → Bool}
    {ls : LayerSummary} {p : PlayerId} {src : GameObject}
    (h : src ∈ g.boardStaticsCandidates pred ls)
    (hbf : src.isOnBattlefield = true)
    (hctrl : g.controlledBy src p = true) :
    src ∈ g.permanentsOf p := by
  have hbae := boardStaticsCandidates_mem h
  unfold permanentsOf
  apply Array.mem_filter.mpr
  refine ⟨?_, hctrl⟩
  have hcmdNotBf : ∀ c ∈ g.zoneObjects .command, c.isOnBattlefield = false := by
    intro c hc
    have hzk : (c.zone.kind == .command) = true := by
      unfold zoneObjects StateIndex.zoneIds? at hc
      dsimp only at hc
      split at hc
      · rcases Array.mem_filterMap.mp hc with ⟨id, _, hfm⟩
        cases hf : g.findObject? id with
        | none => simp [hf] at hfm
        | some o' =>
          simp only [hf] at hfm
          split at hfm
          · rename_i hk; simp only [Option.some.injEq] at hfm; subst hfm; exact hk
          · cases hfm
      · exact (Array.mem_filter.mp hc).2
    unfold GameObject.isOnBattlefield
    cases hz : c.zone with
    | battlefield => rw [hz] at hzk; exact absurd hzk (by decide)
    | _ => rfl
  have hfold : ∀ (l : List GameObject) (acc : Array GameObject),
      (∀ c ∈ l, c.isOnBattlefield = false) →
      src ∈ l.foldl (fun a o => if isCommandActiveCard o (g.baseCard o) then a.push o else a) acc →
      src ∈ acc := by
    intro l
    induction l with
    | nil => intro acc _ hm; exact hm
    | cons c rest ih =>
      intro acc hne hm
      have hm' := ih _ (fun x hx => hne x (List.mem_cons_of_mem c hx)) hm
      dsimp only at hm'
      split at hm'
      · rcases Array.mem_push.mp hm' with h1 | h2
        · exact h1
        · have hcf := hne c List.mem_cons_self
          rw [h2, hcf] at hbf; cases hbf
      · exact hm'
  unfold battlefieldAndEmblems at hbae
  by_cases hc : (g.zoneObjects .command).isEmpty = true
  · simp only [hc, ↓reduceIte] at hbae; exact hbae
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbae
    rw [← Array.foldl_toList] at hbae
    exact hfold (g.zoneObjects .command).toList g.battlefield
      (fun x hx => hcmdNotBf x (Array.mem_toList_iff.mp hx)) hbae

/-- Fast, rules-exact pre-filter for `triggeredTapForManaEntries` over `g.battlefield`:
returns only battlefield permanents that can possibly carry a Layer-6 triggered mana
ability (`TriggeredAbility.isManaAbility`). -/
def boardTriggeredManaCandidates (g : Game) (ls : LayerSummary := g.layerSummary) :
    Array GameObject :=
  let bf := g.battlefield
  if bf.isEmpty then #[]
  else Id.run do
    let hasCopy := ls.hasCopy
    let mut hasGrant := false
    if ls.hasAbilities then
      for (_, s) in g.activeEffects do
        match s with
        | .layered _ (.abilities add _) d =>
          if !hasGrant && (!add.triggeredAbilities.isEmpty || !add.staticAbilities.isEmpty) &&
              g.durationActive d then
            hasGrant := true
        | _ => pure ()
    let mayGrantTrig (ab : StaticAbility) : Bool :=
      match ab with
      | .continuous _ _ mod =>
        modAnyLeaf (fun
          | .grantTriggered trs => !trs.isEmpty
          | .copyActivatedFrom _ true _ _ _ => true
          | .grantStatic sas => !sas.isEmpty
          | _ => false) mod
      | _ => false
    let mut direct : Array GameObject := #[]
    for src in bf do
      if !src.status.faceDown then
        let bc := g.fastBaseCard hasCopy src
        if !hasGrant && !bc.staticAbilities.isEmpty && bc.staticAbilities.any mayGrantTrig then
          hasGrant := true
        if bc.triggeredAbilities.any (·.isManaAbility) then
          direct := direct.push src
    if !hasGrant then
      for emb in g.zoneObjects .command do
        if !hasGrant && !emb.printed.staticAbilities.isEmpty &&
            isCommandActiveCard emb (if hasCopy then g.baseCard emb else emb.printed) &&
            emb.printed.staticAbilities.any mayGrantTrig then
          hasGrant := true
    if !hasGrant then
      for pl in g.players do
        if !hasGrant then
          for oid in pl.graveyard do
            if !hasGrant then
              if let some gyObj := g.findObject? oid then
                if !gyObj.printed.staticAbilities.isEmpty &&
                    gyObj.printed.staticAbilities.any (fun ab =>
                      staticDirectlyOrTransitivelyMatches isGraveyardActiveL6Static 3 ab &&
                        mayGrantTrig ab) then
                  hasGrant := true
    return if hasGrant then bf else direct

def staticHasSpendManaAsAnyColor (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .player (.spendManaAsAnyColor ..) => true
    | _ => false

def staticHasCantBecomeTappedExceptAttacking (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.cantBecomeTappedExceptAttacking _) => true
    | _ => false

def staticHasCantActivateAbilities (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.cantActivateAbilitiesOf ..) => true
    | _ => false

def staticHasActivateAsThoughHaste (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .player (.activateAsThoughHaste ..) => true
    | _ => false

def staticHasAbilityCostMod : StaticAbility → Bool
  | .costModifier _ (.abilities ..) _ => true
  | _ => false

def staticHasTappedManaRepl (ab : StaticAbility) : Bool :=
  ab.anyReplacementLeaf fun
    | .multiplyTappedMana .. | .replaceTappedMana .. => true
    | _ => false

def staticHasNonLinkedExilePlay (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .play (.mayPlayFrom (fromZone := .exile) (linkedExile := false) (thisCardOnly := false) ..) => true
    | _ => false

def staticHasModifyPT : StaticAbility → Bool
  | .continuous _ _ mod =>
    modAnyLeaf (fun | .modifyPT _ _ => true | _ => false) mod
  | _ => false

def staticHasIgnoreHexproofAndWard (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.ignoreHexproofAndWard _) => true
    | _ => false

def staticHasCantBeTargetedBy (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.cantBeTargetedBy ..) => true
    | _ => false

def staticHasCantPlayFromZone (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .player (.cantPlayFromZone ..) => true
    | _ => false

def staticHasCastOnlyFromZone (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .play (.castOnlyFromZone _) => true
    | _ => false

def staticHasCantEnterFromZones (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.cantEnterFromZones ..) => true
    | _ => false

def staticHasCantHaveCountersPutOn (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.cantHaveCountersPutOn ..) => true
    | _ => false

def staticHasMaxCountersLimit (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .game (.maxCounters ..) => true
    | _ => false

def staticHasPlayerProtection (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .player (.protectionFrom ..) => true
    | _ => false

def staticHasCantPlayLands (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .player (.cantPlayLands _) => true
    | _ => false

def staticHasPayLifeForColorless (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .player (.payLifeForColorlessAsManaAbility _) => true
    | _ => false

def staticHasGrantKeywordToSpells (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .play (.grantKeywordToSpells ..) => true
    | .play (.grantEmerge ..) => true
    | _ => false

def staticHasMuldrothaSlot (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .play (.mayPlayFrom (perPermanentTypeEachTurn := true) ..) => true
    | .play (.mayPlayFrom (onceLandAndOnceSpellEachTurn := true) ..) => true
    | _ => false

def staticHasAnyPlayRule (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .play _ => true
    | _ => false

def staticHasSuppressEnteringTriggers (ab : StaticAbility) : Bool :=
  ab.anyRuleLeaf fun
    | .trigger (.suppressEnteringTriggers ..) => true
    | _ => false

def staticHasLayer3Or6Mod : StaticAbility → Bool
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .grantKeywords .. | .loseKeywords .. | .grantActivated .. | .grantTriggered ..
      | .grantStatic .. | .copyActivatedFrom .. | .copyActivatedFromExpr ..
      | .loseAllAbilities | .becomeCopyOf .. => true
      | _ => false) mod
  | _ => false

/-- Evaluated static abilities of `o` in Layer 6 paired with their CR 613.7a/e timestamps. -/
def staticAbilitiesWithTs (g : Game) (o : GameObject) : Array (StaticAbility × (Nat × Nat)) :=
  (evalLayer6Aux g true .statics 2 o).staticsWithTs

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

/-- Surviving `(OffspringOrigin, CostSpec)` instances on `o` after Layer 6 evaluation
(CR 702.175b). -/
def currentOffspringInstances (g : Game) (o : GameObject) : Array (OffspringOrigin × CostSpec) :=
  (evalLayer6Aux g false .keywords 2 o).offspringInstances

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
  | .chooseColorCommander p =>
    phasingOk && o.isCommander && o.owner == p && !isFaceDownMasked o && !isFaceDownExiled o &&
      o.printed.rulebreaker? == some .chooseCommanderColor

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

def hasInfect (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .infect)

def hasWither (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .wither)

/-- Individual Devour N instances on `o` (CR 113.2c / 702.82a–b: each instance functions independently). -/
def devourValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.devourValues (g.currentKeywords o)

/-- Individual Devour land N instances on `o` (CR 702.82c: each instance functions independently). -/
def devourLandValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.devourLandValues (g.currentKeywords o)

/-- Individual Devour Food N instances on `o` (CR 702.82c: each instance functions independently). -/
def devourFoodValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.devourFoodValues (g.currentKeywords o)

/-- Number of Riot instances on `o` (CR 702.136b: multiple instances of riot work separately). -/
def riotCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.riotCount (g.currentKeywords o)

/-- True when `o` currently has Unleash in Layer 6 (CR 702.98a). -/
def hasUnleash (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .unleash)

/-- Number of Unleash instances on `o` in Layer 6 (CR 113.2c / 702.98a: each instance offers
an independent optional +1/+1 counter ETB replacement). -/
def unleashCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.unleashCount (g.currentKeywords o)

/-- True when `o` currently has Ravenous in Layer 6 (CR 702.156a). -/
def hasRavenous (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .ravenous)

/-- Number of Ravenous instances on `o` in Layer 6 (CR 113.2c / 702.156a: each instance causes
the permanent to enter with `X` `+1/+1` counters and triggers independently to draw if `X ≥ 5`). -/
def ravenousCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.ravenousCount (g.currentKeywords o)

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

def hasIntimidate (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .intimidate)

def hasHorsemanship (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .horsemanship)

/-- True when `o` currently has Phasing in Layer 6 (CR 702.26a). -/
def hasPhasing (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .phasing)

/-- True when `o` currently has Provoke in Layer 6 (CR 702.39a). -/
def hasProvoke (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .provoke)

/-- Number of Provoke instances on `o` in Layer 6 (CR 702.39b: each instance triggers separately). -/
def provokeCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.provokeCount (g.currentKeywords o)

def hasLivingMetal (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .livingMetal)

/-- True when `o` currently has Umbra armor after Layer 6 evaluation (CR 702.89a / 613.1f). -/
def hasUmbraArmor (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .umbraArmor)

/-- True when `o` currently has Undaunted in Layer 6 (CR 702.125a). -/
def hasUndaunted (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .undaunted)

/-- Number of Undaunted instances currently on `o` in Layer 6 (CR 702.125c: multiple instances
of undaunted each apply separately). -/
def undauntedCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.undauntedCount (g.currentKeywords o)

/-- True when `o` currently has any Affinity ability in Layer 6 (CR 702.41a). -/
def hasAffinity (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAffinity (g.currentKeywords o)

/-- All Affinity `ObjectFilter`s currently on `o` in Layer 6, preserving multiplicity
(CR 702.41a–b). -/
def affinityFilters (g : Game) (o : GameObject) : Array ObjectFilter :=
  KeywordAbility.affinityFilters (g.currentKeywords o)

/-- Number of Affinity instances currently on `o` in Layer 6 (CR 702.41b: multiple instances
of affinity each apply). -/
def affinityCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.affinityCount (g.currentKeywords o)

/-- True when `o` currently has any Bloodthirst ability (`Bloodthirst N` or `Bloodthirst X`, CR 702.54a–b). -/
def hasBloodthirst (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasBloodthirst (g.currentKeywords o)

/-- True when `o` currently has `Bloodthirst X` (CR 702.54b). -/
def hasBloodthirstX (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .bloodthirstX)

/-- True when `o` currently has any `Absorb N` keyword ability in Layer 6 (CR 702.64a). -/
def hasAbsorb (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAbsorb (g.currentKeywords o)

/-- Individual Absorb values for each `.counted .absorb n` instance currently on `o` in Layer 6
(CR 702.64a,c: each instance applies separately). -/
def absorbValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.absorbValues (g.currentKeywords o)

/-- True when `o` currently has any `Renown N` keyword ability in Layer 6 (CR 702.112a). -/
def hasRenown (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasRenown (g.currentKeywords o)

/-- Individual Renown values for each `.counted .renown n` instance currently on `o` in Layer 6
(CR 702.112a,c: each instance triggers separately). -/
def renownValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.renownValues (g.currentKeywords o)

/-- True when `o` currently has any `Amplify N` keyword ability in Layer 6 (CR 702.38a). -/
def hasAmplify (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAmplify (g.currentKeywords o)

/-- Individual Amplify values for each `.counted .amplify n` instance currently on `o` in Layer 6
(CR 702.38a–b: each instance works separately). -/
def amplifyValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.amplifyValues (g.currentKeywords o)

/-- Whether `a` and `b` share at least one creature type after Layer 4 evaluation
(CR 205.3m / 613.1d / 702.38a / 702.73a). Objects with zero creature types share a creature
type with nothing (not even an object with changeling). -/
def sharesCreatureType (g : Game) (a b : GameObject) : Bool :=
  let aSubs := (g.evalLayer4Full a).subtypes.filter CardSubtype.isCreatureType
  if aSubs.isEmpty then false
  else
    let bSubs := (g.evalLayer4Full b).subtypes.filter CardSubtype.isCreatureType
    aSubs.any (fun s => bSubs.contains s)

/-- True when `o` currently has any `Reinforce N—[cost]` keyword ability in Layer 6 (CR 702.77a–b). -/
def hasReinforce (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasReinforce (g.currentKeywords o)

/-- All `Reinforce N/X—[cost]` entries currently on `o` in Layer 6 (CR 702.77a–b; `none` = `Reinforce X`). -/
def reinforceAbilities (g : Game) (o : GameObject) : Array (Option Nat × CostSpec) :=
  KeywordAbility.reinforceAbilities (g.currentKeywords o)

/-- True when `o` currently has any `Transfigure [cost]` keyword ability in Layer 6 (CR 702.71a). -/
def hasTransfigure (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasTransfigure (g.currentKeywords o)

/-- All `Transfigure [cost]` entries currently on `o` in Layer 6 (CR 702.71a). -/
def transfigureCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.transfigureCosts (g.currentKeywords o)

/-- True when `o` currently has any `Transmute [cost]` keyword ability in Layer 6 (CR 702.53a–b). -/
def hasTransmute (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasTransmute (g.currentKeywords o)

/-- All `Transmute [cost]` entries currently on `o` in Layer 6 (CR 702.53a–b). -/
def transmuteCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.transmuteCosts (g.currentKeywords o)

/-- True when `o` currently has any `Scavenge [cost]` keyword ability in Layer 6 (CR 702.97a). -/
def hasScavenge (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasScavenge (g.currentKeywords o)

/-- All `Scavenge [cost]` entries currently on `o` in Layer 6 (CR 702.97a). -/
def scavengeCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.scavengeCosts (g.currentKeywords o)

/-- True when `o` currently has any Freerunning keyword ability in Layer 6 (CR 702.173a). -/
def hasFreerunning (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasFreerunning (g.currentKeywords o)

/-- All `Freerunning [cost]` entries currently on `o` in Layer 6 (CR 702.173a). -/
def freerunningCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.freerunningCosts (g.currentKeywords o)

/-- True when `o` currently has any Surge keyword ability in Layer 6 (CR 702.117a). -/
def hasSurge (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasSurge (g.currentKeywords o)

/-- All `Surge [cost]` entries currently on `o` in Layer 6 (CR 702.117a). -/
def surgeCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.surgeCosts (g.currentKeywords o)

/-- True when `o` currently has any Prowl keyword ability in Layer 6 (CR 702.76a). -/
def hasProwl (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasProwl (g.currentKeywords o)

/-- All `Prowl [cost]` entries currently on `o` in Layer 6 (CR 702.76a). -/
def prowlCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.prowlCosts (g.currentKeywords o)

/-- True when `o` currently has any Emerge keyword ability in Layer 6 (CR 702.119a–b). -/
def hasEmerge (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasEmerge (g.currentKeywords o)

/-- All `Emerge [cost]` / `Emerge from [quality] [cost]` options currently on `o` in Layer 6 (CR 702.119a–b). -/
def emergeOptions (g : Game) (o : GameObject) : Array EmergeOption :=
  KeywordAbility.emergeOptions (g.currentKeywords o)

/-- All `Emerge` `CostSpec` entries currently on `o` in Layer 6 (CR 702.119a–b). -/
def emergeCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.emergeCosts (g.currentKeywords o)

/-- True when `o` currently has any Escalate keyword ability in Layer 6 (CR 702.120a). -/
def hasEscalate (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasEscalate (g.currentKeywords o)

/-- All `Escalate [cost]` entries currently on `o` in Layer 6, preserving multiplicity
(CR 113.2c / 702.120a). -/
def escalateCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.escalateCosts (g.currentKeywords o)

/-- True when `o` currently has any Buyback keyword ability in Layer 6 (CR 702.27a). -/
def hasBuyback (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasBuyback (g.currentKeywords o)

/-- All `Buyback [cost]` entries currently on `o` in Layer 6, preserving multiplicity
(CR 113.2c / 702.27a). -/
def buybackCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.buybackCosts (g.currentKeywords o)

/-- True when `o` currently has any Recover keyword ability in Layer 6 (CR 702.59a). -/
def hasRecover (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasRecover (g.currentKeywords o)

/-- All `Recover [cost]` entries currently on `o` in Layer 6, preserving multiplicity
(CR 113.2c / 702.59a). -/
def recoverCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.recoverCosts (g.currentKeywords o)

/-- True when `o` currently has any Fortify keyword ability in Layer 6 (CR 702.67a). -/
def hasFortify (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasFortify (g.currentKeywords o)

/-- All `Fortify [cost]` entries currently on `o` in Layer 6 (CR 702.67a, c). -/
def fortifyCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.fortifyCosts (g.currentKeywords o)

/-- True when `o` currently has any Aura swap keyword ability in Layer 6 (CR 702.65a). -/
def hasAuraSwap (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAuraSwap (g.currentKeywords o)

/-- All `Aura swap [cost]` entries currently on `o` in Layer 6 (CR 702.65a). -/
def auraSwapCosts (g : Game) (o : GameObject) : Array CostSpec :=
  KeywordAbility.auraSwapCosts (g.currentKeywords o)

/-- Total damage dealt to opponents of `p` during the current turn (CR 702.54a–b / CR 102.2–3 /
CR 800.4i / CR 810.9). Includes opponents who have since left the game during this turn, excludes
`p` and `p`'s Two-Headed Giant teammates, and excludes permanent damage, prevented damage, and
non-damage life loss. -/
def opponentDamageDealtThisTurn (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.damageDealtToPlayersThisTurn g.events g.turnNumber
    (fun q => q != p && !g.areTeammates p q) lo hi

def hasSkulk (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .skulk)

def hasRebound (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .rebound)

/-- True when `o` currently has Jump-start in Layer 6 (CR 702.133a). -/
def hasJumpStart (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .jumpStart)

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

/-- True when `o` currently has Haunt in Layer 6 (CR 702.55a / 613.1f). -/
def hasHaunt (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .haunt)

/-- True when summoning sickness currently prevents `o` from attacking or
paying a `{T}` cost (CR 302.6), using Layer 4 `isCreature`, authoritative
`o.status.summoningSick` maintained across Layer 2 control changes, and Layer 6 `hasHaste`. -/
def hasSummoningSickness (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.isCreature o && !g.hasHaste o && o.status.summoningSick

/-- Evaluated triggered abilities of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def triggeredAbilities (g : Game) (o : GameObject) : Array TriggeredAbility :=
  (g.evalLayer6Fast o).triggers

/-- Evaluated triggered abilities of `o` paired with any lexical `boundStepEnv`
captured when granted by a continuous effect (e.g. Massimo, the Magician). -/
def triggeredAbilitiesWithEnv (g : Game) (o : GameObject) :
    Array (TriggeredAbility × Array (VarId × StepOutcome)) :=
  let st := g.evalLayer6Fast o
  if st.triggerEnvs.isEmpty then st.triggers.map (·, #[])
  else st.triggers.mapIdx fun i ab => (ab, st.triggerEnvs[i]?.getD #[])

/-- Evaluated triggered abilities of `o` paired with lexical `boundStepEnv` and optional `grantorId?`. -/
def triggeredAbilitiesWithMeta (g : Game) (o : GameObject) :
    Array (TriggeredAbility × Array (VarId × StepOutcome) × Option ObjectId) :=
  let st := g.evalLayer6Fast o
  if st.triggerEnvs.isEmpty && st.triggerGrantors.isEmpty then st.triggers.map (·, #[], none)
  else st.triggers.mapIdx fun i ab =>
    (ab, st.triggerEnvs[i]?.getD #[], (st.triggerGrantors[i]?).join)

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
    (l6Activated : Array ActivatedAbility) (strippedAll : Bool := false) : Array ActivatedAbility :=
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
          -- CR 702.37e / 702.168d: turning face up via morph/megamorph/disguise is suppressed
          -- if the face-down permanent has lost its abilities in Layer 6 (ACR ruling 9711).
          let morphAb :=
            if strippedAll then #[]
            else
              match unmasked.morphCost? with
              | some cost =>
                #[{ effect := { body := .permanent (.turnFaceUp .this) }
                    cost := cost }]
              | none => #[]
          -- CR 701.40b / 701.58b: A manifested/cloaked creature card can be turned face up by
          -- paying its mana cost even if it lost its abilities (ACR ruling 9778). This checks
          -- the underlying printed card face, ignoring Layer-1 copy effects (ACR ruling 9684).
          let manifestAb :=
            if o.status.manifested && !o.printed.isToken && o.printed.types.contains .creature &&
                !o.printed.manaCost.symbols.isEmpty then
              #[{ effect := { body := .permanent (.turnFaceUp .this) }
                  cost := CostSpec.ofMana o.printed.manaCost }]
            else #[]
          morphAb ++ manifestAb
        else #[]
      faceUpAbs ++ l6Activated
  if raw.any (fun ab => ab.effect == Effect.attachToTargetCreatureYouControl &&
      (ab.equipSubtype?.isSome || ab.isEquipWorthy)) then
    raw.map normalizeEquip
  else raw

/-- Activated abilities of `o` evaluated in Layer 6 (plus special-action morph/disguise
turn-face-up when `o.status.faceDown`, CR 613.1f / 702.37e / 702.168d). Includes CR 305.6
intrinsic basic-land mana abilities and Layer-6 granted mana abilities. -/
def activatedAbilitiesOf (g : Game) (o : GameObject) : Array ActivatedAbility :=
  let l6 := g.evalLayer6Fast o
  g.finishActivatedAbilities o l6.activated l6.strippedAllAbilities

/-- Permanent that granted activated ability `idx` on `o` in Layer 6, if any (Trusty Boomerang). -/
def activatedAbilityGrantor? (g : Game) (o : GameObject) (idx : Nat) : Option ObjectId :=
  let l6 := g.evalLayer6Fast o
  if l6.activatedGrantors.isEmpty then none
  else
    let faceUpPrefix : Nat :=
      if o.isLkiSnapshot || !isFaceDownMasked o || !o.isOnBattlefield then 0
      else
        let unmasked := g.unmaskedCopiableValues o
        (if !l6.strippedAllAbilities && unmasked.morphCost?.isSome then 1 else 0) +
          (if o.status.manifested && !o.printed.isToken && o.printed.types.contains .creature &&
              !o.printed.manaCost.symbols.isEmpty then 1 else 0)
    if idx < faceUpPrefix then none
    else (l6.activatedGrantors[idx - faceUpPrefix]?).join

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
  (g.permanentsOf p).any (fun o => g.hasAscend o) ||
    (g.zoneObjects .command).any (fun o =>
      isCommandActiveCard o (g.baseCard o) && g.controllerOf o == some p && g.hasAscend o)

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

/-- Whether `o` currently has no abilities after Layer 6 evaluation (CR 113.1 / 613.1f,
e.g. Ruxa, Patient Professor). Face-down permanents and creatures stripped of all abilities
return `true`; turn-face-up special actions (CR 702.37e / 701.40b) are not abilities. -/
def objectHasNoAbilities (g : Game) (o : GameObject) : Bool :=
  let l6 := g.evalLayer6Fast o
  l6.kw.isEmpty &&
  l6.staticsWithTs.isEmpty &&
  l6.triggers.isEmpty &&
  l6.activated.isEmpty &&
  l6.wards.isEmpty &&
  l6.prowessCount == 0 &&
  l6.ironFistCount == 0 &&
  l6.manaGrants.isEmpty &&
  !l6.lanternGrant &&
  !l6.colorlessGrant

/-- Whether `o` currently has any activated or triggered mana ability after Layer 6
evaluation, including intrinsic basic-land mana abilities and Layer-6 grants (CR 605.1a–b,
e.g. Power Sink). -/
def objectHasManaAbility (g : Game) (o : GameObject) : Bool :=
  let l6 := g.evalLayer6Fast o
  l6.activated.any (·.isManaAbility) ||
  l6.triggers.any (·.isManaAbility) ||
  !l6.manaGrants.isEmpty ||
  l6.lanternGrant ||
  l6.colorlessGrant

/-- Whether `o` currently has any activated ability with `{T}` in its activation cost
after Layer 6 evaluation (including mana abilities with `{T}`, intrinsic basic-land mana
abilities, and Layer-6 grants; CR 602.2 / Magewright's Stone rulings 12137 & 12249). -/
def objectHasTapActivatedAbility (g : Game) (o : GameObject) : Bool :=
  let l6 := g.evalLayer6Fast o
  l6.activated.any (fun ab => ab.cost.items.contains .tapSelf) ||
  l6.colorlessGrant

/-- Whether `o` has at least one activated ability (including mana abilities and keyword-expanded
activated abilities; CR 602.1). Uses post-Layer-6 abilities on the battlefield and printed +
keyword-expanded abilities (plus basic land subtypes) off the battlefield (The Enigma Jewel). -/
def objectHasActivatedAbility (g : Game) (o : GameObject) : Bool :=
  if o.isOnBattlefield then
    let l6 := g.evalLayer6Fast o
    !l6.activated.isEmpty || l6.colorlessGrant || !l6.manaGrants.isEmpty || l6.lanternGrant
  else
    !Game.isFaceDownMasked o &&
      (!(g.baseCard o).allActivatedAbilities.isEmpty ||
        (g.baseCard o).subtypes.any (fun s => s.basicLandManaColor?.isSome))

/-- Whether `o` has at least two distinct activated abilities (i.e. at least one activated ability
other than the one currently checking this condition, such as *Tazri, Stalwart Survivor*'s granted
mana ability; CR 602.1, MAT ruling 72 — includes non-battlefield activated abilities like cycling). -/
def objectHasAnotherActivatedAbility (g : Game) (o : GameObject) : Bool :=
  if o.isOnBattlefield then
    let l6 := g.evalLayer6Fast o
    let total :=
      l6.activated.size +
        (if l6.colorlessGrant then 1 else 0) +
        (if l6.lanternGrant then 1 else 0)
    total ≥ 2
  else
    !Game.isFaceDownMasked o &&
      (g.baseCard o).allActivatedAbilities.size ≥ 2

/-- Effective CR 303.4a Aura enchant restriction on `auraObj` after Layer 6, preferring
any active `enchantRestrictionOverride?` (e.g. Animate Dead's Layer-6 override) over
printed `StaticAbility.enchantRestriction`. -/
def effectiveEnchantRestriction? (g : Game) (auraObj : GameObject) : Option TargetSlot :=
  let l6 := g.evalLayer6Fast auraObj
  l6.enchantRestrictionOverride?.orElse fun _ =>
    ((l6.staticsWithTs.map Prod.fst).findSome? StaticAbility.enchantRestriction?).orElse fun _ =>
      if isBestowAura auraObj then
        some { domain := .object .battlefield (.hasType .creature) }
      else none

end Game
end Mtg.Engine
