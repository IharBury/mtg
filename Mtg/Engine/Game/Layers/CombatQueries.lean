import Mtg.Engine.Game.Layers.Layer7
import Mtg.Engine.Game.Event.Constructors

/-!
# Combat, Protection, Hexproof, Aura & Targeting Queries

Post-Layer-7 queries for enters-tapped replacements, protection and hexproof, Aura
attachment legality, attack/block/goad/crew/station legality, untap/sacrifice/spell-
keyword rules, player/object targeting guards, and blocker lists.
-/

namespace Mtg.Engine
namespace Game

/-- Intrinsic enters-tapped replacement check for whether `o` enters the battlefield
tapped under `p`'s control (CR 614.1c / 614.12 / 616.1e; rulings 808 / 809). -/
def selfEntersTapped (g : Game) (p : PlayerId) (o : GameObject)
    (ok : GameObject → Bool := fun _ => true) : Bool :=
  let oBf : GameObject := { o with zone := .battlefield, controller := some p, defaultController := some p }
  let proposed := GameEvent.moved g.turnNumber
    { controller := some p, owner := o.owner, types := g.types oBf
      subtypes := g.subtypes oBf } .stack .battlefield
    (cause := .gameRule .permanentSpellResolved)
  if !proposed.watches .wouldEnterBattlefield then false
  else
    (g.staticAbilities oBf).any fun ab =>
      ab.anyReplacement fun cond? sp =>
        cond?.all (fun c => g.evalStaticCondFull oBf p c ok) &&
          match sp with
          | .entersTapped .self unless? =>
            match unless? with
            | none => true
            | some u => !(g.evalStaticCondFull oBf p u ok)
          | _ => false

/-- Whether `src` matches `ProtectionQuality` `q` as evaluated on `holder`
(CR 702.16b,e,f,j). -/
def matchesProtectionQuality (g : Game) (holder src : GameObject) (q : ProtectionQuality)
    (youOverride? : Option PlayerId := none) : Bool :=
  let youP := youOverride?.getD (g.you holder)
  match q with
  | .any => false
  | .color (.literal c) => (g.colors src).contains c
  | .color .chosenOnSource =>
    match holder.status.chosenColor with
    | some c => (g.colors src).contains c
    | none => false
  | .color (.fromStep _) => false
  | .colorOrColorlessFromStep _ => false
  | .color .commanderIdentity =>
    match g.findPlayer? youP with
    | none => false
    | some pl =>
    if !pl.hasCommander then false
    else
      let cols := g.colors src
      Color.all.any fun c => pl.commanderColorIdentity.contains c && cols.contains c
  | .cardType ct => g.hasType src ct
  | .chosenCardType =>
    match holder.status.chosenCardType with
    | some t => g.hasType src t
    | none => false
  | .cardTypeFromStep _ => false
  | .eachColorOf _ => false
  | .subtype (.literal s) => g.hasSubtype src s
  | .subtype .chosenOnSource =>
    match holder.status.chosenCreatureType with
    | some ty => g.hasSubtype src ty
    | none => false
  | .subtype (.fromStep _) | .subtype (.anyFromStep _) => false
  | .quality pred => g.evalStaticPredFull holder youP src pred
  | .everything => true
  | .allColors => !(g.colors src).isColorless
  | .notInCommanderIdentity =>
    match g.findPlayer? youP with
    | none => false
    | some pl =>
      if !pl.hasCommander then false
      else
        let cols := g.colors src
        Color.all.any fun c => !pl.commanderColorIdentity.contains c && cols.contains c
  | .colorless => (g.colors src).isColorless
  | .opponents =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    srcCtrl != youP && !g.areTeammates youP srcCtrl
  | .spellsAndPermanentsCastThisTurn =>
    if src.zone == .stack then
      src.abilityEffect.isNone && src.triggeredAbility.isNone
    else if src.isOnBattlefield then
      !src.printed.isToken && GameEvent.wasCastThisTurn g.events g.turnNumber src.id
    else false

/-- Protection from the source's colors, card type, subtype, quality, or everything
(CR 702.16 / 613.1c–f). -/
def protectedFrom (g : Game) (o src : GameObject) : Bool :=
  (g.effectiveKeywords o).any fun
    | .protection q => g.matchesProtectionQuality o src q
    | _ => false

/-- Protection check specifically for whether battlefield Aura `auraObj` is detached by
protection on `host` (CR 702.16c), honoring `keepSourceAura` exemptions such as
Flickering Ward ("This effect doesn't remove Flickering Ward") while still detaching
if another source grants matching protection. -/
def protectedFromAura (g : Game) (host auraObj : GameObject) : Bool :=
  let l6 := evalLayer6Aux g false .keywords 2 host
  let exemptKws : Array KeywordAbility :=
    l6.keepProtectionSourceAuras.foldl (fun acc (aid, ks) =>
      if aid == auraObj.id then acc ++ ks else acc) #[]
  if exemptKws.isEmpty then
    l6.kw.any fun
      | .protection q => g.matchesProtectionQuality host auraObj q
      | _ => false
  else
    let nonExemptProt := l6.kw.any fun k =>
      !exemptKws.contains k &&
        match k with
        | .protection q => g.matchesProtectionQuality host auraObj q
        | _ => false
    if nonExemptProt then true
    else
      -- Check if any OTHER source (printed, another attachment/permanent, or another active effect)
      -- also grants an exempt protection keyword matching `auraObj`.
      let printedMatch :=
        l6.retainsBase &&
          (resolveProtectionKeywords host (g.baseCard host).keywords (dropUnchosen := false)).any fun k =>
            exemptKws.contains k &&
              match k with
              | .protection q => g.matchesProtectionQuality host auraObj q
              | _ => false
      let otherAttMatch :=
        g.battlefield.any fun other =>
          other.id != auraObj.id && !other.status.faceDown &&
            let otherCtrl := (g.controllerOf other).getD other.owner
            (g.staticAbilities other).any fun ab =>
              match g.extractContinuousL6 other otherCtrl host ab .keywords true with
              | some d =>
                d.addKw.any fun k =>
                  exemptKws.contains k &&
                    match k with
                    | .protection q => g.matchesProtectionQuality host auraObj q
                    | _ => false
              | none => false
      let otherEffMatch :=
        g.activeEffects.any fun (eid, s) =>
          match s with
          | .layered sc (.abilities add _) d =>
            add.keepSourceAuraId? != some auraObj.id && !add.keywords.isEmpty &&
              g.durationActive d && g.scopeMatches sc host (eid? := some eid) (dur? := some d) &&
              add.keywords.any fun k =>
                exemptKws.contains k &&
                  match k with
                  | .protection q => g.matchesProtectionQuality host auraObj q
                  | _ => false
          | _ => false
      printedMatch || otherAttMatch || otherEffMatch

/-- Whether spell/ability source `src` matches `"hexproof from [quality]"` `q`
evaluated with respect to `holder` (CR 702.11d / 613.1c–f). -/
def matchesQualityFilter (g : Game) (holder src : GameObject) (q : QualityFilter)
    (youOverride? : Option PlayerId := none) : Bool :=
  let youP := youOverride?.getD (g.you holder)
  match q with
  | .color c => g.matchesProtectionQuality holder src (.color c) (youOverride? := some youP)
  | .cardType ct => g.hasType src ct
  | .subtype s => g.matchesProtectionQuality holder src (.subtype s) (youOverride? := some youP)
  | .objectPred pred => g.evalStaticPredFull holder youP src pred
  | .multicolored => (g.colors src).isMulticolored
  | .eachOfItsColors =>
    let holderCols := g.colors holder
    let srcCols := g.colors src
    Color.all.any fun c => holderCols.contains c && srcCols.contains c
  | .allColors => !(g.colors src).isColorless
  | .activatedOrTriggeredAbilities =>
    src.zone == .stack && (src.abilityEffect.isSome || src.triggeredAbility.isSome)

/-- Whether permanent `o` has unconditional hexproof or hexproof from `src?`
(CR 702.11b,d / 613.1c–f). -/
def hasHexproofFrom (g : Game) (o : GameObject) (src? : Option GameObject := none) : Bool :=
  g.hasHexproof o ||
    match src? with
    | none => false
    | some src =>
      (g.effectiveKeywords o).any fun
        | .hexproof (some q) => g.matchesQualityFilter o src q
        | _ => false

/-- Whether battlefield Aura `auraObj` may enchant `host` after Layer 4 and
Layer 6 evaluation, including protection and CR 303.4a `enchantRestriction`
(including Layer-6 overrides such as Animate Dead and graveyard-zone Aura hosts;
CR 303.4 / 613.1d / 613.1f / 702.16c / 704.5m). -/
def auraObjCanEnchant (g : Game) (host auraObj : GameObject) : Bool :=
  let auraCtrl := g.you auraObj
  match g.effectiveEnchantRestriction? auraObj with
  | none =>
    host.isOnBattlefield && !g.protectedFromAura host auraObj && g.isCreature host
  | some slot =>
    let matchesDom (dom : TargetDomain) : Bool :=
      match dom with
      | .object zs pred =>
        let zoneOk :=
          if zs.zones.isEmpty || zs.zones.contains .battlefield then
            host.isOnBattlefield
          else
            zs.zones.contains host.zone.kind
        let protOk := !host.isOnBattlefield || !g.protectedFromAura host auraObj
        zoneOk && protOk && g.evalStaticPredFull auraObj auraCtrl host pred
      | .anyOf ds => ds.any fun
          | .object zs pred =>
            let zoneOk :=
              if zs.zones.isEmpty || zs.zones.contains .battlefield then
                host.isOnBattlefield
              else
                zs.zones.contains host.zone.kind
            let protOk := !host.isOnBattlefield || !g.protectedFromAura host auraObj
            zoneOk && protOk && g.evalStaticPredFull auraObj auraCtrl host pred
          | _ => false
      | _ => false
    matchesDom slot.domain

/-- Reconstruct a pre-batch `Game` board for CR 303.4f / 614.12 ETB replacement
and Aura host legality checks so co-entering permanents' static abilities do not
contaminate evaluation during simultaneous entry, while keeping effects scoped
to `enteringId?` or active replacement effects visible. -/
def preBatchAuraBoard (g : Game) (preBf? : Option (Array GameObject) := none)
    (enteringId? : Option ObjectId := none) : Game :=
  let isolatedEffects : Array (EffectId × ContinuousEffectSpec) :=
    if !g.currentBatch.isSome then g.activeEffects
    else
      match enteringId? with
      | none => g.openBatch.effects
      | some eid =>
        let extra := g.activeEffects.filter fun (efId, eff) =>
          !g.openBatch.effects.any (·.1 == efId) &&
            match eff with
            | .layered (.objects #[tid]) .. => tid == eid
            | .replacement .. => true
            | _ => false
        g.openBatch.effects ++ extra
  match preBf? with
  | some preBf =>
    let livePreBf := preBf.filter fun o => (g.findObject? o.id).any GameObject.isOnBattlefield
    let nonBf := g.objects.filter (fun o => o.zone != .battlefield && !livePreBf.any (·.id == o.id))
    { g.withObjects (livePreBf ++ nonBf) with activeEffects := isolatedEffects }
  | none =>
    if g.currentBatch.isSome then
      let liveOpenObjs := g.openBatch.objects.filter fun o =>
        !o.isOnBattlefield || (g.findObject? o.id).any GameObject.isOnBattlefield
      let objs :=
        match enteringId? with
        | some eid =>
          if liveOpenObjs.any (·.id == eid) then liveOpenObjs
          else
            match g.findObject? eid with
            | some eo => liveOpenObjs.push eo
            | none => liveOpenObjs
        | none => liveOpenObjs
      { g.withObjects objs with
        players := g.openBatch.players
        activeEffects := isolatedEffects
        stack := g.openBatch.stack }
    else g


/-- Whether `blocker`'s static abilities and active scoped battlefield static rules
currently allow it to be declared as a blocker (CR 509.1b). Checked only when declaring blockers. -/
def mayDeclareAsBlocker (g : Game) (blocker : GameObject) : Bool :=
  !g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.cantBlock rs none) => g.ruleScopeMatches src srcCtrl blocker outerScope? rs
    | .combat (.cantBlock rs (some u)) =>
      g.ruleScopeMatches src srcCtrl blocker outerScope? rs &&
        !(g.evalStaticCondFull src srcCtrl u)
    | _ => false

def canAttack (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.isCreature o && !g.isBattle o &&
  g.controlledBy o g.activePlayer &&
  !o.status.tapped && (!g.hasDefender o || g.mayAttackDespiteDefender o) &&
  !g.hasSummoningSickness o &&
  !g.cantAttackByEffect o &&
  (match g.activeCombatAttackerPred? with
   | none => true
   | some pred => g.evalStaticPredFull o g.activePlayer o pred) &&
  !g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.cantAttack rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | .combat (.cantAttackUnless rs need) =>
      g.ruleScopeMatches src srcCtrl o outerScope? rs &&
        !(g.evalStaticCondFull src srcCtrl need)
    | _ => false

/-- Whether `o` can't attack alone (CR 508.1d). -/
def hasCantAttackAlone (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.cantAttackAlone rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` can only attack alone (CR 508.1c, e.g. Master of Cruelties). -/
def hasCanOnlyAttackAlone (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.canOnlyAttackAlone rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` assigns no combat damage (CR 510.1a, e.g. Master of Cruelties). -/
def hasAssignsNoCombatDamage (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.assignsNoCombatDamage oid) d => oid == o.id && g.durationActive d
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.assignsNoCombatDamage rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` can't block alone (CR 509.1b, e.g. Mogg Flunkies). -/
def hasCantBlockAlone (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.cantBlockAlone rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Specific attacking object IDs that `o` must block this turn/combat if able (CR 509.1c /
702.39a–b, e.g. Provoke, Maraleaf Rider), preserving multiplicity when multiple separate
requirements direct `o` to block the same attacker so CR 509.1c requirement maximization
counts each distinct requirement separately. -/
def mustBlockObjectTargets (g : Game) (o : GameObject) : Array ObjectId := Id.run do
  let mut out : Array ObjectId := #[]
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.mustBlockObject bid aid) d =>
      if bid == o.id && g.durationActive d then
        out := out.push aid
    | _ => pure ()
  for src in g.battlefield do
    let srcCtrl := (g.controllerOf src).getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (g.evalStaticCondFull src srcCtrl) then
          for r in rule.flatten do
            match r with
            | .combat (.mustBlockObject rs atkExpr) =>
              if g.ruleScopeMatches src srcCtrl o none rs then
                let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
                let ops : EvalExpr.CharacteristicOps := {
                  colorOf := fun st x => st.colors x
                  ptOf? := some (fun st x => st.snapshotPT x)
                  kwOf? := some (fun st x => st.currentKeywords x)
                  hasKwExtra? := some (fun st x kw => st.liveObjectHasExtraKeyword x kw)
                  hasNoAbilities? := some Game.objectHasNoAbilities
                  hasManaAbility? := some Game.objectHasManaAbility
                  sourceObj? := some src
                }
                let mut seenStatic : Array ObjectId := #[]
                for atk in EvalExpr.evalObjectsWith ops g env atkExpr do
                  if let some aid := atk.id? then
                    if !seenStatic.contains aid then
                      seenStatic := seenStatic.push aid
                      out := out.push aid
            | _ => pure ()
      | _ => pure ()
  return out

/-- Whether `p` may put a land card from among cards exiled with cascade onto the
battlefield tapped (Averna, the Chaos Bloom). -/
def playerHasCascadeMayPutLandTapped (g : Game) (p : PlayerId) : Bool :=
  g.battlefield.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (g.evalStaticCondFull src srcCtrl) &&
          match r with
          | .play (.cascadeMayPutLandTapped pf) => g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- Whether `o` must be blocked if able (CR 509.1c). -/
def mustBeBlockedIfAble (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.mustBeBlockedIfAble rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` must be blocked by a creature matching `pred` (for each matching
requirement, returns `(controller, blockerPred)` — CR 509.1c, e.g. Ace's Baseball Bat). -/
def mustBeBlockedByMatchingSpecs (g : Game) (o : GameObject) :
    Array (PlayerId × ObjectPred) := Id.run do
  let mut out : Array (PlayerId × ObjectPred) := #[]
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.mustBeBlockedByMatching oid ctrl pred) d =>
      if oid == o.id && g.durationActive d then
        out := out.push (ctrl, pred)
    | _ => pure ()
  for src in g.battlefieldAndEmblems do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rm =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rm.flatten do
            match r with
            | .combat (.mustBeBlockedByMatching rs pred) =>
              if g.ruleScopeMatches src srcCtrl o none rs then
                out := out.push (srcCtrl, pred)
            | _ => pure ()
      | .continuous cond? scope mod =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for m in mod.flatten do
            match m with
            | .applyRule rm =>
              for r in rm.flatten do
                match r with
                | .combat (.mustBeBlockedByMatching rs pred) =>
                  if g.ruleScopeMatches src srcCtrl o (some scope) rs then
                    out := out.push (srcCtrl, pred)
                | _ => pure ()
            | _ => pure ()
      | _ => pure ()
  return out

/-- Whether `o` can't be blocked unless it's attacking its owner or a permanent its owner controls
(CR 509.1b / Become the Pilot). -/
def cantBeBlockedUnlessAttackingOwner (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantBeBlockedUnlessAttackingOwner oid) d => oid == o.id && g.durationActive d
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.cantBeBlockedUnlessAttackingOwner rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` can't become tapped unless it's being declared as an attacker (Ood Sphere). -/
def cantBecomeTappedExceptAttacking (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantBecomeTappedExceptAttacking oid) d => oid == o.id && g.durationActive d
    | _ => false) ||
  (g.boardStaticsCandidates staticHasCantBecomeTappedExceptAttacking).any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.cantBecomeTappedExceptAttacking sc) =>
            g.matchesStaticScopeFull src srcCtrl o sc
          | _ => false

/-- Whether `o` must be blocked by all creatures able to block it (CR 509.1c,
e.g. Taunting Challenge, Lure). -/
def mustBeBlockedByAll (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.mustBeBlockedByAll oid) d => oid == o.id && g.durationActive d
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.mustBeBlockedByAll rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `o` must block this turn/each combat if able (CR 509.1c, e.g. Peema Aether-Seer, Hustle). -/
def mustBlockIfAble (g : Game) (o : GameObject) : Bool :=
  let notYetInCombat := !(g.declaredAsAttackerThisTurn o.id || g.declaredAsBlockerThisTurn o.id)
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.mustBlockIfAble oid) d => oid == o.id && g.durationActive d
    | .gameRule (.mustAttackOrBlockIfAble oid) d =>
      oid == o.id && g.durationActive d && notYetInCombat
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.mustBlockIfAble rs) =>
      g.ruleScopeMatches src srcCtrl o outerScope? rs
    | .combat (.mustAttackOrBlockIfAble rs) =>
      notYetInCombat && g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Active directions from all currently active `GameRule.attackNearestOpponent`
effects (Teyo, Geometric Tactician: `false` = left, `true` = right; CR 508.1c /
ruling 13992). Every active direction restriction applies simultaneously, so when
active effects disagree in a 3+-player game, no opponent satisfies both and no
player can attack at all. -/
def attackNearestOpponentDirections (g : Game) : Array Bool := Id.run do
  let mut dirs : Array Bool := #[]
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.attackNearestOpponent dirRight) d =>
      if g.durationActive d && !dirs.contains dirRight then
        dirs := dirs.push dirRight
    | _ => pure ()
  return dirs

/-- Nearest living opponent of `attacker` in seat order (`dirRight = false` = left / `+1`,
`dirRight = true` = right / `-1`; Teyo, Geometric Tactician, CR 801 / 508.1c). -/
def nearestOpponentInDirection? (g : Game) (attacker : PlayerId) (dirRight : Bool) : Option PlayerId :=
  let n := g.players.size
  if n == 0 then none
  else
    let ordered : Array PlayerId := Id.run do
      let mut res : Array PlayerId := #[]
      for k in [1:n] do
        let idx := if dirRight then (attacker.idx + n - k) % n else (attacker.idx + k) % n
        let q : PlayerId := ⟨idx⟩
        if g.isLivingOpponentOf attacker q then
          res := res.push q
      return res
    ordered[0]?

/-- Whether `attacker` is forbidden from attacking `defender` (or planeswalkers
`defender` controls when `isPlaneswalker == true`) by an active `PlayerRule.cantAttackPlayer`,
`GameRule.attackNearestOpponent` (including conflicting directions per ruling 13992),
or static `.player (.cantAttack ...)` (CR 508.1b,d / Chronomantic Escape Ruling 1381). -/
def playerCantAttackTarget (g : Game) (attacker defender : PlayerId)
    (isPlaneswalker : Bool := false) : Bool :=
  g.attackNearestOpponentDirections.any (fun dirRight =>
    g.nearestOpponentInDirection? attacker dirRight != some defender) ||
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.cantAttackPlayer tgt?) d =>
      q == attacker && g.durationActive d &&
        (tgt?.isNone || (!isPlaneswalker && tgt? == some defender))
    | .playerRule q (.cantAttackPlayerAndPermanents prot) d =>
      q == attacker && prot == defender && g.durationActive d
    | _ => false) ||
  g.battlefield.any (fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.cantAttack pf) => g.matchStaticPlayerFilterFull src srcCtrl pf attacker
          | _ => false)

/-- Whether `p` is forbidden from activating planeswalkers' loyalty abilities (CR 606 / 101.2, e.g. The Immortal Sun). -/
def loyaltyAbilitiesForbidden (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule .cantActivateLoyaltyAbilities d => g.durationActive d
    | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.forbidAbilityActivation pf .loyalty) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- All players currently goading `o` via designation, active continuous `.gameRule (.goaded ..)`,
or battlefield static `.combat (.goaded ..)` (CR 701.15b, e.g. Kang / Koloth). -/
def effectiveGoadersOf (g : Game) (o : GameObject) : Array PlayerId := Id.run do
  let mut goaders : Array PlayerId := o.status.goadedBy
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.goaded oid goader) d =>
      if oid == o.id && g.durationActive d && !goaders.contains goader then
        goaders := goaders.push goader
    | _ => pure ()
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      if ab.anyRuleWithScope (fun cond? outerScope? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .combat (.goaded rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
            | _ => false) then
        if !goaders.contains srcCtrl then
          goaders := goaders.push srcCtrl
  return goaders

/-- All players `excluded` for which an active `GameRule.mustAttackOtherThan`
(e.g. Maximum Carnage) requires `o` to attack each combat if able and attack a
player other than `excluded` if able, without marking `o` goaded (CR 508.1d). -/
def mustAttackOtherThanExclusionsOf (g : Game) (o : GameObject) : Array PlayerId := Id.run do
  let mut excluded : Array PlayerId := #[]
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.mustAttackOtherThan ctrl scope excl) d =>
      if g.durationActive d &&
          g.evalStaticPredFull o ctrl o scope.pred &&
          !excluded.contains excl then
        excluded := excluded.push excl
    | _ => pure ()
  return excluded

/-- Whether creature `o` is forbidden from attacking `dest` (or a planeswalker `dest`
controls when `isPlaneswalker == true`) by a per-object `.gameRule (.cantAttackPlayer ..)`
or battlefield static `.combat (.cantAttackPlayer ..)` (CR 508.1c, e.g. Promise of Loyalty). -/
def creatureCantAttackDest (g : Game) (o : GameObject) (dest : PlayerId)
    (isPlaneswalker : Bool := false) (pwObj? : Option GameObject := none) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  (g.hasDefender o && !g.mayAttackDespiteDefenderUnconditionally o &&
    (isPlaneswalker || !g.playerAttackedTargetDuringLastTurn dest oCtrl)) ||
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantAttackPlayer oid prot protPw incl pwPred?) d =>
      let destMatches :=
        if !isPlaneswalker then incl
        else protPw &&
          (match pwPred?, pwObj? with
           | some pred, some pw => g.evalStaticPredFull pw dest pw pred
           | _, _ => true)
      oid == o.id && prot == dest && destMatches && g.durationActive d
    | .gameRule (.cantAttackPlayerMatching ctrl atkPred prot protPw incl pwPred? atkCtrl?) d =>
      let destMatches :=
        if !isPlaneswalker then incl
        else protPw &&
          (match pwPred?, pwObj? with
           | some pred, some pw => g.evalStaticPredFull pw ctrl pw pred
           | _, _ => true)
      let atkMatches :=
        atkCtrl?.all (g.controlledBy o ·) &&
        g.evalStaticPredFull o ctrl o atkPred
      prot == dest && destMatches && atkMatches && g.durationActive d
    | _ => false) ||
  (g.staticAbilities o).any (fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .combat (.cantAttackPlayer _ defFilter pw? incl) =>
          let destMatches :=
            if !isPlaneswalker then incl
            else
              match pw?, pwObj? with
              | some pred, some pw => g.evalStaticPredFull o oCtrl pw pred
              | some _, none => true
              | none, _ => false
          destMatches && g.matchStaticPlayerFilterFull o oCtrl defFilter dest
        | .combat (.cantAttackOwner rs) =>
          !isPlaneswalker && dest == o.owner && g.ruleScopeMatches o oCtrl o none rs
        | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .combat (.cantAttackPlayer atkPred defFilter pw? incl) =>
            let destMatches :=
              if !isPlaneswalker then incl
              else
                match pw?, pwObj? with
                | some pred, some pw => g.evalStaticPredFull src srcCtrl pw pred
                | some _, none => true
                | none, _ => false
            destMatches &&
              g.matchStaticPlayerFilterFull src srcCtrl defFilter dest &&
              g.evalStaticPredFull src srcCtrl o atkPred
          | .combat (.cantAttackPlayerAlreadyAttackedThisTurn rs) =>
            !isPlaneswalker &&
              g.ruleScopeMatches src srcCtrl o none rs &&
              let (lo, hi) := g.turnEventRange g.turnNumber
              GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
                match e.change with
                | .rules (.combat (.attackersDeclared _ decls)) =>
                  decls.any fun (eo, tgt) => eo.id == some o.id && tgt == .player dest
                | .rules (.combat (.becameAttacking eo tgt)) =>
                  eo.id == some o.id && tgt == .player dest
                | _ => false) lo hi
          | .combat (.cantAttackOwner rs) =>
            !isPlaneswalker && dest == o.owner && g.ruleScopeMatches src srcCtrl o none rs
          | _ => false

/-- Maximum number of creatures that can attack `defender` directly each combat
(CR 508.1c, e.g. Mirri, Weatherlight Duelist). Planeswalkers controlled by
`defender` are exempt. -/
def maxAttackersAtPlayer (g : Game) (defender : PlayerId) : Option Nat := Id.run do
  let mut cap? : Option Nat := none
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .combat (.maxAttackersAtPlayer pf n) =>
              if g.matchStaticPlayerFilterFull src srcCtrl pf defender then
                cap? := some (match cap? with | some prev => min prev n | none => n)
            | _ => pure ()
      | _ => pure ()
  return cap?

/-- Maximum number of creatures `defender` may declare as blockers this combat
(CR 509.1b, e.g. Mirri, Weatherlight Duelist's attack trigger). -/
def maxBlockersForPlayer (g : Game) (defender : PlayerId) : Option Nat := Id.run do
  let mut cap? : Option Nat := none
  for (_, eff) in g.activeEffects do
    match eff with
    | .playerRule q (.maxBlockersPerPlayer n) d =>
      if q == defender && g.durationActive d then
        cap? := some (match cap? with | some prev => min prev n | none => n)
    | _ => pure ()
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .combat (.maxBlockersPerPlayer pf n) =>
              if g.matchStaticPlayerFilterFull src srcCtrl pf defender then
                cap? := some (match cap? with | some prev => min prev n | none => n)
            | _ => pure ()
      | _ => pure ()
  return cap?

/-- Whether `o` may be exerted as it attacks right now (CR 701.43d, e.g. Combat Celebrant). -/
def canExertAsItAttacks (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.mayExertAsItAttacks rs onlyOnce) =>
      g.ruleScopeMatches src srcCtrl o outerScope? rs &&
        (!onlyOnce ||
          let (lo, hi) := g.turnEventRange g.turnNumber
          !GameEvent.exertedThisTurn g.events g.turnNumber o.id lo hi)
    | _ => false

/-- Power multiplier when `o` crews a Vehicle or stations a Spacecraft
(CR 702.122 / 702.184, e.g. Captain Hikaru Sulu's 3× multiplier). -/
def crewStationPowerMultiplier (g : Game) (o : GameObject) : Nat := Id.run do
  let mut mult : Nat := 1
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .game (.crewStationPowerMultiplier rs f) =>
              if f > 0 && g.ruleScopeMatches src srcCtrl o none rs then
                mult := mult * f
            | _ => pure ()
      | .continuous cond? outerSc mod =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for m in mod.flatten do
            match m with
            | .applyRule rule =>
              for r in rule.flatten do
                match r with
                | .game (.crewStationPowerMultiplier rs f) =>
                  if f > 0 && g.ruleScopeMatches src srcCtrl o (some outerSc) rs then
                    mult := mult * f
                | _ => pure ()
            | _ => pure ()
      | _ => pure ()
  return mult

/-- Whether creature `o` (live or LKI) stations permanents using its toughness rather
than its power (e.g. Tapestry Warden, CR 702.184; checked at resolution time). -/
def stationsByToughness (g : Game) (o : GameObject) (pow tough : Int) : Bool :=
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.stationByToughness sc onlyIfGreater) =>
            (!onlyIfGreater || tough > pow) && g.matchesStaticScopeFull src srcCtrl o sc
          | _ => false

/-- Whether `p` may currently activate an exhaust ability as though it hasn't been
activated (CR 702.177 / Elvish Refueler). -/
def mayActivateExhaustAsUnused (g : Game) (p : PlayerId) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.mayActivateExhaustAsUnused pf) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- Signed effective power contributed by creature `c` when crewing a Vehicle or
saddling a Mount `vehicleId` (CR 702.122a / 702.171a; preserves negative power while
applying `saddleCrewByToughness`, additive `saddleCrewPowerBonus` such as Pilot +2,
and `crewStationPowerMultiplier` when `vehicleId` is a Vehicle). -/
def effectiveCrewPowerInt (g : Game) (c : GameObject) (vehicleId : ObjectId) : Int :=
  let (isVeh, isMount) : Bool × Bool :=
    match g.findObject? vehicleId with
    | some v => (g.hasSubtype v .vehicle, g.hasSubtype v .mount)
    | none =>
      (g.proposedSpell.any (fun prop => prop.sourceId == some vehicleId && g.hasSubtype prop.original .vehicle),
       g.proposedSpell.any (fun prop => prop.sourceId == some vehicleId && g.hasSubtype prop.original .mount))
  let isMountOrVeh := isVeh || isMount
  let (useToughness, bonus) : Bool × Int :=
    if !isMountOrVeh then (false, 0)
    else Id.run do
      let mut byTough : Bool := false
      let mut add : Int := 0
      for src in g.battlefield do
        let srcCtrl := (g.controllerOf src).getD src.owner
        for ab in g.staticAbilities src do
          match ab with
          | .ruleModifying cond? rule =>
            if cond?.all (fun cd => g.evalStaticCondFull src srcCtrl cd) then
              for r in rule.flatten do
                match r with
                | .game (.saddleCrewByToughness rs crewOnly) =>
                  if (!crewOnly || isVeh) && g.ruleScopeMatches src srcCtrl c none rs then
                    byTough := true
                | .game (.saddleCrewPowerBonus rs n crewOnly) =>
                  if (!crewOnly || isVeh) && g.ruleScopeMatches src srcCtrl c none rs then
                    add := add + Int.ofNat n
                | _ => pure ()
          | .continuous cond? outerSc mod =>
            if cond?.all (fun cd => g.evalStaticCondFull src srcCtrl cd) then
              for m in mod.flatten do
                match m with
                | .applyRule rule =>
                  for r in rule.flatten do
                    match r with
                    | .game (.saddleCrewByToughness rs crewOnly) =>
                      if (!crewOnly || isVeh) && g.ruleScopeMatches src srcCtrl c (some outerSc) rs then
                        byTough := true
                    | .game (.saddleCrewPowerBonus rs n crewOnly) =>
                      if (!crewOnly || isVeh) && g.ruleScopeMatches src srcCtrl c (some outerSc) rs then
                        add := add + Int.ofNat n
                    | _ => pure ()
                | _ => pure ()
          | _ => pure ()
      return (byTough, add)
  let baseStat : Int := if useToughness then g.snapshotToughness c else g.snapshotPower c
  let mult := if isVeh then g.crewStationPowerMultiplier c else 1
  (baseStat + bonus) * Int.ofNat mult

/-- Non-negative effective power contributed by creature `c` when crewing `vehicleId`
for subset-sum availability checks (negative-power creatures never help reach crew N). -/
def effectiveCrewPower (g : Game) (c : GameObject) (vehicleId : ObjectId) : Nat :=
  (g.effectiveCrewPowerInt c vehicleId).toNat

/-- Whether permanent `o` untaps during `active`'s untap step via a static
`untapDuringOthersUntapStep` effect (CR 502.3, e.g. Unwinding Clock). -/
def untapsDuringOtherUntapStep (g : Game) (o : GameObject) (active : PlayerId) : Bool :=
  !g.controlledBy o active &&
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    srcCtrl != active &&
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .game (.untapDuringOthersUntapStep sc) =>
              g.matchesStaticScopeFull src srcCtrl o sc
            | _ => false

/-- Whether advancing past `g.step` begins an extra combat phase (CR 500.8:
Combat Celebrant / Hulk Enrage after combat, Own the Day after current main,
World at War after first postcombat main, or regular combat after an extra
precombat-main combat + main pair). -/
def nextStepIsExtraCombat (g : Game) : Bool :=
  (g.step == .endOfCombat &&
    (g.additionalCombatPhases > 0 ||
      (g.pendingExtraMainAfterCombat == 0 &&
        (!g.pendingAfterCurrentMainCombats.isEmpty || g.regularCombatPending)))) ||
  (g.step == .precombatMain && !g.pendingAfterCurrentMainCombats.isEmpty) ||
  (g.step == .postcombatMain &&
    (!g.pendingAfterCurrentMainCombats.isEmpty || g.regularCombatPending ||
      !g.scheduledPostMainCombats.isEmpty))

/-- Active `PlayerRule.nextSpellHasKeyword` continuous effects for `p` (e.g. Võx). -/
def nextSpellKeywordGrants (g : Game) (p : PlayerId) : Array (EffectId × ObjectPred × KeywordAbility) :=
  g.activeEffects.filterMap fun (eid, s) =>
    match s with
    | .playerRule q (.nextSpellHasKeyword pred kw) d =>
      if q == p && g.durationActive d then some (eid, pred, kw) else none
    | _ => none

/-- Keywords from `nextSpellKeywordGrants` matching `spell` as cast by `p`. -/
def matchingNextSpellKeywords (g : Game) (p : PlayerId) (spell : GameObject) : Array KeywordAbility :=
  (g.nextSpellKeywordGrants p).filterMap fun (_, pred, kw) =>
    if g.evalStaticPredFull spell p spell pred then some kw else none

private def spellMatchesManaSpentPred (g : Game)
    (spell : GameObject) (mp : ManaSpentPred) : Bool :=
  let sid := GameEvent.stackSpellIdOf g.events spell.id
  !GameEvent.isUncastStackCopy g.events sid &&
    match mp with
    | .fromTreasure => GameEvent.treasureManaSpentOn g.events sid
    | .byAnotherPlayer =>
      (EvalExpr.manaSpentByAnotherPlayer? g.events sid (some (spell.controller.getD spell.owner))).isSome
    | _ =>
      g.evalStaticCondFull spell (spell.controller.getD spell.owner)
        (.castPred (.manaSpentMatches mp .this))

/-- Keywords granted to `spell` as cast by `p` by battlefield static
`StaticPlayRule.grantKeywordToSpells` abilities (e.g. Hugh, First of Many granting replicate,
Rain of Riches granting cascade on the first Treasure-mana spell each turn). -/
def staticSpellKeywordGrants (g : Game) (p : PlayerId) (spell : GameObject) : Array KeywordAbility := Id.run do
  let mut out : Array KeywordAbility := #[]
  for src in g.boardStaticsCandidates staticHasGrantKeywordToSpells do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .play (.grantKeywordToSpells who spellPred kw false nthEachTurn? duringYourTurnOnly manaSpentPred? _ fromZone? notFromZone? costEqualManaCost count) =>
              let turnOk := !duringYourTurnOnly || g.isOnActiveTeam srcCtrl
              let manaOk := manaSpentPred?.all (spellMatchesManaSpentPred g spell)
              let spellFromZoneKind? : Option ZoneKind :=
                if spell.zone != .stack then some spell.zone.kind
                else if let some prop := g.proposedSpell.filter (·.spellId == spell.id) then
                  some prop.original.zone.kind
                else if !spell.isCopy && !GameEvent.isUncastStackCopy g.events spell.id then
                  g.events.findSomeRev? fun e =>
                    match e.change with
                    | .rules (.cast (.spellCast s _ fromZ)) =>
                      if s.id == some spell.id then some fromZ.kind else none
                    | .rules (.cast (.proposed obj _ fromZ _)) =>
                      if obj == spell.id then some fromZ.kind else none
                    | .rules (.zone (.moved _ after fromZ .stack .cast ..)) =>
                      if after.id == some spell.id then some fromZ.kind else none
                    | _ => none
                else none
              let zoneOk :=
                fromZone?.all (fun zk => spellFromZoneKind? == some zk) &&
                notFromZone?.all (fun zk => spellFromZoneKind?.any (· != zk))
              if turnOk && manaOk && zoneOk && g.matchStaticPlayerFilterFull src srcCtrl who p &&
                  g.evalStaticPredFull src srcCtrl spell spellPred then
                let nthOk :=
                  match nthEachTurn? with
                  | none => true
                  | some n =>
                    let (lo, hi) := g.turnEventRange g.turnNumber
                    let hi' := min hi g.events.size
                    let prevCnt := Id.run do
                      let mut cnt : Nat := 0
                      for h : i in [lo:hi'] do
                        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))).change with
                        | .rules (.cast (.spellCast eo q fromZ)) =>
                          if eo.id == some spell.id then break
                          if q == p &&
                              !(eo.name.isEmpty && !eo.faceDown) &&
                              !GameEvent.isUncastStackCopy g.events (eo.id.getD ⟨0⟩) &&
                              fromZone?.all (· == fromZ.kind) &&
                              notFromZone?.all (· != fromZ.kind) then
                            let prevObj := lkiEventObjectAsGameObject eo
                            if g.evalStaticPredFull src srcCtrl prevObj spellPred &&
                                manaSpentPred?.all (spellMatchesManaSpentPred g prevObj) then
                              cnt := cnt + 1
                        | _ => pure ()
                      return cnt
                    prevCnt + 1 == n
                if nthOk then
                  let effKw :=
                    if costEqualManaCost then
                      let rawMc := (g.baseCard spell).manaCost
                      match kw with
                      | .replicate _ => .replicate (CostSpec.ofMana rawMc)
                      | other => other
                    else kw
                  for _ in [0:count] do
                    out := out.push effKw
            | .play (.grantEmerge who spellPred fromQuality? fixedCost?) =>
              if g.matchStaticPlayerFilterFull src srcCtrl who p &&
                  g.evalStaticPredFull src srcCtrl spell spellPred then
                match fixedCost? with
                | some cs => out := out.push (.emerge cs fromQuality?)
                | none =>
                  let rawMc := (g.baseCard spell).manaCost
                  if !rawMc.symbols.isEmpty then
                    out := out.push (.emerge (CostSpec.ofMana rawMc) fromQuality?)
            | _ => pure ()
      | _ => pure ()
  return out

/-- Like `staticSpellKeywordGrants`, paired with each granting source permanent's `ObjectId`,
CR 613.7a static-ability timestamp, and `gainAsYouCast` flag (CR 400.7b / 611.3a–b / 613.7a /
BLC ruling 9668 for Zinnia, Valley's Voice). -/
def staticSpellKeywordGrantsWithTs (g : Game) (p : PlayerId) (spell : GameObject) :
    Array (ObjectId × KeywordAbility × (Nat × Nat) × Bool) := Id.run do
  let mut out : Array (ObjectId × KeywordAbility × (Nat × Nat) × Bool) := #[]
  for src in g.boardStaticsCandidates staticHasGrantKeywordToSpells do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for (ab, abTs) in (evalLayer6Aux g true .statics 2 src).staticsWithTs do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .play (.grantKeywordToSpells who spellPred kw false nthEachTurn? duringYourTurnOnly manaSpentPred? gainAsYouCast fromZone? notFromZone? costEqualManaCost count) =>
              let turnOk := !duringYourTurnOnly || g.isOnActiveTeam srcCtrl
              let manaOk := manaSpentPred?.all (spellMatchesManaSpentPred g spell)
              let spellFromZoneKind? : Option ZoneKind :=
                if spell.zone != .stack then some spell.zone.kind
                else if let some prop := g.proposedSpell.filter (·.spellId == spell.id) then
                  some prop.original.zone.kind
                else if !spell.isCopy && !GameEvent.isUncastStackCopy g.events spell.id then
                  g.events.findSomeRev? fun e =>
                    match e.change with
                    | .rules (.cast (.spellCast s _ fromZ)) =>
                      if s.id == some spell.id then some fromZ.kind else none
                    | .rules (.cast (.proposed obj _ fromZ _)) =>
                      if obj == spell.id then some fromZ.kind else none
                    | .rules (.zone (.moved _ after fromZ .stack .cast ..)) =>
                      if after.id == some spell.id then some fromZ.kind else none
                    | _ => none
                else none
              let zoneOk :=
                fromZone?.all (fun zk => spellFromZoneKind? == some zk) &&
                notFromZone?.all (fun zk => spellFromZoneKind?.any (· != zk))
              if turnOk && manaOk && zoneOk && g.matchStaticPlayerFilterFull src srcCtrl who p &&
                  g.evalStaticPredFull src srcCtrl spell spellPred then
                let nthOk :=
                  match nthEachTurn? with
                  | none => true
                  | some n =>
                    let (lo, hi) := g.turnEventRange g.turnNumber
                    let hi' := min hi g.events.size
                    let prevCnt := Id.run do
                      let mut cnt : Nat := 0
                      for h : i in [lo:hi'] do
                        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))).change with
                        | .rules (.cast (.spellCast eo q fromZ)) =>
                          if eo.id == some spell.id then break
                          if q == p &&
                              !(eo.name.isEmpty && !eo.faceDown) &&
                              !GameEvent.isUncastStackCopy g.events (eo.id.getD ⟨0⟩) &&
                              fromZone?.all (· == fromZ.kind) &&
                              notFromZone?.all (· != fromZ.kind) then
                            let prevObj := lkiEventObjectAsGameObject eo
                            if g.evalStaticPredFull src srcCtrl prevObj spellPred &&
                                manaSpentPred?.all (spellMatchesManaSpentPred g prevObj) then
                              cnt := cnt + 1
                        | _ => pure ()
                      return cnt
                    prevCnt + 1 == n
                if nthOk then
                  let effKw :=
                    if costEqualManaCost then
                      let rawMc := (g.baseCard spell).manaCost
                      match kw with
                      | .replicate _ => .replicate (CostSpec.ofMana rawMc)
                      | other => other
                    else kw
                  for _ in [0:count] do
                    out := out.push (src.id, effKw, abTs, gainAsYouCast)
            | _ => pure ()
      | _ => pure ()
  return out

/-- Whether permanent `o` can't be beamed up (returned to hand as a beam-me-up cost, CR 702.196a). -/
def cantBeBeamedUp (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .game (.cantBeBeamedUp rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether an active continuous effect or static ability prevents permanent `o` from
phasing in (CR 702.26 / Disciple of Caelus Nin: `"Permanents can't phase in."`). -/
def cantPhaseInByRule (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantPhaseIn oid) d => oid == o.id && g.durationActive d
    | _ => false) ||
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.cantPhaseIn sc) =>
            g.evalStaticPredFull src srcCtrl o sc.pred
          | _ => false

/-- Whether permanent `o` can't phase in during an untap step (CR 702.26). -/
def cantPhaseIn (g : Game) (o : GameObject) : Bool :=
  o.status.phasedOutUntilSourceLeaves.isSome ||
  o.status.phasedOutUntilPlaneswalk ||
  o.status.phasedOutPermanently ||
  g.cantPhaseInByRule o

/-- Whether an active rule says triggered abilities controlled by `p` can't cause `p` to
sacrifice or exile permanent `o` (CR 101.2 / The Master, Multiplied). -/
def cantSacrificeOrExileFromOwnTriggersRule (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.cantSacrificeOrExileFromOwnTriggers pred) d =>
      q == p && g.durationActive d && g.evalStaticPredFull o p o pred
    | _ => false) ||
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.cantSacrificeOrExileFromOwnTriggers who pred) =>
            g.matchStaticPlayerFilterFull src srcCtrl who p &&
              g.evalStaticPredFull src srcCtrl o pred
          | _ => false

/-- Whether triggered abilities controlled by `p` can't cause `p` to sacrifice or exile
permanent `o` (CR 101.2 / The Master, Multiplied). -/
def cantSacrificeOrExileFromOwnTriggers (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let resolvingOwnTrigger : Bool :=
    match g.stack.back? with
    | some top =>
      top.controller == p &&
        (top.delayedTrigger.isSome || (g.findObject? top.objectId).any (fun so => so.triggeredAbility.isSome))
    | none => false
  resolvingOwnTrigger &&
    (g.activeEffects.any (fun (_, s) =>
      match s with
      | .playerRule q (.cantSacrificeOrExileFromOwnTriggers pred) d =>
        q == p && g.durationActive d && g.evalStaticPredFull o p o pred
      | _ => false) ||
    g.battlefieldAndEmblems.any fun src =>
      let srcCtrl := g.controllerOf src |>.getD src.owner
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .player (.cantSacrificeOrExileFromOwnTriggers who pred) =>
              g.matchStaticPlayerFilterFull src srcCtrl who p &&
                g.evalStaticPredFull src srcCtrl o pred
            | _ => false)

/-- Whether `o`'s controller may choose not to untap `o` during their untap step (CR 502.3). -/
def mayChooseNotToUntap (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .game (.mayChooseNotToUntap rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether `p` can't sacrifice permanent `o` (CR 701.21a).
When `causeCtrl?` is `some cc`, rules with `fromOpponentSpellsOrAbilities := true`
(`Sigarda, Host of Herons`) also apply if `cc` is an opponent of `p`. -/
def cantSacrificeObject (g : Game) (p : PlayerId) (o : GameObject)
    (causeCtrl? : Option PlayerId := none) : Bool :=
  g.cantSacrificeOrExileFromOwnTriggers p o ||
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.cantSacrificeObjects ids) d =>
      q == p && ids.contains o.id && g.durationActive d
    | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.cantSacrifice pf pred fromOppOnly) =>
            let causeOk :=
              if fromOppOnly then
                match causeCtrl? with
                | some cc => cc != p && !g.areTeammates p cc
                | none => false
              else true
            causeOk &&
              g.matchStaticPlayerFilterFull src srcCtrl pf p &&
                g.evalStaticPredFull src srcCtrl o pred
          | _ => false

/-- Whether permanent `o` can't transform due to daybound/nightbound, an active
`GameRule.cantTransform`, or a battlefield static `StaticGameRule.cantTransform`
(e.g. `Bound by Moonsilver`, CR 701.27 / 101.2). -/
def cantTransformFull (g : Game) (o : GameObject) : Bool :=
  g.cantTransform o ||
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .game (.cantTransform rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
      | _ => false

/-- All madness costs currently available for `p` discarding card `o` (CR 702.35a),
combining printed `KeywordAbility.madness` with battlefield static `StaticPlayRule.grantMadness`
abilities (e.g. `Falkenrath Gorger`). -/
def effectiveMadnessCosts (g : Game) (p : PlayerId) (o : GameObject) : Array CostSpec := Id.run do
  let mut costs : Array CostSpec := o.printed.madnessCosts
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? r =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          let rules := match r with | .all rs => rs | one => #[one]
          for rr in rules do
            match rr with
            | .play (.grantMadness pf pred fixedCost?) =>
              if o.owner == p && !o.isOnBattlefield &&
                  g.matchStaticPlayerFilterFull src srcCtrl pf p &&
                  g.evalStaticPredFull src srcCtrl o pred then
                let c := fixedCost?.getD (CostSpec.ofMana o.printed.manaCost)
                if !costs.contains c then costs := costs.push c
            | _ => pure ()
      | _ => pure ()
  return costs

/-- Whether `p` doesn't lose the game for having 0 or less life (CR 104.3b / 704.5a). -/
def dontLoseForZeroLife (g : Game) (p : PlayerId) : Bool :=
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.dontLoseForZeroLife pf) => g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- Whether a battlefield static `StaticPlayerRule.cantPlayFromZone` rule (e.g. Tomik,
Distinguished Advokist: `"Your opponents can't play land cards from graveyards."`) prevents
player `p` from playing or casting `card` from its current zone (CR 101.2 / 305.1 / 601.2). -/
def cantPlayCardFromZoneStatic (g : Game) (p : PlayerId) (card : GameObject) : Bool :=
  let evalCard := unmaskExiledForPlay card
  g.anyBattlefieldStaticRuleMatching staticHasCantPlayFromZone fun src srcCtrl outerScope? r =>
    outerScope?.isNone &&
      match r with
      | .player (.cantPlayFromZone who blockedZ cardPred) =>
        evalCard.zone.kind == blockedZ &&
          g.matchStaticPlayerFilterFull src srcCtrl who p &&
          (cardPred == .anyObject || g.evalStaticPredFull src srcCtrl evalCard cardPred)
      | _ => false

/-- Whether an active `PlayerRule.cantPlayFromZone` continuous effect prevents `p` from
playing or casting `card` from its current zone, evaluating arbitrary `cardPred`
(CR 101.2 / 305.1 / 601.2). -/
def cantPlayCardFromZoneByRule (g : Game) (p : PlayerId) (card : GameObject) : Bool :=
  let evalCard := unmaskExiledForPlay card
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q (.cantPlayFromZone blockedZ cardPred) d =>
      q == p && evalCard.zone.kind == blockedZ && g.durationActive d &&
        (cardPred == .anyObject || g.evalStaticPredFull evalCard p evalCard cardPred)
    | _ => false

/-- If `card` has an active self-restriction `StaticPlayRule.castOnlyFromZone z`
(e.g. *Haakon, Stromgald Scourge*: `"You may cast Haakon from your graveyard, but not
from anywhere else."`), returns `some z` (CR 101.2 / 113.6c). -/
def cardCastOnlyFromZone? (g : Game) (card : GameObject) : Option ZoneKind :=
  let evalCard := unmaskExiledForPlay card
  let ls := g.layerSummary
  let bc := g.fastBaseCard ls.hasCopy evalCard
  let mayHave :=
    bc.staticAbilities.any (staticDirectlyOrTransitivelyMatches staticHasCastOnlyFromZone 3) ||
      ls.hasGrantedStaticAbilities ||
      g.hasPeerOrEmblemStaticLayer6 evalCard staticHasCastOnlyFromZone (some ls.hasCopy)
  if !mayHave then none
  else
    (g.staticAbilities evalCard ++ bc.staticAbilities).findSome? fun ab =>
      match ab with
      | .ruleModifying cond? rm =>
        if cond?.all (fun c => g.evalStaticCondFull evalCard evalCard.owner c) then
          rm.flatten.findSome? fun
            | .play (.castOnlyFromZone z) => some z
            | _ => none
        else none
      | _ => none

/-- Whether `p` is prevented by a card's own `castOnlyFromZone` restriction (CR 101.2 /
113.6c, e.g. *Haakon, Stromgald Scourge*), a continuous `PlayerRule` (`cantCastOutsideZone`
or `cantPlayFromZone`), or a battlefield static `StaticPlayerRule.cantPlayFromZone` from
casting `card` from its current zone (CR 101.2 / 601.2). -/
def cantCastCardFromZone (g : Game) (p : PlayerId) (card : GameObject) : Bool :=
  (match g.cardCastOnlyFromZone? card with
   | some .graveyard => !(card.zone == .graveyard p && card.owner == p)
   | some .hand => card.zone != .hand p
   | some .exile => card.zone != .exile
   | some z => card.zone.kind != z
   | none => false) ||
  g.cantCastFromZoneByRule p card.zone.kind ||
    g.cantPlayCardFromZoneByRule p card ||
    g.cantPlayCardFromZoneStatic p card

/-- Whether `p` is prevented by a continuous `PlayerRule.cantPlayFromZone` or battlefield
static `StaticPlayerRule.cantPlayFromZone` from playing land `card` from its current zone
(CR 101.2 / 305.1). -/
def cantPlayLandCardFromZone (g : Game) (p : PlayerId) (card : GameObject) : Bool :=
  g.cantPlayLandFromZoneByRule p card.zone.kind ||
    g.cantPlayCardFromZoneByRule p card ||
    g.cantPlayCardFromZoneStatic p card

/-- Whether a battlefield static `GameRuleMod.cantEnterFromZones` rule (e.g. *Soulless Jailer*,
*Grafdigger's Cage*, *Weathered Runestone*, CR 101.2) prevents `card` from entering the
battlefield from its current zone. -/
def cantEnterBattlefieldFromZone (g : Game) (card : GameObject) : Bool :=
  !card.printed.isToken &&
    g.anyBattlefieldStaticRuleMatching staticHasCantEnterFromZones fun src srcCtrl outerScope? r =>
      outerScope?.isNone &&
        match r with
        | .game (.cantEnterFromZones cardPred zones) =>
          zones.contains card.zone.kind && g.evalStaticPredFull src srcCtrl card cardPred
        | _ => false

/-- Whether `target` can't be targeted by `source` (controlled by `sourceCtrl`, `isAbility` indicating an ability vs spell, CR 115). -/
def cantBeTargetedBySource (g : Game) (target source : GameObject) (sourceCtrl : PlayerId)
    (isAbility : Bool) : Bool :=
  let matchesRule (holder : GameObject) (holderCtrl : PlayerId) (srcPred : ObjectPred)
      (ctrl? : Option PlayerFilter) (abOnly : Bool) : Bool :=
    (!abOnly || isAbility) &&
      ctrl?.all (fun pf => g.matchStaticPlayerFilterFull holder holderCtrl pf sourceCtrl) &&
      g.evalStaticPredFull holder holderCtrl source srcPred
  g.anyStaticRuleForMatching target staticHasCantBeTargetedBy fun src srcCtrl outerScope? r =>
    match r with
    | .game (.cantBeTargetedBy rs sp cf? abOnly) =>
      g.ruleScopeMatches src srcCtrl target outerScope? rs && matchesRule src srcCtrl sp cf? abOnly
    | _ => false

/-- Counter kind that can be removed from `o` instead of destroying it via a
`.saveFromDestroyRemoveCounters` static replacement (CR 614.1a). -/
def saveFromDestroyCounterKind? (g : Game) (o : GameObject) : Option CounterKind :=
  if !o.isOnBattlefield then none
  else
    g.battlefield.findSome? fun src =>
      let srcCtrl := g.controllerOf src |>.getD src.owner
      (g.staticAbilities src).findSome? fun ab =>
        match ab with
        | .replacement cond? spec =>
          if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
            spec.flatten.findSome? fun
              | .saveFromDestroyRemoveCounters sc k =>
                if o.status.counterCount k > 0 && g.matchesStaticScopeFull src srcCtrl o sc then
                  some k
                else none
              | _ => none
          else none
        | _ => none

/-- Evaluate a `Condition` or `ObjectPred` that may mention evaluated power/toughness
and Layer 6 keywords (for combat blocking rules such as `cantBeBlockedIfPowerAtMost` /
`smallCreaturesYouControlUnblockable`). -/
private def evalCombatStatPred (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) : Bool :=
  g.evalStaticPredFull src srcCtrl target pred

/-- Whether `o` can't be blocked, printed or granted in Layer 6
(CR 509.1b / 611.2a / 613.1f), or while its power/toughness satisfies a combat rule. -/
def hasCantBeBlocked (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot || !o.isOnBattlefield then
    (g.staticAbilities o).any fun ab =>
      ab.anyRuleWithScope fun cond? outerScope? r =>
        outerScope?.isNone && cond?.isNone &&
          match r with
          | .combat (.cantBeBlocked .self) => true
          | _ => false
  else
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .combat (.cantBeBlocked rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
      | _ => false

/-- Minimum number of creatures required to block `o`, or `0` if unrestricted.
Menace is 2; Troll of Khazad-dûm is 3. -/
def minBlockersRequired (g : Game) (o : GameObject) : Nat :=
  let fromStatic :=
    g.battlefield.foldl (fun acc src =>
      let srcCtrl := g.controllerOf src |>.getD src.owner
      (g.staticAbilities src).foldl (fun acc ab =>
        let stepRules (acc : Nat) (cond? : Option Condition) (outerScope? : Option ObjectFilter)
            (rule : RuleModification) : Nat :=
          if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
            rule.flatten.foldl (fun a r =>
              match r with
              | .combat (.minBlockers rs n) =>
                if g.ruleScopeMatches src srcCtrl o outerScope? rs then max a n else a
              | _ => a) acc
          else acc
        match ab with
        | .ruleModifying cond? rule => stepRules acc cond? none rule
        | .continuous cond? outerSc mod =>
          mod.flatten.foldl (fun a m =>
            match m with
            | .applyRule rule => stepRules a cond? (some outerSc) rule
            | _ => a) acc
        | _ => acc) acc) 0
  max fromStatic (if g.hasMenace o then 2 else 0)

/-- Maximum number of creatures that may block `o`, if a static caps it. -/
def maxBlockersAllowed (g : Game) (o : GameObject) : Option Nat :=
  g.battlefield.foldl (fun acc src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).foldl (fun acc ab =>
      let stepRules (acc : Option Nat) (cond? : Option Condition) (outerScope? : Option ObjectFilter)
          (rule : RuleModification) : Option Nat :=
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.maxBlockers rs n) =>
              if g.ruleScopeMatches src srcCtrl o outerScope? rs then
                some (match a with | some m => min m n | none => n)
              else a
            | _ => a) acc
        else acc
      match ab with
      | .ruleModifying cond? rule => stepRules acc cond? none rule
      | .continuous cond? outerSc mod =>
        mod.flatten.foldl (fun a m =>
          match m with
          | .applyRule rule => stepRules a cond? (some outerSc) rule
          | _ => a) acc
      | _ => acc) acc) none

/-- True when `n` blockers is a legal number for `attacker` (CR 702.111b).
Zero is always legal (the attacker is unblocked). -/
def legalBlockerCount (g : Game) (attacker : GameObject) (n : Nat) : Bool :=
  let need := g.minBlockersRequired attacker
  let underMax :=
    match g.maxBlockersAllowed attacker with
    | none => true
    | some m => n ≤ m
  (n == 0 || need <= 1 || n >= need) && underMax

/-- Additional number of attackers `blocker` may block each combat from static
`StaticCombatRule.canBlockAdditional` rules (CR 509.1a, e.g. Entourage of Trest). -/
def additionalBlockCapacity (g : Game) (blocker : GameObject) : Nat :=
  g.battlefieldAndEmblems.foldl (fun acc src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).foldl (fun acc ab =>
      let stepRules (acc : Nat) (cond? : Option Condition) (outerScope? : Option ObjectFilter)
          (rule : RuleModification) : Nat :=
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.canBlockAdditional rs n) =>
              if g.ruleScopeMatches src srcCtrl blocker outerScope? rs then a + n else a
            | _ => a) acc
        else acc
      match ab with
      | .ruleModifying cond? rule => stepRules acc cond? none rule
      | .continuous cond? outerSc mod =>
        mod.flatten.foldl (fun a m =>
          match m with
          | .applyRule rule => stepRules a cond? (some outerSc) rule
          | _ => a) acc
      | _ => acc) acc) 0

/-- True when `attacker` can't be blocked unless all creatures defending player controls
block it (Tromokratis, CR 509.1b). -/
def cantBeBlockedUnlessAllBlock (g : Game) (attacker : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.cantBeBlockedUnlessAllBlock rs) => g.ruleScopeMatches src srcCtrl attacker outerScope? rs
    | _ => false

/-- Active player who chooses which creatures block and how they block this combat
(Odric, Master Tactician, CR 509.1). -/
def blockerChooser? (g : Game) : Option PlayerId := Id.run do
  let mut chooser? : Option PlayerId := none
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.youChooseBlockers p) d =>
      if g.durationActive d && g.stillInGame p then
        chooser? := some p
    | _ => pure ()
  return chooser?

/-- True when lethal damage dealt to `o` is determined by its power rather than its
toughness (Zilortha, Strength Incarnate, CR 704.5g / 510.1c). -/
def usesPowerForLethalDamage (g : Game) (o : GameObject) : Bool :=
  g.anyBattlefieldStaticRule fun src srcCtrl _ r =>
    match r with
    | .game (.lethalDamageByPower filter) => g.evalStaticPredFull src srcCtrl o filter.pred
    | _ => false

/-- Stat used to determine lethal damage for creature `o` (`power` under Zilortha,
otherwise `toughness`; CR 704.5g / 510.1c / 702.19b). -/
def lethalDamageStat (g : Game) (o : GameObject) : Int :=
  if g.usesPowerForLethalDamage o then g.power o else g.toughness o

/-- Maximum number of loyalty abilities of `o` that `p` may activate this turn
(CR 606.3, Oath of Teferi non-stacking `setMaxPerTurn`, The Chain Veil cumulative `+extra`). -/
def loyaltyActivationLimit (g : Game) (p : PlayerId) (o : GameObject) : Nat := Id.run do
  let mut baseMax : Nat := 1
  let mut bonus : Nat := 0
  for src in g.battlefieldAndEmblems do
    let srcCtrl := g.you src
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (g.evalStaticCondFull src srcCtrl) then
          for rm in rule.flatten do
            match rm with
            | .player (.extraAbilityActivation .loyalty sc n setMax) =>
              if sc.zones.zones.contains o.zone.kind && g.evalStaticPredFull src srcCtrl o sc.pred then
                if setMax then baseMax := max baseMax n
                else bonus := bonus + n
            | _ => pure ()
      | _ => pure ()
  for (_, eff) in g.activeEffects do
    match eff with
    | .playerRule q (.extraAbilityActivation .loyalty sc n setMax srcId?) d =>
      let evalSrc : GameObject :=
        match srcId? with
        | some sid =>
          (g.findObject? sid).getD { (default : GameObject) with id := sid, owner := q, controller := some q }
        | none => o
      if q == p && g.durationActive d &&
          sc.zones.zones.contains o.zone.kind && g.evalStaticPredFull evalSrc q o sc.pred then
        if setMax then baseMax := max baseMax n
        else bonus := bonus + n
    | _ => pure ()
  return baseMax + bonus

/-- True when `o` has already reached its CR 606.3 loyalty activation limit for `p` this turn. -/
def loyaltyActivationLimitReached (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.loyaltyActivationCountThisTurn o.id ≥ g.loyaltyActivationLimit p o

/-- Creatures with flying can't attack this player or block their creatures. -/
def leftoverFlyingRestriction (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (fun o =>
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull o p c) &&
          match r with
          | .combat (.cantAttackPlayer (.all #[.hasType .creature, .hasKeyword (.simple .flying)]) .you none true) => true
          | _ => false)

/-- True when `attacker` has any `.landwalk pred` keyword (already Layer-3
text-changed in Layer 6) and `defender` controls a matching land (CR 702.14). -/
def isLandwalkUnblockable (g : Game) (attacker : GameObject) (defender : PlayerId) : Bool :=
  let atkCtrl := (g.controllerOf attacker).getD attacker.owner
  (g.currentKeywords attacker).any fun
    | .landwalk pred =>
      (g.permanentsOf defender).any fun land =>
        g.isLand land && g.evalStaticPredFull attacker atkCtrl land pred
    | .simple (.playtest .planeswalkerwalk) =>
      (g.permanentsOf defender).any fun pw => g.isPlaneswalker pw
    | _ => false

/-- Whether `blocker` may be assigned to `attacker` as one creature in a
declaration (CR 509.1b / 702.13b / 702.14 / 702.16f / 702.98a / 702.147a / 805.10d–e / 810.7). Menace is not a pairwise restriction. -/
def canBlock (g : Game) (blocker attacker : GameObject) : Bool :=
  let defender := g.defendingPlayerOf attacker
  let landwalkUnblockable := g.isLandwalkUnblockable attacker defender
  let controlledByDefendingTeam :=
    g.controlledBy blocker defender ||
      g.livingPlayers.any (fun m => g.areTeammates defender m.id && g.controlledBy blocker m.id)
  let blockedByStaticRule :=
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .combat (.cantBeBlockedBy rs pred) =>
        g.ruleScopeMatches src srcCtrl attacker outerScope? rs &&
          g.evalCombatStatPred src srcCtrl blocker pred
      | _ => false
  let blockedByCantBlockMatching :=
    g.battlefieldAndEmblems.any (fun src =>
      let srcCtrl := g.you src
      (g.staticAbilities src).any fun
        | .ruleModifying cond? rule =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            rule.flatten.any fun
              | .combat (.cantBlockMatching bp ap) =>
                g.evalCombatStatPred src srcCtrl blocker bp &&
                  g.evalCombatStatPred src srcCtrl attacker ap
              | _ => false
        | _ => false) ||
    g.activeEffects.any fun (_, eff) =>
      match eff with
      | .gameRule (.cantBlockMatching bId ctrl ap) d =>
        bId == blocker.id && g.durationActive d &&
          g.evalStaticPredFull blocker ctrl attacker ap
      | _ => false
  blocker.isOnBattlefield && g.isCreature blocker && !g.isBattle blocker &&
  controlledByDefendingTeam && !blocker.status.tapped &&
  blocker.status.blocking.size < 1 + g.additionalBlockCapacity blocker && !g.cantBlockUntilEot blocker &&
  !g.hasDecayed blocker &&
  !(g.hasUnleash blocker && blocker.status.plusOnePlusOne > 0) &&
  g.mayDeclareAsBlocker blocker &&
  (!g.creaturesWithoutFlyingCantBlock || g.hasFlying blocker) &&
  attacker.status.attacking &&
  !g.protectedFrom attacker blocker &&
  !g.hasCantBeBlocked attacker &&
  !landwalkUnblockable &&
  !blockedByStaticRule &&
  !blockedByCantBlockMatching &&
  (!g.hasFlying attacker ||
    g.hasFlying blocker || g.hasReach blocker) &&
  (!g.hasFear attacker || g.isArtifact blocker || (g.colors blocker).contains .black) &&
  (!g.hasIntimidate attacker || g.isArtifact blocker || (g.colors blocker).sharesColor (g.colors attacker)) &&
  (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) &&
  (!g.hasSkulk attacker || g.snapshotPower blocker ≤ g.snapshotPower attacker) &&
  !(g.players.any fun pl =>
      pl.theRingAbilities ≥ 1 && pl.ringBearerId == some attacker.id &&
        g.controlledBy attacker pl.id && g.snapshotPower blocker > g.snapshotPower attacker) &&
  !(g.hasFlying blocker &&
    match g.controllerOf attacker with
    | some p => g.leftoverFlyingRestriction p
    | none => false) &&
  (!(g.hasShadow attacker) || g.hasShadow blocker) &&
  (!(g.hasShadow blocker) || g.hasShadow attacker) &&
  !(g.cantBeBlockedByPlayer attacker).any (g.controlledBy blocker ·) &&
  !(g.cantBeBlockedExceptByHasteUntilEot attacker && !g.hasHaste blocker) &&
  !(g.cantBeBlockedUnlessAttackingOwner attacker && g.defendingPlayerOf attacker != attacker.owner)

/-- True when `id` is the source of a chapter ability waiting or on the stack
(CR 715.4). -/
def sagaChapterPending (g : Game) (id : ObjectId) : Bool :=
  let waiting :=
    g.waitingTriggers.any (fun wt =>
      wt.source.id == id && wt.ability.isSagaChapter)
  let stacked :=
    g.stack.any (fun e =>
      match g.findObject? e.objectId with
      | some o =>
        o.sourceId == some id &&
          o.triggeredAbility.any (·.isSagaChapter)
      | none => false)
  waiting || stacked

/-- True when `id` is the source of any triggered ability (including its intrinsic
Siege defeated trigger, CR 310.12b) that has triggered and hasn't yet left the stack
(CR 704.5v / 310.7). -/
def siegeTriggeredAbilityPending (g : Game) (id : ObjectId) : Bool :=
  let waiting :=
    g.waitingTriggers.any (fun wt =>
      wt.source.id == id ||
        match wt.delayedTrigger with
        | some (.siegeDefeated bid, _) => bid == id
        | _ => false)
  let stacked :=
    g.stack.any (fun e =>
      (match e.delayedTrigger with
        | some (.siegeDefeated bid, _) => bid == id
        | _ => false) ||
      match g.findObject? e.objectId with
      | some o => o.sourceId == some id && o.triggeredAbility.isSome
      | none => false)
  waiting || stacked

/-- True when phenomenon `id` has a triggered ability waiting to be put on the stack
or currently on the stack (CR 704.6f / 312.7). -/
def phenomenonTriggerPending (g : Game) (id : ObjectId) : Bool :=
  let waiting :=
    g.waitingTriggers.any fun wt =>
      wt.source.id == id
  let stacked :=
    g.stack.any fun e =>
      match g.findObject? e.objectId with
      | some o => o.sourceId == some id && o.triggeredAbility.isSome
      | none => false
  waiting || stacked

/-- True when at least one attacking creature on the battlefield is currently attacking
battle `id` (CR 704.5x). -/
def battleIsBeingAttacked (g : Game) (id : ObjectId) : Bool :=
  g.battlefield.any (fun o =>
    o.status.attacking && o.status.attackingTarget == some (.battle id))

/-- The player has hexproof (unconditional or from `src?`) from opponents via any
battlefield permanent, command-zone emblem static ability, or active `PlayerRule.hexproof`
continuous effect (CR 114.4 / 611.2c / 702.11c–d). -/
def playerHasHexproof (g : Game) (p : PlayerId) (src? : Option GameObject := none) : Bool :=
  (g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := g.you src
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.hexproof who none) =>
            g.matchStaticPlayerFilterFull src srcCtrl who p
          | .player (.hexproof who (some q)) =>
            g.matchStaticPlayerFilterFull src srcCtrl who p &&
              match src? with
              | some s => g.matchesQualityFilter src s q
              | none => false
          | _ => false) ||
  (g.activeEffects.any fun (_, e) =>
    match e with
    | .playerRule q (.hexproof from? srcId? _) d =>
      q == p && g.durationActive d &&
        match from? with
        | none => true
        | some qf =>
          match src? with
          | none => false
          | some s =>
            let holder : GameObject :=
              (srcId?.bind g.damageSourceById?).getD
                { (default : GameObject) with id := noSourceSentinelId, owner := p, controller := some p }
            g.matchesQualityFilter holder s qf (youOverride? := some p)
    | _ => false)

/-- Damage already assigned on a “divided as you choose” stack entry (CR 601.2d). -/
def assignedDividedDamage (e : StackEntry) : Nat :=
  e.dividedDamage.foldl (· + ·) 0

/-- True when `ts` is a divided-counters spec with `"up to"` (e.g. Lathiel, the Bounteous Dawn),
so 0 targets and partial counter distributions are legal even when the total budget is positive.
Contrast mandatory divided damage/counters (e.g. Polukranos with `X > 0`), which still require
at least 1 target and full assignment (CR 601.2d / 603.3d). -/
def targetSpecIsUpToDivision (ts : TargetSpec) : Bool :=
  match ts.divisionInfo? with
  | some (.counters _ true, _, _) => true
  | _ => false

/-- Whether this stacked triggered ability still needs targets or a damage
division announced (CR 603.3d / 601.2d). -/
def triggerStillNeedsTargets (e : StackEntry) (ab : TriggeredAbility) : Bool :=
  match ab.dividedDamage? with
  | some (amount, _) =>
    if targetSpecIsUpToDivision ab.targetSpec then !e.targetsAnnounced
    else assignedDividedDamage e < amount
  | none =>
    if ab.targetSpec.allowsZero || ab.targetSpec.totalPositions > 1 then
      !e.targetsAnnounced
    else ab.requiresTarget && e.targets.isEmpty

/-- Stack entry for a triggered ability that still needs targets announced
(CR 603.3d). Oldest first so targets are chosen in the order abilities were
put on the stack. -/
def triggerNeedingTargets (g : Game) : Option StackEntry :=
  g.stack.find? (fun e =>
    match g.findObject? e.objectId with
    | some o =>
      match o.triggeredAbility, o.abilityEffect with
      | some _, some eff =>
        -- A modal trigger whose modes were chosen (CR 603.3c).
        match eff.dividedDamage? with
        | some (amount, _) =>
          if targetSpecIsUpToDivision eff.targets then !e.targetsAnnounced
          else assignedDividedDamage e < amount
        | none =>
          let spec := eff.targets
          if spec.maxTargetCount == 0 then false
          else if spec.allowsZero || spec.totalPositions > 1 then
            !e.targetsAnnounced
          else eff.requiresTarget && e.targets.isEmpty
      | some ab, none =>
        if ab.isModal then false
        else triggerStillNeedsTargets e ab
      | none, _ => false
    | none => false)

/-- Resolve the spell or ability source `GameObject` (live or LKI) for CR 702.16b
protection checks during target announcement and resolution. -/
def targetingSourceObject? (g : Game) (sourceId : Option ObjectId := none) : Option GameObject :=
  match sourceId with
  | some sid =>
    match g.findObject? sid with
    | some o =>
      if o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome) then
        o.sourceId.bind g.damageSourceById?
      else if o.zone == .battlefield && o.status.phasedOut then
        g.damageSourceById? sid
      else some o
    | none => g.damageSourceById? sid
  | none =>
    match g.proposedSpell with
    | some prop =>
      if prop.kind == .spell then g.findObject? prop.spellId
      else prop.sourceId.bind g.damageSourceById?
    | none =>
      match g.resolvingSpell with
      | some spId => g.damageSourceById? spId
      | none =>
        match g.resolvingAbility with
        | some abId =>
          match g.findObject? abId with
          | some abObj => abObj.sourceId.bind g.damageSourceById?
          | none => g.currentResolvingContext?.bind (fun (src?, _) => src?.bind g.damageSourceById?)
        | none =>
          match g.currentResolvingContext? with
          | some (some sid, _) => g.damageSourceById? sid
          | _ =>
            match g.pending with
            | .chooseTargets _ =>
              match g.triggerNeedingTargets with
              | some e =>
                match g.findObject? e.objectId with
                | some o => o.sourceId.bind g.damageSourceById?
                | none => none
              | none => none
            | _ => none

/-- Whether battlefield permanent `em` grants `target` player protection from `src?`
via a `.player (.protectionFrom who q)` static ability (CR 702.16b,e,j). When `src?`
is `none`, only `.everything` matches. -/
def permanentGrantsPlayerProtectionFrom (g : Game) (em : GameObject) (target : PlayerId)
    (src? : Option GameObject) : Bool :=
  let emCtrl := g.you em
  (g.staticAbilities em).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull em emCtrl c) &&
        match r with
        | .player (.protectionFrom who q) =>
          g.matchStaticPlayerFilterFull em emCtrl who target &&
            match src? with
            | some src => g.matchesProtectionQuality em src q
            | none => q == .everything
        | _ => false

/-- Whether `target` has protection from `src?` granted by any battlefield permanent
or command-zone emblem's `.player (.protectionFrom ..)` static ability (CR 114.4 / 702.16b,e,j). -/
def playerProtectedFromStatic (g : Game) (target : PlayerId) (src? : Option GameObject) : Bool :=
  (g.boardStaticsCandidates staticHasPlayerProtection).any fun em =>
    g.permanentGrantsPlayerProtectionFrom em target src?

/-- Whether a `PlayerRule.protectionFrom q srcId? ctrl?` active effect on `target`
protects `target` from `src?` (CR 702.16b,e,j). When `src?` is `none`, only
`.everything` matches. -/
def playerProtectionRuleMatches (g : Game) (target : PlayerId) (q : ProtectionQuality)
    (srcId? : Option ObjectId) (_ctrl? : Option PlayerId) (src? : Option GameObject) : Bool :=
  match src? with
  | some src =>
    let holder : GameObject :=
      (srcId?.bind g.damageSourceById?).getD
        { (default : GameObject) with id := noSourceSentinelId, owner := target, controller := some target }
    g.matchesProtectionQuality holder src q (youOverride? := some target)
  | none => q == .everything

/-- Whether `target` has protection from `src?` granted by an active
`PlayerRule.protectionFrom` continuous effect (CR 702.16b,e,j). -/
def playerProtectedFromRule (g : Game) (target : PlayerId) (src? : Option GameObject) : Bool :=
  g.activeEffects.any fun (_, e) =>
    match e with
    | .playerRule p (.protectionFrom q srcId? ctrl?) d =>
      p == target && g.durationActive d &&
        g.playerProtectionRuleMatches target q srcId? ctrl? src?
    | _ => false

/-- Whether `target` has protection from `src?` via either `.protectionFromEverything`,
an active `PlayerRule.protectionFrom` effect, or a static permanent/emblem ability
(CR 114.4 / 702.16b,e,j). -/
def playerProtectedFrom (g : Game) (target : PlayerId) (src? : Option GameObject) : Bool :=
  g.protectionFromEverything target ||
    g.playerProtectedFromStatic target src? ||
    g.playerProtectedFromRule target src?

/-- Whether battlefield Aura `auraObj` may enchant player `p` after Layer 4 and
Layer 6 evaluation, including player protection and CR 303.4a `enchantRestriction`
(CR 303.4 / 702.16c / 704.5m). -/
def auraObjCanEnchantPlayer (g : Game) (p : PlayerId) (auraObj : GameObject) : Bool :=
  let statics := g.staticAbilities auraObj
  let auraCtrl := g.you auraObj
  g.stillInGame p && !g.isCreature auraObj && !g.isBattle auraObj &&
    !g.playerProtectedFrom p (some auraObj) &&
    match statics.findSome? StaticAbility.enchantRestriction? with
    | none => false
    | some slot =>
      let matchesDom (dom : TargetDomain) : Bool :=
        match dom with
        | .player pf => g.matchStaticPlayerFilterFull auraObj auraCtrl pf p
        | .anyOf ds => ds.any fun
            | .player pf => g.matchStaticPlayerFilterFull auraObj auraCtrl pf p
            | _ => false
        | _ => false
      matchesDom slot.domain

/-- Hexproof and player protection stop targeting a player (CR 702.11c / 702.16j). -/
def playerCanBeTargetedBy (g : Game) (caster target : PlayerId)
    (sourceId : Option ObjectId := none) : Bool :=
  let src? := g.targetingSourceObject? sourceId
  let protBlock := g.playerProtectedFrom target src?
  g.stillInGame target &&
    (caster == target || g.areTeammates caster target || !g.playerHasHexproof target src?) &&
    !protBlock

/-- Creatures currently blocking `attackerId` (CR 506.4 / 509.1g). -/
def blockersOf (g : Game) (attackerId : ObjectId) : Array GameObject :=
  if !(g.findObject? attackerId).any (fun a => a.isOnBattlefield && a.status.attacking) then #[]
  else g.battlefield.filter (fun b => b.status.blocking.contains attackerId)

/-- Attacking creatures `blocker` is still blocking (CR 510.1d). -/
def creaturesBlockedBy (g : Game) (blocker : GameObject) : Array GameObject :=
  blocker.status.blocking.filterMap (fun id =>
    match g.findObject? id with
    | some a =>
      if a.isOnBattlefield && a.status.attacking then some a else none
    | none => none)

/-- Global cap on how many creatures may attack each combat overall
(CR 508.1c, e.g. Dueling Grounds). -/
def maxAttackersEachCombat? (g : Game) : Option Nat := Id.run do
  let mut cap? : Option Nat := none
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .combat (.maxAttackersEachCombat n) =>
              cap? := some (match cap? with | some prev => min prev n | none => n)
            | _ => pure ()
      | _ => pure ()
  return cap?

/-- Global cap on how many creatures may block each combat overall
(CR 509.1b, e.g. Dueling Grounds). -/
def maxBlockersEachCombat? (g : Game) : Option Nat := Id.run do
  let mut cap? : Option Nat := none
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .combat (.maxBlockersEachCombat n) =>
              cap? := some (match cap? with | some prev => min prev n | none => n)
            | _ => pure ()
      | _ => pure ()
  return cap?

/-- Whether blocked attacking creature `o`'s controller may have it assign its combat
damage as though it weren't blocked (CR 510.1c, e.g. Ruxa, Patient Professor). -/
def creatureMayAssignDamageAsUnblocked (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield &&
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .combat (.mayAssignDamageAsUnblocked sc) => g.matchesStaticScopeFull src srcCtrl o sc
          | _ => false

/-- Whether permanent `o` can't be regenerated (CR 701.19, e.g. Disintegrate). -/
def cantBeRegenerated (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantBeRegenerated oid) d => oid == o.id && g.durationActive d
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .game (.cantBeRegenerated rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Whether player `p` is forbidden from playing lands (CR 305.3 / 101.2, e.g. Ward of Bones). -/
def playerCantPlayLands (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q .cantPlayLands d => q == p && g.durationActive d
    | _ => false) ||
  (g.boardStaticsCandidates staticHasCantPlayLands).any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.cantPlayLands pf) => g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- Whether player `p` may spend mana of color `manaColor` (`none` = colorless) as though it
were mana of any color when paying for `forSource?` (Chromatic Orrery, Quicksilver Elemental,
Agatha's Soul Cauldron). -/
def playerCanSpendManaAsAnyColor (g : Game) (p : PlayerId)
    (manaColor : Option Color := none) (forSource? : Option ObjectId := none) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.spendManaAsAnyColor fromColor? forSrc? none false abSrcPred?) d =>
      q == p && g.durationActive d &&
        fromColor?.all (fun c => manaColor == some c) &&
        forSrc?.all (fun sid => forSource? == some sid) &&
        abSrcPred?.all (fun pred =>
          forSource?.any fun sid =>
            (g.findObject? sid).any fun so => g.evalStaticPredFull so q so pred)
    | _ => false) ||
  (g.boardStaticsCandidates staticHasSpendManaAsAnyColor).any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.spendManaAsAnyColor pf fromColor? forAbilitiesOfThisOnly none false abSrcPred?) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p &&
              fromColor?.all (fun c => manaColor == some c) &&
              (!forAbilitiesOfThisOnly || forSource? == some src.id) &&
              abSrcPred?.all (fun pred =>
                forSource?.any fun sid =>
                  (g.findObject? sid).any fun so => g.evalStaticPredFull src srcCtrl so pred)
          | _ => false

/-- Whether player `p` may spend mana as though it were mana of any type when paying
for `forSource?` (CR 609.4b, e.g. Sharkey, Tyrant of the Shire). -/
def playerCanSpendManaAsAnyType (g : Game) (p : PlayerId)
    (forSource? : Option ObjectId := none) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.spendManaAsAnyColor none forSrc? none true abSrcPred?) d =>
      q == p && g.durationActive d &&
        forSrc?.all (fun sid => forSource? == some sid) &&
        abSrcPred?.all (fun pred =>
          forSource?.any fun sid =>
            (g.findObject? sid).any fun so => g.evalStaticPredFull so q so pred)
    | _ => false) ||
  (g.boardStaticsCandidates staticHasSpendManaAsAnyColor).any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.spendManaAsAnyColor pf none forAbilitiesOfThisOnly none true abSrcPred?) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p &&
              (!forAbilitiesOfThisOnly || forSource? == some src.id) &&
              abSrcPred?.all (fun pred =>
                forSource?.any fun sid =>
                  (g.findObject? sid).any fun so => g.evalStaticPredFull src srcCtrl so pred)
          | _ => false

/-- Whether `p` may spend mana of any type to cast `card` with face `face`
(CR 609.4b, e.g. Vizier of the Menagerie: "You can spend mana of any type to cast creature spells."). -/
def playerCanSpendAnyTypeManaForSpell (g : Game) (p : PlayerId) (card : GameObject)
    (face : CardDef) : Bool :=
  let spellObj : GameObject := { card with printed := face, controller := some p }
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.spendManaAsAnyColor none none spellPred? true none) d =>
      q == p && g.durationActive d &&
        spellPred?.all (fun pred => g.evalStaticPredFull spellObj p spellObj pred)
    | _ => false) ||
  (g.boardStaticsCandidates staticHasSpendManaAsAnyColor).any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.spendManaAsAnyColor pf none false spellPred? true none) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p &&
              spellPred?.all (fun pred => g.evalStaticPredFull src srcCtrl spellObj pred)
          | _ => false

/-- Whether player `p` may pay 1 life to add `{C}` any time they could activate a mana ability (Channel). -/
def playerCanPayLifeForColorlessAsManaAbility (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q .payLifeForColorlessAsManaAbility d => q == p && g.durationActive d
    | _ => false) ||
  (g.boardStaticsCandidates staticHasPayLifeForColorless).any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.payLifeForColorlessAsManaAbility pf) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- Augmenting-path DFS for Kuhn's bipartite matching (CR 509.1c), bounded structurally
by `fuel` (`numBlockers + 1`, which suffices because each recursive call marks an
unvisited blocker). -/
private def kuhnAugment (slotAdjs : Array (Array Nat)) (slot : Nat) :
    Nat → Array Bool → Array (Option Nat) → Bool × Array Bool × Array (Option Nat)
  | 0, visited, matchBlocker => (false, visited, matchBlocker)
  | fuel + 1, visited, matchBlocker => Id.run do
    let mut vis := visited
    let mut mb := matchBlocker
    for bi in slotAdjs.getD slot #[] do
      if !vis.getD bi true then
        vis := vis.setIfInBounds bi true
        match mb.getD bi none with
        | none =>
          mb := mb.setIfInBounds bi (some slot)
          return (true, vis, mb)
        | some prevSlot =>
          let (ok, vis', mb') := kuhnAugment slotAdjs prevSlot fuel vis mb
          vis := vis'
          mb := mb'
          if ok then
            mb := mb.setIfInBounds bi (some slot)
            return (true, vis, mb)
    return (false, vis, mb)

/-- Try adding `need` distinct blocker slots for requirement `reqIdx` (with eligible
blocker indices `reqAdj`) into an existing partial bipartite matching. -/
private def tryMatchReq (reqIdx need : Nat) (reqAdj : Array Nat) (numBlockers : Nat)
    (slotToReq : Array Nat) (slotAdjs : Array (Array Nat))
    (matchBlocker : Array (Option Nat)) :
    Option (Array Nat × Array (Array Nat) × Array (Option Nat)) := Id.run do
  let mut s2r := slotToReq
  let mut sadj := slotAdjs
  let mut mb := matchBlocker
  for _ in [0:need] do
    let slot := s2r.size
    s2r := s2r.push reqIdx
    sadj := sadj.push reqAdj
    let (ok, _, mb') :=
      kuhnAugment sadj slot (numBlockers + 1) (Array.replicate numBlockers false) mb
    if !ok then return none
    mb := mb'
  return some (s2r, sadj, mb)

/-- Exact branch-and-bound search for the maximum number of simultaneously satisfiable
CR 509.1c `"must be blocked if able"` requirements when at least one requirement needs
multiple blockers (e.g. menace) or blocker caps constrain the total count. -/
private def searchMaxMustBlock (reqData : Array (ObjectId × Nat × Array Nat))
    (numBlockers maxTotal : Nat) (rIdx curCount usedSlots : Nat)
    (slotToReq : Array Nat) (slotAdjs : Array (Array Nat)) (matchBlocker : Array (Option Nat))
    (best : Nat × Array Nat × Array (Option Nat)) :
    Nat → Nat × Array Nat × Array (Option Nat)
  | 0 => best
  | rem + 1 =>
    if curCount + (rem + 1) ≤ best.1 then best
    else
      match reqData[rIdx]? with
      | none => best
      | some (_, need, reqAdj) =>
        let best :=
          if usedSlots + need ≤ maxTotal then
            match tryMatchReq rIdx need reqAdj numBlockers slotToReq slotAdjs matchBlocker with
            | some (s2r', sadj', mb') =>
              let curCount' := curCount + 1
              let best' := if curCount' > best.1 then (curCount', s2r', mb') else best
              searchMaxMustBlock reqData numBlockers maxTotal (rIdx + 1) curCount' (usedSlots + need)
                s2r' sadj' mb' best' rem
            | none => best
          else best
        if curCount + rem ≤ best.1 then best
        else
          searchMaxMustBlock reqData numBlockers maxTotal (rIdx + 1) curCount usedSlots
            slotToReq slotAdjs matchBlocker best rem

/-- Greedily saturate remaining single-blocker slots for active `mustBeBlockedByAll`
attackers via Kuhn augmenting paths (transversal-matroid optimal given a fixed valid
matching of mandatory base slots, CR 509.1c). -/
private def fillExtraAllBlockSlots
    (activeExtras : Array (Nat × Nat × Array Nat))
    (numBlockers maxTotal : Nat) (curScore usedSlots : Nat)
    (slotToReq : Array Nat) (slotAdjs : Array (Array Nat))
    (matchBlocker : Array (Option Nat)) :
    Nat × Array Nat × Array (Option Nat) := Id.run do
  let mut score := curScore
  let mut used := usedSlots
  let mut s2r := slotToReq
  let mut sadj := slotAdjs
  let mut mb := matchBlocker
  for (rIdx, extraCap, reqAdj) in activeExtras do
    let mut k := 0
    while k < extraCap && used < maxTotal do
      match tryMatchReq rIdx 1 reqAdj numBlockers s2r sadj mb with
      | some (s2r', sadj', mb') =>
        s2r := s2r'
        sadj := sadj'
        mb := mb'
        used := used + 1
        score := score + 1
        k := k + 1
      | none => break
  return (score, s2r, mb)

/-- Exact branch-and-bound search for combined `mustBeBlockedIfAble` and
`mustBeBlockedByAll` requirements when menace or mixed requirements are present
(CR 509.1c). Each entry in `reqData` is `(attId, hasOne, hasAll, minNeed, maxCap, adj)`. -/
private def searchMaxMixedMustBlock
    (reqData : Array (ObjectId × Bool × Bool × Nat × Nat × Array Nat))
    (numBlockers maxTotal : Nat) (rIdx curOne curAllBase usedSlots : Nat)
    (activeExtras : Array (Nat × Nat × Array Nat))
    (slotToReq : Array Nat) (slotAdjs : Array (Array Nat))
    (matchBlocker : Array (Option Nat))
    (best : Nat × Array Nat × Array (Option Nat)) :
    Nat → Nat × Array Nat × Array (Option Nat)
  | 0 =>
    let (sc, s2r', mb') :=
      fillExtraAllBlockSlots activeExtras numBlockers maxTotal (curOne + curAllBase) usedSlots
        slotToReq slotAdjs matchBlocker
    if sc > best.1 then (sc, s2r', mb') else best
  | rem + 1 =>
    match reqData[rIdx]? with
    | none =>
      let (sc, s2r', mb') :=
        fillExtraAllBlockSlots activeExtras numBlockers maxTotal (curOne + curAllBase) usedSlots
          slotToReq slotAdjs matchBlocker
      if sc > best.1 then (sc, s2r', mb') else best
    | some (_, hasOne, hasAll, minNeed, maxCap, reqAdj) =>
      -- Upper bound: at most every remaining `hasOne` + at most `maxTotal` total `hasAll` blockers.
      let remOnes := (reqData.extract rIdx reqData.size).foldl (fun acc (_, ho, _, _, _, _) => if ho then acc + 1 else acc) 0
      let remAllMax := (reqData.extract rIdx reqData.size).foldl (fun acc (_, _, ha, _, mc, ad) =>
        if ha then acc + min ad.size mc else acc) 0
      let activeExtraMax := activeExtras.foldl (fun acc (_, ec, _) => acc + ec) 0
      let maxPossibleAll := min maxTotal (curAllBase + activeExtraMax + remAllMax)
      if curOne + remOnes + maxPossibleAll ≤ best.1 then best
      else
        let best :=
          if usedSlots + minNeed ≤ maxTotal then
            match tryMatchReq rIdx minNeed reqAdj numBlockers slotToReq slotAdjs matchBlocker with
            | some (s2r', sadj', mb') =>
              let nextOne := curOne + (if hasOne then 1 else 0)
              let nextAllBase := curAllBase + (if hasAll then minNeed else 0)
              let extraCap := if hasAll then min reqAdj.size maxCap - minNeed else 0
              let nextExtras :=
                if extraCap > 0 then activeExtras.push (rIdx, extraCap, reqAdj)
                else activeExtras
              searchMaxMixedMustBlock reqData numBlockers maxTotal (rIdx + 1)
                nextOne nextAllBase (usedSlots + minNeed) nextExtras s2r' sadj' mb' best rem
            | none => best
          else best
        searchMaxMixedMustBlock reqData numBlockers maxTotal (rIdx + 1)
          curOne curAllBase usedSlots activeExtras slotToReq slotAdjs matchBlocker best rem

/-- Extend `initAssignments` by assigning any remaining unassigned `mustBlockObject`
and `mustBlockIfAble` blockers in `teamBlockers` to legal attacking creatures, and
recruiting a legal helper (or dropping an illegal solo assignment) if the sole
assigned blocker has `cantBlockAlone` (CR 509.1b–c, Maraleaf Rider, Mogg Flunkies,
Peema Aether-Seer). -/
@[noinline] private def assignMustBlockIfAbleBlockers (g : Game) (p : PlayerId)
    (teamBlockers : Array GameObject) (maxTotal : Nat)
    (baseAttScore : Nat) (initAssignments : Array (ObjectId × ObjectId)) :
    Nat × Array (ObjectId × ObjectId) := Id.run do
  let mut assignments := initAssignments
  let teamAttackers : Array GameObject := g.battlefield.filter fun o =>
    o.status.attacking &&
      let defP := g.defendingPlayerOf o
      defP == p || g.areTeammates defP p
  let countAssignedTo (asgns : Array (ObjectId × ObjectId)) (aid : ObjectId) : Nat :=
    asgns.foldl (fun acc (_, a) => if a == aid then acc + 1 else acc) 0
  let isAssigned (asgns : Array (ObjectId × ObjectId)) (bid : ObjectId) : Bool :=
    asgns.any (·.1 == bid)
  let tryPlaceOn (b : GameObject) (a : GameObject) (asgns : Array (ObjectId × ObjectId)) :
      Option (Array (ObjectId × ObjectId)) :=
    if !g.canBlock b a then none
    else
      let alreadyOn := (g.blockersOf a.id).size
      let addedOn := countAssignedTo asgns a.id
      let totalBefore := alreadyOn + addedOn
      let minReq := max 1 (g.minBlockersRequired a)
      if (totalBefore > 0 || minReq == 1) && g.legalBlockerCount a (totalBefore + 1) then
        some (asgns.push (b.id, a.id))
      else if totalBefore == 0 && minReq > 1 && asgns.size + minReq ≤ maxTotal && g.legalBlockerCount a minReq then
        let helpers := teamBlockers.filter fun h =>
          h.id != b.id && !isAssigned asgns h.id && g.canBlock h a
        if helpers.size ≥ minReq - 1 then
          some (Id.run do
            let mut next := asgns.push (b.id, a.id)
            for hi in [0 : minReq - 1] do
              if let some hObj := helpers[hi]? then
                next := next.push (hObj.id, a.id)
            return next)
        else none
      else none
  -- Pass 1: specific `mustBlockObject` targets (e.g. Provoke, Maraleaf Rider), preferring
  -- higher-multiplicity targets first (CR 509.1c).
  for b in teamBlockers do
    if !isAssigned assignments b.id && assignments.size < maxTotal then
      let mustIds := g.mustBlockObjectTargets b
      let weightedIds : Array (ObjectId × Nat) :=
        mustIds.foldl (fun acc aid =>
          match acc.findIdx? (fun (x, _) => x == aid) with
          | some idx =>
            if h : idx < acc.size then acc.set idx (aid, (acc[idx]'h).2 + 1) h else acc
          | none => acc.push (aid, 1)) #[]
      let orderedIds := weightedIds.qsort (fun (_, w1) (_, w2) => w1 > w2)
      let mut placed := false
      for (aid, _) in orderedIds do
        if !placed then
          if let some a := teamAttackers.find? (·.id == aid) then
            if let some next := tryPlaceOn b a assignments then
              assignments := next
              placed := true
  -- Pass 2: generic `mustBlockIfAble` blockers (e.g. Peema Aether-Seer).
  for b in teamBlockers do
    if g.mustBlockIfAble b && !isAssigned assignments b.id && assignments.size < maxTotal then
      let mut placed := false
      for a in teamAttackers do
        if !placed && g.canBlock b a then
          let alreadyOn := (g.blockersOf a.id).size
          let addedOn := countAssignedTo assignments a.id
          let totalBefore := alreadyOn + addedOn
          let minReq := max 1 (g.minBlockersRequired a)
          if (totalBefore > 0 || minReq == 1) && g.legalBlockerCount a (totalBefore + 1) then
            assignments := assignments.push (b.id, a.id)
            placed := true
      if !placed then
        for a in teamAttackers do
          if !placed then
            if let some next := tryPlaceOn b a assignments then
              assignments := next
              placed := true
  -- Pass 3: CR 509.1b (`cantBlockAlone`, e.g. Mogg Flunkies) — a creature that can't
  -- block alone requires at least one other blocking creature on the defending team.
  let alreadyTeamBlocking := (g.battlefield.filter fun o =>
    !o.status.blocking.isEmpty &&
      (g.controlledBy o p ||
        g.livingPlayers.any (fun m => g.areTeammates p m.id && g.controlledBy o m.id))).size
  if alreadyTeamBlocking == 0 && assignments.size == 1 then
    if let some (soleBid, _) := assignments[0]? then
      if (g.findObject? soleBid).any g.hasCantBlockAlone then
        let mut recruited := false
        if assignments.size < maxTotal then
          for h in teamBlockers do
            if !recruited && h.id != soleBid then
              for a in teamAttackers do
                if !recruited then
                  if let some next := tryPlaceOn h a assignments then
                    assignments := next
                    recruited := true
        if !recruited then
          assignments := #[]
  let obeyedAtt : Nat := teamAttackers.foldl (fun acc a =>
    let added := countAssignedTo assignments a.id
    let one := if g.mustBeBlockedIfAble a && (g.blockersOf a.id).isEmpty && added > 0 then 1 else 0
    let all := if g.mustBeBlockedByAll a then added else 0
    acc + one + all) 0
  let obeyedMustBlock : Nat := teamBlockers.foldl (fun acc b =>
    let gen := if g.mustBlockIfAble b && isAssigned assignments b.id then 1 else 0
    let spec := (g.mustBlockObjectTargets b).foldl (fun s aid =>
      if assignments.any (fun (bid, a) => bid == b.id && a == aid) then s + 1 else s) 0
    acc + gen + spec) 0
  let _ := baseAttScore
  return (obeyedAtt + obeyedMustBlock, assignments)

private structure ExactMustBlockState where
  bestScore : Nat
  bestAsgns : Array (ObjectId × ObjectId)

/-- Exact branch-and-bound search over blocker-to-attacker assignments when per-blocker
requirements (`mustBlockObject` / `mustBlockIfAble`) interact with attacker requirements
(`mustBeBlockedIfAble` / `mustBeBlockedByAll`), menace (`minBlockersRequired`), blocker caps
(`maxBlockersAllowed` / `maxTotal`), duplicate `mustBlockObject` multiplicity, or
`cantBlockAlone` (CR 509.1b–c / 702.39a–b). -/
@[noinline] private def searchExactBlockerReqs
    (g : Game)
    (attackers : Array GameObject)
    (alreadyOn hasOne hasAll minReq maxAdd : Array Nat)
    (blockers : Array GameObject)
    (cantAlone : Array Bool)
    (cands : Array (Array (Nat × Nat)))
    (prefixMaxEdge : Array Nat)
    (suffixCanBlock : Array (Array Nat))
    (maxTotal alreadyTeamBlocking : Nat)
    (bIdx used curEdge curOne minDeficitSum : Nat)
    (addedTo : Array Nat)
    (chosen : Array (ObjectId × ObjectId))
    (fuel : Nat)
    (st : ExactMustBlockState) :
    { r : ExactMustBlockState × Nat // r.2 ≤ fuel } :=
  match fuel with
  | 0 => ⟨(st, 0), Nat.le_refl 0⟩
  | fuel' + 1 =>
    let numB := blockers.size
    let numA := attackers.size
    if used + minDeficitSum > maxTotal || minDeficitSum > numB - bIdx then
      ⟨(st, fuel'), Nat.le_succ _⟩
    else if bIdx >= numB || used >= maxTotal then
      if minDeficitSum != 0 then ⟨(st, fuel'), Nat.le_succ _⟩
      else
        let soleCantAlone : Bool :=
          alreadyTeamBlocking == 0 && chosen.size == 1 &&
            match chosen[0]? with
            | some (soleBid, _) =>
              match blockers.findIdx? (·.id == soleBid) with
              | some idx => cantAlone.getD idx false
              | none => false
            | none => false
        if soleCantAlone then ⟨(st, fuel'), Nat.le_succ _⟩
        else
          let countsOk : Bool := Id.run do
            for h : j in [0:numA] do
              let addJ := addedTo.getD j 0
              if addJ > 0 then
                let tot := alreadyOn.getD j 0 + addJ
                if !g.legalBlockerCount (attackers[j]'h.upper) tot then
                  return false
            return true
          let totalScore := curEdge + curOne
          let st' :=
            if countsOk && totalScore > st.bestScore then
              { bestScore := totalScore, bestAsgns := chosen }
            else st
          ⟨(st', fuel'), Nat.le_succ _⟩
    else
      -- Feasibility check for attackers currently short of their minimum blocker count (e.g. menace).
      let feasible : Bool := Id.run do
        for j in [0:numA] do
          let addJ := addedTo.getD j 0
          if addJ > 0 then
            let curTot := alreadyOn.getD j 0 + addJ
            let needJ := minReq.getD j 1
            if curTot < needJ then
              let remCan := (suffixCanBlock.getD bIdx #[]).getD j 0
              if curTot + remCan < needJ then
                return false
        return true
      if !feasible then ⟨(st, fuel'), Nat.le_succ _⟩
      else
        -- Sound upper bound using non-increasing `maxEdgeW` prefix sums and remaining `hasOne`.
        let remSlots := min (numB - bIdx) (maxTotal - used)
        let remEdgeUB := prefixMaxEdge.getD (bIdx + remSlots) 0 - prefixMaxEdge.getD bIdx 0
        let remHasOne : Nat := Id.run do
          let mut c := 0
          for j in [0:numA] do
            if hasOne.getD j 0 == 1 && addedTo.getD j 0 == 0 then
              c := c + 1
          return c
        if curEdge + curOne + remEdgeUB + min remHasOne remSlots <= st.bestScore then
          ⟨(st, fuel'), Nat.le_succ _⟩
        else
          let bCands := cands.getD bIdx #[]
          let bId := match blockers[bIdx]? with | some b => b.id | none => ⟨0⟩
          let afterCands : { r : ExactMustBlockState × Nat // r.2 ≤ fuel' } :=
            bCands.foldl (fun (acc : { r : ExactMustBlockState × Nat // r.2 ≤ fuel' }) (j, ew) =>
              if acc.val.2 == 0 then acc
              else
                let addJ := addedTo.getD j 0
                if addJ >= maxAdd.getD j 0 then acc
                else
                  let aId := match attackers[j]? with | some a => a.id | none => ⟨0⟩
                  let alJ := alreadyOn.getD j 0
                  let needJ := minReq.getD j 1
                  let oldDef := if addJ > 0 && alJ + addJ < needJ then needJ - (alJ + addJ) else 0
                  let newAdd := addJ + 1
                  let newDef := if alJ + newAdd < needJ then needJ - (alJ + newAdd) else 0
                  let nextDefSum := minDeficitSum - oldDef + newDef
                  let oneGain := if addJ == 0 && hasOne.getD j 0 == 1 then 1 else 0
                  let nextAdded :=
                    if hj : j < addedTo.size then addedTo.set j newAdd hj else addedTo
                  let sub :=
                    searchExactBlockerReqs g attackers alreadyOn hasOne hasAll minReq maxAdd
                      blockers cantAlone cands prefixMaxEdge suffixCanBlock
                      maxTotal alreadyTeamBlocking
                      (bIdx + 1) (used + 1) (curEdge + ew) (curOne + oneGain) nextDefSum
                      nextAdded (chosen.push (bId, aId)) acc.val.2 acc.val.1
                  ⟨sub.val, Nat.le_trans sub.property acc.property⟩)
              ⟨(st, fuel'), Nat.le_refl _⟩
          -- Also consider leaving blocker `bIdx` unassigned.
          match afterCands with
          | ⟨(stMid, fMid), hMid⟩ =>
            let subSkip :=
              searchExactBlockerReqs g attackers alreadyOn hasOne hasAll minReq maxAdd
                blockers cantAlone cands prefixMaxEdge suffixCanBlock
                maxTotal alreadyTeamBlocking
                (bIdx + 1) used curEdge curOne minDeficitSum
                addedTo chosen fMid stMid
            ⟨subSkip.val, Nat.le_trans subSkip.property (Nat.le_trans hMid (Nat.le_succ _))⟩
termination_by fuel
decreasing_by
  · exact Nat.lt_succ_of_le acc.property
  · exact Nat.lt_succ_of_le hMid

@[noinline] private def solveExactMustBlock (g : Game) (p : PlayerId)
    (teamBlockers : Array GameObject) (maxTotal : Nat)
    (initBest : Nat × Array (ObjectId × ObjectId)) :
    Nat × Array (ObjectId × ObjectId) := Id.run do
  let teamAttackers : Array GameObject := g.battlefield.filter fun o =>
    o.status.attacking &&
      let defP := g.defendingPlayerOf o
      defP == p || g.areTeammates defP p
  let numA := teamAttackers.size
  if numA == 0 || teamBlockers.isEmpty || maxTotal == 0 then
    return initBest
  let alreadyOn : Array Nat := teamAttackers.map fun a => (g.blockersOf a.id).size
  let hasOne : Array Nat := teamAttackers.mapIdx fun j a =>
    if g.mustBeBlockedIfAble a && alreadyOn.getD j 0 == 0 then 1 else 0
  let hasAll : Array Nat := teamAttackers.map fun a =>
    if g.mustBeBlockedByAll a then 1 else 0
  let minReq : Array Nat := teamAttackers.map fun a => max 1 (g.minBlockersRequired a)
  let maxAdd : Array Nat := teamAttackers.mapIdx fun j a =>
    match g.maxBlockersAllowed a with
    | some cap => cap - alreadyOn.getD j 0
    | none => teamBlockers.size
  let blockerMustIds : Array (Array ObjectId) := teamBlockers.map g.mustBlockObjectTargets
  let needsHelper : Array Bool := teamAttackers.mapIdx fun j a =>
    alreadyOn.getD j 0 < minReq.getD j 1 && minReq.getD j 1 > 1 &&
      (hasOne.getD j 0 == 1 || hasAll.getD j 0 == 1 ||
        blockerMustIds.any (·.contains a.id))
  let alreadyTeamBlocking : Nat := (g.battlefield.filter fun o =>
    !o.status.blocking.isEmpty &&
      (g.controlledBy o p ||
        g.livingPlayers.any (fun m => g.areTeammates p m.id && g.controlledBy o m.id))).size
  let needAloneHelper : Bool :=
    alreadyTeamBlocking == 0 && teamBlockers.any g.hasCantBlockAlone
  -- Build per-blocker candidate lists and upper-bound weights, then order by descending `maxEdgeW`.
  let mut blockerEntries : Array (GameObject × Bool × Nat × Nat × Array (Nat × Nat)) := #[]
  for h : bi in [0:teamBlockers.size] do
    let b := teamBlockers[bi]'h.upper
    let genReq := g.mustBlockIfAble b
    let bCantAlone := g.hasCantBlockAlone b
    let mustIds := blockerMustIds.getD bi #[]
    let mut bCands : Array (Nat × Nat) := #[]
    let mut maxEw : Nat := 0
    let mut maxGain : Nat := 0
    let mut aloneHelpersAdded : Nat := 0
    for hA : j in [0:numA] do
      let a := teamAttackers[j]'hA.upper
      if maxAdd.getD j 0 > 0 && g.canBlock b a then
        let mult := mustIds.foldl (fun acc aid => if aid == a.id then acc + 1 else acc) 0
        let ew := (if genReq then 1 else 0) + hasAll.getD j 0 + mult
        let gain := ew + hasOne.getD j 0
        if ew > maxEw then maxEw := ew
        if gain > maxGain then maxGain := gain
        let isRelevant := ew > 0 || hasOne.getD j 0 == 1 || needsHelper.getD j false
        if isRelevant then
          bCands := bCands.push (j, ew)
        else if needAloneHelper && (alreadyOn.getD j 0 > 0 || minReq.getD j 1 == 1) && aloneHelpersAdded < 2 then
          bCands := bCands.push (j, ew)
          aloneHelpersAdded := aloneHelpersAdded + 1
    let sortedCands := bCands.qsort fun (j1, ew1) (j2, ew2) =>
      let g1 := ew1 + hasOne.getD j1 0
      let g2 := ew2 + hasOne.getD j2 0
      if g1 != g2 then g1 > g2 else ew1 > ew2
    blockerEntries := blockerEntries.push (b, bCantAlone, maxEw, maxGain, sortedCands)
  let ordered := blockerEntries.qsort fun (_, _, ew1, g1, _) (_, _, ew2, g2, _) =>
    if ew1 != ew2 then ew1 > ew2 else g1 > g2
  let blockers := ordered.map fun (b, _, _, _, _) => b
  let cantAlone := ordered.map fun (_, ca, _, _, _) => ca
  let cands := ordered.map fun (_, _, _, _, cs) => cs
  let numB := blockers.size
  let mut prefixMaxEdge : Array Nat := Array.mkEmpty (numB + 1)
  prefixMaxEdge := prefixMaxEdge.push 0
  let mut runSum : Nat := 0
  for (_, _, ew, _, _) in ordered do
    runSum := runSum + ew
    prefixMaxEdge := prefixMaxEdge.push runSum
  -- Precompute suffix counts of blockers `k >= i` that have attacker `j` in `cands[k]`.
  let mut suffixCanBlock : Array (Array Nat) := Array.replicate (numB + 1) (Array.replicate numA 0)
  for rev in [0:numB] do
    let i := numB - 1 - rev
    let nextRow := suffixCanBlock.getD (i + 1) (Array.replicate numA 0)
    let mut curRow := nextRow
    for (j, _) in cands.getD i #[] do
      if hj : j < curRow.size then
        curRow := curRow.set j ((curRow[j]'hj) + 1) hj
    if hi : i < suffixCanBlock.size then
      suffixCanBlock := suffixCanBlock.set i curRow hi
  let initSt : ExactMustBlockState := {
    bestScore := initBest.1
    bestAsgns := initBest.2
  }
  let res := (searchExactBlockerReqs g teamAttackers alreadyOn hasOne hasAll minReq maxAdd
    blockers cantAlone cands prefixMaxEdge suffixCanBlock
    maxTotal alreadyTeamBlocking 0 0 0 0 0 (Array.replicate numA 0) #[] 8192 initSt).val.1
  return (res.bestScore, res.bestAsgns)

@[noinline] private def solveMixedAttackerMustBlock
    (teamBlockers : Array GameObject) (maxTotal : Nat)
    (mixedReqs : Array (ObjectId × Bool × Bool × Nat × Nat × Array Nat)) :
    Nat × Array (ObjectId × ObjectId) :=
  if mixedReqs.isEmpty then (0, #[])
  else
    let numBlockers := teamBlockers.size
    let initMb : Array (Option Nat) := Array.replicate numBlockers none
    let anyAll := mixedReqs.any fun (_, _, ha, _, _, _) => ha
    let (bestCount, bestSlotToReq, bestMb, orderedAttIds) :
        Nat × Array Nat × Array (Option Nat) × Array ObjectId :=
      if !anyAll then
        let reqData : Array (ObjectId × Nat × Array Nat) :=
          (mixedReqs.map fun (aid, _, _, need, _, adj) => (aid, need, adj)).qsort fun (_, n1, a1) (_, n2, a2) =>
            if n1 != n2 then n1 < n2 else a1.size < a2.size
        let (bc, bs2r, bmb) :=
          if reqData.all (fun (_, need, _) => need == 1) then
            Id.run do
              let mut s2r : Array Nat := #[]
              let mut sadj : Array (Array Nat) := #[]
              let mut mb := initMb
              let mut matched : Nat := 0
              for h : rIdx in [0:reqData.size] do
                if matched < maxTotal then
                  let (_, _, reqAdj) := reqData[rIdx]'h.upper
                  match tryMatchReq rIdx 1 reqAdj numBlockers s2r sadj mb with
                  | some (s2r', sadj', mb') =>
                    s2r := s2r'
                    sadj := sadj'
                    mb := mb'
                    matched := matched + 1
                  | none => pure ()
              return (matched, s2r, mb)
          else
            searchMaxMustBlock reqData numBlockers maxTotal 0 0 0 #[] #[] initMb (0, #[], initMb) reqData.size
        (bc, bs2r, bmb, reqData.map fun (aid, _, _) => aid)
      else if mixedReqs.all (fun (_, ho, ha, mn, _, _) => !ho && ha && mn == 1) then
        let extras : Array (Nat × Nat × Array Nat) := mixedReqs.mapIdx fun rIdx (_, _, _, _, mc, adj) =>
          (rIdx, min adj.size mc, adj)
        let (bc, bs2r, bmb) :=
          fillExtraAllBlockSlots extras numBlockers maxTotal 0 0 #[] #[] initMb
        (bc, bs2r, bmb, mixedReqs.map fun (aid, _, _, _, _, _) => aid)
      else
        let sorted : Array (ObjectId × Bool × Bool × Nat × Nat × Array Nat) :=
          mixedReqs.qsort fun (_, _, _, n1, _, a1) (_, _, _, n2, _, a2) =>
            if n1 != n2 then n1 < n2 else a1.size < a2.size
        let (bc, bs2r, bmb) :=
          searchMaxMixedMustBlock sorted numBlockers maxTotal 0 0 0 0 #[] #[] #[] initMb (0, #[], initMb) sorted.size
        (bc, bs2r, bmb, sorted.map fun (aid, _, _, _, _, _) => aid)
    let asgns : Array (ObjectId × ObjectId) := Id.run do
      let mut out : Array (ObjectId × ObjectId) := #[]
      for h : bi in [0:numBlockers] do
        if let some slot := bestMb.getD bi none then
          if let some rIdx := bestSlotToReq[slot]? then
            if let some attId := orderedAttIds[rIdx]? then
              out := out.push ((teamBlockers[bi]'h.upper).id, attId)
      return out
    (bestCount, asgns)

/-- Compute `(maxObeyable, witnessAssignments)` for defending player `p`'s team under
CR 509.1c: the exact maximum number of blocking requirements (`mustBeBlockedIfAble`,
per-blocker `mustBeBlockedByAll`, and `mustBlockIfAble`) targeting `p`'s team that can be
simultaneously legally satisfied while respecting all evasion/blocking restrictions
(`canBlock`), minimum/maximum blocker counts (menace, `legalBlockerCount`), and per-player /
global blocker caps (`maxBlockersForPlayer`, `maxBlockersEachCombat?`), together with an
optimal blocker assignment achieving it. -/
def optimalMustBlockAssignments (g : Game) (p : PlayerId) :
    Nat × Array (ObjectId × ObjectId) :=
  let rawTeamBlockers : Array GameObject := g.battlefield.filter fun b =>
    b.isOnBattlefield && g.isCreature b && !b.status.tapped && b.status.blocking.isEmpty &&
      g.blockTaxForCreature b == 0 &&
      (g.controlledBy b p ||
        g.livingPlayers.any (fun m => g.areTeammates p m.id && g.controlledBy b m.id))
  let teamBlockers : Array GameObject :=
    rawTeamBlockers.filter g.mustBlockIfAble ++ rawTeamBlockers.filter (!g.mustBlockIfAble ·)
  let numBlockers := teamBlockers.size
  if numBlockers == 0 then (0, #[])
  else
    let alreadyBlocking := (g.battlefield.filter fun o => !o.status.blocking.isEmpty).size
    let capPlayer := (g.maxBlockersForPlayer p).getD numBlockers
    let capGlobal :=
      match g.maxBlockersEachCombat? with
      | some c => c - alreadyBlocking
      | none => numBlockers
    let maxTotal := min numBlockers (min capPlayer capGlobal)
    if maxTotal == 0 then (0, #[])
    else
      let mixedReqs : Array (ObjectId × Bool × Bool × Nat × Nat × Array Nat) :=
        g.battlefield.filterMap fun o =>
          if !o.status.attacking then none
          else
            let defP := g.defendingPlayerOf o
            if !(defP == p || g.areTeammates defP p) then none
            else
              let alreadyOn := (g.blockersOf o.id).size
              let hasOne := g.mustBeBlockedIfAble o && alreadyOn == 0
              let hasAll := g.mustBeBlockedByAll o
              if !hasOne && !hasAll then none
              else
                let minReqTotal := max 1 (g.minBlockersRequired o)
                let minNeed := if alreadyOn ≥ minReqTotal then 1 else minReqTotal - alreadyOn
                let maxCap :=
                  match g.maxBlockersAllowed o with
                  | some cap => cap - alreadyOn
                  | none => numBlockers
                if minNeed > maxTotal || minNeed > maxCap || !g.legalBlockerCount o (alreadyOn + minNeed) then none
                else
                  let adj : Array Nat :=
                    (teamBlockers.foldl (fun (acc : Array Nat × Nat) b =>
                      (if g.canBlock b o then acc.1.push acc.2 else acc.1, acc.2 + 1)) (#[], 0)).1
                  if adj.size < minNeed then none
                  else some (o.id, hasOne, hasAll, minNeed, maxCap, adj)
      let anyBlockerMustBlock := teamBlockers.any fun b =>
        g.mustBlockIfAble b || !(g.mustBlockObjectTargets b).isEmpty
      if mixedReqs.isEmpty && !anyBlockerMustBlock then (0, #[])
      else
        let (baseAttScore, initAssignments) := solveMixedAttackerMustBlock teamBlockers maxTotal mixedReqs
        let needsCantBlockAloneFix :=
          initAssignments.size == 1 &&
            (initAssignments[0]?.bind (fun (bid, _) => g.findObject? bid)).any g.hasCantBlockAlone
        if !anyBlockerMustBlock && !needsCantBlockAloneFix then (baseAttScore, initAssignments)
        else
          let greedy := assignMustBlockIfAbleBlockers g p teamBlockers maxTotal baseAttScore initAssignments
          if anyBlockerMustBlock then
            solveExactMustBlock g p teamBlockers maxTotal greedy
          else greedy

/-- Frozen in Ice, or a granted “can't become untapped”, blocks every untap.
Enchanted River's Grasp and Infinite Coursework only skip the untap step. -/
def hostCantBecomeUntapped (g : Game) (o : GameObject) : Bool :=
  let staticLocked :=
    g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
      match r with
      | .game (.cantBecomeUntapped rs) => g.ruleScopeMatches src srcCtrl o outerScope? rs
      | _ => false
  let granted :=
    (g.cantUntapGrantedBy o).any (fun sid =>
      match g.findObject? sid with
      | some src => src.isOnBattlefield
      | none => false)
  staticLocked || granted

/-- Whether `o` can pay a `{Q}` untap-self cost right now (CR 107.6 / 701.26b / 101.2 / 122.1d):
`o` must be a tapped permanent on the battlefield, not locked by “can't become untapped”,
and not carrying a stun counter whose removal is prohibited (e.g. *Fear of Sleep Paralysis*). -/
def canUntapSelfForCost (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && o.status.tapped &&
    !g.hostCantBecomeUntapped o &&
    !(o.status.stun > 0 && g.cantRemoveCounterFrom o .stun)

/-- Whether `o` can pay an additional untap cost beyond `{Q}` (CR 107.6 / 701.26b / 122.1d / 601.2h):
only a tapped permanent can be untapped, so paying both `{Q}` and another untap cost requires
`canUntapSelfForCost` and at least one removable stun counter so the first untap removes a stun
counter and leaves `o` tapped for the second untap. -/
def canUntapSelfTwiceForCost (g : Game) (o : GameObject) : Bool :=
  g.canUntapSelfForCost o && o.status.stun > 0

/-- Whether `o` can pay both `{T}` and `{Q}` in a single activation cost under CR 601.2h:
`o` must be on the battlefield, untappable (`!hostCantBecomeUntapped` and no unremovable
stun counter), and if currently tapped must have no stun counters so `{Q}` actually untaps
`o` before `{T}` taps it (CR 107.5 / 107.6 / 122.1d / 601.2h). -/
def canPayBothTapAndUntapSelf (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield &&
    !g.hostCantBecomeUntapped o &&
    !(o.status.stun > 0 && g.cantRemoveCounterFrom o .stun) &&
    (!o.status.tapped || o.status.stun == 0)

end Game
end Mtg.Engine
