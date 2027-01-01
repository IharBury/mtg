import Mtg.Engine.Game.Layers.Layer13
import Mtg.Engine.Game.Event.CastQueries

/-!
# CR 613 Layer 4 Type Evaluation & Base Colors (`Game.Layers.Layer4`)

Layer 4 type/subtype/supertype evaluation and CR 305.7 basic-land stripping
(`evalLayer4Full`, `evalLayer4`), object type/subtype/supertype queries,
base Layer-5 colors (`baseColorsL5`), attachments, and `loreAmongSagas`,
compiling in parallel with `Layers.LkiHelpers`.
-/

namespace Mtg.Engine
namespace Game

-- Layer 4: Type-changing effects (CR 613.1d / 205.3d / 613.3 / 613.7 / 613.8 / 702.73a)

inductive L4TsSource where
  | base
  | attach (att : GameObject)
  | peer (src : GameObject)
  | emblem (src : GameObject)
  | eff (eid : EffectId) (pos : Nat)
deriving Inhabited

inductive L4Scope where
  | effScope (sc : ObjectScope)
  | staticScope (src : GameObject) (srcCtrl : PlayerId) (cond? : Option Condition) (sc : ObjectFilter)
deriving Inhabited

structure Layer4Entry where
  idx : Nat
  ts : Nat × Nat
  scope : L4Scope
  mod : TypeSetMod
  staticSrc? : Option (ObjectId × StaticAbility) := none
deriving Inhabited

/-- Extended Layer 4 evaluation result: `(types, subtypes, supertypes)` plus
whether a CR 305.7 subtype-setting effect set a basic land type on this land
(which strips printed rules text before Layer 6). -/
structure Layer4Result where
  types : Array CardType
  subtypes : Array CardSubtype
  supertypes : Array Supertype
  strippedRulesTextByBasicLandSet : Bool := false
deriving Inhabited

/-- True when `o` is currently cast via Bestow and acting as an Aura enchantment
(not a creature) on the stack or attached on the battlefield (CR 702.103b,e–f). -/
@[inline] def isBestowAura (o : GameObject) : Bool :=
  o.status.bestowed && (o.zone == .stack || (o.zone == .battlefield && o.attachedTo.isSome))

/-- True when `o` is an Equipment with Reconfigure currently attached to a permanent on the
battlefield (CR 702.151b: while attached, it isn't a creature — Layer 4 from Layer 1a keywords). -/
@[inline] def isReconfiguredAttached (g : Game) (o : GameObject) (hasCopy : Bool := true) : Bool :=
  o.isOnBattlefield && o.attachedTo.isSome && !o.status.faceDown &&
    (g.fastBaseCard hasCopy o).keywords.any (fun | .reconfigure _ => true | _ => false)

private def applyOwnNonBfL4 (zoneKind : ZoneKind)
    (acc : Array CardType × Array CardSubtype × Array Supertype) (ab : StaticAbility) :
    Array CardType × Array CardSubtype × Array Supertype :=
  match ab with
  | .characteristicDefining (.setTypes tm) => tm.apply acc.1 acc.2.1 acc.2.2
  | .continuous (some (.not (.exists (.inZones z (.sameAs .this))))) sc mod =>
    if z == .battlefield && sc.pred == .sameAs .this && sc.zones.zones.contains zoneKind then
      mod.flatten.foldl (fun (ts, subs, sups) m =>
        match m with
        | .modifyTypes tm => tm.apply ts subs sups
        | _ => (ts, subs, sups)) acc
    else acc
  | _ => acc

/-- Non-battlefield Layer 4 evaluation (Layers 1, 3, and CR 604.3 / 702.73a type/subtype CDAs),
used directly by both `evalLayer4Full` and graveyard creature-card queries without circularity. -/
def evalLayer4NonBattlefield (g : Game) (o : GameObject) : Layer4Result :=
  let pushDedup {α : Type} [BEq α] (acc elems : Array α) : Array α :=
    elems.foldl (fun a x => if a.contains x then a else a.push x) acc
  let bc := g.baseCard o
  let tcs := g.evalLayer3 o
  let rawSubs := bc.subtypes
  let baseSubs := if tcs.isEmpty then rawSubs else rawSubs.map (TextChange.applySubtype tcs)
  let mappedOwnL4 :=
    if isFaceDownMasked o || bc.staticAbilities.isEmpty then #[]
    else if tcs.isEmpty then bc.staticAbilities
    else bc.staticAbilities.map (TextChange.applyStaticAbility tcs)
  let (initTypes0, initSubs0, initSups) :=
    mappedOwnL4.foldl (applyOwnNonBfL4 o.zone.kind) (bc.types, baseSubs, bc.supertypes)
  let (initTypes, initSubs1) :=
    if isBestowAura o then
      let ts' := initTypes0.filter (· != .creature)
      let ts'' := if ts'.contains .enchantment then ts' else ts'.push .enchantment
      let subs' := pushDedup (initSubs0.filter CardSubtype.isNoncreature) #[.aura]
      (ts'', subs')
    else (initTypes0, initSubs0)
  let hasAllCreatureTypesCda :=
    !isFaceDownMasked o &&
      (bc.hasSimpleKeyword .changeling ||
        mappedOwnL4.any (fun | .characteristicDefining .allCreatureTypes => true | _ => false))
  let hasAllNonbasicLandTypesCda :=
    !isFaceDownMasked o &&
      mappedOwnL4.any (fun | .characteristicDefining .allNonbasicLandTypes => true | _ => false)
  let subs0a :=
    if hasAllCreatureTypesCda && (initTypes.contains .creature || initTypes.contains .kindred) then
      pushDedup initSubs1 CardSubtype.allCreatureSubtypes
    else initSubs1
  let subs0 :=
    if hasAllNonbasicLandTypesCda && initTypes.contains .land then
      pushDedup subs0a CardSubtype.allNonbasicLandSubtypes
    else subs0a
  let subs :=
    if initTypes.contains .creature || initTypes.contains .kindred then subs0
    else subs0.filter CardSubtype.isNoncreature
  { types := initTypes, subtypes := subs, supertypes := initSups }

/-- True when any battlefield permanent grants all creature types to non-battlefield
creature spells/cards (CR 613.1d / 205.3m, e.g. Maskwood Nexus). -/
def hasNonBfAllCreatureTypesGrant (g : Game) (o : GameObject) (isCreature : Bool) : Bool :=
  isCreature &&
    g.battlefield.any fun src =>
      !isFaceDownMasked src &&
        let srcBc := g.baseCard src
        let srcCtrl := (g.controllerOf src).getD src.owner
        let ownerMatch : Bool :=
          if o.zone == .stack then o.controller == some srcCtrl
          else !o.printed.isToken && !o.isCopy && o.owner == srcCtrl
        ownerMatch &&
          srcBc.staticAbilities.any fun
            | .continuous none sc .addAllCreatureTypes =>
              sc.zones.zones.contains o.zone.kind
            | _ => false

/-- Chosen creature types granted by battlefield permanents (e.g. Leyline of Transformation)
to non-battlefield creature spells/cards (CR 613.1d / 205.3m). -/
def nonBfChosenCreatureTypesGrants (g : Game) (o : GameObject) (isCreature : Bool) :
    Array CardSubtype :=
  if !isCreature then #[]
  else
    g.battlefield.foldl (fun acc src =>
      if isFaceDownMasked src then acc
      else
        match src.status.chosenCreatureType with
        | none => acc
        | some chosenSub =>
          let srcBc := g.baseCard src
          let srcCtrl := (g.controllerOf src).getD src.owner
          let ownerMatch : Bool :=
            if o.zone == .stack then o.controller == some srcCtrl
            else !o.printed.isToken && !o.isCopy && o.owner == srcCtrl
          if ownerMatch &&
              srcBc.staticAbilities.any (fun
                | .continuous none sc mod =>
                  sc.zones.zones.contains o.zone.kind &&
                    mod.flatten.any (fun | .addChosenCreatureType | .setChosenCreatureType => true | _ => false)
                | _ => false) then
            if acc.contains chosenSub then acc else acc.push chosenSub
          else acc) #[]

/-- Supertypes granted by battlefield permanents (e.g. Rootpath Purifier: `"Land cards
in your library are basic"`) to non-battlefield cards/spells (CR 613.1d / 205.4). -/
def nonBfPeerAddedSupertypes (g : Game) (o : GameObject)
    (baseTypes : Array CardType) : Array Supertype :=
  if o.isOnBattlefield then #[]
  else
    g.battlefield.foldl (fun acc src =>
      if isFaceDownMasked src then acc
      else
        let srcBc := g.baseCard src
        if srcBc.staticAbilities.isEmpty then acc
        else
          let srcCtrl := (g.controllerOf src).getD src.owner
          let ownerMatch : Bool :=
            if o.zone == .stack then o.controller == some srcCtrl
            else !o.printed.isToken && !o.isCopy && o.owner == srcCtrl
          if ownerMatch then
            srcBc.staticAbilities.foldl (fun a ab =>
              match ab with
              | .continuous none sc mod =>
                let zoneOk :=
                  sc.zones.zones.contains o.zone.kind &&
                    (sc.zones.owner == .any || sc.zones.owner == .matching .you)
                let predOk : Bool :=
                  if sc.pred == .anyObject || sc.pred == .isKind .card then true
                  else if sc.pred == .hasType .land ||
                      sc.pred == .all #[.hasType .land, .isKind .card] ||
                      sc.pred == .all #[.isKind .card, .hasType .land] ||
                      sc.pred == .all #[.hasType .land, .controlledBy .you] then
                    baseTypes.contains .land
                  else false
                if zoneOk && predOk then
                  mod.flatten.foldl (fun a2 m =>
                    match m with
                    | .modifyTypes tm =>
                      if tm.mode == .add || tm.mode == .addDedup then
                        tm.supertypes.foldl (fun a3 s =>
                          if a3.contains s then a3 else a3.push s) a2
                      else a2
                    | _ => a2) a
                else a
              | _ => a) acc
          else acc) #[]

/-- Non-creature card types granted by battlefield permanents (e.g. Secret Arcade,
Encroaching Mycosynth) to permanent spells on the stack and nonland permanent cards
you own in other non-battlefield zones (CR 613.1d). -/
def nonBfPeerAddedNonCreatureTypes (g : Game) (o : GameObject)
    (baseTypes : Array CardType) : Array CardType :=
  if o.isOnBattlefield || !baseTypes.any CardType.isPermanentType then #[]
  else
    g.battlefield.foldl (fun acc src =>
      if isFaceDownMasked src then acc
      else
        let srcBc := g.baseCard src
        let srcCtrl := (g.controllerOf src).getD src.owner
        let ownerMatch : Bool :=
          if o.zone == .stack then o.controller == some srcCtrl
          else !o.printed.isToken && !o.isCopy && o.owner == srcCtrl
        if ownerMatch then
          srcBc.staticAbilities.foldl (fun a ab =>
            match ab with
            | .continuous none sc mod =>
              let predOk : Bool :=
                if sc.pred == .all #[.isKind .permanentCard, .controlledBy .you] ||
                    sc.pred == .isKind .permanentCard then
                  o.zone == .stack
                else if sc.pred == .all #[.not (.hasType .land), .controlledBy .you] then
                  o.zone == .stack || !baseTypes.contains .land
                else false
              if sc.zones.zones.contains o.zone.kind && predOk then
                mod.flatten.foldl (fun a2 m =>
                  match m with
                  | .modifyTypes tm =>
                    if tm.mode == .add then
                      tm.types.foldl (fun a3 t =>
                        if t != .creature && !a3.contains t then a3.push t else a3) a2
                    else a2
                  | _ => a2) a
              else a
            | _ => a) acc
        else acc) #[]

/-- Apply timestamp-ordered battlefield Layer-4 creature-subtype effects
(Maskwood Nexus, Leyline of Transformation, Conspiracy, Roshan, Hidden Magister)
to non-battlefield creature spells/cards (CR 613.1d / 613.7a / 205.3m). -/
def nonBfPeerCreatureSubtypeEntries (g : Game) (o : GameObject) :
    Array ((Nat × Nat) × Nat × Bool × Array CardSubtype) := Id.run do
  let mut out : Array ((Nat × Nat) × Nat × Bool × Array CardSubtype) := #[]
  for src in g.battlefield do
    if !isFaceDownMasked src then
      let srcBc := g.baseCard src
      let srcCtrl := (g.controllerOf src).getD src.owner
      let ownerMatch : Bool :=
        if o.zone == .stack then o.controller == some srcCtrl
        else !o.printed.isToken && !o.isCopy && o.owner == srcCtrl
      if ownerMatch && !srcBc.staticAbilities.isEmpty then
        let ts := g.objectEntryTimestamp src
        for ab in srcBc.staticAbilities do
          match ab with
          | .continuous none sc mod =>
            if sc.zones.zones.contains o.zone.kind &&
                (sc.zones.owner == .any || sc.zones.owner == .matching .you) then
              for m in mod.flatten do
                match m with
                | .addAllCreatureTypes =>
                  out := out.push (ts, out.size, false, CardSubtype.allCreatureSubtypes)
                | .addChosenCreatureType =>
                  if let some chosenSub := src.status.chosenCreatureType then
                    out := out.push (ts, out.size, false, #[chosenSub])
                | .setChosenCreatureType =>
                  if let some chosenSub := src.status.chosenCreatureType then
                    out := out.push (ts, out.size, true, #[chosenSub])
                | .modifyTypes tm =>
                  if tm.mode == .add && tm.types.isEmpty && !tm.subtypes.isEmpty &&
                      tm.subtypes.all (·.kind == .creature) then
                    out := out.push (ts, out.size, false, tm.subtypes)
                | _ => pure ()
          | _ => pure ()
  return out

def applyNonBfPeerCreatureSubtypeMods (g : Game) (o : GameObject) (isCreature : Bool)
    (baseSubtypes : Array CardSubtype) : Array CardSubtype :=
  if !isCreature then baseSubtypes
  else
    let pushDedup (acc elems : Array CardSubtype) : Array CardSubtype :=
      elems.foldl (fun a x => if a.contains x then a else a.push x) acc
    let entries := g.nonBfPeerCreatureSubtypeEntries o
    if entries.isEmpty then baseSubtypes
    else if !entries.any (fun e => e.2.2.1) then
      entries.foldl (fun subs (_, _, _, addSubs) => pushDedup subs addSubs) baseSubtypes
    else
      let sorted := entries.qsort fun a b =>
        a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2 < b.1.2 || (a.1.2 == b.1.2 && a.2.1 < b.2.1)))
      sorted.foldl (fun subs (_, _, isSet, addSubs) =>
        if isSet then
          let nonCr := subs.filter (·.kind != .creature)
          pushDedup nonCr addSubs
        else pushDedup subs addSubs) baseSubtypes

/-- Non-battlefield Layer 4 land-subtype grants from battlefield statics
(e.g. Dune Chanter: "land cards you own that aren't on the battlefield are Deserts
in addition to their other types", CR 613.1d / 205.3i). -/
def nonBfPeerAddedLandSubtypes (g : Game) (o : GameObject) : Array CardSubtype := Id.run do
  let mut out : Array CardSubtype := #[]
  if o.printed.isToken || o.isCopy || o.zone == .battlefield then return out
  for src in g.battlefield do
    if !isFaceDownMasked src then
      let srcBc := g.baseCard src
      let srcCtrl := (g.controllerOf src).getD src.owner
      if o.owner == srcCtrl && !srcBc.staticAbilities.isEmpty then
        for ab in srcBc.staticAbilities do
          match ab with
          | .continuous none sc mod =>
            if sc.zones.zones.contains o.zone.kind &&
                (sc.zones.owner == .any || sc.zones.owner == .matching .you) then
              for m in mod.flatten do
                match m with
                | .modifyTypes tm =>
                  if tm.mode == .add && tm.types.isEmpty && !tm.subtypes.isEmpty &&
                      tm.subtypes.all (·.kind == .land) then
                    for st in tm.subtypes do
                      if !out.contains st then out := out.push st
                | _ => pure ()
          | _ => pure ()
  return out

/-- True when an active additive-only Layer 4 subtype continuous effect targets stack object `o`
(CR 400.7a / 613.1d, e.g. The Tomb of Aclazotz adding Vampire to a cast creature spell). -/
def hasActiveStackSubtypeAddEffect (g : Game) (o : GameObject) (ls : LayerSummary := g.layerSummary) : Bool :=
  o.zone == .stack && ls.hasType &&
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered (.objects ids) (.types .add mTs subs mSups remTs remSubs remSups remAllCr remAllLand) d =>
        mTs.isEmpty && !subs.isEmpty && mSups.isEmpty &&
          remTs.isEmpty && remSubs.isEmpty && remSups.isEmpty &&
          !remAllCr && !remAllLand && ids.contains o.id && g.durationActive d
      | _ => false

/-- Non-battlefield Layer 4 evaluation extended with battlefield static abilities that grant
all creature types, a chosen creature type, extra land subtypes, or extra non-creature spell card types
(e.g. Maskwood Nexus, Leyline of Transformation, Conspiracy, Roshan, Secret Arcade, Dune Chanter),
plus active additive Layer 4 subtype continuous effects targeting spells on the stack. -/
def evalLayer4NonBattlefieldWithPeers (g : Game) (o : GameObject) : Layer4Result :=
  let base := g.evalLayer4NonBattlefield o
  let isCr := base.types.contains .creature
  let pushDedup {α : Type} [BEq α] (acc elems : Array α) : Array α :=
    elems.foldl (fun a x => if a.contains x then a else a.push x) acc
  let extraTypes := g.nonBfPeerAddedNonCreatureTypes o base.types
  let types1 := if extraTypes.isEmpty then base.types else pushDedup base.types extraTypes
  let extraSups := g.nonBfPeerAddedSupertypes o types1
  let sups1 := if extraSups.isEmpty then base.supertypes else pushDedup base.supertypes extraSups
  let subs1 := g.applyNonBfPeerCreatureSubtypeMods o isCr base.subtypes
  let subs2 :=
    if types1.contains .land then
      let extraLandSubs := g.nonBfPeerAddedLandSubtypes o
      if extraLandSubs.isEmpty then subs1 else pushDedup subs1 extraLandSubs
    else subs1
  let subs3 :=
    if o.zone == .stack && g.layerSummary.hasType then
      g.activeEffects.foldl (fun subs (_, eff) =>
        match eff with
        | .layered (.objects ids) (.types .add mTs mSubs mSups remTs remSubs remSups remAllCr remAllLand) d =>
          if mTs.isEmpty && mSups.isEmpty && remTs.isEmpty && remSubs.isEmpty && remSups.isEmpty &&
              !remAllCr && !remAllLand && ids.contains o.id && g.durationActive d then
            let corr :=
              if types1.contains .creature || types1.contains .kindred then mSubs
              else mSubs.filter CardSubtype.isNoncreature
            pushDedup subs corr
          else subs
        | _ => subs) subs2
    else subs2
  { base with types := types1, subtypes := subs3, supertypes := sups1 }

/-- Creature cards in `p`'s graveyard (evaluated via non-battlefield Layer 1–4 CDAs, CR 113.6). -/
def gyCreatureCards (g : Game) (p : PlayerId) : Nat :=
  match g.findPlayer? p with
  | none => 0
  | some pl =>
  pl.graveyard.foldl (fun acc id =>
    match g.findObject? id with
    | some c =>
      if isDiscardableCard c && (g.evalLayer4NonBattlefield c).types.contains .creature then acc + 1
      else acc
    | none => acc) 0

/-- Whether any active Layer 4 continuous effect or battlefield/emblem static
ability sets another land's subtype exclusively to one or more basic land types
(CR 305.7, e.g. Blood Moon / Harbinger of the Seas / Spreading Seas / Song of the Dryads). -/
def hasActiveBasicLandSetEffect (g : Game) (ls? : Option LayerSummary := none) : Bool :=
  let ls := ls?.getD g.layerSummary
  let hasCopy := ls.hasCopy
  let effHas :=
    ls.hasBasicLandSet &&
      g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.types .set _ subs _ _ remSubs _ _ _) d =>
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          g.durationActive d && !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
        | .layered _ (.abilities add _) d =>
          g.durationActive d && add.staticAbilities.any (staticIsBasicLandSet 3)
        | _ => false
  effHas ||
  g.battlefield.any (fun src =>
    !src.status.faceDown &&
      let bc := g.fastBaseCard hasCopy src
      !bc.staticAbilities.isEmpty && bc.staticAbilities.any (staticIsExternalBasicLandSet 3)) ||
  (g.zoneObjects .command).any (fun src =>
    !src.printed.staticAbilities.isEmpty &&
      isCommandActiveCard src (if hasCopy then g.baseCard src else src.printed) &&
      src.printed.staticAbilities.any (staticIsExternalBasicLandSet 3))

private def cmpOpEvalL4 : CmpOp → Int → Int → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

/-- Four CR 700.8 party creature subtypes. -/
def partySubtypes : Array CardSubtype := #[.cleric, .rogue, .warrior, .wizard]

/-- Single-creature CR 700.8b DP step over the 16-bit bitset of reachable party-role subsets
(bit `m` of `dp` is set iff role subset `m ∈ [0..15]` can be filled by distinct creatures seen
so far, with bit 0 = Cleric, bit 1 = Rogue, bit 2 = Warrior, bit 3 = Wizard). Because each branch
shifts from the previous `dp`, a single creature fills at most one role even when it has multiple
party subtypes or Changeling. -/
def partyDpStep (dp : UInt32) (isCleric isRogue isWarrior isWizard : Bool) : UInt32 :=
  dp
    ||| (if isCleric  then (dp &&& 0x5555) <<< 1 else 0)
    ||| (if isRogue   then (dp &&& 0x3333) <<< 2 else 0)
    ||| (if isWarrior then (dp &&& 0x0F0F) <<< 4 else 0)
    ||| (if isWizard  then (dp &&& 0x00FF) <<< 8 else 0)

/-- Maximum number of party roles (0–4) reachable in the 16-bit DP state `dp` (CR 700.8a–b). -/
def partyDpMaxSize (dp : UInt32) : Nat :=
  if (dp &&& 0x8000) != 0 then 4
  else if (dp &&& 0x6880) != 0 then 3
  else if (dp &&& 0x1668) != 0 then 2
  else if (dp &&& 0x0116) != 0 then 1
  else 0

/-- Whether all four party roles (mask `0b1111 = 15`) are simultaneously reachable (CR 700.8c). -/
@[inline] def partyDpIsFull (dp : UInt32) : Bool :=
  (dp &&& 0x8000) != 0

/-- Pure fold computing the reachable party-role DP bitset over an array of per-creature
`(isCleric, isRogue, isWarrior, isWizard)` role tuples (CR 700.8a–b). -/
def partyDpOfRoles (roles : Array (Bool × Bool × Bool × Bool)) : UInt32 :=
  roles.foldl (fun dp (c, rg, w, wz) => partyDpStep dp c rg w wz) 1

/-- Exact maximum party size (0–4) for a sequence of per-creature role tuples (CR 700.8a–b). -/
def partySizeOfRoles (roles : Array (Bool × Bool × Bool × Bool)) : Nat :=
  partyDpMaxSize (partyDpOfRoles roles)

/-- Whether a sequence of distinct chosen creatures' role tuples admits an injective assignment
into `{Cleric, Rogue, Warrior, Wizard}` (CR 700.8d). -/
def rolesFormValidParty (roles : Array (Bool × Bool × Bool × Bool)) : Bool :=
  roles.size ≤ 4 && partySizeOfRoles roles == roles.size

/-- Four-bit party-role flags `(isCleric, isRogue, isWarrior, isWizard)` for an object given
creature-type and subtype predicates (CR 700.8: non-creatures contribute all `false`). -/
def partyRoleFlagsOf (isCreature : Bool) (hasSub : CardSubtype → Bool) :
    Bool × Bool × Bool × Bool :=
  if isCreature then
    (hasSub .cleric, hasSub .rogue, hasSub .warrior, hasSub .wizard)
  else
    (false, false, false, false)

/-- Party-size query callback used to parameterize Layer-4 evaluation without cyclic recursion:
given a player `p` and optional tentative Layer-4 `(types, subtypes, supertypes)` state for the
object currently being evaluated, returns `p`'s CR 700.8 party size (`0..4`). -/
abbrev PartySizeOracle :=
  PlayerId → Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) → Nat

/-- Non-recursive base Layer-4 party size (Layer 1a copy, face-down masking, Layer 3 text change,
Changeling, and own type/subtype CDAs via `evalLayer4NonBattlefield`, substituting `cur` for `oid`
when supplied). Used as the Pass-0 seed for `evalPartyRoleTable`. -/
def partySizeBase (g : Game) (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Nat :=
  let dp : UInt32 := g.battlefield.foldl (fun dp x =>
    if g.controllerOf x == some p then
      let (isCre, subs) :=
        match curObj? with
        | some (oid, cur) =>
          if x.id == oid then (cur.1.contains .creature, cur.2.1)
          else
            let r := g.evalLayer4NonBattlefield x
            (r.types.contains .creature, r.subtypes)
        | none =>
          let r := g.evalLayer4NonBattlefield x
          (r.types.contains .creature, r.subtypes)
      let (c, rg, w, wz) := partyRoleFlagsOf isCre subs.contains
      if c || rg || w || wz then partyDpStep dp c rg w wz else dp
    else dp) 1
  partyDpMaxSize dp

private def playerPredUsesParty (p : PlayerPred) : Bool :=
  match p with
  | .hasFullParty => true
  | .metric .partySize _ _ => true
  | .not q => playerPredUsesParty q
  | .all ps => ps.attach.any fun ⟨q, _⟩ => playerPredUsesParty q
  | .anyOf ps => ps.attach.any fun ⟨q, _⟩ => playerPredUsesParty q
  | _ => false
termination_by sizeOf p

private def playerFilterUsesParty (pf : PlayerFilter) : Bool :=
  playerPredUsesParty pf.pred

private def zoneOwnerUsesParty : ZoneOwnerSpec → Bool
  | .matching pf => playerFilterUsesParty pf
  | _ => false

private def objPredUsesParty (pred : ObjectPred) : Bool :=
  match pred with
  | .all ps => ps.attach.any fun ⟨p, _⟩ => objPredUsesParty p
  | .any ps => ps.attach.any fun ⟨p, _⟩ => objPredUsesParty p
  | .not p => objPredUsesParty p
  | .controlledBy pf => playerFilterUsesParty pf
  | .ownedBy pf => playerFilterUsesParty pf
  | .hasAttachment { zones := fz, pred := fpred } =>
    zoneOwnerUsesParty fz.owner || objPredUsesParty fpred
  | _ => false
termination_by sizeOf pred

private def condUsesParty (cond : Condition) : Bool :=
  match cond with
  | .not c => condUsesParty c
  | .all cs => cs.attach.any fun ⟨c, _⟩ => condUsesParty c
  | .any cs => cs.attach.any fun ⟨c, _⟩ => condUsesParty c
  | .playerPred pe pp =>
    playerPredUsesParty pp ||
      match pe with
      | .matching _ pp' => playerPredUsesParty pp'
      | _ => false
  | .cmp _ (.playerMetric .partySize _) _ => true
  | .cmp _ (.aggregate _ _ (.inZones zs pred)) _ =>
    zoneOwnerUsesParty zs.owner || objPredUsesParty pred
  | .cmp _ (.manaSymbols _ (.inZones zs pred) _) _ =>
    zoneOwnerUsesParty zs.owner || objPredUsesParty pred
  | .forAll _ pred => objPredUsesParty pred
  | .exists (.inZones zs pred) => zoneOwnerUsesParty zs.owner || objPredUsesParty pred
  | .exists (.filter _ pred) => objPredUsesParty pred
  | .turnHistory (.eventOccurredThisTurn pf pat)
  | .turnHistory (.eventOccurredLastTurn pf pat) =>
    playerFilterUsesParty pf ||
      match pat with
      | .permanentEntered pred _ | .permanentDied pred _
      | .permanentLeftBattlefield pred | .permanentReturnedToHand pred _
      | .sacrificedPermanent pred | .turnedFaceUp pred
      | .castSpell pred _ _ _ => objPredUsesParty pred
      | _ => false
  | _ => false
termination_by sizeOf cond

private def scopeUsesParty : L4Scope → Bool
  | .effScope _ => false
  | .staticScope _ _ cond? flt =>
    cond?.any condUsesParty || zoneOwnerUsesParty flt.zones.owner || objPredUsesParty flt.pred

private def pendingUsesParty (pending : Array (L4TsSource × Layer4Entry)) : Bool :=
  pending.any fun (_, e) => scopeUsesParty e.scope

def matchPlayerFilterL4With (g : Game) (partyOf : PlayerId → Nat) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (cand : PlayerId) : Bool :=
  let relOk :=
    match pf.relation with
    | .you => cand == srcCtrl
    | .opponent => cand != srcCtrl && !g.areTeammates srcCtrl cand
    | .teammate => cand != srcCtrl && g.areTeammates srcCtrl cand
    | .yourTeam => cand == srcCtrl || g.areTeammates srcCtrl cand
    | .anyPlayer => true
  if !relOk then false
  else
    match pf.pred with
    | .any => true
    | .isMonarch => (g.findPlayer? cand).any (·.isMonarch)
    | .isActivePlayer => cand == g.activePlayer
    | .mostLife =>
      let living := g.livingPlayers
      match g.findPlayer? cand with
      | some pl => living.any (·.id == cand) && living.all fun q => pl.life ≥ q.life
      | none => false
    | .hasDesignation .citysBlessing => (g.findPlayer? cand).any (·.citysBlessing)
    | .hasDesignation .enduringStory => (g.findPlayer? cand).any (·.enduringStory)
    | .hasDesignation .initiative => (g.findPlayer? cand).any (·.hasInitiative)
    | .not .isActivePlayer => cand != g.activePlayer
    | .not .isMonarch => !(g.findPlayer? cand).any (·.isMonarch)
    | .not .mostLife =>
      let living := g.livingPlayers
      match g.findPlayer? cand with
      | some pl => !(living.any (·.id == cand) && living.all fun q => pl.life ≥ q.life)
      | none => true
    | .metric .timesDescendedThisTurn op (.const n) =>
      cmpOpEvalL4 op (Int.ofNat (g.timesDescendedThisTurn cand)) n
    | .not (.metric .timesDescendedThisTurn op (.const n)) =>
      !cmpOpEvalL4 op (Int.ofNat (g.timesDescendedThisTurn cand)) n
    | .hasFullParty => partyOf cand == 4
    | .not .hasFullParty => partyOf cand != 4
    | .metric .partySize op (.const n) =>
      cmpOpEvalL4 op (Int.ofNat (partyOf cand)) n
    | .not (.metric .partySize op (.const n)) =>
      !cmpOpEvalL4 op (Int.ofNat (partyOf cand)) n
    | _ => true

def evalObjPredL4With (g : Game) (partyOf : PlayerId → Nat) (src : GameObject)
    (srcCtrl : PlayerId) (cand : GameObject)
    (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (pred : ObjectPred) : Bool :=
  let effSubs :=
    if candL4.1.contains .creature || candL4.1.contains .kindred then candL4.2.1
    else candL4.2.1.filter CardSubtype.isNoncreature
  match pred with
  | .all ps => ps.attach.all (fun ⟨p, _⟩ => evalObjPredL4With g partyOf src srcCtrl cand candL4 p)
  | .any ps => ps.attach.any (fun ⟨p, _⟩ => evalObjPredL4With g partyOf src srcCtrl cand candL4 p)
  | .not p => !evalObjPredL4With g partyOf src srcCtrl cand candL4 p
  | .hasType t => candL4.1.contains t
  | .hasSupertype s => candL4.2.2.contains s
  | .hasSubtype sref =>
    match sref with
    | .literal s => effSubs.contains s
    | .chosenOnSource => (src.status.chosenCreatureType.orElse (fun _ => src.status.chosenPlaneswalkerType)).any effSubs.contains
    | .fromStep _ | .anyFromStep _ => false
  | .hasColor cref =>
    let cols := (g.baseCard cand).colors
    match cref with
    | .literal c => cols.contains c
    | .chosenOnSource => src.status.chosenColor.any cols.contains
    | .commanderIdentity => false
    | .fromStep _ => false
  | .colorCount op n => cmpOpEvalL4 op (Int.ofNat (g.baseCard cand).colors.count) (Int.ofNat n)
  | .named nref =>
    let nms := g.effectiveNames cand
    match nref with
    | .literal s => !s.isEmpty && nms.contains s
    | .chosenOnSource => src.status.chosenName.any fun nm => !nm.isEmpty && nms.contains nm
    | .anyChosenOnSource =>
      src.status.chosenName.any (fun nm => !nm.isEmpty && nms.contains nm) ||
        src.status.chosenNames.any (fun nm => !nm.isEmpty && nms.contains nm)
  | .isToken v => cand.printed.isToken == v
  | .isFaceDown v => cand.status.faceDown == v
  | .isCopy v => cand.isCopy == v
  | .isCommander => cand.isCommander
  | .tapped v => cand.status.tapped == v
  | .phasedOut v => cand.status.phasedOut == v
  | .isKind .card => isDiscardableCard cand
  | .isKind .permanentCard => isDiscardableCard cand && candL4.1.any CardType.isPermanentType
  | .isKind .spell => cand.zone == .stack && !(g.baseCard cand).types.isEmpty
  | .isKind .modalSpell => false
  | .isKind .outlaw =>
    effSubs.any fun s =>
      s == .assassin || s == .mercenary || s == .pirate || s == .rogue || s == .warlock
  | .isKind .suspended =>
    cand.zone == .exile && cand.status.counterCount .time > 0 &&
      (g.baseCard cand).keywords.any (fun | .suspend .. => true | _ => false)
  | .isKind .foretold =>
    cand.zone == .exile && cand.status.faceDown && cand.status.foretoldTurn.isSome
  | .hasDesignation .prepared => cand.status.prepared
  | .hasDesignation .harnessed => cand.status.harnessed
  | .hasDesignation .goaded => cand.status.goaded || cand.lkiLayer6.any (·.goaded)
  | .hasDesignation .suspected => cand.status.suspected
  | .hasDesignation .saddled => cand.status.saddled
  | .hasDesignation .solved => cand.status.solved
  | .hasDesignation .monstrous => cand.status.monstrous
  | .hasDesignation .renowned => cand.status.renowned
  | .hasDesignation (.classLevel lvl) => cand.status.classLevel ≥ lvl
  | .hasDesignation .echoUnpaid => cand.status.echoUnpaid
  | .combatRole .attacking => cand.status.attacking || cand.lkiLayer6.any (·.attacking)
  | .combatRole .blocking => !cand.status.blocking.isEmpty
  | .combatRole .blockingAlone =>
    !cand.status.blocking.isEmpty &&
      !(g.battlefield.any fun other => other.id != cand.id && !other.status.blocking.isEmpty)
  | .counterCount k? op (.const n) =>
    let cnt :=
      match k? with
      | some k => cand.status.counterCount k
      | none => cand.status.toCounterBag.foldl (fun a (_, c) => a + c) 0
    cmpOpEvalL4 op (Int.ofNat cnt) n
  | .stat .manaValue op rhs _ =>
    let lhs := Int.ofNat (g.nonStackManaValue cand)
    match rhs with
    | .const n => cmpOpEvalL4 op lhs n
    | .objectStat .manaValue .this => cmpOpEvalL4 op lhs (Int.ofNat (g.nonStackManaValue src))
    | .counterCount k? .this =>
      let cnt :=
        match k? with
        | some k => src.status.counterCount k
        | none => src.status.toCounterBag.foldl (fun a (_, c) => a + c) 0
      cmpOpEvalL4 op lhs (Int.ofNat cnt)
    | _ => false
  | .sameAs .this => cand.id == src.id
  | .sameAs .attachedHost => src.isOnBattlefield && src.attachedTo == some cand.id
  | .otherThan .this => cand.id != src.id
  | .otherThan .attachedHost => !(src.isOnBattlefield && src.attachedTo == some cand.id)
  | .controlledBy pf => (g.controllerOf cand).any (matchPlayerFilterL4With g partyOf srcCtrl pf)
  | .ownedBy pf => matchPlayerFilterL4With g partyOf srcCtrl pf cand.owner
  | .attachedTo .this => cand.attachedTo == some src.id
  | .hasAttachment { zones := fz, pred := fpred } =>
    g.battlefield.any fun att =>
      att.attachedTo == some cand.id &&
        (let ownerOk :=
           match fz.owner with
           | .any => true
           | .matching pf => matchPlayerFilterL4With g partyOf srcCtrl pf att.owner
           | .ofPlayer .you => att.owner == srcCtrl
           | _ => true
         ownerOk &&
           let attBc := g.baseCard att
           let attL4 := (attBc.types, attBc.subtypes, attBc.supertypes)
           evalObjPredL4With g partyOf src srcCtrl att attL4 fpred)
  | .history .activatedThisTurn =>
    cand.zone == .battlefield && g.wasActivatedThisTurn cand.id
  | _ => false
termination_by sizeOf pred

def evalCondL4AtomWith (g : Game) (partyOf : PartySizeOracle) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (cond : Condition) : Bool :=
  let partyAt (p : PlayerId) : Nat := partyOf p (some (o.id, cur))
  match cond with
  | .isYourTurn => g.isOnActiveTeam srcCtrl
  | .isNight => g.isNight
  | .duringStep st => g.step == st
  | .duringPhase ph => g.step.phase == ph
  | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const min)
  | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.hasType .creature, .isCard]))) (.const min) =>
    decide (g.gyCreatureCards srcCtrl >= min.toNat)
  | .cmp op (.aggregate .count .one (.inZones zs pred)) (.const n) =>
    if !zs.zones.isEmpty && !zs.zones.contains .battlefield then false
    else
      let total : Nat := g.battlefield.foldl (fun acc x =>
        let ownerOk :=
          match zs.owner with
          | .any => true
          | .matching pf => matchPlayerFilterL4With g partyAt srcCtrl pf x.owner
          | .ofPlayer .you => x.owner == srcCtrl
          | _ => true
        if !ownerOk then acc
        else
          let xL4 :=
            if x.id == o.id then cur
            else
              let xBc := g.baseCard x
              (xBc.types, xBc.subtypes, xBc.supertypes)
          if evalObjPredL4With g partyAt src srcCtrl x xL4 pred then acc + 1 else acc) 0
      cmpOpEvalL4 op (Int.ofNat total) n
  | .cmp op (.counterCount k? .this) (.const n) =>
    let cnt :=
      match k? with
      | some k => src.status.counterCount k
      | none => src.status.toCounterBag.foldl (fun a (_, c) => a + c) 0
    cmpOpEvalL4 op (Int.ofNat cnt) n
  | .cmp op (.manaSymbols cols (.inZones zs pred) _) (.const n) =>
    if !zs.zones.isEmpty && !zs.zones.contains .battlefield then false
    else
      let total : Nat := g.battlefield.foldl (fun acc x =>
        let ownerOk :=
          match zs.owner with
          | .any => true
          | .matching pf => matchPlayerFilterL4With g partyAt srcCtrl pf x.owner
          | .ofPlayer .you => x.owner == srcCtrl
          | _ => true
        if !ownerOk || x.status.faceDown then acc
        else
          let xBc := g.baseCard x
          let xL4 := if x.id == o.id then cur else (xBc.types, xBc.subtypes, xBc.supertypes)
          if evalObjPredL4With g partyAt src srcCtrl x xL4 pred then
            acc + xBc.manaCost.symbolsIncludingColors cols
          else acc) 0
      cmpOpEvalL4 op (Int.ofNat total) n
  | .playerPred .you (.hasDesignation .citysBlessing) => (g.findPlayer? srcCtrl).any (·.citysBlessing)
  | .playerPred .you (.hasDesignation .enduringStory) => (g.findPlayer? srcCtrl).any (·.enduringStory)
  | .playerPred .you .isMonarch => (g.findPlayer? srcCtrl).any (·.isMonarch)
  | .playerPred .you .isActivePlayer => g.activePlayer == srcCtrl
  | .playerPred .you .hasFullParty => partyAt srcCtrl == 4
  | .playerPred .you (.not .hasFullParty) => partyAt srcCtrl != 4
  | .playerPred (.matching .opponent .hasFullParty) .any =>
    g.livingOpponents srcCtrl |>.any (fun q => partyAt q.id == 4)
  | .playerPred (.matching .anyPlayer .hasFullParty) .any =>
    g.livingPlayers.any (fun pl => partyAt pl.id == 4)
  | .playerPred .you .mostLife =>
    let living := g.livingPlayers
    match g.findPlayer? srcCtrl with
    | some pl => living.any (·.id == srcCtrl) && living.all fun q => pl.life ≥ q.life
    | none => false
  | .cmp op (.playerMetric .speed .you) (.const n) =>
    let spd := ((g.findPlayer? srcCtrl).map (·.speedValue)).getD 0
    cmpOpEvalL4 op (Int.ofNat spd) n
  | .cmp op (.playerMetric .timesDescendedThisTurn .you) (.const n) =>
    cmpOpEvalL4 op (Int.ofNat (g.timesDescendedThisTurn srcCtrl)) n
  | .cmp op (.playerMetric .partySize .you) (.const n) =>
    cmpOpEvalL4 op (Int.ofNat (partyAt srcCtrl)) n
  | .exists .this => true
  | .forAll .this pred =>
    let srcBc := g.baseCard src
    let srcL4 := if src.id == o.id then cur else (srcBc.types, srcBc.subtypes, srcBc.supertypes)
    evalObjPredL4With g partyAt src srcCtrl src srcL4 pred
  | .exists (.inZones zs pred) =>
    if !zs.zones.isEmpty && !zs.zones.contains .battlefield then false
    else
      g.battlefield.any fun x =>
        let ownerOk :=
          match zs.owner with
          | .any => true
          | .matching pf => matchPlayerFilterL4With g partyAt srcCtrl pf x.owner
          | .ofPlayer .you => x.owner == srcCtrl
          | _ => true
        if !ownerOk then false
        else
          let xL4 :=
            if x.id == o.id then cur
            else
              let xBc := g.baseCard x
              (xBc.types, xBc.subtypes, xBc.supertypes)
          evalObjPredL4With g partyAt src srcCtrl x xL4 pred
  | .exists (.filter (.linkedExile .this) pred) =>
    (src.leaveTriggerExile ++ src.linkedExile).any fun eid =>
      match g.findObject? eid with
      | some eo =>
        if eo.zone == .exile then
          let eoL4 := g.evalLayer4NonBattlefieldWithPeers eo
          evalObjPredL4With g partyAt src srcCtrl eo (eoL4.types, eoL4.subtypes, eoL4.supertypes) pred
        else false
      | none => false
  | .turnHistory hp =>
    let evalEventObjPred : EventObject → ObjectPred → Bool := fun eo pred =>
      let rec go : ObjectPred → Bool
        | .all ps => ps.attach.all (fun ⟨p, _⟩ => go p)
        | .any ps => ps.attach.any (fun ⟨p, _⟩ => go p)
        | .not p => !go p
        | .hasType t => eo.types.contains t
        | .hasSupertype s => eo.supertypes.contains s
        | .hasSubtype (.literal s) => eo.subtypes.contains s
        | .hasSubtype .chosenOnSource => (src.status.chosenCreatureType.orElse (fun _ => src.status.chosenPlaneswalkerType)).any eo.subtypes.contains
        | .hasColor (.literal c) => eo.colors.contains c
        | .hasColor .chosenOnSource => src.status.chosenColor.any eo.colors.contains
        | .colorCount op n => cmpOpEvalL4 op (Int.ofNat eo.colors.count) (Int.ofNat n)
        | .named (.literal s) => !s.isEmpty && eo.effectiveNames.contains s
        | .named .chosenOnSource => src.status.chosenName.any fun nm => !nm.isEmpty && eo.effectiveNames.contains nm
        | .named .anyChosenOnSource =>
          src.status.chosenName.any (fun nm => !nm.isEmpty && eo.effectiveNames.contains nm) ||
            src.status.chosenNames.any (fun nm => !nm.isEmpty && eo.effectiveNames.contains nm)
        | .isToken v => eo.token == v
        | .isFaceDown v => eo.faceDown == v
        | .isCopy v => eo.isCopy == v
        | .isCommander => eo.isCommander
        | .tapped v => eo.tapped == v
        | .phasedOut v => eo.phasedOut == v
        | .isKind .outlaw =>
          eo.subtypes.any fun s =>
            s == .assassin || s == .mercenary || s == .pirate || s == .rogue || s == .warlock
        | .sameAs .this => eo.id == some src.id
        | .otherThan .this => eo.id != some src.id
        | .controlledBy pf => eo.controller.any (matchPlayerFilterL4With g partyAt srcCtrl pf)
        | .ownedBy pf => matchPlayerFilterL4With g partyAt srcCtrl pf eo.owner
        | .history .activatedThisTurn =>
          eo.zone == .battlefield && eo.id.any g.wasActivatedThisTurn
        | _ => false
      go pred
    let evalHistOnTurn (targetTurn : Nat) (who : PlayerFilter) (pat : EventPattern) : Bool :=
      let pids := g.players.filterMap fun pl =>
        if matchPlayerFilterL4With g partyAt srcCtrl who pl.id then some pl.id else none
      if pids.isEmpty then false
      else
        let (lo, hi) := g.turnEventRange targetTurn
        let hi' := min hi g.events.size
        let anyPlayer := who == .any
        let matchesCtrl (p? : Option PlayerId) : Bool :=
          match p? with
          | some p => pids.contains p
          | none => anyPlayer
        match pat with
        | .permanentEntered pred minCount =>
          let count : Nat := Id.run do
            let mut n := 0
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.zone (.moved _ after fromZ .battlefield _ _ _ _)) =>
                  if fromZ != .battlefield && !after.phasedOut &&
                      matchesCtrl after.controller && evalEventObjPred after pred then
                    n := n + 1
                | .rules (.zone (.created obj ctrl)) =>
                  if obj.zone == .battlefield && !obj.phasedOut &&
                      pids.contains (obj.controller.getD ctrl) && evalEventObjPred obj pred then
                    n := n + 1
                | _ => pure ()
            return n
          count >= minCount
        | .permanentDied pred minCount =>
          let count : Nat := Id.run do
            let mut n := 0
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
                  if !before.phasedOut && matchesCtrl before.controller && evalEventObjPred before pred then
                    n := n + 1
                | _ => pure ()
            return n
          count >= minCount
        | .permanentLeftBattlefield pred =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.zone (.moved before _ .battlefield toZ _ _ _ _ false)) =>
                  if toZ != .battlefield && !before.phasedOut &&
                      matchesCtrl before.controller && evalEventObjPred before pred then
                    return true
                | .rules (.zone (.ceasedToExist before)) =>
                  if before.zone == .battlefield && !before.phasedOut &&
                      matchesCtrl before.controller && evalEventObjPred before pred then
                    return true
                | _ => pure ()
            return false
        | .permanentReturnedToHand pred intoMatchingHand =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.zone (.moved before _ .battlefield (.hand handOwner) _ _ _ _ false)) =>
                  if !before.phasedOut &&
                      (if intoMatchingHand then pids.contains handOwner else matchesCtrl before.controller) &&
                      evalEventObjPred before pred then
                    return true
                | _ => pure ()
            return false
        | .sacrificedPermanent pred =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.zone (.moved before _ .battlefield _ .sacrifice actor _ _ false)) =>
                  if !before.phasedOut &&
                      matchesCtrl (actor.orElse fun _ => before.controller) && evalEventObjPred before pred then
                    return true
                | _ => pure ()
            return false
        | .turnedFaceUp pred =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.permanent (.turnedFaceUp eo _)) =>
                  if (anyPlayer || matchesCtrl ((e.cause?.bind EventCause.actor?).orElse fun _ => eo.controller)) && evalEventObjPred eo pred then
                    return true
                | _ => pure ()
            return false
        | .descended minCount =>
          let need := max 1 minCount
          pids.any fun p => GameEvent.timesDescended g.events targetTurn p lo hi ≥ need
        | .committedCrime =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.player (.committedCrime q)) =>
                  if pids.contains q then return true
                | _ => pure ()
            return false
        | .searchedLibrary =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.player (.searched q libOwner _)) =>
                  if pids.contains q && libOwner == q then return true
                | _ => pure ()
            return false
        | .castSpell pred notFromZ? warpedOnly fromZone? =>
          Id.run do
            for h : i in [lo:hi'] do
              let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
              if e.turn == targetTurn then
                match e.change with
                | .rules (.cast (.spellCast eo q fromZone)) =>
                  if pids.contains q &&
                      notFromZ?.all (fun z => fromZone.kind != z) &&
                      fromZone?.all (fun z => fromZone.kind == z) &&
                      (!warpedOnly || eo.id.any (GameEvent.castForWarp g.events)) &&
                      evalEventObjPred eo pred then
                    return true
                | _ => pure ()
            return false
        | _ => false
    match hp with
    | .eventOccurredThisTurn who pat => evalHistOnTurn g.turnNumber who pat
    | .eventOccurredLastTurn who pat =>
      if g.turnNumber > 1 then evalHistOnTurn (g.turnNumber - 1) who pat else false
    | _ => false
  | _ => false

def evalCondL4With (g : Game) (partyOf : PartySizeOracle) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (cond : Condition) : Bool :=
  match cond with
  | .not c => !evalCondL4With g partyOf src srcCtrl o cur c
  | .all cs => cs.attach.all (fun ⟨c, _⟩ => evalCondL4With g partyOf src srcCtrl o cur c)
  | .any cs => cs.attach.any (fun ⟨c, _⟩ => evalCondL4With g partyOf src srcCtrl o cur c)
  | other => evalCondL4AtomWith g partyOf src srcCtrl o cur other
termination_by sizeOf cond

/-- Single-step CR 305.7 basic-land-type-stripping transition for Layer 4:
setting a land's subtypes exclusively to one or more basic land types strips
printed rules text; losing the land type, overwriting with non-basic/mixed land
subtypes, or removing all basic land types clears the stripped flag. -/
def stepLayer4Stripped (mod : TypeSetMod)
    (next : Array CardType × Array CardSubtype × Array Supertype)
    (stripped : Bool) : Bool :=
  if !next.1.contains .land then
    false
  else if mod.mode == .set && !mod.subtypes.isEmpty then
    let setLandSubs :=
      mod.subtypes.filter (fun s => s.kind == .land && !mod.removeSubtypes.contains s)
    !setLandSubs.isEmpty && setLandSubs.all CardSubtype.isBasicLandType
  else if stripped && !next.2.1.any CardSubtype.isBasicLandType then
    false
  else
    stripped

def evalLayer4Loop
    (scopeMatchesL4 : (Array CardType × Array CardSubtype × Array Supertype) → L4Scope → Bool) :
    Nat → Array Layer4Entry → (Array CardType × Array CardSubtype × Array Supertype) → Bool →
    (Array CardType × Array CardSubtype × Array Supertype) × Bool
  | 0, _, cur, stripped => (cur, stripped)
  | fuel + 1, rem, cur, stripped =>
    let applicable := rem.filter (fun e => scopeMatchesL4 cur e.scope)
    if hne : 0 < applicable.size then
      let applyStep (c : Array CardType × Array CardSubtype × Array Supertype)
          (e : Layer4Entry) : Array CardType × Array CardSubtype × Array Supertype :=
        e.mod.apply c.1 c.2.1 c.2.2
      let dependsOn (a b : Layer4Entry) : Bool :=
        a.idx != b.idx &&
          scopeMatchesL4 cur a.scope != scopeMatchesL4 (applyStep cur b) a.scope
      let chosen :=
        (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
      let next := applyStep cur chosen
      let stripped' := stepLayer4Stripped chosen.mod next stripped
      evalLayer4Loop scopeMatchesL4 fuel (rem.filter (fun e => e.idx != chosen.idx)) next stripped'
    else (cur, stripped)

/-- Prepared Layer 4 inputs (initial types/subtypes/supertypes and collected pending entries)
extracted so `evalLayer4Full` keeps a compact proof-facing wrapper around `evalLayer4Loop`. -/
structure Layer4Prepared where
  bc : CardDef
  initTypes : Array CardType
  initSubs : Array CardSubtype
  initSups : Array Supertype
  pending : Array (L4TsSource × Layer4Entry)
deriving Inhabited

/-- True when `o` is a battlefield permanent currently designated as its controller's
Ring-bearer while that player's emblem named The Ring has its first ability (CR 701.54c). -/
@[inline] def isLegendaryRingBearer (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield &&
    g.players.any fun pl =>
      pl.theRingAbilities ≥ 1 && pl.ringBearerId == some o.id && g.controlledBy o pl.id

/-- Collect Layer 4 initial types/subtypes/supertypes and pending continuous entries for
battlefield permanent `o`, parameterized by `partyOf` to break cyclic peer Layer-4 party queries. -/
@[noinline] def evalLayer4PrepareWith (g : Game) (partyOf : PartySizeOracle) (o : GameObject)
    (ls? : Option LayerSummary := none) : Layer4Prepared :=
  let pushDedup {α : Type} [BEq α] (acc elems : Array α) : Array α :=
    elems.foldl (fun a x => if a.contains x then a else a.push x) acc
  let ls := ls?.getD g.layerSummary
  let hasCopy := ls.hasCopy
  let bc := g.fastBaseCard hasCopy o
  let oTcs := if ls.hasText then g.evalLayer3 o else #[]
  let initTypes0 :=
    if o.status.faceDown || bc.hasProtectionFromChosenCardType ||
        bc.staticAbilities.any (fun
          | .replacement _ (.asEntersChoose (.cardType allowed)) => !allowed.isEmpty
          | .replacement _ (.asEntersChoose (.cardTypeExcept _ _)) => true
          | .replacement _ (.asEntersChoose .sharedCraftCardType) => true
          | .replacement _ (.all rs) =>
            rs.any (fun | .asEntersChoose .sharedCraftCardType => true | _ => false)
          | .costModifier _ (.spells _ (.isKind .ofChosenCardType) ..) _ => true
          | _ => false) then bc.types
    else
      match o.status.chosenCardType with
      | some t => if bc.types.contains t then bc.types else bc.types.push t
      | none => bc.types
  let rawSubs := bc.subtypes
  let textSubs := if oTcs.isEmpty then rawSubs else rawSubs.map (TextChange.applySubtype oTcs)
  let mappedOwnL4 :=
    if o.status.faceDown || bc.staticAbilities.isEmpty then #[]
    else if oTcs.isEmpty then bc.staticAbilities
    else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
  -- CR 613.3 / 702.73a: Changeling and type/subtype CDAs apply first in Layer 4 before non-CDA effects.
  let (initTypes1, initSubs0, initSups0) :=
    mappedOwnL4.foldl (fun (ts, subs, sups) ab =>
      match ab with
      | .characteristicDefining (.setTypes tm) => tm.apply ts subs sups
      | _ => (ts, subs, sups)) (initTypes0, textSubs, bc.supertypes)
  let initSups :=
    if g.isLegendaryRingBearer o && !initSups0.contains .legendary then
      initSups0.push .legendary
    else initSups0
  -- CR 702.103b: A bestowed permanent attached to a creature is an Enchantment — Aura, not a creature.
  let (initTypes, initSubs1) :=
    if isBestowAura o then
      let ts' := initTypes1.filter (· != .creature)
      let ts'' := if ts'.contains .enchantment then ts' else ts'.push .enchantment
      let subs' := pushDedup (initSubs0.filter CardSubtype.isNoncreature) #[.aura]
      (ts'', subs')
    else (initTypes1, initSubs0)
  let hasAllCreatureTypesCda :=
    bc.hasSimpleKeyword .changeling ||
      mappedOwnL4.any (fun | .characteristicDefining .allCreatureTypes => true | _ => false)
  let hasAllNonbasicLandTypesCda :=
    !o.status.faceDown &&
      mappedOwnL4.any (fun | .characteristicDefining .allNonbasicLandTypes => true | _ => false)
  let initSubsA :=
    if hasAllCreatureTypesCda && (initTypes.contains .creature || initTypes.contains .kindred) then
      pushDedup initSubs1 CardSubtype.allCreatureSubtypes
    else initSubs1
  let initSubs :=
    if hasAllNonbasicLandTypesCda && initTypes.contains .land then
      pushDedup initSubsA CardSubtype.allNonbasicLandSubtypes
    else initSubsA
  let bf := g.battlefield
  let cmds := g.zoneObjects .command
  -- CR 613.8 (Urborg + Magus of the Moon / Blood Moon): if a CR 305.7 basic-land-type-setting
  -- effect (e.g. Blood Moon / Magus of the Moon) applies to a land permanent `src`, `src`'s
  -- own Layer 4 static abilities depend on that effect and cease to exist regardless of timestamp.
  let anyBasicLandSet := ls.hasBasicLandSet || g.hasActiveBasicLandSetEffect (some ls)
  let moonSources : Array GameObject :=
    if !anyBasicLandSet then #[]
    else
      bf.filter fun moon =>
        !moon.status.faceDown &&
          let moonBc := g.fastBaseCard hasCopy moon
          !moonBc.types.contains .land && !moonBc.staticAbilities.isEmpty &&
            moonBc.staticAbilities.any (staticIsExternalBasicLandSet 3)
  let isStrippedByBasicLandSet (src : GameObject) : Bool :=
    if !anyBasicLandSet || src.status.faceDown then false
    else
      let srcBc := g.fastBaseCard hasCopy src
      if !srcBc.types.contains .land then false
      else
        let srcL4 : Array CardType × Array CardSubtype × Array Supertype :=
          (srcBc.types, srcBc.subtypes, srcBc.supertypes)
        let effStrips :=
          ls.hasBasicLandSet &&
            g.activeEffects.any fun (eid, s) =>
              match s with
              | .layered sc (.types .set _ subs _ _ remSubs _ _ _) d =>
                let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
                g.durationActive d && g.effectPhasingAllows src eid sc d &&
                  !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType &&
                  match sc with
                  | .objects ids => ids.contains src.id
                  | .creaturesControlledBy p => g.controlledBy src p && srcL4.1.contains .creature
                  | .permanentsOfSubtype p s => g.controlledBy src p && srcL4.2.1.contains s
                  | _ => false
              | _ => false
        let staticStrips :=
          !moonSources.isEmpty &&
            moonSources.any fun moon =>
              moon.id != src.id &&
                let moonBc := g.fastBaseCard hasCopy moon
                let moonCtrl := (g.controllerOf moon).getD moon.owner
                moonBc.staticAbilities.any fun ab =>
                  match ab with
                  | .continuous cond? flt mod =>
                    staticIsExternalBasicLandSet 3 ab &&
                      (flt.zones.zones.isEmpty || flt.zones.zones.contains .battlefield) &&
                      evalObjPredL4With g (fun q => partyOf q (some (src.id, srcL4))) moon moonCtrl src srcL4 flt.pred &&
                      cond?.all (evalCondL4With g partyOf moon moonCtrl src srcL4) &&
                      mod.flatten.any (fun
                        | .modifyTypes tm =>
                          tm.mode == .set && !tm.subtypes.isEmpty &&
                            (let ls' := tm.subtypes.filter (fun s => s.kind == .land && !tm.removeSubtypes.contains s)
                             !ls'.isEmpty && ls'.all CardSubtype.isBasicLandType)
                        | _ => false)
                  | _ => false
        effStrips || staticStrips
  let pending : Array (L4TsSource × Layer4Entry) := Id.run do
    let mut pending : Array (L4TsSource × Layer4Entry) := #[]
    let collectSource (accIn : Array (L4TsSource × Layer4Entry)) (src : GameObject)
        (isBf isEmb : Bool) : Array (L4TsSource × Layer4Entry) := Id.run do
      let mut acc := accIn
      let srcBc := if isEmb then src.printed else g.fastBaseCard hasCopy src
      -- CR 702.161a: Living metal — "During your turn, this permanent is an artifact creature
      -- in addition to its other types." Functions on the battlefield only (CR 113.6) and
      -- applies in Layer 4 from Layer 1a copiable keywords (CR 613.1d / 613.6).
      if !isEmb && src.id == o.id && srcBc.hasSimpleKeyword (.mechanic .livingMetal) then
        let srcCtrl := (g.controllerOf src).getD src.owner
        acc := acc.push (.base, {
          idx := acc.size, ts := (0, 0)
          scope := .staticScope src srcCtrl (some .isYourTurn) StaticAbility.scopeSelf
          mod := KeywordAbility.livingMetalTypeMod
        })
      -- CR 702.151b: Reconfigure — attaching an Equipment with reconfigure to another creature
      -- causes the Equipment to stop being a creature until it becomes unattached from that
      -- creature. Applies in Layer 4 from Layer 1a copiable keywords with the attachment
      -- timestamp (persists if abilities are lost in Layer 6; superseded by a later Layer 4
      -- animation effect, which then causes SBA CR 704.5p / CR 301.5c unattachment).
      if !isEmb && src.id == o.id && o.attachedTo.isSome && !o.status.faceDown &&
          srcBc.keywords.any (fun | .reconfigure _ => true | _ => false) then
        let srcCtrl := (g.controllerOf src).getD src.owner
        acc := acc.push (.attach o, {
          idx := acc.size, ts := (0, 0)
          scope := .staticScope src srcCtrl none StaticAbility.scopeSelf
          mod := { mode := .add, removeTypes := #[.creature], removeAllCreatureTypes := true }
        })
      if !srcBc.staticAbilities.isEmpty then
        let hasL4Mod := srcBc.staticAbilities.any fun
          | .continuous _ _ mod =>
            modAnyLeaf (fun | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType | .setChosenCreatureType | .setChosenBasicLandType | .loseAllLandTypes | .addAllBasicLandTypes | .addAllLandTypes | .copyLinkedCreatureStatsAndTypes _ => true | _ => false) mod
          | _ => false
        if hasL4Mod then
          let srcTcs :=
            if isEmb || !ls.hasText then #[]
            else if src.id == o.id then oTcs
            else g.evalLayer3 src
          let mut srcCtrl? : Option PlayerId := none
          for ab0 in srcBc.staticAbilities do
            let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
            match ab with
            | .continuous cond? sc mod =>
              let mayApply :=
                if StaticAbility.isScopeSelf sc then src.id == o.id
                else if StaticAbility.isAttachedHostScope sc then
                  isBf && src.attachedTo == some o.id
                else
                  sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield
              if mayApply then
                if srcCtrl?.isNone then
                  srcCtrl? := some ((g.controllerOf src).getD src.owner)
                let srcCtrl := srcCtrl?.getD src.owner
                let tsSrc : L4TsSource :=
                  if src.id == o.id && StaticAbility.isScopeSelf sc then .base
                  else if isBf && src.attachedTo == some o.id && StaticAbility.isAttachedHostScope sc then
                    .attach src
                  else if isEmb then .emblem src
                  else .peer src
                for m in mod.flatten do
                  match m with
                  | .modifyTypes tm =>
                    acc := acc.push (tsSrc, {
                      idx := acc.size, ts := (0, 0)
                      scope := .staticScope src srcCtrl cond? sc
                      mod := tm
                      staticSrc? := if src.id != o.id then some (src.id, ab) else none
                    })
                  | .addAllCreatureTypes =>
                    acc := acc.push (tsSrc, {
                      idx := acc.size, ts := (0, 0)
                      scope := .staticScope src srcCtrl cond? sc
                      mod := { mode := .addDedup, subtypes := CardSubtype.allCreatureSubtypes }
                    })
                  | .addChosenCreatureType =>
                    if let some sub := src.status.chosenCreatureType then
                      acc := acc.push (tsSrc, {
                        idx := acc.size, ts := (0, 0)
                        scope := .staticScope src srcCtrl cond? sc
                        mod := { mode := .addDedup, subtypes := #[sub] }
                      })
                  | .setChosenCreatureType =>
                    if let some sub := src.status.chosenCreatureType then
                      acc := acc.push (tsSrc, {
                        idx := acc.size, ts := (0, 0)
                        scope := .staticScope src srcCtrl cond? sc
                        mod := { mode := .addDedup, subtypes := #[sub], removeAllCreatureTypes := true }
                      })
                  | .setChosenBasicLandType =>
                    if let some sub := src.status.chosenBasicLandType then
                      acc := acc.push (tsSrc, {
                        idx := acc.size, ts := (0, 0)
                        scope := .staticScope src srcCtrl cond? sc
                        mod := { mode := .set, subtypes := #[sub] }
                      })
                  | .loseAllLandTypes =>
                    acc := acc.push (tsSrc, {
                      idx := acc.size, ts := (0, 0)
                      scope := .staticScope src srcCtrl cond? sc
                      mod := { mode := .add, removeAllLandTypes := true }
                    })
                  | .addAllBasicLandTypes =>
                    acc := acc.push (tsSrc, {
                      idx := acc.size, ts := (0, 0)
                      scope := .staticScope src srcCtrl cond? sc
                      mod := { mode := .addDedup, subtypes := CardSubtype.basicLandSubtypes }
                    })
                  | .addAllLandTypes =>
                    acc := acc.push (tsSrc, {
                      idx := acc.size, ts := (0, 0)
                      scope := .staticScope src srcCtrl cond? sc
                      mod := { mode := .addDedup, subtypes := CardSubtype.allLandSubtypes }
                    })
                  | .copyLinkedCreatureStatsAndTypes keepSubs =>
                    let lastEx? : Option GameObject :=
                      (src.leaveTriggerExile ++ src.linkedExile).findSomeRev? fun eid =>
                        match g.findObject? eid with
                        | some eo =>
                          if eo.zone == .exile &&
                              (g.evalLayer4NonBattlefield eo).types.contains .creature then
                            some eo
                          else none
                        | none => none
                    if let some exCard := lastEx? then
                      let exCreatureSubs :=
                        ((g.evalLayer4NonBattlefieldWithPeers exCard).subtypes).filter (·.kind == .creature)
                      let merged := keepSubs.foldl (fun a s => if a.contains s then a else a.push s) exCreatureSubs
                      acc := acc.push (tsSrc, {
                        idx := acc.size, ts := (0, 0)
                        scope := .staticScope src srcCtrl cond? sc
                        mod := { mode := .addDedup, subtypes := merged, removeAllCreatureTypes := true }
                      })
                  | _ => pure ()
            | _ => pure ()
      return acc
    -- 1. Self, attached Aura (including conditional), peer-permanent, and command-zone emblem
    -- Layer 4 static abilities (CR 114.4 / 613.1d / 613.7 / 613.8).
    for src in bf do
      if !src.status.faceDown && !isStrippedByBasicLandSet src then
        pending := collectSource pending src true false
    -- CR 614.12: When evaluating Layer 4 on a synthetic entering permanent (`curBf` in
    -- `EtbReplacements`) not yet on `g.battlefield`, include its own self-scoped static
    -- abilities (e.g., Theros Gods checking devotion before entering without counting
    -- themselves in `g.battlefield`).
    if !o.status.faceDown && !bf.any (·.id == o.id) && !isStrippedByBasicLandSet o then
      pending := collectSource pending o true false
    for src in cmds do
      if !src.printed.staticAbilities.isEmpty &&
          isCommandActiveCard src (if hasCopy then g.baseCard src else src.printed) then
        pending := collectSource pending src false true
    -- 2. Active `.layered sc (.types ...)` continuous effects.
    if ls.hasType then
      for h : pos in [0:g.activeEffects.size] do
        let (eid, s) := g.activeEffects[pos]'h.upper
        match s with
        | .layered sc (.types mode ts subs sups remTs remSubs remSups remAllCr remAllLand) d =>
          if g.durationActive d && g.effectPhasingAllows o eid sc d then
            pending := pending.push (.eff eid pos, {
              idx := pending.size, ts := (0, 0), scope := .effScope sc
              mod := {
                mode := mode, types := ts, subtypes := subs, supertypes := sups
                removeTypes := remTs, removeSubtypes := remSubs, removeSupertypes := remSups
                removeAllCreatureTypes := remAllCr, removeAllLandTypes := remAllLand
              }
            })
        | _ => pure ()
    return pending
  { bc := bc
    initTypes := initTypes
    initSubs := initSubs
    initSups := initSups
    pending := pending }

/-- Apply prepared Layer 4 entries in CR 613.7 timestamp and CR 613.8 dependency order,
parameterized by `partyOf` to answer party-gated Layer-4 conditions without cyclic recursion. -/
def evalLayer4FinishWith (g : Game) (partyOf : PartySizeOracle) (o : GameObject)
    (prep : Layer4Prepared) : Layer4Result :=
  let effectiveSubs (ts : Array CardType) (subs : Array CardSubtype) : Array CardSubtype :=
    if ts.contains .creature || ts.contains .kindred then subs
    else subs.filter CardSubtype.isNoncreature
  if prep.pending.isEmpty then
    { types := prep.initTypes
      subtypes := effectiveSubs prep.initTypes prep.initSubs
      supertypes := prep.initSups }
  else
    let scopeMatchesL4 (cur : Array CardType × Array CardSubtype × Array Supertype)
        (sc : L4Scope) : Bool :=
      match sc with
      | .effScope (.objects ids) => ids.contains o.id
      | .effScope (.creaturesControlledBy p) => g.controlledBy o p && cur.1.contains .creature
      | .effScope (.creaturesWithout kw) =>
        cur.1.contains .creature && kw.any (fun k => !prep.bc.keywords.contains k)
      | .effScope (.permanentsOfSubtype p s) =>
        g.controlledBy o p && (effectiveSubs cur.1 cur.2.1).contains s
      | .effScope (.chooseColorCommander _) => false
      | .staticScope src srcCtrl cond? flt =>
        let partyAt (p : PlayerId) : Nat := partyOf p (some (o.id, cur))
        let zoneOk := flt.zones.zones.isEmpty || flt.zones.zones.contains .battlefield
        let ownerOk :=
          match flt.zones.owner with
          | .any => true
          | .matching pf => matchPlayerFilterL4With g partyAt srcCtrl pf o.owner
          | .ofPlayer .you => o.owner == srcCtrl
          | _ => true
        let predOk :=
          if StaticAbility.isScopeEquippedCreature flt || StaticAbility.isScopeEnchantedCreature flt then
            src.isOnBattlefield && src.attachedTo == some o.id && cur.1.contains .creature
          else if StaticAbility.isScopeFortifiedLand flt then
            src.isOnBattlefield && src.attachedTo == some o.id && cur.1.contains .land
          else if StaticAbility.isScopeEnchantedPermanent flt then
            src.isOnBattlefield && src.attachedTo == some o.id
          else
            evalObjPredL4With g partyAt src srcCtrl o cur flt.pred
        zoneOk && ownerOk && predOk &&
          cond?.all (evalCondL4With g partyOf src srcCtrl o cur)
    let needTs := prep.pending.size >= 2
    let sorted : Array Layer4Entry :=
      if !needTs then
        prep.pending.map Prod.snd
      else
        let raw := prep.pending.map fun (src, e) =>
          let ts :=
            match src with
            | .base => (g.baseCardWithTs o).2
            | .attach att =>
              let targetId := if att.id == o.id then att.attachedTo.getD o.id else o.id
              maxTs (g.attachmentTimestamp att targetId) (g.baseCardWithTs att).2
            | .peer p => (g.baseCardWithTs p).2
            | .emblem emb => g.objectEntryTimestamp emb
            | .eff eid pos => g.effectTimestamp eid pos
          { e with ts := ts }
        raw.qsort fun a b =>
          if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
          else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
          else a.idx < b.idx
    let (cur, stripped) := evalLayer4Loop scopeMatchesL4 sorted.size sorted
      (prep.initTypes, prep.initSubs, prep.initSups) false
    { types := cur.1
      subtypes := effectiveSubs cur.1 cur.2.1
      supertypes := cur.2.2
      strippedRulesTextByBasicLandSet := stripped }

/-- Parameterized Layer 4 evaluation used both by `evalPartyRolesPass` (for peer Layer-4 party
snapshots) and by `evalLayer4Full`. -/
def evalLayer4FullWith (g : Game) (partyOf : PartySizeOracle) (o : GameObject)
    (ls? : Option LayerSummary := none) : Layer4Result :=
  if o.isLkiSnapshot then
    let bc := o.printed
    { types := bc.types, subtypes := bc.subtypes, supertypes := bc.supertypes }
  else if !o.isOnBattlefield then
    g.evalLayer4NonBattlefieldWithPeers o
  else
    g.evalLayer4FinishWith partyOf o (g.evalLayer4PrepareWith partyOf o ls?)

/-- Evaluate one board-wide Layer-4 pass collecting `(objectId, controller, partyRoleFlags)` for
every phased-in battlefield permanent using `partyOf` for any nested party-gated Layer-4 checks. -/
def evalPartyRolesPass (g : Game) (ls : LayerSummary) (partyOf : PartySizeOracle) :
    Array (ObjectId × PlayerId × (Bool × Bool × Bool × Bool)) :=
  g.battlefield.filterMap fun x =>
    match g.controllerOf x with
    | some p =>
      let r := g.evalLayer4FullWith partyOf x (some ls)
      let flags := partyRoleFlagsOf (r.types.contains .creature) r.subtypes.contains
      some (x.id, p, flags)
    | none => none

/-- Compute player `p`'s CR 700.8 party size (`0..4`) from a precomputed Layer-4 party-role table,
optionally substituting `cur` for `oid` (preserving CR 613.8 single-permanent dependency). -/
def partySizeFromRoleTable
    (tbl : Array (ObjectId × PlayerId × (Bool × Bool × Bool × Bool)))
    (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Nat :=
  let dp : UInt32 := tbl.foldl (fun dp (xid, ctrl, flags) =>
    if ctrl == p then
      let (c, rg, w, wz) :=
        match curObj? with
        | some (oid, cur) =>
          if xid == oid then partyRoleFlagsOf (cur.1.contains .creature) cur.2.1.contains
          else flags
        | none => flags
      if c || rg || w || wz then partyDpStep dp c rg w wz else dp
    else dp) 1
  partyDpMaxSize dp

/-- Per-permanent state tracked during CR 613.1d / 613.7 / 613.8 board-wide Layer-4 evaluation. -/
structure BoardL4Obj where
  obj : GameObject
  bc : CardDef
  ctrl? : Option PlayerId
  cur : Array CardType × Array CardSubtype × Array Supertype
  stripped : Bool
deriving Inhabited

/-- Single board-wide Layer-4 continuous effect entry (from a battlefield permanent, command-zone
emblem, or active `.layered sc (.types ...)` effect) with its CR 613.7 timestamp. -/
structure BoardL4Effect where
  idx : Nat
  ts : Nat × Nat
  srcId? : Option ObjectId := none
  onlyObjId? : Option ObjectId := none
  effMeta? : Option (EffectId × ObjectScope × EffectDuration) := none
  scope : L4Scope
  mod : TypeSetMod
deriving Inhabited

/-- Compute player `p`'s CR 700.8 party size (`0..4`) from a board-wide Layer-4 state, optionally
substituting `cur` for `oid`. -/
def partySizeOfBoard (state : Array BoardL4Obj) (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Nat :=
  let dp : UInt32 := state.foldl (fun dp entry =>
    if entry.ctrl? == some p then
      let (c, rg, w, wz) :=
        match curObj? with
        | some (oid, cur) =>
          if entry.obj.id == oid then partyRoleFlagsOf (cur.1.contains .creature) cur.2.1.contains
          else partyRoleFlagsOf (entry.cur.1.contains .creature) entry.cur.2.1.contains
        | none =>
          partyRoleFlagsOf (entry.cur.1.contains .creature) entry.cur.2.1.contains
      if c || rg || w || wz then partyDpStep dp c rg w wz else dp
    else dp) 1
  partyDpMaxSize dp

/-- Apply one board-wide Layer-4 effect `e` simultaneously across all matching permanents in `state`
(computing the match mask against `state` before mutating entries so order of permanents in `state`
cannot affect applicability). -/
def applyBoardL4Effect (matchesObj : Array BoardL4Obj → BoardL4Effect → BoardL4Obj → Bool)
    (state : Array BoardL4Obj) (e : BoardL4Effect) : Array BoardL4Obj :=
  state.map fun entry =>
    if matchesObj state e entry then
      let next := e.mod.apply entry.cur.1 entry.cur.2.1 entry.cur.2.2
      let stripped' := stepLayer4Stripped e.mod next entry.stripped
      { entry with cur := next, stripped := stripped' }
    else entry

/-- CR 613.7 / CR 613.8 board-wide Layer-4 dependency + timestamp loop: each remaining Layer-4
effect is applied at most once across all battlefield permanents simultaneously in dependency order
(falling back to CR 613.7 timestamp order for dependency loops), eliminating fixed-point parity
oscillation on self-negating party-gated Layer-4 statics. -/
def evalLayer4BoardLoop
    (matchesObj : Array BoardL4Obj → BoardL4Effect → BoardL4Obj → Bool) :
    Nat → Array BoardL4Effect → Array BoardL4Obj → Array BoardL4Obj
  | 0, _, state => state
  | fuel + 1, rem, state =>
    let applicable := rem.filter fun e => state.any (matchesObj state e)
    if hne : 0 < applicable.size then
      let matchVec (st : Array BoardL4Obj) (e : BoardL4Effect) : Array Bool :=
        st.map (matchesObj st e)
      let dependsOn (a b : BoardL4Effect) : Bool :=
        a.idx != b.idx &&
          matchVec state a != matchVec (applyBoardL4Effect matchesObj state b) a
      let chosen :=
        (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
      let nextState := applyBoardL4Effect matchesObj state chosen
      evalLayer4BoardLoop matchesObj fuel (rem.filter (fun e => e.idx != chosen.idx)) nextState
    else state

/-- True when any face-up battlefield permanent or active command-zone emblem carries a Layer-4
static ability whose condition or scope references CR 700.8 party predicates or metrics. -/
def hasAnyPartyL4Static (g : Game) (ls? : Option LayerSummary := none) : Bool :=
  let ls := ls?.getD g.layerSummary
  let hasCopy := ls.hasCopy
  let cardHasPartyL4 (bc : CardDef) : Bool :=
    !bc.staticAbilities.isEmpty &&
      bc.staticAbilities.any fun
        | .continuous cond? sc mod =>
          modAnyLeaf (fun
            | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType
            | .setChosenCreatureType | .setChosenBasicLandType | .loseAllLandTypes
            | .addAllBasicLandTypes | .addAllLandTypes
            | .copyLinkedCreatureStatsAndTypes _ => true
            | _ => false) mod &&
          (cond?.any condUsesParty || zoneOwnerUsesParty sc.zones.owner || objPredUsesParty sc.pred)
        | _ => false
  g.battlefield.any (fun src => !src.status.faceDown && cardHasPartyL4 (g.fastBaseCard hasCopy src)) ||
    (g.zoneObjects .command).any (fun src =>
      !src.printed.staticAbilities.isEmpty &&
        isCommandActiveCard src (if hasCopy then g.baseCard src else src.printed) &&
        cardHasPartyL4 src.printed)

/-- Board-wide CR 613.1d / 613.7 / 613.8 Layer-4 evaluation over all phased-in battlefield
permanents, used whenever any party-gated Layer-4 static ability is present so every Layer-4
effect applies at most once in dependency/timestamp order and `partySizeL4` agrees identically
with post-Layer-4 `Game.partySize`. -/
@[noinline] def evalLayer4Board (g : Game) (ls? : Option LayerSummary := none) :
    Array BoardL4Obj :=
  let pushDedup {α : Type} [BEq α] (acc elems : Array α) : Array α :=
    elems.foldl (fun a x => if a.contains x then a else a.push x) acc
  let ls := ls?.getD g.layerSummary
  let hasCopy := ls.hasCopy
  let bf := g.battlefield
  let cmds := g.zoneObjects .command
  let initState : Array BoardL4Obj := bf.map fun o =>
    let bc := g.fastBaseCard hasCopy o
    let oTcs := if ls.hasText then g.evalLayer3 o else #[]
    let initTypes0 :=
      if o.status.faceDown || bc.hasProtectionFromChosenCardType ||
          bc.staticAbilities.any (fun
            | .replacement _ (.asEntersChoose (.cardType allowed)) => !allowed.isEmpty
            | .replacement _ (.asEntersChoose (.cardTypeExcept _ _)) => true
            | .replacement _ (.asEntersChoose .sharedCraftCardType) => true
            | .replacement _ (.all rs) =>
              rs.any (fun | .asEntersChoose .sharedCraftCardType => true | _ => false)
            | .costModifier _ (.spells _ (.isKind .ofChosenCardType) ..) _ => true
            | _ => false) then bc.types
      else
        match o.status.chosenCardType with
        | some t => if bc.types.contains t then bc.types else bc.types.push t
        | none => bc.types
    let rawSubs := bc.subtypes
    let textSubs := if oTcs.isEmpty then rawSubs else rawSubs.map (TextChange.applySubtype oTcs)
    let mappedOwnL4 :=
      if o.status.faceDown || bc.staticAbilities.isEmpty then #[]
      else if oTcs.isEmpty then bc.staticAbilities
      else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
    let (initTypes1, initSubs0, initSups0) :=
      mappedOwnL4.foldl (fun (ts, subs, sups) ab =>
        match ab with
        | .characteristicDefining (.setTypes tm) => tm.apply ts subs sups
        | _ => (ts, subs, sups)) (initTypes0, textSubs, bc.supertypes)
    let initSups :=
      if g.isLegendaryRingBearer o && !initSups0.contains .legendary then
        initSups0.push .legendary
      else initSups0
    let (initTypes, initSubs1) :=
      if isBestowAura o then
        let ts' := initTypes1.filter (· != .creature)
        let ts'' := if ts'.contains .enchantment then ts' else ts'.push .enchantment
        let subs' := pushDedup (initSubs0.filter CardSubtype.isNoncreature) #[.aura]
        (ts'', subs')
      else (initTypes1, initSubs0)
    let hasAllCreatureTypesCda :=
      bc.hasSimpleKeyword .changeling ||
        mappedOwnL4.any (fun | .characteristicDefining .allCreatureTypes => true | _ => false)
    let hasAllNonbasicLandTypesCda :=
      !o.status.faceDown &&
        mappedOwnL4.any (fun | .characteristicDefining .allNonbasicLandTypes => true | _ => false)
    let initSubsA :=
      if hasAllCreatureTypesCda && (initTypes.contains .creature || initTypes.contains .kindred) then
        pushDedup initSubs1 CardSubtype.allCreatureSubtypes
      else initSubs1
    let initSubs :=
      if hasAllNonbasicLandTypesCda && initTypes.contains .land then
        pushDedup initSubsA CardSubtype.allNonbasicLandSubtypes
      else initSubsA
    { obj := o, bc := bc, ctrl? := g.controllerOf o
      cur := (initTypes, initSubs, initSups), stripped := false }
  let effects : Array BoardL4Effect := Id.run do
    let mut acc : Array BoardL4Effect := #[]
    let collectSource (accIn : Array BoardL4Effect) (src : GameObject)
        (isBf isEmb : Bool) : Array BoardL4Effect := Id.run do
      let mut out := accIn
      let srcBc := if isEmb then src.printed else g.fastBaseCard hasCopy src
      let srcId? : Option ObjectId := if isBf then some src.id else none
      if !isEmb && srcBc.hasSimpleKeyword (.mechanic .livingMetal) then
        let srcCtrl := (g.controllerOf src).getD src.owner
        out := out.push {
          idx := out.size, ts := (g.baseCardWithTs src).2
          srcId? := srcId?, onlyObjId? := some src.id
          scope := .staticScope src srcCtrl (some .isYourTurn) StaticAbility.scopeSelf
          mod := KeywordAbility.livingMetalTypeMod
        }
      if !isEmb && src.attachedTo.isSome && !src.status.faceDown &&
          srcBc.keywords.any (fun | .reconfigure _ => true | _ => false) then
        let srcCtrl := (g.controllerOf src).getD src.owner
        let targetId := src.attachedTo.getD src.id
        out := out.push {
          idx := out.size
          ts := maxTs (g.attachmentTimestamp src targetId) (g.baseCardWithTs src).2
          srcId? := srcId?, onlyObjId? := some src.id
          scope := .staticScope src srcCtrl none StaticAbility.scopeSelf
          mod := { mode := .add, removeTypes := #[.creature], removeAllCreatureTypes := true }
        }
      if !srcBc.staticAbilities.isEmpty then
        let hasL4Mod := srcBc.staticAbilities.any fun
          | .continuous _ _ mod =>
            modAnyLeaf (fun | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType | .setChosenCreatureType | .setChosenBasicLandType | .loseAllLandTypes | .addAllBasicLandTypes | .addAllLandTypes | .copyLinkedCreatureStatsAndTypes _ => true | _ => false) mod
          | _ => false
        if hasL4Mod then
          let srcTcs := if isEmb || !ls.hasText then #[] else g.evalLayer3 src
          let srcCtrl := (g.controllerOf src).getD src.owner
          let baseTs := if isEmb then g.objectEntryTimestamp src else (g.baseCardWithTs src).2
          for ab0 in srcBc.staticAbilities do
            let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
            match ab with
            | .continuous cond? sc mod =>
              let targetAndTs? : Option (Option ObjectId × (Nat × Nat)) :=
                if StaticAbility.isScopeSelf sc then
                  if isBf then some (some src.id, baseTs) else none
                else if StaticAbility.isAttachedHostScope sc then
                  if isBf then
                    src.attachedTo.map fun tid =>
                      (some tid, maxTs (g.attachmentTimestamp src tid) baseTs)
                  else none
                else if sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield then
                  some (none, baseTs)
                else none
              if let some (onlyId?, ts) := targetAndTs? then
                for m in mod.flatten do
                  let tm? : Option TypeSetMod :=
                    match m with
                    | .modifyTypes tm => some tm
                    | .addAllCreatureTypes =>
                      some { mode := .addDedup, subtypes := CardSubtype.allCreatureSubtypes }
                    | .addChosenCreatureType =>
                      src.status.chosenCreatureType.map fun sub =>
                        { mode := .addDedup, subtypes := #[sub] }
                    | .setChosenCreatureType =>
                      src.status.chosenCreatureType.map fun sub =>
                        { mode := .addDedup, subtypes := #[sub], removeAllCreatureTypes := true }
                    | .setChosenBasicLandType =>
                      src.status.chosenBasicLandType.map fun sub =>
                        { mode := .set, subtypes := #[sub] }
                    | .loseAllLandTypes =>
                      some { mode := .add, removeAllLandTypes := true }
                    | .addAllBasicLandTypes =>
                      some { mode := .addDedup, subtypes := CardSubtype.basicLandSubtypes }
                    | .addAllLandTypes =>
                      some { mode := .addDedup, subtypes := CardSubtype.allLandSubtypes }
                    | .copyLinkedCreatureStatsAndTypes keepSubs =>
                      let lastEx? : Option GameObject :=
                        (src.leaveTriggerExile ++ src.linkedExile).findSomeRev? fun eid =>
                          match g.findObject? eid with
                          | some eo =>
                            if eo.zone == .exile &&
                                (g.evalLayer4NonBattlefield eo).types.contains .creature then
                              some eo
                            else none
                          | none => none
                      lastEx?.map fun exCard =>
                        let exCreatureSubs :=
                          ((g.evalLayer4NonBattlefieldWithPeers exCard).subtypes).filter (·.kind == .creature)
                        let merged := keepSubs.foldl (fun a s => if a.contains s then a else a.push s) exCreatureSubs
                        { mode := .addDedup, subtypes := merged, removeAllCreatureTypes := true }
                    | _ => none
                  if let some tm := tm? then
                    out := out.push {
                      idx := out.size, ts := ts
                      srcId? := srcId?, onlyObjId? := onlyId?
                      scope := .staticScope src srcCtrl cond? sc
                      mod := tm
                    }
            | _ => pure ()
      return out
    for src in bf do
      if !src.status.faceDown then
        acc := collectSource acc src true false
    for src in cmds do
      if !src.printed.staticAbilities.isEmpty &&
          isCommandActiveCard src (if hasCopy then g.baseCard src else src.printed) then
        acc := collectSource acc src false true
    if ls.hasType then
      for h : pos in [0:g.activeEffects.size] do
        let (eid, s) := g.activeEffects[pos]'h.upper
        match s with
        | .layered sc (.types mode ts subs sups remTs remSubs remSups remAllCr remAllLand) d =>
          if g.durationActive d then
            acc := acc.push {
              idx := acc.size, ts := g.effectTimestamp eid pos
              effMeta? := some (eid, sc, d)
              scope := .effScope sc
              mod := {
                mode := mode, types := ts, subtypes := subs, supertypes := sups
                removeTypes := remTs, removeSubtypes := remSubs, removeSupertypes := remSups
                removeAllCreatureTypes := remAllCr, removeAllLandTypes := remAllLand
              }
            }
        | _ => pure ()
    return acc
  if effects.isEmpty then initState
  else
    let sorted := effects.qsort fun a b =>
      if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
      else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
      else a.idx < b.idx
    let effectiveSubs (ts : Array CardType) (subs : Array CardSubtype) : Array CardSubtype :=
      if ts.contains .creature || ts.contains .kindred then subs
      else subs.filter CardSubtype.isNoncreature
    let matchesObj (st : Array BoardL4Obj) (e : BoardL4Effect) (entry : BoardL4Obj) : Bool :=
      let targetOk := e.onlyObjId?.all (· == entry.obj.id)
      let srcAlive := e.srcId?.all fun sid => !st.any (fun s => s.obj.id == sid && s.stripped)
      let phasingOk := e.effMeta?.all fun (eid, sc, d) => g.effectPhasingAllows entry.obj eid sc d
      if !targetOk || !srcAlive || !phasingOk then false
      else
        match e.scope with
        | .effScope (.objects ids) => ids.contains entry.obj.id
        | .effScope (.creaturesControlledBy p) => g.controlledBy entry.obj p && entry.cur.1.contains .creature
        | .effScope (.creaturesWithout kw) =>
          entry.cur.1.contains .creature && kw.any (fun k => !entry.bc.keywords.contains k)
        | .effScope (.permanentsOfSubtype p s) =>
          g.controlledBy entry.obj p && (effectiveSubs entry.cur.1 entry.cur.2.1).contains s
        | .effScope (.chooseColorCommander _) => false
        | .staticScope src srcCtrl cond? flt =>
          let partyAt (p : PlayerId) : Nat := partySizeOfBoard st p none
          let partyOf : PartySizeOracle := fun p cur? => partySizeOfBoard st p cur?
          let zoneOk := flt.zones.zones.isEmpty || flt.zones.zones.contains .battlefield
          let ownerOk :=
            match flt.zones.owner with
            | .any => true
            | .matching pf => matchPlayerFilterL4With g partyAt srcCtrl pf entry.obj.owner
            | .ofPlayer .you => entry.obj.owner == srcCtrl
            | _ => true
          let predOk :=
            if StaticAbility.isScopeEquippedCreature flt || StaticAbility.isScopeEnchantedCreature flt then
              src.isOnBattlefield && src.attachedTo == some entry.obj.id && entry.cur.1.contains .creature
            else if StaticAbility.isScopeFortifiedLand flt then
              src.isOnBattlefield && src.attachedTo == some entry.obj.id && entry.cur.1.contains .land
            else if StaticAbility.isScopeEnchantedPermanent flt then
              src.isOnBattlefield && src.attachedTo == some entry.obj.id
            else
              evalObjPredL4With g partyAt src srcCtrl entry.obj entry.cur flt.pred
          zoneOk && ownerOk && predOk &&
            cond?.all (evalCondL4With g partyOf src srcCtrl entry.obj entry.cur)
    evalLayer4BoardLoop matchesObj sorted.size sorted initState

/-- Layer-4 party size (`0..4`, CR 700.8a–b) for `matchPlayerFilterL4` / `evalCondL4Atom`,
using `evalLayer4Board` (CR 613.7/613.8 sequential board-wide Layer 4) whenever any party-gated
Layer-4 static exists, and a single non-party peer Layer-4 pass otherwise, so `partySizeL4` agrees
identically with post-Layer-4 `Game.partySize`. -/
def partySizeL4 (g : Game) (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Nat :=
  let ls := g.layerSummary
  if g.hasAnyPartyL4Static (some ls) then
    partySizeOfBoard (g.evalLayer4Board (some ls)) p curObj?
  else
    let tbl := g.evalPartyRolesPass ls (fun q cur? => g.partySizeBase q cur?)
    partySizeFromRoleTable tbl p curObj?

def matchPlayerFilterL4 (g : Game) (srcCtrl : PlayerId) (pf : PlayerFilter)
    (cand : PlayerId) : Bool :=
  g.matchPlayerFilterL4With (fun p => g.partySizeL4 p none) srcCtrl pf cand

def evalObjPredL4 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (pred : ObjectPred) : Bool :=
  g.evalObjPredL4With (fun p => g.partySizeL4 p none) src srcCtrl cand candL4 pred

def evalCondL4Atom (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype)
    (cond : Condition) : Bool :=
  g.evalCondL4AtomWith (fun p cur? => g.partySizeL4 p cur?) src srcCtrl o cur cond

def evalCondL4 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype)
    (cond : Condition) : Bool :=
  g.evalCondL4With (fun p cur? => g.partySizeL4 p cur?) src srcCtrl o cur cond

/-- Collect Layer 4 initial types/subtypes/supertypes and pending continuous entries for
battlefield permanent `o`. -/
@[noinline] def evalLayer4Prepare (g : Game) (o : GameObject)
    (ls? : Option LayerSummary := none) : Layer4Prepared :=
  g.evalLayer4PrepareWith (fun p cur? => g.partySizeL4 p cur?) o ls?

/-- Apply prepared Layer 4 entries in CR 613.7 timestamp and CR 613.8 dependency order.
When any party-gated Layer-4 static ability is active on the battlefield/command zone, delegates
to `evalLayer4Board` so all Layer-4 effects apply once board-wide in CR 613.8 dependency order. -/
def evalLayer4Finish (g : Game) (o : GameObject) (prep : Layer4Prepared) : Layer4Result :=
  if prep.pending.isEmpty then
    { types := prep.initTypes
      subtypes :=
        if prep.initTypes.contains .creature || prep.initTypes.contains .kindred then prep.initSubs
        else prep.initSubs.filter CardSubtype.isNoncreature
      supertypes := prep.initSups }
  else if g.hasAnyPartyL4Static none then
    let board := g.evalLayer4Board none
    match board.find? (fun e => e.obj.id == o.id) with
    | some e =>
      { types := e.cur.1
        subtypes :=
          if e.cur.1.contains .creature || e.cur.1.contains .kindred then e.cur.2.1
          else e.cur.2.1.filter CardSubtype.isNoncreature
        supertypes := e.cur.2.2
        strippedRulesTextByBasicLandSet := e.stripped }
    | none =>
      g.evalLayer4FinishWith (fun p cur? => partySizeOfBoard board p cur?) o prep
  else if pendingUsesParty prep.pending then
    let ls := g.layerSummary
    let tbl := g.evalPartyRolesPass ls (fun p cur? => g.partySizeBase p cur?)
    g.evalLayer4FinishWith (fun p cur? => partySizeFromRoleTable tbl p cur?) o prep
  else
    g.evalLayer4FinishWith (fun p cur? => g.partySizeBase p cur?) o prep

/-- Unified Layer 4 evaluation of `(types, subtypes, supertypes)` plus CR 305.7
basic-land-type stripping on `o` in CR 613.7 timestamp order with CR 613.8
dependency ordering, applying changeling first per CR 613.3 / 702.73a and
enforcing CR 205.3d subtype correlation. -/
def evalLayer4Full (g : Game) (o : GameObject) (ls? : Option LayerSummary := none) : Layer4Result :=
  if o.isLkiSnapshot then
    let bc := o.printed
    { types := bc.types, subtypes := bc.subtypes, supertypes := bc.supertypes }
  else if !o.isOnBattlefield then
    g.evalLayer4NonBattlefieldWithPeers o
  else
    g.evalLayer4Finish o (g.evalLayer4Prepare o ls?)

/-- Unified Layer 4 evaluation of `(types, subtypes, supertypes)` on `o` in
CR 613.7 timestamp order with CR 613.8 dependency ordering, applying changeling
first per CR 613.3 / 702.73a and enforcing CR 205.3d subtype correlation. -/
def evalLayer4 (g : Game) (o : GameObject) : Array CardType × Array CardSubtype × Array Supertype :=
  let r := g.evalLayer4Full o
  (r.types, r.subtypes, r.supertypes)

/-- Fast pre-check for `types`/`supertypes`/`hasSubtype`: true when any self,
attached Aura (including conditional), peer battlefield permanent, or command-zone
emblem carries a Layer 4 static ability matching `modPred`. -/
def hasAnyL4StaticMatching (g : Game) (o : GameObject)
    (modPred : ContinuousModification → Bool) (hasCopy : Bool := g.layerSummary.hasCopy) : Bool :=
  let srcMatches (src : GameObject) : Bool :=
    !src.status.faceDown &&
      let bc := g.fastBaseCard hasCopy src
      (src.id == o.id && bc.hasSimpleKeyword (.mechanic .livingMetal) &&
        modPred (.modifyTypes KeywordAbility.livingMetalTypeMod)) ||
      (!bc.staticAbilities.isEmpty &&
        bc.staticAbilities.any fun
          | .characteristicDefining (.setTypes tm) =>
            src.id == o.id && modPred (.modifyTypes tm)
          | .characteristicDefining .allCreatureTypes =>
            src.id == o.id && modPred .addAllCreatureTypes
          | .continuous _ sc mod =>
            modPred mod &&
              (if StaticAbility.isScopeSelf sc then src.id == o.id
               else if StaticAbility.isAttachedHostScope sc then src.attachedTo == some o.id
               else sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield)
          | _ => false)
  Id.run do
    let bf := g.battlefield
    let mut seenO := false
    for src in bf do
      if src.id == o.id then seenO := true
      if srcMatches src then return true
    if !seenO && srcMatches o then return true
    let cmds := g.zoneObjects .command
    for src in cmds do
      if !src.printed.staticAbilities.isEmpty &&
          isCommandActiveCard src (if hasCopy then g.baseCard src else src.printed) &&
          src.printed.staticAbilities.any (fun
            | .continuous _ sc mod =>
              modPred mod && (sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield)
            | _ => false) then
        return true
    return false

/-- Evaluated card types of `o` after Layer 4 type-changing effects (CR 613.1d / 604.3). -/
def types (g : Game) (o : GameObject) : Array CardType :=
  if o.isLkiSnapshot then o.printed.types
  else if isBestowAura o then (g.evalLayer4Full o).types
  else if !o.isOnBattlefield then
    let bc := g.baseCard o
    let hasTypeCda :=
      !isFaceDownMasked o && !isFaceDownExiled o &&
        bc.staticAbilities.any fun
          | .characteristicDefining (.setTypes tm) => !tm.types.isEmpty || !tm.removeTypes.isEmpty
          | .continuous (some (.not (.exists (.inZones z (.sameAs .this))))) sc mod =>
            z == .battlefield && sc.pred == .sameAs .this && sc.zones.zones.contains o.zone.kind &&
              mod.flatten.any (fun | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty | _ => false)
          | _ => false
    if hasTypeCda || !(g.nonBfPeerAddedNonCreatureTypes o bc.types).isEmpty then
      (g.evalLayer4 o).1
    else bc.types
  else
    let ls := g.layerSummary
    if g.isReconfiguredAttached o ls.hasCopy then (g.evalLayer4Full o (some ls)).types
    else
    let hasTypesEff := ls.hasType && g.activeEffects.any fun (_, s) =>
      match s with
      | .layered sc (.types ..) d =>
        (match sc with | .objects ids => ids.contains o.id | _ => true) && g.durationActive d
      | _ => false
    if hasTypesEff then (g.evalLayer4Full o (some ls)).types
    else
      let modChangesTypes (mod : ContinuousModification) : Bool :=
        modAnyLeaf (fun
          | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty
          | _ => false) mod
      if !g.hasAnyL4StaticMatching o modChangesTypes ls.hasCopy then
        let bc := g.fastBaseCard ls.hasCopy o
        if o.status.faceDown || bc.hasProtectionFromChosenCardType ||
            bc.staticAbilities.any (fun
              | .replacement _ (.asEntersChoose (.cardType allowed)) => !allowed.isEmpty
              | .replacement _ (.asEntersChoose (.cardTypeExcept _ _)) => true
              | .replacement _ (.asEntersChoose .sharedCraftCardType) => true
              | .replacement _ (.all rs) =>
                rs.any (fun | .asEntersChoose .sharedCraftCardType => true | _ => false)
              | .costModifier _ (.spells _ (.isKind .ofChosenCardType) ..) _ => true
              | _ => false) then bc.types
        else
          match o.status.chosenCardType with
          | some t => if bc.types.contains t then bc.types else bc.types.push t
          | none => bc.types
      else
        (g.evalLayer4Full o (some ls)).types

def hasType (g : Game) (o : GameObject) (t : CardType) : Bool :=
  (g.types o).contains t

def isCreature (g : Game) (o : GameObject) : Bool :=
  g.hasType o .creature

def isArtifact (g : Game) (o : GameObject) : Bool :=
  g.hasType o .artifact

def isLand (g : Game) (o : GameObject) : Bool :=
  g.hasType o .land

def isEnchantment (g : Game) (o : GameObject) : Bool :=
  g.hasType o .enchantment

def isPlaneswalker (g : Game) (o : GameObject) : Bool :=
  g.hasType o .planeswalker

def isBattle (g : Game) (o : GameObject) : Bool :=
  g.hasType o .battle

def isInstant (g : Game) (o : GameObject) : Bool :=
  g.hasType o .instant

def isSorcery (g : Game) (o : GameObject) : Bool :=
  g.hasType o .sorcery

def isInstantOrSorcery (g : Game) (o : GameObject) : Bool :=
  g.isInstant o || g.isSorcery o

def isPermanentCard (g : Game) (o : GameObject) : Bool :=
  (g.types o).any CardType.isPermanentType

/-- Evaluated supertypes of `o` after Layer 4 type-changing effects (CR 613.1d / 604.3). -/
def supertypes (g : Game) (o : GameObject) : Array Supertype :=
  if o.isLkiSnapshot then o.printed.supertypes
  else if !o.isOnBattlefield then
    let bc := g.baseCard o
    let hasSupCda :=
      !isFaceDownMasked o &&
        bc.staticAbilities.any fun
          | .characteristicDefining (.setTypes tm) => !tm.supertypes.isEmpty || !tm.removeSupertypes.isEmpty
          | _ => false
    if hasSupCda || !(g.nonBfPeerAddedSupertypes o bc.types).isEmpty then
      (g.evalLayer4 o).2.2
    else bc.supertypes
  else
    let ls := g.layerSummary
    let hasTypesEff := ls.hasType && g.activeEffects.any fun (_, s) =>
      match s with
      | .layered sc (.types ..) d =>
        (match sc with | .objects ids => ids.contains o.id | _ => true) && g.durationActive d
      | _ => false
    if hasTypesEff then (g.evalLayer4Full o (some ls)).supertypes
    else
      let modChangesSups (mod : ContinuousModification) : Bool :=
        modAnyLeaf (fun
          | .modifyTypes tm => !tm.supertypes.isEmpty || !tm.removeSupertypes.isEmpty
          | _ => false) mod
      if !g.hasAnyL4StaticMatching o modChangesSups ls.hasCopy then
        let baseSups := (g.fastBaseCard ls.hasCopy o).supertypes
        if g.isLegendaryRingBearer o && !baseSups.contains .legendary then
          baseSups.push .legendary
        else baseSups
      else (g.evalLayer4Full o (some ls)).supertypes

def hasSupertype (g : Game) (o : GameObject) (st : Supertype) : Bool :=
  (g.supertypes o).contains st

def isLegendary (g : Game) (o : GameObject) : Bool :=
  g.hasSupertype o .legendary

@[inline] def treatedAsLegendary (g : Game) (o : GameObject) : Bool :=
  g.isLegendary o

/-- Evaluated subtypes of `o` after Layer 4 type-changing effects (CR 613.1d). -/
def subtypes (g : Game) (o : GameObject) : Array CardSubtype :=
  (g.evalLayer4 o).2.1

@[inline] def currentSubtypes (g : Game) (o : GameObject) : Array CardSubtype :=
  g.subtypes o

/-- Whether `o` currently has subtype `s` after Layer 4 (CR 205.3d / 604.3 / 613.1d / 702.73a). -/
def hasSubtype (g : Game) (o : GameObject) (s : CardSubtype) : Bool :=
  if o.isLkiSnapshot then (g.subtypes o).contains s
  else if isBestowAura o then (g.evalLayer4Full o).subtypes.contains s
  else
    let ls := g.layerSummary
    let bc := g.fastBaseCard ls.hasCopy o
    if !o.isOnBattlefield then
      let hasSubCda :=
        !isFaceDownMasked o &&
          bc.staticAbilities.any fun
            | .characteristicDefining .allCreatureTypes => true
            | .characteristicDefining .allNonbasicLandTypes => true
            | .characteristicDefining (.setTypes tm) =>
              !tm.subtypes.isEmpty || tm.types.contains .land || tm.types.contains .creature
            | .continuous (some (.not (.exists (.inZones z (.sameAs .this))))) sc mod =>
              z == .battlefield && sc.pred == .sameAs .this && sc.zones.zones.contains o.zone.kind &&
                mod.flatten.any (fun | .modifyTypes tm => !tm.subtypes.isEmpty | _ => false)
            | _ => false
      if bc.subtypes.isEmpty && !bc.hasSimpleKeyword .changeling && !hasSubCda &&
          !g.hasActiveStackSubtypeAddEffect o ls &&
          !(bc.types.contains .creature && !(g.nonBfPeerCreatureSubtypeEntries o).isEmpty) &&
          !(bc.types.contains .land && !(g.nonBfPeerAddedLandSubtypes o).isEmpty) then false
      else (g.subtypes o).contains s
    else
      let modChangesSubs (mod : ContinuousModification) : Bool :=
        modAnyLeaf (fun
          | .addAllCreatureTypes | .addChosenCreatureType | .setChosenCreatureType
          | .setChosenBasicLandType | .loseAllLandTypes
          | .addAllBasicLandTypes | .addAllLandTypes
          | .copyLinkedCreatureStatsAndTypes _ => true
          | .modifyTypes tm =>
            !tm.subtypes.isEmpty || !tm.removeSubtypes.isEmpty ||
              tm.removeAllCreatureTypes || tm.removeAllLandTypes ||
              !tm.removeTypes.isEmpty || tm.mode == .set
          | _ => false) mod
      let hasTypesEff := ls.hasType && g.activeEffects.any fun (_, sp) =>
        match sp with
        | .layered sc (.types ..) d =>
          (match sc with | .objects ids => ids.contains o.id | _ => true) && g.durationActive d
        | _ => false
      let hasSubCda := bc.staticAbilities.any fun
        | .characteristicDefining .allCreatureTypes => true
        | .characteristicDefining .allNonbasicLandTypes => true
        | .characteristicDefining (.setTypes tm) =>
          !tm.subtypes.isEmpty || tm.types.contains .land || tm.types.contains .creature
        | _ => false
      if !g.isReconfiguredAttached o ls.hasCopy &&
          bc.subtypes.isEmpty && !bc.hasSimpleKeyword .changeling &&
          !hasSubCda && !hasTypesEff &&
          !g.hasAnyL4StaticMatching o modChangesSubs ls.hasCopy then
        false
      else if !o.status.faceDown && !ls.hasText && !g.isReconfiguredAttached o ls.hasCopy &&
          !bc.hasSimpleKeyword .changeling &&
          (s.isNoncreature || bc.types.contains .creature || bc.types.contains .kindred) &&
          !hasSubCda && !hasTypesEff &&
          !g.hasAnyL4StaticMatching o modChangesSubs ls.hasCopy then
        bc.subtypes.contains s
      else
        (g.evalLayer4Full o (some ls)).subtypes.contains s

/-- Party-role flags `(isCleric, isRogue, isWarrior, isWizard)` of a live battlefield permanent `o`
after full Layer-4 evaluation (CR 700.8). Off-battlefield, phased-out, and non-creature objects
return all `false`. -/
def permanentPartyRoles (g : Game) (o : GameObject) : Bool × Bool × Bool × Bool :=
  if !o.isOnBattlefield then (false, false, false, false)
  else partyRoleFlagsOf (g.isCreature o) (g.hasSubtype o)

/-- Exact number of creatures in player `p`'s party (0–4, CR 700.8a–b), computed automatically via
16-state bitmask DP over phased-in battlefield creatures controlled by `p`. -/
def partySize (g : Game) (p : PlayerId) : Nat :=
  let dp : UInt32 := g.battlefield.foldl (fun dp o =>
    if g.controllerOf o == some p then
      let (c, rg, w, wz) := g.permanentPartyRoles o
      if c || rg || w || wz then partyDpStep dp c rg w wz else dp
    else dp) 1
  partyDpMaxSize dp

/-- Whether player `p` has a full party (four distinct creatures filling Cleric, Rogue, Warrior,
and Wizard; CR 700.8c). -/
def hasFullParty (g : Game) (p : PlayerId) : Bool :=
  g.partySize p == 4

/-- Whether permanent `o` can fill at least one CR 700.8 party role for `p` (is a phased-in
battlefield creature controlled by `p` with at least one of Cleric, Rogue, Warrior, or Wizard). -/
def isPartyEligibleCreature (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.controllerOf o == some p &&
    let (c, rg, w, wz) := g.permanentPartyRoles o
    c || rg || w || wz

/-- All phased-in battlefield creatures controlled by `p` that have at least one party subtype
(CR 700.8d). -/
def partyEligibleCreatureIds (g : Game) (p : PlayerId) : Array ObjectId :=
  (g.permanentsOf p).filterMap fun o =>
    if g.isPartyEligibleCreature p o then some o.id else none

/-- CR 700.8d: Whether `ids` is a valid party chosen by `p` from among creatures they control
(distinct phased-in battlefield creatures controlled by `p` admitting an injective assignment
into `{Cleric, Rogue, Warrior, Wizard}`). -/
def isValidPartySelection (g : Game) (p : PlayerId) (ids : Array ObjectId) : Bool :=
  if ids.size > 4 then false
  else
    let rec hasDup (i : Nat) : Bool :=
      if hi : i < ids.size then
        let x := ids[i]
        let rec check (j : Nat) : Bool :=
          if hj : j < ids.size then
            if ids[j] == x then true else check (j + 1)
          else false
        termination_by ids.size - j
        if check (i + 1) then true else hasDup (i + 1)
      else false
    termination_by ids.size - i
    if hasDup 0 then false
    else
      let roles? : Option (Array (Bool × Bool × Bool × Bool)) :=
        ids.foldl (fun acc? oid =>
          acc?.bind fun acc =>
            match g.findObject? oid with
            | some o =>
              if o.isOnBattlefield && g.controllerOf o == some p && g.isCreature o then
                let r := g.permanentPartyRoles o
                if r.1 || r.2.1 || r.2.2.1 || r.2.2.2 then some (acc.push r) else none
              else none
            | none => none) (some #[])
      match roles? with
      | some roles => rolesFormValidParty roles
      | none => false

/-- CR 700.8d default/heuristic choice: greedy transversal-matroid basis selection over
`candidates`, guaranteed to return a valid party selection of maximum possible size. -/
def defaultPartySelection (g : Game) (p : PlayerId) (candidates : Array ObjectId) : Array ObjectId :=
  let (kept, _) := candidates.foldl (fun (acc : Array ObjectId × UInt32) oid =>
    let (kept, dp) := acc
    if kept.size ≥ 4 || kept.contains oid then acc
    else
      match g.findObject? oid with
      | some o =>
        if o.isOnBattlefield && g.controllerOf o == some p && g.isCreature o then
          let (c, rg, w, wz) := g.permanentPartyRoles o
          if c || rg || w || wz then
            let nextDp := partyDpStep dp c rg w wz
            if partyDpMaxSize nextDp > kept.size then
              (kept.push oid, nextDp)
            else acc
          else acc
        else acc
      | none => acc) (#[], 1)
  kept

def cantAttackJace (g : Game) (attacker : PlayerId) (pw : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q (.cantAttackJaces jaceCtrl) d =>
      q == attacker && g.durationActive d && g.controlledBy pw jaceCtrl && g.hasSubtype pw .jace
    | _ => false

def isAura (g : Game) (o : GameObject) : Bool :=
  g.isEnchantment o && g.hasSubtype o .aura

def isEquipment (g : Game) (o : GameObject) : Bool :=
  g.isArtifact o && g.hasSubtype o .equipment

/-- True when `o` is a Fortification artifact after Layer 4 (CR 301.6 / 613.1d). -/
def isFortification (g : Game) (o : GameObject) : Bool :=
  g.isArtifact o && g.hasSubtype o .fortification

def isBasicLand (g : Game) (o : GameObject) : Bool :=
  g.hasSupertype o .basic && g.isLand o

/-- True when `p` controls a basic land after Layer 4 (CR 205.4c / 305.8 / 613.1d). -/
def controlsBasicLand (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (g.isBasicLand ·)

def evalLayer4LoopTracked
    (scopeMatchesL4 : (Array CardType × Array CardSubtype × Array Supertype) → L4Scope → Bool) :
    Nat → Array Layer4Entry → (Array CardType × Array CardSubtype × Array Supertype) →
    Array (ObjectId × StaticAbility) → Array (ObjectId × StaticAbility)
  | 0, _, _, applied => applied
  | fuel + 1, rem, cur, applied =>
    let applicable := rem.filter (fun e => scopeMatchesL4 cur e.scope)
    if hne : 0 < applicable.size then
      let applyStep (c : Array CardType × Array CardSubtype × Array Supertype)
          (e : Layer4Entry) : Array CardType × Array CardSubtype × Array Supertype :=
        e.mod.apply c.1 c.2.1 c.2.2
      let dependsOn (a b : Layer4Entry) : Bool :=
        a.idx != b.idx &&
          scopeMatchesL4 cur a.scope != scopeMatchesL4 (applyStep cur b) a.scope
      let chosen :=
        (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
      let next := applyStep cur chosen
      let applied' :=
        match chosen.staticSrc? with
        | some pair => if applied.contains pair then applied else applied.push pair
        | none => applied
      evalLayer4LoopTracked scopeMatchesL4 fuel (rem.filter (fun e => e.idx != chosen.idx)) next applied'
    else applied

/-- CR 613.6: Peer battlefield / emblem Layer-4 static abilities whose Layer-4 type-changing
entry applied to battlefield permanent `o` (so their Layer-6 and Layer-7 components continue
to apply to `o` even after `o`'s types changed in Layer 4, e.g. *Spark Rupture*). -/
def evalLayer4AppliedPeerStatics (g : Game) (o : GameObject)
    (ls? : Option LayerSummary := none) : Array (ObjectId × StaticAbility) :=
  if o.isLkiSnapshot || !o.isOnBattlefield then #[]
  else
    let partyOf : PartySizeOracle := fun p cur? => g.partySizeL4 p cur?
    let prep := g.evalLayer4PrepareWith partyOf o ls?
    if prep.pending.isEmpty || !prep.pending.any (fun (_, e) => e.staticSrc?.isSome) then #[]
    else
      let effectiveSubs (ts : Array CardType) (subs : Array CardSubtype) : Array CardSubtype :=
        if ts.contains .creature || ts.contains .kindred then subs
        else subs.filter CardSubtype.isNoncreature
      let scopeMatchesL4 (cur : Array CardType × Array CardSubtype × Array Supertype)
          (sc : L4Scope) : Bool :=
        match sc with
        | .effScope (.objects ids) => ids.contains o.id
        | .effScope (.creaturesControlledBy p) => g.controlledBy o p && cur.1.contains .creature
        | .effScope (.creaturesWithout kw) =>
          cur.1.contains .creature && kw.any (fun k => !prep.bc.keywords.contains k)
        | .effScope (.permanentsOfSubtype p s) =>
          g.controlledBy o p && (effectiveSubs cur.1 cur.2.1).contains s
        | .effScope (.chooseColorCommander _) => false
        | .staticScope src srcCtrl cond? flt =>
          let partyAt (p : PlayerId) : Nat := partyOf p (some (o.id, cur))
          let zoneOk := flt.zones.zones.isEmpty || flt.zones.zones.contains .battlefield
          let ownerOk :=
            match flt.zones.owner with
            | .any => true
            | .matching pf => matchPlayerFilterL4With g partyAt srcCtrl pf o.owner
            | .ofPlayer .you => o.owner == srcCtrl
            | _ => true
          let predOk :=
            if StaticAbility.isScopeEquippedCreature flt || StaticAbility.isScopeEnchantedCreature flt then
              src.isOnBattlefield && src.attachedTo == some o.id && cur.1.contains .creature
            else if StaticAbility.isScopeFortifiedLand flt then
              src.isOnBattlefield && src.attachedTo == some o.id && cur.1.contains .land
            else if StaticAbility.isScopeEnchantedPermanent flt then
              src.isOnBattlefield && src.attachedTo == some o.id
            else
              evalObjPredL4With g partyAt src srcCtrl o cur flt.pred
          zoneOk && ownerOk && predOk &&
            cond?.all (evalCondL4With g partyOf src srcCtrl o cur)
      let needTs := prep.pending.size >= 2
      let sorted : Array Layer4Entry :=
        if !needTs then
          prep.pending.map Prod.snd
        else
          let raw := prep.pending.map fun (src, e) =>
            let ts :=
              match src with
              | .base => (g.baseCardWithTs o).2
              | .attach att =>
                let targetId := if att.id == o.id then att.attachedTo.getD o.id else o.id
                maxTs (g.attachmentTimestamp att targetId) (g.baseCardWithTs att).2
              | .peer p => (g.baseCardWithTs p).2
              | .emblem emb => g.objectEntryTimestamp emb
              | .eff eid pos => g.effectTimestamp eid pos
            { e with ts := ts }
          raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
      evalLayer4LoopTracked scopeMatchesL4 sorted.size sorted
        (prep.initTypes, prep.initSubs, prep.initSups) #[]

/-- Evaluated type line of `o` after Layer 4 type-changing effects (CR 205.1a / 613.1d). -/
def typeLine (g : Game) (o : GameObject) : String :=
  let l4 := g.evalLayer4Full o
  formatTypeLine l4.supertypes l4.types l4.subtypes

/-- Creatures `p` currently controls (evaluated after Layer 4, CR 613.1d). -/
def creaturesControlledBy (g : Game) (p : PlayerId) : Array GameObject :=
  (g.permanentsOf p).filter (g.isCreature ·)

/-- Cards of `subtype` in `p`'s graveyard (evaluated via Layer 4, CR 113.6 / 702.73a). -/
def graveyardCardsOfSubtype (g : Game) (p : PlayerId) (subtype : CardSubtype) :
    Array GameObject :=
  match g.findPlayer? p with
  | none => #[]
  | some pl =>
  pl.graveyard.filterMap (fun id =>
    match g.findObject? id with
    | some card => if isDiscardableCard card && g.hasSubtype card subtype then some card else none
    | none => none)

/-- Equipment attached to `o` after Layer 4 (CR 301.5 / 613.1d). -/
def attachedEquipmentCount (g : Game) (o : GameObject) : Nat :=
  g.battlefield.filter (fun eq =>
    g.isEquipment eq && eq.attachedTo == some o.id) |>.size

/-- Fortifications attached to `o` after Layer 4 (CR 301.6 / 613.1d). -/
def attachedFortificationCount (g : Game) (o : GameObject) : Nat :=
  g.battlefield.filter (fun fort =>
    g.isFortification fort && fort.attachedTo == some o.id) |>.size

-- Layer 5: Base color + CR 604.3 color CDA evaluation (CR 202.2 / 305.7 / 613.1e / 613.3 / 708.2a)

def baseColorsL5 (g : Game) (o : GameObject) : ColorSet :=
  if o.isLkiSnapshot then o.printed.colors
  else if isFaceDownMasked o || isFaceDownExiled o then ColorSet.empty
  else
    let bc := g.baseCard o
    let hasColorCda := bc.staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false
    if !hasColorCda then bc.colors
    else
      let strippedByL4 :=
        o.isOnBattlefield && (g.evalLayer4Full o).strippedRulesTextByBasicLandSet
      if strippedByL4 then bc.colors
      else
        let oTcs := g.evalLayer3 o
        let mappedOwnL5 :=
          if oTcs.isEmpty then bc.staticAbilities
          else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
        -- CR 604.3 / 613.1e / 613.3: Color-defining CDAs function in all zones and apply first in Layer 5.
        mappedOwnL5.foldl (fun cols ab =>
          match ab with
          | .characteristicDefining (.setColors cs) => cs
          | _ => cols) bc.colors

/-- The stack entry for `objectId`, if that object is on the stack. -/
def stackEntry? (g : Game) (objectId : ObjectId) : Option StackEntry :=
  g.stack.find? (fun e => e.objectId == objectId)

/-- Whether `p` currently has an enduring story. -/
def hasEnduringStory (g : Game) (p : PlayerId) : Bool :=
  (g.findPlayer? p).any (·.enduringStory)

/-- A permanent counts once toward Storied even if it is legendary, an
artifact, and a Saga. -/
def countsTowardStoried (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield &&
    (g.isLegendary o || g.isArtifact o || g.hasSubtype o .saga)

/-- Number of legendary, Saga, and/or artifact permanents `p` controls. -/
def storiedPermanentCount (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).filter (g.countsTowardStoried) |>.size

/-- Whether `p` currently has the city's blessing. -/
def hasCitysBlessing (g : Game) (p : PlayerId) : Bool :=
  (g.findPlayer? p).any (·.citysBlessing)

/-- Number of permanents `p` currently controls (phased-out objects do not
count). -/
def permanentCount (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).size

/-- All battlefield permanents attached to `id` (Equipment, Auras, etc.),
including phased-out attachments. -/
def attachmentsOfId (g : Game) (id : ObjectId) : Array GameObject :=
  (g.zoneObjects .battlefield).filter (fun o => o.attachedTo == some id)

/-- All battlefield permanents attached to `o` (Equipment, Auras, etc.),
including phased-out attachments. -/
def attachmentsOf (g : Game) (o : GameObject) : Array GameObject :=
  g.attachmentsOfId o.id

/-- Lore counters among Sagas `p` controls after Layer 4 (CR 613.1d). -/
def loreAmongSagas (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).foldl (fun acc o =>
    if g.hasSubtype o .saga then acc + o.status.lore else acc) 0

end Game
end Mtg.Engine
