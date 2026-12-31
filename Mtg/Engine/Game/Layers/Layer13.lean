import Mtg.Engine.Game.Layers.History
import Mtg.Engine.Game.State.Queries

/-!
# CR 613 Layers 1–3 (`Game.Layers.Layer13`)

`LayerSummary`, Layer 1 copy chains & face-down masking (`evalLayer1CopyChain`,
`copiableValues`), Layer 2 control (`effectiveControllerWithApplied`), and Layer 3
text-changing effects and transformed spell additional costs (`evalLayer3`,
`additionalCostsFor`).
-/

namespace Mtg.Engine
namespace Game

private structure Layer1Entry where
  idx : Nat
  eid : EffectId
  ts : Nat × Nat
  scope : ObjectScope
  card : CardDef
deriving Inhabited

/-- Pure AST helper: true when `tm` sets land subtypes exclusively to basic land types (CR 305.7). -/
private def typeModIsBasicLandSet (tm : TypeSetMod) : Bool :=
  tm.mode == .set &&
    let landSubs := tm.subtypes.filter (fun sub => sub.kind == .land && !tm.removeSubtypes.contains sub)
    !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType

/-- Pure AST helper: true when any leaf of `ContinuousModification` satisfies `pred`. -/
def modAnyLeaf (pred : ContinuousModification → Bool) :
    ContinuousModification → Bool
  | .all ms => ms.attach.any (fun ⟨m, _⟩ => modAnyLeaf pred m)
  | m => pred m
termination_by m => sizeOf m

/-- Pure AST helper: true when `ab` directly or transitively sets a basic land type (CR 305.7). -/
def staticIsBasicLandSet : Nat → StaticAbility → Bool
  | 0, _ => false
  | fuel + 1, .continuous _ _ mod =>
    modAnyLeaf (fun
      | .modifyTypes tm => typeModIsBasicLandSet tm
      | .setChosenBasicLandType => true
      | .grantStatic sas => sas.any (staticIsBasicLandSet fuel)
      | _ => false) mod
  | _, _ => false

/-- Pure AST helper: true when `ab` can set a basic land type on a permanent other
than its source (either via a non-self scope such as Blood Moon / Harbinger of the Seas /
Spreading Seas / Song of the Dryads, or by transitively granting a basic-land-type-setting
static ability). Self-only statics such as Multiversal Passage (`"This land is the chosen
type."`) return `false` so they do not force board-wide Layer 4 stripping scans. -/
def staticIsExternalBasicLandSet : Nat → StaticAbility → Bool
  | 0, _ => false
  | fuel + 1, .continuous _ sc mod =>
    modAnyLeaf (fun
      | .modifyTypes tm => !StaticAbility.isScopeSelf sc && typeModIsBasicLandSet tm
      | .setChosenBasicLandType => !StaticAbility.isScopeSelf sc
      | .grantStatic sas => sas.any (staticIsBasicLandSet fuel)
      | _ => false) mod
  | _, _ => false

/-- Cheap single-pass summary over `g.activeEffects` covering CR 613 Layers 1–7 so
layer evaluators and `Game.snapshot` skip inactive effect layers without rescanning
`g.activeEffects`. -/
structure LayerSummary where
  hasCopy : Bool := false
  hasControl : Bool := false
  hasText : Bool := false
  hasSetName : Bool := false
  hasType : Bool := false
  hasColor : Bool := false
  hasAbilities : Bool := false
  hasAbilityRemovalAll : Bool := false
  hasStaticAbilities : Bool := false
  hasGrantedStaticAbilities : Bool := false
  hasCwAbilities : Bool := false
  hasIronFist : Bool := false
  hasColorlessGrant : Bool := false
  hasBasicLandSet : Bool := false
  hasCantHaveKeywords : Bool := false
  hasPtSet : Bool := false
  hasPtModify : Bool := false
  hasPtSwitch : Bool := false
deriving Inhabited, BEq

/-- Compute `LayerSummary` over `g.activeEffects` in one pass ($O(1)$ when empty). -/
def layerSummary (g : Game) : LayerSummary :=
  if g.activeEffects.isEmpty then {}
  else Id.run do
    let mut ls : LayerSummary := {}
    for (_, s) in g.activeEffects do
      match s with
      | .layered sc eff _ =>
        match eff with
        | .copy _ => ls := { ls with hasCopy := true }
        | .control _ => ls := { ls with hasControl := true }
        | .text _ => ls := { ls with hasText := true }
        | .setName _ => ls := { ls with hasSetName := true }
        | .types mode _ subs _ _ remSubs _ _ _ =>
          let isBasicSet :=
            mode == .set &&
              let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
              !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
          ls := { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
        | .colors .. => ls := { ls with hasColor := true }
        | .abilities add rem =>
          let hasGrantStat := !add.staticAbilities.isEmpty
          let isRemAll := rem == .all
          let hasStat := isRemAll || hasGrantStat
          let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
          let isCw := match sc with | .creaturesWithout _ => true | _ => false
          ls := { ls with
            hasAbilities := true
            hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
            hasStaticAbilities := ls.hasStaticAbilities || hasStat
            hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
            hasCwAbilities := ls.hasCwAbilities || isCw
            hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
            hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
        | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
          ls := { ls with hasPtSet := true }
        | .ptModify .. | .ptCda .pumpPerArtifact =>
          ls := { ls with hasPtModify := true }
        | .ptSwitch =>
          ls := { ls with hasPtSwitch := true }
      | .permission _ (.colorlessGrant ..) _ =>
        ls := { ls with hasColorlessGrant := true }
      | .gameRule (.cantHaveKeywords _ _ kws) _ =>
        if !kws.isEmpty then ls := { ls with hasCantHaveKeywords := true }
      | .gameRule (.mergedPermanent _) _ =>
        ls := { ls with hasCopy := true }
      | _ => pure ()
    return ls

/-- CR 901.6: The planar controller is the active player, or the next living player in turn
order if the active player has left the game. -/
def planarController (g : Game) : PlayerId :=
  if g.stillInGame g.activePlayer then g.activePlayer
  else Id.run do
    let n := g.players.size
    if n == 0 then return g.activePlayer
    for k in [1:n] do
      let idx := (g.activePlayer.idx + k) % n
      if h : idx < n then
        let pl := g.players[idx]'h
        if !pl.leftTheGame then return pl.id
    return g.activePlayer

/-- Initial Layer 2 controller of `o` before active `LayerEffect.control` effects,
used internally by Layer 1 and Layer 2 (CR 110.2 / 613.1a–b / 800.4a / 901.6). -/
def initialControllerOf (g : Game) (o : GameObject) : Option PlayerId :=
  if o.zone == .command && !o.status.faceDown &&
      (o.printed.types.contains .plane || o.printed.types.contains .phenomenon) then
    some g.planarController
  else if o.zone != .battlefield then o.controller
  else
    let playerAlive (p : PlayerId) : Bool :=
      if hp : p.idx < g.players.size then !(g.playerOf p hp).leftTheGame
      else true
    let defP := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
    if playerAlive defP then some defP else none

/-- Unified Layer 1a copy-effect evaluator returning the ordered
`(EffectId, CardDef, timestamp)` chain applied to `o` in CR 613.7 timestamp and
CR 613.8 dependency order (CR 613.2a / 707.2). -/
private def evalLayer1CopyChain (g : Game) (o : GameObject)
    (ignoreDurationFor : Array EffectId := #[]) : Array (EffectId × CardDef × (Nat × Nat)) :=
  if o.isLkiSnapshot || !g.layerSummary.hasCopy then #[]
  else
    let initCtrl := g.initialControllerOf o
    let phaseOutIdx? :=
      if o.status.phasedOut then some ((g.latestPhaseOutIdxOf? o).getD 0) else none
    let scopeMatchesL1 (cur : CardDef) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains o.id
      | .creaturesControlledBy p =>
        o.isBattlefieldObject && initCtrl == some p && cur.types.contains .creature
      | .creaturesWithout kw =>
        o.isBattlefieldObject && cur.types.contains .creature &&
          kw.any (fun k => !cur.keywords.contains k)
      | .permanentsOfSubtype p s =>
        o.isBattlefieldObject && initCtrl == some p &&
          (cur.subtypes.contains s ||
            (cur.hasSimpleKeyword .changeling &&
              (cur.types.contains .creature || cur.types.contains .kindred) && !s.isNoncreature))
      | .chooseColorCommander _ => false
    Id.run do
      let mut raw : Array Layer1Entry := #[]
      for h : pos in [0:g.activeEffects.size] do
        let (eid, s) := g.activeEffects[pos]'h.upper
        match s with
        | .layered sc (.copy card) d =>
          let ig := !ignoreDurationFor.isEmpty && ignoreDurationFor.contains eid
          if (ig || g.durationActive d) &&
              g.effectPhasingAllows o eid sc d (phaseOutIdx? := phaseOutIdx?) (ignoreDuration := ig) then
            raw := raw.push {
              idx := raw.size
              eid := eid
              ts := g.effectTimestamp eid pos
              scope := sc
              card := card
            }
        | _ => pure ()
      if raw.isEmpty then return #[]
      let sorted :=
        if raw.size < 2 then raw
        else raw.qsort fun a b =>
          if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
          else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
          else a.idx < b.idx
      let mut rem := sorted
      let mut cur := o.printed
      let mut applied : Array (EffectId × CardDef × (Nat × Nat)) := #[]
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => scopeMatchesL1 cur e.scope)
        if hne : 0 < applicable.size then
          let dependsOn (a b : Layer1Entry) : Bool :=
            a.idx != b.idx &&
              scopeMatchesL1 cur a.scope != scopeMatchesL1 b.card a.scope
          let chosen :=
            (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
          cur := chosen.card
          applied := applied.push (chosen.eid, chosen.card, chosen.ts)
          rem := rem.filter (fun e => e.idx != chosen.idx)
        else break
      return applied

/-- Ordered `(EffectId, CardDef)` chain of active Layer 1a copy effects applied
to `o` in CR 613.7 timestamp and CR 613.8 dependency order (CR 613.2a / 707.2). -/
def activeLayer1CopyChain (g : Game) (o : GameObject)
    (ignoreDurationFor : Array EffectId := #[]) : Array (EffectId × CardDef) :=
  (g.evalLayer1CopyChain o ignoreDurationFor).map fun (eid, card, _) => (eid, card)

/-- CR 731.2a / 731.2e: Merge all abilities from face-up components in `under`
(cards mutated beneath the top component) onto `top` in Layer 1a copiable values
(keywords, activated, triggered, static abilities). Face-down components have no
printed abilities (CR 708.2a). -/
private def mergeUnderAbilities (top : CardDef) (under : Array MergedComponent) : CardDef :=
  if under.isEmpty then top
  else
    under.foldl (fun acc u =>
      if u.faceDown then acc
      else
        { acc with
          keywords := acc.keywords ++ u.card.keywords
          activatedAbilities := acc.activatedAbilities ++ u.card.activatedAbilities
          triggeredAbilities := acc.triggeredAbilities ++ u.card.triggeredAbilities
          staticAbilities := acc.staticAbilities ++ u.card.staticAbilities }) top

/-- Layer 1a copiable values of `o` before Layer 1b face-down masking, paired with
the CR 613.7a base ability timestamp (`max(objectEntryTimestamp,
lastCopyEffectTimestamp)`) (CR 613.2a / 702.37e / 731.2a). Used only where rules look past
face-down status (such as reading a face-down permanent's morph cost). -/
def unmaskedCopiableValuesWithTs (g : Game) (o : GameObject) : CardDef × (Nat × Nat) :=
  let objTs := g.objectEntryTimestamp o
  if o.isLkiSnapshot || !g.layerSummary.hasCopy then (o.printed, objTs)
  else
    let res :=
      (g.evalLayer1CopyChain o).foldl (fun (_, curTs) (_, card, ts) => (card, maxTs curTs ts))
        (o.printed, objTs)
    let c' :=
      if o.zone == .battlefield && !o.mergedUnder.isEmpty then
        mergeUnderAbilities res.1 o.mergedUnder
      else res.1
    (c', res.2)

/-- Layer 1a copiable values of `o` before Layer 1b face-down masking (CR 613.2a / 702.37e / 731.2a). -/
def unmaskedCopiableValues (g : Game) (o : GameObject) : CardDef :=
  if o.isLkiSnapshot || !g.layerSummary.hasCopy then o.printed
  else
    let c :=
      match (g.evalLayer1CopyChain o).back? with
      | some (_, card, _) => card
      | none => o.printed
    if o.zone == .battlefield && !o.mergedUnder.isEmpty then
      mergeUnderAbilities c o.mergedUnder
    else c

/-- Whether `o` is face down in a zone where CR 708.2 masks its characteristics
as a 2/2 colorless nameless creature (battlefield or stack only). -/
@[inline] def isFaceDownMasked (o : GameObject) : Bool :=
  o.status.faceDown && (o.zone == .battlefield || o.zone == .stack)

/-- Whether `o` is face down in exile, where CR 406.3a gives it no characteristics
(no name, no types/subtypes/supertypes, no colors, no mana cost / mana value 0,
no abilities, and no power/toughness). -/
@[inline] def isFaceDownExiled (o : GameObject) : Bool :=
  o.status.faceDown && o.zone == .exile

/-- Layer 1 copiable values of `o` after both Layer 1a copy effects and Layer 1b
face-down status (CR 406.3a / 613.2a–c / 707.2 / 708.2), paired with the CR 613.7a base
timestamp. -/
def copiableValuesWithTs (g : Game) (o : GameObject) : CardDef × (Nat × Nat) :=
  if isFaceDownMasked o then
    let fdCard : CardDef :=
      if o.status.faceDownForest then
        { name := "", types := #[.land], subtypes := #[.forest] }
      else if o.status.faceDownCyberman then
        { name := "", types := #[.artifact, .creature], subtypes := #[CardSubtype.ofName "Cyberman"],
          power := some (.fixed 2), toughness := some (.fixed 2) }
      else
        { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
          keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] }
    (fdCard, g.objectEntryTimestamp o)
  else if isFaceDownExiled o then
    ({ name := "" }, g.objectEntryTimestamp o)
  else if o.isLkiSnapshot then (o.printed, g.objectEntryTimestamp o)
  else
    g.unmaskedCopiableValuesWithTs o

/-- Layer 1 copiable values of `o` after Layer 1a copy effects and Layer 1b
face-down status (CR 406.3a / 613.2a–c / 707.2 / 708.2). -/
def copiableValues (g : Game) (o : GameObject) : CardDef :=
  if isFaceDownMasked o then
    if o.status.faceDownForest then
      { name := "", types := #[.land], subtypes := #[.forest] }
    else if o.status.faceDownCyberman then
      { name := "", types := #[.artifact, .creature], subtypes := #[CardSubtype.ofName "Cyberman"],
        power := some (.fixed 2), toughness := some (.fixed 2) }
    else
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
        keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] }
  else if isFaceDownExiled o then
    { name := "" }
  else if o.isLkiSnapshot then o.printed
  else
    g.unmaskedCopiableValues o

/-- Whether `o` is a copy object or currently has an active Layer 1a copy effect
(CR 202.3b / 613.2a / 707.2 / 712.6d). -/
def isCopyObject (g : Game) (o : GameObject) : Bool :=
  o.isCopy || (!o.isLkiSnapshot && g.layerSummary.hasCopy && !(g.evalLayer1CopyChain o).isEmpty)

/-- Layer 1 characteristics of `o` after Layer 1a copy effects, Layer 1b
face-down status (CR 613.2a–c / 708.2), and CR 709.5 Room door projection on
the battlefield, paired with the CR 613.7a base timestamp. -/
@[inline] def baseCardWithTs (g : Game) (o : GameObject) : CardDef × (Nat × Nat) :=
  let (c, ts) := g.copiableValuesWithTs o
  if o.zone == .battlefield && !o.status.faceDown && !o.isLkiSnapshot && c.isRoomCard then
    (c.roomActiveCardDef o.status.leftDoorUnlocked o.status.rightDoorUnlocked, ts)
  else (c, ts)

/-- Layer 1 characteristics of `o` after Layer 1a copy effects, Layer 1b
face-down status (CR 613.2a–c / 708.2), and CR 709.5 Room door projection on
the battlefield. -/
@[inline] def baseCard (g : Game) (o : GameObject) : CardDef :=
  let c := g.copiableValues o
  if o.zone == .battlefield && !o.status.faceDown && !o.isLkiSnapshot && c.isRoomCard then
    c.roomActiveCardDef o.status.leftDoorUnlocked o.status.rightDoorUnlocked
  else c

/-- Layer-1 characteristics used when checking whether a card may be played or cast
(CR 305.1 / 601.2a): unmasks face-down exiled cards (which have no characteristics
while sitting in exile per CR 406.3a, but are played/cast using their printed face
under a play permission such as Foretell, Hideaway, or Outrageous Robbery). -/
@[inline] def playBaseCard (g : Game) (o : GameObject) : CardDef :=
  if isFaceDownExiled o then g.unmaskedCopiableValues o else g.baseCard o

/-- Object view with face-down exile status cleared for play/cast legality checks
(CR 305.1 / 601.2a). Leaves battlefield/stack face-down status untouched. -/
@[inline] def unmaskExiledForPlay (o : GameObject) : GameObject :=
  if isFaceDownExiled o then { o with status := { o.status with faceDown := false } } else o

/-- Fast Layer 1 card lookup when `hasCopy` is already known: avoids re-scanning
`activeEffects` when `hasCopy = false` while still honoring face-down masking
and CR 709.5 Room door projection on battlefield permanents. -/
@[inline] def fastBaseCard (g : Game) (hasCopy : Bool) (o : GameObject) : CardDef :=
  if hasCopy || o.status.faceDown ||
      (o.zone == .battlefield && !o.isLkiSnapshot && o.printed.isRoomCard) then
    g.baseCard o
  else o.printed

/-- Timestamp of a Room door (`rightDoor = false` left, `true` right) when that door
most recently became unlocked (matching *Porcelain Gallery*'s Gatherer ruling that
unlocking a door overrides earlier base-P/T-setting effects while later effects
overwrite it), falling back to `objectEntryTimestamp` when no door-unlock event index
is recorded. -/
def doorUnlockTimestamp (g : Game) (o : GameObject) (rightDoor : Bool) : Nat × Nat :=
  let evIdx? := if rightDoor then o.status.rightDoorUnlockedEventIdx else o.status.leftDoorUnlockedEventIdx
  match evIdx? with
  | some idx => (idx, o.timestamp)
  | none => g.objectEntryTimestamp o

/-- All non-empty Layer-1 base names currently had by `o` (CR 201.2a / 708.2a / 709.4a / 709.5):
- Face-down permanents/spells and Rooms with both doors locked have NO names (`#[]`).
- Battlefield Rooms have the individual names of their unlocked doors (0, 1, or 2 names).
- Split/Room cards off the battlefield (not on the stack) have both halves' names. -/
def objectNames (g : Game) (o : GameObject) : Array String :=
  if isFaceDownMasked o || isFaceDownExiled o then #[]
  else
    let c := g.copiableValues o
    if o.zone == .battlefield && c.isRoomCard then
      c.roomUnlockedNames o.status.leftDoorUnlocked o.status.rightDoorUnlocked
    else
      let bc := g.baseCard o
      let primary := bc.name
      let extra :=
        if o.zone != .stack then
          match bc.splitFace with
          | some sf => if sf.name.isEmpty then #[] else #[sf.name]
          | none => #[]
        else #[]
      if primary.isEmpty then extra else #[primary] ++ extra

/-- Whether a command-zone object `o` with base card `bc` functions as an active static/trigger
source in the command zone: an emblem (`bc.types.isEmpty`, CR 114.4), a face-up
Archenemy scheme (`!o.status.faceDown && bc.types.contains .scheme`, CR 314.2 / 314.5),
a face-up Planechase plane (`!o.status.faceDown && bc.types.contains .plane`, CR 311.2 / 901.6),
or a face-up Planechase phenomenon (`!o.status.faceDown && bc.types.contains .phenomenon`,
CR 312.5 / 901.6). -/
@[inline] def isCommandActiveCard (o : GameObject) (bc : CardDef) : Bool :=
  bc.types.isEmpty ||
    (!o.status.faceDown &&
      (bc.types.contains .scheme || bc.types.contains .plane || bc.types.contains .phenomenon))

/-- All phased-in battlefield permanents plus active command-zone emblems (CR 114.4),
face-up Archenemy schemes (CR 314.2 / 314.5), and face-up Planechase planes and
phenomena (CR 311.2 / 312.5 / 901.6). -/
def battlefieldAndEmblems (g : Game) : Array GameObject :=
  let bf := g.battlefield
  let cmds := g.zoneObjects .command
  if cmds.isEmpty then bf
  else
    cmds.foldl (fun acc o =>
      if isCommandActiveCard o (g.baseCard o) then acc.push o else acc) bf

/-- Latest Layer 3 `setName` override applying to `o`, if any (CR 613.1c, e.g. Honest Work). -/
private def layer3SetName? (g : Game) (o : GameObject) : Option String :=
  if o.isLkiSnapshot || isFaceDownMasked o || isFaceDownExiled o then none
  else Id.run do
    let ls := g.layerSummary
    let mut best : Option ((Nat × Nat) × String) := none
    if ls.hasSetName then
      for h : pos in [0:g.activeEffects.size] do
        let (eid, s) := g.activeEffects[pos]'h.upper
        match s with
        | .layered (.objects ids) (.setName nm) d =>
          if ids.contains o.id && g.durationActive d && g.effectPhasingAllows o eid (.objects ids) d then
            let ts := g.effectTimestamp eid pos
            best := match best with
              | none => some (ts, nm)
              | some (bts, _) => if ts.1 > bts.1 || (ts.1 == bts.1 && ts.2 >= bts.2) then some (ts, nm) else best
        | _ => pure ()
    if o.isOnBattlefield &&
        g.anyBattlefield (fun att => att.id != o.id && att.attachedTo == some o.id && !att.status.faceDown) then
      for att in g.battlefield do
        if att.id != o.id && att.attachedTo == some o.id && !att.status.faceDown then
          let attBc := g.fastBaseCard ls.hasCopy att
          for ab in attBc.staticAbilities do
            match ab with
            | .continuous none sc mod =>
              if StaticAbility.isAttachedHostScope sc then
                for m in mod.flatten do
                  match m with
                  | .setName nm =>
                    let ts := g.attachmentTimestamp att o.id
                    best := match best with
                      | none => some (ts, nm)
                      | some (bts, _) => if ts.1 > bts.1 || (ts.1 == bts.1 && ts.2 >= bts.2) then some (ts, nm) else best
                  | .setChosenCardName =>
                    if let some nm := att.status.chosenName then
                      if !nm.isEmpty then
                        let ts := g.attachmentTimestamp att o.id
                        best := match best with
                          | none => some (ts, nm)
                          | some (bts, _) => if ts.1 > bts.1 || (ts.1 == bts.1 && ts.2 >= bts.2) then some (ts, nm) else best
                  | _ => pure ()
            | _ => pure ()
    return best.map Prod.snd

/-- All non-empty names currently had by `o` after Layer 1 copy/face-down, CR 709.5
Room door locking, and Layer 3 name-changing effects (CR 201.2a / 613.1a,c / 708.2a /
709.4a / 709.5). Rules name queries (`.named`, the Legend Rule, `sharesName`) must
consult this set rather than the single display string `Game.name`. -/
def effectiveNames (g : Game) (o : GameObject) : Array String :=
  match g.layer3SetName? o with
  | some nm => if nm.isEmpty then #[] else #[nm]
  | none => g.objectNames o

/-- CR 201.2a / 709.4a / 709.5: True when `o` currently has non-empty name `nm`. -/
def hasName (g : Game) (o : GameObject) (nm : String) : Bool :=
  !nm.isEmpty && (g.effectiveNames o).contains nm

/-- CR 201.2a / 709.4a / 709.5: True when `a` and `b` share at least one non-empty name
(nameless face-down permanents and fully-locked Rooms never share a name with anything). -/
def sharesName (g : Game) (a b : GameObject) : Bool :=
  let na := g.effectiveNames a
  let nb := g.effectiveNames b
  na.any fun x => !x.isEmpty && nb.contains x

/-- Single display/log name of `o` after Layer 1 copy/face-down and Layer 3 name-changing
effects (CR 201 / 613.1a / 613.1c / 708.2a). For a fully unlocked battlefield Room,
displays `"Left // Right"`; rules name checks use `effectiveNames` / `hasName` / `sharesName`. -/
def name (g : Game) (o : GameObject) : String :=
  match g.layer3SetName? o with
  | some nm => nm
  | none =>
    if o.isLkiSnapshot && o.zone == .battlefield && !o.status.faceDown && o.printed.isSplitCard then
      (o.printed.roomActiveCardDef o.status.leftDoorUnlocked o.status.rightDoorUnlocked).name
    else (g.baseCard o).name

/-- CR 406.3a: A face-down exiled card has no name. -/
theorem name_faceDownExiled (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true) (hz : o.zone = .exile) :
    g.name o = "" := by
  unfold name layer3SetName? baseCard copiableValues isFaceDownMasked isFaceDownExiled
  rw [hfd, hz]
  cases o.isLkiSnapshot <;> rfl

/-- When no active effects exist and no other battlefield object is attached to `o`,
Layer 3 imposes no name override and `g.name o = (g.baseCard o).name` (CR 201 / 613.1c). -/
theorem name_eq_baseCard_name_noL3 (g : Game) (o : GameObject)
    (heff : g.activeEffects = #[]) (hlki : o.isLkiSnapshot = false)
    (hnoAtt : ∀ att ∈ g.battlefield, att.id ≠ o.id → att.attachedTo ≠ some o.id) :
    g.name o = (g.baseCard o).name := by
  have hl3 : g.layer3SetName? o = none := by
    unfold layer3SetName?
    split
    · rfl
    · have hls : g.layerSummary.hasSetName = false := by
        unfold layerSummary; simp [heff]
      dsimp only [Id.run]
      simp only [hls, Bool.false_eq_true, ↓reduceIte, pure, bind]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, anyBattlefield_eq_battlefield_any, ← Array.any_toList,
          List.any_eq_true] at hcond
        rcases hcond with ⟨_, att, hatt, ⟨⟨hneId, hattEq⟩, _⟩⟩
        have hatt' : att ∈ g.battlefield := Array.mem_toList_iff.mp hatt
        have hid : att.id ≠ o.id := by
          intro h
          have hrefl : (att.id == o.id) = true := by rw [h]; cases o.id; exact Nat.beq_refl _
          simp [bne, hrefl] at hneId
        have hna := hnoAtt att hatt' hid
        have hbeq : (att.attachedTo == some o.id) = false := by
          cases ha : att.attachedTo with
          | none => rfl
          | some aid =>
            have hne : aid ≠ o.id := fun h => hna (by rw [ha, h])
            cases haid : aid with
            | mk r1 =>
              cases hoid : o.id with
              | mk r2 =>
                have hr : r1 ≠ r2 := fun h => hne (by rw [haid, hoid, h])
                change (r1 == r2) = false
                exact beq_false_of_ne hr
        rw [hbeq] at hattEq
        cases hattEq
      · rfl
  unfold name
  simp [hl3, hlki]

/-- Evaluated console/log name of `o`, marking tokens (CR 111 / 613.1a). -/
def nameWithToken (g : Game) (o : GameObject) : String :=
  if o.printed.isToken then s!"{g.name o} (token)" else g.name o

-- Layer 2: Control-changing effects (CR 613.1b / 613.7 / 613.8)

private structure Layer2Entry where
  idx : Nat
  eid? : Option EffectId
  ts : Nat × Nat
  scope : ObjectScope
  ctrl : PlayerId
deriving Inhabited

/-- Whether any face-up Aura attached to `hostId` on the battlefield has an
unconditional static `.gainControl` ability affecting the enchanted permanent
(CR 613.1b / 613.7e, e.g. *Fealty to the Realm*, *Control Magic*). -/
def hasAttachedGainControlAura (g : Game) (ls : LayerSummary) (hostId : ObjectId) : Bool :=
  g.anyBattlefield fun att =>
    match att.attachedTo with
    | some hid =>
      hid == hostId && att.id != hostId && !att.status.faceDown &&
        !(g.fastBaseCard ls.hasCopy att).staticAbilities.isEmpty &&
        (g.fastBaseCard ls.hasCopy att).staticAbilities.any fun ab =>
          match ab with
          | .continuous none sc mod =>
            StaticAbility.isAttachedHostScope sc &&
              modAnyLeaf (fun | .gainControl _ => true | _ => false) mod
          | _ => false
    | none => false

/-- Fuel-bounded Layer 2 controller evaluation used when resolving `.gainControl .you`
on an attached Aura (CR 613.1b / 613.7e / 613.8). -/
private def effectiveControllerWithAppliedFuel (g : Game) (o : GameObject)
    (visiting : Array ObjectId := #[]) :
    Nat → Option PlayerId × Array EffectId
  | 0 => (g.initialControllerOf o, #[])
  | fuel + 1 =>
    if o.isLkiSnapshot then (o.controller, #[])
    else if visiting.contains o.id then (none, #[])
    else
    let visiting' := visiting.push o.id
    let initCtrl := g.initialControllerOf o
    let ls := g.layerSummary
    let hasAttAura := o.isOnBattlefield && g.hasAttachedGainControlAura ls o.id
    if (o.zone != .battlefield && o.zone != .stack) || (!ls.hasControl && !hasAttAura) then
      (initCtrl, #[])
    else
      let bc := g.baseCard o
      let phaseOutIdx? :=
        if o.status.phasedOut then some ((g.latestPhaseOutIdxOf? o).getD 0) else none
      let scopeMatchesL2 (cur : Option PlayerId) (sc : ObjectScope) : Bool :=
        match sc with
        | .objects ids => ids.contains o.id
        | .creaturesControlledBy p =>
          o.isBattlefieldObject && cur == some p && bc.types.contains .creature
        | .creaturesWithout kw =>
          o.isBattlefieldObject && bc.types.contains .creature &&
            kw.any (fun k => !bc.keywords.contains k)
        | .permanentsOfSubtype p s =>
          o.isBattlefieldObject && cur == some p &&
            (bc.subtypes.contains s ||
              (bc.hasSimpleKeyword .changeling &&
                (bc.types.contains .creature || bc.types.contains .kindred) && !s.isNoncreature))
        | .chooseColorCommander _ => false
      Id.run do
        let mut raw : Array Layer2Entry := #[]
        if ls.hasControl then
          for h : pos in [0:g.activeEffects.size] do
            let (eid, s) := g.activeEffects[pos]'h.upper
            match s with
            | .layered sc (.control c) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d (phaseOutIdx? := phaseOutIdx?) then
                raw := raw.push {
                  idx := raw.size
                  eid? := some eid
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  ctrl := c
                }
            | _ => pure ()
        if hasAttAura then
          for att in g.battlefield do
            if att.id != o.id && att.attachedTo == some o.id && !att.status.faceDown then
              let attBc := g.fastBaseCard ls.hasCopy att
              for ab in attBc.staticAbilities do
                match ab with
                | .continuous none sc mod =>
                  if StaticAbility.isAttachedHostScope sc then
                    for m in mod.flatten do
                      match m with
                      | .gainControl ctrlExpr =>
                        let newCtrl? : Option PlayerId :=
                          match ctrlExpr with
                          | .monarch =>
                            (g.players.find? (fun pl => g.stillInGame pl.id && pl.isMonarch)).map (·.id)
                          | .you =>
                            (effectiveControllerWithAppliedFuel g att visiting' fuel).1
                          | _ => none
                        if let some c := newCtrl? then
                          raw := raw.push {
                            idx := raw.size
                            eid? := none
                            ts := g.attachmentTimestamp att o.id
                            scope := .objects #[o.id]
                            ctrl := c
                          }
                      | _ => pure ()
                | _ => pure ()
        if raw.isEmpty then return (initCtrl, #[])
        let sorted :=
          if raw.size < 2 then raw
          else raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
        let mut rem := sorted
        let mut cur := initCtrl
        let mut applied : Array EffectId := #[]
        for _ in [0:sorted.size] do
          let applicable := rem.filter (fun e => scopeMatchesL2 cur e.scope)
          if hne : 0 < applicable.size then
            let dependsOn (a b : Layer2Entry) : Bool :=
              a.idx != b.idx &&
                scopeMatchesL2 cur a.scope != scopeMatchesL2 (some b.ctrl) a.scope
            let chosen :=
              (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
            cur := some chosen.ctrl
            if let some eid := chosen.eid? then
              applied := applied.push eid
            rem := rem.filter (fun e => e.idx != chosen.idx)
          else break
        return (cur, applied)

/-- Evaluated controller of `o` in Layer 2 together with the `EffectId`s of all
active `LayerEffect.control` effects that applied to `o` in CR 613.7 timestamp
and CR 613.8 dependency order, plus attached-Aura static `.gainControl` abilities
such as *Fealty to the Realm* (CR 613.1b / 613.7e / 613.8). -/
def effectiveControllerWithApplied (g : Game) (o : GameObject) :
    Option PlayerId × Array EffectId :=
  if o.isLkiSnapshot then (o.controller, #[])
  else
  let initCtrl := g.initialControllerOf o
  let ls := g.layerSummary
  let hasAttAura := o.isOnBattlefield && g.hasAttachedGainControlAura ls o.id
  if (o.zone != .battlefield && o.zone != .stack) || (!ls.hasControl && !hasAttAura) then
    (initCtrl, #[])
  else
    let bc := g.baseCard o
    let phaseOutIdx? :=
      if o.status.phasedOut then some ((g.latestPhaseOutIdxOf? o).getD 0) else none
    let scopeMatchesL2 (cur : Option PlayerId) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains o.id
      | .creaturesControlledBy p =>
        o.isBattlefieldObject && cur == some p && bc.types.contains .creature
      | .creaturesWithout kw =>
        o.isBattlefieldObject && bc.types.contains .creature &&
          kw.any (fun k => !bc.keywords.contains k)
      | .permanentsOfSubtype p s =>
        o.isBattlefieldObject && cur == some p &&
          (bc.subtypes.contains s ||
            (bc.hasSimpleKeyword .changeling &&
              (bc.types.contains .creature || bc.types.contains .kindred) && !s.isNoncreature))
      | .chooseColorCommander _ => false
    Id.run do
      let mut raw : Array Layer2Entry := #[]
      if ls.hasControl then
        for h : pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]'h.upper
          match s with
          | .layered sc (.control c) d =>
            if g.durationActive d && g.effectPhasingAllows o eid sc d (phaseOutIdx? := phaseOutIdx?) then
              raw := raw.push {
                idx := raw.size
                eid? := some eid
                ts := g.effectTimestamp eid pos
                scope := sc
                ctrl := c
              }
          | _ => pure ()
      if hasAttAura then
        for att in g.battlefield do
          if att.id != o.id && att.attachedTo == some o.id && !att.status.faceDown then
            let attBc := g.fastBaseCard ls.hasCopy att
            for ab in attBc.staticAbilities do
              match ab with
              | .continuous none sc mod =>
                if StaticAbility.isAttachedHostScope sc then
                  for m in mod.flatten do
                    match m with
                    | .gainControl ctrlExpr =>
                      let newCtrl? : Option PlayerId :=
                        match ctrlExpr with
                        | .monarch =>
                          (g.players.find? (fun pl => g.stillInGame pl.id && pl.isMonarch)).map (·.id)
                        | .you =>
                          (effectiveControllerWithAppliedFuel g att #[o.id] (g.battlefield.size + 4)).1
                        | _ => none
                      if let some c := newCtrl? then
                        raw := raw.push {
                          idx := raw.size
                          eid? := none
                          ts := g.attachmentTimestamp att o.id
                          scope := .objects #[o.id]
                          ctrl := c
                        }
                    | _ => pure ()
              | _ => pure ()
      if raw.isEmpty then return (initCtrl, #[])
      let sorted :=
        if raw.size < 2 then raw
        else raw.qsort fun a b =>
          if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
          else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
          else a.idx < b.idx
      let mut rem := sorted
      let mut cur := initCtrl
      let mut applied : Array EffectId := #[]
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => scopeMatchesL2 cur e.scope)
        if hne : 0 < applicable.size then
          let dependsOn (a b : Layer2Entry) : Bool :=
            a.idx != b.idx &&
              scopeMatchesL2 cur a.scope != scopeMatchesL2 (some b.ctrl) a.scope
          let chosen :=
            (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
          cur := some chosen.ctrl
          if let some eid := chosen.eid? then
            applied := applied.push eid
          rem := rem.filter (fun e => e.idx != chosen.idx)
        else break
      return (cur, applied)

/-- Evaluated controller of `o` in Layer 2 across all active `LayerEffect.control`
effects in CR 613.7 timestamp and CR 613.8 dependency order (CR 613.1b). -/
@[inline] def effectiveController? (g : Game) (o : GameObject) : Option PlayerId :=
  (g.effectiveControllerWithApplied o).1

/-- Active Layer 2 `EffectId`s currently applying to `o` (CR 613.1b). -/
@[inline] def appliedControlEffectIds (g : Game) (o : GameObject) : Array EffectId :=
  (g.effectiveControllerWithApplied o).2

/-- Evaluated controller of `o` after Layer 2 control-changing effects (CR 613.1b). -/
@[inline] def controllerOf (g : Game) (o : GameObject) : Option PlayerId :=
  g.effectiveController? o

/-- Whether `o` is currently controlled by `p` after Layer 2 (CR 613.1b). -/
def controlledBy (g : Game) (o : GameObject) (p : PlayerId) : Bool :=
  g.controllerOf o == some p

/-- The player “you” and “your” refer to on `o` after Layer 2 (CR 109.5 / 613.1b). -/
def you (g : Game) (o : GameObject) : PlayerId :=
  (g.controllerOf o).getD o.owner

/-- Permanents `p` currently controls on the battlefield after Layer 2 (CR 613.1b). -/
def permanentsOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter (fun o => g.controlledBy o p)

/-- Whether `o` is `p`'s Ring-bearer (CR 701.54a / 701.54e). -/
def isRingBearer (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then
    (o.lkiLayer6.map (·.ringBearer)).getD false && o.controller == some p
  else
    o.isOnBattlefield && (g.findPlayer? p).any (·.ringBearerId == some o.id) && g.controlledBy o p

/-- Whether `o` is any player's Ring-bearer (CR 701.54a). -/
def isAnyRingBearer (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then (o.lkiLayer6.map (·.ringBearer)).getD false
  else if !o.isOnBattlefield then false
  else
    match g.controllerOf o with
    | some p => (g.findPlayer? p).any (·.ringBearerId == some o.id)
    | none => false

/-- Whether `o` is a non-token, non-copy card that can legally be discarded
from hand (CR 108.2b / 111.8 / 707.10a). -/
def isDiscardableCard (o : GameObject) : Bool :=
  !o.printed.isToken && !o.isCopy

/-- Whether `o` can legally be cast (excluding tokens in all zones and non-exile
copies awaiting SBAs, while allowing CR 707.12 card copies in exile; CR 111.8 / 707.12). -/
def isCastableObject (o : GameObject) : Bool :=
  !o.printed.isToken && (o.zone == .exile || !o.isCopy)

/-- Object IDs of cards in `p`'s hand that can legally be discarded, excluding
bounced tokens and non-card copies awaiting SBAs (CR 108.2b / 111.7–8 / 704.5d–e). -/
def discardableHandIds (g : Game) (p : PlayerId) : Array ObjectId :=
  match g.findPlayer? p with
  | some pl => pl.hand.filter fun id => (g.findObject? id).any isDiscardableCard
  | none => #[]


-- Layer 3: Text-changing effects (CR 612 / 613.1c / 613.7 / 613.8)

private structure Layer3Entry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  tc : TextChange
deriving Inhabited

/-- Apply Layer 3 text changes to a `StaticAbility` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyStaticAbility (tcs : Array TextChange) (ab : StaticAbility) : StaticAbility :=
  HasTextChange.applyTextChanges tcs ab

/-- Apply Layer 3 text changes to a one-shot `Effect` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyEffect (tcs : Array TextChange) (e : Effect) : Effect :=
  HasTextChange.applyTextChanges tcs e

/-- Apply Layer 3 text changes to an `ActivatedAbility` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyActivatedAbility (tcs : Array TextChange) (ab : ActivatedAbility) : ActivatedAbility :=
  HasTextChange.applyTextChanges tcs ab

/-- Apply Layer 3 text changes to a `TriggeredAbility` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyTriggeredAbility (tcs : Array TextChange) (ab : TriggeredAbility) : TriggeredAbility :=
  HasTextChange.applyTextChanges tcs ab

/-- Evaluate Layer 3 text-changing effects on `o` across every `ObjectScope` in
CR 613.7 timestamp and CR 613.8 dependency order (CR 612 / 613.1c). -/
def evalLayer3 (g : Game) (o : GameObject) : Array TextChange :=
  if o.isLkiSnapshot || isFaceDownMasked o || isFaceDownExiled o || !g.layerSummary.hasText then #[]
  else
      let bc := g.baseCard o
      let baseSubs := bc.subtypes
      let isCreaOrKind := bc.types.contains .creature || bc.types.contains .kindred
      let scopeMatchesL3 (cur : Array TextChange) (sc : ObjectScope) : Bool :=
        match sc with
        | .objects ids => ids.contains o.id
        | .creaturesControlledBy p =>
          o.isOnBattlefield && g.controlledBy o p && bc.types.contains .creature
        | .creaturesWithout kw =>
          o.isOnBattlefield && bc.types.contains .creature &&
            kw.any (fun k => !bc.keywords.contains k)
        | .permanentsOfSubtype p s =>
          o.isOnBattlefield && g.controlledBy o p &&
            ((baseSubs.map (TextChange.applySubtype cur)).contains s ||
              (bc.hasSimpleKeyword .changeling && isCreaOrKind && !s.isNoncreature))
        | .chooseColorCommander _ => false
      Id.run do
        let mut cands : Array (EffectId × Nat × ObjectScope × TextChange) := #[]
        for h : pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]'h.upper
          match s with
          | .layered sc (.text tc) d =>
            if g.durationActive d && g.effectPhasingAllows o eid sc d then
              cands := cands.push (eid, pos, sc, tc)
          | _ => pure ()
        if cands.isEmpty then return #[]
        let needTs := cands.size >= 2
        let mut raw : Array Layer3Entry := #[]
        for (eid, pos, sc, tc) in cands do
          raw := raw.push {
            idx := raw.size
            ts := if needTs then g.effectTimestamp eid pos else (0, 0)
            scope := sc
            tc := tc
          }
        let sorted :=
          if !needTs then raw
          else raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
        let mut rem := sorted
        let mut cur : Array TextChange := #[]
        for _ in [0:sorted.size] do
          let applicable := rem.filter (fun e => scopeMatchesL3 cur e.scope)
          if hne : 0 < applicable.size then
            let dependsOn (a b : Layer3Entry) : Bool :=
              a.idx != b.idx &&
                scopeMatchesL3 cur a.scope != scopeMatchesL3 (cur.push b.tc) a.scope
            let chosen :=
              (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
            cur := cur.push chosen.tc
            rem := rem.filter (fun e => e.idx != chosen.idx)
          else break
        return cur

/-- Additional casting costs on `face` after Layer 3 text-changing effects on `o`
(CR 118.8 / 612 / 613.1c). -/
def additionalCostsFor (g : Game) (o : GameObject) (face : CardDef) :
    Array AdditionalCostSpec :=
  let tcs := g.evalLayer3 o
  if tcs.isEmpty then face.additionalCosts
  else HasTextChange.applyTextChanges tcs face.additionalCosts

/-- Additional casting costs on `face` after Layer 3 text-changing effects on
`id` when present (CR 118.8 / 612 / 613.1c). -/
def additionalCostsForId (g : Game) (id : ObjectId) (face : CardDef) :
    Array AdditionalCostSpec :=
  match g.findObject? id with
  | some o => g.additionalCostsFor o face
  | none => face.additionalCosts

/-- Mandatory non-choice sacrifice additional-cost `(countSpec, pred)` on `face`
after Layer 3 text changes on `o` (CR 118.8 / 612 / 613.1c). -/
def mandatorySacrificeSpecFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option (CostCountSpec × ObjectPred) :=
  (g.additionalCostsFor o face).findSome? fun a =>
    if a.optional then none
    else a.cost.items.findSome? fun
      | .sacrifice cnt (.filter pred) => some (cnt, pred)
      | _ => none

/-- `mandatorySacrificeSpecFor?` keyed by `ObjectId` (CR 118.8 / 612 / 613.1c). -/
def mandatorySacrificeSpecForId? (g : Game) (id : ObjectId) (face : CardDef) :
    Option (CostCountSpec × ObjectPred) :=
  (g.additionalCostsForId id face).findSome? fun a =>
    if a.optional then none
    else a.cost.items.findSome? fun
      | .sacrifice cnt (.filter pred) => some (cnt, pred)
      | _ => none

/-- Mandatory non-choice single-object sacrifice additional-cost predicate on
`face` after Layer 3 text changes on `o` (CR 118.8 / 612 / 613.1c). Dynamic or
multi-object mandatory sacrifices (e.g. Tectonic Split) use `mandatorySacrificeSpecFor?`. -/
def mandatorySacrificeFilterFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option ObjectPred :=
  match g.mandatorySacrificeSpecFor? o face with
  | some (.count (.const 1), pred) => some pred
  | _ => none

/-- `mandatorySacrificeFilterFor?` keyed by `ObjectId` (CR 118.8 / 612 / 613.1c). -/
def mandatorySacrificeFilterForId? (g : Game) (id : ObjectId) (face : CardDef) :
    Option ObjectPred :=
  match g.mandatorySacrificeSpecForId? id face with
  | some (.count (.const 1), pred) => some pred
  | _ => none

/-- Mandatory choice additional-cost branches (`"A or B"`) on `face` after
Layer 3 text changes on `o` (CR 118.8 / 601.2b / 612 / 613.1c). -/
def additionalChoiceCostFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option (Array CostSpec) :=
  (g.additionalCostsFor o face).findSome? fun a =>
    if a.optional then none
    else a.cost.items.findSome? fun
      | .or choices => some choices
      | _ => none

/-- Object predicate for a spell's additional-cost sacrifice (mandatory or chosen
from an `"or pay {N}"` additional cost) after Layer 3 text changes on `o`
(CR 118.8 / 601.2b,h / 612 / 613.1c). -/
def spellSacrificeCostPredFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option ObjectPred :=
  (g.mandatorySacrificeFilterFor? o face).orElse fun _ =>
    (g.additionalChoiceCostFor? o face).bind fun branches =>
      branches.findSome? fun cs =>
        cs.items.findSome? fun
          | .sacrifice _ (.filter pred) => some pred
          | _ => none

/-! ### Composable Tier-A Harness Copiable-Value Independence Lemmas (CR 701.64b) -/

private theorem objectEntryTimestamp_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.objectEntryTimestamp { o with status := { o.status with harnessed := b } } =
      g.objectEntryTimestamp o := by
  unfold objectEntryTimestamp
  cases o.isLkiSnapshot
  · cases g.findObject? o.id <;> rfl
  · rfl

private theorem evalLayer1CopyChain_harnessed_indep (g : Game) (o : GameObject) (b : Bool)
    (ignoreDurationFor : Array EffectId := #[]) :
    g.evalLayer1CopyChain { o with status := { o.status with harnessed := b } } ignoreDurationFor =
      g.evalLayer1CopyChain o ignoreDurationFor := by
  rfl

/-- CR 701.64b / CR 613.2a / CR 707.2: Toggling `o.status.harnessed` leaves Layer 1a
unmasked copiable values and timestamp unchanged. -/
theorem unmaskedCopiableValuesWithTs_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.unmaskedCopiableValuesWithTs { o with status := { o.status with harnessed := b } } =
      g.unmaskedCopiableValuesWithTs o := by
  unfold unmaskedCopiableValuesWithTs
  rw [objectEntryTimestamp_harnessed_indep]
  rfl

/-- CR 701.64b / CR 613.2a / CR 707.2: Toggling `o.status.harnessed` leaves Layer 1a
unmasked copiable values unchanged. -/
theorem unmaskedCopiableValues_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.unmaskedCopiableValues { o with status := { o.status with harnessed := b } } =
      g.unmaskedCopiableValues o := by
  rfl

/-- CR 701.64b / CR 613.2a–c / CR 707.2: Toggling `o.status.harnessed` leaves Layer 1
copiable values (including Layer 1b face-down masking) and timestamp unchanged. -/
theorem copiableValuesWithTs_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.copiableValuesWithTs { o with status := { o.status with harnessed := b } } =
      g.copiableValuesWithTs o := by
  unfold copiableValuesWithTs
  rw [objectEntryTimestamp_harnessed_indep, unmaskedCopiableValuesWithTs_harnessed_indep]
  rfl

/-- CR 701.64b / CR 613.2a–c / CR 707.2: Toggling `o.status.harnessed` leaves Layer 1
copiable values unchanged. -/
theorem copiableValues_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.copiableValues { o with status := { o.status with harnessed := b } } =
      g.copiableValues o := by
  rfl

/-- CR 701.64b / CR 613.2a / CR 707.2: Toggling `o.status.harnessed` leaves
`activeLayer1CopyChain` and `isCopyObject` unchanged. -/
theorem activeLayer1CopyChain_harnessed_indep (g : Game) (o : GameObject) (b : Bool)
    (ignoreDurationFor : Array EffectId := #[]) :
    g.activeLayer1CopyChain { o with status := { o.status with harnessed := b } } ignoreDurationFor =
      g.activeLayer1CopyChain o ignoreDurationFor := by
  rfl

theorem isCopyObject_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.isCopyObject { o with status := { o.status with harnessed := b } } =
      g.isCopyObject o := by
  rfl

/-! ### Composable Tier-A Suspect Copiable-Value Independence Lemmas (CR 701.60b) -/

private theorem objectEntryTimestamp_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.objectEntryTimestamp { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.objectEntryTimestamp o := by
  unfold objectEntryTimestamp
  cases o.isLkiSnapshot
  · cases g.findObject? o.id <;> rfl
  · rfl

private theorem evalLayer1CopyChain_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) (ignoreDurationFor : Array EffectId := #[]) :
    g.evalLayer1CopyChain
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } }
        ignoreDurationFor =
      g.evalLayer1CopyChain o ignoreDurationFor := by
  rfl

/-- CR 701.60b / CR 613.2a / CR 707.2: Toggling `o.status.suspected` and
`o.status.suspectedEventIdx` leaves Layer 1a unmasked copiable values and timestamp unchanged. -/
theorem unmaskedCopiableValuesWithTs_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.unmaskedCopiableValuesWithTs
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.unmaskedCopiableValuesWithTs o := by
  unfold unmaskedCopiableValuesWithTs
  rw [objectEntryTimestamp_suspected_indep]
  rfl

/-- CR 701.60b / CR 613.2a / CR 707.2: Toggling `o.status.suspected` and
`o.status.suspectedEventIdx` leaves Layer 1a unmasked copiable values unchanged. -/
theorem unmaskedCopiableValues_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.unmaskedCopiableValues
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.unmaskedCopiableValues o := by
  rfl

/-- CR 701.60b / CR 613.2a–c / CR 707.2: Toggling `o.status.suspected` and
`o.status.suspectedEventIdx` leaves Layer 1 copiable values (including Layer 1b face-down masking)
and timestamp unchanged. -/
theorem copiableValuesWithTs_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.copiableValuesWithTs
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.copiableValuesWithTs o := by
  unfold copiableValuesWithTs
  rw [objectEntryTimestamp_suspected_indep, unmaskedCopiableValuesWithTs_suspected_indep]
  rfl

/-- CR 701.60b / CR 613.2a–c / CR 707.2: Toggling `o.status.suspected` and
`o.status.suspectedEventIdx` leaves Layer 1 copiable values unchanged. -/
theorem copiableValues_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.copiableValues
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.copiableValues o := by
  rfl

/-- CR 701.60b / CR 613.2a / CR 707.2: Toggling `o.status.suspected` and
`o.status.suspectedEventIdx` leaves `activeLayer1CopyChain` and `isCopyObject` unchanged. -/
theorem activeLayer1CopyChain_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) (ignoreDurationFor : Array EffectId := #[]) :
    g.activeLayer1CopyChain
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } }
        ignoreDurationFor =
      g.activeLayer1CopyChain o ignoreDurationFor := by
  rfl

theorem isCopyObject_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.isCopyObject
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.isCopyObject o := by
  rfl

/-- CR 202.3 / 708.2a / 709.5 / 712.6d / 713.5c: Mana value of a non-stack object
computed purely from Layer 1 copiable values (no `{X}` stack substitution and no
Layer 4+ recursion), shared by Layer 4 predicate evaluation (`evalObjPredL4`) and
full `objectManaValue`. -/
def nonStackManaValue (g : Game) (o : GameObject) : Nat :=
  if isFaceDownMasked o || isFaceDownExiled o then 0
  else if o.zone == .battlefield && o.meldCards.isSome && !g.isCopyObject o then
    match o.meldCards with
    | some (cardA, cardB) => cardA.manaCost.manaValue + cardB.manaCost.manaValue
    | none => 0
  else
    let cv := g.copiableValues o
    if o.zone == .battlefield && cv.isRoomCard then
      let leftMv := if o.status.leftDoorUnlocked then cv.manaCost.manaValue else 0
      let rightMv :=
        if o.status.rightDoorUnlocked then (cv.splitFace.map (·.manaCost.manaValue)).getD 0
        else 0
      leftMv + rightMv
    else
      let mc :=
        if !g.isCopyObject o && cv.manaCost.symbols.isEmpty && !cv.isLand && !cv.isModalDfc &&
            (o.status.transformed ||
              (o.printed.isToken && cv.otherFace.any (fun f => !f.manaCost.symbols.isEmpty))) then
          (cv.otherFace.map (·.manaCost)).getD cv.manaCost
        else cv.manaCost
      let splitExtra :=
        if o.zone != .stack && !o.isLkiSnapshot then
          (cv.splitFace.map (·.manaCost.manaValue)).getD 0
        else 0
      mc.manaValue + splitExtra

end Game
end Mtg.Engine
