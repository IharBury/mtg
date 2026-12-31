import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.Layers.CombatQueries

/-!
# Enters-the-Battlefield Replacement Effects (CR 614.1c / 614.12 / 616.1a–g)

Evaluates self-replacements, control/copy/transform ETB replacements, non-cast
Aura host selection (CR 303.4f–g), enters-tapped and as-enters choices, and
CR 616.1g contained counter-putting replacements in a single loop.
-/

namespace Mtg.Engine
namespace Game

/-- True when printed card face `c` has the instant or sorcery card type on its
face (or on any non-Room split half, CR 709.4 / 709.4c), and therefore cannot enter the
battlefield face up or become a token (CR 304.4 / 307.4 / 400.4a / 111.5). -/
def cardFaceIsInstantOrSorcery (c : CardDef) : Bool :=
  c.isInstantOrSorcery ||
    (!c.isRoomCard && c.splitFaces.any (fun sf => sf.types.any CardType.isInstantOrSorcery))

/-- CR 304.4 / 307.4 / 400.4a / 701.27j / 701.28h / 712.11b: Pure predicate deciding
whether entering candidate `cur` must stay in its previous zone (or move to its
owner's graveyard from the stack) as an instant or sorcery once no earlier-tier
control, copy, or `.entersBackFaceUp` replacement remains pending. -/
def etbBlockedAsInstantOrSorcery (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId) : Bool :=
  !cur.status.faceDown && cardFaceIsInstantOrSorcery cur.printed &&
    !(specs.any (fun s => !curApplied.contains s.id &&
      (s.tier.rank < ReplacementTier.auraHost.rank || s.id.kind == .entersBackFaceUp)))

/-- True when card face `c` is a nonmodal (transforming) double-faced card eligible to enter
back-face-up via CR 616.1d `.entersBackFaceUp` replacement effects (self, daybound/night,
battlefield static replacements, or active continuous effects). Modal double-faced cards and
single-faced cards cannot be flipped onto the battlefield by `.entersBackFaceUp` replacements;
their back face only enters when explicitly played or cast as that face (`forceBackFace := true`). -/
def canEnterTransformedFace (c : CardDef) : Bool :=
  !c.isModalDfc && c.otherFace.isSome

/-- When `printed` is an eligible nonmodal double-faced card (`canEnterTransformedFace printed`)
and an applicable CR 616.1d `.entersBackFaceUp` replacement exists in `g` for an object entering
under `controller` (optionally with existing `id?`), returns `some back` (the back face that
will be exposed on entry). Returns `none` when no flip occurs (single-faced card, modal DFC, or
no applicable `.entersBackFaceUp` replacement), cleanly distinguishing "no flip" (`none`) from
"flips to an instant or sorcery back face" (`some back` with `cardFaceIsInstantOrSorcery back`). -/
def enteringBackFaceUpTarget? (g : Game) (printed : CardDef) (controller : PlayerId)
    (id? : Option ObjectId := none) : Option CardDef :=
  if !canEnterTransformedFace printed then none
  else
    match printed.otherFace with
    | none => none
    | some back =>
      let probeId : ObjectId := id?.getD ⟨g.nextObjectId⟩
      let probe : GameObject := {
        id := probeId
        printed := printed
        owner := controller
        controller := some controller
        defaultController := some controller
        zone := .battlefield
      }
      let board := g.putObject probe
      let selfRep :=
        printed.staticAbilities.any fun
          | .replacement cond? spec =>
            cond?.all (fun c => board.evalStaticCondFull probe controller c (fun _ => true)) &&
              spec.flatten.any fun | .entersBackFaceUp .self => true | _ => false
          | _ => false
      let dayboundNight := printed.daybound && g.isNight
      let bfRep :=
        g.battlefield.any fun src =>
          src.id != probeId &&
            let srcCtrl := (board.controllerOf src).getD src.owner
            (board.staticAbilities src).any fun
              | .replacement cond? spec =>
                cond?.all (fun c => board.evalStaticCondFull src srcCtrl c (fun _ => true)) &&
                  spec.flatten.any fun
                    | .entersBackFaceUp (.matching sc) =>
                      board.matchesStaticScopeFull src srcCtrl probe sc
                    | _ => false
              | _ => false
      let effRep :=
        g.activeEffects.any fun (_, eff) =>
          match eff with
          | .replacement spec d =>
            g.durationActive d &&
              match spec.kind with
              | .entersBackFaceUp tid => tid.isNone || (id?.isSome && tid == id?)
              | _ => false
          | _ => false
      if selfRep || dayboundNight || bfRep || effRep then some back else none

/-- The card face that will be exposed when an object printed as `printed` enters the battlefield
under `controller` (optionally with existing `id?`) after any applicable CR 616.1d
`.entersBackFaceUp` replacement: `back` when `enteringBackFaceUpTarget?` returns `some back`,
otherwise `printed`. -/
def effectiveEnteringFace (g : Game) (printed : CardDef) (controller : PlayerId)
    (id? : Option ObjectId := none) : CardDef :=
  (g.enteringBackFaceUpTarget? printed controller id?).getD printed

/-- True when a CR 616.1c copy replacement effect in `g` could change the entering face of an
object with `printed` under `controller` (optionally with existing `id?`) to a non-instant/non-sorcery
face before CR 304.4 / 307.4 rejection runs: either a self `.asEntersMayCopy` /
`.asEntersExileTwoCopyAndCounters` ability on `printed`, or an active `.entersAsCopy` continuous
effect matching `id?` (or wildcard `none`) whose effective entering face is not an instant or
sorcery. -/
def hasEnteringCopyReplacement (g : Game) (printed : CardDef) (controller : PlayerId)
    (id? : Option ObjectId := none) : Bool :=
  let selfCopy :=
    printed.staticAbilities.any fun
      | .replacement _ spec =>
        spec.flatten.any fun
          | .asEntersMayCopy .. | .asEntersExileTwoCopyAndCounters .. => true
          | _ => false
      | _ => false
  let effCopy :=
    g.activeEffects.any fun (_, eff) =>
      match eff with
      | .replacement spec d =>
        g.durationActive d &&
          match spec.kind with
          | .entersAsCopy tid template =>
            !cardFaceIsInstantOrSorcery (g.effectiveEnteringFace template controller id?) &&
              (tid.isNone || (id?.isSome && tid == id?))
          | _ => false
      | _ => false
  selfCopy || effCopy

/-- Result of applying CR 616.1a–g enters-the-battlefield replacement effects
to a permanent or token about to enter the battlefield. -/
structure EtbReplacementResult where
  candidate : GameObject
  entersWith : CounterBag := #[]
  weaverBonus : Nat := 0
  applied : Array ReplacementId := #[]
  cause : Option EventCause := none
  choice? : Option (PlayerId × Array ReplacementId) := none
  /-- `(originalPrinted, copyCard)` when Cursed Mirror enters as a copy of a
  creature with haste until end of turn (CR 614.1c / 614.12 / Ruling 1015). -/
  tempCopyUntilEot : Option (CardDef × CardDef) := none
  /-- True when a non-cast Aura could not legally enchant any object on the
  battlefield and therefore stays in its origin zone (CR 303.4f–g). -/
  stayInOriginNoAuraHost : Bool := false
  /-- True when an instant or sorcery (single-faced, split, kindred/multi-type,
  or double-faced card or copy) would enter the battlefield face up and therefore
  stays in its previous zone (or goes to its owner's graveyard from the stack per
  CR 701.27j / 701.28h / 712.11b / 608.2n) (CR 304.4 / 307.4 / 400.4a). -/
  stayInOriginInstantOrSorcery : Bool := false
  /-- True when a non-double-faced card is instructed to enter the battlefield
  transformed or converted and therefore stays in its origin zone (CR 712.11a). -/
  stayInOriginNotDfc : Bool := false
  /-- True when Riot (CR 702.136a) chose haste as this permanent entered, installing
  an indefinite Layer-6 haste grant on arrival. -/
  riotHaste : Bool := false
  /-- Graveyard card `ObjectId` copied on entry when a CR 603.12 reflexive trigger
  should exile that card upon arrival (e.g. Superior Spider-Man). -/
  exileCopiedTarget : Option ObjectId := none
  /-- Permanents whose counters are all removed as this permanent enters
  (CR 614.1c, e.g. Sin, Unending Cataclysm). -/
  removeAllCountersTargets : Array ObjectId := #[]
  /-- Cards exiled as this permanent enters, paired with whether to link them via `exiledBy`
  (CR 614.1c, e.g. Mimeoplasm, Revered One). -/
  exileCardsOnEnter : Array (ObjectId × Bool) := #[]
  /-- Cards discarded as this permanent enters (CR 614.1c, e.g. Indominus Rex, Alpha). -/
  discardCardsOnEnter : Array ObjectId := #[]
  /-- Candidate keyword counter kinds checked against each discarded card's known characteristics (CR 701.9c). -/
  discardKeywordPool : Array CounterKind := #[]
  /-- True when chosen as-enters discards must execute before finalizing `rawCounters` and battlefield arrival. -/
  needsPreEnterDiscards : Bool := false
  /-- Creature type chosen as this permanent enters for MB2 playtest Buddy list (CR 614.1c / 616.1e). -/
  buddyListSub? : Option CardSubtype := none
  /-- Indefinite Layer-6 keywords granted on entry (e.g. Voidpouncer kicked haste, Corrupted Shapeshifter). -/
  entersKeywords : Array KeywordAbility := #[]
  /-- Indefinite Layer-4 subtypes added on entry in addition to other types (e.g. Master Biomancer). -/
  entersSubtypes : Array CardSubtype := #[]
  /-- Indefinite Layer-4 types added on entry in addition to other types (e.g. Displaced Dinosaurs). -/
  entersTypes : Array CardType := #[]
  /-- Indefinite Layer-1 copiable base P/T & keyword set on entry (e.g. Corrupted Shapeshifter, CR 707.2 / MH3 rulings 10183 & 10203). -/
  entersBasePt? : Option (Int × Int × KeywordAbility) := none
  /-- Indefinite Layer-7b base P/T set on entry without Layer-1 copy (e.g. Displaced Dinosaurs 7/7). -/
  entersBasePtOnly? : Option (Int × Int) := none
  /-- Player counters given on entry (e.g. Mariposa Military Base: may enter tapped to get 2 rad counters). -/
  playerCountersOnEnter : Array (PlayerId × CounterKind × Nat) := #[]
  /-- Saved `(loopState, applied)` snapshot when `choice?.isSome` so resuming the entry
  preserves already-applied CR 616.1a–f modifications even if a subsequent replacement
  cost removes their source from the battlefield. -/
  etbResume? : Option (EtbLoopState × Array ReplacementId) := none

/-- Run the CR 616.1a–g replacement loop for `candidate` about to enter the
battlefield (CR 614.1c / 614.12 / 614.15 / 616.1):
- `616.1a` (`self`): self-replacement effects of a resolving spell or ability (CR 614.15).
- `616.1b` (`control`): `entersUnderControl`.
- `616.1c` (`copy`): `entersAsCopy`, `entersAsCopyCreatureUntilEot` / `declineEntersAsCopy`.
- `616.1d` (`backFaceUp`): `entersBackFaceUp` (including daybound entering
  transformed when `g.isNight`, CR 702.145b).
- `303.4f–g` (`auraHost`): non-cast Aura host selection.
- `616.1e` (`other`): `entersTappedSelf`, `entersUntappedPayLife` /
  `entersTappedDeclinePayLife`, `entersUntappedBehold` / `entersTappedDeclineBehold`,
  `asEntersChoose*`, `entersWithCountersSelf` (loyalty, printed +1/+1, X +1/+1,
  indestructible, shield, hope-per-creature, Saga lore), and
  `entersWithExtraCounters` (including Arwen, Weaver of Hope,
  `othersEnterWithPlusOneEqualToughness`).
- `616.1g`: unified contained counter-putting replacements via
  `replaceCountersPutChoice` once per `CounterKind` on the combined entering
  counter bag after CR 616.1a–f modifications. -/
-- `EtbLoopState` is defined in `Mtg.Engine.Game.Event.Tasks` so `WorkStep` can carry it
-- across CR 616.1 pause/resume boundaries.

private def etbChoosableCardTypes : Array CardType :=
  #[.creature, .artifact, .battle, .enchantment, .instant, .kindred, .land, .planeswalker, .sorcery]

private def etbChoosableBasicLandTypes : Array CardSubtype :=
  #[.plains, .island, .swamp, .mountain, .forest]

private def valUsesManaSpent : ValueExpr → Bool
  | .manaSpent .. => true
  | .binary _ a b => valUsesManaSpent a || valUsesManaSpent b
  | _ => false
termination_by v => sizeOf v

private def condUsesCastPred : Condition → Bool
  | .castPred _ => true
  | .forAll .this .wasCast => true
  | .cmp _ a b => valUsesManaSpent a || valUsesManaSpent b
  | .not c => condUsesCastPred c
  | .all cs | .any cs => cs.attach.any (fun ⟨c, _⟩ => condUsesCastPred c)
  | _ => false
termination_by c => sizeOf c

/-- Whether a `LayerEffect` is a CR 400.7a characteristic-changing continuous effect
(Layer 3 text/name change such as *Artificial Evolution*, Layer 4 type change, or Layer 5
color change) that continues to apply from a permanent spell on the stack to the permanent
that spell becomes as it enters the battlefield. -/
def isStackTransferableCharEffect : LayerEffect → Bool
  | .text _ | .setName _ | .types .. | .colors .. => true
  | _ => false

/-- Remap active CR 400.7a characteristic-changing continuous effects targeting the resolving
stack spell `originStackId?` onto the entering candidate `cur.id` so CR 614.12 ETB
replacement lookahead sees the characteristics the permanent will have as it enters. -/
def mkEtbStackCharBoard (g board : Game) (cur : GameObject)
    (originStackId? : Option ObjectId) : Game :=
  match originStackId? with
  | none => board
  | some stackId =>
    let hasStackChar := g.activeEffects.any fun (_, eff) =>
      match eff with
      | .layered (.objects ids) le dur =>
        ids.contains stackId && g.durationActive dur && isStackTransferableCharEffect le
      | _ => false
    if !hasStackChar then board
    else
      let remapStackDur (dur : EffectDuration) : EffectDuration :=
        match dur with
        | .whileInZone sid .stack => if sid == stackId then .indefinite else dur
        | other => other
      let mapped := board.activeEffects.map fun (eid, eff) =>
        match eff with
        | .layered (.objects ids) le dur =>
          if ids.contains stackId && g.durationActive dur && isStackTransferableCharEffect le then
            let ids' := if ids.contains cur.id then ids else ids.push cur.id
            (eid, .layered (.objects ids') le (remapStackDur dur))
          else (eid, eff)
        | _ => (eid, eff)
      let extra := g.activeEffects.filterMap fun (eid, eff) =>
        if mapped.any (·.1 == eid) then none
        else
          match eff with
          | .layered (.objects ids) le dur =>
            if ids.contains stackId && g.durationActive dur && isStackTransferableCharEffect le then
              let ids' := if ids.contains cur.id then ids else ids.push cur.id
              some (eid, .layered (.objects ids') le (remapStackDur dur))
            else none
          | _ => none
      { board with activeEffects := mapped ++ extra }

/-- Build a Layer-6 lookahead `Game` for ETB keywords whose stack-spell grants transfer across
the CR 400.7a–b stack-to-battlefield boundary (`Bloodthirst N/X` CR 702.54a–b, `Unleash` CR 702.98a,
`Ravenous` CR 702.156a, `Amplify N` CR 702.38a). Uses pre-entry `g` (not `board`) for static spell grants so the entering
permanent cannot grant the keyword to its own stack spell, while preserving original CR 613.7a–b timestamps. -/
def mkEtbStackKeywordBoard (g board : Game) (cur : GameObject)
    (originStackId? : Option ObjectId) (kwPred : KeywordAbility → Bool) : Game :=
  match originStackId? with
  | none => board
  | some stackId =>
    let hasStackL6 := g.activeEffects.any fun (_, eff) =>
      match eff with
      | .layered (.objects ids) (.abilities ab _) dur =>
        ids.contains stackId && g.durationActive dur &&
          ab.keywords.any kwPred
      | _ => false
    let stackStaticKw : Array (ObjectId × KeywordAbility × (Nat × Nat)) :=
      match g.findObject? stackId with
      | some stackObj =>
        let caster := stackObj.controller.getD stackObj.owner
        (g.staticSpellKeywordGrantsWithTs caster stackObj).filterMap
          (fun (srcId, kw, ts, gainAsYouCast) =>
            if !gainAsYouCast && kwPred kw then some (srcId, kw, ts) else none)
      | none => #[]
    if !hasStackL6 && stackStaticKw.isEmpty then board
    else
      let remapStackDur (dur : EffectDuration) : EffectDuration :=
        match dur with
        | .whileInZone sid .stack => if sid == stackId then .indefinite else dur
        | other => other
      let mapped := board.activeEffects.map fun (eid, eff) =>
        match eff with
        | .layered (.objects ids) (.abilities ab rem) dur =>
          if ids.contains stackId && g.durationActive dur &&
              ab.keywords.any kwPred then
            let ids' := if ids.contains cur.id then ids else ids.push cur.id
            (eid, .layered (.objects ids') (.abilities ab rem) (remapStackDur dur))
          else (eid, eff)
        | _ => (eid, eff)
      let extra := g.activeEffects.filterMap fun (eid, eff) =>
        if mapped.any (·.1 == eid) then none
        else
          match eff with
          | .layered (.objects ids) (.abilities ab rem) dur =>
            if ids.contains stackId && g.durationActive dur &&
                ab.keywords.any kwPred then
              let origPos := (g.activeEffects.findIdx? (·.1 == eid)).getD 0
              let origTs := ab.timestampOverride?.getD (g.effectTimestamp eid origPos)
              let ids' := if ids.contains cur.id then ids else ids.push cur.id
              some (eid, .layered (.objects ids')
                (.abilities { ab with timestampOverride? := some origTs } rem)
                (remapStackDur dur))
            else none
          | _ => none
      let baseEffs := mapped ++ extra
      let withStatic := Id.run do
        let mut acc := baseEffs
        let mut nextId := g.nextEffectId
        for (_, kw, ts) in stackStaticKw do
          acc := acc.push
            (⟨nextId⟩,
              .layered (.objects #[cur.id])
                (.abilities { keywords := #[kw], timestampOverride? := some ts } .none)
                .indefinite)
          nextId := nextId + 1
        return acc
      { board with activeEffects := withStatic }

/-- Collect CR 616.1e / 614.12 interactive enters-tapped-unless-pay and
"As ~ enters, choose ..." printed self-replacement candidates. -/
@[noinline] def collectEtbSelfInteractive (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (flatSelfReps : Array StaticReplacementSpec)
    (curApplied curOrder : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (coEnteringIds : Array ObjectId)
    (specs : Array ReplacementSpec)
    (escapeFlatIndices : Array Nat := #[]) :
    Array ReplacementSpec := Id.run do
  let mut specs := specs
  let mut pushedInteractive616e : Bool := false
  -- 616.1e / CR 310.9a & 310.12a: As a battle enters, its controller chooses a protector:
  -- a living opponent for a Siege (CR 310.12a), or its controller if it has no battle type (CR 310.9a).
  if !pushedInteractive616e && !cur.status.faceDown &&
      board.isBattle curBf && cur.status.protector.isNone &&
      !curApplied.any (fun rid =>
        rid.object == some cur.id &&
          match rid.kind with | .asEntersChooseProtector _ => true | _ => false) then
    if board.hasSubtype curBf .siege then
      let opps := board.livingOpponents ctrl
      if !opps.isEmpty then
        pushedInteractive616e := true
        for opp in opps do
          specs := specs.push {
            id := { kind := .asEntersChooseProtector opp.id, object := some cur.id, player := some ctrl }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .asEntersChooseProtector cur.id opp.id
          }
    else if board.stillInGame ctrl then
      pushedInteractive616e := true
      specs := specs.push {
        id := { kind := .asEntersChooseProtector ctrl, object := some cur.id, player := some ctrl }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .asEntersChooseProtector cur.id ctrl
      }
  -- 616.1e / 614.12: "As ~ enters, choose a basic land type" precedes "Then you may pay 2 life"
  -- (e.g. Multiversal Passage).
  for sp in flatSelfReps do
    if !pushedInteractive616e then
      match sp with
      | .asEntersChoose .basicLandType =>
        if cur.status.chosenBasicLandType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseBasicLandType _ => true | _ => false) then
          pushedInteractive616e := true
          for sub in etbChoosableBasicLandTypes do
            specs := specs.push {
              id := { kind := .asEntersChooseBasicLandType sub, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseBasicLandType cur.id sub
            }
      | _ => pure ()
  -- 616.1e / 614.12: interactive pay-life / behold / reveal / may-enter-tapped-get-counters replacements
  for sp in flatSelfReps do
    match sp with
    | .mayEnterTappedGetCounters k n =>
      if !pushedInteractive616e then
        let idAccept : ReplacementId :=
          { kind := .mayEnterTappedGetCounters, object := some cur.id, player := some ctrl, counterKind := some k }
        let idDecline : ReplacementId :=
          { kind := .declineMayEnterTappedGetCounters, object := some cur.id, player := some ctrl }
        if !curApplied.contains idAccept && !curApplied.contains idDecline then
          pushedInteractive616e := true
          specs := specs.push {
            id := idAccept
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .mayEnterTappedGetCounters cur.id k n
          }
          specs := specs.push {
            id := idDecline
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .declineMayEnterTappedGetCounters cur.id
          }
    | .entersTappedUnlessPay cost unlessCond? =>
      let condAlreadyMet := unlessCond?.any (fun c => board.evalStaticCondFull curBf ctrl c)
      if !pushedInteractive616e && !condAlreadyMet then
        if let some n := cost.items.findSome? (fun | .payLife (.const k) => some k.toNat | _ => none) then
          let idPay : ReplacementId :=
            { kind := .entersUntappedPayLife n, object := some cur.id, player := some ctrl }
          let idTap : ReplacementId :=
            { kind := .entersTappedDeclinePayLife, object := some cur.id, player := some ctrl }
          if !curApplied.contains idPay && !curApplied.contains idTap then
            pushedInteractive616e := true
            let canPay :=
              n == 0 ||
                ((g.findPlayer? ctrl).any (fun pl => decide (pl.life ≥ (n : Int))) &&
                  !g.playerCantLoseLife ctrl)
            if canPay || curOrder.contains idPay then
              specs := specs.push {
                id := idPay
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .entersUntappedPayLife cur.id n
              }
            specs := specs.push {
              id := idTap
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersTappedDeclinePayLife cur.id
            }
        else if let some sub := cost.items.findSome? (fun | .behold s => some s | _ => none) then
          let idTap : ReplacementId :=
            { kind := .entersTappedDeclineBehold, object := some cur.id, player := some ctrl }
          let beheldAlready :=
            curApplied.contains idTap ||
              curApplied.any (fun rid =>
                rid.object == some cur.id &&
                  match rid.kind with
                  | .entersUntappedBehold _ _ => true
                  | _ => false)
          if !beheldAlready then
            pushedInteractive616e := true
            let bfMatches :=
              (board.permanentsOf ctrl).filter (fun o => preBfOk o && board.hasSubtype o sub)
            let handMatches :=
              (((g.findPlayer? ctrl).map (·.hand)).getD #[]).filterMap (fun hid =>
                if hid == cur.id then none
                else
                  match g.findObject? hid with
                  | some ho => if isDiscardableCard ho && board.hasSubtype ho sub then some ho else none
                  | none => none)
            for bo in bfMatches ++ handMatches do
              let idBehold : ReplacementId :=
                { kind := .entersUntappedBehold bo.id sub, object := some cur.id, player := some ctrl }
              specs := specs.push {
                id := idBehold
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .entersUntappedBehold cur.id bo.id sub
              }
            specs := specs.push {
              id := idTap
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersTappedDeclineBehold cur.id
            }
        else if let some pred := cost.items.findSome? (fun | .reveal _ p => some p | _ => none) then
          let idTap : ReplacementId :=
            { kind := .entersTappedDeclineRevealHand, object := some cur.id, player := some ctrl }
          let revealedAlready :=
            curApplied.contains idTap ||
              curApplied.any (fun rid =>
                rid.object == some cur.id &&
                  match rid.kind with
                  | .entersUntappedRevealHand _ => true
                  | _ => false)
          if !revealedAlready then
            pushedInteractive616e := true
            let handMatches :=
              (((g.findPlayer? ctrl).map (·.hand)).getD #[]).filterMap (fun hid =>
                if hid == cur.id || originStackId? == some hid || coEnteringIds.contains hid then none
                else
                  match g.findObject? hid with
                  | some ho =>
                    if isDiscardableCard ho && board.evalStaticPredFull curBf ctrl ho pred then some ho
                    else none
                  | none => none)
            for ho in handMatches do
              let idRev : ReplacementId :=
                { kind := .entersUntappedRevealHand ho.id, object := some cur.id, player := some ctrl }
              specs := specs.push {
                id := idRev
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .entersUntappedRevealHand cur.id ho.id
              }
            specs := specs.push {
              id := idTap
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersTappedDeclineRevealHand cur.id
            }
    | _ => pure ()
  -- 616.1e / CR 702.138c: `"escapes/enters with your choice of [counter1] or [counter2]"` (Tizerus Charger)
  if !pushedInteractive616e && !cur.status.faceDown then
    let mut chosenCtrInstIdx : Nat := 0
    let mut repIdx : Nat := 0
    for sp in flatSelfReps do
      if let .entersWithChosenCounter opts := sp then
        let instIdx := chosenCtrInstIdx
        chosenCtrInstIdx := chosenCtrInstIdx + 1
        let isEsc := escapeFlatIndices.contains repIdx
        if !pushedInteractive616e && !opts.isEmpty &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with
                | .entersWithChosenCounter i _ _ => i == instIdx
                | _ => false) then
          pushedInteractive616e := true
          for (k, amtExpr) in opts do
            let cnt := (board.evalStaticValFull curBf ctrl amtExpr preBfOk).toNat
            specs := specs.push {
              id := { kind := .entersWithChosenCounter instIdx k isEsc, object := some cur.id, player := some ctrl, counterKind := some k }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersWithChosenCounter cur.id instIdx k cnt isEsc
            }
      repIdx := repIdx + 1
  -- 616.1e / CR 113.2c / 702.82a–c: Each Devour N / Devour land N / Devour Food N instance is an
  -- independent replacement effect; a permanent sacrificed for one instance is not sacrificed for another.
  if !pushedInteractive616e && !cur.status.faceDown then
    -- kindTag: 0 = creature, 1 = land, 2 = Food
    let devourSpecs : Array (Nat × Nat) :=
      (board.devourValues curBf).map (0, ·) ++
        (board.devourLandValues curBf).map (1, ·) ++
        (board.devourFoodValues curBf).map (2, ·)
    let mut instIdx := 0
    for (devourKind, devourN) in devourSpecs do
      if !pushedInteractive616e then
        let idDone : ReplacementId := { kind := .devourDone instIdx, object := some cur.id, player := some ctrl }
        if !curApplied.contains idDone then
          let eligiblePerms :=
            (board.permanentsOf ctrl).filter fun o =>
              preBfOk o && o.id != cur.id &&
                (match devourKind with
                 | 1 => board.isLand o
                 | 2 => board.hasSubtype o .food
                 | _ => board.isCreature o) &&
                !board.cantSacrificeObject ctrl o &&
                !curApplied.any (fun rid =>
                  rid.object == some cur.id &&
                    match rid.kind with | .devourSacrifice _ sid => sid == o.id | _ => false)
          let devouredForThisInst :=
            curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .devourSacrifice i _ => i == instIdx | _ => false)
          if !eligiblePerms.isEmpty || devouredForThisInst then
            pushedInteractive616e := true
            for o in eligiblePerms do
              specs := specs.push {
                id := { kind := .devourSacrifice instIdx o.id, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .devourSacrifice cur.id instIdx o.id
              }
            specs := specs.push {
              id := idDone
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .devourDone cur.id instIdx devourN
            }
      instIdx := instIdx + 1
  -- 616.1e / CR 702.136a–b: Each Riot instance lets the controller choose a +1/+1
  -- counter (unless +1/+1 counters can't be put on the entering permanent) or haste.
  if !pushedInteractive616e && !cur.status.faceDown then
    let riotCnt := board.riotCount curBf
    for instIdx in [0:riotCnt] do
      if !pushedInteractive616e then
        let idCounter : ReplacementId :=
          { kind := .riotPlusOneCounter instIdx, object := some cur.id, player := some ctrl }
        let idHaste : ReplacementId :=
          { kind := .riotHaste instIdx, object := some cur.id, player := some ctrl }
        if !curApplied.contains idCounter && !curApplied.contains idHaste then
          pushedInteractive616e := true
          if !board.cantPutCountersOn curBf .plusOnePlusOne 1 (entering := some curBf) then
            specs := specs.push {
              id := idCounter
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .riotPlusOneCounter cur.id instIdx
            }
          specs := specs.push {
            id := idHaste
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .riotHaste cur.id instIdx
          }
  -- 616.1e / CR 702.98a / 113.2c / 614.12 / 400.7a–b: Each Unleash instance lets the
  -- entering permanent's controller choose to have it enter with an additional +1/+1 counter
  -- (unless +1/+1 counters can't be put on it, CR 101.2). Evaluated outside `!cur.status.faceDown`
  -- because Layer 6 (`currentKeywords`) masks printed keywords on face-down permanents per
  -- CR 708.2a while honoring Layer 6 grants (including CR 400.7a–b stack spell grants) on top
  -- of face-down permanents.
  if !pushedInteractive616e then
    let unleashBoard := mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isUnleash
    let unleashCnt := unleashBoard.unleashCount curBf
    for instIdx in [0:unleashCnt] do
      if !pushedInteractive616e then
        let idCounter : ReplacementId :=
          { kind := .unleashPlusOneCounter instIdx, object := some cur.id, player := some ctrl }
        let idDecline : ReplacementId :=
          { kind := .unleashDecline instIdx, object := some cur.id, player := some ctrl }
        if !curApplied.contains idCounter && !curApplied.contains idDecline then
          pushedInteractive616e := true
          if !board.cantPutCountersOn curBf .plusOnePlusOne 1 (entering := some curBf) then
            specs := specs.push {
              id := idCounter
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .unleashPlusOneCounter cur.id instIdx
            }
          specs := specs.push {
            id := idDecline
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .unleashDecline cur.id instIdx
          }
  -- 616.1e / 614.12: interactive “As ~ enters, choose ...” printed ETB choices
  for sp in flatSelfReps do
    if !pushedInteractive616e then
      match sp with
      | .asEntersChoose .twoColors =>
        if cur.status.chosenColors.isColorless &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseTwoColors _ _ => true | _ => false) then
          pushedInteractive616e := true
          let pairs : Array (Color × Color) := #[
            (.white, .blue), (.white, .black), (.white, .red), (.white, .green),
            (.blue, .black), (.blue, .red), (.blue, .green),
            (.black, .red), (.black, .green), (.red, .green)
          ]
          for (c1, c2) in pairs do
            specs := specs.push {
              id := { kind := .asEntersChooseTwoColors c1 c2, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseTwoColors cur.id c1 c2
            }
      | .asEntersChoose .color =>
        if cur.status.chosenColor.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseColor _ => true | _ => false) then
          pushedInteractive616e := true
          for col in Color.all do
            specs := specs.push {
              id := { kind := .asEntersChooseColor col, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseColor cur.id col
            }
      | .asEntersChoose (.colorExcept excluded) =>
        if cur.status.chosenColor.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseColor _ => true | _ => false) then
          pushedInteractive616e := true
          for col in Color.all.filter (· != excluded) do
            specs := specs.push {
              id := { kind := .asEntersChooseColor col, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseColor cur.id col
            }
      | .asEntersChoose .creatureType =>
        if cur.status.chosenCreatureType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseCreatureType _ => true | _ => false) then
          pushedInteractive616e := true
          match curOrder.findSome? (fun rid =>
            if rid.object == some cur.id && rid.player == some ctrl then
              match rid.kind with
              | .asEntersChooseCreatureType sub => some (rid, sub)
              | _ => none
            else none) with
          | some (rid, sub) =>
            specs := specs.push {
              id := rid
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCreatureType cur.id sub
            }
          | none =>
            specs := specs.push {
              id := { kind := .asEntersChooseCreatureTypePrompt, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCreatureType cur.id .human
            }
      | .asEntersChoose (.creatureTypeOf allowed) =>
        if cur.status.chosenCreatureType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseCreatureType _ => true | _ => false) then
          pushedInteractive616e := true
          for sub in allowed do
            specs := specs.push {
              id := { kind := .asEntersChooseCreatureType sub, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCreatureType cur.id sub
            }
      | .asEntersChoose .planeswalkerType =>
        if cur.status.chosenPlaneswalkerType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChoosePlaneswalkerType _ => true | _ => false) then
          pushedInteractive616e := true
          match curOrder.findSome? (fun rid =>
            if rid.object == some cur.id then
              match rid.kind with
              | .asEntersChoosePlaneswalkerType sub => some (rid, sub)
              | _ => none
            else none) with
          | some (rid, sub) =>
            specs := specs.push {
              id := rid
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChoosePlaneswalkerType cur.id sub
            }
          | none =>
            specs := specs.push {
              id := { kind := .asEntersChoosePlaneswalkerTypePrompt, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChoosePlaneswalkerType cur.id (CardSubtype.ofName "Chandra")
            }
      | .asEntersChoose .player =>
        if cur.status.chosenPlayer.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChoosePlayer _ => true | _ => false) then
          let pls := board.livingPlayers
          if !pls.isEmpty then
            pushedInteractive616e := true
            for pl in pls do
              specs := specs.push {
                id := { kind := .asEntersChoosePlayer pl.id, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .asEntersChoosePlayer cur.id pl.id
              }
      | .asEntersChoose .twoPlayers =>
        if cur.status.chosenPlayer.isNone && cur.status.secondChosenPlayer.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseTwoPlayers _ _ => true | _ => false) then
          let pls := board.livingPlayers
          if pls.size ≥ 2 then
            pushedInteractive616e := true
            for h1 : i in [0:pls.size] do
              let p1 := pls[i]'h1.upper
              for h2 : j in [i + 1:pls.size] do
                let p2 := pls[j]'h2.upper
                specs := specs.push {
                  id := { kind := .asEntersChooseTwoPlayers p1.id p2.id, object := some cur.id, player := some ctrl }
                  source := some cur.id
                  controller := some ctrl
                  affectedPlayer := ctrl
                  kind := .asEntersChooseTwoPlayers cur.id p1.id p2.id
                }
      | .asEntersChoose .oddOrEven =>
        if cur.status.chosenOdd.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseOdd _ => true | _ => false) then
          pushedInteractive616e := true
          for odd in #[true, false] do
            specs := specs.push {
              id := { kind := .asEntersChooseOdd odd, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseOdd cur.id odd
            }
      | .asEntersChoose .nonlandCardName | .asEntersChoose (.anyCardName _) =>
        let isAnyCardName := match sp with | .asEntersChoose (.anyCardName _) => true | _ => false
        if cur.status.chosenName.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseCardName _ => true | _ => false) then
          pushedInteractive616e := true
          match curOrder.findSome? (fun rid =>
            if rid.object == some cur.id && rid.player == some ctrl then
              match rid.kind with
              | .asEntersChooseCardName nm => some (rid, nm)
              | _ => none
            else none) with
          | some (rid, nm) =>
            specs := specs.push {
              id := rid
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCardName cur.id nm
            }
          | none =>
            let promptKind : ReplacementEffectKind :=
              if isAnyCardName then .asEntersChooseAnyCardNamePrompt else .asEntersChooseCardNamePrompt
            specs := specs.push {
              id := { kind := promptKind, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCardName cur.id ""
            }
      | .asEntersChoose (.cardType allowed) =>
        if cur.status.chosenCardType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseCardType _ => true | _ => false) then
          pushedInteractive616e := true
          let choosable := if allowed.isEmpty then etbChoosableCardTypes else allowed
          for ct in choosable do
            specs := specs.push {
              id := { kind := .asEntersChooseCardType ct, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCardType cur.id ct
            }
      | .asEntersChoose (.cardTypeExcept excluded _) =>
        if cur.status.chosenCardType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseCardType _ => true | _ => false) then
          pushedInteractive616e := true
          for ct in etbChoosableCardTypes.filter (· != excluded) do
            specs := specs.push {
              id := { kind := .asEntersChooseCardType ct, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseCardType cur.id ct
            }
      | .asEntersChoose .sharedCraftCardType =>
        if cur.status.chosenCardType.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseCardType _ => true | _ => false) then
          let craftCards := cur.status.craftedWith.filterMap fun cid =>
            (board.findObject? cid).filter fun o => o.zone == .exile && !o.printed.isToken
          let sharedTypes := etbChoosableCardTypes.filter fun ct =>
            (craftCards.filter fun o => (board.types o).contains ct).size ≥ 2
          if !sharedTypes.isEmpty then
            pushedInteractive616e := true
            for ct in sharedTypes do
              specs := specs.push {
                id := { kind := .asEntersChooseCardType ct, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .asEntersChooseCardType cur.id ct
              }
      | .asEntersChoose (.namedAnchors anchors) =>
        if cur.status.chosenAnchor.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseAnchor _ => true | _ => false) then
          pushedInteractive616e := true
          for anch in anchors do
            specs := specs.push {
              id := { kind := .asEntersChooseAnchor anch, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseAnchor cur.id anch
            }
      | .asEntersChoose (.numberRange lo hi) =>
        if cur.status.chosenNumber.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseNumber _ => true | _ => false) then
          pushedInteractive616e := true
          for n in [lo : hi + 1] do
            let nv := Int.ofNat n
            specs := specs.push {
              id := { kind := .asEntersChooseNumber nv, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseNumber cur.id nv
            }
      | .asEntersChoose .anyNumber =>
        if cur.status.chosenNumber.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChooseNumber _ => true | _ => false) then
          pushedInteractive616e := true
          let mut nums : Array Int := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
          for bo in board.battlefield do
            if board.isCreature bo then
              let pw := board.power bo
              let tw := board.toughness bo
              if pw > 10 && !nums.contains pw then nums := nums.push pw
              if tw > 10 && !nums.contains tw then nums := nums.push tw
          for nv in nums do
            specs := specs.push {
              id := { kind := .asEntersChooseNumber nv, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChooseNumber cur.id nv
            }
      | .asEntersChoose .payAnyLife =>
        if cur.status.etbLifePaid.isNone &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersPayLife _ => true | _ => false) then
          pushedInteractive616e := true
          match curOrder.findSome? (fun rid =>
            if rid.object == some cur.id && rid.player == some ctrl then
              match rid.kind with
              | .asEntersPayLife amt => some (rid, amt)
              | _ => none
            else none) with
          | some (rid, amt) =>
            specs := specs.push {
              id := rid
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersPayLife cur.id amt
            }
          | none =>
            let canPayPositive :=
              !board.playerLifeTotalCantChange ctrl &&
                !board.playerCantLoseLife ctrl &&
                (board.findPlayer? ctrl).any (fun pl => pl.life > 0)
            if canPayPositive then
              specs := specs.push {
                id := { kind := .asEntersPayLifePrompt, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .asEntersPayLife cur.id 0
              }
            else
              specs := specs.push {
                id := { kind := .asEntersPayLife 0, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .asEntersPayLife cur.id 0
              }
      | .entersWithKeywords kws =>
        if !kws.isEmpty &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id && rid.kind == .entersWithKeywords) then
          specs := specs.push {
            id := { kind := .entersWithKeywords, object := some cur.id, player := some ctrl }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersWithKeywords cur.id kws
          }
      | .asEntersMayBounceForCounters flt kind cntExpr =>
        let alreadyDecided := curApplied.any (fun rid =>
          rid.player == some ctrl &&
            match rid.kind with
            | .asEntersBounceForCounters _ | .declineAsEntersBounceForCounters => true
            | _ => false)
        if !alreadyDecided then
          let env : EvalEnv := { controller := ctrl, sourceId := some cur.id }
          let cnt := (EvalExpr.evalValue board env cntExpr).toNat
          let preChosenBounce? := curOrder.findSome? fun rid =>
            if rid.player == some ctrl then
              match rid.kind with
              | .asEntersBounceForCounters bid => some (rid, bid)
              | _ => none
            else none
          match preChosenBounce? with
          | some (rid, bid) =>
            pushedInteractive616e := true
            specs := specs.push {
              id := rid
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersBounceForCounters cur.id bid kind cnt
            }
          | none =>
            let eligible := board.battlefield.filter fun o =>
              preBfOk o && o.id != cur.id && board.controlledBy o ctrl &&
                EvalExpr.evalObjectPred board env (.live o) flt.pred
            if !eligible.isEmpty then
              pushedInteractive616e := true
              for o in eligible do
                specs := specs.push {
                  id := { kind := .asEntersBounceForCounters o.id, object := some cur.id, player := some ctrl }
                  source := some cur.id
                  controller := some ctrl
                  affectedPlayer := ctrl
                  kind := .asEntersBounceForCounters cur.id o.id kind cnt
                }
              specs := specs.push {
                id := { kind := .declineAsEntersBounceForCounters, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .declineAsEntersBounceForCounters cur.id
              }
      | .asEntersChoosePtAndKeyword opts =>
        if !opts.isEmpty &&
            !curApplied.any (fun rid =>
              rid.object == some cur.id &&
                match rid.kind with | .asEntersChoosePtAndKeyword _ => true | _ => false) then
          pushedInteractive616e := true
          for h : idx in [0:opts.size] do
            let (p0, t0, kw) := opts[idx]'h.upper
            specs := specs.push {
              id := { kind := .asEntersChoosePtAndKeyword idx, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersChoosePtAndKeyword cur.id p0 t0 kw
            }
      | .entersRemovingAllCounters scope addKind mult =>
        let idDone : ReplacementId := { kind := .entersRemovingAllCounters #[], object := some cur.id, player := some ctrl }
        if !curApplied.contains idDone then
          let alreadyPicked : Array ObjectId := curApplied.foldl (fun acc rid =>
            if rid.object == some cur.id then
              match rid.kind with
              | .entersRemovingAllCounters ids => acc ++ ids
              | _ => acc
            else acc) #[]
          let env : EvalEnv := { controller := ctrl, sourceId := some cur.id }
          let eligible := board.battlefield.filter fun o =>
            preBfOk o && o.id != cur.id && o.status.hasCounters &&
              !alreadyPicked.contains o.id &&
              EvalExpr.evalObjectPred board env (.live o) scope.pred
          if !eligible.isEmpty || !alreadyPicked.isEmpty then
            pushedInteractive616e := true
            for o in eligible do
              specs := specs.push {
                id := { kind := .entersRemovingAllCounters #[o.id], object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .entersRemovingAllCounters cur.id scope addKind mult #[o.id]
              }
            specs := specs.push {
              id := idDone
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersRemovingAllCounters cur.id scope addKind mult #[]
            }
      | .entersExilingCardsForCounters zones pred maxCountExpr addKind perCard linkToSource =>
        let idDone : ReplacementId := { kind := .entersExilingCardsForCounters #[], object := some cur.id, player := some ctrl }
        if !curApplied.contains idDone then
          let alreadyPicked : Array ObjectId := curApplied.foldl (fun acc rid =>
            if rid.object == some cur.id then
              match rid.kind with
              | .entersExilingCardsForCounters ids => acc ++ ids
              | _ => acc
            else acc) #[]
          let xFromSpell : Nat :=
            ((cur.chosenX.orElse (fun _ => g.chosenXOf? cur.id)).orElse
              (fun _ => originStackId?.bind g.chosenXOf?)).getD 0
          let env : EvalEnv := { controller := ctrl, sourceId := some cur.id, chosenX := xFromSpell }
          let maxCards := (EvalExpr.evalValue board env maxCountExpr).toNat
          if maxCards > 0 then
            let eligible : Array GameObject :=
              if alreadyPicked.size ≥ maxCards then #[]
              else
                (EvalExpr.evalObjects board env (.inZones zones pred)).filterMap fun v =>
                  match v.live? with
                  | some o =>
                    if o.id != cur.id && !alreadyPicked.contains o.id then some o else none
                  | none => none
            if !eligible.isEmpty || !alreadyPicked.isEmpty then
              pushedInteractive616e := true
              for o in eligible do
                specs := specs.push {
                  id := { kind := .entersExilingCardsForCounters #[o.id], object := some cur.id, player := some ctrl }
                  source := some cur.id
                  controller := some ctrl
                  affectedPlayer := ctrl
                  kind := .entersExilingCardsForCounters cur.id addKind perCard linkToSource #[o.id]
                }
              specs := specs.push {
                id := idDone
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .entersExilingCardsForCounters cur.id addKind perCard linkToSource #[]
              }
      | .asEntersDiscardForKeywordCounters pred keywordCounters =>
        let idDone : ReplacementId :=
          { kind := .entersDiscardingForKeywordCounters #[], object := some cur.id, player := some ctrl }
        if !curApplied.contains idDone then
          let alreadyPicked : Array ObjectId := curApplied.foldl (fun acc rid =>
            if rid.object == some cur.id then
              match rid.kind with
              | .entersDiscardingForKeywordCounters ids => acc ++ ids
              | _ => acc
            else acc) #[]
          let eligible : Array GameObject :=
            (((g.findPlayer? ctrl).map (·.hand)).getD #[]).filterMap fun hid =>
              if hid == cur.id || originStackId? == some hid ||
                  coEnteringIds.contains hid || alreadyPicked.contains hid then
                none
              else
                match g.findObject? hid with
                | some ho =>
                  if isDiscardableCard ho && board.evalStaticPredFull curBf ctrl ho pred then some ho
                  else none
                | none => none
          if !eligible.isEmpty || !alreadyPicked.isEmpty then
            pushedInteractive616e := true
            for o in eligible do
              specs := specs.push {
                id := { kind := .entersDiscardingForKeywordCounters #[o.id], object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .entersDiscardingForKeywordCounters cur.id keywordCounters #[o.id]
              }
            specs := specs.push {
              id := idDone
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersDiscardingForKeywordCounters cur.id keywordCounters #[]
            }
      | _ => pure ()
  -- MB2 playtest Buddy list (CR 614.1c / 616.1e): "As this creature enters, if any of its
  -- creature types isn't on your buddy list, write one of them on your buddy list."
  if !pushedInteractive616e && !cur.status.faceDown &&
      !curApplied.any (fun rid =>
        rid.object == some cur.id &&
          match rid.kind with | .asEntersBuddyList _ => true | _ => false) then
    if (board.currentKeywords curBf).contains (.simple (.playtest .buddyList)) then
      let cSubs := (board.subtypes curBf).filter (·.isCreatureType)
      let curList := (board.findPlayer? ctrl).map (·.buddyList) |>.getD #[]
      let missing := cSubs.filter (!curList.contains ·)
      if !missing.isEmpty then
        pushedInteractive616e := true
        for sub in missing do
          specs := specs.push {
            id := { kind := .asEntersBuddyList sub, object := some cur.id, player := some ctrl }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .asEntersBuddyList cur.id sub
          }
  -- 616.1e / CR 702.38a–b / 113.2c / 614.12 / 400.7a–b: Each Amplify N instance is an
  -- independent static ETB replacement effect allowing the entering permanent's controller
  -- to reveal any number of cards from their hand that share a creature type with it
  -- (excluding this card and any other cards entering the battlefield at the same time),
  -- entering with N +1/+1 counters per revealed card. Evaluated outside `!cur.status.faceDown`
  -- because Layer 6 (`currentKeywords`) masks printed keywords on face-down permanents per
  -- CR 708.2a while honoring Layer-6 grants (including CR 400.7a–b stack spell grants).
  -- Placed after `asEntersChoose*` so any chosen creature type is already visible in Layer 4.
  if !pushedInteractive616e then
    let amplifyBoard := mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isAmplify
    let ampVals := amplifyBoard.amplifyValues curBf
    let mut instIdx := 0
    for amplifyN in ampVals do
      if !pushedInteractive616e then
        let idDone : ReplacementId :=
          { kind := .amplifyDone instIdx, object := some cur.id, player := some ctrl }
        if !curApplied.contains idDone then
          let pickedForThisInst : Array ObjectId :=
            curApplied.filterMap fun rid =>
              if rid.object == some cur.id then
                match rid.kind with
                | .amplifyReveal i cid => if i == instIdx then some cid else none
                | _ => none
              else none
          let eligibleCards : Array GameObject :=
            (((g.findPlayer? ctrl).map (·.hand)).getD #[]).filterMap fun hid =>
              if hid == cur.id || originStackId? == some hid ||
                  coEnteringIds.contains hid || pickedForThisInst.contains hid then
                none
              else
                match g.findObject? hid with
                | some ho =>
                  if isDiscardableCard ho && board.sharesCreatureType curBf ho then some ho
                  else none
                | none => none
          if !eligibleCards.isEmpty || !pickedForThisInst.isEmpty then
            pushedInteractive616e := true
            for ho in eligibleCards do
              specs := specs.push {
                id := { kind := .amplifyReveal instIdx ho.id, object := some cur.id, player := some ctrl }
                source := some cur.id
                controller := some ctrl
                affectedPlayer := ctrl
                kind := .amplifyReveal cur.id instIdx ho.id
              }
            specs := specs.push {
              id := idDone
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .amplifyDone cur.id instIdx amplifyN
            }
      instIdx := instIdx + 1
  return specs

/-- Total `+1/+1` counters contributed by all Bloodthirst instances (`Bloodthirst N` per
CR 702.54a, `Bloodthirst X` per CR 702.54b, summing additively across cumulative instances per
CR 702.54c) given `oppDmg` damage dealt to opponents this turn. Returns `0` whenever `oppDmg = 0`. -/
def bloodthirstCounterTotal (kws : Array KeywordAbility) (oppDmg : Nat) : Nat :=
  if oppDmg == 0 then 0
  else
    kws.foldl (fun acc kw =>
      match kw with
      | .counted .bloodthirst n => acc + n
      | .simple (.mechanic .bloodthirstX) => acc + oppDmg
      | _ => acc) 0

/-- CR 702.54a–c / 614.12 / 616.1e / 400.7a–b: Construct the Bloodthirst ETB counter
replacement spec for `cur` entering as `curBf` under `ctrl`, or `none` when no opponent was
dealt damage this turn or the total Bloodthirst counter count is `0`. -/
def bloodthirstEtbReplacementSpec? (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId) : Option ReplacementSpec :=
  let oppDmg := g.opponentDamageDealtThisTurn ctrl
  if oppDmg > 0 then
    let bloodthirstBoard := mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst
    let bloodthirstTotal := bloodthirstCounterTotal (bloodthirstBoard.currentKeywords curBf) oppDmg
    if bloodthirstTotal > 0 then
      some {
        id := { kind := .entersWithBloodthirstCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne bloodthirstTotal
      }
    else none
  else none

/-- Collect CR 616.1e printed enters-with-counters (loyalty, printed counters,
Saga lore, sunburst) and CR 616.1c optional copy-as-enters candidates. -/
@[noinline] def collectEtbSelfCountersAndCopy (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (bc : CardDef) (flatSelfReps : Array StaticReplacementSpec)
    (curApplied : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (specs : Array ReplacementSpec)
    (escapeFlatIndices : Array Nat := #[]) :
    Array ReplacementSpec := Id.run do
  let mut specs := specs
  -- 616.1e / 614.12: printed enters-with-counters replacements
  if !cur.status.faceDown then
    if board.isPlaneswalker curBf then
      let loyOpt : Option Nat :=
        if bc.loyaltyIsX then
          let xVal := (cur.chosenX.orElse (fun _ => originStackId?.bind (GameEvent.chosenXOf? g.events))).getD 0
          if xVal > 0 then some xVal else none
        else bc.loyalty.bind fun l => if l > 0 then some l.toNat else none
      if let some loy := loyOpt then
        specs := specs.push {
          id := { kind := .entersWithLoyalty, object := some cur.id }
          source := some cur.id
          controller := some ctrl
          affectedPlayer := ctrl
          kind := .entersWithCountersSelf cur.id .loyalty loy
        }
    if board.isBattle curBf then
      if let some defn := bc.defense then
        if defn > 0 then
          specs := specs.push {
            id := { kind := .entersWithDefense, object := some cur.id }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersWithCountersSelf cur.id .defense defn
          }
    let mut escCtrIdx : Nat := 0
    let mut repIdx : Nat := 0
    for sp in flatSelfReps do
      let isEsc := escapeFlatIndices.contains repIdx
      match sp with
      | .asTurnedFaceUpWithCounters k amtExpr true =>
        let cnt := (board.evalStaticValFull curBf ctrl amtExpr preBfOk).toNat
        if cnt > 0 then
          let rk : ReplacementEffectKind :=
            match k with
            | .plusOnePlusOne => .entersWithPlusOneCounters
            | .indestructible => .entersWithIndestructibleCounter
            | .shield => .entersWithShield
            | .hope => .entersWithHopePerCreature
            | _ => .entersWithPlusOneCounters
          let ck? := if rk == .entersWithPlusOneCounters && k != .plusOnePlusOne then some k else none
          specs := specs.push {
            id := { kind := rk, object := some cur.id, counterKind := ck? }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersWithCountersSelf cur.id k cnt
          }
      | .entersWithCounters .self k amtExpr false =>
        let xFromSpell : Nat :=
          ((cur.chosenX.orElse (fun _ => g.chosenXOf? cur.id)).orElse
            (fun _ => originStackId?.bind g.chosenXOf?)).getD 0
        let (ridKind, cnt) : ReplacementEffectKind × Nat :=
          if k == .plusOnePlusOne && amtExpr == .chosenX then
            (.entersWithXPlusOne, xFromSpell)
          else if k == .hope && amtExpr == StaticAbility.countBf (.all #[.hasType .creature, .controlledBy .you]) then
            let others := ((board.creaturesControlledBy ctrl).filter preBfOk).size
            let selfCount := if board.isCreature curBf then 1 else 0
            (.entersWithHopePerCreature, others + selfCount)
          else
            let n :=
              match amtExpr with
              | .chosenX => xFromSpell
              | .castCount kind .this =>
                let sid := originStackId?.getD cur.id
                match kind with
                | .kicked => GameEvent.timesKicked g.events sid
                | .squad => GameEvent.timesSquad g.events sid
                | .offspring => GameEvent.timesOffspring g.events sid
                | .replicate => GameEvent.timesReplicate g.events sid
                | .casualty => GameEvent.timesCasualty g.events sid
                | .conspire => GameEvent.timesConspire g.events sid
                | .modesChosen => GameEvent.modesChosenCount g.events sid
                | .storm =>
                  let (lo, hi) := g.turnEventRange g.turnNumber
                  let spellId := GameEvent.stackSpellIdOf g.events sid
                  GameEvent.spellsCastBefore g.events g.turnNumber (some spellId) lo hi
              | .manaSpent .this distinctColors fromArtifactOnly fromSubtype? fromCreatureOnly ofColor? =>
                let sid := originStackId?.getD cur.id
                let units0 : Array ManaUnit := EvalExpr.manaUnitsSpentOn g.events sid
                let units1 : Array ManaUnit :=
                  if fromCreatureOnly then units0.filter (·.fromCreature) else units0
                let units2 : Array ManaUnit :=
                  match fromSubtype? with
                  | some (.literal sub) => units1.filter (fun (u : ManaUnit) => u.sourceSubtypes.contains sub)
                  | some _ => units1
                  | none => if fromArtifactOnly then units1.filter (·.fromArtifact) else units1
                let units : Array ManaUnit :=
                  match ofColor? with
                  | some (.literal c) => units2.filter (fun (u : ManaUnit) => u.mana == .colored c)
                  | _ => units2
                if distinctColors then
                  (units.foldl (fun acc u =>
                    match u.mana with
                    | .colored c => if acc.contains c then acc else acc.push c
                    | .colorless => acc) (#[] : Array Color)).size
                else units.size
              | .objectStat stat .costPaidObjects =>
                let sid := originStackId?.getD cur.id
                let cEnv : EvalEnv := { controller := ctrl, sourceId := some sid }
                (EvalExpr.evalValue g cEnv (.objectStat stat .costPaidObjects)).toNat
              | .aggregate .count .one (.filter (.spellsCastThisTurn _ false) (.otherThan .this)) =>
                let sid := originStackId?.getD cur.id
                let cEnv : EvalEnv := { controller := ctrl, sourceId := some sid }
                (EvalExpr.evalValue g cEnv amtExpr).toNat
              | _ =>
                if valUsesManaSpent amtExpr then
                  let sid := originStackId?.getD cur.id
                  let cEnv : EvalEnv := { controller := ctrl, sourceId := some sid }
                  (EvalExpr.evalValue g cEnv amtExpr).toNat
                else
                  (board.evalStaticValFull curBf ctrl amtExpr preBfOk).toNat
            let rk :=
              match k with
              | .plusOnePlusOne => .entersWithPlusOneCounters
              | .indestructible => .entersWithIndestructibleCounter
              | .shield => .entersWithShield
              | .hope => .entersWithHopePerCreature
              | _ => .entersWithPlusOneCounters
            (rk, n)
        if isEsc then
          let idx := escCtrIdx
          escCtrIdx := escCtrIdx + 1
          -- CR 702.138c: An `"[This permanent] escapes with [counters]"` replacement applies
          -- whenever the permanent escaped (even if `cnt == 0` or CR 616.1g later prevents
          -- counters), so a linked `"When it enters this way."` trigger still fires.
          specs := specs.push {
            id := { kind := .escapesWithCounters idx, object := some cur.id, counterKind := some k }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersWithCountersSelf cur.id k cnt
          }
        else if cnt > 0 then
          let ck? := if ridKind == .entersWithPlusOneCounters && k != .plusOnePlusOne then some k else none
          specs := specs.push {
            id := { kind := ridKind, object := some cur.id, counterKind := ck? }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersWithCountersSelf cur.id k cnt
          }
      | .entersBackFaceUp .self =>
        if !cur.status.transformed && canEnterTransformedFace (board.unmaskedCopiableValues curBf) then
          specs := specs.push {
            id := { kind := .entersBackFaceUp, object := some cur.id }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersBackFaceUp (some cur.id)
          }
      | _ => pure ()
      repIdx := repIdx + 1
    if board.hasSubtype curBf .saga && (bc.hasSagaChapters || board.finalChapterNumber curBf > 0) then
      let sagaLoreAlreadyApplied := curApplied.any fun rid =>
        rid.object == some cur.id &&
          match rid.kind with
          | .entersWithSagaLore | .entersWithSagaLoreChoice _ => true
          | _ => false
      if !sagaLoreAlreadyApplied then
        let finalCh := board.finalChapterNumber curBf
        if board.hasSimpleKeyword curBf (.mechanic .readAhead) && finalCh > 1 then
          for ch in [1 : finalCh + 1] do
            specs := specs.push {
              id := { kind := .entersWithSagaLoreChoice ch, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersWithCountersSelf cur.id .lore ch
            }
        else
          specs := specs.push {
            id := { kind := .entersWithSagaLore, object := some cur.id }
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .entersWithCountersSelf cur.id .lore 1
          }
    -- CR 702.44a / 702.44d: Sunburst — each instance works separately, using
    -- copiable creature-ness (ignoring Layer 4 type-changing effects) to choose
    -- +1/+1 counters vs. charge counters for each color of mana spent to cast it.
    -- Also include sunburst instances granted to the spell on the stack (Lux Artillery, Solar Array).
    let stackSunburstCount : Nat :=
      match originStackId? with
      | some stackId =>
        g.activeEffects.foldl (fun acc (_, eff) =>
          match eff with
          | .layered (.objects ids) (.abilities abMod _) dur =>
            if ids.contains stackId && g.durationActive dur then
              acc + KeywordAbility.countSimple abMod.keywords .sunburst
            else acc
          | _ => acc) 0
      | none => 0
    let sunburstCount : Nat :=
      KeywordAbility.countSimple (board.currentKeywords curBf) .sunburst + stackSunburstCount
    if sunburstCount > 0 then
      let units :=
        match originStackId? with
        | some stackId => EvalExpr.manaUnitsSpentOn g.events stackId
        | none => #[]
      let cols := units.foldl (fun acc u =>
        match u.mana with
        | .colored c => if acc.contains c then acc else acc.push c
        | .colorless => acc) (#[] : Array Color)
      if !cols.isEmpty then
        let k : CounterKind := if bc.isCreature then .plusOnePlusOne else .charge
        specs := specs.push {
          id := { kind := .sunburstCounters, object := some cur.id }
          source := some cur.id
          controller := some ctrl
          affectedPlayer := ctrl
          kind := .entersWithCountersSelf cur.id k (cols.size * sunburstCount)
        }
    -- CR 702.63a: Vanishing N — enters with N time counters (each instance works separately).
    let vanishingTotal : Nat :=
      (board.currentKeywords curBf).foldl (fun acc kw =>
        match kw with
        | .counted .vanishing n => acc + n
        | _ => acc) 0
    if vanishingTotal > 0 then
      specs := specs.push {
        id := { kind := .entersWithPlusOneCounters, object := some cur.id, counterKind := some .time }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .time vanishingTotal
      }
    -- CR 702.58a–b: Graft N — enters with N +1/+1 counters (multiple instances are cumulative).
    let graftTotal : Nat :=
      (board.currentKeywords curBf).foldl (fun acc kw =>
        match kw with
        | .counted .graft n => acc + n
        | _ => acc) 0
    if graftTotal > 0 then
      specs := specs.push {
        id := { kind := .entersWithGraftCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne graftTotal
      }
    -- CR 702.43a–b: Modular N — enters with N +1/+1 counters (multiple instances are cumulative).
    let modularTotal : Nat :=
      (board.currentKeywords curBf).foldl (fun acc kw =>
        match kw with
        | .counted .modular n => acc + n
        | _ => acc) 0
    if modularTotal > 0 then
      specs := specs.push {
        id := { kind := .entersWithModularCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne modularTotal
      }
    -- CR 702.32a: Fading N — enters with N fade counters (multiple instances each function independently per CR 113.2c).
    let fadingTotal : Nat :=
      (board.currentKeywords curBf).foldl (fun acc kw =>
        match kw with
        | .counted .fading n => acc + n
        | _ => acc) 0
    if fadingTotal > 0 then
      specs := specs.push {
        id := { kind := .entersWithFadingCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .fade fadingTotal
      }
  -- CR 702.54a–c / 614.12 / 400.7a–b: Bloodthirst N ("If an opponent was dealt damage this turn,
  -- this permanent enters with N +1/+1 counters on it") and Bloodthirst X ("where X is the total
  -- damage your opponents have been dealt this turn"); multiple instances apply separately.
  -- Evaluated outside `!cur.status.faceDown` because Layer 6 (`currentKeywords`) masks printed
  -- keywords on face-down permanents per CR 708.2a while honoring Layer 6 grants (including
  -- CR 400.7a–b stack spell grants such as Bloodlord of Vaasgoth) on top of face-down permanents.
  if let some btSpec := bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? then
    specs := specs.push btSpec
  -- CR 702.156a / 107.3m / 113.2c / 614.12 / 400.7a–b: Ravenous ("This permanent enters with X
  -- +1/+1 counters on it"; multiple instances each apply separately).
  -- Evaluated outside `!cur.status.faceDown` because Layer 6 (`currentKeywords`) masks printed
  -- keywords on face-down permanents per CR 708.2a while honoring Layer 6 grants (including
  -- CR 400.7a–b stack spell grants) on top of face-down permanents.
  let ravenousX : Nat :=
    ((cur.chosenX.orElse (fun _ => g.chosenXOf? cur.id)).orElse
      (fun _ => originStackId?.bind g.chosenXOf?)).getD 0
  if ravenousX > 0 then
    let ravenousBoard := mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isRavenous
    let ravenousCount : Nat := KeywordAbility.ravenousCount (ravenousBoard.currentKeywords curBf)
    let ravenousTotal : Nat := ravenousCount * ravenousX
    if ravenousTotal > 0 then
      specs := specs.push {
        id := { kind := .entersWithRavenousCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne ravenousTotal
      }
  -- 616.1c / 614.12: optional copy-as-enters (`Cursed Mirror`, `Dominion Saboteur`,
  -- `Colossal Clone Master`, `Voq, Torchbearer`, `Ezri Dax, Newly Joined`, `Mockingbird`, etc.)
  let copyCandidates (copyFilter : ObjectFilter) : Array GameObject := Id.run do
    -- Preserve stack spell identity when evaluating cast-time predicates such as
    -- `manaSpent .this` (e.g. Mockingbird) before the entering `moved` event is recorded.
    let copySrc : GameObject :=
      match originStackId? with
      | some sid => { curBf with id := sid }
      | none => curBf
    let ownerOk (c : GameObject) : Bool :=
      match copyFilter.zones.owner with
      | .any => true
      | .matching pf => board.matchStaticPlayerFilterFull copySrc ctrl pf c.owner preBfOk
      | .ofPlayer pe =>
        (board.evalStaticPlayerExprL5 copySrc ctrl pe preBfOk
          (some board.snapshotPT) (some board.currentKeywords) none
          (some board.liveObjectHasExtraKeyword)).contains c.owner
    let mut out : Array GameObject := #[]
    for zk in copyFilter.zones.zones do
      let pool := if zk == .battlefield then board.battlefield else board.zoneObjects zk
      for c in pool do
        if (zk != .battlefield || preBfOk c) && c.id != cur.id && ownerOk c &&
            board.evalStaticPredFull copySrc ctrl c copyFilter.pred preBfOk &&
            !out.any (·.id == c.id) then
          out := out.push c
    return out
  for sp in flatSelfReps do
    match sp with
    | .asEntersMayCopy copyFilter .untilEndOfTurn _ _ _ _ _ _ =>
      let idDecline : ReplacementId :=
        { kind := .declineEntersAsCopy, object := some cur.id, player := some ctrl }
      let copyDecided :=
        curApplied.contains idDecline ||
          curApplied.any (fun rid =>
            rid.object == some cur.id &&
              match rid.kind with | .entersAsCopyCreatureUntilEot _ => true | _ => false)
      if !copyDecided then
        let matches_ := copyCandidates copyFilter
        if !matches_.isEmpty then
          for c in matches_ do
            specs := specs.push {
              id := { kind := .entersAsCopyCreatureUntilEot c.id, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersAsCopyCreatureUntilEot cur.id c.id
            }
          specs := specs.push {
            id := idDecline
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .declineEntersAsCopy cur.id
          }
    | .asEntersMayCopy copyFilter .indefinite mods _ _ _ _ modsOnlyIfEmbalmed =>
      let idDecline : ReplacementId :=
        { kind := .declineEntersAsCopy, object := some cur.id, player := some ctrl }
      let copyDecided :=
        curApplied.contains idDecline ||
          curApplied.any (fun rid =>
            rid.object == some cur.id && rid.kind == .entersAsCopy)
      if !copyDecided then
        let matches_ := copyCandidates copyFilter
        if !matches_.isEmpty then
          let effMods := if modsOnlyIfEmbalmed && !cur.status.isEmbalmed then #[] else mods
          for c in matches_ do
            -- CR 707.8: A permanent entering as a copy copies only the currently-up face, not `otherFace`.
            let baseCopy := { board.copiableValues c with otherFace := none }
            let modifiedCopy := effMods.foldl (fun acc m => applyCopyModification acc m (selfCard? := some bc)) baseCopy
            specs := specs.push {
              id := { kind := .entersAsCopy, object := some cur.id, grantor := some c.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersAsCopy (some cur.id) modifiedCopy
            }
          specs := specs.push {
            id := idDecline
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .declineEntersAsCopy cur.id
          }
    | .asEntersExileTwoCopyAndCounters cardFilter =>
      -- CR 616.1c / 614.12 / OTC rulings 11065, 11076 (The Mimeoplasm): may exile two creature
      -- cards from graveyards to enter as a copy of the first with +1/+1 counters equal to the
      -- second's power (at least 0).
      let idDecline : ReplacementId :=
        { kind := .declineEntersAsCopy, object := some cur.id, player := some ctrl }
      let copyDecided :=
        curApplied.contains idDecline ||
          curApplied.any (fun rid =>
            rid.object == some cur.id &&
              match rid.kind with | .mimeoplasmExileCopy _ _ => true | _ => false)
      if !copyDecided then
        let matches_ := copyCandidates cardFilter
        if matches_.size ≥ 2 then
          for c1 in matches_ do
            let baseCopy := { board.copiableValues c1 with otherFace := none }
            for c2 in matches_ do
              if c1.id != c2.id then
                let p2 : Int := (board.cdaBasePT c2).1
                let extraCnt : Nat := if p2 > 0 then p2.toNat else 0
                specs := specs.push {
                  id := { kind := .mimeoplasmExileCopy c1.id c2.id, object := some cur.id, player := some ctrl }
                  source := some cur.id
                  controller := some ctrl
                  affectedPlayer := ctrl
                  kind := .mimeoplasmExileCopy cur.id c1.id c2.id baseCopy extraCnt
                }
          specs := specs.push {
            id := idDecline
            source := some cur.id
            controller := some ctrl
            affectedPlayer := ctrl
            kind := .declineEntersAsCopy cur.id
          }
    | _ => pure ()
  return specs

/-- Collect CR 616.1d daybound/back-face, external battlefield replacements,
active continuous replacement effects, instant/sorcery battlefield-entry
rejection (CR 304.4 / 307.4 / 400.4a / 712.11b), and non-cast Aura host
selection (CR 303.4f–g). -/
@[noinline] def collectEtbOtherReplacements (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (bc : CardDef) (retains applyHope leavingPlay forceBackFace nonCastBattlefield : Bool)
    (preBattlefield : Option (Array GameObject)) (curApplied : Array ReplacementId)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId) (st : EtbLoopState) (specs : Array ReplacementSpec)
    (onlyEnchantCreatures : Bool := false) :
    EtbLoopState × Array ReplacementSpec := Id.run do
  let mut specs := specs
  -- 616.1d: intrinsic daybound / back-face-up replacement (CR 702.145b / 712.11)
  let unmaskedBack := board.unmaskedCopiableValues curBf
  if !cur.status.transformed &&
      ((forceBackFace && unmaskedBack.otherFace.isSome) ||
        (!leavingPlay && retains && bc.daybound && board.isNight && canEnterTransformedFace unmaskedBack)) then
    specs := specs.push {
      id := { kind := .entersBackFaceUp, object := some cur.id }
      source := some cur.id
      controller := some ctrl
      affectedPlayer := ctrl
      kind := .entersBackFaceUp (some cur.id)
    }
  -- 616.1e: external enters-with-additional-counters, enters-untapped, and enters-tapped-and-attacking replacements
  if !cur.status.faceDown then
    for src in board.battlefield do
      if src.id != cur.id && preBfOk src then
        let srcCtrl := board.controllerOf src |>.getD src.owner
        for ab in board.staticAbilities src do
          match ab with
          | .replacement cond? spec =>
            if cond?.all (fun c => board.evalStaticCondFull src srcCtrl c preBfOk) then
              for sp in spec.flatten do
                match sp with
                | .entersWithCounters (.matching sc) k amtExpr true =>
                  if applyHope && srcCtrl == ctrl && board.matchesStaticScopeFull src srcCtrl curBf sc then
                    let bonus : Nat :=
                      match amtExpr with
                      | .manaSpent .candidate distinctColors fromArtifactOnly fromSubtype? fromCreatureOnly ofColor? =>
                        let sid := originStackId?.getD cur.id
                        let units0 : Array ManaUnit := EvalExpr.manaUnitsSpentOn g.events sid
                        let units1 : Array ManaUnit :=
                          if fromCreatureOnly then units0.filter (·.fromCreature) else units0
                        let units2 : Array ManaUnit :=
                          match fromSubtype? with
                          | some (.literal sub) => units1.filter (fun (u : ManaUnit) => u.sourceSubtypes.contains sub)
                          | some _ => units1
                          | none => if fromArtifactOnly then units1.filter (·.fromArtifact) else units1
                        let units : Array ManaUnit :=
                          match ofColor? with
                          | some (.literal c) => units2.filter (fun (u : ManaUnit) => u.mana == .colored c)
                          | _ => units2
                        if distinctColors then
                          (units.foldl (fun acc u =>
                            match u.mana with
                            | .colored c => if acc.contains c then acc else acc.push c
                            | .colorless => acc) (#[] : Array Color)).size
                        else units.size
                      | _ => (board.evalStaticValFull src srcCtrl amtExpr preBfOk).toNat
                    if bonus > 0 then
                      specs := specs.push {
                        id := { kind := .othersEnterWithPlusOneEqualToughness, object := some src.id }
                        source := some src.id
                        controller := some srcCtrl
                        affectedPlayer := ctrl
                        kind := .entersWithExtraCounters (some cur.id) k bonus
                      }
                | .entersWithEachCounterKindOf sc =>
                  if applyHope && board.matchesStaticScopeFull src srcCtrl curBf sc then
                    let kinds : Array CounterKind :=
                      src.status.counters.foldl (fun acc (k, n) =>
                        if n > 0 && !acc.contains k then acc.push k else acc) #[]
                    for k in kinds do
                      specs := specs.push {
                        id := { kind := .entersWithExtraCounters, object := some cur.id, grantor := some src.id, counterKind := some k }
                        source := some src.id
                        controller := some srcCtrl
                        affectedPlayer := ctrl
                        kind := .entersWithExtraCounters (some cur.id) k 1
                      }
                | .entersWithAddedSubtypes sc subs counters? addTypes basePT? =>
                  if (!subs.isEmpty || !addTypes.isEmpty || counters?.isSome || basePT?.isSome) &&
                      board.matchesStaticScopeFull src srcCtrl curBf sc then
                    let ctrPair? : Option (CounterKind × Nat) :=
                      counters?.bind fun (k, amtExpr, _) =>
                        if !applyHope || srcCtrl != ctrl then none
                        else
                          let bonus := (board.evalStaticValFull src srcCtrl amtExpr preBfOk).toNat
                          if bonus > 0 then some (k, bonus) else none
                    specs := specs.push {
                      id := { kind := .entersWithAddedSubtypes, object := some cur.id, grantor := some src.id }
                      source := some src.id
                      controller := some srcCtrl
                      affectedPlayer := ctrl
                      kind := .entersWithAddedSubtypes cur.id subs ctrPair? addTypes basePT?
                    }
                | .entersUntapped sc =>
                  if board.matchesStaticScopeFull src srcCtrl curBf sc then
                    specs := specs.push {
                      id := { kind := .entersUntapped, object := some cur.id, grantor := some src.id }
                      source := some src.id
                      controller := some srcCtrl
                      affectedPlayer := ctrl
                      kind := .entersUntapped (some cur.id)
                    }
                | .entersBackFaceUp (.matching sc) =>
                  if !cur.status.transformed && canEnterTransformedFace (board.unmaskedCopiableValues curBf) &&
                      board.matchesStaticScopeFull src srcCtrl curBf sc then
                    specs := specs.push {
                      id := { kind := .entersBackFaceUp, object := some cur.id, grantor := some src.id }
                      source := some src.id
                      controller := some srcCtrl
                      affectedPlayer := ctrl
                      kind := .entersBackFaceUp (some cur.id)
                    }
                | .entersTapped (.matching sc) unless? =>
                  let unlessMet := unless?.any (fun c => board.evalStaticCondFull src srcCtrl c preBfOk)
                  if !unlessMet && !cur.status.tapped && board.matchesStaticScopeFull src srcCtrl curBf sc then
                    specs := specs.push {
                      id := { kind := .entersTappedGlobal, object := some cur.id, grantor := some src.id }
                      source := some src.id
                      controller := some srcCtrl
                      affectedPlayer := ctrl
                      kind := .entersTappedSelf cur.id
                    }
                | .entersTappedAndAttacking sc =>
                  if board.matchesStaticScopeFull src srcCtrl curBf sc then
                    let alreadyApplied :=
                      curApplied.any (fun rid =>
                        rid.object == some cur.id && rid.grantor == some src.id &&
                          match rid.kind with | .entersTappedAndAttacking _ => true | _ => false)
                    if !alreadyApplied then
                      match cur.status.attackingTarget with
                      | some existingTgt =>
                        specs := specs.push {
                          id := { kind := .entersTappedAndAttacking (some existingTgt), object := some cur.id, grantor := some src.id }
                          source := some src.id
                          controller := some srcCtrl
                          affectedPlayer := ctrl
                          kind := .entersTappedAndAttacking (some cur.id) (some existingTgt)
                        }
                      | none =>
                        let legalTargets := board.legalEnteringAttackTargets ctrl
                        if legalTargets.isEmpty then
                          specs := specs.push {
                            id := { kind := .entersTappedAndAttacking none, object := some cur.id, grantor := some src.id }
                            source := some src.id
                            controller := some srcCtrl
                            affectedPlayer := ctrl
                            kind := .entersTappedAndAttacking (some cur.id) none
                          }
                        else
                          for tgt in legalTargets do
                            specs := specs.push {
                              id := { kind := .entersTappedAndAttacking (some tgt), object := some cur.id, grantor := some src.id }
                              source := some src.id
                              controller := some srcCtrl
                              affectedPlayer := ctrl
                              kind := .entersTappedAndAttacking (some cur.id) (some tgt)
                            }
                | _ => pure ()
          | _ => pure ()
  -- Active `ContinuousEffect.replacement` specs targeting `cur.id` (or `none` wildcard)
  for (_, eff) in board.activeEffects do
    match eff with
    | .replacement spec d =>
      if board.durationActive d then
        match spec.kind with
        | .entersTappedSelf tid =>
          if tid == cur.id || originStackId? == some tid then
            specs := specs.push { spec with kind := .entersTappedSelf cur.id, affectedPlayer := ctrl }
        | .entersWithCountersSelf tid .. =>
          if tid == cur.id then
            specs := specs.push { spec with affectedPlayer := ctrl }
        | .entersUnderControl tid _ | .entersAsCopy tid _
        | .entersWithExtraCounters tid .. =>
          if tid.isNone || tid == some cur.id || (originStackId?.isSome && tid == originStackId?) then
            specs := specs.push { spec with affectedPlayer := ctrl }
        | .entersBackFaceUp tid =>
          if !cur.status.faceDown && !cur.status.transformed &&
              canEnterTransformedFace (board.unmaskedCopiableValues curBf) &&
              (tid.isNone || tid == some cur.id || (originStackId?.isSome && tid == originStackId?)) then
            specs := specs.push { spec with affectedPlayer := ctrl }
        | _ => pure ()
    | _ => pure ()
  -- CR 712.11a: a card that isn't a double-faced card instructed to enter
  -- transformed or converted stays in its current zone.
  if forceBackFace && !cur.status.faceDown &&
      (board.unmaskedCopiableValues curBf).otherFace.isNone then
    let pendingCtrlCopy :=
      specs.any (fun s => !curApplied.contains s.id &&
        s.tier.rank < ReplacementTier.backFaceUp.rank)
    if !pendingCtrlCopy then
      return ({ st with stayInOriginNotDfc := true }, #[])
  -- CR 304.4 / 307.4 / 400.4a / 701.27j / 701.28h / 712.11b: an instant or sorcery
  -- (whether single-faced, split, kindred/multi-type, or double-faced card or copy)
  -- cannot enter the battlefield face up (`cur.printed` is the currently face-up face;
  -- wait for any pending control/copy/`.entersBackFaceUp` replacement first so e.g.
  -- `Esper Origins` can enter transformed as `Summon: Esper Maduin` while refusing to
  -- enter front face up as a Sorcery).
  if etbBlockedAsInstantOrSorcery cur specs curApplied then
    return ({ st with stayInOriginInstantOrSorcery := true }, #[])
  -- CR 303.4f–g,i: non-cast Aura (or untargeted Aura spell / copy) entering
  -- `.battlefield` must attach to an object or player it can legally enchant (or remain in
  -- its origin zone / go to graveyard / cease to exist if none exists).
  if nonCastBattlefield && !cur.status.faceDown && board.isAura curBf then
    if let some attachedP := cur.attachedToPlayer then
      if onlyEnchantCreatures || !board.auraObjCanEnchantPlayer attachedP curBf then
        return ({ st with stayInOriginNoAuraHost := true }, #[])
    else if let some hostId := cur.attachedTo then
      let hostOk :=
        match board.findObject? hostId with
        | some h =>
          h.id != cur.id && h.isOnBattlefield &&
            (!onlyEnchantCreatures || board.isCreature h) &&
            board.auraObjCanEnchant h curBf
        | none => false
      if !hostOk then
        return ({ st with stayInOriginNoAuraHost := true }, #[])
    else
      let pendingCtrlCopyFace :=
        specs.any (fun s => !curApplied.contains s.id && s.tier.rank < ReplacementTier.auraHost.rank)
      let hostDecided :=
        curApplied.any (fun rid =>
          rid.object == some cur.id &&
            match rid.kind with | .asEntersAttachAura _ => true | _ => false)
      if !pendingCtrlCopyFace && !hostDecided then
        let candidatePool : Array GameObject :=
          match preBattlefield with
          | some pb => pb
          | none =>
            if g.currentBatch.isSome then
              g.openBatch.objects.filter GameObject.isOnBattlefield
            else g.battlefield
        let legalHosts :=
          candidatePool.filter (fun (h : GameObject) =>
            h.id != cur.id && (g.findObject? h.id).any GameObject.isOnBattlefield &&
              (!onlyEnchantCreatures || board.isCreature h) &&
              board.auraObjCanEnchant h curBf)
        if legalHosts.isEmpty then
          return ({ st with stayInOriginNoAuraHost := true }, #[])
        else
          for h in legalHosts do
            specs := specs.push {
              id := { kind := .asEntersAttachAura h.id, object := some cur.id, player := some ctrl }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .asEntersAttachAura cur.id h.id
            }
  return (st, specs)

@[noinline] def applyEtbCandidateChoice (st : EtbLoopState) (kind : ReplacementKind) :
    EtbLoopState × Array ReplacementId × Bool :=
  let cur := st.cur
  match kind with
  | .asEntersChooseColor _ col =>
    ({ st with cur := { cur with status := { cur.status with chosenColor := some col } } }, #[], false)
  | .asEntersChooseTwoColors _ c1 c2 =>
    ({ st with cur := { cur with status := { cur.status with chosenColors := ColorSet.ofList [c1, c2] } } }, #[], false)
  | .asEntersBuddyList _ sub =>
    ({ st with buddyListSub? := some sub }, #[], false)
  | .asEntersChooseCreatureType _ sub =>
    ({ st with cur := { cur with status := { cur.status with chosenCreatureType := some sub } } }, #[], false)
  | .asEntersChoosePlaneswalkerType _ sub =>
    ({ st with cur := { cur with status := { cur.status with chosenPlaneswalkerType := some sub } } }, #[], false)
  | .asEntersChooseOdd _ odd =>
    ({ st with cur := { cur with status := { cur.status with chosenOdd := some odd } } }, #[], false)
  | .asEntersChooseCardName _ nm =>
    ({ st with cur := { cur with status := { cur.status with chosenName := some nm } } }, #[], false)
  | .asEntersChooseCardType _ ct =>
    ({ st with cur := { cur with status := { cur.status with chosenCardType := some ct } } }, #[], false)
  | .asEntersChooseBasicLandType _ sub =>
    ({ st with cur := { cur with status := { cur.status with chosenBasicLandType := some sub } } }, #[], false)
  | .asEntersChooseAnchor _ anch =>
    ({ st with cur := { cur with status := { cur.status with chosenAnchor := some anch } } }, #[], false)
  | .asEntersChooseNumber _ nv =>
    ({ st with cur := { cur with status := { cur.status with chosenNumber := some nv } } }, #[], false)
  | .asEntersPayLife _ amt =>
    ({ st with cur := { cur with status := { cur.status with etbLifePaid := some amt } } }, #[], false)
  | .asEntersChooseProtector _ prot =>
    ({ st with cur := { cur with status := { cur.status with protector := some prot } } }, #[], false)
  | .asEntersChoosePlayer _ pl =>
    ({ st with cur := { cur with status := { cur.status with chosenPlayer := some pl } } }, #[], false)
  | .asEntersChooseTwoPlayers _ p1 p2 =>
    ({ st with cur := { cur with status := { cur.status with chosenPlayer := some p1, secondChosenPlayer := some p2 } } }, #[], false)
  | _ => (st, #[], false)

@[noinline] private def applyEtbEntersAsCopy (st : EtbLoopState)
    (spec : ReplacementSpec) (board : Game) (flatSelfReps : Array StaticReplacementSpec)
    (template : CardDef) : EtbLoopState :=
  let cur := st.cur
  let keepToken := cur.printed.isToken
  -- CR 707.8 / 707.8a: `.asEntersMayCopy` strips `template.otherFace` to `none` so a
  -- permanent entering as a copy via a replacement effect copies only the up face and keeps
  -- its own physical `otherFace`, while an explicit DFC template (e.g. a double-faced token
  -- replacement in `Events/Part1.lean`) retains its back face with `isToken := keepToken`.
  let newPrinted := { template with
    isToken := keepToken
    otherFace :=
      match template.otherFace with
      | some f => some { f with isToken := keepToken }
      | none => cur.printed.otherFace }
  let cst := cur.status
  let st' :=
    if cst.faceDown then cst
    else { cst with prepared := template.entersPrepared }
  let ctrl := cur.controller.getD cur.owner
  let curAfterCopy : GameObject := { cur with printed := newPrinted, status := st' }
  let curBfAfterCopy : GameObject := { curAfterCopy with zone := .battlefield, controller := some ctrl }
  let (rawCounters', exileCopiedTarget', enterCopyTapped) :=
    flatSelfReps.foldl (fun (acc, exTgt, tapFlag) sp =>
      match sp with
      | .asEntersMayCopy _ _ _ copyCounters enterCountersIf exileCopied entersTapped _ =>
        let acc1 :=
          if copyCounters then
            match spec.id.grantor.bind board.findObject? with
            | some copiedObj =>
              copiedObj.status.toCounterBag.foldl (fun a (ck, cn) =>
                if cn > 0 then a.add ck cn else a) acc
            | none => acc
          else acc
        let acc2 := enterCountersIf.foldl (fun a (pred, ck, vExpr) =>
          if board.evalStaticPredFull curBfAfterCopy ctrl curBfAfterCopy pred (fun _ => true) then
            let n := (board.evalStaticValFull curBfAfterCopy ctrl vExpr (fun _ => true)).toNat
            if n > 0 then a.add ck n else a
          else a) acc1
        let exTgt' := if exileCopied then exTgt.orElse (fun _ => spec.id.grantor) else exTgt
        (acc2, exTgt', tapFlag || entersTapped)
      | _ => (acc, exTgt, tapFlag)) (st.rawCounters, st.exileCopiedTarget, false)
  let curAfterCopy' :=
    if enterCopyTapped then { curAfterCopy with status := { curAfterCopy.status with tapped := true } }
    else curAfterCopy
  { st with cur := curAfterCopy', rawCounters := rawCounters', exileCopiedTarget := exileCopiedTarget' }

@[noinline] private def applyEtbEntersAsCopyUntilEot (st : EtbLoopState)
    (board : Game) (flatSelfReps : Array StaticReplacementSpec)
    (targetId : ObjectId) : EtbLoopState :=
  let cur := st.cur
  match board.findObject? targetId with
  | some target =>
    let baseCopy := board.copiableValues target
    let tempMods : Array CopyModification :=
      (flatSelfReps.findSome? fun
        | .asEntersMayCopy _ .untilEndOfTurn mods _ _ _ _ _ => some mods
        | _ => none).getD #[.addKeywords #[Keyword.haste]]
    let modifiedCopy := tempMods.foldl (fun acc m => applyCopyModification acc m (selfCard? := some cur.printed)) baseCopy
    let keepToken := cur.printed.isToken
    -- CR 707.8: A permanent entering as a copy copies only the up face, keeping its own `otherFace`.
    let copyCard : CardDef := { modifiedCopy with
      isToken := keepToken
      otherFace := cur.printed.otherFace }
    let origPrinted := match st.tempCopy with | some (orig, _) => orig | none => cur.printed
    let cst := cur.status
    let st' :=
      if cst.faceDown then cst
      else { cst with prepared := copyCard.entersPrepared }
    { st with
        tempCopy := some (origPrinted, copyCard)
        cur := { cur with printed := copyCard, status := st' } }
  | none => st

/-- Flip an entering double-faced candidate to its back face for CR 616.1d / 701.27j / 701.28h / 712.11. -/
def flipCandidateToBackFace (cur : GameObject) (back : CardDef) : GameObject :=
  let keepToken := cur.printed.isToken
  let keepModal := cur.printed.isModalDfc || back.isModalDfc
  let newPrinted := { back with
    isToken := keepToken
    isModalDfc := keepModal
    otherFace := some { cur.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
  let cst := cur.status
  let st' :=
    if cst.faceDown then { cst with transformed := true }
    else { cst with transformed := true, prepared := back.entersPrepared }
  { cur with printed := newPrinted, status := st' }

@[noinline] private def applyEtbEntersBackFaceUp (st : EtbLoopState)
    (board : Game) (curBf : GameObject) (forceBackFace : Bool := false) : EtbLoopState :=
  let cur := st.cur
  if cur.status.transformed then st
  else
    let unmasked := board.unmaskedCopiableValues curBf
    if forceBackFace || canEnterTransformedFace unmasked then
      match unmasked.otherFace with
      | some back => { st with cur := flipCandidateToBackFace cur back }
      | none => st
    else st

@[noinline] private def applyEtbCandidateCopyAndFace (g : Game) (st : EtbLoopState)
    (spec : ReplacementSpec) (board : Game) (curBf : GameObject)
    (flatSelfReps : Array StaticReplacementSpec) (forceBackFace : Bool := false) :
    EtbLoopState × Array ReplacementId × Bool :=
  let cur := st.cur
  match spec.kind with
  | .entersUnderControl _ newCtrl =>
    ({ st with cur := { cur with controller := some newCtrl, defaultController := some newCtrl } }, #[], false)
  | .entersAsCopy _ template =>
    (applyEtbEntersAsCopy st spec board flatSelfReps template, #[], false)
  | .entersAsCopyCreatureUntilEot _ targetId =>
    (applyEtbEntersAsCopyUntilEot st board flatSelfReps targetId, #[], false)
  | .mimeoplasmExileCopy _ copyId powerId template extraCounters =>
    let st1 := applyEtbEntersAsCopy st spec board flatSelfReps template
    let st2 :=
      { st1 with
        rawCounters := if extraCounters > 0 then st1.rawCounters.add .plusOnePlusOne extraCounters else st1.rawCounters
        exileCardsOnEnter := st1.exileCardsOnEnter ++ #[(copyId, false), (powerId, false)] }
    (st2, #[], false)
  | .entersBackFaceUp _ =>
    (applyEtbEntersBackFaceUp st board curBf forceBackFace, #[], false)
  | .asEntersAttachAura _ hid =>
    if (g.findObject? hid).any (·.isOnBattlefield) then
      ({ st with cur := { cur with attachedTo := some hid } }, #[], false)
    else
      ({ st with stayInOriginNoAuraHost := true }, #[], true)
  | _ => (st, #[], false)

@[noinline] def applyEtbCandidateTapAndCounters (st : EtbLoopState)
    (spec : ReplacementSpec) (board : Game) :
    EtbLoopState × Array ReplacementId × Bool :=
  let cur := st.cur
  let ctrl := cur.controller.getD cur.owner
  match spec.kind with
  | .entersTappedSelf _
  | .entersTappedDeclinePayLife _ | .entersTappedDeclineBehold _
  | .entersTappedDeclineRevealHand _ =>
    ({ st with cur := { cur with status := { cur.status with tapped := true } } }, #[], false)
  | .entersUntappedPayLife _ _ =>
    (st, #[{ kind := .entersTappedDeclinePayLife, object := some cur.id, player := some ctrl }], false)
  | .entersUntappedBehold _ _ _ =>
    (st, #[{ kind := .entersTappedDeclineBehold, object := some cur.id, player := some ctrl }], false)
  | .entersUntappedRevealHand _ _ =>
    (st, #[{ kind := .entersTappedDeclineRevealHand, object := some cur.id, player := some ctrl }], false)
  | .mayEnterTappedGetCounters _ k n =>
    ({ st with
        cur := { cur with status := { cur.status with tapped := true } }
        playerCountersOnEnter := st.playerCountersOnEnter.push (ctrl, k, n) },
     #[{ kind := .declineMayEnterTappedGetCounters, object := some cur.id, player := some ctrl }], false)
  | .declineMayEnterTappedGetCounters _ =>
    let excl :=
      match spec.id.counterKind with
      | some k => #[{ kind := .mayEnterTappedGetCounters, object := some cur.id, player := some ctrl, counterKind := some k }]
      | none =>
        #[]
    -- Also exclude any matching accept id for this entering object.
    let acceptExcl : Array ReplacementId :=
      #[{ kind := .mayEnterTappedGetCounters, object := some cur.id, player := some ctrl, counterKind := some .rad }]
    (st, excl ++ acceptExcl, false)
  | .entersUntapped _ =>
    ({ st with cur := { cur with status := { cur.status with tapped := false } } }, #[], false)
  | .entersTappedAndAttacking _ tgt? =>
    let defTarget : Option AttackTarget :=
      cur.status.attackingTarget.orElse fun _ =>
        tgt?.bind (fun tgt => board.resolveEnteringAttackTarget? ctrl true (some tgt))
    ({ st with cur := { cur with status := { cur.status with tapped := true, attackingTarget := defTarget } } },
     #[], false)
  | .entersWithCountersSelf _ k n =>
    let cur' :=
      match spec.id.kind with
      | .escapesWithCounters _ =>
        { cur with status := { cur.status with escapeReplacementApplied := true } }
      | _ => cur
    if n > 0 then ({ st with cur := cur', rawCounters := st.rawCounters.add k n }, #[], false)
    else ({ st with cur := cur' }, #[], false)
  | .entersWithChosenCounter _ _ k n isEscape =>
    let cur' :=
      if isEscape then
        { cur with status := { cur.status with escapeReplacementApplied := true } }
      else cur
    if n > 0 then ({ st with cur := cur', rawCounters := st.rawCounters.add k n }, #[], false)
    else ({ st with cur := cur' }, #[], false)
  | .entersWithExtraCounters _ k n =>
    let isWeaver := spec.id.kind == .othersEnterWithPlusOneEqualToughness
    if n > 0 then
      ({ st with
          rawWeaverBonus := if isWeaver then st.rawWeaverBonus + n else st.rawWeaverBonus
          rawCounters := st.rawCounters.add k n },
       #[], false)
    else (st, #[], false)
  | .devourSacrifice _ instIdx _ =>
    let updated :=
      if st.devourCounts.any (fun (i, _) => i == instIdx) then
        st.devourCounts.map (fun (i, c) => if i == instIdx then (i, c + 1) else (i, c))
      else
        st.devourCounts.push (instIdx, 1)
    ({ st with devourCounts := updated }, #[], false)
  | .devourDone _ instIdx devourN =>
    let cnt := (st.devourCounts.find? (fun (i, _) => i == instIdx)).map Prod.snd |>.getD 0
    let total := cnt * devourN
    if total > 0 then
      ({ st with rawCounters := st.rawCounters.add .plusOnePlusOne total }, #[], false)
    else (st, #[], false)
  | .riotPlusOneCounter _ instIdx =>
    ({ st with rawCounters := st.rawCounters.add .plusOnePlusOne 1 },
     #[{ kind := .riotHaste instIdx, object := some cur.id, player := some ctrl }], false)
  | .riotHaste _ instIdx =>
    ({ st with riotHaste := true },
     #[{ kind := .riotPlusOneCounter instIdx, object := some cur.id, player := some ctrl }], false)
  | .entersWithKeywords _ kws =>
    ({ st with entersKeywords := KeywordAbility.merge st.entersKeywords kws }, #[], false)
  | .entersWithAddedSubtypes _ subs ctrPair? addTypes basePT? =>
    let merged := subs.foldl (fun acc s => if acc.contains s then acc else acc.push s) st.entersSubtypes
    let mergedTypes := addTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) st.entersTypes
    let nextCounters :=
      match ctrPair? with
      | some (k, n) => if n > 0 then st.rawCounters.add k n else st.rawCounters
      | none => st.rawCounters
    let nextPt := basePT?.orElse (fun _ => st.entersBasePtOnly?)
    ({ st with
        entersSubtypes := merged
        entersTypes := mergedTypes
        entersBasePtOnly? := nextPt
        rawCounters := nextCounters }, #[], false)
  | .asEntersBounceForCounters _ _ kind cnt =>
    let nextCounters := if cnt > 0 then st.rawCounters.add kind cnt else st.rawCounters
    ({ st with rawCounters := nextCounters },
     #[{ kind := .declineAsEntersBounceForCounters, object := some cur.id, player := some ctrl }], false)
  | .declineAsEntersBounceForCounters _ =>
    (st, #[], false)
  | .asEntersChoosePtAndKeyword _ p0 t0 kw =>
    ({ st with entersBasePt? := some (p0, t0, kw) }, #[], false)
  | .unleashPlusOneCounter _ instIdx =>
    ({ st with rawCounters := st.rawCounters.add .plusOnePlusOne 1 },
     #[{ kind := .unleashDecline instIdx, object := some cur.id, player := some ctrl }], false)
  | .unleashDecline _ instIdx =>
    (st, #[{ kind := .unleashPlusOneCounter instIdx, object := some cur.id, player := some ctrl }], false)
  | .amplifyReveal _ instIdx cardId =>
    let updated :=
      if st.amplifyPicked.any (fun (i, _) => i == instIdx) then
        st.amplifyPicked.map fun (i, ids) =>
          if i == instIdx then (i, if ids.contains cardId then ids else ids.push cardId) else (i, ids)
      else
        st.amplifyPicked.push (instIdx, #[cardId])
    ({ st with amplifyPicked := updated }, #[], false)
  | .amplifyDone _ instIdx amplifyN =>
    let picked := (st.amplifyPicked.find? (fun (i, _) => i == instIdx)).map Prod.snd |>.getD #[]
    let total := picked.size * amplifyN
    if total > 0 then
      ({ st with rawCounters := st.rawCounters.add .plusOnePlusOne total }, #[], false)
    else (st, #[], false)
  | .entersRemovingAllCounters _ _ addKind mult chosen =>
    if chosen.isEmpty then
      let total := st.removeAllCountersCount * mult
      if total > 0 then
        ({ st with rawCounters := st.rawCounters.add addKind total }, #[], false)
      else (st, #[], false)
    else
      let addedRemoved := chosen.foldl (fun acc tid =>
        match board.findObject? tid with
        | some o => acc + o.status.counters.foldl (fun s (_, n) => s + n) 0
        | none => acc) 0
      ({ st with
          removeAllCountersTargets := st.removeAllCountersTargets ++ chosen
          removeAllCountersCount := st.removeAllCountersCount + addedRemoved }, #[], false)
  | .entersExilingCardsForCounters _ addKind perCard linkToSource chosen =>
    if chosen.isEmpty then
      let total := st.exileCardsCount * perCard
      if total > 0 then
        ({ st with rawCounters := st.rawCounters.add addKind total }, #[], false)
      else (st, #[], false)
    else
      ({ st with
          exileCardsOnEnter := st.exileCardsOnEnter ++ chosen.map (·, linkToSource)
          exileCardsCount := st.exileCardsCount + chosen.size }, #[], false)
  | .entersDiscardingForKeywordCounters _ keywordCounters chosen =>
    if chosen.isEmpty then
      if st.discardCardsOnEnter.isEmpty then
        ({ st with discardsExecuted := true }, #[], false)
      else
        ({ st with discardKeywordPool := keywordCounters }, #[], false)
    else
      ({ st with
          discardCardsOnEnter := st.discardCardsOnEnter ++ chosen
          discardKeywordPool := keywordCounters }, #[], false)
  | _ => (st, #[], false)

/-- Apply one chosen ETB replacement effect inside `applyEtbReplacements`. -/
@[noinline] def applyEtbCandidate (g : Game) (st : EtbLoopState)
    (chosen : ReplacementCandidate) (spec : ReplacementSpec) (board : Game)
    (curBf : GameObject) (flatSelfReps : Array StaticReplacementSpec)
    (forceBackFace : Bool := false) :
    EtbLoopState × Array ReplacementId × Bool :=
  let ctrl := st.cur.controller.getD st.cur.owner
  let nextCause :=
    match spec.kind with
    | .asEntersAttachAura .. => st.curCause
    | _ => g.wrapReplacedCause chosen.id st.curCause (some ctrl)
  let st := { st with curCause := nextCause }
  match spec.kind with
  | .asEntersChooseColor .. | .asEntersChooseTwoColors .. | .asEntersBuddyList .. | .asEntersChooseCreatureType .. | .asEntersChoosePlaneswalkerType .. | .asEntersChooseOdd ..
  | .asEntersChooseCardName .. | .asEntersChooseCardType .. | .asEntersChooseBasicLandType ..
  | .asEntersChooseAnchor ..
  | .asEntersChooseNumber .. | .asEntersPayLife .. | .asEntersChooseProtector .. | .asEntersChoosePlayer ..
  | .asEntersChooseTwoPlayers .. =>
    applyEtbCandidateChoice st spec.kind
  | .entersUnderControl .. | .entersAsCopy .. | .entersAsCopyCreatureUntilEot ..
  | .mimeoplasmExileCopy .. | .entersBackFaceUp .. | .asEntersAttachAura .. =>
    applyEtbCandidateCopyAndFace g st spec board curBf flatSelfReps forceBackFace
  | .declineEntersAsCopy _ => (st, #[], false)
  | _ =>
    applyEtbCandidateTapAndCounters st spec board

/-- Augment the CR 614.12 lookahead board with accumulated ETB characteristic
modifications (`entersSubtypes`, `entersKeywords`, `riotHaste`) from earlier
passes of `applyEtbReplacements` so subsequent entry replacements see the
permanent's updated hypothetical battlefield characteristics. -/
def mkEtbLookaheadBoard (g : Game) (cur : GameObject) (st : EtbLoopState)
    (preBattlefield : Option (Array GameObject))
    (originStackId? : Option ObjectId) : Game :=
  let board := mkEtbStackCharBoard g
    (g.preBatchAuraBoard preBattlefield (enteringId? := some cur.id)) cur originStackId?
  let kws :=
    if st.riotHaste then KeywordAbility.merge st.entersKeywords #[Keyword.haste]
    else st.entersKeywords
  if st.entersSubtypes.isEmpty && st.entersTypes.isEmpty && st.entersBasePtOnly?.isNone && kws.isEmpty then board
  else
    let nextId := board.activeEffects.foldl (fun m (eid, _) => max m (eid.raw + 1)) (max 1 board.nextEffectId)
    let effs1 :=
      if st.entersSubtypes.isEmpty && st.entersTypes.isEmpty then board.activeEffects
      else
        board.activeEffects.push
          (⟨nextId⟩, .layered (.objects #[cur.id]) (.types .add st.entersTypes st.entersSubtypes #[]) .indefinite)
    let effs2 :=
      if kws.isEmpty then effs1
      else
        effs1.push
          (⟨nextId + 1⟩, .layered (.objects #[cur.id]) (.abilities { keywords := kws } .none) .indefinite)
    let effs3 :=
      match st.entersBasePtOnly? with
      | some (p0, t0) => effs2.push (⟨nextId + 2⟩, .layered (.objects #[cur.id]) (.ptSet p0 t0) .indefinite)
      | none => effs2
    { board with activeEffects := effs3 }

def applyEtbReplacements (g : Game) (candidate : GameObject)
    (fromStackTime : Nat := 0) (applyHope : Bool := true)
    (asOf : Nat := g.timestamp) (extraCounters : CounterBag := #[])
    (leavingPlay : Bool := false) (forceBackFace : Bool := false)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (order : Array ReplacementId := g.replacementOrder)
    (nonCastBattlefield : Bool := false)
    (preBattlefield : Option (Array GameObject) := none)
    (originStackId? : Option ObjectId := none)
    (coEnteringIds : Array ObjectId := #[])
    (resumeState? : Option (EtbLoopState × Array ReplacementId) := none)
    (onlyEnchantCreatures : Bool := false) : EtbReplacementResult := Id.run do
  let _ := asOf
  let preBfOk (c : GameObject) : Bool :=
    c.isOnBattlefield && c.id != candidate.id &&
      (g.findObject? c.id).any GameObject.isOnBattlefield &&
      match preBattlefield with
      | some pb => pb.any (fun pre => pre.id == c.id && pre.isOnBattlefield)
      | none =>
        g.currentBatch.isNone ||
          g.openBatch.objects.any (fun pre => pre.id == c.id && pre.isOnBattlefield)
  let (initSt, initApplied) : EtbLoopState × Array ReplacementId :=
    match resumeState? with
    | some (savedSt, savedApplied) =>
      let oldId := savedSt.cur.id
      let remapId (oid : ObjectId) : ObjectId :=
        if oid == oldId then candidate.id else oid
      let remapRid (rid : ReplacementId) : ReplacementId :=
        { rid with
          object := rid.object.map remapId
          grantor := rid.grantor.map remapId }
      let st0 : EtbLoopState :=
        { savedSt with cur := { savedSt.cur with id := candidate.id, timestamp := candidate.timestamp } }
      let app0 :=
        savedApplied.foldl (fun acc rid =>
          let acc1 := if acc.contains rid then acc else acc.push rid
          let remapped := remapRid rid
          if acc1.contains remapped then acc1 else acc1.push remapped) applied
      (st0, app0)
    | none =>
      let initRawCounters0 : CounterBag :=
        if fromStackTime > 0 then CounterBag.add #[] .time fromStackTime else #[]
      let initRawCounters : CounterBag :=
        extraCounters.foldl (fun (bag : CounterBag) (k, n) => if n > 0 then CounterBag.add bag k n else bag) initRawCounters0
      ({ cur := candidate, rawCounters := initRawCounters, curCause := cause }, applied)
  let loop :=
    g.runReplacementLoop (α := EtbLoopState)
      (β := ReplacementSpec × Game × GameObject × Array StaticReplacementSpec)
      (init := initSt)
      (applied := initApplied)
      (order := order)
      (maxSteps := 128)
      (collectCandidates := fun st curApplied curOrder =>
        let cur := st.cur
        let ctrl := cur.controller.getD cur.owner
        let curBf : GameObject :=
          { cur with zone := .battlefield, controller := some ctrl, defaultController := some ctrl }
        let board := mkEtbLookaheadBoard g cur st preBattlefield originStackId?
        let bc := board.baseCard curBf
        let retains := board.retainsPrintedAbilities curBf
        let sas := board.staticAbilities curBf
        let (flatSelfReps, escapeFlatIndices) : Array StaticReplacementSpec × Array Nat :=
          if cur.status.faceDown then (#[], #[])
          else
            sas.foldl (fun (acc, escIdxs) ab =>
              match ab with
              | .replacement cond? spec =>
                let condObj :=
                  match originStackId? with
                  | some sid => { curBf with id := sid }
                  | none => curBf
                if cond?.all (fun c =>
                    board.evalStaticCondFull (if condUsesCastPred c then condObj else curBf) ctrl c preBfOk) then
                  let flat := spec.flatten
                  let escIdxs' :=
                    if cond? == some (.castPred (.escapePaid .this)) then
                      (List.range flat.size).foldl (fun a i => a.push (acc.size + i)) escIdxs
                    else escIdxs
                  (acc ++ flat, escIdxs')
                else (acc, escIdxs)
              | _ => (acc, escIdxs)) (#[], #[])
        let specs0 : Array ReplacementSpec :=
          if !cur.status.faceDown && !cur.status.tapped && board.selfEntersTapped ctrl curBf preBfOk then
            #[{
              id := { kind := .entersTappedSelf, object := some cur.id }
              source := some cur.id
              controller := some ctrl
              affectedPlayer := ctrl
              kind := .entersTappedSelf cur.id
            }]
          else #[]
        let specs1 := collectEtbSelfInteractive g board cur curBf ctrl flatSelfReps
          curApplied curOrder preBfOk originStackId? coEnteringIds specs0
          (escapeFlatIndices := escapeFlatIndices)
        let specs2 := collectEtbSelfCountersAndCopy g board cur curBf ctrl bc flatSelfReps
          curApplied preBfOk originStackId? specs1
          (escapeFlatIndices := escapeFlatIndices)
        let (st', specs) := collectEtbOtherReplacements g board cur curBf ctrl bc
          retains applyHope leavingPlay forceBackFace nonCastBattlefield
          preBattlefield curApplied preBfOk originStackId? st specs2
          (onlyEnchantCreatures := onlyEnchantCreatures)
        (st', specs.map (fun s =>
          ((ReplacementOrPrevention.replacement s).toCandidate, (s, board, curBf, flatSelfReps)))))
      (applyChosen := fun st chosen (spec, board, curBf, flatSelfReps) =>
        applyEtbCandidate g st chosen spec board curBf flatSelfReps forceBackFace)
  let cur := loop.state.cur
  let rawCounters := loop.state.rawCounters
  let rawWeaverBonus := loop.state.rawWeaverBonus
  let tempCopy := loop.state.tempCopy
  let stayInOriginNoAuraHost := loop.state.stayInOriginNoAuraHost
  let stayInOriginInstantOrSorcery := loop.state.stayInOriginInstantOrSorcery
  let stayInOriginNotDfc := loop.state.stayInOriginNotDfc
  let riotHaste := loop.state.riotHaste
  let exileCopiedTarget := loop.state.exileCopiedTarget
  let mut curApplied := loop.applied
  let mut curCause := loop.state.curCause
  let mut curOrder := loop.remainingOrder
  let mut choice? := loop.choice?
  let mut bag : CounterBag := #[]
  let mut weaverBonus : Nat := 0
  let needsPreEnterDiscards : Bool :=
    choice?.isNone && !stayInOriginNoAuraHost && !stayInOriginInstantOrSorcery && !stayInOriginNotDfc &&
      !loop.state.discardCardsOnEnter.isEmpty && !loop.state.discardsExecuted
  -- CR 616.1g / 122.6: evaluate contained counter-putting replacements once per
  -- `CounterKind` on the combined entering counter bag after CR 616.1a–f.
  if choice?.isNone && !needsPreEnterDiscards && !stayInOriginNoAuraHost && !stayInOriginInstantOrSorcery && !stayInOriginNotDfc && !rawCounters.isEmpty then
    let effCtrl := cur.controller.getD cur.owner
    let enterTarget : GameObject :=
      { cur with zone := .battlefield, controller := some effCtrl, defaultController := some effCtrl }
    let board := mkEtbLookaheadBoard g cur loop.state preBattlefield originStackId?
    for (k, rawN) in rawCounters do
      if rawN > 0 && choice?.isNone then
        let (n', app', c', subChoice?, ord') :=
          board.replaceCountersPutChoice enterTarget k rawN
            (putter := some effCtrl) (entersWith := true)
            (entering := some enterTarget)
            (applied := curApplied) (cause := curCause) (order := curOrder)
            (preBattlefield := preBattlefield)
            (originStackId? := originStackId?)
        curOrder := ord'
        match subChoice? with
        | some ch => choice? := some ch
        | none =>
          if k == .plusOnePlusOne && rawWeaverBonus > 0 then
            weaverBonus :=
              if rawWeaverBonus >= rawN then n'
              else n' - (n' * (rawN - rawWeaverBonus)) / rawN
          bag := bag.add k n'
          curApplied := app'
          curCause := c'
  let curBase0 :=
    match tempCopy with
    | some (origPrinted, _) => { cur with printed := origPrinted, isCopy := candidate.isCopy }
    | none => cur
  -- CR 301.5e / 301.6 / 303.4h: If an effect attempts to put an Equipment, Fortification, or
  -- non-Aura permanent onto the battlefield attached to an object it can't legally be attached to,
  -- an undefined object, or a player, it enters the battlefield unattached.
  let curBase :=
    if choice?.isNone && !needsPreEnterDiscards && !stayInOriginNoAuraHost && !stayInOriginInstantOrSorcery &&
        !stayInOriginNotDfc && (curBase0.attachedTo.isSome || curBase0.attachedToPlayer.isSome) then
      let effCtrl := cur.controller.getD cur.owner
      let enterTarget : GameObject :=
        { cur with zone := .battlefield, controller := some effCtrl, defaultController := some effCtrl }
      let board := mkEtbLookaheadBoard g cur loop.state preBattlefield originStackId?
      if board.isAura enterTarget then curBase0
      else
        let canAttachNonAura (host : GameObject) : Bool :=
          enterTarget.isOnBattlefield && host.isOnBattlefield && enterTarget.id != host.id &&
            if board.isBattle enterTarget then false
            else if board.isCreature enterTarget then
              board.isEquipment enterTarget && !board.isFortification enterTarget &&
                KeywordAbility.hasReconfigure (board.currentKeywords enterTarget) &&
                board.isCreature host && !board.protectedFrom host enterTarget
            else if board.isEquipment enterTarget || board.isFortification enterTarget then
              (!board.isEquipment enterTarget || board.isCreature host) &&
                (!board.isFortification enterTarget || board.isLand host) &&
                !board.protectedFrom host enterTarget
            else false
        let nextAttachedTo : Option ObjectId :=
          match curBase0.attachedTo with
          | none => none
          | some hid =>
            match board.findObject? hid with
            | some host => if canAttachNonAura host then some hid else none
            | none => none
        { curBase0 with attachedTo := nextAttachedTo, attachedToPlayer := none }
    else curBase0
  let finalObj :=
    if bag.isEmpty then curBase
    else { curBase with status := curBase.status.withCounterBag bag }
  return {
    candidate := finalObj
    entersWith := bag
    weaverBonus := weaverBonus
    applied := curApplied
    cause := curCause
    choice? := choice?
    tempCopyUntilEot := tempCopy
    stayInOriginNoAuraHost := stayInOriginNoAuraHost
    stayInOriginInstantOrSorcery := stayInOriginInstantOrSorcery
    stayInOriginNotDfc := stayInOriginNotDfc
    riotHaste := riotHaste
    exileCopiedTarget := exileCopiedTarget
    removeAllCountersTargets := loop.state.removeAllCountersTargets
    exileCardsOnEnter := loop.state.exileCardsOnEnter
    discardCardsOnEnter := loop.state.discardCardsOnEnter
    discardKeywordPool := loop.state.discardKeywordPool
    needsPreEnterDiscards := needsPreEnterDiscards
    buddyListSub? := loop.state.buddyListSub?
    entersKeywords := loop.state.entersKeywords
    entersSubtypes := loop.state.entersSubtypes
    entersTypes := loop.state.entersTypes
    entersBasePt? := loop.state.entersBasePt?
    entersBasePtOnly? := loop.state.entersBasePtOnly?
    playerCountersOnEnter := loop.state.playerCountersOnEnter
    etbResume? := if choice?.isSome || needsPreEnterDiscards then some (loop.state, loop.applied) else none
  }

end Game
end Mtg.Engine
