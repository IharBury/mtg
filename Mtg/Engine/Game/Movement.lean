import Mtg.Engine.Game.Allocation
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Game.EvalExpr

/-!
# Zone changes (CR 400)

Exile-instead-of-dying replacement effects (CR 614.6), dying triggers,
`move` — the single zone-change routine — simultaneous moves to the
graveyard, and putting cards onto the battlefield (CR 611.3 / 603.6).
-/

namespace Mtg.Engine
namespace Game

/-- The exiled copy of `srcId`'s prepare spell ceases to exist, parameterized by
`MovementHooks` for use inside `Movement.move`. -/
private def removePreparedCopyWith (g : Game) (hooks : MovementHooks) (srcId : ObjectId)
    (cause : Option EventCause := some (.stateBased .copyOutsideStackOrBf)) : Game :=
  match g.preparedCopyOf? srcId with
  | some c =>
    let cName := g.name c
    (g.ceaseToExistWith hooks c.id (cause := cause)).logMsg s!"The copy of {cName} in exile ceases to exist"
  | none => g

/-- Reflexive bonus token spec created by `o`'s exile-instead-of-dying replacement
(CR 603.12, e.g. Head of the Hunt "When you do, create a 2/2 green Wolf creature token").
Non-reflexive replacement tokens (CR 614.1a, e.g. Kalitas, Traitor of Ghet) are created
directly during the move via `ZoneMoveReplacementResult.exileCreateTokens`. -/
def exileOppDeathBonusToken? (g : Game) (o : GameObject) : Option TokenSpec :=
  (g.staticAbilities o).findSome? fun ab =>
    match ab with
    | .replacement _ rspec =>
      rspec.flatten.findSome? fun
        | .exileInsteadOfDying _ (some tok) _ true _ => some tok
        | _ => none
    | _ => none

/-- True when `o` queues a reflexive bonus-token trigger after that replacement (Head of the Hunt). -/
def createsWolfOnOppExileDeath? (g : Game) (o : GameObject) : Bool :=
  (g.exileOppDeathBonusToken? o).isSome

/-- Result of running the CR 616.1 replacement loop on a proposed zone move. -/
structure ZoneMoveReplacementResult where
  dest : Zone
  exileInstead : Bool := false
  finalityExile : Bool := false
  shuffleIntoLibrary : Bool := false
  revealOnReplace : Bool := false
  libraryPosition? : Option LibraryPosition := none
  declinedLengSources : Array ObjectId := #[]
  reboundController? : Option PlayerId := none
  /-- True when CR 702.27a Buyback replaced a resolving spell's graveyard move with owner's hand. -/
  buybackReturned : Bool := false
  /-- Controller when CR 716.3d Adventure replaced a resolving Adventure spell's graveyard move with exile. -/
  adventureController? : Option PlayerId := none
  /-- `(owner, madnessCosts)` when CR 702.35a Madness replaced a discard-to-graveyard with exile. -/
  madnessDiscard : Option (PlayerId × Array CostSpec) := none
  /-- Counters to put on the card in exile when a replacement exiles it with counters (Dauthi Voidwalker). -/
  exileCounters : Array CounterKind := #[]
  /-- Counters to put on the permanent as it enters the battlefield when a zone-move replacement puts it onto the battlefield with counters (Dodecapod). -/
  enterCounters : CounterBag := #[]
  /-- True when an exile-spell-on-resolve replacement also plots the exiled card (Lilah, Undefeated Slickshot). -/
  exileBecomesPlotted : Bool := false
  /-- True when an exile-spell-on-resolve replacement grants suspend to the exiled card if it doesn't have suspend (Gandalf of the Secret Fire). -/
  exileGrantSuspend : Bool := false
  /-- Source permanent to link the exiled spell card to when exiled on resolution (Forger's Foundry). -/
  exileLinkToSource? : Option ObjectId := none
  /-- Life-gain side effects bundled with an exile-instead-of-dying replacement (CR 614.6). -/
  exileGainLife : Array (PlayerId × Nat) := #[]
  /-- Life-loss side effects bundled with an exile-instead-of-dying replacement (The Doctor's Tomb). -/
  exileLoseLife : Array (PlayerId × Nat) := #[]
  /-- Direct non-reflexive token-creation side effects bundled with an exile-instead-of-dying
  replacement (CR 614.1a / 614.6, e.g. Kalitas, Traitor of Ghet). -/
  exileCreateTokens : Array (PlayerId × TokenSpec) := #[]
  headSource : Option GameObject := none
  applied : Array ReplacementId := #[]
  cause : Option EventCause := none
  choice? : Option (PlayerId × Array ReplacementId) := none
deriving Inhabited, BEq

/-- Pre-batch game state and object snapshot for `old` when an enclosing
simultaneous batch (`openBatch*`) already held `old` in `old.zone` before any
co-departing permanent or SBA mutation changed `g` (CR 603.10a / 608.2h / 704.8). -/
private def preBatchBoardFor (g : Game) (old : GameObject) : Game × GameObject :=
  if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
    let preG := g.withOpenBatchSnapshot
    match preG.findObject? old.id with
    | some preOld =>
      if preOld.zone == old.zone && preOld.status.phasedOut == old.status.phasedOut then
        (preG, preOld)
      else (g, old)
    | none => (g, old)
  else (g, old)

/-- Install the battlefield-arrival continuous effects shared across speculative ETB
probing (`gForArrival`), post-move snapshot projection (`gWithFresh`), and real
event-recorded arrival (`record := true`). -/
private def installArrivalEffects (g : Game) (newId : ObjectId)
    (tempCopyUntilEot : Option (CardDef × CardDef))
    (impendingNotCreature returnedAsArtifact onlyFoodArtifact : Bool)
    (enterMods : Array EnterMod)
    (record : Bool)
    (baseCause : Option EventCause := none)
    (dedupSubtypeObj? : Option GameObject := none)
    (betweenBaseAndMods : Game → Game := id)
    (hooks? : Option MovementHooks := none)
    (riotHaste : Bool := false)
    (entersKeywords : Array KeywordAbility := #[])
    (entersSubtypes : Array CardSubtype := #[])
    (entersTypes : Array CardType := #[])
    (entersBasePt? : Option (Int × Int × KeywordAbility) := none)
    (entersBasePtOnly? : Option (Int × Int) := none) : Game := Id.run do
  let addEff (st : Game) (eff : ContinuousEffectSpec) (c : Option EventCause) : Game :=
    if record then
      match hooks? with
      | some hooks => st.createEffectWith hooks eff (cause := c)
      | none => st.createEffectNoReconcile eff (cause := c)
    else
      { st with
        activeEffects := st.activeEffects.push (⟨st.nextEffectId⟩, eff)
        nextEffectId := st.nextEffectId + 1 }
  let mut g' := g
  if let some (_, copyCard) := tempCopyUntilEot then
    g' := addEff g' (.copy newId copyCard (untilEot := true)) baseCause
  -- A permanent whose spell was cast for its impending cost enters with its time
  -- counters and isn't a creature while it has one (CR 702.176, rulings 967 / 970).
  if impendingNotCreature then
    g' := addEff g' (.notACreature newId) (some (.gameRule .impending))
  if returnedAsArtifact then
    g' := addEff g' (.returnedAsArtifact newId) baseCause
  if onlyFoodArtifact then
    g' := addEff g' (.onlyFoodArtifact newId) baseCause
  if riotHaste then
    g' := addEff g' (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite) baseCause
  if !entersKeywords.isEmpty then
    g' := addEff g' (.layered (.objects #[newId]) (.abilities { keywords := entersKeywords } .none) .indefinite) baseCause
  if !entersSubtypes.isEmpty || !entersTypes.isEmpty then
    g' := addEff g' (.layered (.objects #[newId]) (.types .add entersTypes entersSubtypes #[]) .indefinite) baseCause
  if let some (p0, t0) := entersBasePtOnly? then
    g' := addEff g' (.layered (.objects #[newId]) (.ptSet p0 t0) .indefinite) baseCause
  if let some (p0, t0, kw) := entersBasePt? then
    let baseCard? :=
      (dedupSubtypeObj?.orElse fun _ => g'.findObject? newId).map fun obj => g'.copiableValues obj
    if let some base := baseCard? then
      let copyCard : CardDef := { base with
        power := some (.fixed p0)
        toughness := some (.fixed t0)
        keywords := KeywordAbility.merge base.keywords #[kw] }
      g' := addEff g' (.copy newId copyCard (untilEot := false)) baseCause
  g' := betweenBaseAndMods g'
  for m in enterMods do
    match m with
    | .loseAllAbilities =>
      g' := addEff g' (.layered (.objects #[newId]) (.abilities {} .all) .indefinite) baseCause
    | .keywords k =>
      g' := addEff g' (.layered (.objects #[newId]) (.abilities { keywords := k } .none) .indefinite) baseCause
    | .additionalSubtype subtype =>
      let alreadyHas :=
        if record then
          match g'.findObject? newId with
          | some cur => g'.hasSubtype cur subtype
          | none => true
        else
          dedupSubtypeObj?.any (fun obj => g'.hasSubtype obj subtype)
      if !alreadyHas then
        g' := addEff g' (.additionalSubtype newId subtype (dedup := true)) baseCause
    | .assimilate =>
      let borgLayer : LayerEffect := .types .setAndKeepNoncreatureSubtypes #[.artifact, .creature] #[.borg] #[]
      g' := addEff g' (.layered (.objects #[newId]) borgLayer .indefinite) baseCause
    | .onlyTreasureArtifact =>
      g' := addEff g' (.layered (.objects #[newId]) (.types .set #[.artifact] #[.treasure] #[]) .indefinite) baseCause
      g' := addEff g' (.layered (.objects #[newId])
        (.abilities { activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] } .none) .indefinite) baseCause
    | .typeMod tm =>
      let typeLayer : LayerEffect :=
        .types tm.mode tm.types tm.subtypes tm.supertypes
          tm.removeTypes tm.removeSubtypes tm.removeSupertypes
          tm.removeAllCreatureTypes tm.removeAllLandTypes
      g' := addEff g' (.layered (.objects #[newId]) typeLayer .indefinite) baseCause
    | .enchantRestriction slot =>
      g' := addEff g' (.layered (.objects #[newId])
        (.abilities { enchantRestrictionOverride? := some slot } .none) .indefinite) baseCause
    | _ => pure ()
  return g'

/-- CR 108.2b / 111.1 / 111.6 / 111.13 / 707.10a: True when `o` matches a graveyard
replacement's `"a card"` (`includeTokens = false`) or `"a card or token"`
(`includeTokens = true`) subject. A non-token copy of a spell on the stack is
neither a card nor a token. -/
private def matchesGraveyardCardOrToken (o : GameObject) (includeTokens : Bool) : Bool :=
  if o.printed.isToken then includeTokens
  else
    !o.isCopy && o.abilityEffect.isNone && o.triggeredAbility.isNone &&
      (o.zone != .command || !o.printed.types.isEmpty)

/-- Internal CR 616.1 replacement loop for `old` moving from `old.zone` to
an already-CR 400.3-clamped `initialDest` (CR 614.1a / 614.5 / 614.6 / 616.1). -/
private def replaceZoneMoveCore (g : Game) (old : GameObject) (beforeSnap : EventObject)
    (initialDest : Zone) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) : ZoneMoveReplacementResult := Id.run do
  let (board, boardOld) := preBatchBoardFor g old
  let oldCtrl := (board.controllerOf boardOld).orElse (fun _ => lkiController?)
  let affected := oldCtrl.getD old.owner
  let bf := preBattlefield.getD board.battlefield
  let init : ZoneMoveReplacementResult := { dest := initialDest, cause := cause }
  let res :=
    g.runReplacementLoopPure init
      (fun st => Id.run do
        let curDest := st.dest
        let discarded :=
          verb == some .discard ||
            match old.zone, curDest with
            | .hand p, .graveyard q => p == q
            | _, _ => false
        let proposedCause := g.resolveOptionalCause st.cause (fallbackCtrl := some affected)
        let proposed :=
          GameEvent.moved g.turnNumber beforeSnap old.zone curDest (discarded := discarded)
            (verb := verb) (actor := actor) (libraryPosition := libraryPosition) (cause := proposedCause)
        let mut specs : Array (ReplacementSpec × Option GameObject × Bool) := #[]
        -- CR 702.34a: flashback exiles the spell whenever it would leave the stack for anywhere
        -- else — but only a spell actually cast via Flashback (`castViaFlashback`), not any
        -- non-free graveyard cast (Bilbo's `mayCastFromGraveyard` is `CastWay.normal`).
        let hasFlashback := g.castViaFlashback old
        if proposed.watches .wouldLeaveStack && hasFlashback && !old.isCopy && curDest != .exile then
          specs := specs.push (
            { id := { kind := .flashbackExile, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfStackLeave (some old.id) }, none, false)
        -- CR 702.180a: harmonize exiles the spell whenever it would leave the stack for anywhere else.
        let hasHarmonize := g.castViaHarmonize old
        if proposed.watches .wouldLeaveStack && hasHarmonize && !old.isCopy && curDest != .exile then
          specs := specs.push (
            { id := { kind := .harmonizeExile, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfStackLeave (some old.id) }, none, false)
        -- CR 702.127a: aftermath exiles a spell cast from a graveyard whenever it would leave the stack for anywhere else.
        let hasAftermath := g.castViaAftermath old
        if proposed.watches .wouldLeaveStack && hasAftermath && !old.isCopy && curDest != .exile then
          specs := specs.push (
            { id := { kind := .aftermathExile, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfStackLeave (some old.id) }, none, false)
        -- CR 702.133a: jump-start exiles a spell cast using its jump-start ability instead of
        -- putting it anywhere else any time it would leave the stack.
        let hasJumpStart := g.castViaJumpStart old
        if proposed.watches .wouldLeaveStack && hasJumpStart && !old.isCopy && curDest != .exile then
          specs := specs.push (
            { id := { kind := .jumpStartExile, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfStackLeave (some old.id) }, none, false)
        -- CR 702.196a: beam me up exiles the spell instead of putting it anywhere else when leaving the stack.
        let hasBeamMeUp := GameEvent.beamMeUpPaid g.events old.id
        if proposed.watches .wouldLeaveStack && hasBeamMeUp && !old.isCopy && curDest != .exile then
          specs := specs.push (
            { id := { kind := .beamMeUpExile, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfStackLeave (some old.id) }, none, false)
        -- CR 702.88a: rebound exiles a resolving spell cast from its controller's own hand
        -- instead of putting it into their graveyard as it resolves (participates in CR 616.1).
        if verb == some .resolve && proposed.watches .wouldEnterGraveyardFromStack &&
            g.hasRebound old && !old.isCopy &&
            GameEvent.castFromControllersHand g.events old.id old.isCopy then
          let rbCtrl := oldCtrl.getD old.owner
          specs := specs.push (
            { id := { kind := .reboundExile, object := some old.id }
              source := some old.id
              controller := some rbCtrl
              affectedPlayer := affected
              kind := .reboundExile old.id rbCtrl }, none, false)
        -- CR 702.27a / 707.10: buyback puts a resolving spell (including a copy whose
        -- copied buyback cost was paid) into its owner's hand instead of into that player's
        -- graveyard as it resolves (CR 616.1); CR 704.5e / 707.10a then ceases any copy in
        -- hand to exist on the next SBA pass.
        if verb == some .resolve && proposed.watches .wouldEnterGraveyardFromStack &&
            g.hasBuyback old && GameEvent.wasBuybackPaid g.events old.id then
          specs := specs.push (
            { id := { kind := .buybackReturnToHand, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .buybackReturnToHand old.id }, none, false)
        -- CR 716.3d: Adventure exiles a resolving Adventure spell instead of putting it into
        -- its owner's graveyard (participates in CR 616.1 alongside Buyback / other replacements).
        if verb == some .resolve && proposed.watches .wouldEnterGraveyardFromStack &&
            old.isAdventureSpell && !old.isCopy then
          let advCtrl := oldCtrl.getD old.owner
          specs := specs.push (
            { id := { kind := .adventureExile, object := some old.id }
              source := some old.id
              controller := some advCtrl
              affectedPlayer := affected
              kind := .adventureExile old.id advCtrl }, none, false)
        -- CR 721.3c–d: Omen shuffles a resolving Omen spell (including a copy of an Omen spell)
        -- into its owner's library instead of putting it into its owner's graveyard
        -- (participates in CR 616.1 alongside Buyback).
        if verb == some .resolve && proposed.watches .wouldEnterGraveyardFromStack &&
            old.isOmenSpell then
          specs := specs.push (
            { id := { kind := .omenShuffle, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .omenShuffle old.id }, none, false)
        -- Bilbo, Thief in the Night: instant/sorcery cast this way is exiled instead of going to graveyard.
        if proposed.watches .wouldEnterGraveyardFromStack && g.exileInstantSorceryInstead old &&
            g.isInstantOrSorcery old && !old.isCopy then
          specs := specs.push (
            { id := { kind := .exileInstantSorceryInstead, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfGraveyard (some old.id) false }, none, false)
        -- Until-EOT exile-if-dies replacement (Smite, etc.).
        if proposed.watches .wouldEnterGraveyardFromBattlefield && g.untilEotExileIfDies old then
          specs := specs.push (
            { id := { kind := .untilEotExileIfDies, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfGraveyard (some old.id) false }, none, false)
        -- Finality counter replacement (CR 122.1h).
        if proposed.watches .wouldEnterGraveyardFromBattlefield && old.status.finality > 0 then
          specs := specs.push (
            { id := { kind := .finalityCounterExile, object := some old.id }
              source := some old.id
              controller := oldCtrl
              affectedPlayer := affected
              kind := .exileInsteadOfGraveyard (some old.id) false }, none, true)
        -- Creature/permanent death-to-exile replacements (Head of the Hunt, Kalitas, The Doctor's Tomb, CR 614.6).
        if proposed.watches .wouldDie then
          for src in board.battlefieldAndEmblems do
            if src.id != old.id then
              let srcCtrl := (board.controllerOf src).getD src.owner
              let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
              let matchingRepl? : Option Bool :=
                (board.staticAbilities src).findSome? fun ab =>
                  match ab with
                  | .replacement cond? spec =>
                    if cond?.all (EvalExpr.evalCondition board env) then
                      spec.flatten.findSome? fun
                        | .exileInsteadOfDying sc bonusTok? _ refl _ =>
                          if EvalExpr.evalObjectPred board env (.live boardOld) sc.pred then
                            some (bonusTok?.isSome && refl)
                          else none
                        | _ => none
                    else none
                  | _ => none
              if let some hasReflexiveTok := matchingRepl? then
                specs := specs.push (
                  { id := { kind := .exileOppDeath, object := some src.id }
                    source := some src.id
                    controller := some srcCtrl
                    affectedPlayer := affected
                    kind := .exileInsteadOfGraveyard (some old.id) hasReflexiveTok },
                  some src, false)
        -- CR 614.1a: self leave-battlefield exile replacement static ability
        -- (e.g. granted by Realmbreaker, the Invasion Tree; removable in Layer 6 by Dress Down).
        if old.zone == .battlefield && curDest != .battlefield && curDest != .exile then
          let selfStatics := board.staticAbilities boardOld
          let selfEnv : EvalEnv := { controller := oldCtrl.getD old.owner, sourceId := some old.id }
          let selfExileOnLeave : Bool :=
            selfStatics.any fun ab =>
              match ab with
              | .replacement cond? spec =>
                cond?.all (EvalExpr.evalCondition board selfEnv) &&
                  spec.flatten.any fun
                    | .exileSelfIfWouldLeaveBattlefield => true
                    | _ => false
              | _ => false
          if selfExileOnLeave then
            specs := specs.push (
              { id := { kind := .exileIfLeavesBattlefield, object := some old.id }
                source := some old.id
                controller := oldCtrl
                affectedPlayer := affected
                kind := .exileIfLeavesBattlefield old.id }, none, false)
        -- CR 614.1a / 113.6m / 702.178b: self shuffle-into-library-instead-of-graveyard from any zone (Nexus of Fate).
        if (match curDest with | .graveyard _ => true | _ => false) && !old.printed.isToken then
          let selfStatics := board.staticAbilities boardOld
          let selfEnv : EvalEnv := { controller := oldCtrl.getD old.owner, sourceId := some old.id }
          let revealOpt? : Option Bool :=
            selfStatics.findSome? fun ab =>
              match ab with
              | .replacement cond? spec =>
                if cond?.all (EvalExpr.evalCondition board selfEnv) then
                  spec.flatten.findSome? fun
                    | .shuffleIntoLibraryInsteadOfGraveyard .self reveal => some reveal
                    | _ => none
                else none
              | _ => none
          if let some reveal := revealOpt? then
            specs := specs.push (
              { id := { kind := .shuffleIntoLibraryInsteadOfGraveyard, object := some old.id }
                source := some old.id
                controller := oldCtrl
                affectedPlayer := affected
                kind := .shuffleIntoLibraryInsteadOfGraveyard old.id reveal }, none, false)
          -- CR 614.1a / 702.146: self exile-instead-of-graveyard from anywhere (Disturb back faces).
          let selfExileInstead : Bool :=
            selfStatics.any fun ab =>
              match ab with
              | .replacement cond? spec =>
                cond?.all (EvalExpr.evalCondition board selfEnv) &&
                  spec.flatten.any fun
                    | .exileSelfInsteadOfGraveyard => true
                    | _ => false
              | _ => false
          if selfExileInstead then
            specs := specs.push (
              { id := { kind := .exileSelfInsteadOfGraveyard, object := some old.id }
                source := some old.id
                controller := oldCtrl
                affectedPlayer := affected
                kind := .exileInsteadOfGraveyard (some old.id) false }, none, false)
        -- CR 614.1a: global exile-instead-of-graveyard replacements from any zone (Necrodominance).
        -- Scans `bf` including `src.id == old.id` so if Necrodominance itself is destroyed by a spell,
        -- it exiles itself while on the battlefield, then the spell goes to the graveyard normally.
        if let .graveyard gyOwner := curDest then
          for src in bf do
            let srcCtrl := (board.controllerOf src).getD src.owner
            let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
            let exileMatch? : Option (Option CounterKind) :=
              (board.staticAbilities src).findSome? fun ab =>
                match ab with
                | .replacement cond? spec =>
                  if cond?.all (EvalExpr.evalCondition board env) then
                    spec.flatten.findSome? fun
                      | .exileInsteadOfGraveyard ownerFilter includeTokens withCtr? cardPred notControlledByYou =>
                        let notCtrlOk :=
                          !notControlledByYou ||
                            !((old.zone == .battlefield || old.zone == .stack) &&
                                board.controllerOf old == some srcCtrl)
                        if matchesGraveyardCardOrToken old includeTokens && notCtrlOk &&
                            EvalExpr.matchesPlayerFilter board env ownerFilter gyOwner &&
                            (cardPred == .anyObject || EvalExpr.evalObjectPred board env (.live old) cardPred) then
                          some withCtr?
                        else none
                      | _ => none
                  else none
                | _ => none
            if let some withCtr? := exileMatch? then
              specs := specs.push (
                { id := { kind := .exileAllGraveyard, object := some src.id }
                  source := some src.id
                  controller := some srcCtrl
                  affectedPlayer := affected
                  kind := .exileInsteadOfGraveyard (some old.id) false withCtr? }, some src, false)
        -- CR 614.1c–d / 614.12: exile-if-not-cast replacement (Containment Priest,
        -- rulings 8452, 8482, 8483, 8504).
        -- Only checks permanents already on the battlefield before this entry (`bf`, excluding `old`).
        -- Uses `GameEvent.wasCast` (so uncast stack objects are exiled, while spells cast from any zone
        -- are not) and evaluates `scope.pred` on a CR 614.12 battlefield-zoned view against `board`
        -- WITHOUT inserting `hypObj` into `board.battlefield` (`evalLayer4Prepare` applies both
        -- continuous effects from `board.battlefield` like March of the Machines and `hypObj`'s own
        -- self-scoped static abilities like Theros God devotion without counting `hypObj`'s own pips).
        let wasCast := old.zone == .stack && GameEvent.wasCast g.events old.id old.isCopy
        if curDest == .battlefield && !wasCast then
          let hypObj : GameObject := {
            old with
            zone := .battlefield
            controller := some affected
            timestamp := board.timestamp + 1
            printed := adjustTokenCardDef (old.printed.isToken || (old.zone == .stack && old.isCopy)) old.printed
          }
          for src in bf do
            if src.id != old.id then
              let srcCtrl := (board.controllerOf src).getD src.owner
              let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
              let matchesExile : Bool :=
                (board.staticAbilities src).any fun ab =>
                  match ab with
                  | .replacement cond? spec =>
                    cond?.all (EvalExpr.evalCondition board env) &&
                      spec.flatten.any fun
                        | .exileIfNotCast scope =>
                          EvalExpr.evalObjectPred board env (.live hypObj) scope.pred
                        | _ => false
                  | _ => false
              if matchesExile then
                specs := specs.push (
                  { id := { kind := .exileAllGraveyard, object := some src.id }
                    source := some src.id
                    controller := some srcCtrl
                    affectedPlayer := affected
                    kind := .exileInsteadOfGraveyard (some old.id) false }, none, false)
        -- CR 614.1c (Don't Blink): If one or more permanents matching `scope` would enter the
        -- battlefield from exile or after being cast from exile, their owners shuffle them into
        -- their libraries instead.
        let enteredFromExile : Bool :=
          old.zone == .exile ||
            (old.zone == .stack && !old.isCopy && !GameEvent.isUncastStackCopy g.events old.id &&
              g.events.any fun e =>
                match e.change with
                | .rules (.cast (.spellCast s _ .exile)) => s.id == some old.id
                | .rules (.cast (.proposed obj _ .exile _)) => obj == old.id
                | .rules (.zone (.moved _ after .exile .stack .cast ..)) => after.id == some old.id
                | _ => false)
        if curDest == .battlefield && enteredFromExile then
          let hypObj : GameObject := {
            old with
            zone := .battlefield
            controller := some affected
            timestamp := board.timestamp + 1
            printed := adjustTokenCardDef (old.printed.isToken || (old.zone == .stack && old.isCopy)) old.printed
          }
          for src in bf do
            if src.id != old.id then
              let srcCtrl := (board.controllerOf src).getD src.owner
              let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
              let matchesBlink : Bool :=
                (board.staticAbilities src).any fun ab =>
                  match ab with
                  | .replacement cond? spec =>
                    cond?.all (EvalExpr.evalCondition board env) &&
                      spec.flatten.any fun
                        | .shuffleInsteadOfEnteringFromExile scope =>
                          EvalExpr.evalObjectPred board env (.live hypObj) scope.pred
                        | _ => false
                  | _ => false
              if matchesBlink then
                specs := specs.push (
                  { id := { kind := .shuffleInsteadOfEnteringFromExile, object := some src.id }
                    source := some src.id
                    controller := some srcCtrl
                    affectedPlayer := affected
                    kind := .shuffleInsteadOfEnteringFromExile old.id }, some src, false)
          for (eid, eff) in board.activeEffects do
            match eff with
            | .gameRule (.shuffleInsteadOfEnteringFromExile ctrl scope) d =>
              if board.durationActive d then
                let env : EvalEnv := { controller := ctrl }
                if EvalExpr.evalObjectPred board env (.live hypObj) scope.pred then
                  specs := specs.push (
                    { id := { kind := .shuffleInsteadOfEnteringFromExile, effectId := some eid }
                      source := none
                      controller := some ctrl
                      affectedPlayer := affected
                      kind := .shuffleInsteadOfEnteringFromExile old.id }, none, false)
            | _ => pure ()
        -- CR 614.1a / 701.9: discard-to-top-of-library replacement (Library of Leng).
        -- Applies only when discarding from hand to graveyard due to a spell/ability effect
        -- (never costs or cleanup discard when `effectsOnly := true`).
        if verb == some .discard then
          if let (.hand handOwner, .graveyard _) := (old.zone, curDest) then
            let rec hasAsEntersDiscardRepl : EventCause → Bool
              | .replaced rid orig =>
                (match rid.kind with | .entersDiscardingForKeywordCounters _ => true | _ => false) ||
                  hasAsEntersDiscardRepl orig
              | _ => false
            let isEffectDiscard : Bool :=
              match proposedCause.unreplaced with
              | .oneShotEffect .. => true
              | _ => hasAsEntersDiscardRepl proposedCause
            for src in bf do
              if !st.declinedLengSources.contains src.id then
                let srcCtrl := (board.controllerOf src).getD src.owner
                let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
                let lengOpt? : Option Bool :=
                  (board.staticAbilities src).findSome? fun ab =>
                    match ab with
                    | .replacement cond? spec =>
                      if cond?.all (EvalExpr.evalCondition board env) then
                        spec.flatten.findSome? fun
                          | .discardToLibraryTop who effectsOnly optional =>
                            if (!effectsOnly || isEffectDiscard) &&
                                EvalExpr.matchesPlayerFilter board env who handOwner then
                              some optional
                            else none
                          | _ => none
                      else none
                    | _ => none
                if let some optional := lengOpt? then
                  specs := specs.push (
                    { id := { kind := .discardToLibraryTop, object := some src.id, player := some handOwner }
                      source := some src.id
                      controller := some srcCtrl
                      affectedPlayer := handOwner
                      kind := .discardToLibraryTop old.id }, none, false)
                  if optional then
                    specs := specs.push (
                      { id := { kind := .discardToGraveyardDeclineLeng, object := some src.id, player := some handOwner }
                        source := some src.id
                        controller := some srcCtrl
                        affectedPlayer := handOwner
                        kind := .discardToGraveyardDeclineLeng old.id }, none, false)
            -- CR 702.35a (Madness): discarding a card with madness exiles it instead of putting it into
            -- its owner's graveyard (participates in CR 616.1 choice alongside Library of Leng).
            if !old.printed.isToken && !(board.effectiveMadnessCosts handOwner boardOld).isEmpty then
              specs := specs.push (
                { id := { kind := .madnessDiscard, object := some old.id, player := some handOwner }
                  source := some old.id
                  controller := some handOwner
                  affectedPlayer := handOwner
                  kind := .madnessDiscard old.id }, none, false)
            -- CR 614.1a / 113.6m (Obstinate Baloth): if a spell or ability an opponent controls causes
            -- you to discard this card, put it onto the battlefield instead of putting it into your graveyard.
            let isOppEffectDiscard : Bool :=
              verb == some .discard &&
              match proposedCause.unreplaced with
              | .oneShotEffect _ _ (some causeCtrl) =>
                causeCtrl != handOwner && !board.areTeammates handOwner causeCtrl
              | _ => false
            if isOppEffectDiscard then
              let selfEnv : EvalEnv := { controller := handOwner, sourceId := some old.id }
              let selfDiscardToBf? : Option (Option (CounterKind × Nat)) :=
                (board.staticAbilities boardOld).findSome? fun ab =>
                  match ab with
                  | .replacement cond? spec =>
                    if cond?.all (EvalExpr.evalCondition board selfEnv) then
                      spec.flatten.findSome? fun
                        | .discardSelfToBattlefieldIfOpponent wc? => some wc?
                        | _ => none
                    else none
                  | _ => none
              if let some wc? := selfDiscardToBf? then
                specs := specs.push (
                  { id := { kind := .discardSelfToBattlefield, object := some old.id, player := some handOwner }
                    source := some old.id
                    controller := some handOwner
                    affectedPlayer := handOwner
                    kind := .discardSelfToBattlefield old.id wc? }, none, false)
        -- Active `ContinuousEffect.replacement` effects for zone moves.
        for (_, eff) in g.activeEffects do
          match eff with
          | .replacement spec d =>
            if g.durationActive d then
              match spec.kind with
              | .exileInsteadOfStackLeave tid =>
                if (tid.isNone || tid == some old.id) && proposed.watches .wouldLeaveStack && curDest != .exile then
                  specs := specs.push ({ spec with affectedPlayer := affected }, none, false)
              | .exileInsteadOfGraveyard tid wolf _ ownerOnly? includeTokens =>
                if spec.id.kind != .exileInstantSorceryInstead &&
                    spec.id.kind != .untilEotExileIfDies &&
                    (tid.isNone || tid == some old.id) &&
                    (if tid.isSome then (includeTokens || !old.printed.isToken)
                     else matchesGraveyardCardOrToken old includeTokens) &&
                    (match curDest with
                     | .graveyard gyOwner => ownerOnly?.all (· == gyOwner)
                     | _ => false) && curDest != .exile then
                  let srcObj := if wolf then spec.source.bind board.findObject? else none
                  specs := specs.push ({ spec with affectedPlayer := affected }, srcObj, false)
              | .exileIfLeavesBattlefield tid =>
                if tid == old.id && old.zone == .battlefield && curDest != .battlefield && curDest != .exile then
                  specs := specs.push ({ spec with affectedPlayer := affected }, none, false)
              | .exileSpellOnResolve tid _ _ _ _ _ =>
                if verb == some .resolve && tid == old.id && !old.isCopy &&
                    proposed.watches .wouldEnterGraveyardFromStack && curDest != .exile then
                  specs := specs.push ({ spec with affectedPlayer := affected }, none, false)
              | .bottomOfLibraryInsteadOfGraveyard tid =>
                if tid == old.id && (match curDest with | .graveyard _ => true | _ => false) then
                  specs := specs.push ({ spec with affectedPlayer := affected }, none, false)
              | _ => pure ()
          | _ => pure ()
        return specs.map fun (s, hSrc, isFin) =>
          ((ReplacementOrPrevention.replacement s).toCandidate, (s, hSrc, isFin)))
      (fun st chosen (spec, hSrc, isFinality) =>
        let curCause := g.wrapReplacedCause chosen.id st.cause (some affected)
        match spec.kind with
        | .exileInsteadOfGraveyard _ _ withCtr? _ _ =>
          let exCtrs :=
            match withCtr? with
            | some k => st.exileCounters.push k
            | none => st.exileCounters
          let (exGl, exLl, exToks) :=
            if chosen.id.kind == .exileOppDeath then
              match hSrc with
              | some src =>
                let srcCtrl := (board.controllerOf src).getD src.owner
                let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
                let (amt, lossAmt, toks) := (board.staticAbilities src).foldl (fun (accGl, accLl, accToks) ab =>
                  match ab with
                  | .replacement cond? rspec =>
                    if cond?.all (EvalExpr.evalCondition board env) then
                      rspec.flatten.foldl (fun (a, l, ts) sp =>
                        match sp with
                        | .exileInsteadOfDying sc bonusTok? gl refl ll =>
                          if EvalExpr.evalObjectPred board env (.live boardOld) sc.pred then
                            let a' := if gl > 0 then a + gl else a
                            let l' := if ll > 0 then l + ll else l
                            let ts' := match bonusTok? with
                              | some tok => if !refl then ts.push (srcCtrl, tok) else ts
                              | none => ts
                            (a', l', ts')
                          else (a, l, ts)
                        | _ => (a, l, ts)) (accGl, accLl, accToks)
                    else (accGl, accLl, accToks)
                  | _ => (accGl, accLl, accToks)) (0, 0, st.exileCreateTokens)
                let dyingCtrl := oldCtrl.getD old.owner
                (if amt > 0 then st.exileGainLife.push (srcCtrl, amt) else st.exileGainLife,
                 if lossAmt > 0 then st.exileLoseLife.push (dyingCtrl, lossAmt) else st.exileLoseLife,
                 toks)
              | none => (st.exileGainLife, st.exileLoseLife, st.exileCreateTokens)
            else (st.exileGainLife, st.exileLoseLife, st.exileCreateTokens)
          { st with
            dest := .exile
            exileInstead := true
            finalityExile := st.finalityExile || isFinality
            exileCounters := exCtrs
            exileGainLife := exGl
            exileLoseLife := exLl
            exileCreateTokens := exToks
            headSource := if hSrc.isSome then hSrc else st.headSource
            cause := curCause }
        | .exileInsteadOfStackLeave _ | .exileIfLeavesBattlefield _ =>
          { st with
            dest := .exile
            exileInstead := true
            buybackReturned := false
            shuffleIntoLibrary := false
            reboundController? := none
            adventureController? := none
            finalityExile := st.finalityExile || isFinality
            headSource := if hSrc.isSome then hSrc else st.headSource
            cause := curCause }
        | .exileSpellOnResolve _ withCtr? becomesPlotted linkSrc? ctrCount grantSuspend =>
          let exCtrs :=
            match withCtr? with
            | some k => st.exileCounters ++ Array.replicate ctrCount k
            | none => st.exileCounters
          { st with
            dest := .exile
            exileInstead := true
            exileCounters := exCtrs
            exileBecomesPlotted := st.exileBecomesPlotted || becomesPlotted
            exileGrantSuspend := st.exileGrantSuspend || grantSuspend
            exileLinkToSource? := linkSrc?.orElse (fun _ => st.exileLinkToSource?)
            cause := curCause }
        | .reboundExile _ rbCtrl =>
          { st with
            dest := .exile
            exileInstead := true
            reboundController? := some rbCtrl
            cause := curCause }
        | .buybackReturnToHand _ =>
          { st with
            dest := .hand old.owner
            buybackReturned := true
            cause := curCause }
        | .adventureExile _ advCtrl =>
          { st with
            dest := .exile
            exileInstead := true
            adventureController? := some advCtrl
            cause := curCause }
        | .omenShuffle _ =>
          { st with
            dest := .library old.owner
            shuffleIntoLibrary := true
            cause := curCause }
        | .shuffleIntoLibraryInsteadOfGraveyard _ reveal =>
          { st with
            dest := .library old.owner
            shuffleIntoLibrary := true
            revealOnReplace := st.revealOnReplace || reveal
            cause := curCause }
        | .shuffleInsteadOfEnteringFromExile _ =>
          { st with
            dest := .library old.owner
            shuffleIntoLibrary := true
            cause := curCause }
        | .discardToLibraryTop _ =>
          { st with
            dest := .library old.owner
            libraryPosition? := some .top
            cause := curCause }
        | .bottomOfLibraryInsteadOfGraveyard _ =>
          { st with
            dest := .library old.owner
            libraryPosition? := some .bottom
            cause := curCause }
        | .discardToGraveyardDeclineLeng _ =>
          let declined' :=
            match spec.source with
            | some sid =>
              if st.declinedLengSources.contains sid then st.declinedLengSources
              else st.declinedLengSources.push sid
            | none => st.declinedLengSources
          { st with declinedLengSources := declined', cause := curCause }
        | .madnessDiscard _ =>
          let mCosts := board.effectiveMadnessCosts old.owner boardOld
          { st with
            dest := .exile
            exileInstead := true
            madnessDiscard := if mCosts.isEmpty then st.madnessDiscard else some (old.owner, mCosts)
            cause := curCause }
        | .discardSelfToBattlefield _ wc? =>
          let ec := match wc? with
            | some (k, n) => st.enterCounters.add k n
            | none => st.enterCounters
          { st with
            dest := .battlefield
            enterCounters := ec
            cause := curCause }
        | _ => { st with cause := curCause })
      (applied := applied) (maxSteps := 32)
  return { res.state with applied := res.applied, choice? := res.choice? }

/-- Run the CR 616.1 replacement loop for `old` moving from `old.zone` to
`initialDest`, enforcing CR 400.3 (`Zone.toOwnerZone old.owner`) both before
evaluating replacements and on the resulting destination (CR 400.3 / 614.1a /
614.5 / 614.6 / 616.1). -/
def replaceZoneMove (g : Game) (old : GameObject) (beforeSnap : EventObject)
    (initialDest : Zone) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) : ZoneMoveReplacementResult :=
  let res := g.replaceZoneMoveCore old beforeSnap (initialDest.toOwnerZone old.owner)
    verb actor libraryPosition preBattlefield applied cause lkiController?
  { res with dest := res.dest.toOwnerZone old.owner }

/-- CR 731.3e: When a token merged permanent (`old.printed.isToken == true`) leaves the
battlefield for a graveyard, replacement effects that apply to a "card" being put into a
graveyard without including tokens (e.g. *Leyline of the Void*, *Dauthi Voidwalker*,
*Necrodominance*, self shuffle-into-library / exile-instead-of-graveyard, and active
card-only graveyard replacements) still apply to each non-token card component merged
underneath it. -/
private def replaceMergedCardComponent (g board : Game) (old boardOld : GameObject)
    (comp : MergedComponent) (compOrigDest : Zone)
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none)
    (order : Array ReplacementId := g.replacementOrder) :
    ZoneMoveReplacementResult × Array ReplacementId := Id.run do
  let compOrigDest := compOrigDest.toOwnerZone comp.owner
  let compCard : CardDef := adjustTokenCardDef false comp.card
  let compObj : GameObject := {
    old with
    printed := compCard
    owner := comp.owner
    controller := none
    zone := compOrigDest
    isCopy := false
    isCommander := comp.isCommander
    mergedUnder := #[]
  }
  let oldCtrl := (board.controllerOf boardOld).orElse (fun _ => lkiController?)
  let affected := oldCtrl.getD comp.owner
  let bf := preBattlefield.getD board.battlefield
  let init : ZoneMoveReplacementResult := { dest := compOrigDest, cause := cause }
  let res :=
    g.runReplacementLoop init
      (fun st _ _ => Id.run do
        let curDest := st.dest
        let mut specs : Array (ReplacementSpec × Option GameObject × Bool) := #[]
        if let .graveyard gyOwner := curDest then
          -- Self card-only graveyard replacements on `comp.card` (e.g. Blightsteel Colossus, Disturb).
          let selfEnv : EvalEnv := { controller := affected, sourceId := some old.id }
          let revealOpt? : Option Bool :=
            compCard.staticAbilities.findSome? fun ab =>
              match ab with
              | .replacement cond? spec =>
                if cond?.all (EvalExpr.evalCondition board selfEnv) then
                  spec.flatten.findSome? fun
                    | .shuffleIntoLibraryInsteadOfGraveyard .self reveal => some reveal
                    | _ => none
                else none
              | _ => none
          if let some reveal := revealOpt? then
            specs := specs.push (
              { id := { kind := .shuffleIntoLibraryInsteadOfGraveyard, object := some old.id }
                source := some old.id
                controller := oldCtrl
                affectedPlayer := affected
                kind := .shuffleIntoLibraryInsteadOfGraveyard old.id reveal }, none, false)
          let selfExileInstead : Bool :=
            compCard.staticAbilities.any fun ab =>
              match ab with
              | .replacement cond? spec =>
                cond?.all (EvalExpr.evalCondition board selfEnv) &&
                  spec.flatten.any fun
                    | .exileSelfInsteadOfGraveyard => true
                    | _ => false
              | _ => false
          if selfExileInstead then
            specs := specs.push (
              { id := { kind := .exileSelfInsteadOfGraveyard, object := some old.id }
                source := some old.id
                controller := oldCtrl
                affectedPlayer := affected
                kind := .exileInsteadOfGraveyard (some old.id) false }, none, false)
          -- Global card-only graveyard exile replacements (Leyline of the Void, Dauthi Voidwalker,
          -- Necrodominance, etc., CR 731.3e).
          for src in bf do
            let srcCtrl := (board.controllerOf src).getD src.owner
            let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
            let exileMatch? : Option (Option CounterKind) :=
              (board.staticAbilities src).findSome? fun ab =>
                match ab with
                | .replacement cond? spec =>
                  if cond?.all (EvalExpr.evalCondition board env) then
                    spec.flatten.findSome? fun
                      | .exileInsteadOfGraveyard ownerFilter includeTokens withCtr? cardPred notControlledByYou =>
                        let notCtrlOk :=
                          !notControlledByYou || !(board.controllerOf boardOld == some srcCtrl)
                        if !includeTokens && notCtrlOk &&
                            EvalExpr.matchesPlayerFilter board env ownerFilter gyOwner &&
                            (cardPred == .anyObject || EvalExpr.evalObjectPred board env (.live compObj) cardPred) then
                          some withCtr?
                        else none
                      | _ => none
                  else none
                | _ => none
            if let some withCtr? := exileMatch? then
              specs := specs.push (
                { id := { kind := .exileAllGraveyard, object := some src.id }
                  source := some src.id
                  controller := some srcCtrl
                  affectedPlayer := affected
                  kind := .exileInsteadOfGraveyard (some old.id) false withCtr? }, some src, false)
          -- Active continuous card-only graveyard exile replacements (CR 731.3e).
          for (_, eff) in g.activeEffects do
            match eff with
            | .replacement spec d =>
              if g.durationActive d then
                match spec.kind with
                | .exileInsteadOfGraveyard tid wolf _ ownerOnly? includeTokens =>
                  if !includeTokens &&
                      spec.id.kind != .exileInstantSorceryInstead &&
                      spec.id.kind != .untilEotExileIfDies &&
                      (tid.isNone || tid == some old.id) &&
                      ownerOnly?.all (· == gyOwner) then
                    let srcObj := if wolf then spec.source.bind board.findObject? else none
                    specs := specs.push ({ spec with affectedPlayer := affected }, srcObj, false)
                | _ => pure ()
            | _ => pure ()
        return (st, specs.map fun (s, hSrc, isFin) =>
          ((ReplacementOrPrevention.replacement s).toCandidate, (s, hSrc, isFin))))
      (fun st chosen (spec, hSrc, _) =>
        let curCause := g.wrapReplacedCause chosen.id st.cause (some affected)
        let st' :=
          match spec.kind with
          | .exileInsteadOfGraveyard _ _ withCtr? _ _ =>
            let exCtrs :=
              match withCtr? with
              | some k => st.exileCounters.push k
              | none => st.exileCounters
            { st with
              dest := .exile
              exileInstead := true
              exileCounters := exCtrs
              headSource := if hSrc.isSome then hSrc else st.headSource
              cause := curCause }
          | .shuffleIntoLibraryInsteadOfGraveyard _ reveal =>
            { st with
              dest := .library comp.owner
              shuffleIntoLibrary := true
              revealOnReplace := st.revealOnReplace || reveal
              cause := curCause }
          | _ => { st with cause := curCause }
        (st', #[], false))
      (applied := #[]) (order := order) (maxSteps := 16)
  return ({ res.state with dest := res.state.dest.toOwnerZone comp.owner, applied := res.applied, choice? := res.choice? }, res.remainingOrder)

private structure MoveArrivalResult where
  fresh : GameObject
  entersWith : CounterBag
  weaverBonus : Nat
  impendingNotCreature : Bool
  faceDown : Bool
  allApplied : Array ReplacementId
  finalCause : Option EventCause
  choice? : Option (PlayerId × Array ReplacementId)
  tempCopyUntilEot : Option (CardDef × CardDef)
  stayNoAuraHost : Bool
  stayInstantSorcery : Bool
  stayNotDfc : Bool := false
  riotHaste : Bool := false
  exileCopiedTarget : Option ObjectId := none
  removeAllCountersTargets : Array ObjectId := #[]
  exileCardsOnEnter : Array (ObjectId × Bool) := #[]
  discardCardsOnEnter : Array ObjectId := #[]
  discardKeywordPool : Array CounterKind := #[]
  needsPreEnterDiscards : Bool := false
  buddyListSub? : Option CardSubtype := none
  entersKeywords : Array KeywordAbility := #[]
  entersSubtypes : Array CardSubtype := #[]
  entersTypes : Array CardType := #[]
  entersBasePt? : Option (Int × Int × KeywordAbility) := none
  entersBasePtOnly? : Option (Int × Int) := none
  playerCountersOnEnter : Array (PlayerId × CounterKind × Nat) := #[]
  etbResume? : Option (EtbLoopState × Array ReplacementId) := none

/-- Ordered, deduplicated hand card `ObjectId`s already recorded in `g.replacementOrder`
for Amplify instance `instIdx` of entering object `obj?`. -/
def amplifyPickedInOrder (g : Game) (obj? : Option ObjectId) (instIdx : Nat) : Array ObjectId :=
  g.replacementOrder.foldl (fun acc rid =>
    if rid.object == obj? then
      match rid.kind with
      | .amplifyReveal i cid =>
        if i == instIdx && !acc.contains cid then acc.push cid else acc
      | _ => acc
    else acc) #[]

/-- Record a CR 702.38a–b / CR 701.20a `GameEvent.revealed` event and log line for one
Amplify instance's chosen hand cards as that Amplify replacement is applied (before the
zone-change event and before any CR 616.1g contained counter-putting replacement prompt). -/
def recordAmplifyRevealBatch (g : Game) (chooser : PlayerId) (revIds : Array ObjectId)
    (cause : EventCause) : Game :=
  let liveIds := revIds.filter fun cid =>
    (g.findPlayer? chooser).any (·.hand.contains cid) &&
      (g.findObject? cid).any isDiscardableCard
  if liveIds.isEmpty then g
  else
    let names := String.intercalate ", " (liveIds.toList.map fun cid =>
      (g.findObject? cid).map g.name |>.getD "a card")
    let g := g.record (GameEvent.revealed g.turnNumber chooser liveIds (cause := some cause))
    g.logMsg s!"{g.playerName chooser} reveals {names} from their hand for amplify"

/-- Whether `o` is a face-down permanent (including face-down tokens and
phased-out permanents, CR 111.1 / 111.6) or a face-down non-copy spell on the
stack subject to CR 708.9 reveal rules. Excludes spell copies (CR 707.10),
stack abilities, and face-down cards in non-play zones such as `.exile` or
`.command` (which are governed by CR 406.3 / 702.143f / 314). -/
def isFaceDownRevealableObject (o : GameObject) : Bool :=
  o.status.faceDown &&
    (o.zone == .battlefield ||
      (o.zone == .stack && !o.isCopy && o.abilityEffect.isNone && o.triggeredAbility.isNone))

/-- Unmasked front-face name used when revealing a face-down permanent (card or
token) or face-down spell under CR 708.9. -/
def unmaskedRevealName (o : GameObject) : String :=
  let card : CardDef :=
    if let some origCard := o.unprototypedCard then origCard
    else if o.zone == .stack then
      o.adventurerCard.getD o.printed
    else if o.status.transformed then
      o.printed.otherFace.getD o.printed
    else o.printed
  let nm := card.combinedName
  if nm.isEmpty then (if o.printed.isToken then "a face-down token" else "a face-down card") else nm

/-- Whether moving `old` to `dest` requires its owner to reveal it under CR 708.9:
- a face-down permanent (card or token) moving from `.battlefield` to any other zone; or
- a face-down spell moving from `.stack` to any zone other than `.battlefield`. -/
def needsFaceDownRevealOnMove (old : GameObject) (dest : Zone) : Bool :=
  isFaceDownRevealableObject old &&
    if old.zone == .battlefield then dest != .battlefield
    else dest != .battlefield && dest != .stack

/-- Whether moving a merged permanent's under-component `comp` (card or token)
from `fromZone` to `compDest` requires its owner to reveal it under CR 708.9. -/
def mergedCompNeedsFaceDownRevealOnMove (comp : MergedComponent) (fromZone compDest : Zone) : Bool :=
  fromZone == .battlefield && compDest != .battlefield && comp.faceDown

/-- Record a CR 708.9 `GameEvent.revealed` event and log line for a face-down
permanent, face-down merged component, or face-down spell revealed by its owner
as it moves off the battlefield or stack. -/
def recordFaceDownRevealOnMove (g : Game) (owner : PlayerId) (id : ObjectId) (cardName : String)
    (cause : EventCause := .gameRule .faceDownReveal) : Game :=
  let nm := if cardName.isEmpty then "a face-down card" else cardName
  (g.record (GameEvent.revealed g.turnNumber owner #[id] (cause := some cause))).logMsg
    s!"{g.playerName owner} reveals {nm} (CR 708.9)"

/-- CR 304.4 / 307.4 / 400.4a / 701.27j / 701.28h / 712.11b / 608.2n: True when an
object rejected from entering the battlefield as an instant or sorcery should move
to its owner's graveyard instead of staying in its previous zone (namely: a DFC
spell or spell copy on the stack per CR 712.11b / 701.27j / 701.28h, or a resolving
spell finishing resolution on the stack per CR 608.2n). -/
def instantOrSorceryStackGoesToGraveyard (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause) : Bool :=
  old.zone == .stack &&
    (old.printed.otherFace.isSome || verb == some .resolve ||
      cause == some (.gameRule .permanentSpellResolved))

@[noinline] private def buildMoveArrival (g : Game) (old : GameObject) (targetZone : Zone)
    (asOf : Nat) (controller : Option PlayerId) (tapped summoningSick : Bool)
    (attachedTo : Option ObjectId) (applyHope : Bool)
    (resolvedAttackTarget : Option AttackTarget)
    (returnedAsArtifact onlyFoodArtifact nightBack : Bool)
    (extraEntersWith : CounterBag) (preBattlefield : Option (Array GameObject))
    (isCopy : Option Bool) (overridePrinted adventurerCard : Option CardDef)
    (faceDown? : Option Bool) (fromStackTime? : Option Nat)
    (enterMods : Array EnterMod) (quietMove : Bool)
    (applied : Array ReplacementId) (curCause : Option EventCause)
    (attachedToPlayer : Option PlayerId := none)
    (verb : Option ZoneVerb := none)
    (coEnteringIds : Array ObjectId := #[])
    (etbResume? : Option (EtbLoopState × Array ReplacementId) := none)
    (meldCards? : Option (CardDef × CardDef) := none) : MoveArrivalResult :=
  let newId : ObjectId := ⟨g.nextObjectId⟩
  let ts := g.timestamp + 1
  let leavingPlay :=
    (old.zone == .battlefield || old.zone == .stack) &&
      targetZone != .battlefield && targetZone != .stack
  let printed0 :=
    match overridePrinted with
    | some p => p
    | none =>
      if leavingPlay then
        if let some origCard := old.unprototypedCard then
          origCard
        else if old.zone == .stack && targetZone != .stack then
          match old.adventurerCard with
          | some advOrig => advOrig
          | none =>
            if old.status.transformed then
              match old.printed.otherFace with
              | some front =>
                let keepToken := old.printed.isToken
                let keepModal := old.printed.isModalDfc
                { front with
                  isToken := keepToken
                  isModalDfc := keepModal
                  otherFace := some { old.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
              | none => old.printed
            else old.printed
        else if old.status.transformed then
          match old.printed.otherFace with
          | some front =>
            let keepToken := old.printed.isToken
            let keepModal := old.printed.isModalDfc
            { front with
              isToken := keepToken
              isModalDfc := keepModal
              otherFace := some { old.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
          | none => old.printed
        else old.printed
      else if old.zone == .stack && targetZone != .stack then
        match old.adventurerCard with
        | some advOrig => advOrig
        | none => old.printed
      else old.printed
  -- CR 608.3f / 707.10f: a resolving or entering copy of a permanent becomes
  -- a token as it enters the battlefield.
  let printed :=
    if (isCopy.getD old.isCopy) && targetZone == .battlefield && !printed0.isToken then
      { printed0 with
        isToken := true
        otherFace := printed0.otherFace.map fun f => { f with isToken := true } }
    else printed0
  let isManifest := targetZone == .battlefield && enterMods.contains .manifest
  let isCloak := targetZone == .battlefield && enterMods.contains .cloak
  let isFaceDownForest := targetZone == .battlefield && enterMods.contains .faceDownForest
  let isFaceDownCyberman := targetZone == .battlefield && enterMods.contains .faceDownCyberman
  let isEnterFaceDown := targetZone == .battlefield && enterMods.contains .faceDown
  let craftedWithIds : Array ObjectId :=
    if targetZone == .battlefield then
      enterMods.foldl (fun acc m => match m with | .craftedWith ids => acc ++ ids | _ => acc) #[]
    else #[]
  let faceDown := isManifest || isCloak || isFaceDownForest || isFaceDownCyberman || isEnterFaceDown || faceDown?.getD (targetZone == .battlefield && old.zone == .stack && old.status.faceDown)
  let faceDownWard := isCloak || (faceDown && targetZone == .battlefield && old.zone == .stack && old.status.faceDownWard)
  let fromStackTime :=
    fromStackTime?.getD (if targetZone == .battlefield && old.zone == .stack then old.status.time else 0)
  let prepared :=
    targetZone == .battlefield && !faceDown && printed.entersPrepared
  let preImpendingNotCreature :=
    (old.zone == .stack || fromStackTime?.isSome) && targetZone == .battlefield &&
      printed.impending.isSome && fromStackTime > 0
  let castBackFace :=
    (targetZone == .stack && nightBack) ||
    (targetZone == .battlefield && old.zone == .stack && old.status.transformed)
  -- CR 709.5d / 707.10: A Room permanent enters with its left or right unlocked
  -- designation only if that half was cast as a spell. An uncast Room spell (including
  -- a copy of a Room spell on the stack) enters with neither designation.
  let isStackRoomEnter :=
    targetZone == .battlefield && old.zone == .stack && !faceDown && printed.isRoomCard &&
      !GameEvent.isUncastStackCopy g.events old.id && GameEvent.wasCast g.events old.id
  let stackRoomRightDoor := isStackRoomEnter && old.printed.name != printed.name
  -- CR 702.138b / 707.10: A permanent escaped iff the spell that became it as it resolved
  -- was cast from a graveyard with an escape ability (uncast stack copies did not escape).
  let isEscapedEnter :=
    targetZone == .battlefield && old.zone == .stack && verb != some .counter &&
      GameEvent.castForEscape g.events old.id (isCopy := old.isCopy)
  let baseStatus : Status :=
    if targetZone == .battlefield then
      { faceDown := faceDown
        manifested := isManifest || isCloak
        faceDownForest := isFaceDownForest
        faceDownCyberman := isFaceDownCyberman
        faceDownWard := faceDownWard
        tapped := tapped
        summoningSick := summoningSick
        attackingTarget := resolvedAttackTarget
        prepared := prepared
        transformed := castBackFace
        bestowed := old.status.bestowed && attachedTo.isSome
        escaped := isEscapedEnter
        leftDoorUnlocked := isStackRoomEnter && !stackRoomRightDoor
        rightDoorUnlocked := isStackRoomEnter && stackRoomRightDoor
        craftedWith := craftedWithIds }
    else if targetZone == .stack then
      { faceDown := faceDown, faceDownWard := faceDown && old.status.faceDownWard, transformed := castBackFace, bestowed := old.status.bestowed }
    else if targetZone == .exile then
      { faceDown := faceDown }
    else {}
  let candidate : GameObject := {
    id := newId
    printed
    owner := old.owner
    controller := controller
    defaultController := if targetZone == .battlefield then controller else none
    zone := targetZone
    status := baseStatus
    timestamp := ts
    -- CR 704.5e / 707.10a / 707.12: preserve `isCopy` across any non-battlefield
    -- zone transition so countered/bounced copies moved again before SBAs run
    -- still cease to exist via `ceasedToExist`, while playable exiled card copies
    -- remain copies on `.exile → .stack` and become tokens on `.battlefield`.
    isCopy := isCopy.getD
      (if targetZone != .battlefield then old.isCopy else false)
    isCommander := old.isCommander
    adventurerCard := if targetZone == .stack then adventurerCard.orElse (fun _ => old.adventurerCard) else none
    attachedTo := if targetZone == .battlefield then attachedTo else none
    attachedToPlayer := if targetZone == .battlefield then attachedToPlayer else none
    chosenX := if targetZone == .stack then old.chosenX else none
    disturbedCast := if targetZone == .stack || targetZone == .battlefield then old.disturbedCast else false
    meldCards := if targetZone == .battlefield then meldCards? else none
  }
  -- CR 122.2 (Me, the Immortal): preserve counters across zone transitions to non-excluded zones.
  let preservedCounters : CounterBag :=
    if old.status.counters.isEmpty then #[]
    else
      let statics :=
        if old.isOnBattlefield then g.staticAbilities old
        else old.printed.staticAbilities
      let keeps := statics.any fun ab =>
        ab.anyRule fun _ r =>
          match r with
          | .game (.countersRemainAcrossZones .self excluded) =>
            !excluded.contains targetZone.kind
          | _ => false
      if keeps then old.status.toCounterBag else #[]
  if targetZone == .battlefield then
    let gForArrival :=
      installArrivalEffects g newId none preImpendingNotCreature
        returnedAsArtifact onlyFoodArtifact enterMods (record := false)
    let manaRiderPlusOnes : Nat :=
      (if old.zone == .stack && g.isCreature old then
        GameEvent.plusOneCounterManaRidersSpentOn g.events old.id
       else 0) +
      (if old.zone == .stack then
        let condRiders := GameEvent.conditionalPlusOneCounterManaRidersSpentOn g.events old.id
        if condRiders.isEmpty then 0
        else
          let oldTypes := g.types old
          let oldSups := g.supertypes old
          let oldSubs := g.subtypes old
          let oldMv := g.objectManaValue old
          let oldHasX := (g.copiableValues old).manaCost.containsX
          condRiders.foldl (fun acc (pred, n) =>
            if pred.satisfies oldTypes oldSups oldSubs old.isCommander oldMv oldHasX then acc + n else acc) 0
       else 0) +
      (if old.zone == .stack then
        GameEvent.commanderPlusOneRidersSpentOn g.events old.id old.owner old.isCommander
       else 0)
    let effectiveExtraCounters : CounterBag :=
      if manaRiderPlusOnes > 0 then
        extraEntersWith.add .plusOnePlusOne manaRiderPlusOnes
      else extraEntersWith
    let etb :=
      gForArrival.applyEtbReplacements candidate
        (fromStackTime := fromStackTime)
        (applyHope := applyHope)
        (asOf := asOf)
        (extraCounters := effectiveExtraCounters)
        (leavingPlay := leavingPlay)
        (forceBackFace := nightBack)
        (applied := applied)
        (cause := curCause)
        (nonCastBattlefield := old.zone != .stack || attachedTo.isNone)
        (preBattlefield := preBattlefield)
        (originStackId? := if old.zone == .stack && verb != some .counter then some old.id else none)
        (coEnteringIds := if coEnteringIds.contains old.id then coEnteringIds else coEnteringIds.push old.id)
        (resumeState? := etbResume?)
        (onlyEnchantCreatures := enterMods.contains .onlyEnchantCreatures)
    let postImpendingNotCreature :=
      preImpendingNotCreature && ((!quietMove && etb.choice?.isSome) || etb.entersWith.count .time > 0)
    let finalFresh :=
      if preservedCounters.isEmpty then etb.candidate
      else { etb.candidate with status := etb.candidate.status.withCounterBag (etb.candidate.status.toCounterBag.merge preservedCounters) }
    { fresh := finalFresh
      entersWith := etb.entersWith
      weaverBonus := etb.weaverBonus
      impendingNotCreature := postImpendingNotCreature
      faceDown
      allApplied := etb.applied
      finalCause := etb.cause
      choice? := etb.choice?
      tempCopyUntilEot := etb.tempCopyUntilEot
      stayNoAuraHost := etb.stayInOriginNoAuraHost
      stayInstantSorcery := etb.stayInOriginInstantOrSorcery
      stayNotDfc := etb.stayInOriginNotDfc
      riotHaste := etb.riotHaste
      exileCopiedTarget := etb.exileCopiedTarget
      removeAllCountersTargets := etb.removeAllCountersTargets
      exileCardsOnEnter := etb.exileCardsOnEnter
      discardCardsOnEnter := etb.discardCardsOnEnter
      discardKeywordPool := etb.discardKeywordPool
      needsPreEnterDiscards := etb.needsPreEnterDiscards
      buddyListSub? := etb.buddyListSub?
      entersKeywords := etb.entersKeywords
      entersSubtypes := etb.entersSubtypes
      entersTypes := etb.entersTypes
      entersBasePt? := etb.entersBasePt?
      entersBasePtOnly? := etb.entersBasePtOnly?
      playerCountersOnEnter := etb.playerCountersOnEnter
      etbResume? := etb.etbResume? }
  else
    let nonBfCounters :=
      if targetZone == .exile then extraEntersWith.merge preservedCounters
      else preservedCounters
    let candidate' :=
      if !nonBfCounters.isEmpty then
        { candidate with status := candidate.status.withCounterBag nonBfCounters }
      else candidate
    let entersExile := if targetZone == .exile then extraEntersWith else #[]
    { fresh := candidate'
      entersWith := entersExile
      weaverBonus := 0
      impendingNotCreature := preImpendingNotCreature
      faceDown
      allApplied := applied
      finalCause := curCause
      choice? := none
      tempCopyUntilEot := none
      stayNoAuraHost := false
      stayInstantSorcery := false
      stayNotDfc := false }

/-- Re-evaluate the live CR 616.1 ETB replacement choice for a queued `WorkStep.move`
so `Decisions.applyReplacementChoiceCost` can re-verify CR 702.38a legality (shared
creature type after CR 614.12 / 400.7a lookahead, self/co-entering exclusion, and hand
membership) before accepting an Amplify reveal choice. -/
def enteringMoveAmplifyChoice? (g : Game) (id : ObjectId) (dest : Zone)
    (controller : Option PlayerId) (verb : Option ZoneVerb) (actor : Option PlayerId)
    (faceDown? : Option Bool) (tapped attacking : Bool)
    (attackingTarget : Option AttackTarget) (nightBack returnedAsArtifact onlyFoodArtifact : Bool)
    (extraEntersWith : CounterBag) (libraryPosition : Option LibraryPosition)
    (fromStackTime : Nat) (applyHope : Bool) (preBattlefield : Option (Array GameObject))
    (isCopy : Option Bool) (overridePrinted adventurerCard : Option CardDef)
    (summoningSick : Bool) (attachedTo : Option ObjectId) (enterMods : Array EnterMod)
    (cause : Option EventCause) (lkiController? : Option PlayerId)
    (coEnteringIds : Array ObjectId)
    (etbResume? : Option (EtbLoopState × Array ReplacementId) := none) : Option (PlayerId × Array ReplacementId) :=
  match g.findObject? id with
  | none => none
  | some old =>
    let (board, boardOld) := preBatchBoardFor g old
    let enterCtrl := controller.getD old.owner
    let resolvedAttackTarget : Option AttackTarget :=
      if dest == .battlefield then g.resolveEnteringAttackTarget? enterCtrl attacking attackingTarget
      else none
    let rawBeforeSnap := board.snapshot boardOld
    let beforeSnap :=
      if old.zone == .battlefield && rawBeforeSnap.controller.isNone && lkiController?.isSome then
        { rawBeforeSnap with controller := lkiController? }
      else rawBeforeSnap
    let moveRep :=
      g.replaceZoneMove old beforeSnap dest (verb := verb) (actor := actor)
        (libraryPosition := libraryPosition) (preBattlefield := preBattlefield)
        (cause := cause) (lkiController? := lkiController?)
    if moveRep.choice?.isSome || moveRep.dest != .battlefield then none
    else
      let effOverridePrinted :=
        match overridePrinted with
        | some c => some c
        | none =>
          if old.zone == .battlefield && moveRep.dest != .battlefield then
            old.meldCards.map Prod.fst
          else none
      let effCtrl :=
        if moveRep.dest == .battlefield && controller.isNone then some old.owner else controller
      let arr :=
        buildMoveArrival g old moveRep.dest g.timestamp effCtrl tapped summoningSick attachedTo
          applyHope resolvedAttackTarget returnedAsArtifact onlyFoodArtifact nightBack
          extraEntersWith preBattlefield isCopy effOverridePrinted adventurerCard faceDown?
          (some fromStackTime) enterMods false moveRep.applied moveRep.cause
          (verb := verb) (coEnteringIds := coEnteringIds) (etbResume? := etbResume?)
      arr.choice?

@[noinline] private def buildMoveRecordEvent (g : Game) (old : GameObject) (beforeSnap : EventObject)
    (dest : Zone) (controller : Option PlayerId) (verb : Option ZoneVerb) (actor : Option PlayerId)
    (libraryPosition : Option LibraryPosition) (returnedAsArtifact onlyFoodArtifact : Bool)
    (enterMods : Array EnterMod) (exileInstead finalDiscarded : Bool)
    (arr : MoveArrivalResult) : GameEvent × EventCause :=
  let fresh := arr.fresh
  let newId := fresh.id
  let freshForSnap : GameObject :=
    match arr.tempCopyUntilEot with
    | some (_, copyCard) =>
      let copyCard' := if fresh.printed.isToken then { copyCard with isToken := true } else copyCard
      { fresh with printed := copyCard' }
    | none => fresh
  let needsSnapSwap : Bool :=
    dest == .battlefield || old.zone == .battlefield ||
      !freshForSnap.printed.staticAbilities.isEmpty ||
      !freshForSnap.printed.power.all (fun | .fixed _ => true | _ => false) ||
      !freshForSnap.printed.toughness.all (fun | .fixed _ => true | _ => false)
  let gWithFresh : Game :=
    let gBase := if needsSnapSwap then g.swapObjectById old.id freshForSnap else g
    let gBase :=
      if dest == .battlefield && old.zone == .stack && verb != some .counter then
        mkEtbStackCharBoard g gBase freshForSnap (some old.id)
      else gBase
    if dest == .battlefield then
      installArrivalEffects gBase newId arr.tempCopyUntilEot arr.impendingNotCreature
        returnedAsArtifact onlyFoodArtifact enterMods
        (record := false) (dedupSubtypeObj? := some freshForSnap) (riotHaste := arr.riotHaste)
        (entersKeywords := arr.entersKeywords) (entersSubtypes := arr.entersSubtypes)
        (entersTypes := arr.entersTypes) (entersBasePt? := arr.entersBasePt?)
        (entersBasePtOnly? := arr.entersBasePtOnly?)
    else gBase
  let afterSnap : EventObject :=
    match arr.tempCopyUntilEot with
    | some (origPrinted, _) =>
      { gWithFresh.snapshot freshForSnap with
        printed := some origPrinted
        isCopy := fresh.isCopy }
    | none => gWithFresh.snapshot freshForSnap
  let finalVerb : Option ZoneVerb :=
    if verb == some .sacrifice then some .sacrifice
    else if finalDiscarded || verb == some .discard then some .discard
    else if verb == some .mill then some .mill
    else if verb == some .destroy then some .destroy
    else if exileInstead then some .exile
    else verb
  let resolvedFinalCause :=
    g.resolveOptionalCause arr.finalCause
      (fallbackCtrl := actor.orElse (fun _ =>
        controller.orElse (fun _ => (g.controllerOf old).orElse (fun _ => some old.owner))))
  let happened :=
    GameEvent.moved g.turnNumber beforeSnap old.zone dest
      (discarded := finalDiscarded)
      (after := some afterSnap)
      (verb := finalVerb)
      (actor := actor)
      (entersWith := arr.entersWith)
      (libraryPosition := libraryPosition)
      (cause := resolvedFinalCause)
  (happened, resolvedFinalCause)

/-- CR 400.7a / 508.4 / 508.8: Retarget active stack-spell characteristic-changing
effects onto an arriving battlefield permanent `newId` and, when `dest == .battlefield`
and `fresh.status.attackingTarget = some tgt`, record `CombatEvent.becameAttacking`
via `recordEnteredAttackingIfNeeded`. -/
def finishMoveArrivalBecameAttacking (preMove g : Game) (old fresh : GameObject)
    (dest : Zone) (baseHappenedCause : EventCause) (verb : Option ZoneVerb := none) : Game :=
  let newId := fresh.id
  -- CR 400.7a / 613.7b: retarget active stack-spell characteristic-changing effects
  -- (Layer-3 text/name changes such as Artificial Evolution, Layer-4 type changes, and
  -- Layer-5 color changes) onto `newId` in place before leaving-zone expiry so each
  -- effect retains its original `EffectId` and CR 613.7b creation timestamp.
  let g :=
    if dest == .battlefield && old.zone == .stack && verb != some .counter &&
        (g.findObject? newId).any (·.isOnBattlefield) then
      g.activeEffects.foldl (fun g (oldEid, eff) =>
        match eff with
        | .layered (.objects ids) le dur =>
          if isStackTransferableCharEffect le && ids.contains old.id && preMove.durationActive dur then
            let nextDur :=
              match dur with
              | .whileInZone sid .stack => if sid == old.id then .indefinite else dur
              | other => other
            let nextIds := ids.map (fun id => if id == old.id then newId else id)
            g.change (.retargetEffect oldEid (.layered (.objects nextIds) le nextDur))
          else g
        | .replacement rspec (.whileInZone sid .stack) =>
          if sid == old.id && preMove.durationActive (.whileInZone sid .stack) then
            match rspec.kind with
            | .exileIfLeavesBattlefield oid =>
              if oid == old.id then
                g.change (.retargetEffect oldEid (.replacement
                  { rspec with
                    id := { rspec.id with object := some newId }
                    source := some newId
                    kind := .exileIfLeavesBattlefield newId }
                  .indefinite))
              else g
            | _ => g
          else g
        | _ => g) g
    else g
  g.recordEnteredAttackingIfNeeded
    (if dest == .battlefield then fresh.status.attackingTarget else none)
    newId baseHappenedCause

@[noinline] private def finishMovePostRecord (preMove g : Game) (localHooks : MovementHooks)
    (old : GameObject) (oldName : String) (dest : Zone)
    (returnedAsArtifact onlyFoodArtifact : Bool) (enterMods : Array EnterMod)
    (effSkipIds : Array ObjectId) (moveRep : ZoneMoveReplacementResult)
    (arr : MoveArrivalResult) (resolvedFinalCause : EventCause)
    (verb : Option ZoneVerb := none) : Game :=
  let fresh := arr.fresh
  let newId := fresh.id
  let happenedCause :=
    (g.events.findSomeRev? (·.cause?)).getD resolvedFinalCause
  let baseHappenedCause := happenedCause.unreplaced
  let g := finishMoveArrivalBecameAttacking preMove g old fresh dest baseHappenedCause (verb := verb)
  let g := g.expireLeavingObjectEffectsWithLogsWith localHooks old (preState? := some preMove)
    (skipLogIds := effSkipIds) (includeWhileSource := old.zone == .battlefield)
  let g :=
    match g.findObject? newId with
    | some _ =>
      if dest == Zone.battlefield then
        installArrivalEffects g newId arr.tempCopyUntilEot arr.impendingNotCreature
          returnedAsArtifact onlyFoodArtifact enterMods
          (record := true) (baseCause := some baseHappenedCause)
          (hooks? := some localHooks)
          (riotHaste := arr.riotHaste)
          (entersKeywords := arr.entersKeywords)
          (entersSubtypes := arr.entersSubtypes)
          (entersTypes := arr.entersTypes)
          (entersBasePt? := arr.entersBasePt?)
          (entersBasePtOnly? := arr.entersBasePtOnly?)
          (betweenBaseAndMods := fun g =>
            let g : Game :=
              if old.zone == .stack && preMove.isCreature old &&
                  GameEvent.riderManaSpentOn g.events old.id .gainsHaste then
                g.createEffectWith localHooks
                  (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
                  (cause := some baseHappenedCause)
              else g
            let g : Game :=
              if old.zone == .stack then
                let condHaste := GameEvent.conditionalHasteManaRidersSpentOn g.events old.id
                if !condHaste.isEmpty &&
                    condHaste.any (fun pred =>
                      pred.satisfies (preMove.types old) (preMove.supertypes old) (preMove.subtypes old)
                        old.isCommander (preMove.objectManaValue old) (preMove.copiableValues old).manaCost.containsX) then
                  g.createEffectWith localHooks
                    (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .untilEndOfTurn)
                    (cause := some baseHappenedCause)
                else g
              else g
            -- CR 702.62a: A creature spell cast via suspend gains haste until its
            -- controller loses control of the spell or the permanent it becomes.
            let g :=
              if old.zone == .stack then
                match preMove.activeEffects.findSome? (fun (eid, eff) =>
                  match eff with
                  | .layered (.objects ids) (.abilities ab _) (.whileControlledBy sid ctrl) =>
                    if sid == old.id && ids.contains old.id && ab.keywords.contains Keyword.haste &&
                        preMove.controllerOf old == some ctrl &&
                        preMove.durationActive (.whileControlledBy sid ctrl) then
                      some (eid, ctrl)
                    else none
                  | _ => none) with
                | some (oldEid, ctrl) =>
                  let g := g.expireEffectByIdWith localHooks oldEid (cause := some baseHappenedCause)
                  if (g.findObject? newId).any (fun o => o.isOnBattlefield && g.controllerOf o == some ctrl) then
                    g.createEffectWith localHooks
                      (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none)
                        (.whileControlledBy newId ctrl))
                      (cause := some baseHappenedCause)
                  else g
                | none => g
              else g
            -- CR 400.7a / 613.7b: transfer stack-granted abilities (Serra Paragon `.whileInZone`
            -- triggered abilities and Bloodthirst / Unleash / Ravenous keyword grants such as
            -- Bloodlord of Vaasgoth) onto the permanent the spell becomes as it resolves in a
            -- single pass, preserving the full `AbilitySet` (including co-granted
            -- keywords/abilities), remaining target IDs, original duration (except
            -- `.whileInZone old.id .stack`), and original creation timestamp.
            let g :=
              if old.zone == .stack && verb != some .counter then
                preMove.activeEffects.foldl (fun g (oldEid, eff) =>
                  match eff with
                  | .layered (.objects ids) (.abilities ab .none) dur =>
                    let isStackTrig :=
                      match dur with
                      | .whileInZone sid .stack => sid == old.id && !ab.triggeredAbilities.isEmpty
                      | _ => false
                    let hasEtbKw := ab.keywords.any KeywordAbility.isStackTransferableEtbKeyword
                    let isStackEotKw := dur == .untilEndOfTurn && !ab.keywords.isEmpty
                    if ids.contains old.id && (isStackTrig || hasEtbKw || isStackEotKw) && preMove.durationActive dur then
                      let nextDur :=
                        match dur with
                        | .whileInZone sid .stack => if sid == old.id then .indefinite else dur
                        | other => other
                      let origPos := (preMove.activeEffects.findIdx? (·.1 == oldEid)).getD 0
                      let origTs := ab.timestampOverride?.getD (preMove.effectTimestamp oldEid origPos)
                      let origEffId := ab.sourceEffectId?.getD oldEid
                      let nextAb :=
                        if isStackTrig && !hasEtbKw then ab
                        else { ab with timestampOverride? := some origTs, sourceEffectId? := some origEffId }
                      let nextIds := ids.map (fun id => if id == old.id then newId else id)
                      let g :=
                        if g.activeEffects.any (·.1 == oldEid) then
                          g.expireEffectByIdWith localHooks oldEid (cause := some baseHappenedCause)
                        else g
                      if (g.findObject? newId).any (·.isOnBattlefield) then
                        g.createEffectWith localHooks
                          (.layered (.objects nextIds) (.abilities nextAb .none) nextDur)
                          (cause := some baseHappenedCause)
                      else g
                    else g
                  | _ => g) g
              else g
            -- CR 400.7b / 611.3a–b / 613.7a: static spell grants of Bloodthirst / Unleash /
            -- Ravenous / Offspring continue to apply to the permanent the spell becomes as it
            -- resolves only while the source permanent remains on the battlefield with that
            -- static ability matching `caster`, retaining the static source timestamp and
            -- per-source Offspring occurrence index (CR 702.175b).
            if old.zone == .stack && verb != some .counter && (g.findObject? newId).any (·.isOnBattlefield) then
              let caster := old.controller.getD old.owner
              let staticEtbKws :=
                (preMove.staticSpellKeywordGrantsWithTs caster old).filter
                  (fun (_, kw, _, gainAsYouCast) => !gainAsYouCast && KeywordAbility.isStackTransferableEtbKeyword kw)
              (staticEtbKws.foldl (fun (g, srcCounts) (srcId, kw, ts, _) =>
                let (offIdx, srcCounts') :=
                  if KeywordAbility.isOffspring kw then
                    let idx := (srcCounts.find? (·.1 == srcId)).map Prod.snd |>.getD 0
                    let sc' :=
                      if srcCounts.any (·.1 == srcId) then
                        srcCounts.map fun (id, c) => if id == srcId then (id, c + 1) else (id, c)
                      else srcCounts.push (srcId, 1)
                    (idx, sc')
                  else (0, srcCounts)
                let g' :=
                  g.createEffectWith localHooks
                    (.layered (.objects #[newId])
                      (.abilities {
                        keywords := #[kw]
                        staticGrantSource? := some (srcId, caster)
                        staticGrantIdx := offIdx
                        timestampOverride? := some ts
                      } .none)
                      (.whileSourceOnBattlefield srcId))
                    (cause := some baseHappenedCause)
                (g', srcCounts')) (g, (#[] : Array (ObjectId × Nat)))).1
            else g)
      else g
    | none => g
  let g :=
    if dest == .exile && !moveRep.exileCounters.isEmpty then
      moveRep.exileCounters.foldl (fun g k =>
        match g.findObject? newId with
        | some cur =>
          if cur.zone == .exile then
            g.record (GameEvent.counters g.turnNumber none (g.snapshot cur) k 1
              (cause := resolvedFinalCause))
          else g
        | none => g) g
    else g
  let g :=
    if dest == .exile && moveRep.exileGrantSuspend then
      match g.findObject? newId with
      | some cur =>
        if cur.zone == .exile && !cur.printed.isToken && !cur.isCopy &&
            !(g.evalLayer6Fast cur).kw.any (fun | .suspend _ _ => true | _ => false) then
          (g.createEffectWith localHooks
            (.layered (.objects #[cur.id])
              (.abilities { keywords := #[.suspend 0 {}] } .none)
              (.whileInZone cur.id .exile))
            (cause := some resolvedFinalCause)).logMsg s!"{g.name cur} gains suspend"
        else g
      | none => g
    else g
  let g :=
    if dest == .exile && moveRep.exileBecomesPlotted then
      match g.findObject? newId with
      | some cur =>
        if cur.zone == .exile && !cur.printed.isToken && !cur.isCopy then
          (g.record (GameEvent.becamePlotted g.turnNumber (g.snapshot cur)
            (actor := some cur.owner)
            (cause := resolvedFinalCause))).logMsg s!"{g.name cur} becomes plotted"
        else g
      | none => g
    else g
  let g :=
    match moveRep.exileLinkToSource? with
    | some srcId =>
      if dest == .exile && (g.findObject? srcId).any (·.isOnBattlefield) then
        match g.findObject? newId with
        | some cur =>
          if cur.zone == .exile && !cur.printed.isToken && !cur.isCopy then
            let g := g.change (.object srcId (.pushLeaveTriggerExile cur.id))
            g.change (.object cur.id (.exiledBy (some srcId)))
          else g
        | none => g
      else g
    | none => g
  let g :=
    match moveRep.reboundController? with
    | some rbCtrl =>
      if dest == .exile then
        g.registerDelayedTrigger
          { controller := rbCtrl
            source := g.findObject? newId
            kind := .reboundCast newId
            cause := baseHappenedCause }
          |>.logMsg s!"{oldName} is exiled with rebound (CR 702.88a)"
      else g
    | none => g
  let g :=
    match moveRep.adventureController? with
    | some advCtrl =>
      if dest == .exile then
        match g.findObject? newId with
        | some o =>
          if !g.stillInGame advCtrl then
            g.logMsg s!"{g.name o} is exiled"
          else
            let g := g.createEffectWith localHooks (.playPermission o.id {
                player := advCtrl
                fromAdventure := true
                landsAllowed := true })
              (cause := some baseHappenedCause)
            g.logMsg
              s!"{g.name o} is exiled. {g.playerName advCtrl} may cast it for as long as it remains exiled (CR 716.3d)"
        | none => g
      else g
    | none => g
  let g :=
    if arr.weaverBonus > 0 then
      match g.findObject? newId with
      | some newObj =>
        g.logMsg s!"{g.nameWithToken newObj} enters with {arr.weaverBonus} additional +1/+1 counter(s)"
      | none => g
    else g
  let g :=
    if dest == .battlefield && old.zone == .stack && !arr.faceDown &&
        arr.fresh.printed.isRoomCard then
      match g.findObject? newId with
      | some curObj =>
        if curObj.isOnBattlefield && (g.copiableValues curObj).isRoomCard &&
            (curObj.status.leftDoorUnlocked || curObj.status.rightDoorUnlocked) then
          let rightDoor := curObj.status.rightDoorUnlocked && !curObj.status.leftDoorUnlocked
          let fullyUnlocked := curObj.status.leftDoorUnlocked && curObj.status.rightDoorUnlocked
          g.record (GameEvent.doorChanged g.turnNumber (g.snapshot curObj) rightDoor true
            (fullyUnlocked := fullyUnlocked) (actor := g.controllerOf curObj) (cause := baseHappenedCause))
        else g
      | none => g
    else g
  reconcileControlAfterTransitionWith preMove g localHooks (cause := some baseHappenedCause)

/-- CR 701.9c: Inspect the keywords of a card discarded since `startEventIdx` only if its
characteristics are defined (it moved to a public zone face-up, or was revealed). When a
replacement effect such as *Library of Leng* puts the card into a hidden zone (library)
without revealing it, its characteristics are undefined (`none`). -/
def discardedCardKnownKeywords (g : Game) (preId : ObjectId) (startEventIdx : Nat) :
    Option (Array KeywordAbility) :=
  let slice := g.events.extract startEventIdx g.events.size
  match slice.reverse.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved before after _ toZone .discard _ _ _)) =>
      if before.id == some preId then some (before, after, toZone) else none
    | _ => none) with
  | none => none
  | some (before, after, toZone) =>
    let inPublicFaceUp : Bool :=
      match toZone with
      | .graveyard _ => true
      | _ => isPublicZone toZone && !after.faceDown
    let revealed : Bool :=
      slice.any fun e =>
        match e.change with
        | .rules (.player (.revealed _ ids)) =>
          ids.contains preId || after.id.any ids.contains
        | _ => false
    if !inPublicFaceUp && !revealed then none
    else
      match after.id.bind g.findObject? with
      | some o =>
        if o.zone == toZone then some (g.currentKeywords o)
        else (after.printed.orElse fun _ => before.printed).map (·.keywords)
      | none =>
        (after.printed.orElse fun _ => before.printed).map (·.keywords)

/-- Deduplicate and accumulate keyword counter kinds matched by `kws` (including CR 702.11f
hexproof-from-quality matching `.hexproof none`). -/
def mergeDiscardKeywordCounters (kws : Array KeywordAbility)
    (keywordPool gained : Array CounterKind) : Array CounterKind :=
  let cardHasCounterKeyword (k : CounterKind) : Bool :=
    match k.grantedKeyword? with
    | some (.simple sk) => kws.any (fun | .simple s => s == sk | _ => false)
    | some (.hexproof none) => kws.any (fun | .hexproof _ => true | _ => false)
    | some kw => kws.contains kw
    | none => false
  keywordPool.foldl (fun acc k =>
    if !acc.contains k && cardHasCounterKeyword k then acc.push k else acc) gained

/-- Finalize a saved `etbResume?` state after pre-entry as-enters discards have resolved,
writing the deduplicated keyword counters from public/revealed discards into `rawCounters`
before CR 616.1g counter-modification replacements and battlefield arrival run. -/
def finalizeEtbResumeWithDiscards (etbResume? : Option (EtbLoopState × Array ReplacementId))
    (gained : Array CounterKind) : Option (EtbLoopState × Array ReplacementId) :=
  etbResume?.map fun (st, app) =>
    let nextCounters := gained.foldl (fun bag k => bag.add k 1) st.rawCounters
    ({ st with
        rawCounters := nextCounters
        discardCardsOnEnter := #[]
        discardKeywordCounters := gained
        discardsExecuted := true }, app)

mutual

/-- `partial` because linked-exile returns recurse into `move` (CR 610.3). -/
partial def move (g : Game) (id : ObjectId) (dest : Zone)
    (controller : Option PlayerId := none)
    (tapped : Bool := false) (summoningSick : Bool := true)
    (attachedTo : Option ObjectId := none) (applyHope : Bool := true)
    (attacking : Bool := false)
    (attackingTarget : Option AttackTarget := none)
    (returnedAsArtifact : Bool := false) (onlyFoodArtifact : Bool := false)
    (nightBack : Bool := false)
    (extraEntersWith : CounterBag := #[])
    (verb : Option ZoneVerb := none) (actor : Option PlayerId := none)
    (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (isCopy : Option Bool := none)
    (overridePrinted : Option CardDef := none)
    (adventurerCard : Option CardDef := none)
    (faceDown? : Option Bool := none)
    (fromStackTime? : Option Nat := none)
    (enterMods : Array EnterMod := #[])
    (cause : Option EventCause := none)
    (suppressInteractive : Bool := false)
    (lkiController? : Option PlayerId := none)
    (skipUnattachIds : Array ObjectId := #[])
    (attachedToPlayer : Option PlayerId := none)
    (coEnteringIds : Array ObjectId := #[])
    (etbResume? : Option (EtbLoopState × Array ReplacementId) := none)
    (meldCards? : Option (CardDef × CardDef) := none)
    (meldLibOrder? : Option Bool := none) : Game × ObjectId :=
  let quietMove :=
    suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  if !quietMove && g.sbaPaused then
    let old? := g.findObject? id
    let dest := match old? with | some old => dest.toOwnerZone old.owner | none => dest
    let fromStackTime :=
      fromStackTime?.getD
        (if dest == .battlefield then (old?.filter (·.zone == .stack)).map (·.status.time) |>.getD 0 else 0)
    let enterCtrl := (controller.orElse (fun _ => old?.map (·.owner))).getD g.activePlayer
    let resolvedAttackTarget : Option AttackTarget :=
      if dest == .battlefield then g.resolveEnteringAttackTarget? enterCtrl attacking attackingTarget
      else none
    let isAttacking := resolvedAttackTarget.isSome
    (g.chainWork
      (.move id dest controller verb actor faceDown? tapped
        isAttacking resolvedAttackTarget nightBack returnedAsArtifact onlyFoodArtifact
        extraEntersWith libraryPosition fromStackTime applyHope preBattlefield
        isCopy overridePrinted adventurerCard summoningSick attachedTo enterMods cause
        lkiController? skipUnattachIds coEnteringIds etbResume? attachedToPlayer meldCards?
        meldLibOrder?),
     id)
  else
  match g.findObject? id with
  | none => (g, id)
  | some old =>
  -- CR 111.8: a token that has left the battlefield can't move to another zone
  -- or come back onto the battlefield.
  if old.printed.isToken && old.zone != .battlefield then
    (g, id)
  else
  -- CR 400.3: if an object would go to any library, graveyard, or hand other than
  -- its owner's, it goes to its owner's corresponding zone.
  let dest := dest.toOwnerZone old.owner
  let (g, (newId, headSource, didMove)) :=
    g.withBatchCoreReturn cause (suppressInteractive := suppressInteractive) fun g =>
      let (board, boardOld) := preBatchBoardFor g old
      let enterCtrl := controller.getD old.owner
      let resolvedAttackTarget : Option AttackTarget :=
        if dest == .battlefield then g.resolveEnteringAttackTarget? enterCtrl attacking attackingTarget
        else none
      let isAttacking := resolvedAttackTarget.isSome
      let rawBeforeSnap := board.snapshot boardOld
      let beforeSnap :=
        if old.zone == .battlefield && rawBeforeSnap.controller.isNone && lkiController?.isSome then
          { rawBeforeSnap with controller := lkiController? }
        else rawBeforeSnap
      let buildArrival (g : Game) (targetZone : Zone) (asOf : Nat)
          (applied : Array ReplacementId := #[]) (curCause : Option EventCause := cause)
          (moveEnterCounters : CounterBag := #[])
          (putCardBFirst : Bool := false) :
          MoveArrivalResult :=
        let effOverridePrinted :=
          match overridePrinted with
          | some c => some c
          | none =>
            if old.zone == .battlefield && targetZone != .battlefield then
              old.meldCards.map fun (cA, cB) => if putCardBFirst then cB else cA
            else none
        let effCtrl :=
          if targetZone == .battlefield && controller.isNone then some old.owner else controller
        let effExtraCounters :=
          if moveEnterCounters.isEmpty then extraEntersWith
          else extraEntersWith.merge moveEnterCounters
        buildMoveArrival g old targetZone asOf effCtrl tapped summoningSick attachedTo applyHope
          resolvedAttackTarget returnedAsArtifact onlyFoodArtifact nightBack effExtraCounters
          preBattlefield isCopy effOverridePrinted adventurerCard faceDown? fromStackTime? enterMods
          quietMove applied curCause (attachedToPlayer := attachedToPlayer) (verb := verb)
          (coEnteringIds := coEnteringIds) (etbResume? := etbResume?) (meldCards? := meldCards?)
      -- Run the CR 616.1 replacement loop for leaving/destination replacements (CR 614.6).
      let origDest := dest
      let moveRep :=
        g.replaceZoneMove old beforeSnap dest (verb := verb) (actor := actor)
          (libraryPosition := libraryPosition) (preBattlefield := preBattlefield)
          (cause := cause) (lkiController? := lkiController?)
      let dest := moveRep.dest.toOwnerZone old.owner
      -- CR 731.3e: When a token merged permanent leaves the battlefield for a graveyard,
      -- card-only graveyard replacements apply individually to each non-token card component
      -- merged underneath it (participating in CR 616.1 choice ordering before recording).
      let (mergedUnderReps, mergedUnderChoice?, mergedUnderApplied) :
          Array (Option ZoneMoveReplacementResult) × Option (PlayerId × Array ReplacementId) × Array ReplacementId :=
        if old.zone == .battlefield && dest != .battlefield &&
            !old.mergedUnder.isEmpty && old.printed.isToken then
          let initOrd :=
            moveRep.applied.foldl (fun ord rid =>
              match ord.idxOf? rid with
              | some idx => ord.eraseIdxIfInBounds idx
              | none => ord) g.replacementOrder
          let (reps, ch?, app, _) :=
            old.mergedUnder.foldl
              (fun (accReps, accChoice, accApp, curOrd) comp =>
                if comp.isToken then
                  (accReps.push none, accChoice, accApp, curOrd)
                else
                  let baseCompDest : Zone := dest.toOwnerZone comp.owner
                  match baseCompDest with
                  | .graveyard _ =>
                    let (cRep, nextOrd) :=
                      replaceMergedCardComponent g board old boardOld comp baseCompDest
                        (preBattlefield := preBattlefield) (cause := moveRep.cause)
                        (lkiController? := lkiController?) (order := curOrd)
                    let nextChoice := accChoice.orElse (fun _ => cRep.choice?)
                    let nextApp :=
                      cRep.applied.foldl (fun a rid => if a.contains rid then a else a.push rid) accApp
                    (accReps.push (some cRep), nextChoice, nextApp, nextOrd)
                  | _ => (accReps.push none, accChoice, accApp, curOrd))
              (#[] , none, #[], initOrd)
          (reps, ch?, app)
        else (#[], none, #[])
      let cantEnterFromCurZone := dest == .battlefield && g.cantEnterBattlefieldFromZone old
      let preCheckArrival? :=
        if (quietMove || moveRep.choice?.isNone) && dest == .battlefield && !cantEnterFromCurZone then
          some (buildArrival g dest g.timestamp moveRep.applied moveRep.cause moveRep.enterCounters)
        else none
      let (preCheckArrivalChoice?, preCheckStayNoAuraHost, preCheckStayInstantSorcery, preCheckStayNotDfc, preCheckAllApplied) :=
        match preCheckArrival? with
        | some arr =>
          (arr.choice?, arr.stayNoAuraHost, arr.stayInstantSorcery, arr.stayNotDfc, arr.allApplied)
        | none => (none, false, false, false, moveRep.applied)
      match (if quietMove then none else moveRep.choice?.orElse (fun _ => preCheckArrivalChoice?.orElse (fun _ => mergedUnderChoice?))) with
      | some (chooser, choices) =>
        let fromStackTime := fromStackTime?.getD (if origDest == .battlefield && old.zone == .stack then old.status.time else 0)
        let savedEtbResume? :=
          if moveRep.choice?.isNone then preCheckArrival?.bind (·.etbResume?) else none
        (g.promptChooseReplacement chooser choices
          (.move id origDest controller verb actor faceDown? tapped
            isAttacking resolvedAttackTarget nightBack returnedAsArtifact onlyFoodArtifact
            extraEntersWith libraryPosition fromStackTime applyHope preBattlefield
            isCopy overridePrinted adventurerCard summoningSick attachedTo enterMods cause
            lkiController? skipUnattachIds coEnteringIds savedEtbResume? attachedToPlayer meldCards?
            meldLibOrder?),
         (id, none, false))
      | none =>
      let preDiscardArr? :=
        if quietMove then none else preCheckArrival?.filter (·.needsPreEnterDiscards)
      match preDiscardArr? with
      | some arr =>
        let g := g.consumeReplacementOrder arr.allApplied
        let fromStackTime :=
          fromStackTime?.getD (if origDest == .battlefield && old.zone == .stack then old.status.time else 0)
        let resumeMove : WorkStep :=
          .move id origDest controller verb actor faceDown? tapped
            isAttacking resolvedAttackTarget nightBack returnedAsArtifact onlyFoodArtifact
            extraEntersWith libraryPosition fromStackTime applyHope preBattlefield
            isCopy overridePrinted adventurerCard summoningSick attachedTo enterMods cause
            lkiController? skipUnattachIds coEnteringIds arr.etbResume? attachedToPlayer meldCards?
            meldLibOrder?
        let discP := (arr.fresh.controller.orElse fun _ => controller).getD old.owner
        let discCause := arr.finalCause.getD (cause.getD (.gameRule .spellCast))
        match g.runAsEntersDiscardsCore discP none arr.discardCardsOnEnter arr.discardKeywordPool #[] discCause resumeMove with
        | (gPaused, none) => (gPaused, (id, none, false))
        | (gAfter, some gained) =>
          let finalEtbResume? := finalizeEtbResumeWithDiscards arr.etbResume? gained
          let (gFinal, finalId) :=
            gAfter.move id origDest controller (tapped := tapped) (summoningSick := summoningSick)
              (attachedTo := attachedTo) (applyHope := applyHope)
              (attacking := isAttacking) (attackingTarget := resolvedAttackTarget)
              (returnedAsArtifact := returnedAsArtifact) (onlyFoodArtifact := onlyFoodArtifact)
              (nightBack := nightBack) (extraEntersWith := extraEntersWith)
              (verb := verb) (actor := actor) (libraryPosition := libraryPosition)
              (preBattlefield := preBattlefield) (isCopy := isCopy)
              (overridePrinted := overridePrinted) (adventurerCard := adventurerCard)
              (faceDown? := faceDown?) (fromStackTime? := some fromStackTime)
              (enterMods := enterMods) (cause := cause)
              (suppressInteractive := suppressInteractive)
              (lkiController? := lkiController?) (skipUnattachIds := skipUnattachIds)
              (attachedToPlayer := attachedToPlayer) (coEnteringIds := coEnteringIds)
              (etbResume? := finalEtbResume?) (meldCards? := meldCards?)
              (meldLibOrder? := meldLibOrder?)
          (gFinal, (finalId, none, false))
      | none =>
      if cantEnterFromCurZone then
        let g := g.consumeReplacementOrder preCheckAllApplied
        let oldName := g.name old
        (g.logMsg s!"{oldName} can't enter the battlefield from its current zone (CR 101.2)",
         (id, none, false))
      else if preCheckStayNotDfc then
        let g := g.consumeReplacementOrder preCheckAllApplied
        let oldName := g.name old
        (g.logMsg s!"{oldName} isn't a double-faced card and remains in its current zone (CR 712.11a)",
         (id, none, false))
      else if preCheckStayInstantSorcery then
        let g := g.consumeReplacementOrder preCheckAllApplied
        let oldName := g.name old
        if instantOrSorceryStackGoesToGraveyard old verb cause then
          -- CR 701.27j / 701.28h / 712.11b / 608.2n: a DFC spell (or spell copy) that
          -- would enter with an instant or sorcery face up, or a resolving spell that
          -- cannot enter the battlefield under CR 304.4 / 307.4, moves to its owner's
          -- graveyard first; a copy then ceases to exist via SBA (CR 704.5e).
          let (g', gyId) :=
            g.move old.id (.graveyard old.owner) none (verb := verb) (actor := actor)
              (cause := cause) (suppressInteractive := suppressInteractive)
          let msg :=
            if old.printed.otherFace.isSome then
              s!"{oldName} goes to the graveyard (instant or sorcery face can't enter the battlefield; CR 701.27j / 701.28h / 712.11b)"
            else
              s!"{oldName} goes to the graveyard (an instant or sorcery can't enter the battlefield; CR 304.4 / 307.4 / 608.2n)"
          if let .chooseReplacement .. := g'.pending then
            (g'.chainWork
                (.finishPostStep (.logDiscardIfInGraveyard old.id old.owner msg)),
              (gyId, none, false))
          else if (g'.followMovedToZone? old.id (· == .graveyard old.owner)).isSome then
            (g'.logMsg msg, (gyId, none, false))
          else
            (g', (gyId, none, false))
        else
          let crRef :=
            if old.printed.otherFace.isSome then "CR 304.4 / 307.4 / 712.11b"
            else "CR 304.4 / 307.4 / 400.4a"
          (g.logMsg s!"{oldName} remains in its current zone (an instant or sorcery can't enter the battlefield; {crRef})",
           (id, none, false))
      else if preCheckStayNoAuraHost then
        let localHooks : MovementHooks := {
          runEndControlExileLoop := fun st rem c pl sk sup => st.runEndControlExileLoop rem c pl sk sup
          flushQueuedLinkedExile := fun st sup => st.flushQueuedLinkedExile sup
        }
        let g := g.consumeReplacementOrder preCheckAllApplied
        let oldName := g.name old
        if old.zone == .stack then
          if old.isCopy then
            (g.ceaseToExistWith localHooks old.id (cause := some (.stateBased .copyOutsideStackOrBf))
              |>.logMsg s!"{oldName} ceases to exist (can't be attached legally; CR 303.4g / 704.5e)",
             (old.id, none, false))
          else
            let (g', gyId) :=
              g.move old.id (.graveyard old.owner) none (verb := verb) (actor := actor)
                (cause := cause) (suppressInteractive := suppressInteractive)
            let msg := s!"{oldName} goes to the graveyard (can't be attached legally; CR 303.4g)"
            -- CR 614.6: log only once the Aura actually reaches its owner's graveyard.
            if let .chooseReplacement .. := g'.pending then
              (g'.chainWork
                  (.finishPostStep (.logDiscardIfInGraveyard old.id old.owner msg)),
                (gyId, none, false))
            else if (g'.followMovedToZone? old.id (· == .graveyard old.owner)).isSome then
              (g'.logMsg msg, (gyId, none, false))
            else
              (g', (gyId, none, false))
        else if old.zone == .exile then
          (g.logMsg s!"{oldName} remains in exile (can't be attached legally; CR 303.4f / CR 614.6)",
           (id, none, false))
        else
          (g.logMsg s!"{oldName} remains in its current zone (can't be attached legally; CR 303.4f)",
           (id, none, false))
      else
      let ownerLibSize : Nat :=
        match dest with
        | .library p => ((g.findPlayer? p).map (·.library.size)).getD 0
        | _ => 0
      -- CR 401.2 / 713.8: Normalize `fromTop 0` to `.top`, and `fromTop k` at or beyond the
      -- current library size to `.bottom` before prompting or choosing insertion order so
      -- both halves of a melded permanent preserve the owner's chosen relative order even on
      -- short libraries where `insertIntoZoneList` would otherwise clamp both to index 0.
      let effLibPos : Option LibraryPosition :=
        match moveRep.libraryPosition?.orElse (fun _ => libraryPosition) with
        | some (.fromTop 0) => some .top
        | some (.fromTop k) => if k ≥ ownerLibSize then some .bottom else some (.fromTop k)
        | other => other
      let needsMeldLibOrder : Bool :=
        !quietMove && meldLibOrder?.isNone &&
        old.zone == .battlefield && dest == .library old.owner &&
        !moveRep.shuffleIntoLibrary && effLibPos != some .shuffledIn &&
        old.meldCards.isSome && g.stillInGame old.owner
      if needsMeldLibOrder then
        match old.meldCards with
        | some (cardA, cardB) =>
          let ordinalWord (n : Nat) : String :=
            match n with
            | 1 => "top"
            | 2 => "second"
            | 3 => "third"
            | k => s!"{k}th"
          let posDesc :=
            match effLibPos with
            | some .bottom => "on the bottom of their library"
            | some (.fromTop k) => s!"{ordinalWord (k + 1)} from the top of their library"
            | _ => "on top of their library"
          let prompt :=
            match effLibPos with
            | some .bottom =>
              s!"choose order on the bottom of your library: 0 = {cardA.name} above {cardB.name} ({cardB.name} on bottom), 1 = {cardB.name} above {cardA.name} ({cardA.name} on bottom)"
            | some (.fromTop k) =>
              s!"choose order {ordinalWord (k + 1)} from the top of your library: 0 = {cardA.name} above {cardB.name}, 1 = {cardB.name} above {cardA.name}"
            | _ =>
              s!"choose order on top of your library: 0 = {cardA.name} on top (drawn first), 1 = {cardB.name} on top (drawn first)"
          let fromStackTime := fromStackTime?.getD 0
          let resumeMove : WorkStep :=
            .move id origDest controller verb actor faceDown? tapped
              isAttacking resolvedAttackTarget nightBack returnedAsArtifact onlyFoodArtifact
              extraEntersWith libraryPosition fromStackTime applyHope preBattlefield
              isCopy overridePrinted adventurerCard summoningSick attachedTo enterMods cause
              lkiController? skipUnattachIds coEnteringIds etbResume? attachedToPlayer meldCards?
              none
          let g := g.beginResolutionChoice old.owner
            (.chooseOption (.mode (.meldLibraryOrder id cardA.name cardB.name) #[0, 1] prompt))
            s!"{g.playerName old.owner} chooses the relative order of {cardA.name} and {cardB.name} {posDesc} (CR 713.8)"
          (g.chainWork resumeMove, (id, none, false))
        | none => (g, (id, none, false))
      else
      let putMeldCardBFirst : Bool :=
        if dest == .library old.owner then
          match meldLibOrder? with
          | some aCloserToTop => if effLibPos == some .bottom then !aCloserToTop else aCloserToTop
          | none => false
        else false
      let localHooks : MovementHooks := {
        runEndControlExileLoop := fun st rem c pl sk sup => st.runEndControlExileLoop rem c pl sk sup
        flushQueuedLinkedExile := fun st sup => st.flushQueuedLinkedExile sup
      }
      let exileInstead := moveRep.exileInstead
      let finalityExile := moveRep.finalityExile
      let headSource := moveRep.headSource
      let finalDiscarded :=
        verb == some .discard ||
          match old.zone, origDest with
          | .hand p, .graveyard q => p == q
          | _, _ => false
      let oldName := g.name old
      let g :=
        if finalityExile then
          g.logMsg s!"A finality counter exiles {oldName} instead of putting it into a graveyard"
        else g
      let hasLeavingEffect :=
        g.activeEffects.any fun (_, e) => g.effectExpiresWithLeavingObj old.id old.zone #[] e
      let effSkipIds : Array ObjectId :=
        if old.isBattlefieldObject || old.zone == .command || hasLeavingEffect then
          (g.coDepartingIds #[old.id]).foldl
            (fun acc cid => if acc.contains cid then acc else acc.push cid) skipUnattachIds
        else skipUnattachIds
      let g :=
        if old.zone == .battlefield then
          let g :=
            match old.status.pairedWith with
            | some pid =>
              if dest != Zone.battlefield then
                g.record (GameEvent.unpaired g.turnNumber old.id pid (cause := .gameRule .leavingZone))
              else g
            | none => g
          g.unattachFrom id (skipIds := effSkipIds) (preState? := some board)
        else g
      -- The copy of a prepare spell stays in exile only while its permanent is
      -- on the battlefield (ruling 742).
      let g :=
        if old.zone == .battlefield then g.removePreparedCopyWith localHooks id else g
      let asOf := g.timestamp
      -- Reuse `preCheckArrival?` whenever `old.zone != .battlefield` (no unattach/unprepare
      -- mutated `g` or `g.timestamp` between the pre-check and arrival).
      let arr :=
        match (if old.zone != .battlefield && !finalityExile then preCheckArrival? else none) with
        | some cached => cached
        | none => buildArrival g dest asOf moveRep.applied moveRep.cause moveRep.enterCounters putMeldCardBFirst
      let g := g.consumeReplacementOrder (arr.allApplied ++ mergedUnderApplied)
      let newId := arr.fresh.id
      let g :=
        if exileInstead then
          -- CR 700.4: only a battlefield-to-graveyard move is "dying".
          if old.zone == .battlefield then
            g.logMsg s!"{oldName} is exiled instead of dying (CR 614.6)"
          else
            match origDest with
            | .graveyard _ =>
              g.logMsg s!"{oldName} is exiled instead of going to a graveyard (CR 614.6)"
            | _ =>
              -- CR 702.34a: a stack-leave replacement to a non-graveyard zone.
              g.logMsg s!"{oldName} is exiled instead of leaving the stack (CR 614.6)"
        else if moveRep.shuffleIntoLibrary then
          let revStr := if moveRep.revealOnReplace then "revealed and " else ""
          g.logMsg s!"{oldName} is {revStr}shuffled into {g.playerName old.owner}'s library instead of going to a graveyard (CR 614.6)"
        else if moveRep.libraryPosition? == some .top && verb == some .discard then
          g.logMsg s!"{oldName} is discarded onto the top of {g.playerName old.owner}'s library"
        else if origDest != .battlefield && dest == .battlefield && verb == some .discard then
          g.logMsg s!"{oldName} is put onto the battlefield instead of into {g.playerName old.owner}'s graveyard"
        else if moveRep.buybackReturned && dest == .hand old.owner then
          g.logMsg s!"{oldName} is put into {g.playerName old.owner}'s hand (buyback, CR 702.27a)"
        else g
      let effMoveCtrl :=
        if dest == .battlefield && controller.isNone then some old.owner else controller
      let (happened, resolvedFinalCause) :=
        buildMoveRecordEvent g old beforeSnap dest effMoveCtrl verb actor effLibPos
          returnedAsArtifact onlyFoodArtifact enterMods exileInstead finalDiscarded arr
      -- The object that arrives has a new id (CR 400.7). `applyZoneEvent` updates
      -- `g.objects`, zone lists, `nextObjectId`, and `timestamp`.
      let emitCraftExile : Option PlayerId :=
        if old.zone == .battlefield && dest == .exile then
          g.proposedSpell.bind fun pr =>
            if pr.activation.any (·.tag? == some .craft) then some pr.caster else none
        else none
      let preMove := g
      let g :=
        match emitCraftExile with
        | some actP =>
          g.withBatchCore (some resolvedFinalCause) fun g =>
            (g.record happened).record
              (GameEvent.exiledWhileActivating g.turnNumber beforeSnap old.zone .craft actP resolvedFinalCause)
        | none => g.record happened
      -- CR 713.5c / 713.8: Persist melded front-face pair on the newly arrived battlefield
      -- permanent so mana value (sum of front faces) and split-on-leave work both live and on replay.
      let g :=
        if dest == .battlefield then
          match meldCards? with
          | some mc => g.change (.object newId (.meldCards (some mc)))
          | none => g
        else g
      -- CR 708.9: Reveal a face-down permanent moving from the battlefield to any other zone,
      -- or a face-down spell moving from the stack to any zone other than the battlefield.
      let g :=
        if needsFaceDownRevealOnMove old dest then
          let nm := arr.fresh.printed.combinedName
          let nm := if nm.isEmpty && old.printed.isToken then "a face-down token" else nm
          g.recordFaceDownRevealOnMove old.owner newId nm
        else g
      let g := finishMovePostRecord preMove g localHooks old oldName dest returnedAsArtifact
        onlyFoodArtifact enterMods effSkipIds moveRep arr resolvedFinalCause (verb := verb)
      -- CR 713.8: When a melded permanent leaves the battlefield, both physical
      -- front-face cards move face up to the destination zone as part of the same
      -- leave batch (`cardA` via `happened`, `cardB` via a secondary `ZoneEvent.moved`
      -- so look-back dies/LTB/sacrifice triggers fire once while arrival triggers,
      -- CR 713.8c new-object lookups, and CR 713.8e card counts see both cards).
      let (g, meldBId?) : Game × Option ObjectId :=
        if old.zone == .battlefield && dest != .battlefield then
          match old.meldCards with
          | some (cardA, cardB) =>
            let secondCard := if putMeldCardBFirst then cardA else cardB
            let bId : ObjectId := ⟨g.nextObjectId⟩
            let bObj : GameObject := {
              id := bId
              printed := secondCard
              owner := old.owner
              controller := none
              zone := dest
              timestamp := g.timestamp + 1
            }
            let afterBSnap : EventObject := { g.snapshot bObj with printed := some secondCard }
            let finalVerb : Option ZoneVerb :=
              if verb == some .sacrifice then some .sacrifice
              else if finalDiscarded || verb == some .discard then some .discard
              else if verb == some .mill then some .mill
              else if verb == some .destroy then some .destroy
              else if exileInstead then some .exile
              else verb
            let happenedB :=
              GameEvent.moved g.turnNumber beforeSnap old.zone dest
                (discarded := finalDiscarded)
                (after := some afterBSnap)
                (verb := finalVerb)
                (actor := actor)
                (entersWith := #[])
                (libraryPosition := effLibPos)
                (meldSplitSecondary := true)
                (cause := resolvedFinalCause)
            (g.record happenedB, some bId)
          | none => (g, none)
        else (g, none)
      -- CR 731.3c / 731.3e: When a mutated (merged) permanent leaves the battlefield, every
      -- component merged underneath moves as part of the same leave batch (`meldSplitSecondary := true`
      -- so look-back dies/LTB triggers fire once for the single permanent while all components arrive in
      -- their destination zones). When the merged permanent is not a token, any replacement applied to
      -- it (including card-only replacements like *Leyline of the Void*) applies to every component
      -- including token components; when the merged permanent is a token, token components follow `dest`
      -- while non-token card components apply card-only graveyard replacements (`mergedUnderReps`).
      let g :=
        if old.zone == .battlefield && dest != .battlefield && !old.mergedUnder.isEmpty then
          (old.mergedUnder.foldl (fun (g, idx) comp =>
            let baseCompDest : Zone := dest.toOwnerZone comp.owner
            let compRep? : Option ZoneMoveReplacementResult :=
              match mergedUnderReps[idx]? with
              | some r? => r?
              | none => none
            let compDest : Zone :=
              (match compRep? with
               | some cRep => cRep.dest
               | none => baseCompDest).toOwnerZone comp.owner
            let compExileInstead : Bool :=
              match compRep? with
              | some cRep => cRep.exileInstead
              | none => exileInstead
            let compShuffle : Bool :=
              match compRep? with
              | some cRep => cRep.shuffleIntoLibrary
              | none => false
            let compReveal : Bool :=
              match compRep? with
              | some cRep => cRep.revealOnReplace
              | none => false
            let compExileCounters : Array CounterKind :=
              match compRep? with
              | some cRep => cRep.exileCounters
              | none => if !comp.isToken then moveRep.exileCounters else #[]
            let compHeadSource? : Option GameObject :=
              match compRep? with
              | some cRep => cRep.headSource
              | none => moveRep.headSource
            let compCause : EventCause :=
              match compRep? with
              | some cRep => g.resolveOptionalCause cRep.cause (fallbackCtrl := some comp.owner)
              | none => resolvedFinalCause
            let compFinalVerb : Option ZoneVerb :=
              if verb == some .sacrifice then some .sacrifice
              else if finalDiscarded || verb == some .discard then some .discard
              else if verb == some .mill then some .mill
              else if verb == some .destroy then some .destroy
              else if compExileInstead then some .exile
              else verb
            let cid : ObjectId := ⟨g.nextObjectId⟩
            let cObj : GameObject := {
              id := cid
              printed := adjustTokenCardDef comp.isToken comp.card
              owner := comp.owner
              controller := none
              zone := compDest
              isCommander := comp.isCommander
              timestamp := g.timestamp + 1
            }
            let afterCSnap : EventObject := { g.snapshot cObj with printed := some cObj.printed }
            let happenedC :=
              GameEvent.moved g.turnNumber beforeSnap old.zone compDest
                (discarded := finalDiscarded)
                (after := some afterCSnap)
                (verb := compFinalVerb)
                (actor := actor)
                (entersWith := #[])
                (libraryPosition := effLibPos)
                (meldSplitSecondary := true)
                (cause := compCause)
            let g := g.record happenedC
            -- CR 708.9: Reveal each face-down component of a merged permanent moving from
            -- the battlefield to any other zone as its owner moves it.
            let g :=
              if mergedCompNeedsFaceDownRevealOnMove comp old.zone compDest then
                let nm := comp.card.combinedName
                let nm := if nm.isEmpty && comp.isToken then "a face-down token" else nm
                g.recordFaceDownRevealOnMove comp.owner cid nm
              else g
            let g :=
              if compRep?.any (·.exileInstead) && compDest == .exile then
                g.logMsg s!"{comp.card.name} is exiled instead of going to {g.playerName comp.owner}'s graveyard (CR 731.3e)"
              else g
            let g :=
              if compDest == .exile && !compExileCounters.isEmpty && !comp.isToken then
                compExileCounters.foldl (fun g k =>
                  match g.findObject? cid with
                  | some cur =>
                    if cur.zone == .exile then
                      g.record (GameEvent.counters g.turnNumber none (g.snapshot cur) k 1
                        (cause := compCause))
                    else g
                  | none => g) g
              else g
            let g :=
              if compExileInstead && compDest == .exile && !comp.isToken then
                match compHeadSource? with
                | some hSrc => g.change (.object cid (.exiledBy (some hSrc.id)))
                | none => g
              else g
            let g :=
              if compShuffle && compDest == .library comp.owner then
                let revStr := if compReveal then "revealed and " else ""
                let g :=
                  if !quietMove then g.chainWork (.finishPostStep (.shuffleLibrary comp.owner))
                  else g
                g.logMsg
                  s!"{comp.card.name} is {revStr}shuffled into {g.playerName comp.owner}'s library instead of going to a graveyard (CR 731.3e)"
              else g
            (g, idx + 1)) (g, 0)).1
        else g
      -- CR 607.2a / 713.8c: record `exiledBy` when a permanent's death-to-exile replacement
      -- exiles a card (or both front-face cards of a split melded permanent).
      let g :=
        if exileInstead && dest == .exile && !old.printed.isToken then
          match moveRep.headSource with
          | some hSrc =>
            let g := g.change (.object newId (.exiledBy (some hSrc.id)))
            match meldBId? with
            | some bId => g.change (.object bId (.exiledBy (some hSrc.id)))
            | none => g
          | none => g
        else g
      -- CR 614.6: apply any life gain bundled into an exile-instead-of-dying replacement.
      let g :=
        if moveRep.exileGainLife.isEmpty || quietMove then g
        else
          moveRep.exileGainLife.foldl (fun g (gp, gl) =>
            if gl > 0 && g.stillInGame gp then
              g.chainWork (.gainLife gp gl (some resolvedFinalCause))
            else g) g
      -- CR 614.6 (The Doctor's Tomb): apply any life loss bundled into an exile-instead-of-dying replacement.
      let g :=
        if moveRep.exileLoseLife.isEmpty || quietMove then g
        else
          moveRep.exileLoseLife.foldl (fun g (lp, ll) =>
            if ll > 0 && g.stillInGame lp && !g.lifeCantChange lp then
              let g := g.record (GameEvent.life g.turnNumber lp ll (gained := false)
                (cause := resolvedFinalCause))
              g.logMsg s!"{g.playerName lp} loses {ll} life"
            else g) g
      -- CR 614.1a / 614.6: create any non-reflexive token bundled into an exile-instead-of-dying
      -- replacement (e.g. Kalitas, Traitor of Ghet) directly during the replacement without a stack trigger.
      let g :=
        if moveRep.exileCreateTokens.isEmpty || quietMove then g
        else
          moveRep.exileCreateTokens.foldl (fun g (tp, tokSpec) =>
            if g.stillInGame tp then
              g.chainWork (.createReplacementToken tp tokSpec resolvedFinalCause)
            else g) g
      -- CR 614.1c (Sin, Unending Cataclysm): remove all counters from chosen permanents as this enters.
      let g :=
        if dest == .battlefield && !quietMove && !arr.removeAllCountersTargets.isEmpty then
          arr.removeAllCountersTargets.foldl (fun g tid =>
            match g.findObject? tid with
            | some tgt =>
              if tgt.isOnBattlefield then
                let bag := tgt.status.toCounterBag.filter (·.2 > 0)
                if bag.isEmpty then g
                else
                  let pre := g
                  let g := bag.foldl (fun acc (k, n) =>
                    match acc.findObject? tid with
                    | some cur =>
                      acc.record (GameEvent.counters acc.turnNumber controller (acc.snapshot cur) k n
                        (removed := true) (cause := resolvedFinalCause))
                    | none => acc) g
                  let zeroedKinds := (bag.map Prod.fst).filter fun k =>
                    (g.findObject? tid).all (fun cur => cur.status.counterCount k == 0)
                  if zeroedKinds.isEmpty then g
                  else
                    g.expireEffectSetWith localHooks (fun _ _ e =>
                      match e.duration with
                      | .whileSourceHasCounter src k => src == tid && zeroedKinds.contains k
                      | _ => false) {
                      cause := some (EventCause.gameRule .continuousEffect)
                      preState? := some pre
                      includePhasedOut := true
                      openBatch := false
                      reconcileControl := true
                      reconcileIfEmpty := false
                      flushLinkedExile := true
                      controlLogStyle := .revertsTo
                    }
              else g
            | none => g) g
        else g
      -- MB2 playtest Buddy list (CR 614.1c / 616.1e): write the subtype chosen as this permanent entered.
      let g :=
        if dest == .battlefield && !quietMove then
          match arr.buddyListSub?, g.findObject? newId with
          | some sub, some entered =>
            let enterCtrl := (g.controllerOf entered).getD entered.owner
            (g.changePlayer enterCtrl (.addBuddyListType sub)).logMsg
              s!"{g.playerName enterCtrl} writes {sub.englishName} on their buddy list"
          | _, _ => g
        else g
      -- CR 614.1c (Mariposa Military Base): give player counters when optional enters-tapped was chosen.
      let g :=
        if dest == .battlefield && !quietMove && !arr.playerCountersOnEnter.isEmpty then
          let entries := arr.playerCountersOnEnter.map fun (p, k, n) => (p, k, n, some p)
          g.givePlayerCountersEntries entries resolvedFinalCause
        else g
      -- CR 614.1c (Mimeoplasm, Revered One): exile chosen cards as this permanent enters and link them.
      let g :=
        if dest == .battlefield && !quietMove && !arr.exileCardsOnEnter.isEmpty then
          arr.exileCardsOnEnter.foldl (fun g (cid, link) =>
            match g.findObject? cid with
            | some cObj =>
              if cObj.zone != .exile then
                let exId : ObjectId := ⟨g.nextObjectId⟩
                let exObj : GameObject := {
                  id := exId
                  printed := cObj.printed
                  owner := cObj.owner
                  controller := none
                  zone := .exile
                  timestamp := g.timestamp + 1
                  exiledBy := if link then some newId else none
                }
                let exBefore := g.snapshot cObj
                let exAfter : EventObject := { g.snapshot exObj with printed := some cObj.printed }
                let exEv := GameEvent.moved g.turnNumber exBefore cObj.zone .exile
                  (after := some exAfter) (verb := some .exile)
                  (actor := controller) (cause := resolvedFinalCause)
                let g := g.record exEv
                let g :=
                  if needsFaceDownRevealOnMove cObj .exile then
                    g.recordFaceDownRevealOnMove cObj.owner exId (unmaskedRevealName cObj)
                  else g
                let g := if link then g.change (.object exId (.exiledBy (some newId))) else g
                g.logMsg s!"{g.name cObj} is exiled with {g.name arr.fresh}"
              else g
            | none => g) g
        else g
      -- Superior Spider-Man: "When you do, exile that card." (CR 603.12 reflexive trigger)
      let g :=
        match arr.exileCopiedTarget, g.findObject? newId with
        | some copiedId, some arrived =>
          if dest == Zone.battlefield && !quietMove then
            let ctrl := (g.controllerOf arrived).getD arrived.owner
            if g.stillInGame ctrl then
              let reflEff : Effect := { body := .moveZone .triggerSubject .exile .exile {} }
              let reflAb : TriggeredAbility :=
                TriggeredAbility.ofPattern .thisEnters reflEff.body (word := .when)
              g.recordReflexiveTrigger {
                controller := ctrl
                source := arrived
                ability := reflAb
                pattern := reflAb.pattern
                causeId := some copiedId
                cause := g.findObject? copiedId
                eventCause := some resolvedFinalCause
                abilityEffect := some reflEff
                isReflexive := true
                checked := true }
            else g
          else g
        | _, _ => g
      let g :=
        if moveRep.shuffleIntoLibrary && !quietMove then
          g.chainWork (.finishPostStep (.shuffleLibrary old.owner))
        else g
      -- CR 702.35a (Madness): queue the madness cast trigger when a card was exiled via madness.
      let g :=
        match moveRep.madnessDiscard, g.findObject? newId with
        | some (mOwner, mCosts), some exiledObj =>
          if dest == Zone.exile && !quietMove && !mCosts.isEmpty && g.stillInGame mOwner then
            let madPat : TriggerPattern := .discard .you (.sameAs .this)
            let madAb : TriggeredAbility := TriggeredAbility.mkTrigger madPat { body := .noop }
            g.recordReflexiveTrigger {
              controller := mOwner
              source := exiledObj
              ability := madAb
              pattern := madPat
              eventCause := some resolvedFinalCause
              delayedTrigger := some (.madnessCast newId mCosts, resolvedFinalCause)
              checked := true }
          else g
        | _, _ => g
      (g, (newId, headSource, true))
  if !didMove then (g, newId)
  else
  let g :=
    if old.zone == .battlefield && !old.linkedExile.isEmpty then
      g.returnLinkedExileMoves old.linkedExile (suppressInteractive := quietMove)
    else g
  -- CR 702.26 / 610.4 (Out of Time, The Moment): phase in permanents phased out until `old` leaves.
  let g :=
    if old.zone == .battlefield then
      let toPhaseIn := g.objects.filter fun o =>
        o.zone == .battlefield && o.status.phasedOut &&
          o.status.phasedOutUntilSourceLeaves == some old.id
      if toPhaseIn.isEmpty then g
      else
        toPhaseIn.foldl (fun acc po =>
          match acc.findObject? po.id with
          | some livePo =>
            if livePo.zone == .battlefield && livePo.status.phasedOut then
              if acc.cantPhaseInByRule livePo then
                -- Disciple of Caelus Nin ruling: if an "until [source leaves]" phase-in is prevented,
                -- the permanent remains phased out indefinitely.
                acc.changes #[
                  .object livePo.id (.phasedOutUntilSourceLeaves none),
                  .object livePo.id (.phasedOutPermanently true)]
              else
                let acc := acc.record (GameEvent.phasedIn acc.turnNumber (acc.snapshot livePo)
                  (cause := EventCause.gameRule .continuousEffect))
                let acc := acc.logMsg s!"{acc.name livePo} phases in (CR 702.26)"
                -- Also phase in attachments indirectly phased out with `livePo` (CR 702.26g).
                let indirect := acc.objects.filter fun a =>
                  a.zone == .battlefield && a.status.phasedOut && a.status.phasedWith == some livePo.id
                indirect.foldl (fun acc2 att =>
                  match acc2.findObject? att.id with
                  | some liveAtt =>
                    if liveAtt.zone == .battlefield && liveAtt.status.phasedOut then
                      acc2.record (GameEvent.phasedIn acc2.turnNumber (acc2.snapshot liveAtt)
                        (indirectly := true) (cause := EventCause.gameRule .continuousEffect))
                    else acc2
                  | none => acc2) acc
            else acc
          | none => acc) g
    else g
  let g := g.flushQueuedLinkedExile (suppressInteractive := quietMove)
  -- Head of the Hunt / Kalitas, Traitor of Ghet: bonus token creation after exile-instead-of-dying
  -- replacement (CR 614.6).
  let g :=
    match headSource with
    | some src =>
      match g.exileOppDeathBonusToken? src with
      | some bonusTok =>
        match g.controllerOf src with
        | some p =>
          if quietMove || !g.stillInGame p then g
          else
            let ab := TriggeredAbility.ofPattern .thisEnters
              (Instruction.createTokensFixed bonusTok 1) (word := .when)
            let msg :=
              if bonusTok == .wolf then s!"{g.playerName p}'s Wolf trigger is waiting to go on the stack"
              else s!"{g.playerName p}'s token trigger is waiting to go on the stack"
            g.recordReflexiveTrigger {
                controller := p, source := src, ability := ab,
                pattern := ab.pattern, checked := true }
              |>.logMsg msg
        | none => g
      | none => g
    | none => g
  (g, newId)

/-- Execute chosen as-enters discards (CR 614.1c / 701.9c, e.g. Indominus Rex, Alpha) before
finalizing `rawCounters` and resuming `resumeStep`. Returns `(gPaused, none)` if any discard
opens a CR 616.1 replacement choice (such as *Library of Leng*), or `(gAfter, some gained)`
once every discard destination has resolved. -/
partial def runAsEntersDiscardsCore (g : Game) (discP : PlayerId)
    (pending : Option (ObjectId × Nat × PlayerId × String))
    (remaining : Array ObjectId) (keywordPool gained0 : Array CounterKind)
    (cause : EventCause) (resumeStep : WorkStep) : Game × Option (Array CounterKind) := Id.run do
  let mut g := g
  let mut gained := gained0
  if let some (prevId, evStart, owner, msg) := pending then
    if let some kws := g.discardedCardKnownKeywords prevId evStart then
      gained := mergeDiscardKeywordCounters kws keywordPool gained
    if (g.followMovedToZone? prevId (· == .graveyard owner)).isSome then
      g := g.logMsg msg
  for i in [0:remaining.size] do
    let some cid := remaining[i]? | continue
    match g.findObject? cid with
    | none => pure ()
    | some cObj =>
      if g.stillInGame discP && cObj.zone == .hand discP && isDiscardableCard cObj then
        let evStart := g.events.size
        let owner := cObj.owner
        let msg := s!"{g.playerName discP} discards {g.name cObj}"
        g := (g.move cid (.graveyard owner) none (verb := some .discard)
          (actor := some discP) (cause := some cause)).1
        if g.sbaPaused then
          let rem := remaining.extract (i + 1) remaining.size
          let nextStep : WorkStep :=
            .finishAsEntersDiscards discP (some (cid, evStart, owner, msg)) rem keywordPool gained cause resumeStep
          return (g.chainWork nextStep, none)
        if let some kws := g.discardedCardKnownKeywords cid evStart then
          gained := mergeDiscardKeywordCounters kws keywordPool gained
        if (g.followMovedToZone? cid (· == .graveyard owner)).isSome then
          g := g.logMsg msg
  return (g, some gained)

/-- Emit the return log for a CR 610.3 `linkedExile` object once its zone change
has actually placed it in `dest`. -/
private partial def logLinkedExileReturn (g : Game) (fromId : ObjectId) (dest : Zone) : Game :=
  match g.followMovedToZone? fromId (· == dest) with
  | none => g
  | some moved =>
    match dest with
    | .hand p =>
      g.logMsg s!"{g.name moved} returns to {g.playerName p}'s hand"
    | .graveyard p =>
      g.logMsg s!"{g.name moved} returns to {g.playerName p}'s graveyard"
    | .battlefield =>
      match moved.attachedTo with
      | some hid =>
        let hostName := (g.findObject? hid).map g.name |>.getD (toString hid)
        g.logMsg s!"{g.name moved} returns attached to {hostName} (does not target)"
      | none =>
        g.logMsg s!"{g.name moved} returns to the battlefield"
    | _ => g

/-- Execute a batch of CR 610.3 linked-exile returns inside an open post-departure
batch, checking returning Auras against `preBattlefield` (CR 303.4f) and pausing
via `WorkStep.finishLinkedExileMove` if a return opens a choice. -/
partial def runLinkedExileBatch (g : Game) (ids : Array ObjectId)
    (preBattlefield : Option (Array GameObject) := none)
    (pendingLog : Option (ObjectId × Zone) := none)
    (enteredFromIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (cause : Option EventCause := none) : Game :=
  let quiet := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  if ids.isEmpty && pendingLog.isNone && enteredFromIds.isEmpty then g
  else if !quiet && (match g.pending with | .chooseReplacement .. | .chooseLegend .. => true | _ => false) then
    g.chainWork (.finishLinkedExileMove ids preBattlefield pendingLog enteredFromIds cause)
  else Id.run do
    let preBf := preBattlefield.getD g.battlefield
    let mut g := g
    let mut entered := enteredFromIds
    if let some (fromId, dest) := pendingLog then
      g := logLinkedExileReturn g fromId dest
    for i in [0:ids.size] do
      let some exId := ids[i]? | continue
      match g.findObject? exId with
      | some o =>
        if o.zone == .exile then
          let name := g.name o
          let linkCause := cause.orElse fun _ => g.lastMoveCauseOf? o.id
          let (g', movedDest?) : Game × Option Zone :=
            match o.returnToZone with
            | some (.hand _) =>
              let destOwner := o.owner
              if !g.stillInGame destOwner then
                (g.logMsg s!"{name} remains in its current zone (CR 800.4a)", none)
              else
                let (g', _) := g.move o.id (.hand destOwner) none (cause := linkCause)
                let movedDest? :=
                  if (g'.followMovedToZone? o.id (· == .hand destOwner)).isSome ||
                      (match g'.pending with | .chooseReplacement .. => true | _ => false) then
                    some (.hand destOwner)
                  else none
                (g', movedDest?)
            | some (.graveyard _) =>
              let destOwner := o.owner
              if !g.stillInGame destOwner then
                (g.logMsg s!"{name} remains in its current zone (CR 800.4a)", none)
              else
                let (g', _) := g.move o.id (.graveyard destOwner) none (cause := linkCause)
                let movedDest? :=
                  if (g'.followMovedToZone? o.id (· == .graveyard destOwner)).isSome ||
                      (match g'.pending with | .chooseReplacement .. => true | _ => false) then
                    some (.graveyard destOwner)
                  else none
                (g', movedDest?)
            | _ =>
              if !g.stillInGame o.owner then
                (g.logMsg s!"{name} remains in its current zone (CR 800.4b)", none)
              else
                let (g', _) :=
                  g.move o.id .battlefield (some o.owner) (preBattlefield := some preBf)
                    (cause := linkCause)
                let movedDest? :=
                  if (g'.followMovedToZone? o.id (· == .battlefield)).isSome ||
                      (match g'.pending with | .chooseReplacement .. => true | _ => false) then
                    some .battlefield
                  else none
                (g', movedDest?)
          g := g'
          if movedDest? == some .battlefield then
            entered := entered.push o.id
          if !quiet && (match g.pending with | .chooseReplacement .. | .chooseLegend .. => true | _ => false) then
            let rem := ids.extract (i + 1) ids.size
            let logItem := movedDest?.map (fun d => (o.id, d))
            g := g.chainWork (.finishLinkedExileMove rem (some preBf) logItem entered cause)
            return g
          if let some dest := movedDest? then
            g := logLinkedExileReturn g o.id dest
      | none => pure ()
    for k in [0:entered.size] do
      let some fromId := entered[k]? | continue
      if let some enteredObj := g.followMovedToZone? fromId (· == .battlefield) then
        g := g.afterPermanentEntersInBatch enteredObj
        if !quiet && (match g.pending with | .chooseReplacement .. | .chooseLegend .. => true | _ => false) then
          let remEntered := entered.extract (k + 1) entered.size
          if !remEntered.isEmpty then
            g := g.chainWork (.finishLinkedExileMove #[] (some preBf) none remEntered cause)
          return g
    return g

/-- Flush any CR 610.3 `linkedExile` returns queued while an enclosing departure
batch was open once the outermost batch has closed. -/
partial def flushQueuedLinkedExile (g : Game) (suppressInteractive : Bool := false) : Game :=
  if g.currentBatch.isSome || g.queuedLinkedExile.isEmpty then g
  else
    let ids := g.queuedLinkedExile
    let g := g.change .clearQueuedLinkedExile
    g.returnLinkedExileMoves ids (suppressInteractive := suppressInteractive)

/-- Return CR 610.3 linked-exile cards in a separate post-departure batch once
any enclosing departure batch closes (CR 610.3 / 603.10), pausing via
`WorkStep.finishLinkedExileMove` if a choice is currently open. -/
partial def returnLinkedExileMoves (g : Game) (ids : Array ObjectId)
    (suppressInteractive : Bool := false) : Game :=
  let quiet := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  if ids.isEmpty then g
  else if g.currentBatch.isSome then
    g.change (.queueLinkedExile ids)
  else if !quiet && (match g.pending with | .chooseReplacement .. | .chooseLegend .. => true | _ => false) then
    g.chainWork (.finishLinkedExileMove ids none)
  else
    let g :=
      g.withBatchCore none
        (fun g => g.runLinkedExileBatch ids none (suppressInteractive := suppressInteractive))
        (suppressInteractive := suppressInteractive)
    g.flushQueuedLinkedExile (suppressInteractive := suppressInteractive)

/-- Exile each `(oid, logLine, prevCtrl)` in `remaining` sequentially (CR 800.4a /
800.4c), pausing and chaining `.endControlExileLoop` if a CR 616.1 replacement
choice opens and emitting `logLine` only once the permanent has arrived in
`.exile` (CR 614.6). -/
partial def runEndControlExileLoop (g : Game)
    (remaining : Array (ObjectId × String × Option PlayerId))
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × String) := none)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game :=
  let quiet :=
    suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  if remaining.isEmpty && pendingLog.isNone then g
  else if !quiet && g.sbaPaused then
    g.chainWork
      (.endControlExileLoop remaining cause pendingLog extraSkipIds)
  else
    (g.withFreshTaskScope fun g =>
      let runLoop (g : Game) : Game := Id.run do
        let mut g := g
        if let some (fromId, logLine) := pendingLog then
          if (g.followMovedToZone? fromId (· == .exile)).isSome then
            g := g.logMsg logLine
        for i in [0:remaining.size] do
          let some (oid, logLine, prevCtrl) := remaining[i]? | continue
          if let some cur := g.findObject? oid then
            if cur.isBattlefieldObject || cur.zone == .stack || cur.zone == .command then
              let remExileIds := (remaining.extract i remaining.size).map (·.1)
              let skipIds := g.coDepartingIds (remExileIds ++ extraSkipIds)
              let (g', _) := g.move oid .exile none (cause := cause)
                (lkiController? := prevCtrl) (skipUnattachIds := skipIds)
                (suppressInteractive := suppressInteractive)
              g := g'
              let nowQuiet :=
                suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
              if !nowQuiet && g.sbaPaused then
                let rem := remaining.extract (i + 1) remaining.size
                g := g.chainWork
                  (.endControlExileLoop rem cause (some (oid, logLine)) skipIds)
                return g
              if (g.followMovedToZone? oid (· == .exile)).isSome then
                g := g.logMsg logLine
        return g
      let g :=
        if remaining.size > 1 && g.currentBatch.isNone then
          (g.withBatchCore (cause.orElse (fun _ => some (.gameRule .playerLeftGame)))
            runLoop (suppressInteractive := suppressInteractive)).flushQueuedLinkedExile
            (suppressInteractive := suppressInteractive)
        else
          runLoop g
      (g, ())).1

end

/-- Concrete `MovementHooks` tying `Expiry.Core` and `Attachments` back to
`Movement.runEndControlExileLoop` and `Movement.flushQueuedLinkedExile` without
`@[extern]` / `@[export]` forward hooks. -/
def movementHooks : MovementHooks := {
  runEndControlExileLoop := fun g rem cause pendingLog extraSkipIds suppressInteractive =>
    g.runEndControlExileLoop rem cause pendingLog extraSkipIds suppressInteractive
  flushQueuedLinkedExile := fun g suppressInteractive =>
    g.flushQueuedLinkedExile suppressInteractive
}

/-- An object ceases to exist (CR 111.7 / 704.5d / 704.5e). -/
def ceaseToExist (g : Game) (id : ObjectId) (cause : Option EventCause := none)
    (reconcileControl : Bool := true) (suppressReturnLog : Bool := false)
    (preState? : Option Game := none)
    (skipLogIds : Array ObjectId := #[])
    (suppressEmblemLog : Bool := false)
    (coLeavingIds : Array ObjectId := #[]) : Game :=
  g.ceaseToExistWith movementHooks id cause reconcileControl suppressReturnLog
    preState? skipLogIds suppressEmblemLog coLeavingIds

/-- The exiled copy of `srcId`'s prepare spell ceases to exist. -/
def removePreparedCopy (g : Game) (srcId : ObjectId)
    (cause : Option EventCause := some (.stateBased .copyOutsideStackOrBf)) : Game :=
  g.removePreparedCopyWith movementHooks srcId cause

/-- `o` becomes prepared: its controller creates a copy of its prepare spell
in exile and may cast that copy while `o` stays prepared (ruling 742). A
creature without a prepare spell can't become prepared (ruling 747), and a
prepared creature can't become prepared again (ruling 743). Only the printed
prepare spell is copied, so copy exceptions on `o` don't apply (ruling 741). -/
def becomePrepared (g : Game) (o : GameObject) (cause : Option EventCause := none) : Game :=
  let oName := g.name o
  match (g.baseCard o).prepareFace with
  | none => g.logMsg s!"{oName} has no prepare spell and can't become prepared"
  | some face =>
    if o.status.prepared then g.logMsg s!"{oName} is already prepared"
    else
      let p := (g.controllerOf o).getD o.owner
      let srcFallback := (g.currentResolvingContext?.bind Prod.fst).orElse (fun _ => some o.id)
      let batchCause :=
        g.resolveOptionalCause cause (fallbackSrc := srcFallback) (fallbackCtrl := some p)
          (defaultCause := .gameRule .spellCast)
      let hadOpenBatch := g.currentBatch.isSome
      let g := g.withBatchCore (some batchCause) fun g =>
        let g := g.createPreparedCopy o face (cause := cause)
        let prepCause :=
          g.resolveOptionalCause cause (fallbackSrc := srcFallback) (fallbackCtrl := some p)
            (defaultCause := .gameRule .spellCast)
        g.record (GameEvent.designation g.turnNumber (g.snapshot o) .prepared true (cause := prepCause))
      let g := if !hadOpenBatch then g.flushQueuedLinkedExile else g
      g.logMsg s!"{oName} becomes prepared. A copy of {face.name} is exiled"

/-- `o` stops being prepared and the copy of its prepare spell in exile
ceases to exist. Nothing happens if it isn't prepared (ruling 737). -/
def unprepare (g : Game) (o : GameObject) (cause : Option EventCause := none) : Game :=
  if !o.status.prepared then g
  else
    let oName := g.name o
    let srcFallback := (g.currentResolvingContext?.bind Prod.fst).orElse (fun _ => some o.id)
    let resolvedCause :=
      g.resolveOptionalCause cause (fallbackSrc := srcFallback) (fallbackCtrl := g.controllerOf o)
        (defaultCause := .gameRule .spellCast)
    let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .prepared false (cause := resolvedCause))
    (g.removePreparedCopy o.id).logMsg s!"{oName} is no longer prepared"

/-- Hook-free wrapper around `reconcileControlWithSnapshotWith`. -/
def reconcileControlWithSnapshot (preCtrls : Array PreControlEntry) (post : Game)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (combatCause? : Option EventCause := none)
    (preState? : Option Game := none) : Game :=
  reconcileControlWithSnapshotWith preCtrls post movementHooks
    cause includePhasedOut extraSkipIds suppressInteractive combatCause? preState?

/-- Hook-free wrapper around `reconcileControlAfterTransitionWith`. -/
def reconcileControlAfterTransition (pre post : Game)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game :=
  reconcileControlAfterTransitionWith pre post movementHooks
    cause includePhasedOut extraSkipIds suppressInteractive

/-- Hook-free wrapper around `expireEffectByIdWith`. -/
def expireEffectById (g : Game) (eid : EffectId)
    (cause : Option EventCause := none) (reconcileControl : Bool := true)
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[]) : Game :=
  g.expireEffectByIdWith movementHooks eid cause reconcileControl
    preState? suppressEmblemLog suppressReturnLog skipLogIds

/-- Hook-free wrapper around `restoreCopiesWhereWith`. -/
def restoreCopiesWhere (g : Game)
    (sel : Game → EffectId → Option GameObject → EffectDuration → Bool)
    (cause : Option EventCause := none)
    (reconcileControl : Bool := true)
    (suppressLog : Bool := false)
    (skipLogIds : Array ObjectId := #[])
    (preState? : Option Game := none) : Game :=
  g.restoreCopiesWhereWith movementHooks sel cause reconcileControl
    suppressLog skipLogIds preState?

/-- Hook-free wrapper around `createEffectWith`. -/
def createEffect (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause := none) (reconcileControl : Bool := true) : Game :=
  g.createEffectWith movementHooks eff cause reconcileControl

/-- Hook-free wrapper around `expireMatchingWith`. -/
def expireMatching (g : Game) (pred : ContinuousEffect → Bool)
    (cause : Option EventCause := none) (reconcileControl : Bool := true)
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[]) : Game :=
  g.expireMatchingWith movementHooks pred cause reconcileControl
    preState? suppressEmblemLog suppressReturnLog skipLogIds

/-- Hook-free wrapper around `expireAllWith`. -/
def expireAll (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  g.expireAllWith movementHooks eff cause

/-- Hook-free wrapper around `syncImpendingNotACreatureWith`. -/
def syncImpendingNotACreature (g : Game) (id : ObjectId)
    (cause : Option EventCause := none) : Game :=
  g.syncImpendingNotACreatureWith movementHooks id cause

/-- Hook-free wrapper around `changeObjectWith`. -/
def changeObject (g : Game) (id : ObjectId) (c : ObjectChange) : Game :=
  g.changeObjectWith movementHooks id c

/-- Hook-free wrapper around `expireEffectSetWith`. -/
def expireEffectSet (g : Game)
    (pred : Game → EffectId → ContinuousEffect → Bool)
    (opts : ExpireEffectSetOpts := {}) : Game :=
  g.expireEffectSetWith movementHooks pred opts

/-- Hook-free wrapper around `expireLeavingObjectEffectsWithLogsWith`. -/
def expireLeavingObjectEffectsWithLogs (g : Game) (old : GameObject)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[])
    (coLeavingIds : Array ObjectId := #[])
    (includeWhileSource : Bool := false) : Game :=
  g.expireLeavingObjectEffectsWithLogsWith movementHooks old cause
    preState? suppressEmblemLog suppressReturnLog skipLogIds coLeavingIds includeWhileSource

/-- Run `f` inside an event batch (`Core.withBatchCoreReturn`), then flush any
CR 610.3 `linkedExile` returns queued while the batch was open once the
outermost batch closes. -/
def withBatchReturn {α : Type} (g : Game) (cause : Option EventCause := none)
    (f : Game → Game × α) : Game × α :=
  let (g', res) := g.withBatchCoreReturn cause f
  (if g'.currentBatch.isSome || g'.queuedLinkedExile.isEmpty then g' else g'.flushQueuedLinkedExile, res)

/-- Run `f` inside an event batch and flush deferred CR 610.3 `linkedExile` returns. -/
def withBatch (g : Game) (cause : Option EventCause := none) (f : Game → Game) : Game :=
  (g.withBatchReturn cause (fun g => (f g, ()))).1

/-- Monadic `Except` variant of `withBatchReturn`. -/
def withBatchExcept {ε α : Type} (g : Game) (cause : Option EventCause := none)
    (f : Game → Except ε (Game × α)) : Except ε (Game × α) :=
  let (g', res) :=
    g.withBatchReturn cause fun g0 =>
      match f g0 with
      | .ok (g1, a) => (g1, Except.ok a)
      | .error err => (({} : Game), Except.error err)
  res.map (fun a => (g', a))

/-- Monadic `Except` variant of `withBatch`. -/
def withBatchM {ε : Type} (g : Game) (cause : Option EventCause := none)
    (f : Game → Except ε Game) : Except ε Game :=
  (g.withBatchExcept cause fun g0 => do return (← f g0, ())).map Prod.fst

/-- Close a paused batch (`Core.finishOpenBatch`) and flush any CR 610.3
`linkedExile` returns once the outermost batch closes. -/
def finishOpenBatchAndLinkedExile (g : Game) (batchId : BatchId) (startIdx : Nat) : Game :=
  (g.finishOpenBatch batchId startIdx).flushQueuedLinkedExile

/-- Emit the post-move log for `moveToOwnerGraveyard` once `fromId` finishes its
CR 616.1 replacement loop, suppressing false graveyard logs when redirected to
`.exile` or `.library` (CR 614.6). A sacrifice (`verb == some .sacrifice`) logs
only on arrival in `owner`'s graveyard (CR 614.6 / 701.21a). -/
def finishMoveToOwnerGraveyardLog (g : Game) (fromId : ObjectId) (fromZone : Zone)
    (owner : PlayerId) (cardName reason : String) (verb : Option ZoneVerb) : Game :=
  match g.followMovedToZone? fromId (fun _ => true) with
  | none => g
  | some arrived =>
    if arrived.zone == .graveyard owner then
      g.logMsg reason
    else if verb == some .sacrifice then g
    else
      let isFalseGraveyardLog :=
        (reason.splitOn "goes to the graveyard").length > 1 ||
          (reason.splitOn "into its owner's graveyard").length > 1 ||
          (reason.splitOn "into their graveyard").length > 1
      if isFalseGraveyardLog then
        if arrived.zone == .exile && fromZone == .stack then
          g.logMsg s!"{cardName} is exiled"
        else g
      else
        g.logMsg reason

/-- Move `o` to its owner's graveyard and log `reason` after replacement choices
resolve, suppressing false graveyard logs when redirected (CR 614.1 / 614.6). -/
def moveToOwnerGraveyard (g : Game) (o : GameObject) (reason : String)
    (verb : Option ZoneVerb := none) (actor : Option PlayerId := none)
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none) : Game :=
  let fromId := o.id
  let fromZone := o.zone
  let owner := o.owner
  let cardName := g.name o
  let (g, _) := g.move fromId (.graveyard owner) none (verb := verb) (actor := actor)
    (preBattlefield := preBattlefield) (cause := cause)
  if g.sbaPaused then
    g.chainWork
      (.finishPostStep (.finishMoveToOwnerGraveyardLog fromId fromZone owner cardName reason verb))
  else
    g.finishMoveToOwnerGraveyardLog fromId fromZone owner cardName reason verb

/-- Move several objects to their owners' graveyards as one event.
Sources that also leave do not see “creature cards put into your
graveyard” (Robot Domination; MSH 138). -/
def moveSimultaneousToGraveyard (g : Game) (ids : Array ObjectId)
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none) : Game :=
  g.withBatch cause fun g => Id.run do
    let preBf := preBattlefield.getD g.battlefield
    let batchCause := cause.orElse (fun _ => g.currentBatch.bind (·.2))
    let mut g := g
    for i in [0:ids.size] do
      let some id := ids[i]? | continue
      if let some o := g.findObject? id then
        g := g.moveToOwnerGraveyard o s!"{g.name o} is put into its owner's graveyard"
          (preBattlefield := some preBf) (cause := batchCause)
        if g.sbaPaused then
          let rem := ids.extract (i + 1) ids.size
          if !rem.isEmpty then
            g := g.chainWork
              (.moveSimultaneousToGraveyard rem (some preBf) batchCause)
          return g
    return g

/-- Put `id` onto the battlefield under `controller`, setting tap, sickness,
optional attachment, and as-enters counters and status inside the atomic zone
change (CR 611.3 / 614.1c / 614.12). -/
def putOntoBattlefield (g : Game) (id : ObjectId) (controller : PlayerId)
    (tapped := false) (summoningSick := true)
    (attachedTo : Option ObjectId := none) (applyHope := true)
    (attacking := false)
    (attackingTarget : Option AttackTarget := none)
    (returnedAsArtifact := false) (onlyFoodArtifact := false)
    (nightBack := false)
    (extraEntersWith : CounterBag := #[])
    (enterMods : Array EnterMod := #[])
    (preBattlefield : Option (Array GameObject) := none)
    (verb : Option ZoneVerb := none) (actor : Option PlayerId := none)
    (cause : Option EventCause := none)
    (attachedToPlayer : Option PlayerId := none)
    (coEnteringIds : Array ObjectId := #[])
    (overridePrinted : Option CardDef := none)
    (meldCards? : Option (CardDef × CardDef) := none) : Game × ObjectId :=
  if !g.stillInGame controller then
    match g.findObject? id with
    | some o => (g.logMsg s!"{g.name o} remains in its current zone (CR 800.4b)", id)
    | none => (g, id)
  else
    g.move id .battlefield (some controller)
      (tapped := tapped) (summoningSick := summoningSick)
      (attachedTo := attachedTo) (applyHope := applyHope)
      (attacking := attacking)
      (attackingTarget := attackingTarget)
      (returnedAsArtifact := returnedAsArtifact) (onlyFoodArtifact := onlyFoodArtifact)
      (nightBack := nightBack)
      (extraEntersWith := extraEntersWith)
      (enterMods := enterMods)
      (preBattlefield := preBattlefield)
      (verb := verb) (actor := actor) (cause := cause)
      (attachedToPlayer := attachedToPlayer)
      (coEnteringIds := coEnteringIds)
      (overridePrinted := overridePrinted)
      (meldCards? := meldCards?)

/-- Complete the post-move permission and log step of `counterStackSpell` once
any CR 616.1 replacement choice on the stack-leave move has resolved. -/
def finishCounterStackSpell (g : Game) (spellId : ObjectId) (grantFreeCast : Bool)
    (ctrl : Option PlayerId) (cause : EventCause) (name : String) : Game :=
  let arrived? := g.followMovedToZone? spellId (· != .stack)
  let inExile := arrived?.any (·.zone == .exile)
  let g :=
    match ctrl, arrived? with
    | some c, some arrived =>
      if inExile && grantFreeCast then
        g.createEffect (.playPermission arrived.id {
          player := c
          whileExiled := true
          withoutManaCost := true }) (cause := some cause)
      else g
    | _, _ => g
  let destNote := if inExile then "exiled" else "countered"
  g.logMsg s!"{name} is {destNote}"

/-- True when activated or triggered ability `o` on the stack can't be countered
(CR 101.2 / 701.6a, e.g. Spider-Punk). -/
def isAbilityUncounterable (g : Game) (o : GameObject) : Bool :=
  let staticUncounterable (src : GameObject) : Bool :=
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .play (.spellCantBeCountered pred? true) =>
            match pred? with
            | none => true
            | some pred => g.evalStaticPredFull src srcCtrl o pred
          | _ => false
  g.battlefield.any staticUncounterable ||
  (g.zoneObjects .command).any staticUncounterable

/-- True when spell `o` on the stack can't be countered due to its own static
ability, cast-time uncounterability, or an active player rule such as
`PlayerRule.spellsCantBeCountered` (CR 101.2 / 701.6a). -/
def isSpellUncounterable (g : Game) (o : GameObject) : Bool :=
  let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
  let staticUncounterable (src : GameObject) : Bool :=
    let srcCtrl := (g.controllerOf src).getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .play (.spellCantBeCountered (some pred) _) =>
            g.evalStaticPredFull src srcCtrl o pred
          | _ => false
  (g.staticAbilities o).any (fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (EvalExpr.evalCondition g env) &&
        match r with | .play (.spellCantBeCountered none _) => true | _ => false) ||
  g.uncounterableThisCast o ||
  g.battlefield.any staticUncounterable ||
  (g.zoneObjects .command).any staticUncounterable ||
  g.activeEffects.any (fun (_, eff) =>
    match eff with
    | .playerRule q (.spellsCantBeCountered pred) d =>
      g.durationActive d &&
        EvalExpr.evalObjectPred g { controller := q } (.live o) pred
    | _ => false)

/-- Counter a spell on the stack (CR 701.6). `exileInstead` exiles any countered
spell instead of putting it into its owner's graveyard (CR 701.6a / No More Lies,
Syncopate, Force of Negation, Dissipate, Kheru Spellsnatcher), `exilePermanent`
exiles only a permanent spell (Thranduil's Decree), and `grantFreeCast` grants a
free cast while exiled when this effect exiled the spell. -/
def counterStackSpell (g : Game) (spellId : ObjectId) (exilePermanent := false)
    (grantFreeCast := false) (controller : Option PlayerId := none)
    (toHandInstead := false) (exileInstead := false) : Game :=
  let ctrl := controller.orElse (fun _ => g.currentResolvingContext?.bind Prod.snd)
  if g.sbaPaused then
    g.chainWork
      (.counterStackSpell spellId exilePermanent grantFreeCast ctrl none false "" toHandInstead exileInstead)
  else
  match g.findObject? spellId with
  | none => g.logMsg "The spell is no longer on the stack"
  | some o =>
    if o.zone != .stack then
      g.logMsg s!"{g.name o} is no longer on the stack"
    else if o.abilityEffect.isSome || o.triggeredAbility.isSome then
      if g.isAbilityUncounterable o then
        g.logMsg s!"{g.name o} can't be countered"
      else
        let name := g.name o
        let cause : Option EventCause :=
          some (match ctrl with
            | some c => g.resolvingOrRuleCause c
            | none => .gameRule .spellCast)
        let g := g.ceaseToExist o.id (cause := cause)
        g.logMsg s!"{name} is countered"
    else if g.isSpellUncounterable o then
      g.logMsg s!"{g.name o} can't be countered"
    else
      let dest :=
        if toHandInstead then Zone.hand o.owner
        else if exileInstead || (exilePermanent && g.isPermanentCard o) then Zone.exile
        else Zone.graveyard o.owner
      let effectiveGrantFreeCast := grantFreeCast && dest == .exile
      let name := g.name o
      let (g, cause) : Game × EventCause :=
        match g.currentResolvingContext? with
        | some _ => g.allocDelayedCause ctrl
        | none => (g, .gameRule .spellCast)
      let (g, _) := g.move spellId dest none
        (verb := some .counter) (actor := ctrl) (cause := some cause)
      if g.sbaPaused then
        g.chainWork
          (.counterStackSpell spellId exilePermanent effectiveGrantFreeCast ctrl (some cause) true name toHandInstead exileInstead)
      else
        g.finishCounterStackSpell spellId effectiveGrantFreeCast ctrl cause name

/-- Sacrifice `o` to its owner's graveyard (CR 701.21a / 101.2). Ignored if
`actor` can't sacrifice `o` (e.g. Quark, Humble Proprietor, TRK ruling 1236). -/
def sacrificeToGraveyard (g : Game) (o : GameObject) (reason : String)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none) : Game :=
  let actor := (g.controllerOf o).getD o.owner
  let causeCtrl? : Option PlayerId :=
    match cause.map EventCause.unreplaced with
    | some (.oneShotEffect _ _ ctrl?) => ctrl?
    | _ => none
  if g.cantSacrificeObject actor o (causeCtrl? := causeCtrl?) then
    g.logMsg s!"{g.playerName actor} can't sacrifice {g.name o}"
  else
    g.moveToOwnerGraveyard o reason (verb := some .sacrifice) (actor := some actor)
      (preBattlefield := preBattlefield) (cause := cause)

/-- First player in `players` who satisfies `pred`, plus those after them. -/
def nextActorWhere (_g : Game) (players : Array PlayerId) (pred : PlayerId → Bool) :
    Option (PlayerId × Array PlayerId) :=
  Id.run do
    for i in [0:players.size] do
      let some p := players[i]? | continue
      if pred p then
        return some (p, players.extract (i + 1) players.size)
    return none

/-- First player in `players` who has a card in hand, plus those after them. -/
def nextActorWithHandCard (g : Game) (players : Array PlayerId) :
    Option (PlayerId × Array PlayerId) :=
  g.nextActorWhere players (fun p =>
    g.stillInGame p && !(g.discardableHandIds p).isEmpty)

/-- Log `msg` for each player in `ps`. -/
def logForPlayers (g : Game) (ps : Array PlayerId) (msg : PlayerId → String) : Game :=
  ps.foldl (fun g p => g.logMsg (msg p)) g

/-- Display name for an `EnteringAttackItem` in choice logs. -/
def enteringAttackItemName (g : Game) : EnteringAttackItem → String
  | .token _ printed _ _ => printed.name
  | .card _ _ _ _ _ _ _ _ _ _ (some ov) _ => ov.name
  | .card cardId .. =>
    match g.findObject? cardId with
    | some o => g.name o
    | none => "the creature"

/-- Advance `remaining` past any items whose attack target is already fixed
(`options.size <= 1`), appending `(item, item.options[0]?)` to `chosen`. -/
def advanceFixedEnteringAttackItems
    (remaining : Array EnteringAttackItem)
    (chosen : Array (EnteringAttackItem × Option AttackTarget)) :
    Array EnteringAttackItem × Array (EnteringAttackItem × Option AttackTarget) := Id.run do
  let mut idx := 0
  let mut acc := chosen
  while true do
    let some item := remaining[idx]? | break
    if item.options.size > 1 then break
    acc := acc.push (item, item.options[0]?)
    idx := idx + 1
  return (remaining.extract idx remaining.size, acc)

/-- Emit the deferred post-arrival log (and optional linked-exile/count update)
for one item in `runMoveBatch`. Returns `(updatedGame, didArrive)`. -/
private def finishMoveBatchItem (g : Game) (kind : MoveBatchKind)
    (fromId : ObjectId) (p : PlayerId) (name : String) : Game × Bool :=
  match kind with
  | .toOwnerGraveyard | .exile | .exileFromGraveyard _ | .toLibrary _ => (g, false)
  | .searchedToOwnerGraveyard =>
    if (g.followMovedToZone? fromId (· == .graveyard p)).isSome then
      (g.logMsg s!"{name} is put into {g.playerName p}'s graveyard", true)
    else (g, false)
  | .exileLinked actor source =>
    match g.followMovedToZone? fromId (· == .exile) with
    | some moved =>
      let g :=
        match source with
        | some sid => g.changeObject sid (.pushLeaveTriggerExile moved.id)
        | none => g
      (g.logMsg s!"{g.playerName actor} exiles {if name.isEmpty then g.name moved else name}", true)
    | none => (g, false)
  | .returnPermanentToOwnerHand =>
    if (g.followMovedToZone? fromId (· == .hand p)).isSome then
      (g.logMsg s!"{name} is returned to {g.playerName p}'s hand", true)
    else (g, false)
  | .searchedToHand actor =>
    if (g.followMovedToZone? fromId (· == .hand p)).isSome then
      let msg :=
        if p == actor then s!"{g.playerName actor} reveals {name} and puts it into their hand"
        else s!"{g.playerName actor} reveals {name} and puts it into {g.playerName p}'s hand"
      (g.logMsg msg, true)
    else (g, false)
  | .chosenToOwnerHand actor =>
    if (g.followMovedToZone? fromId (· == .hand p)).isSome then
      let msg :=
        if p == actor then s!"{g.playerName actor} puts {name} into their hand"
        else s!"{g.playerName actor} puts {name} into {g.playerName p}'s hand"
      (g.logMsg msg, true)
    else (g, false)
  | .publicToHand actor _ playerPutsStyle _ =>
    if (g.followMovedToZone? fromId (· == .hand p)).isSome then
      let msg :=
        if playerPutsStyle then
          if p == actor then s!"{g.playerName actor} puts {name} into their hand"
          else s!"{g.playerName actor} puts {name} into {g.playerName p}'s hand"
        else s!"{name} is put into {g.playerName p}'s hand"
      (g.logMsg msg, true)
    else (g, false)
  | .discard _ logEach =>
    if logEach && (g.followMovedToZone? fromId (· == .graveyard p)).isSome then
      (g.logMsg name, true)
    else (g, false)

/-- Generic pause-safe multi-object zone-move batch runner backing `WorkStep.moveBatch`.
Handles pre-move guards, CR 616.1 / 704.5j pause deferral, post-arrival logging
(CR 614.6), linked-exile tracking, and count-based follow-ups in one loop. -/
def runMoveBatch (g : Game) (ids : Array ObjectId) (kind : MoveBatchKind)
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × PlayerId × String) := none) : Game := Id.run do
  if g.sbaPaused then
    return g.chainWork (.moveBatch ids kind cause pendingLog)
  let mut g := g
  let mut curKind := kind
  if let some (fromId, p, name) := pendingLog then
    g := (finishMoveBatchItem g curKind fromId p name).1
  match curKind with
  | .discard pairs logEach =>
    for i in [0:pairs.size] do
      let some (p, id) := pairs[i]? | continue
      match g.findObject? id with
      | none => pure ()
      | some o =>
        if g.stillInGame p && o.zone == .hand p && isDiscardableCard o then
          let msg := s!"{g.playerName p} discards {g.name o}"
          let owner := o.owner
          g := (g.move id (.graveyard owner) none (verb := some .discard)
            (actor := some p) (cause := cause)).1
          if g.sbaPaused then
            let rem := pairs.extract (i + 1) pairs.size
            let pend := if logEach then some (id, owner, msg) else none
            if pend.isSome || !rem.isEmpty then
              g := g.chainWork (.moveBatch #[] (.discard rem logEach) cause pend)
            return g
          if logEach && (g.followMovedToZone? id (· == .graveyard owner)).isSome then
            g := g.logMsg msg
    return g
  | _ =>
    if let .publicToHand actor _ _ _ := curKind then
      if !g.stillInGame actor then return g
    let mut left : Nat :=
      match curKind with
      | .publicToHand _ m _ _ => m
      | _ => 0
    for i in [0:ids.size] do
      let some id := ids[i]? | continue
      let rem := ids.extract (i + 1) ids.size
      match curKind with
      | .exileFromGraveyard p =>
        if (g.findPlayer? p).any (·.graveyard.contains id) then
          g := (g.move id .exile none (actor := some p) (cause := cause)).1
          if g.sbaPaused then
            if !rem.isEmpty then
              g := g.chainWork (.moveBatch rem curKind cause none)
            return g
      | _ =>
        match g.findObject? id with
        | none => pure ()
        | some o =>
          match curKind with
          | .toOwnerGraveyard =>
            g := (g.move id (.graveyard o.owner) none (cause := cause)).1
            if g.sbaPaused then
              if !rem.isEmpty then
                g := g.chainWork (.moveBatch rem curKind cause none)
              return g
          | .toLibrary _ =>
            let destOwner := o.owner
            if o.zone != .library destOwner then
              g := (g.move id (.library destOwner) none (cause := cause)).1
              if g.sbaPaused then
                if !rem.isEmpty then
                  g := g.chainWork (.moveBatch rem curKind cause none)
                return g
          | .searchedToOwnerGraveyard =>
            let name := g.name o
            let owner := o.owner
            g := (g.move id (.graveyard owner) none (cause := cause)).1
            if g.sbaPaused then
              return g.chainWork (.moveBatch rem curKind cause (some (id, owner, name)))
            g := (finishMoveBatchItem g curKind id owner name).1
          | .exile =>
            g := (g.move id .exile none (cause := cause)).1
            if g.sbaPaused then
              if !rem.isEmpty then
                g := g.chainWork (.moveBatch rem curKind cause none)
              return g
          | .exileLinked p source =>
            let name := g.name o
            let (g1, linkCause) : Game × EventCause :=
              match cause with
              | some c => (g, c)
              | none =>
                match g.currentResolvingContext? with
                | some _ => g.allocDelayedCause (some p) source
                | none => (g, .gameRule .spellCast)
            g := (g1.move id .exile none (cause := some linkCause)).1
            if g.sbaPaused then
              return g.chainWork (.moveBatch rem curKind (some linkCause) (some (id, p, "")))
            g := (finishMoveBatchItem g curKind id p name).1
          | .returnPermanentToOwnerHand =>
            if o.isOnBattlefield then
              let name := g.name o
              let owner := o.owner
              g := (g.move id (.hand owner) none (verb := some .returnToHand) (cause := cause)).1
              if g.sbaPaused then
                return g.chainWork (.moveBatch rem curKind cause (some (id, owner, name)))
              g := (finishMoveBatchItem g curKind id owner name).1
          | .searchedToHand p =>
            let name := g.name o
            let destOwner := o.owner
            let revCause := some (cause.getD (g.resolvingOrRuleCause p))
            g := g.record (GameEvent.revealed g.turnNumber p #[id] (cause := revCause))
            g := (g.move id (.hand destOwner) none (cause := cause)).1
            if g.sbaPaused then
              return g.chainWork (.moveBatch rem curKind cause (some (id, destOwner, name)))
            g := (finishMoveBatchItem g curKind id destOwner name).1
          | .chosenToOwnerHand _ =>
            if isPublicZone o.zone || o.zone == .hand o.owner then
              let owner := o.owner
              let name := g.name o
              g := (g.move id (.hand owner) none (cause := cause)).1
              if g.sbaPaused then
                return g.chainWork (.moveBatch rem curKind cause (some (id, owner, name)))
              g := (finishMoveBatchItem g curKind id owner name).1
          | .publicToHand p _ playerPutsStyle requirePublicZone =>
            if left > 0 && (!requirePublicZone || isPublicZone o.zone) then
              let name := g.name o
              let destOwner := o.owner
              left := left - 1
              curKind := .publicToHand p left playerPutsStyle requirePublicZone
              g := (g.move id (.hand destOwner) none (cause := cause)).1
              if g.sbaPaused then
                return g.chainWork (.moveBatch rem curKind cause (some (id, destOwner, name)))
              g := (finishMoveBatchItem g curKind id destOwner name).1
          | .exileFromGraveyard _ | .discard .. => pure ()
    return g

/-- Move each card in `ids` sequentially into its owner's graveyard, pausing
via `WorkStep.moveBatch` if any card opens a CR 616.1
`Pending.chooseReplacement` or `Pending.chooseLegend` choice. -/
def moveCardsToGraveyardLoop (g : Game) (ids : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if ids.isEmpty then g
  else g.runMoveBatch ids .toOwnerGraveyard cause

/-- Move each card in `ids` sequentially into `p`'s library, pausing
via `WorkStep.moveBatch` if any card opens a CR 616.1
`Pending.chooseReplacement` or `Pending.chooseLegend` choice. -/
def moveCardsToLibraryLoop (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if ids.isEmpty then g
  else g.runMoveBatch ids (.toLibrary p) cause

/-- Read-only board projection after returning a Sneak attacker (`attackerId`,
CR 702.190 / 734.1) to its owner's hand without opening interactive choices,
capturing `linkedExile` returns, `.whileSourceOnBattlefield` control expiry, and
the returned attacker entering its owner's hand. -/
def probeAfterSneakReturn (g : Game) (caster : PlayerId) (spellId : ObjectId)
    (attackerId : ObjectId) : Game :=
  match g.findObject? attackerId with
  | none => g
  | some o =>
    if !o.isOnBattlefield then g
    else
      let gPre :=
        if o.linkedExile.contains spellId then
          match hidx : g.findObjectIdx? attackerId with
          | some i =>
            have hi : i < g.objects.size := g.findObjectIdx?_lt attackerId i hidx
            let cur := g.objects[i]
            g.setObjectAt i { cur with linkedExile := cur.linkedExile.filter (· != spellId) } hi rfl rfl
          | none => g
        else g
      let gProbe : Game :=
        { gPre with
          pending := .none
          continuations := #[]
          tasks := #[]
          taskInsertBase := none
          taskStopDepths := #[]
          currentBatch := none
          queuedLinkedExile := #[] }
      let cause := some (EventCause.costPayment .returnToHand caster (some spellId))
      let (gAfter, _) :=
        gProbe.move attackerId (.hand o.owner) none (verb := some .returnToHand)
          (cause := cause) (suppressInteractive := true)
      gAfter

/-- Read-only board projection after paying an unpaid Sneak attacker return
(`prop.sneakAttacker`, CR 702.190 / 734.1) without opening interactive choices. -/
def probeAfterUnpaidSneak (g : Game) (prop : ProposedSpell)
    (includeSneak : Bool := true) : Game :=
  if !includeSneak || g.sneakPaid prop.spellId then g
  else
    match prop.sneakAttacker with
    | none => g
    | some aid => g.probeAfterSneakReturn prop.caster prop.spellId aid

/-- CR 702.143f: Reveal all face-down foretold cards in exile (restricted to `owner?` when a
single player leaves the game, or all owners at the end of the game), turning them face up and
recording `GameEvent.revealed`. -/
def revealFaceDownForetold (g : Game) (owner? : Option PlayerId := none)
    (cause : EventCause := .gameRule .gameEnded) (reason : String := "") : Game :=
  let targets := (g.zoneObjects .exile).filter fun o =>
    o.status.faceDown && o.status.foretoldTurn.isSome && owner?.all (· == o.owner)
  if targets.isEmpty then g
  else
    let g1 := targets.foldl (fun acc o =>
      (acc.change (.object o.id (.faceDown false))).logMsg
        s!"{acc.playerName o.owner} reveals foretold card {o.printed.name}{reason} (CR 702.143f)") g
    g1.players.foldl (fun acc pl =>
      let ids := (targets.filter (·.owner == pl.id)).map (·.id)
      if ids.isEmpty then acc
      else acc.record (GameEvent.revealed acc.turnNumber pl.id ids (cause := some cause))) g1

/-- Collect `(owner, objectId, cardName)` entries for every face-down permanent
(including phased-out permanents), face-down component of a merged permanent, and
face-down spell in `g` matching `owner?` (CR 708.9). -/
def collectFaceDownRevealEntries (g : Game) (owner? : Option PlayerId := none) :
    Array (PlayerId × ObjectId × String) :=
  g.objects.foldl (fun acc o =>
    let acc1 :=
      if isFaceDownRevealableObject o && owner?.all (· == o.owner) then
        acc.push (o.owner, o.id, unmaskedRevealName o)
      else acc
    if o.zone == .battlefield && !o.mergedUnder.isEmpty then
      o.mergedUnder.foldl (fun acc2 comp =>
        if comp.faceDown && owner?.all (· == comp.owner) then
          let nm := comp.card.combinedName
          acc2.push (comp.owner, o.id,
            if nm.isEmpty then (if comp.isToken then "a face-down token" else "a face-down card") else nm)
        else acc2) acc1
    else acc1) #[]

/-- CR 708.9: Reveal all face-down permanents, face-down components of merged
permanents, and face-down spells (restricted to `owner?` when a single player
leaves the game, or all owners at the end of the game), recording
`GameEvent.revealed` per owner and logging each revealed card without turning
permanents face up (preserving CR 603.10a LKI on player departure). -/
def revealFaceDownObjects (g : Game) (owner? : Option PlayerId := none)
    (cause : EventCause := .gameRule .faceDownReveal) (reason : String := "") : Game :=
  let entries := g.collectFaceDownRevealEntries owner?
  if entries.isEmpty then g
  else
    let g1 := entries.foldl (fun acc (own, _, nm) =>
      acc.logMsg s!"{acc.playerName own} reveals {nm}{reason} (CR 708.9)") g
    g1.players.foldl (fun acc pl =>
      let ids := entries.foldl (fun accIds (own, oid, _) =>
        if own == pl.id && !accIds.contains oid then accIds.push oid else accIds) #[]
      if ids.isEmpty then acc
      else acc.record (GameEvent.revealed acc.turnNumber pl.id ids (cause := some cause))) g1

/-- Reveal all face-down foretold cards (CR 702.143f) and all face-down permanents,
face-down components of merged permanents, and face-down spells (CR 708.9) at the
end of the game. -/
def revealFaceDownAtGameEnd (g : Game) : Game :=
  (g.revealFaceDownForetold none (.gameRule .gameEnded) " at the end of the game").revealFaceDownObjects
    none (.gameRule .faceDownReveal) " at the end of the game"

/-- Resolve all active one-shot `.setSchemeMultiple p n` replacements (*Plots That Span
Centuries*) that apply to a single set-in-motion event under CR 616.1 and CR 614.5.
Each applied replacement consumes 1 pending scheme-set and replaces it with `n` (`cnt - 1 + n`),
so two `n = 3` replacements chain `1 → 3 → 5` and both are consumed together. -/
private def resolveSetSchemeMultiple (g : Game) (p : PlayerId) :
    Nat × Array (EffectId × ContinuousEffectSpec) :=
  g.activeEffects.foldl (fun (cnt, consumed) (eid, eff) =>
    if cnt == 0 then (0, consumed)
    else
      match eff with
      | .replacement r d =>
        if g.durationActive d then
          match r.kind with
          | .setSchemeMultiple q n =>
            if q == p then (cnt - 1 + n, consumed.push (eid, eff))
            else (cnt, consumed)
          | _ => (cnt, consumed)
        else (cnt, consumed)
      | _ => (cnt, consumed)) (1, #[])

/-- Order face-down command-zone schemes owned by `p` from top to bottom of their scheme deck:
schemes not yet abandoned remain at the top in command-zone order, followed by previously
abandoned schemes ordered from earliest to most recently abandoned (CR 701.33a). -/
private def orderedFaceDownSchemes (g : Game) (p : PlayerId) : Array GameObject :=
  let raw := (g.zoneObjects .command).filter fun o =>
    o.owner == p && o.status.faceDown && (g.baseCard o).types.contains .scheme
  if raw.size ≤ 1 then raw
  else
    let lastAbandonedIdx (sid : ObjectId) : Option Nat := Id.run do
      let mut i := g.events.size
      while i > 0 do
        i := i - 1
        if hi : i < g.events.size then
          match (g.events[i]'hi).change with
          | .rules (.player (.schemeAbandoned _ id)) =>
            if id == sid then return some i
          | _ => pure ()
      return none
    let keyed := raw.mapIdx fun idx o => (o, lastAbandonedIdx o.id, idx)
    let sorted := keyed.qsort fun (_, abA, idxA) (_, abB, idxB) =>
      match abA, abB with
      | none, none => idxA < idxB
      | none, some _ => true
      | some _, none => false
      | some ia, some ib => if ia != ib then ia < ib else idxA < idxB
    sorted.map (·.1)

/-- CR 701.32a / 614.1a / 614.5 / 616.1 / 904.6: Set the next face-down scheme(s) owned by
`p` in `.command` in motion. Chains all applicable active one-shot `.setSchemeMultiple p n`
replacements (*Plots That Span Centuries*) — e.g., two `n = 3` replacements turn 1 into 5 —
consumes every applied replacement, and sets up to that many face-down schemes in motion in
one batch. Returns the updated game and the IDs of schemes set in motion. -/
def setTopSchemeInMotion (g : Game) (p : PlayerId)
    (cause : Option EventCause := none) : Game × Array ObjectId :=
  let (count, consumed) := resolveSetSchemeMultiple g p
  let faceDownSchemes := orderedFaceDownSchemes g p
  if faceDownSchemes.isEmpty && consumed.isEmpty then (g, #[])
  else
    let toSet := faceDownSchemes.extract 0 (min count faceDownSchemes.size)
    let c := cause.getD (.oneShotEffect none (toSet[0]?.map (·.id)) (some p))
    g.withBatchReturn (some c) fun g0 =>
      let g1 := consumed.foldl (fun acc (eid, eff) =>
        acc.record (GameEvent.effectExpired acc.turnNumber eid (some eff) (cause := c))) g0
      let g2 := toSet.foldl (fun acc o =>
        let ongoing := o.printed.hasSupertype .ongoing
        let acc0 := acc.change (.object o.id (.faceDown false))
        let acc1 := acc0.record (GameEvent.schemeSetInMotion acc0.turnNumber p o.id ongoing (cause := some c))
        acc1.logMsg s!"{acc1.playerName p} sets {o.printed.name} in motion") g1
      (g2, toSet.map (·.id))

/-- CR 701.32a / 314.2 / 614.1a / 614.5 / 616.1 / 904.6: Set the command-zone scheme
`schemeId` in motion under `p`'s control, returning the updated game and the ID(s) of
scheme(s) set in motion. If one or more active `.setSchemeMultiple p n` replacements
(*Plots That Span Centuries*) apply, chains and consumes all of them via
`setTopSchemeInMotion`; otherwise turns `schemeId` face up in `.command` and emits
`PlayerEvent.schemeSetInMotion`. Works both when turning a face-down scheme face up and when
setting an already face-up non-ongoing scheme in motion again (e.g., *My Laughter Echoes*,
Gatherer ruling 9224). -/
def setSchemeInMotionReturn (g : Game) (p : PlayerId) (schemeId : ObjectId)
    (cause : Option EventCause := none) : Game × Array ObjectId :=
  match g.findObject? schemeId with
  | some o =>
    if o.zone == .command && (g.baseCard o).types.contains .scheme then
      let (_, consumed) := resolveSetSchemeMultiple g p
      if !consumed.isEmpty then g.setTopSchemeInMotion p cause
      else
        let ongoing := o.printed.hasSupertype .ongoing
        let c := cause.getD (.oneShotEffect none (some schemeId) (some p))
        g.withBatchReturn (some c) fun g0 =>
          let g1 := g0.change (.object schemeId (.faceDown false))
          let g2 := g1.record (GameEvent.schemeSetInMotion g1.turnNumber p schemeId ongoing (cause := some c))
          (g2.logMsg s!"{g2.playerName p} sets {o.printed.name} in motion", #[schemeId])
    else (g, #[])
  | none => (g, #[])

/-- CR 701.32a / 314.2 / 614.1a / 904.6: Set command-zone scheme `schemeId` in motion under
`p`'s control (honoring any active `.setSchemeMultiple` replacement). -/
def setSchemeInMotion (g : Game) (p : PlayerId) (schemeId : ObjectId)
    (cause : Option EventCause := none) : Game :=
  (g.setSchemeInMotionReturn p schemeId cause).1

/-- CR 701.33a / 314.5: Abandon the face-up command-zone scheme `schemeId`. Turns it face
down in `.command`, emits `PlayerEvent.schemeAbandoned`, and logs the action. Returns
`(g, false)` if `schemeId` is not a face-up scheme in `.command` (so `"If you do"` clauses
do not trigger when the scheme was already abandoned). -/
def abandonScheme (g : Game) (p : PlayerId) (schemeId : ObjectId)
    (cause : Option EventCause := none) : Game × Bool :=
  match g.findObject? schemeId with
  | some o =>
    if o.zone == .command && !o.status.faceDown && (g.baseCard o).types.contains .scheme then
      let c := cause.getD (.oneShotEffect none (some schemeId) (some p))
      g.withBatchReturn (some c) fun g0 =>
        let g1 := g0.change (.object schemeId (.faceDown true))
        let g2 := g1.record (GameEvent.schemeAbandoned g1.turnNumber p schemeId (cause := some c))
        (g2.logMsg s!"{g2.playerName p} abandons {o.printed.name}", true)
    else (g, false)
  | none => (g, false)

/-- Order face-down Plane and Phenomenon cards in `.command` as a deterministic planar deck:
cards not yet moved to the bottom via `.faceDown true` / planeswalk / phenomenon events come
first (in zone order), followed by cards ordered from earliest to most recent bottom/visit
event (CR 701.31a / 901.4). -/
private def orderedFaceDownPlanarCards (g : Game) : Array GameObject :=
  let raw := (g.zoneObjects .command).filter fun o =>
    o.status.faceDown &&
      let bc := g.baseCard o
      bc.types.contains .plane || bc.types.contains .phenomenon
  if raw.size ≤ 1 then raw
  else
    let lastBottomedIdx (pid : ObjectId) : Option Nat := Id.run do
      let mut i := g.events.size
      while i > 0 do
        i := i - 1
        if hi : i < g.events.size then
          match (g.events[i]'hi).change with
          | .engine (.object id (.faceDown true)) =>
            if id == pid then return some i
          | .rules (.player (.planeswalked _ toPlane? _ extraTo)) =>
            if toPlane? == some pid || extraTo.contains pid then return some i
          | .rules (.player (.encounteredPhenomenon _ id)) =>
            if id == pid then return some i
          | _ => pure ()
      return none
    let keyed := raw.mapIdx fun idx o => (o, lastBottomedIdx o.id, idx)
    let sorted := keyed.qsort fun (_, visA, idxA) (_, visB, idxB) =>
      match visA, visB with
      | none, none => idxA < idxB
      | none, some _ => true
      | some _, none => false
      | some ia, some ib => if ia != ib then ia < ib else idxA < idxB
    sorted.map (·.1)

/-- Active unapplied `.planeswalkLookTopTwo` replacement sources (*Susan Foreman*,
CR 614.1a / 614.5) matching player `p`. -/
private def planeswalkLookTopTwoSources (g : Game) (p : PlayerId)
    (applied : Array ObjectId) : Array ObjectId :=
  g.battlefieldAndEmblems.filterMap fun src =>
    if applied.contains src.id then none
    else
      let srcCtrl := (g.controllerOf src).getD src.owner
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      let matchesAny := (g.staticAbilities src).any fun ab =>
        match ab with
        | .replacement cond? (.planeswalkLookTopTwo who) =>
          EvalExpr.matchesPlayerFilter g env who p &&
            cond?.all (EvalExpr.evalCondition g env)
        | _ => false
      if matchesAny then some src.id else none

/-- CR 702.26 / Unyaro: phase in every phased-out battlefield permanent whose
phasing duration was `"until a player planeswalks"` (together with attachments that
phased out indirectly with it, CR 702.26g). -/
def phaseInUntilPlaneswalk (g : Game) (cause : EventCause) : Game :=
  let toPhaseIn := g.objects.filter fun o =>
    o.zone == .battlefield && o.status.phasedOut && o.status.phasedOutUntilPlaneswalk
  if toPhaseIn.isEmpty then g
  else
    toPhaseIn.foldl (fun acc po =>
      match acc.findObject? po.id with
      | some livePo =>
        if livePo.zone == .battlefield && livePo.status.phasedOut then
          if acc.cantPhaseInByRule livePo then
            -- Disciple of Caelus Nin ruling: if an "until [event]" phase-in is prevented,
            -- the permanent remains phased out indefinitely.
            acc.changes #[
              .object livePo.id (.phasedOutUntilPlaneswalk false),
              .object livePo.id (.phasedOutPermanently true)]
          else
            let acc := acc.record (GameEvent.phasedIn acc.turnNumber (acc.snapshot livePo) (cause := cause))
            let acc := acc.logMsg s!"{acc.name livePo} phases in (CR 702.26)"
            let indirect := acc.objects.filter fun a =>
              a.zone == .battlefield && a.status.phasedOut && a.status.phasedWith == some livePo.id
            indirect.foldl (fun acc2 att =>
              match acc2.findObject? att.id with
              | some liveAtt =>
                if liveAtt.zone == .battlefield && liveAtt.status.phasedOut then
                  acc2.record (GameEvent.phasedIn acc2.turnNumber (acc2.snapshot liveAtt)
                    (indirectly := true) (cause := cause))
                else acc2
              | none => acc2) acc
        else acc
      | none => acc) g

/-- Active `.rollPlanarDieExtraIgnore` replacement sources (*Ichor Elixir*, CR 614.1a)
matching player `p`. -/
private def rollPlanarDieExtraIgnoreCount (g : Game) (p : PlayerId) : Nat :=
  g.battlefieldAndEmblems.foldl (fun acc src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).foldl (fun n ab =>
      match ab with
      | .replacement cond? spec =>
        if cond?.all (EvalExpr.evalCondition g env) then
          spec.flatten.foldl (fun k sp =>
            match sp with
            | .rollPlanarDieExtraIgnore who =>
              if EvalExpr.matchesPlayerFilter g env who p then k + 1 else k
            | _ => k) n
        else n
      | _ => n) acc) 0

/-- CR 701.31 / 901.11: Planeswalk under `p`'s control.
- When `fromPlanarDie := true` and a `.planeswalkBecomesChaos` game rule (*Fixed Point in Time*)
  is active, chaos ensues instead of planeswalking.
- When no Plane or Phenomenon cards exist in `.command` (non-Planechase game, CR 701.31c),
  nothing happens and `(g, none)` is returned.
- When an unapplied `.planeswalkLookTopTwo` replacement (*Susan Foreman*) applies to `p` and
  at least two face-down planar cards exist in `.command`, pauses with
  `OptionChoiceKind.susanPlaneswalkOrder` so `p` puts one on the bottom and the other on top
  before planeswalking (CR 614.1a / 614.5).
- Otherwise turns any currently face-up Plane/Phenomenon in `.command` face down (moving it
  to the bottom of the planar deck ordering), turns the next face-down Plane/Phenomenon face up,
  phases in any permanents phased out until a player planeswalks (*Unyaro*), and emits
  `PlayerEvent.planeswalked` (with `toPlane? := some id` for Planes, `fromPlaneIds` for all
  departed planar cards, or `toPlane? := none` followed by `PlayerEvent.encounteredPhenomenon`
  for Phenomena per CR 901.11 / 312.5) so planeswalk-away / planeswalk-to / planeswalk /
  encounter triggers fire. -/
def planeswalk (g : Game) (p : PlayerId) (cause : Option EventCause := none)
    (fromPlanarDie : Bool := false) (appliedLookTopTwo : Array ObjectId := #[]) :
    Game × Option ObjectId :=
  let effCause := cause.getD (.oneShotEffect none none (some p))
  let planeswalkBecomesChaos :=
    g.activeEffects.any fun (_, s) =>
      match s with
      | .gameRule .planeswalkBecomesChaos d => g.durationActive d
      | _ => false
  if fromPlanarDie && planeswalkBecomesChaos then
    let g1 := g.record (GameEvent.chaosEnsued g.turnNumber p (cause := effCause))
    (g1.logMsg s!"{g1.playerName p} would planeswalk from the planar die, so chaos ensues instead", none)
  else
    let faceUpPlanar := (g.zoneObjects .command).filter fun o =>
      !o.status.faceDown &&
        let bc := g.baseCard o
        bc.types.contains .plane || bc.types.contains .phenomenon
    let fromIds := faceUpPlanar.map (·.id)
    let faceDownPlanar := orderedFaceDownPlanarCards g
    if faceUpPlanar.isEmpty && faceDownPlanar.isEmpty then
      (g.logMsg s!"{g.playerName p} attempts to planeswalk, but there is no planar deck (CR 701.31c)", none)
    else
      let lookSources := g.planeswalkLookTopTwoSources p appliedLookTopTwo
      match lookSources[0]?, faceDownPlanar[0]?, faceDownPlanar[1]? with
      | some srcId, some c0, some c1 =>
        if g.stillInGame p then
          let g1 := g.beginResolutionChoice p
            (.chooseOption (.susanPlaneswalkOrder c0.id c1.id effCause fromPlanarDie
              (appliedLookTopTwo.push srcId)))
            s!"{g.playerName p} looks at the top two cards of their planar deck"
          (g1, none)
        else
          g.withBatchReturn (some effCause) fun g0 =>
            let g1 := faceUpPlanar.foldl (fun acc cur =>
              acc.change (.object cur.id (.faceDown true))) g0
            let g1 := g1.phaseInUntilPlaneswalk effCause
            let g2 := g1.change (.object c0.id (.faceDown false))
            let bc := g2.baseCard c0
            if bc.types.contains .phenomenon then
              let g3 := g2.record (GameEvent.planeswalked g2.turnNumber p (toPlane? := none)
                (fromPlaneIds := fromIds) (cause := effCause))
              let g4 := g3.record (GameEvent.encounteredPhenomenon g3.turnNumber p c0.id (cause := effCause))
              (g4.logMsg s!"{g4.playerName p} encounters {bc.name}", some c0.id)
            else
              let g3 := g2.record (GameEvent.planeswalked g2.turnNumber p (toPlane? := some c0.id)
                (fromPlaneIds := fromIds) (cause := effCause))
              (g3.logMsg s!"{g3.playerName p} planeswalks to {bc.name}", some c0.id)
      | _, _, _ =>
        g.withBatchReturn (some effCause) fun g0 =>
          let g1 := faceUpPlanar.foldl (fun acc cur =>
            acc.change (.object cur.id (.faceDown true))) g0
          let g1 := g1.phaseInUntilPlaneswalk effCause
          match faceDownPlanar[0]? with
          | some nextCard =>
            let g2 := g1.change (.object nextCard.id (.faceDown false))
            let bc := g2.baseCard nextCard
            if bc.types.contains .phenomenon then
              let g3 := g2.record (GameEvent.planeswalked g2.turnNumber p (toPlane? := none)
                (fromPlaneIds := fromIds) (cause := effCause))
              let g4 := g3.record (GameEvent.encounteredPhenomenon g3.turnNumber p nextCard.id (cause := effCause))
              (g4.logMsg s!"{g4.playerName p} encounters {bc.name}", some nextCard.id)
            else
              let g3 := g2.record (GameEvent.planeswalked g2.turnNumber p (toPlane? := some nextCard.id)
                (fromPlaneIds := fromIds) (cause := effCause))
              (g3.logMsg s!"{g3.playerName p} planeswalks to {bc.name}", some nextCard.id)
          | none =>
            let g2 := g1.record (GameEvent.planeswalked g1.turnNumber p (toPlane? := none)
              (fromPlaneIds := fromIds) (cause := effCause))
            (g2.logMsg s!"{g2.playerName p} planeswalks away", none)

/-- CR 901.9: Record a planar die roll (`0` = blank, `1` = planeswalk, `2` = chaos) and execute
the corresponding Planechase action (respecting `.planeswalkBecomesChaos` on `outcome == 1` and
`.blankPlanarDieIsChaos` (*Chaotic Aether*) on `outcome == 0`). -/
def rollPlanarDie (g : Game) (p : PlayerId) (outcome : Nat)
    (cause : Option EventCause := none) : Game :=
  let effCause := cause.getD (.oneShotEffect none none (some p))
  let g1 := g.record (GameEvent.rolledPlanarDie g.turnNumber p outcome (cause := effCause))
  let blankIsChaos :=
    g1.activeEffects.any fun (_, s) =>
      match s with
      | .gameRule .blankPlanarDieIsChaos d => g1.durationActive d
      | _ => false
  if outcome == 1 then
    (g1.planeswalk p (cause := some effCause) (fromPlanarDie := true)).1
  else if outcome == 2 then
    let g2 := g1.record (GameEvent.chaosEnsued g1.turnNumber p (cause := effCause))
    g2.logMsg s!"Chaos ensues! (CR 901.9b / 311.7)"
  else if blankIsChaos then
    let g2 := g1.record (GameEvent.chaosEnsued g1.turnNumber p (cause := effCause))
    g2.logMsg s!"{g2.playerName p} rolls a blank on the planar die; chaos ensues instead (Chaotic Aether)"
  else
    g1.logMsg s!"{g1.playerName p} rolls a blank on the planar die"

/-- CR 901.9 / *Fractured Powerstone* / *Ichor Elixir*: roll the planar die for `p`,
applying any active `.rollPlanarDieExtraIgnore` replacement effects (rolling `1 + k`
planar dice and prompting `p` to ignore `k` results before executing the remaining roll).
Does nothing when no Plane or Phenomenon cards exist in `.command` (non-Planechase game). -/
def rollPlanarDieWithReplacements (g : Game) (p : PlayerId)
    (cause : Option EventCause := none) (overrideRolls? : Option (Array Nat) := none) : Game :=
  let hasPlanarDeck := (g.zoneObjects .command).any fun o =>
    let bc := g.baseCard o
    bc.types.contains .plane || bc.types.contains .phenomenon
  if !hasPlanarDeck && overrideRolls?.isNone then
    g.logMsg s!"{g.playerName p} attempts to roll the planar die, but there is no planar deck (CR 901.9)"
  else
    let effCause := cause.getD (.oneShotEffect none none (some p))
    let extraIgnores := g.rollPlanarDieExtraIgnoreCount p
    let totalDice := 1 + extraIgnores
    let rolls : Array Nat :=
      match overrideRolls? with
      | some rs => if rs.size ≥ totalDice then rs.extract 0 totalDice else rs
      | none =>
        (Array.range totalDice).map fun i =>
          let h : UInt64 :=
            0x9e3779b97f4a7c15 ^^^ (g.events.size.toUInt64 * 0xbf58476d1ce4e5b9) ^^^
              (g.turnNumber.toUInt64 * 0x94d049bb133111eb) ^^^ (p.idx.toUInt64 * 31) ^^^
              (i.toUInt64 * 0x517cc1b727220a95)
          let face := (h % 6).toNat
          if face == 0 then 1 else if face == 1 then 2 else 0
    if extraIgnores == 0 || rolls.size ≤ 1 then
      g.rollPlanarDie p (rolls[0]?.getD 0) (cause := some effCause)
    else
      let remIgnores := min extraIgnores (rolls.size - 1)
      g.beginResolutionChoice p
        (.chooseOption (.ignorePlanarDieRoll rolls remIgnores effCause))
        s!"{g.playerName p} rolls {rolls.size} planar dice and chooses {remIgnores} roll(s) to ignore"

/-- Reveal cards from the top of the planar deck until `count` Plane cards are revealed:
- `chaosOnly := true` (*The Fertile Lands of Saulvinia*): put all revealed cards on the bottom
  of the planar deck and trigger chaos on each revealed Plane without planeswalking.
- `keepExisting := true` (*Norn's Seedcore*): turn the revealed Plane(s) face up alongside the
  existing face-up Plane(s), put skipped cards on the bottom, and planeswalk to the new Plane(s).
- Otherwise (*Spatial Merging*): turn existing face-up planar cards face down, turn all `count`
  revealed Planes face up simultaneously, put skipped cards on the bottom, and planeswalk to all
  of them simultaneously (CR 901.14). -/
def planeswalkRevealPlanes (g : Game) (p : PlayerId) (count : Nat)
    (keepExisting chaosOnly : Bool) (cause : Option EventCause := none) : Game :=
  let effCause := cause.getD (.oneShotEffect none none (some p))
  let faceUpPlanar := (g.zoneObjects .command).filter fun o =>
    !o.status.faceDown &&
      let bc := g.baseCard o
      bc.types.contains .plane || bc.types.contains .phenomenon
  let faceDownPlanar := orderedFaceDownPlanarCards g
  if faceDownPlanar.isEmpty then
    g.logMsg s!"{g.playerName p} reveals no plane cards from the planar deck"
  else
    let (found, skipped) : Array GameObject × Array GameObject := Id.run do
      let mut f : Array GameObject := #[]
      let mut s : Array GameObject := #[]
      for o in faceDownPlanar do
        if f.size ≥ count then break
        let bc := g.baseCard o
        if bc.types.contains .plane then
          f := f.push o
        else
          s := s.push o
      return (f, s)
    if found.isEmpty then
      let g1 := skipped.foldl (fun acc cur => acc.change (.object cur.id (.faceDown true))) g
      g1.logMsg s!"{g1.playerName p} reveals no plane cards from the planar deck"
    else
      g.withBatch (some effCause) fun g0 =>
        if chaosOnly then
          let g1 := (skipped ++ found).foldl (fun acc cur =>
            acc.change (.object cur.id (.faceDown true))) g0
          found.foldl (fun acc planeObj =>
            let bc := acc.baseCard planeObj
            let acc := acc.record (GameEvent.chaosEnsued acc.turnNumber p
              (onlyPlaneId? := some planeObj.id) (cause := effCause))
            acc.logMsg s!"Chaos ensues on {bc.name} (The Fertile Lands of Saulvinia)") g1
        else
          let (g1, fromIds) : Game × Array ObjectId :=
            if keepExisting then (g0, #[])
            else
              let g1 := faceUpPlanar.foldl (fun acc cur =>
                acc.change (.object cur.id (.faceDown true))) g0
              (g1, faceUpPlanar.map (·.id))
          let g2 := skipped.foldl (fun acc cur => acc.change (.object cur.id (.faceDown true))) g1
          let g2 := g2.phaseInUntilPlaneswalk effCause
          let g3 := found.foldl (fun acc cur => acc.change (.object cur.id (.faceDown false))) g2
          let toPlane? := found[0]?.map (·.id)
          let extraTo := (found.extract 1 found.size).map (·.id)
          let names := String.intercalate " and " (found.toList.map fun o => (g3.baseCard o).name)
          let g4 := g3.record (GameEvent.planeswalked g3.turnNumber p
            (toPlane? := toPlane?) (fromPlaneIds := fromIds) (extraToPlaneIds := extraTo)
            (cause := effCause))
          g4.logMsg s!"{g4.playerName p} planeswalks to {names}"

end Game
end Mtg.Engine
