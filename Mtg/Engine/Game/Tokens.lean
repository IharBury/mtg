import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.NamedCards
import Mtg.Engine.Game.Expiry
import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Game.EvalExpr

/-!
# Tokens (CR 111)

Printed definitions of the tokens the engine creates, and token creation
including create-multipliers and Food/Treasure replacement effects.
-/

namespace Mtg.Engine
namespace Game

/-- A Treasure token (CR 111.10a). -/
def treasureToken : CardDef := {
  name := "Treasure"
  types := #[.artifact]
  subtypes := #[.treasure]
  activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor]
  isToken := true
}

/-- A Gold token (CR 111.10c). Unlike Treasure, its mana ability does not require `{T}`. -/
def goldToken : CardDef := {
  name := "Gold"
  types := #[.artifact]
  subtypes := #[.gold]
  activatedAbilities := #[{
    cost := CostSpec.ofItem (.sacrifice (.exact 1) .self)
    effect := { body := .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) }
  }]
  isToken := true
}

/-- A creature token. `color` is the color indicator (CR 202.2e). -/
def creatureToken (name : String) (subtypes : Array CardSubtype)
    (power toughness : Int) (color : Option Color := none)
    (keywords : Array KeywordAbility := #[])
    (types : Array CardType := #[.creature]) : CardDef := {
  name
  types
  subtypes
  power := some (.fixed power)
  toughness := some (.fixed toughness)
  colorIndicator := color.map ColorSet.singleton
  keywords
  isToken := true
}

/-- A Walker token (CR 111.10d): a 2/2 black Zombie creature token named Walker. -/
def walkerToken : CardDef :=
  creatureToken "Walker" #[.zombie] 2 2 (some .black)

/-- A 5/5 red Dragon creature token with flying. -/
def dragon55flyingToken : CardDef :=
  creatureToken "Dragon" #[.dragon] 5 5 (some .red) (keywords := #[Keyword.flying])

/-- A 1/1 white Human Soldier creature token. -/
def humanSoldierToken : CardDef :=
  creatureToken "Human Soldier" #[.human, .soldier] 1 1 (some .white)

/-- CR 111.5 / 304.4 / 307.4: True when a token printed as `printed` cannot enter
the battlefield under `controller` in `g` because its effective entering face (after any
applicable CR 616.1d `.entersBackFaceUp` replacement — including a Creature // Instant
token whose mandatory `.entersBackFaceUp` flips it to an instant back face) is an instant
or sorcery (including any non-Room split half, CR 709.4 / 709.4c) and no CR 616.1c copy
replacement in `g` could change it to a non-instant/non-sorcery face. -/
def tokenProhibited (g : Game) (controller : PlayerId) (printed : CardDef) : Bool :=
  cardFaceIsInstantOrSorcery (g.effectiveEnteringFace printed controller) &&
    !g.hasEnteringCopyReplacement printed controller

/-- Sentinel prohibited instant `CardDef` carried inside `.artifactTokensBecome` when
a `.replaceTokens` replacement would create an instant/sorcery or unresolvable copy
token (CR 111.5 / 111.12), causing the replacement to drop matching batches rather
than substituting an unrelated fallback token. -/
private def prohibitedReplacementToken : CardDef :=
  { name := "", types := #[.instant], isToken := true }

/-- Off-battlefield placeholder returned when token creation produces 0 tokens,
pauses on `Pending.chooseReplacement`, or is skipped under CR 800.4b / 111.5.
Uses `noSourceSentinelId` so it can never collide with a real `ObjectId`
(including `⟨0⟩`). -/
def noTokenCreated (owner : PlayerId) (printed : CardDef) : GameObject :=
  { id := noSourceSentinelId
    printed := { printed with isToken := true }
    owner := owner
    zone := .command }

/-- Apply non-copy indefinite ETB replacement continuous effects (`riotHaste`,
`entersKeywords`, `entersSubtypes`) onto a throwaway probe/snapshot `Game` so
entering-attack checks and `GameEvent.created` snapshots reflect added subtypes
and keywords (e.g. Master Biomancer, Riot). -/
private def applyTokenEtbSnapEffects (g : Game) (newId : ObjectId) (etb : EtbReplacementResult) : Game := Id.run do
  let mut g' := g
  if etb.riotHaste then
    g' := { g' with
      activeEffects := g'.activeEffects.push
        (⟨g'.nextEffectId⟩, .layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
      nextEffectId := g'.nextEffectId + 1 }
  if !etb.entersKeywords.isEmpty then
    g' := { g' with
      activeEffects := g'.activeEffects.push
        (⟨g'.nextEffectId⟩, .layered (.objects #[newId]) (.abilities { keywords := etb.entersKeywords } .none) .indefinite)
      nextEffectId := g'.nextEffectId + 1 }
  if !etb.entersSubtypes.isEmpty then
    g' := { g' with
      activeEffects := g'.activeEffects.push
        (⟨g'.nextEffectId⟩, .layered (.objects #[newId]) (.types .add #[] etb.entersSubtypes #[]) .indefinite)
      nextEffectId := g'.nextEffectId + 1 }
  return g'

/-- Install persistent indefinite ETB replacement continuous effects (`riotHaste`,
`entersKeywords`, `entersSubtypes`) on `newId` after its creation event is recorded. -/
def createTokenEtbPersistentEffects (g : Game) (newId : ObjectId)
    (etb : EtbReplacementResult) (baseCause : EventCause) : Game := Id.run do
  let mut g' := g
  if etb.riotHaste then
    g' := g'.createEffect
      (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
      (cause := some baseCause)
  if !etb.entersKeywords.isEmpty then
    g' := g'.createEffect
      (.layered (.objects #[newId]) (.abilities { keywords := etb.entersKeywords } .none) .indefinite)
      (cause := some baseCause)
  if !etb.entersSubtypes.isEmpty then
    g' := g'.createEffect
      (.layered (.objects #[newId]) (.types .add #[] etb.entersSubtypes #[]) .indefinite)
      (cause := some baseCause)
  return g'

@[noinline] def createOneTokenProbeAndSnap (g : Game) (controller : PlayerId)
    (newId : ObjectId) (obj : GameObject) (etb : EtbReplacementResult) :
    GameObject × Option AttackTarget × EventObject :=
  -- CR 508.4a,c: a token that enters the battlefield as a noncreature (or whose
  -- entering controller cannot legally attack `resolvedAttackTarget`) enters not attacking.
  let gProbe0 : Game :=
    match etb.tempCopyUntilEot with
    | some (_, copyCard) =>
      let copyTok := { copyCard with
        isToken := true
        otherFace := copyCard.otherFace.map (fun f => { f with isToken := true }) }
      let objCopy := { obj with printed := copyTok }
      let g' := g.putObject objCopy
      { g' with
        activeEffects := g'.activeEffects.push (⟨g'.nextEffectId⟩, .copy newId copyTok (untilEot := true))
        nextEffectId := g'.nextEffectId + 1 }
    | none => g.putObject obj
  let gProbe : Game := applyTokenEtbSnapEffects gProbe0 newId etb
  let probeObj := (gProbe.findObject? newId).getD obj
  let finalCtrl := obj.controller.getD controller
  let postAttackTarget := obj.status.attackingTarget
  let postIsAttacking := postAttackTarget.isSome
  let effectiveAttackTarget : Option AttackTarget :=
    if gProbe.isCreature probeObj then
      gProbe.resolveEnteringAttackTarget? finalCtrl postIsAttacking postAttackTarget
    else none
  let obj :=
    if effectiveAttackTarget == obj.status.attackingTarget then
      obj
    else
      { obj with status := { obj.status with attackingTarget := effectiveAttackTarget } }
  let gSnapBase : Game := applyTokenEtbSnapEffects g newId etb
  let snapObj : EventObject :=
    match etb.tempCopyUntilEot with
    | some (origPrinted, copyCard) =>
      let origTok := { origPrinted with
        isToken := true
        otherFace := origPrinted.otherFace.map (fun f => { f with isToken := true }) }
      let copyTok := { copyCard with
        isToken := true
        otherFace := copyCard.otherFace.map (fun f => { f with isToken := true }) }
      let gWithCopy :=
        { gSnapBase with
          activeEffects := gSnapBase.activeEffects.push (⟨gSnapBase.nextEffectId⟩, .copy newId copyTok (untilEot := true))
          nextEffectId := gSnapBase.nextEffectId + 1 }
      { (gWithCopy.snapshot { obj with printed := copyTok }) with
        printed := some origTok
        isCopy := obj.isCopy }
    | none => gSnapBase.snapshot obj
  (obj, effectiveAttackTarget, snapObj)

/-- Tier-A post-condition: when no ETB replacements modify the entering token and it
does not enter attacking, `createOneTokenProbeAndSnap` returns `(obj, none, g.snapshot obj)`. -/
theorem createOneTokenProbeAndSnap_clean (g : Game) (controller : PlayerId)
    (newId : ObjectId) (obj : GameObject)
    (hnoAtk : obj.status.attackingTarget = none) :
    createOneTokenProbeAndSnap g controller newId obj { candidate := obj } =
      (obj, none, g.snapshot obj) := by
  unfold createOneTokenProbeAndSnap applyTokenEtbSnapEffects
  have hres : ∀ (gx : Game) (c : PlayerId), gx.resolveEnteringAttackTarget? c false none = none :=
    fun _ _ => rfl
  simp [hnoAtk, hres]

@[noinline] def createOneTokenCommit (g : Game) (controller : PlayerId)
    (printed : CardDef) (newId : ObjectId) (etb : EtbReplacementResult)
    (recordRecent : Bool) : Game × GameObject :=
  let obj := etb.candidate
  if etb.stayInOriginNoAuraHost then
    (g.logMsg s!"{g.name obj} token can't be attached legally and isn't created (CR 303.4f)",
     noTokenCreated controller printed)
  else if etb.stayInOriginInstantOrSorcery then
    (g.logMsg s!"{g.name obj} token can't enter the battlefield and isn't created (CR 111.5 / 304.4 / 307.4 / 701.27j)",
     noTokenCreated controller printed)
  else
    let (obj, effectiveAttackTarget, snapObj) :=
      createOneTokenProbeAndSnap g controller newId obj etb
    let resolvedEtbCause := g.resolveOptionalCause etb.cause (fallbackCtrl := some controller)
    let g := g.record (GameEvent.created g.turnNumber controller snapObj (cause := resolvedEtbCause))
    let preCreateEffName :=
      match g.findObject? newId with
      | some curObj => g.nameWithToken curObj
      | none => g.nameWithToken obj
    let happenedCause := (g.events.findSomeRev? (·.cause?)).getD resolvedEtbCause
    let baseHappenedCause := happenedCause.unreplaced
    let g : Game :=
      match etb.tempCopyUntilEot with
      | some (_, copyCard) =>
        let copyTok := { copyCard with
          isToken := true
          otherFace := copyCard.otherFace.map (fun f => { f with isToken := true }) }
        g.createEffect (.copy newId copyTok (untilEot := true)) (cause := some baseHappenedCause)
      | none => g
    let g : Game := createTokenEtbPersistentEffects g newId etb baseHappenedCause
    let g : Game := g.recordEnteredAttackingIfNeeded effectiveAttackTarget newId resolvedEtbCause
    let curTokName :=
      match g.findObject? newId with
      | some curObj => g.nameWithToken curObj
      | none => preCreateEffName
    let g := g.logMsg s!"{g.playerName controller} creates {curTokName}"
    let g :=
      if etb.weaverBonus > 0 then
        g.logMsg s!"{curTokName} enters with {etb.weaverBonus} additional +1/+1 counter(s)"
      else g
    let g :=
      match g.findObject? newId with
      | some curObj => if curObj.isOnBattlefield then g.ensurePreparedCopy curObj else g
      | none => g
    let g :=
      if recordRecent && !g.continuations.isEmpty then
        g.change (.recentTokenIds (g.recentTokenIds.push newId))
      else g
    let retObj :=
      (g.findObject? newId).orElse (fun _ => g.followMovedToZone? newId (fun _ => true))
        |>.getD (noTokenCreated controller printed)
    (g, retObj)

/-- Fast-path fold checking whether `c` contains any unbound `ObjectExpr.tokenCreator none`
outside nested token-creation (`Instruction.create`) templates. -/
private def hasUnboundTokenCreatorFold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onObjectExpr := fun
      | .tokenCreator none, _ => true
      | _, acc => acc
  }
  skipInstructionChildren := fun
    | .create _ => true
    | _ => false
}

private def hasUnboundTokenCreatorSubFace (sf : SubFace) : Bool :=
  let f := hasUnboundTokenCreatorFold
  let acc := f.foldArray f.foldKeywordAbility false sf.keywords
  let acc := f.foldOption f.foldSpellAbility acc sf.spellAbility
  let acc := f.foldArray f.foldActivatedAbility acc sf.activatedAbilities
  let acc := f.foldArray f.foldTriggeredAbility acc sf.triggeredAbilities
  f.foldArray f.foldStaticAbility acc sf.staticAbilities

private def hasUnboundTokenCreatorAux : Nat → CardDef → Bool
  | 0, _ => false
  | fuel + 1, c =>
    let f := hasUnboundTokenCreatorFold
    let acc := f.foldArray f.foldKeywordAbility false c.keywords
    let acc := f.foldOption f.foldSpellAbility acc c.spellAbility
    let acc := f.foldArray f.foldActivatedAbility acc c.activatedAbilities
    let acc := f.foldArray f.foldTriggeredAbility acc c.triggeredAbilities
    let acc := f.foldArray f.foldStaticAbility acc c.staticAbilities
    let acc := if acc then true else c.subFaces.any hasUnboundTokenCreatorSubFace
    if acc then true
    else match c.otherFace with
      | some back => hasUnboundTokenCreatorAux fuel back
      | none => false

private def mapUnboundTokenCreatorSubFace (tr : AstTransform) (sf : SubFace) : SubFace :=
  { sf with
    keywords := sf.keywords.map tr.mapKeywordAbility
    spellAbility := sf.spellAbility.map tr.mapSpellAbility
    activatedAbilities := sf.activatedAbilities.map tr.mapActivatedAbility
    triggeredAbilities := sf.triggeredAbilities.map tr.mapTriggeredAbility
    staticAbilities := sf.staticAbilities.map tr.mapStaticAbility }

private def mapUnboundTokenCreatorAux (tr : AstTransform) : Nat → CardDef → CardDef
  | 0, c => c
  | fuel + 1, c =>
    { c with
      keywords := c.keywords.map tr.mapKeywordAbility
      spellAbility := c.spellAbility.map tr.mapSpellAbility
      activatedAbilities := c.activatedAbilities.map tr.mapActivatedAbility
      triggeredAbilities := c.triggeredAbilities.map tr.mapTriggeredAbility
      staticAbilities := c.staticAbilities.map tr.mapStaticAbility
      subFaces := c.subFaces.map (mapUnboundTokenCreatorSubFace tr)
      otherFace := c.otherFace.map (mapUnboundTokenCreatorAux tr fuel) }

/-- CR 201.5a: Bind unbound `ObjectExpr.tokenCreator none` references in a newly created
token's `CardDef` to the creating permanent's `ObjectId`, preserving any already-bound
`tokenCreator (some existingId)` so copies of the token (both token copies like *Cackling
Counterpart* and non-token copies like *Clone*) continue referring to the original permanent. -/
def bindTokenCreatorId (c : CardDef) : Option ObjectId → CardDef
  | none => c
  | some cid =>
    if !hasUnboundTokenCreatorAux 2 c then c
    else
      let tr : AstTransform := {
        expr := {
          onObjectExpr := fun
            | .tokenCreator none => .tokenCreator (some cid.raw)
            | oe => oe
        }
        onInstr? := fun
          | i@(.create _) => some i
          | _ => none
      }
      mapUnboundTokenCreatorAux tr 2 c

/-- Create one token on the battlefield, running the CR 616.1a–g ETB replacement
loop for the entering token (CR 111.2 / 608.2c / 614.1c). Callers that must let
enters-the-battlefield triggers see the token (amass, recruit) invoke
`afterPermanentEnters` after this returns. -/
def createOneToken (g : Game) (controller : PlayerId) (printed : CardDef)
    (tapped := false) (attacking := false)
    (attackingTarget : Option AttackTarget := none)
    (extraCounters : CounterBag := #[])
    (recordRecent : Bool := false)
    (cause : Option EventCause := none)
    (attachToPlayer : Option PlayerId := none)
    (attachToHost : Option ObjectId := none)
    (isEmbalmed : Bool := false)
    (etbResume? : Option (EtbLoopState × Array ReplacementId) := none) : Game × GameObject :=
  if g.sbaPaused then
    let resolvedAttackTarget : Option AttackTarget :=
      g.resolveEnteringAttackTarget? controller attacking attackingTarget
    let isAttacking := resolvedAttackTarget.isSome
    (g.chainWork
      (.createToken controller printed tapped isAttacking resolvedAttackTarget false extraCounters recordRecent cause 1 attachToPlayer attachToHost isEmbalmed etbResume?),
     noTokenCreated controller printed)
  else if !g.stillInGame controller then
    (g.logMsg "no token is created (CR 800.4b)", noTokenCreated controller printed)
  else if g.tokenProhibited controller printed then
    (g.logMsg s!"{printed.name} token can't enter the battlefield and isn't created (CR 111.5 / 304.4 / 307.4)",
     noTokenCreated controller printed)
  else
    let hadOpenBatch := g.currentBatch.isSome
    let (g, tok) := g.withBatchCoreReturn cause fun g =>
      let printed := bindTokenCreatorId { printed with
        isToken := true
        otherFace := printed.otherFace.map (fun f => { f with isToken := true }) }
        (cause.bind (·.oneShotSourceId?))
      let asOf := g.timestamp
      let newId : ObjectId := ⟨g.nextObjectId⟩
      let ts := g.timestamp + 1
      let resolvedAttackTarget : Option AttackTarget :=
        g.resolveEnteringAttackTarget? controller attacking attackingTarget
      let isAttacking := resolvedAttackTarget.isSome
      let auraHostOk : Bool :=
        match attachToHost with
        | none => true
        | some hid =>
          if !printed.subtypes.contains .aura then true
          else
            match (g.findObject? hid).filter (·.isOnBattlefield) with
            | none => false
            | some host =>
              let probeAura : GameObject := {
                id := newId
                printed := printed
                owner := controller
                controller := some controller
                defaultController := some controller
                zone := .battlefield
                attachedTo := some hid
                timestamp := ts
              }
              g.auraObjCanEnchant host probeAura
      if !auraHostOk then
        (g.logMsg s!"{printed.name} token can't be attached legally and isn't created (CR 303.4i)",
         noTokenCreated controller printed)
      else
      let baseObj : GameObject := {
        id := newId
        printed := printed
        owner := controller
        controller := some controller
        defaultController := some controller
        zone := .battlefield
        attachedTo := attachToHost
        attachedToPlayer := attachToPlayer
        status := {
          tapped := tapped
          summoningSick := true
          attackingTarget := resolvedAttackTarget
          prepared := printed.entersPrepared
          isEmbalmed := isEmbalmed
        }
        timestamp := ts
      }
      let etb :=
        g.applyEtbReplacements baseObj (asOf := asOf) (extraCounters := extraCounters)
          (cause := cause) (nonCastBattlefield := true) (resumeState? := etbResume?)
      match etb.choice? with
      | some (chooser, choices) =>
        (g.promptChooseReplacement chooser choices
          (.createToken controller printed tapped isAttacking resolvedAttackTarget false extraCounters recordRecent cause 1 attachToPlayer attachToHost isEmbalmed etb.etbResume?),
         noTokenCreated controller printed)
      | none =>
        if etb.needsPreEnterDiscards then
          let g := g.consumeReplacementOrder etb.applied
          let resumeTok : WorkStep :=
            .createToken controller printed tapped isAttacking resolvedAttackTarget false extraCounters recordRecent cause 1 attachToPlayer attachToHost isEmbalmed etb.etbResume?
          let discCause := etb.cause.getD (cause.getD (.gameRule .spellCast))
          match g.runAsEntersDiscardsCore controller none etb.discardCardsOnEnter etb.discardKeywordPool #[] discCause resumeTok with
          | (gPaused, none) => (gPaused, noTokenCreated controller printed)
          | (gAfter, some gained) =>
            let newId2 : ObjectId := ⟨gAfter.nextObjectId⟩
            let asOf2 := gAfter.timestamp
            let ts2 := asOf2 + 1
            let baseObj2 := { baseObj with id := newId2, timestamp := ts2 }
            let finalEtbResume? := finalizeEtbResumeWithDiscards etb.etbResume? gained
            let etb2 :=
              gAfter.applyEtbReplacements baseObj2 (asOf := asOf2) (extraCounters := extraCounters)
                (cause := cause) (nonCastBattlefield := true) (resumeState? := finalEtbResume?)
            match etb2.choice? with
            | some (chooser, choices) =>
              (gAfter.promptChooseReplacement chooser choices
                (.createToken controller printed tapped isAttacking resolvedAttackTarget false extraCounters recordRecent cause 1 attachToPlayer attachToHost isEmbalmed etb2.etbResume?),
               noTokenCreated controller printed)
            | none =>
              let gAfter := gAfter.consumeReplacementOrder etb2.applied
              createOneTokenCommit gAfter controller printed newId2 etb2 recordRecent
        else
          let g := g.consumeReplacementOrder etb.applied
          createOneTokenCommit g controller printed newId etb recordRecent
    if !hadOpenBatch && g.currentBatch.isNone && !g.queuedLinkedExile.isEmpty then
      (g.flushQueuedLinkedExile, tok)
    else (g, tok)

/-- A 0/0 black Army creature token of the given subtype (amass). -/
def armyToken (subtype : CardSubtype) : CardDef := {
  name := s!"{subtype} Army"
  types := #[.creature]
  subtypes := #[subtype, .army]
  power := some (.fixed 0)
  toughness := some (.fixed 0)
  colorIndicator := some (ColorSet.singleton .black)
  isToken := true
}

/-- A 0/0 black Goblin Army creature token (amass Goblins). -/
def goblinArmyToken : CardDef := armyToken .goblin

/-- A 0/0 black Orc Army creature token (amass Orcs). -/
def orcArmyToken : CardDef := armyToken .orc

/-- A 0/0 black Zombie Army creature token (amass Zombies). -/
def zombieArmyToken : CardDef := armyToken .zombie

/-- A Food token (CR 111.10b). -/
def foodToken : CardDef := {
  name := "Food"
  types := #[.artifact]
  subtypes := #[.food]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf, .sacrifice (.exact 1) .self]
    effect := Effect.gainLife 3
  }]
  isToken := true
}

def wolfToken : CardDef :=
  creatureToken "Wolf" #[.wolf] 2 2 (some .green)

def dwarfToken : CardDef :=
  creatureToken "Dwarf" #[.dwarf] 2 2 (some .red)

def bearToken : CardDef :=
  creatureToken "Bear" #[.bear] 2 2 (some .green)

def elfToken : CardDef :=
  creatureToken "Elf" #[.elf] 1 1 (some .green)

/-- A 6/6 red Dragon creature token with flying. -/
def dragonToken : CardDef :=
  creatureToken "Dragon" #[.dragon] 6 6 (some .red) #[Keyword.flying]

/-- A Clue artifact token (CR 111.10f). -/
def clueToken : CardDef := {
  name := "Clue"
  types := #[.artifact]
  subtypes := #[.clue]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
    effect := Effect.abilityDraw 1
  }]
  isToken := true
}

/-- A Blood token (CR 111.10g): colorless Blood artifact token with
`"{1}, {T}, Discard a card, Sacrifice this token: Draw a card."`. -/
def bloodToken : CardDef := {
  name := "Blood"
  types := #[.artifact]
  subtypes := #[.blood]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[
      .mana (ManaCost.ofGeneric 1), .tapSelf,
      .discard (.exact 1) .hand, .sacrifice (.exact 1) .self
    ]
    effect := Effect.abilityDraw 1
  }]
  isToken := true
}

/-- A 1/1 white Soldier creature token. -/
def soldier11whiteToken : CardDef :=
  creatureToken "Soldier" #[.soldier] 1 1 (some .white)

/-- A predefined Vibranium artifact token (MSH). Indestructible; `{T}: Add {C}`
that cannot be spent to cast a nonartifact spell. -/
def vibraniumToken : CardDef := {
  name := "Vibranium"
  types := #[.artifact]
  subtypes := #[.vibranium]
  keywords := #[Keyword.indestructible]
  activatedAbilities := #[ActivatedAbility.manaSimple .colorless (some .cantNonartifact)]
  isToken := true
}

/-- A red and green Heartwood artifact token. `{T}: Add {R} or {G}`. -/
def heartwoodToken : CardDef := {
  name := "Heartwood"
  types := #[.artifact]
  subtypes := #[.heartwood]
  colorIndicator := some ((ColorSet.singleton .red).insert .green)
  activatedAbilities := #[ActivatedAbility.manaAbility
    (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1))]
  isToken := true
}

/-- A blue Jace planeswalker token with loyalty 0, `[-1]: Surveil 1`, and
`[-3]: Draw a card` (Reality Fracture). -/
def jacePlaneswalkerToken : CardDef := {
  name := "Jace"
  types := #[.planeswalker]
  subtypes := #[.jace]
  colorIndicator := some (ColorSet.singleton .blue)
  loyalty := some 0
  isToken := true
  activatedAbilities := #[
    { cost := CostSpec.ofLoyalty (.minus 1)
      effect := { body := .player (.surveil .you (.const 1)) } },
    { cost := CostSpec.ofLoyalty (.minus 3)
      effect := { body := Instruction.drawFixed 1 .you } }]
}

/-- A 1/1 colorless Sculpture Treasure artifact creature token. -/
def sculptureToken : CardDef :=
  { creatureToken "Sculpture" #[.sculpture, .treasure] 1 1 none
      (types := #[.artifact, .creature]) with
    activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] }

/-- A 2/2 white Cat Soldier creature token named Ajani's Pridemate. -/
def pridemateToken : CardDef :=
  { creatureToken "Ajani's Pridemate" #[.cat, .soldier] 2 2 (some .white) with
    triggeredAbilities := #[TriggeredAbility.onGainLifePlusOne] }

/-- A Powerstone artifact token (CR 111.10h). `{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.` -/
def powerstoneToken : CardDef := {
  name := "Powerstone"
  types := #[.artifact]
  subtypes := #[.powerstone]
  activatedAbilities := #[ActivatedAbility.manaSimple .colorless (some .cantNonartifact)]
  isToken := true
}

/-- A Shard enchantment token (CR 111.10 / Niko, Light of Hope).
`"{2}, Sacrifice this token: Scry 1, then draw a card."` -/
def shardToken : CardDef := {
  name := "Shard"
  types := #[.enchantment]
  subtypes := #[.shard]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
    effect := { body := .seq #[.player (.scry .you (.const 1)), Instruction.drawFixed 1 .you] }
  }]
  isToken := true
}

/-- Realize a named Oracle-card token (CR 111.11 / MBC), delegating to
`NamedCardToken.toCardDef` as the single source of truth. -/
def namedCardTokenPrinted : NamedCardToken → CardDef :=
  NamedCardToken.toCardDef

/-- Realize a CR 111.10a–x predefined token into its printed `CardDef`. -/
def predefinedTokenPrinted : PredefinedToken → CardDef
  | .treasure => treasureToken
  | .gold => goldToken
  | .walker => walkerToken
  | .food => foodToken
  | .clue => clueToken
  | .blood => bloodToken
  | .powerstone => powerstoneToken
  | .incubator => {
      name := "Incubator"
      types := #[.artifact]
      subtypes := #[.incubator]
      isToken := true
      otherFace := some {
        name := "Phyrexian Token"
        types := #[.artifact, .creature]
        subtypes := #[.phyrexian]
        power := some (.fixed 0)
        toughness := some (.fixed 0)
        isToken := true }
      activatedAbilities := #[
        { effect := { body := .permanent (.transform .this) }
          cost := CostSpec.ofGeneric 2 } ] }
  | .map => {
      name := "Map"
      types := #[.artifact]
      subtypes := #[.map]
      isToken := true
      activatedAbilities := #[
        { effect := {
            targets := .creatureYouControl
            body := .player (.explore (.target 0))
          }
          cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self]
          timing := .sorcery } ] }
  | .junk => {
      name := "Junk"
      types := #[.artifact]
      subtypes := #[.junk]
      isToken := true
      activatedAbilities := #[
        { effect := {
            body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile {
              grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true }
            }
          }
          cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
          timing := .sorcery } ] }
  | .lander => {
      name := "Lander"
      types := #[.artifact]
      subtypes := #[.lander]
      isToken := true
      activatedAbilities := #[
        { effect := Effect.searchBasicLandTapped
          cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf, .sacrifice (.exact 1) .self] } ] }
  | .mutagen => {
      name := "Mutagen"
      types := #[.artifact]
      subtypes := #[.mutagen]
      isToken := true
      activatedAbilities := #[
        { effect := {
            targets := .creature
            body := Instruction.putCounters (.target 0) .plusOnePlusOne (.const 1)
          }
          cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self]
          timing := .sorcery } ] }
  | .vibranium => vibraniumToken
  | .heartwood => heartwoodToken
  | .shard => shardToken
  | .monsterRole => {
      name := "Monster"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.all #[
          .modifyPT (.const 1) (.const 1),
          .grantKeywords #[.simple .trample]
        ])
      ]
    }
  | .royalRole => {
      name := "Royal"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.all #[
          .modifyPT (.const 1) (.const 1),
          .grantKeywords #[.ward (CostSpec.ofItem (.mana (ManaCost.ofGeneric 1)))]
        ])
      ]
    }
  | .cursedRole => {
      name := "Cursed"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.setBasePT (some (.const 1)) (some (.const 1)))
      ]
    }
  | .sorcererRole => {
      name := "Sorcerer"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.all #[
          .modifyPT (.const 1) (.const 1),
          .grantTriggered #[{
            word := .whenever
            pattern := .thisAttacks
            effect := { body := .player (.scry .you (.const 1)) }
          }]
        ])
      ]
    }
  | .wickedRole => {
      name := "Wicked"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.modifyPT (.const 1) (.const 1))
      ]
      triggeredAbilities := #[{
        word := .when
        pattern := .thisDies
        effect := { body := .life (.lose .opponents (.const 1)) }
      }]
    }
  | .virtuousRole => {
      name := "Virtuous"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.modifyPT
          (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .enchantment, .controlledBy .you])))
          (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .enchantment, .controlledBy .you]))))
      ]
    }
  | .youngHeroRole => {
      name := "Young Hero"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.grantTriggered #[{
          word := .whenever
          pattern := .thisAttacks
          interveningIf? := some (.forAll .this (.stat .toughness .le (.const 3) false))
          effect := { body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) }
        }])
      ]
    }
  | .questingRole => {
      name := "Questing"
      types := #[.enchantment]
      subtypes := #[.aura, .role]
      isToken := true
      staticAbilities := #[
        .enchantRestriction { domain := .object .battlefield (.hasType .creature) },
        .continuous none .enchantedCreature (.all #[
          .grantKeywords #[.simple .vigilance, .simple .deathtouch, .simple .haste],
          .grantStatic #[
            .ruleModifying none (.combat (.cantBeBlockedBy .self (.all #[.hasType .creature, .stat .power .le (.const 2) false]))),
            .ruleModifying none (.game (.damageCantBePrevented true (some (.all #[.hasType .creature, .controlledBy .you]))))
          ],
          .grantTriggered #[{
            word := .whenever
            pattern := .damageDealt (.sameAs .this) (.player .opponent) true
            effect := {
              targets := TargetSpec.single {
                domain := .object .battlefield (.all #[.hasType .planeswalker, .controlledBy (.ofExpr (.triggerPlayer .damagedPlayer))])
              }
              body := .damage (.deal .this (.targetSlot 0) .eventAmount {})
            }
          }]
        ])
      ]
    }

/-- Shared `CardDef` builder for `CustomTokenSpec` given already-evaluated power
and toughness (CR 111.3 / 111.4 / 111.11), preserving all granted `s.abilities`. -/
def buildCustomTokenPrinted (s : CustomTokenSpec) (pw tg : Option Int) : CardDef :=
  let defaultName :=
    if s.subtypes == #[.sculpture, .treasure] then "Sculpture"
    else String.intercalate " " (s.subtypes.toList.map CardSubtype.englishName)
  let base : CardDef := {
    name := s.name?.getD defaultName
    supertypes := s.supertypes
    types := s.types
    subtypes := s.subtypes
    power := pw.map .fixed
    toughness := tg.map .fixed
    loyalty := s.loyalty?
    colorIndicator := if s.colors.isColorless then none else some s.colors
    keywords := s.keywords
    isToken := true
  }
  s.abilities.foldl applyGrantedAbility base

/-- Realize a context-independent `CustomTokenSpec` into its printed `CardDef`
(CR 111.3 / 111.4 / 111.11). Returns `none` when `power?` or `toughness?` requires
live game state (use `Game.resolveTokenPrinted?` in that case). -/
def customTokenPrinted? (s : CustomTokenSpec) (x : Nat := 0) : Option CardDef :=
  let evalOpt : Option ValueExpr → Option (Option Int)
    | none => some none
    | some v => (v.evalConst? x).map some
  match evalOpt s.power?, evalOpt s.toughness? with
  | some pw, some tg => some (buildCustomTokenPrinted s pw tg)
  | _, _ => none

/-- Realize a `CustomTokenSpec` into its printed `CardDef` in `(g, env)`
(CR 111.3 / 111.4 / 111.11), evaluating `ValueExpr` power/toughness dynamically. -/
def resolveCustomTokenPrinted (g : Game) (env : EvalEnv) (s : CustomTokenSpec) : CardDef :=
  buildCustomTokenPrinted s
    (s.power?.map (EvalExpr.evalValue g env))
    (s.toughness?.map (EvalExpr.evalValue g env))

/-- Apply CR 111.5 / 304.4 / 307.4 instant/sorcery filtering and CR 707.9
`CopyModification`s to copied characteristics `cv`. -/
def finalizeCopyTokenPrinted (cv : CardDef) (mods : Array CopyModification)
    (origPT? : Option (Int × Int) := none) :
    Option CardDef :=
  -- CR 111.5: no token is created if the effect would create a token that is a
  -- copy of an instant or sorcery card, or a token with instant/sorcery types
  -- (CR 304.4 / 307.4).
  if cardFaceIsInstantOrSorcery cv then none
  else
    let copied : CardDef := { cv with isToken := true }
    let modified := mods.foldl (fun c m => applyCopyModification c m none origPT?) copied
    if cardFaceIsInstantOrSorcery modified then none
    else some modified

/-- Realize a CR 111.10 predefined token with optional characteristic
modifications/additions (`mods`), preserving `isToken := true` and enforcing
CR 111.5 / 304.4 / 307.4 instant/sorcery filtering. -/
def finalizePredefinedTokenPrinted (kind : PredefinedToken)
    (mods : Array CopyModification := #[]) : Option CardDef :=
  let base := predefinedTokenPrinted kind
  if mods.isEmpty then some base
  else
    let origPT? :=
      match base.powerValue, base.toughnessValue with
      | some p, some t => some (p, t)
      | _, _ => none
    let modified :=
      { mods.foldl (fun c m => applyCopyModification c m none origPT?) base with
        isToken := true }
    if cardFaceIsInstantOrSorcery modified then none
    else some modified

/-- Resolve a `TokenSpec` produced by a token-creation replacement effect
(`.replaceTokens` / `.extraTokenWith` / `.replaceTokensWithSet`) into its printed
`CardDef`, returning `none` when CR 111.5 / 304.4 / 307.4 prohibit creating an
instant/sorcery token or when a `.copyOf` reference has no object (CR 111.12). -/
def resolveReplacementTokenCard? (g : Game) (env : EvalEnv) (tok : TokenSpec) : Option CardDef :=
  match tok with
  | .predefined p mods => finalizePredefinedTokenPrinted p mods
  | .custom s =>
    let printed := resolveCustomTokenPrinted g env s
    if cardFaceIsInstantOrSorcery printed then none else some printed
  | .namedCard nc => some (namedCardTokenPrinted nc)
  | .copyOf ref mods =>
    match (EvalExpr.evalObjects g env ref).toList with
    | ObjectView.live src :: _ =>
      let cv := g.copiableValues src
      finalizeCopyTokenPrinted cv mods (some (g.power src, g.toughness src))
    | ObjectView.lki eo :: _ =>
      let cv := eo.copiable.getD eo.toCardDef
      let pt? := match eo.power, eo.toughness with | some p, some t => some (p, t) | _, _ => none
      finalizeCopyTokenPrinted cv mods pt?
    | [] => none

/-- Synthetic off-battlefield token probe reflecting active wildcard
`entersAsCopy` replacements so `replaceTokenCreationChoice` evaluates the created
token's own template and changeling subtypes without pulling in battlefield-scoped
Layer 1–6 effects on permanents `controller` already controls (Draconic Visitor
ruling 782). -/
def tokenBatchProbe (g : Game) (controller : PlayerId) (printed : CardDef) : GameObject :=
  let initPrinted := { printed with
    isToken := true
    otherFace := printed.otherFace.map (fun f => { f with isToken := true }) }
  let effPrinted := g.activeEffects.foldl (fun cur (_, eff) =>
    match eff with
    | .replacement spec d =>
      if !g.durationActive d then cur
      else
        match spec.kind with
        | .entersAsCopy tid template =>
          if tid.isNone then
            { template with
              isToken := true
              otherFace := template.otherFace.map (fun f => { f with isToken := true }) }
          else cur
        | _ => cur
    | _ => cur) initPrinted
  { id := noSourceSentinelId
    printed := effPrinted
    owner := controller
    zone := .command }

/-- True if a proposed token creation probed as `probe` under `controller` watches
`.wouldCreateToken`. -/
private def tokenProbeWatchesCreation (g : Game) (controller : PlayerId) (probe : GameObject) : Bool :=
  let proposed := GameEvent.created g.turnNumber controller {
    controller := some controller, owner := controller, zone := .battlefield, token := true
    types := g.types probe
    subtypes := g.subtypes probe
    changeling := KeywordAbility.hasChangeling (g.currentKeywords probe) }
    (cause := .oneShotEffect none none (some controller))
  proposed.watches .wouldCreateToken

/-- Expand multi-count `ProposedTokenBatch`es into single-token (`count := 1`)
batches in order. -/
def expandTokenBatches (batches : Array ProposedTokenBatch) : Array ProposedTokenBatch := Id.run do
  let mut out : Array ProposedTokenBatch := #[]
  for b in batches do
    for _ in [0:b.count] do
      out := out.push { b with count := 1 }
  return out

/-- Run the CR 616.1 replacement loop across a combined proposed token-creation
instruction `initialBatches` (CR 608.2c / 614.1a / 614.5 / 614.6 / 616.1),
returning `(batches, applied, choice?)`.
Handles:
- Bilbo, Fellow Conspirator & generic `.extraTokenWith` (`foodAlsoCreatesTreasure` / `.createExtraTokenWithFood`)
- Draconic Visitor & generic `.replaceTokens` (`artifactTokensBecomeDragons` / `.artifactTokensBecome`, rulings 780–782)
- Bard, King of Dale & generic `.multiplyTokens` (`tokenDoubling` / `.multiplyTokenCreation`, rulings 180 / 190)
- Active `ContinuousEffect.replacement` specs for token creation. -/
def replaceTokenBatchesChoice (g : Game) (initialBatches : Array ProposedTokenBatch)
    (applied : Array ReplacementId := #[])
    (applyFoodBonus : Bool := true)
    (includeKindReplacements : Bool := true)
    (includeMultiplier : Bool := true) :
    Array ProposedTokenBatch × Array ReplacementId × Option (PlayerId × Array ReplacementId) := Id.run do
  let nonEmpty := initialBatches.filter (·.count > 0)
  let some firstBatch := nonEmpty[0]? | return (#[], applied, none)
  if !applyFoodBonus then
    return (nonEmpty, applied, none)
  let ctrl := firstBatch.controller
  let preBatchPermOk (o : GameObject) : Bool :=
    g.currentBatch.isNone ||
      g.openBatch.objects.any (fun pre => pre.id == o.id && pre.isOnBattlefield)
  let cmdActive := (g.zoneObjects .command).filter fun o => isCommandActiveCard o (g.baseCard o)
  let bfPerms := g.battlefield.filter preBatchPermOk ++ cmdActive
  let res :=
    g.runReplacementLoop nonEmpty
      (fun batches curApplied _ =>
        let probed := batches.map (fun b => (b, g.tokenBatchProbe b.controller b.printed))
        let anyWatch := probed.any (fun (b, pr) => g.tokenProbeWatchesCreation b.controller pr)
        if !anyWatch then (batches, #[])
        else Id.run do
          let hasFood := probed.any (fun (_, pr) => g.hasSubtype pr .food)
          let hasArtifact := probed.any (fun (_, pr) => g.isArtifact pr)
          let mut specs : Array ReplacementSpec := #[]
          for o in bfPerms do
            let oCtrl := (g.controllerOf o).getD o.owner
            let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
            let mut abIdx : Nat := 0
            for ab in g.staticAbilities o do
              match ab with
              | .replacement cond? spec =>
                if cond?.all (EvalExpr.evalCondition g env) then
                  let mut spIdx : Nat := 0
                  for sp in spec.flatten do
                    let replAbIdx := abIdx * 16 + spIdx
                    match sp with
                    | .extraTokenWith who triggerPred extraTok extraCount perEvent =>
                      if includeKindReplacements && extraCount > 0 &&
                          EvalExpr.matchesPlayerFilter g env who ctrl then
                        let matchesBatch :=
                          if triggerPred == .hasSubtype (.literal .food) then hasFood
                          else if triggerPred == .anyObject then true
                          else probed.any fun (_, pr) =>
                            EvalExpr.evalObjectPred g env (.live pr) triggerPred
                        if matchesBatch then
                          match g.resolveReplacementTokenCard? env extraTok with
                          | some extraCard =>
                            if !g.tokenProhibited ctrl extraCard then
                              specs := specs.push {
                                id := { kind := .foodAlsoCreatesTreasure, object := some o.id, abilityIdx := replAbIdx }
                                source := some o.id
                                controller := some oCtrl
                                affectedPlayer := ctrl
                                kind := .createExtraTokenWithFood ctrl extraCard extraCount triggerPred perEvent
                              }
                          | none => pure ()
                    | .replaceTokens who fromPred toTok optional firstTimeEachTurn =>
                      let firstTimeOk :=
                        if !firstTimeEachTurn then true
                        else
                          let (lo, hi) := g.turnEventRange g.turnNumber
                          !GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
                            match e.change with
                            | .rules (.zone (.created obj c)) =>
                              obj.token && obj.controller.getD c == ctrl
                            | _ => false) lo hi
                      if includeKindReplacements && firstTimeOk && EvalExpr.matchesPlayerFilter g env who ctrl then
                        let matchesBatch :=
                          if fromPred == .hasType .artifact then hasArtifact
                          else if fromPred == .anyObject then true
                          else probed.any fun (_, pr) =>
                            EvalExpr.evalObjectPred g env (.live pr) fromPred
                        if matchesBatch then
                          let newCard :=
                            (g.resolveReplacementTokenCard? env toTok).getD prohibitedReplacementToken
                          let kindId : ReplacementEffectKind :=
                            if fromPred == .hasType .artifact then .artifactTokensBecomeDragons
                            else .artifactTokensBecome
                          let acceptId : ReplacementId := { kind := kindId, object := some o.id, abilityIdx := replAbIdx }
                          let declineId : ReplacementId := { kind := .declineReplaceTokens, object := some o.id, abilityIdx := replAbIdx }
                          if optional then
                            if !curApplied.contains acceptId && !curApplied.contains declineId then
                              specs := specs.push {
                                id := declineId
                                source := some o.id
                                controller := some oCtrl
                                affectedPlayer := ctrl
                                kind := .declineReplaceTokens ctrl
                              }
                              specs := specs.push {
                                id := acceptId
                                source := some o.id
                                controller := some oCtrl
                                affectedPlayer := ctrl
                                kind := .artifactTokensBecome ctrl newCard fromPred
                              }
                          else
                            specs := specs.push {
                              id := acceptId
                              source := some o.id
                              controller := some oCtrl
                              affectedPlayer := ctrl
                              kind := .artifactTokensBecome ctrl newCard fromPred
                            }
                    | .replaceTokensWithSet who fromPred toTokens =>
                      if includeKindReplacements && !toTokens.isEmpty &&
                          EvalExpr.matchesPlayerFilter g env who ctrl then
                        let matchesBatch :=
                          if fromPred == .anyObject then true
                          else probed.any fun (_, pr) =>
                            EvalExpr.evalObjectPred g env (.live pr) fromPred
                        if matchesBatch then
                          let repCards := toTokens.filterMap fun tok =>
                            (g.resolveReplacementTokenCard? env tok).filter (!g.tokenProhibited ctrl ·)
                          specs := specs.push {
                            id := { kind := .academyManufactor, object := some o.id, abilityIdx := replAbIdx }
                            source := some o.id
                            controller := some oCtrl
                            affectedPlayer := ctrl
                            kind := .replaceTokensWithSet ctrl fromPred repCards
                          }
                    | .multiplyTokens who factor _ tokenPred? =>
                      let predMatches :=
                        tokenPred?.all fun tp =>
                          probed.any fun (_, pr) =>
                            EvalExpr.evalObjectPred g env (.live pr) tp
                      if includeMultiplier && factor > 1 && predMatches &&
                          EvalExpr.matchesPlayerFilter g env who ctrl then
                        specs := specs.push {
                          id := { kind := .tokenDoubling, object := some o.id, abilityIdx := replAbIdx }
                          source := some o.id
                          controller := some oCtrl
                          affectedPlayer := ctrl
                          kind := .multiplyTokenCreation ctrl factor tokenPred?
                        }
                    | .replaceTokensWithChosenCreatureCopy who excludeSelf firstTimeEachTurn duringYourTurnOnly =>
                      if includeKindReplacements && EvalExpr.matchesPlayerFilter g env who ctrl &&
                          (!duringYourTurnOnly || g.isOnActiveTeam oCtrl) then
                        let (lo, hi) := g.turnEventRange g.turnNumber
                        let firstTimeOk :=
                          !firstTimeEachTurn ||
                            (!GameEvent.hasCreatedTokenThisTurn g.events g.turnNumber ctrl lo hi &&
                              !GameEvent.hasUsedTokenReplacementThisTurn g.events g.turnNumber ctrl o.id lo hi)
                        let alreadyAppliedHere :=
                          curApplied.any fun rid =>
                            rid.object == some o.id && rid.abilityIdx == replAbIdx &&
                              (rid.kind == .declineReplaceTokens ||
                                match rid.kind with
                                | .replaceTokensWithChosenCreatureCopy _ => true
                                | _ => false)
                        if firstTimeOk && !alreadyAppliedHere then
                          let cands := g.battlefield.filter fun c =>
                            g.isCreature c && (!excludeSelf || c.id != o.id)
                          if !cands.isEmpty then
                            specs := specs.push {
                              id := { kind := .declineReplaceTokens, object := some o.id, abilityIdx := replAbIdx }
                              source := some o.id
                              controller := some oCtrl
                              affectedPlayer := ctrl
                              kind := .declineReplaceTokens ctrl
                            }
                            for c in cands do
                              specs := specs.push {
                                id := { kind := .replaceTokensWithChosenCreatureCopy c.id, object := some o.id, abilityIdx := replAbIdx }
                                source := some o.id
                                controller := some oCtrl
                                affectedPlayer := ctrl
                                kind := .replaceTokensWithChosenCreatureCopy ctrl c.id
                              }
                    | _ => pure ()
                    spIdx := spIdx + 1
              | _ => pure ()
              abIdx := abIdx + 1
          for (_, eff) in g.activeEffects do
            match eff with
            | .replacement spec d =>
              if g.durationActive d then
                match spec.kind with
                | .createExtraTokenWithFood p extraCard extraCount triggerPred _ =>
                  let matchesBatch :=
                    if triggerPred == .hasSubtype (.literal .food) then hasFood
                    else probed.any fun (_, pr) =>
                      EvalExpr.evalObjectPred g { controller := ctrl, sourceId := spec.source } (.live pr) triggerPred
                  if includeKindReplacements && extraCount > 0 && p == ctrl && matchesBatch &&
                      !g.tokenProhibited ctrl extraCard then
                    specs := specs.push { spec with affectedPlayer := ctrl }
                | .artifactTokensBecome p _ fromPred =>
                  let matchesBatch :=
                    if fromPred == .hasType .artifact then hasArtifact
                    else if fromPred == .anyObject then true
                    else probed.any fun (_, pr) =>
                      EvalExpr.evalObjectPred g { controller := ctrl, sourceId := spec.source } (.live pr) fromPred
                  if includeKindReplacements && p == ctrl && matchesBatch then
                    specs := specs.push { spec with affectedPlayer := ctrl }
                | .replaceTokensWithSet p fromPred _ =>
                  let matchesBatch :=
                    if fromPred == .anyObject then true
                    else probed.any fun (_, pr) =>
                      EvalExpr.evalObjectPred g { controller := ctrl, sourceId := spec.source } (.live pr) fromPred
                  if includeKindReplacements && p == ctrl && matchesBatch then
                    specs := specs.push { spec with affectedPlayer := ctrl }
                | .multiplyTokenCreation p _ tokenPred? =>
                  let predMatches :=
                    tokenPred?.all fun tp =>
                      probed.any fun (_, pr) =>
                        EvalExpr.evalObjectPred g { controller := spec.controller.getD ctrl, sourceId := spec.source } (.live pr) tp
                  if includeMultiplier && p == ctrl && predMatches then
                    specs := specs.push { spec with affectedPlayer := ctrl }
                | _ => pure ()
            | _ => pure ()
          return (batches, specs.map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, s)))
      (fun batches chosen spec =>
        match spec.kind with
        | .createExtraTokenWithFood specPlayer extraCard extraCount triggerPred perEvent => Id.run do
          let mut updated : Array ProposedTokenBatch := #[]
          let mut bonuses : Array ProposedTokenBatch := #[]
          if perEvent then
            -- CR 614.6 / Peregrin Took / Tippy-Toe / Stridehangar Automaton:
            -- `"If you would create one or more [matching] tokens, instead create those tokens
            -- plus an additional [token]"` adds `extraCount` bonus tokens once for the whole
            -- token-creation event, not scaled by batch count.
            let mut bonusAdded := false
            for b in batches do
              let matchesB :=
                b.controller == specPlayer &&
                (triggerPred == .anyObject ||
                  let pr := g.tokenBatchProbe b.controller b.printed
                  if triggerPred == .hasSubtype (.literal .food) then g.hasSubtype pr .food
                  else EvalExpr.evalObjectPred g { controller := b.controller, sourceId := spec.source } (.live pr) triggerPred)
              if matchesB then
                let c' := g.wrapReplacedCause chosen.id b.cause (some b.controller)
                updated := updated.push { b with cause := c' }
                if !bonusAdded && extraCount > 0 && b.count > 0 &&
                    !g.tokenProhibited b.controller extraCard then
                  bonusAdded := true
                  bonuses := bonuses.push {
                    controller := b.controller
                    printed := extraCard
                    count := extraCount
                    tapped := b.tapped
                    attacking := b.attacking
                    attackingTarget := b.attackingTarget
                    extraCounters := b.extraCounters
                    cause := c'
                    isBonus := true
                  }
              else
                updated := updated.push b
          else
            -- Per-token scaling (e.g. Chatterfang "plus that many 1/1 green Squirrel creature tokens",
            -- BLC rulings 9514/9619/9662, and Bilbo "If you would create a Food token...").
            for b in batches do
              let pr := g.tokenBatchProbe b.controller b.printed
              let matchesB :=
                b.controller == specPlayer &&
                (triggerPred == .anyObject ||
                  if triggerPred == .hasSubtype (.literal .food) then g.hasSubtype pr .food
                  else EvalExpr.evalObjectPred g { controller := b.controller, sourceId := spec.source } (.live pr) triggerPred)
              if matchesB then
                let c' := g.wrapReplacedCause chosen.id b.cause (some b.controller)
                updated := updated.push { b with cause := c' }
                if extraCount > 0 && !g.tokenProhibited b.controller extraCard then
                  bonuses := bonuses.push {
                    controller := b.controller
                    printed := extraCard
                    count := b.count * extraCount
                    tapped := b.tapped
                    attacking := b.attacking
                    attackingTarget := b.attackingTarget
                    extraCounters := b.extraCounters
                    cause := c'
                    isBonus := true
                  }
              else
                updated := updated.push b
          return (updated ++ bonuses, #[], false)
        | .artifactTokensBecome _ newCard fromPred =>
          let nextBatches := batches.filterMap (fun b =>
            let pr := g.tokenBatchProbe b.controller b.printed
            let matchesB :=
              if fromPred == .hasType .artifact then g.isArtifact pr
              else if fromPred == .anyObject then true
              else EvalExpr.evalObjectPred g { controller := b.controller, sourceId := spec.source } (.live pr) fromPred
            if matchesB then
              if g.tokenProhibited b.controller newCard then none
              else
                let keepAttachPlayer := if newCard.subtypes.contains .aura then b.attachToPlayer else none
                let keepAttachHost := if newCard.subtypes.contains .aura then b.attachToHost else none
                some { b with
                  printed := newCard
                  attachToPlayer := keepAttachPlayer
                  attachToHost := keepAttachHost
                  cause := g.wrapReplacedCause chosen.id b.cause (some b.controller) }
            else some b)
          (nextBatches, #[], false)
        | .replaceTokensWithSet specPlayer fromPred repCards => Id.run do
          let mut nextBatches : Array ProposedTokenBatch := #[]
          for b in batches do
            let pr := g.tokenBatchProbe b.controller b.printed
            let matchesB :=
              b.controller == specPlayer &&
              (fromPred == .anyObject ||
                EvalExpr.evalObjectPred g { controller := b.controller, sourceId := spec.source } (.live pr) fromPred)
            if matchesB && b.count > 0 then
              let c' := g.wrapReplacedCause chosen.id b.cause (some b.controller)
              for rc in repCards do
                if !g.tokenProhibited b.controller rc then
                  let keepAttachPlayer := if rc.subtypes.contains .aura then b.attachToPlayer else none
                  let keepAttachHost := if rc.subtypes.contains .aura then b.attachToHost else none
                  nextBatches := nextBatches.push {
                    b with
                    printed := rc
                    attachToPlayer := keepAttachPlayer
                    attachToHost := keepAttachHost
                    cause := c'
                  }
            else
              nextBatches := nextBatches.push b
          return (nextBatches, #[], false)
        | .declineReplaceTokens _ =>
          let extraApplied : Array ReplacementId :=
            match chosen.id.object with
            | some oid =>
              #[{ kind := .artifactTokensBecome, object := some oid, abilityIdx := chosen.id.abilityIdx },
                { kind := .artifactTokensBecomeDragons, object := some oid, abilityIdx := chosen.id.abilityIdx }]
            | none => #[]
          (batches, extraApplied, false)
        | .replaceTokensWithChosenCreatureCopy specPlayer targetId =>
          let copyCard? : Option CardDef :=
            (g.findObject? targetId).map fun tgt =>
              let cv := g.copiableValues tgt
              { cv with isToken := true, otherFace := cv.otherFace.map (fun f => { f with isToken := true }) }
          let nextBatches :=
            match copyCard? with
            | none => batches
            | some newCard =>
              batches.filterMap fun b =>
                if b.controller == specPlayer then
                  if g.tokenProhibited b.controller newCard then none
                  else
                    let keepAttachPlayer := if newCard.subtypes.contains .aura then b.attachToPlayer else none
                    let keepAttachHost := if newCard.subtypes.contains .aura then b.attachToHost else none
                    some { b with
                      printed := newCard
                      attachToPlayer := keepAttachPlayer
                      attachToHost := keepAttachHost
                      cause := g.wrapReplacedCause chosen.id b.cause (some b.controller) }
                else some b
          (nextBatches, #[], false)
        | .multiplyTokenCreation _ factor tokenPred? =>
          let envM : EvalEnv := { controller := spec.controller.getD ctrl, sourceId := spec.source }
          (batches.map (fun b =>
            let matchesB :=
              tokenPred?.all fun tp =>
                EvalExpr.evalObjectPred g envM (.live (g.tokenBatchProbe b.controller b.printed)) tp
            if matchesB then
              { b with
                count := b.count * factor
                cause := g.wrapReplacedCause chosen.id b.cause (some b.controller) }
            else b), #[], false)
        | _ => (batches, #[], false))
      (applied := applied) (maxSteps := 32)
  return (res.state, res.applied, res.choice?)

/-- Run the CR 616.1 replacement loop on a proposed token-creation batch
(CR 614.1a / 614.5 / 614.6 / 616.1), returning `(batches, applied, choice?)`. -/
def replaceTokenCreationChoice (g : Game) (initial : ProposedTokenBatch)
    (applied : Array ReplacementId := #[])
    (includeKindReplacements : Bool := true)
    (includeMultiplier : Bool := true) :
    Array ProposedTokenBatch × Array ReplacementId × Option (PlayerId × Array ReplacementId) :=
  if initial.count == 0 then (#[], applied, none)
  else
    g.replaceTokenBatchesChoice #[initial] (applied := applied)
      (includeKindReplacements := includeKindReplacements)
      (includeMultiplier := includeMultiplier)

/-- Create each single-token batch in `batches`, stopping if an ETB replacement
choice opens so the remaining batches can resume after the choice is answered. -/
def createTokenBatches (g : Game) (batches : Array ProposedTokenBatch)
    (attacking : Bool := false) (attackingTarget : Option AttackTarget := none)
    (extraCounters : CounterBag := #[])
    (recordRecent : Bool := false)
    (cause : Option EventCause := none) : Game × GameObject :=
  let hadOpenBatch := g.currentBatch.isSome
  let (g, tok) := g.withBatchCoreReturn cause fun g => Id.run do
    let mut g := g
    let mut last : Option GameObject := none
    for h : i in [0:batches.size] do
      let b := batches[i]'h.upper
      let isPrimary :=
        !b.isBonus && b.attacking == attacking && b.attackingTarget == attackingTarget &&
          b.extraCounters == extraCounters
      let (g', obj) := g.createOneToken b.controller b.printed (tapped := b.tapped)
        (attacking := b.attacking)
        (attackingTarget := b.attackingTarget)
        (extraCounters := b.extraCounters) (recordRecent := recordRecent)
        (cause := b.cause) (attachToPlayer := b.attachToPlayer)
        (attachToHost := b.attachToHost) (isEmbalmed := b.isEmbalmed)
      g := g'
      if obj.zone == .battlefield then
        if isPrimary then
          last := some obj
        else if last.isNone then
          last := some obj
      if g.sbaPaused then
        let rem := batches.extract (i + 1) batches.size
        if !rem.isEmpty then
          g := g.chainWork
            (.createTokenBatches rem attacking attackingTarget extraCounters recordRecent cause)
        return (g, obj)
    match last with
    | some obj => (g, (g.findObject? obj.id).getD obj)
    | none =>
      let fallbackCtrl := (batches[0]?.map (·.controller)).getD g.activePlayer
      let fallbackCard := (batches[0]?.map (·.printed)).getD { name := "", types := #[], isToken := true }
      (g, noTokenCreated fallbackCtrl fallbackCard)
  if !hadOpenBatch && g.currentBatch.isNone && !g.queuedLinkedExile.isEmpty then
    let g := g.flushQueuedLinkedExile
    (g, (g.findObject? tok.id).getD tok)
  else
    (g, tok)

/-- Record `GameEvent.tokenReplacementUsed` for any once-per-turn token-copy replacement
effect (CR 614.1a / *Esix, Fractal Bloom* rulings 97, 99, 105) accepted or declined in `applied`. -/
def recordTokenReplacementUses (g : Game) (controller : PlayerId)
    (applied : Array ReplacementId) (cause : Option EventCause := none) : Game :=
  let (g', _) := applied.foldl (fun (acc, seen) rid =>
    match rid.object, rid.kind with
    | some oid, .declineReplaceTokens
    | some oid, .replaceTokensWithChosenCreatureCopy _ =>
      if seen.contains oid then (acc, seen)
      else (acc.record (GameEvent.tokenReplacementUsed acc.turnNumber controller oid (cause := cause)), seen.push oid)
    | _, _ => (acc, seen)) (g, (#[] : Array ObjectId))
  g'

/-- Create `count` tokens under `controller` in a single CR 616.1 token-creation
event (Food/Treasure, Draconic Visitor, Flitwing, token-doubling). -/
def createToken (g : Game) (controller : PlayerId) (printed : CardDef)
    (tapped := false) (_batch := false) (attacking := false)
    (attackingTarget : Option AttackTarget := none)
    (applyFoodBonus : Bool := true)
    (extraCounters : CounterBag := #[])
    (recordRecent : Bool := false)
    (cause : Option EventCause := none)
    (count : Nat := 1)
    (attachToPlayer : Option PlayerId := none)
    (attachToHost : Option ObjectId := none)
    (isEmbalmed : Bool := false)
    (etbResume? : Option (EtbLoopState × Array ReplacementId) := none) : Game × GameObject :=
  if count == 0 then
    (g, noTokenCreated controller printed)
  else if g.sbaPaused then
    (g.chainWork
      (.createToken controller printed tapped attacking attackingTarget applyFoodBonus extraCounters recordRecent cause count attachToPlayer attachToHost isEmbalmed etbResume?),
     noTokenCreated controller printed)
  else if !g.stillInGame controller then
    (g.logMsg "no token is created (CR 800.4b)", noTokenCreated controller printed)
  else if g.tokenProhibited controller printed then
    (g.logMsg s!"{printed.name} token can't enter the battlefield and isn't created (CR 111.5 / 304.4 / 307.4)",
     noTokenCreated controller printed)
  else if !applyFoodBonus then
    if count == 1 then
      g.createOneToken controller printed (tapped := tapped)
        (attacking := attacking)
        (attackingTarget := attackingTarget)
        (extraCounters := extraCounters) (recordRecent := recordRecent) (cause := cause)
        (attachToPlayer := attachToPlayer) (attachToHost := attachToHost)
        (isEmbalmed := isEmbalmed) (etbResume? := etbResume?)
    else
      let batches := (List.replicate count {
        controller := controller
        printed := printed
        count := 1
        tapped := tapped
        attacking := attacking
        attackingTarget := attackingTarget
        extraCounters := extraCounters
        attachToPlayer := attachToPlayer
        attachToHost := attachToHost
        cause := cause
        isEmbalmed := isEmbalmed
      }).toArray
      g.createTokenBatches batches (attacking := attacking)
        (attackingTarget := attackingTarget) (extraCounters := extraCounters)
        (recordRecent := recordRecent) (cause := cause)
  else
    let (batches, applied, choice?) := g.replaceTokenBatchesChoice #[{
      controller := controller
      printed := printed
      count := count
      tapped := tapped
      attacking := attacking
      attackingTarget := attackingTarget
      extraCounters := extraCounters
      attachToPlayer := attachToPlayer
      attachToHost := attachToHost
      cause := cause
      isEmbalmed := isEmbalmed
    }] (applyFoodBonus := applyFoodBonus)
    match choice? with
    | some (chooser, choices) =>
      (g.promptChooseReplacement chooser choices
        (.createToken controller printed tapped attacking attackingTarget true extraCounters recordRecent cause count attachToPlayer attachToHost isEmbalmed),
       noTokenCreated controller printed)
    | none =>
    let g := (g.consumeReplacementOrder applied).recordTokenReplacementUses controller applied cause
    let expanded := expandTokenBatches batches
    g.createTokenBatches expanded (attacking := attacking)
      (attackingTarget := attackingTarget) (extraCounters := extraCounters)
      (recordRecent := recordRecent) (cause := cause)

/-- Create `n` Treasure tokens, optionally tapped. -/
def createTreasureTokens (g : Game) (controller : PlayerId) (n : Nat)
    (tapped := false) (cause : Option EventCause := none) : Game :=
  if n == 0 then g
  else if g.sbaPaused then
    g.chainWork (.createTreasureTokens controller n tapped cause)
  else if !g.stillInGame controller then
    g.logMsg "no token is created (CR 800.4b)"
  else
    (g.createToken controller treasureToken (tapped := tapped) (cause := cause) (count := n)).1

/-- Jace planeswalker tokens `controller` controls. Nontoken Jace
planeswalkers don't count, but a token copy of one does (ruling 733). -/
def jacePlaneswalkerTokens (g : Game) (controller : PlayerId) : Array GameObject :=
  (g.permanentsOf controller).filter (fun o =>
    g.isPlaneswalker o && g.hasSubtype o .jace && o.printed.isToken)

/-- Stepwise resumption helper for `empowerJace` across token-creation and
loyalty-counter `Pending.chooseReplacement` pauses. -/
def empowerJaceStep (g : Game) (controller : PlayerId) (n : Nat)
    (stage : EmpowerJaceStage := .initial) (chosen : Option ObjectId := none)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.empowerJace controller n stage chosen cause)
  else
    match stage with
    | .afterPutCounters prevLoyalty =>
      match chosen.bind g.findObject? with
      | some o =>
        let added := o.status.loyaltyCounters - prevLoyalty
        g.logMsg s!"Empower Jace {n}: {added} loyalty counter(s) are put on {g.name o}"
      | none =>
        g.logMsg s!"Empower Jace {n}: {n} loyalty counter(s) are put on Jace"
    | .initial | .afterTokenCreate =>
      let (g, justCreated) : Game × Bool :=
        match stage with
        | .afterTokenCreate =>
          let hasNow := !(g.jacePlaneswalkerTokens controller).isEmpty
          (if hasNow then
             g.logMsg s!"{g.playerName controller} creates a Jace planeswalker token"
           else g, false)
        | _ =>
          if !g.stillInGame controller then (g, false)
          else if (g.jacePlaneswalkerTokens controller).isEmpty then
            let (g, _) := g.createToken controller jacePlaneswalkerToken (cause := cause)
            if g.sbaPaused then
              (g.chainWork (.empowerJace controller n .afterTokenCreate chosen cause), true)
            else
              let hasNow := !(g.jacePlaneswalkerTokens controller).isEmpty
              (if hasNow then
                 g.logMsg s!"{g.playerName controller} creates a Jace planeswalker token"
               else g, false)
          else (g, false)
      if justCreated || !g.stillInGame controller then g
      else
        let tokens := g.jacePlaneswalkerTokens controller
        let pick :=
          match chosen.bind (fun id => tokens.find? (·.id == id)) with
          | some o => some o
          | none =>
            tokens.foldl (fun (best : Option GameObject) (o : GameObject) =>
              match best with
              | some b => if o.timestamp ≥ b.timestamp then some o else best
              | none => some o) none
        match pick with
        | none => g.logMsg "Empower Jace creates no token"
        | some o =>
          let oName := g.name o
          let prevLoyalty := o.status.loyaltyCounters
          let g := g.recordPutCounters o.id .loyalty n (byPlayer := some controller) (cause := cause)
          if g.sbaPaused then
            g.chainWork
              (.empowerJace controller n (.afterPutCounters prevLoyalty) (some o.id) cause)
          else
            let added := ((g.findObject? o.id).map (·.status.loyaltyCounters)).getD prevLoyalty - prevLoyalty
            g.logMsg s!"Empower Jace {n}: {added} loyalty counter(s) are put on {oName}"

/-- Empower Jace `n` (Reality Fracture, ruling 732). If you don't control a
Jace planeswalker token, create one with 0 loyalty. Then put `n` loyalty
counters on a Jace planeswalker token you control. You can't create a new
token while you control one; with several, `chosen` picks which (ruling
731), defaulting to the one that entered most recently. -/
def empowerJace (g : Game) (controller : PlayerId) (n : Nat)
    (chosen : Option ObjectId := none) (cause : Option EventCause := none) : Game :=
  if !g.stillInGame controller then g
  else g.empowerJaceStep controller n .initial chosen cause

/-- Hydrate a live `EvalEnv` from a serializable `StoredEvalEnv`, defaulting
`controller`, `chosenX`, `triggerSubjectId`, and `stepEnv` from the current game
when unset. -/
private def hydrateCopyEnv (g : Game) (copyEnv : StoredEvalEnv) (x : Nat)
    (controller : PlayerId) : EvalEnv :=
  let effectiveSubjId :=
    copyEnv.triggerSubjectId.orElse (fun _ =>
      (g.resolvingAbility.bind g.findObject?).bind (·.triggerCauseId))
  let evalCtrl := if copyEnv == {} then controller else copyEnv.controller
  { copyEnv.toEvalEnv with
    controller := evalCtrl
    chosenX := if x > 0 then x else copyEnv.chosenX
    triggerSubjectId := effectiveSubjId
    stepEnv := if copyEnv.stepEnv.isEmpty then g.currentStepEnv else copyEnv.stepEnv
    lkiObjects := if copyEnv.lkiObjects.isEmpty then g.currentTriggerLkiObjects else copyEnv.lkiObjects }

/-- Printed characteristics for a context-independent `TokenSpec` (CR 111).
Returns `none` for `.copyOf` or dynamic `ValueExpr` P/T specs requiring game state
via `Game.resolveTokenPrinted?`. -/
def tokenPrinted? (spec : TokenSpec) (x : Nat := 0) : Option CardDef :=
  match spec with
  | .predefined p mods => finalizePredefinedTokenPrinted p mods
  | .namedCard c => some (namedCardTokenPrinted c)
  | .custom s =>
    match customTokenPrinted? s x with
    | some printed => if cardFaceIsInstantOrSorcery printed then none else some printed
    | none => none
  | .copyOf _ _ => none

/-- Resolve a specific chosen `ObjectId` into its copy-token printed `CardDef`,
honoring CR 111.5 / 304.4 / 307.4 / 111.12 / 707.9d. -/
def resolveCopyTokenForObject? (g : Game) (oid : ObjectId)
    (mods : Array CopyModification := #[]) : Option CardDef :=
  let (cv?, pt?) : Option CardDef × Option (Int × Int) :=
    match g.findLiveSourceObject? oid with
    | some src => (some (g.copiableValues src), some (g.power src, g.toughness src))
    | none =>
      let lki? :=
        ((g.currentTriggerLkiObjects.find? (·.1 == oid)).map Prod.snd).orElse
          (fun _ => g.lastKnownBefore? oid)
      (lki?.map (fun eo => eo.copiable.getD eo.toCardDef),
       lki?.bind fun eo => match eo.power, eo.toughness with | some p, some t => some (p, t) | _, _ => none)
  cv?.bind (finalizeCopyTokenPrinted · mods pt?)

/-- Evaluate every legal copy candidate for `TokenSpec.copyOf ref mods` in
game state `g`, applying CR 111.5 / 304.4 / 307.4 instant/sorcery filtering and
CR 111.12 LKI fallback per candidate. Returns `(ObjectId?, CardDef)` pairs so
callers create directly when unique and prompt `controller` to choose when
multiple objects tie (e.g. tied `ObjectExpr.extremum`). -/
def resolveCopyTokenCandidates (g : Game) (ref : ObjectExpr)
    (mods : Array CopyModification := #[]) (x : Nat := 0)
    (copyEnv : StoredEvalEnv := {}) (controller : PlayerId := ⟨0⟩) :
    Array (Option ObjectId × CardDef) :=
  let env := g.hydrateCopyEnv copyEnv x controller
  let lookupLki (oid : ObjectId) : Option EventObject :=
    ((env.lkiObjects.find? (·.1 == oid)).map Prod.snd).orElse
      (fun _ => g.lastKnownBefore? oid)
  let lkiPT (eo : EventObject) : Option (Int × Int) :=
    match eo.power, eo.toughness with
    | some p, some t => some (p, t)
    | _, _ => none
  let singleWithLki (oid? : Option ObjectId) (preferBfOrStack : Bool) :
      Array (Option ObjectId × CardDef) :=
    let (cv?, pt?) : Option CardDef × Option (Int × Int) :=
      match oid?.bind g.findLiveSourceObject? with
      | some src =>
        if !preferBfOrStack || src.isOnBattlefield || src.zone == .stack then
          (some (g.copiableValues src), some (g.power src, g.toughness src))
        else
          match oid?.bind lookupLki with
          | some eo => (some (eo.copiable.getD eo.toCardDef), lkiPT eo)
          | none => (some (g.copiableValues src), some (g.power src, g.toughness src))
      | none =>
        match oid?.bind lookupLki with
        | some eo => (some (eo.copiable.getD eo.toCardDef), lkiPT eo)
        | none => (none, none)
    match cv?.bind (finalizeCopyTokenPrinted · mods pt?) with
    | some c => #[(oid?, c)]
    | none => #[]
  match ref with
  | .this => singleWithLki env.sourceId true
  | .triggerSubject =>
    if env.triggerSubjectIds.size > 1 then
      env.triggerSubjectIds.foldl (fun acc oid => acc ++ singleWithLki (some oid) true) #[]
    else
      singleWithLki env.triggerSubjectId true
  | .target slot =>
    (env.targetSlots[slot]?.getD #[]).foldl (fun acc t =>
      match t with
      | .permanent id => acc ++ singleWithLki (some id) true
      | .card id => acc ++ singleWithLki (some id) false
      | .player _ => acc) #[]
  | .stepObjects v =>
    match env.stepOutcome? v with
    | some out =>
      out.objects.foldl (fun acc oid => acc ++ singleWithLki (some oid) true) #[]
    | none => #[]
  | other =>
    (EvalExpr.evalObjects g env other).filterMap fun view =>
      let (cv, pt?) :=
        match view with
        | .live src => (g.copiableValues src, some (g.power src, g.toughness src))
        | .lki eo => (eo.copiable.getD eo.toCardDef, lkiPT eo)
      (finalizeCopyTokenPrinted cv mods pt?).map (view.id?, ·)

/-- Resolve any unambiguous `TokenSpec` into its printed `CardDef` in game state `g`
(CR 111 / 111.5 / 304.4 / 307.4 / 707.2 / 707.9 / 111.12). Evaluates dynamic
`ValueExpr` P/T on `.custom` tokens and `ObjectExpr` source references on `.copyOf`,
returning `none` when no referenced object exists (CR 111.12), when multiple
objects tie and require a player choice (use `resolveCopyTokenCandidates`), when
the copied object is an instant or sorcery (CR 111.5), or when the resulting
token's characteristics include instant or sorcery (CR 111.5 / 304.4 / 307.4). -/
def resolveTokenPrinted? (g : Game) (spec : TokenSpec) (x : Nat := 0)
    (copyEnv : StoredEvalEnv := {}) (controller : PlayerId := ⟨0⟩) : Option CardDef :=
  let env := g.hydrateCopyEnv copyEnv x controller
  match spec with
  | .predefined p mods => finalizePredefinedTokenPrinted p mods
  | .namedCard c => some (namedCardTokenPrinted c)
  | .custom s =>
    let printed := resolveCustomTokenPrinted g env s
    if cardFaceIsInstantOrSorcery printed then none else some printed
  | .copyOf ref mods =>
    let cands := g.resolveCopyTokenCandidates ref mods x copyEnv (controller := controller)
    if h1 : cands.size = 1 then some (cands[0]'(by omega)).2 else none

/-- Token `ObjectId`s created on the battlefield since `startEventIdx` in `g.events`. -/
def tokensCreatedSince (g : Game) (startEventIdx : Nat) : Array ObjectId :=
  (g.events.extract startEventIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.zone (.created eo _)) =>
      match eo.id with
      | some tid => if eo.zone == .battlefield && !acc.contains tid then acc.push tid else acc
      | none => acc
    | _ => acc) #[]

/-- Log a summary of the tokens `controller` actually created on the battlefield
since `startEventIdx` (grouping by `(name, tapped, attacking)`), used by
`commitEnteringAttackItems` and its replacement-pause continuation so token
replacements, multipliers, and Food riders report their actual count, printed
name, and tapped / attacking state. -/
def logCreatedTokensSummary (g : Game) (controller : PlayerId) (startEventIdx : Nat) : Game :=
  let snaps : Array EventObject :=
    (g.events.extract startEventIdx g.events.size).foldl (fun acc e =>
      match e.change with
      | .rules (.zone (.created eo c)) =>
        if eo.zone == .battlefield && c == controller then
          acc.push eo
        else acc
      | _ => acc) #[]
  if snaps.isEmpty then g
  else
    let groups : Array (String × Bool × Bool × Nat) :=
      snaps.foldl (fun acc eo =>
        let nm := eo.name
        let key := (nm, eo.tapped, eo.attacking)
        match acc.findIdx? (fun (n0, t0, a0, _) => (n0, t0, a0) == key) with
        | some idx => acc.modify idx fun (n0, t0, a0, cnt) => (n0, t0, a0, cnt + 1)
        | none => acc.push (nm, eo.tapped, eo.attacking, 1)) #[]
    let countWord : Nat → String
      | 2 => "two"
      | 3 => "three"
      | 4 => "four"
      | n => toString n
    let phraseFor (nm : String) (tapped attacking : Bool) (cnt : Nat) : String :=
      let stateAdj :=
        match tapped, attacking with
        | true, true => "tapped and attacking "
        | true, false => "tapped "
        | false, true => "attacking "
        | false, false => ""
      if cnt == 1 then
        let full := s!"{stateAdj}{nm} token"
        let article :=
          match full.toList.head? with
          | some ch =>
            if ['a', 'e', 'i', 'o', 'u', 'A', 'E', 'I', 'O', 'U'].contains ch then "an" else "a"
          | none => "a"
        s!"{article} {full}"
      else
        s!"{countWord cnt} {stateAdj}{nm} tokens"
    let phrases := groups.map fun (nm, tap, atk, cnt) => phraseFor nm tap atk cnt
    let joined :=
      match phrases.toList with
      | [] => ""
      | [a] => a
      | [a, b] => s!"{a} and {b}"
      | _ =>
        match phrases.back? with
        | some last => s!"{String.intercalate ", " phrases.pop.toList}, and {last}"
        | none => ""
    g.logMsg s!"{g.playerName controller} creates {joined}"

/-- Create `n` tokens specified by `kind` (CR 111 / 707.9 / 111.12). When
`kind` is `.copyOf` and multiple candidate objects tie (e.g. tied
`ObjectExpr.extremum`), pauses on `ResolutionChoice.chooseTokenCopyObject` so
`controller` chooses which object to copy. -/
def createKindTokens (g : Game) (controller : PlayerId) (kind : TokenSpec)
    (n : Nat) (tapped := false) (attacking := false)
    (attackingTarget : Option AttackTarget := none)
    (resetRecent : Bool := true)
    (cause : Option EventCause := none)
    (copyEnv : StoredEvalEnv := {})
    (x : Nat := 0)
    (extraCounters : CounterBag := #[])
    (attachToPlayer : Option PlayerId := none)
    (attachToHost : Option ObjectId := none)
    (isEmbalmed : Bool := false) : Game :=
  let envWithX := if x > 0 then { copyEnv with chosenX := x } else copyEnv
  if g.sbaPaused then
    if n == 0 then g
    else if !extraCounters.isEmpty then
      match g.resolveTokenPrinted? kind x envWithX (controller := controller) with
      | some printed =>
        g.chainWork
          (.createToken controller printed tapped attacking attackingTarget true extraCounters true cause n attachToPlayer attachToHost isEmbalmed)
      | none =>
        g.chainWork
          (.createKindTokens controller kind n tapped attacking attackingTarget resetRecent cause envWithX attachToPlayer attachToHost isEmbalmed)
    else
      g.chainWork
        (.createKindTokens controller kind n tapped attacking attackingTarget resetRecent cause envWithX attachToPlayer attachToHost isEmbalmed)
  else if !g.stillInGame controller then
    let g := if resetRecent then g.change (.recentTokenIds #[]) else g
    if n == 0 then g
    else g.logMsg "no token is created (CR 800.4b)"
  else
    let g := if resetRecent then g.change (.recentTokenIds #[]) else g
    if n == 0 then g
    else
      match kind with
      | .copyOf ref mods =>
        let cands := g.resolveCopyTokenCandidates ref mods x envWithX (controller := controller)
        match cands[0]? with
        | none =>
          g.logMsg "no token is created (CR 111.5 / 111.12)"
        | some firstCand =>
          let ids := if cands.size > 1 then cands.filterMap Prod.fst else #[]
          if cands.size > 1 && ids.size > 1 then
            g.beginResolutionChoice controller
              (.chooseObjects {
                candidates := ids
                prompt := s!"choose an object to copy ({n} token(s))"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .createTokenCopy mods n tapped attacking attackingTarget extraCounters cause envWithX.sourceId
                autoResolveOnSingle := true })
              s!"{g.playerName controller} chooses an object to copy"
          else
            let resolvedTarget := g.resolveEnteringAttackTarget? controller attacking attackingTarget
            let isAttacking := resolvedTarget.isSome
            (g.createToken controller firstCand.2 (tapped := tapped)
              (attacking := isAttacking)
              (attackingTarget := resolvedTarget) (extraCounters := extraCounters)
              (recordRecent := true) (cause := cause)
              (count := n) (attachToPlayer := attachToPlayer)
              (attachToHost := attachToHost) (isEmbalmed := isEmbalmed)).1
      | _ =>
        match g.resolveTokenPrinted? kind x envWithX (controller := controller) with
        | none => g.logMsg "no token is created (CR 111.5 / 111.12)"
        | some printed =>
          let resolvedTarget := g.resolveEnteringAttackTarget? controller attacking attackingTarget
          let isAttacking := resolvedTarget.isSome
          (g.createToken controller printed (tapped := tapped)
            (attacking := isAttacking)
            (attackingTarget := resolvedTarget) (extraCounters := extraCounters)
            (recordRecent := true) (cause := cause)
            (count := n) (attachToPlayer := attachToPlayer)
            (attachToHost := attachToHost) (isEmbalmed := isEmbalmed)).1

/-- Create one token copy per snapshot in `snapshots` as a single simultaneous
batched token-creation event (CR 111 / 616.1). -/
partial def copyNontokenCreaturesStep (g : Game) (p : PlayerId)
    (snapshots : Array CardDef) (cause : Option EventCause := none) : Game :=
  if snapshots.isEmpty then g
  else if g.sbaPaused then
    g.chainWork (.copyNontokenCreatures p snapshots cause)
  else if !g.stillInGame p then
    g.logMsg "no token is created (CR 800.4b)"
  else
    let baseCause :=
      cause.orElse (fun _ =>
        match g.currentBatch.bind (·.2) with
        | some bc => some bc
        | none => g.resolvingBatchCause p)
    let initialBatches : Array ProposedTokenBatch :=
      snapshots.map fun printed => {
        controller := p
        printed := printed
        count := 1
        cause := baseCause
      }
    let (batches, applied, choice?) := g.replaceTokenBatchesChoice initialBatches
    match choice? with
    | some (chooser, choices) =>
      g.promptChooseReplacement chooser choices (.copyNontokenCreatures p snapshots baseCause)
    | none =>
      let g := g.consumeReplacementOrder applied
      let expanded := expandTokenBatches batches
      if expanded.isEmpty then g
      else
        (g.createTokenBatches expanded (recordRecent := true) (cause := baseCause)).1

/-- Create `n` tokens of `k` in a single rules-event batch using `createKindTokens`. -/
def makeTokenSpecBatched (g : Game) (p : PlayerId) (k : TokenSpec) (n : Nat := 1) (x : Nat := 0)
    (extraCounters : CounterBag := #[]) (cause : Option EventCause := none)
    (copyEnv : StoredEvalEnv := {}) (attachToPlayer : Option PlayerId := none)
    (attachToHost : Option ObjectId := none) (isEmbalmed : Bool := false) : Game :=
  let envWithX := if x > 0 then { copyEnv with chosenX := x } else copyEnv
  if g.sbaPaused then
    if n == 0 || !g.stillInGame p then g
    else g.createKindTokens p k n (cause := cause) (copyEnv := envWithX) (x := x)
      (extraCounters := extraCounters) (attachToPlayer := attachToPlayer)
      (attachToHost := attachToHost) (isEmbalmed := isEmbalmed)
  else if n == 0 || !g.stillInGame p then g.change (.recentTokenIds #[])
  else
    let g := g.change (.recentTokenIds #[])
    let batchCause := cause.orElse (fun _ => g.resolvingBatchCause p none)
    let g' := g.withBatchCore batchCause fun g =>
      g.createKindTokens p k n (resetRecent := false) (cause := cause)
        (copyEnv := envWithX) (x := x) (extraCounters := extraCounters)
        (attachToPlayer := attachToPlayer) (attachToHost := attachToHost)
        (isEmbalmed := isEmbalmed)
    if g'.currentBatch.isNone && !g'.queuedLinkedExile.isEmpty then
      g'.flushQueuedLinkedExile
    else g'

/-- Conjure one or more non-token cards (`cards`) into `destZone` owned by `owner`
(MBA / Alchemy conjure rules: conjured cards are not tokens, persist across zone
changes, and their owner is the player instructed to conjure them).
When entering the battlefield, runs CR 616.1 ETB replacements and verifies
CR 303.4f Aura attachment legality when `attachToHost?` is supplied.
Returns `(g', createdIds)`. -/
def conjureCards (g : Game) (owner : PlayerId) (cards : Array CardDef)
    (destZone : Zone) (enteringController? : Option PlayerId := none)
    (tapped : Bool := false)
    (extraCounters : CounterBag := #[])
    (attachToHost? : Option ObjectId := none)
    (attachToPlayer? : Option PlayerId := none)
    (cause : Option EventCause := none)
    (etbResume? : Option (EtbLoopState × Array ReplacementId) := none) : Game × Array ObjectId :=
  if cards.isEmpty || !g.stillInGame owner then (g, #[])
  else if g.sbaPaused then
    (g.chainWork (.conjureCards owner cards destZone enteringController? tapped
      extraCounters attachToHost? attachToPlayer? cause etbResume?), #[])
  else
    let ctrl := enteringController?.getD owner
    let hadOpenBatch := g.currentBatch.isSome
    let (g, ids) := g.withBatchCoreReturn cause fun g => Id.run do
      let mut g := g
      let mut createdIds : Array ObjectId := #[]
      for h : i in [0:cards.size] do
        let rawCard := cards[i]'h.upper
        let printed := { rawCard with
          isToken := false
          otherFace := rawCard.otherFace.map (fun f => { f with isToken := false }) }
        let newId : ObjectId := ⟨g.nextObjectId⟩
        let ts := g.timestamp + 1
        match destZone with
        | .battlefield =>
          if !g.stillInGame ctrl then
            g := g.logMsg s!"{printed.name} is not conjured onto the battlefield (CR 800.4b)"
          else
            -- CR 303.4f: if conjured attached to a specific host, verify legality without targeting.
            let auraOk : Bool :=
              match attachToHost? with
              | none => true
              | some hid =>
                if !printed.subtypes.contains .aura then true
                else
                  match (g.findObject? hid).filter (·.isOnBattlefield) with
                  | none => false
                  | some host =>
                    let probeAura : GameObject := {
                      id := newId
                      printed := printed
                      owner := owner
                      controller := some ctrl
                      defaultController := some ctrl
                      zone := .battlefield
                      attachedTo := some hid
                      timestamp := ts
                    }
                    g.auraObjCanEnchant host probeAura
            if !auraOk then
              g := g.logMsg s!"{printed.name} can't be attached legally and isn't conjured onto the battlefield (CR 303.4f)"
            else
              let asOf := g.timestamp
              let baseObj : GameObject := {
                id := newId
                printed := printed
                owner := owner
                controller := some ctrl
                defaultController := some ctrl
                zone := .battlefield
                attachedTo := attachToHost?
                attachedToPlayer := attachToPlayer?
                status := {
                  tapped := tapped
                  summoningSick := true
                  prepared := printed.entersPrepared
                }
                timestamp := ts
              }
              let etb :=
                g.applyEtbReplacements baseObj (asOf := asOf) (extraCounters := extraCounters)
                  (cause := cause) (nonCastBattlefield := true)
                  (resumeState? := if i == 0 then etbResume? else none)
              match etb.choice? with
              | some (chooser, choices) =>
                let rem := cards.extract i cards.size
                g := g.promptChooseReplacement chooser choices
                  (.conjureCards owner rem destZone enteringController? tapped
                    extraCounters attachToHost? attachToPlayer? cause etb.etbResume?)
                return (g, createdIds)
              | none =>
                let g1 := g.consumeReplacementOrder etb.applied
                let obj := etb.candidate
                if etb.stayInOriginNoAuraHost then
                  g := g1.logMsg s!"{g1.name obj} can't be attached legally and isn't conjured (CR 303.4f)"
                else if etb.stayInOriginNotDfc then
                  g := g1.logMsg s!"{g1.name obj} isn't a double-faced card and isn't conjured (CR 712.11a)"
                else if etb.stayInOriginInstantOrSorcery then
                  g := g1.logMsg s!"{g1.name obj} can't enter the battlefield and isn't conjured (CR 304.4 / 307.4 / 400.4a)"
                else
                  let resolvedCause := g1.resolveOptionalCause etb.cause (fallbackCtrl := some owner)
                  let g1SnapBase : Game := applyTokenEtbSnapEffects g1 newId etb
                  let snapObj : EventObject :=
                    match etb.tempCopyUntilEot with
                    | some (origPrinted, copyCard) =>
                      let origCard : CardDef := { origPrinted with
                        isToken := false
                        otherFace := origPrinted.otherFace.map (fun (f : CardDef) => { f with isToken := false }) }
                      let copyNonTok : CardDef := { copyCard with
                        isToken := false
                        otherFace := copyCard.otherFace.map (fun (f : CardDef) => { f with isToken := false }) }
                      let gWithCopy :=
                        { g1SnapBase with
                          activeEffects := g1SnapBase.activeEffects.push (⟨g1SnapBase.nextEffectId⟩, .copy newId copyNonTok (untilEot := true))
                          nextEffectId := g1SnapBase.nextEffectId + 1 }
                      { (gWithCopy.snapshot { obj with printed := copyNonTok }) with
                        printed := some origCard
                        isCopy := obj.isCopy }
                    | none => g1SnapBase.snapshot obj
                  let g2 := g1.record (GameEvent.created g1.turnNumber ctrl snapObj (cause := resolvedCause))
                  let happenedCause := (g2.events.findSomeRev? (·.cause?)).getD resolvedCause
                  let baseHappenedCause := happenedCause.unreplaced
                  let g2 :=
                    match etb.tempCopyUntilEot with
                    | some (_, copyCard) =>
                      let copyNonTok : CardDef := { copyCard with
                        isToken := false
                        otherFace := copyCard.otherFace.map (fun (f : CardDef) => { f with isToken := false }) }
                      g2.createEffect (.copy newId copyNonTok (untilEot := true))
                        (cause := some baseHappenedCause)
                    | none => g2
                  let g2 := createTokenEtbPersistentEffects g2 newId etb baseHappenedCause
                  let g3 := g2.logMsg s!"{g2.playerName owner} conjures {printed.name} onto the battlefield"
                  let g3 :=
                    if etb.weaverBonus > 0 then
                      g3.logMsg s!"{printed.name} enters with {etb.weaverBonus} additional +1/+1 counter(s)"
                    else g3
                  let g4 :=
                    match g3.findObject? newId with
                    | some curObj => if curObj.isOnBattlefield then g3.ensurePreparedCopy curObj else g3
                    | none => g3
                  g := g4
                  createdIds := createdIds.push newId
                  if g.sbaPaused then
                    let rem := cards.extract (i + 1) cards.size
                    if !rem.isEmpty then
                      g := g.chainWork (.conjureCards owner rem destZone enteringController? tapped
                        extraCounters attachToHost? attachToPlayer? cause)
                    return (g, createdIds)
        | _ =>
          -- CR 400.3: conjured cards can enter only their owner's library, graveyard, or hand.
          let effZone := destZone.toOwnerZone owner
          let baseObj : GameObject := {
            id := newId
            printed := printed
            owner := owner
            controller := none
            defaultController := none
            zone := effZone
            status := {}
            timestamp := ts
          }
          let resolvedCause := g.resolveOptionalCause cause (fallbackCtrl := some owner)
          let snapObj := g.snapshot baseObj
          let g1 := g.record (GameEvent.created g.turnNumber owner snapObj (cause := resolvedCause))
          let zoneStr :=
            match effZone with
            | .hand _ => "into their hand"
            | .library _ => "into their library"
            | .graveyard _ => "into their graveyard"
            | .exile => "into exile"
            | _ => s!"into {effZone}"
          g := g1.logMsg s!"{g1.playerName owner} conjures {printed.name} {zoneStr}"
          createdIds := createdIds.push newId
          if g.sbaPaused then
            let rem := cards.extract (i + 1) cards.size
            if !rem.isEmpty then
              g := g.chainWork (.conjureCards owner rem destZone enteringController? tapped
                extraCounters attachToHost? attachToPlayer? cause)
            return (g, createdIds)
      return (g, createdIds)
    if !hadOpenBatch then (g.flushQueuedLinkedExile, ids) else (g, ids)

end Game
end Mtg.Engine
