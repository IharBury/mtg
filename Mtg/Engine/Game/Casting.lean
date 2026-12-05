import Mtg.Engine.Game.Costs
import Mtg.Engine.Game.LandsAndMana
import Mtg.Engine.Game.SpellTargets

/-!
# Casting legality and payment (CR 601)

Cast timing (flash, sorcery speed), castability from each zone,
restrictions on proposed spells, choosing mana sources for a proposal,
paying costs, reversing an illegal proposal (CR 734.1), ward
(CR 702.21), locking in targets, and becoming cast or activated.
-/

namespace Mtg.Engine
namespace Game

/-- Captain Mar-Vell: as though spells had flash while an opponent has
cast a spell this turn (MSH 105). The permanent need not have been on
the battlefield when that spell was cast. -/
def cosmicAwarenessFlash (g : Game) (p : PlayerId) : Bool :=
  g.battlefieldAndEmblems.any fun o =>
    let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .play (.castAsThoughFlash who .anyObject false none) =>
          EvalExpr.matchesPlayerFilter g env who p && cond?.all (EvalExpr.evalCondition g env)
        | _ => false


/-- Every card face the game knows: each object's card, its other face,
Adventure (CR 716), and prepare spell (CR 723), and each sideboard card.
Alternative names of adventurer and preparation cards are judged by their
alternative characteristics (CR 201.4f; ruling 745). -/
def knownCardFaces (g : Game) : Array CardDef :=
  let faces (c : CardDef) : Array CardDef :=
    #[c] ++ c.otherFace.toArray ++ (c.adventure.map (·.toCardDef)).toArray ++
      (c.prepareFace.map (·.toCardDef)).toArray
  let fromObjects := g.objects.foldl (fun acc o => acc ++ faces o.printed) #[]
  g.players.foldl (fun acc pl => pl.sideboard.foldl (fun acc c => acc ++ faces c) acc) fromObjects

/-- Whether `name` is the name of a nonland card (CR 201.4a, 201.4f). -/
def isNonlandCardName (g : Game) (name : String) : Bool :=
  g.knownCardFaces.any (fun c => c.name == name && !c.isLand)

/-- Whether a permanent forbids casting spells named `name` (Meddling Mage, CR 601.2 / 101.2). -/
def spellNameForbidden (g : Game) (name : String) : Bool :=
  g.battlefieldAndEmblems.any (fun o =>
    o.status.chosenName == some name &&
      let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.cantCastSpells _ (.named .chosenOnSource)) =>
            cond?.all (EvalExpr.evalCondition g env)
          | _ => false)

/-- Whether any living member of the active team controls a permanent forbidding
opponents from casting spells during that player's turn (CR 101.2 / 805.4a / 810.2). -/
def opponentsCantCastOnActiveTurn (g : Game) (p : PlayerId) : Bool :=
  g.battlefieldAndEmblems.any fun o =>
    let srcCtrl := (g.controllerOf o).getD o.owner
    g.stillInGame srcCtrl &&
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.cantCastSpells who .anyObject) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false

/-- Minimum number of other cards in graveyard required by a `castRestriction` static on `face`,
if any (Ruling 852). -/
def castOnlyIfGraveyardAtLeast? (face : CardDef) : Option Nat :=
  face.staticAbilities.findSome? fun ab =>
    match ab with
    | .ruleModifying _ (.play (.castRestriction
        (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.otherThan .this))) (.const n)))) =>
      some n.toNat
    | _ => none

/-- Whether every `StaticPlayRule.castRestriction` on `face` is satisfied for `p` casting `cardId`
(CR 601.2 / 101.2; Ruling 852). -/
def graveyardCastThresholdMet (g : Game) (p : PlayerId) (cardId : ObjectId) (face : CardDef) : Bool :=
  let faceStatics :=
    match g.findObject? cardId with
    | some o =>
      g.staticAbilities
        { o with
          zone := .stack
          controller := some p
          printed := face
          status := { o.status with faceDown := (face.name == "") } }
    | none => face.staticAbilities
  let env : EvalEnv := { controller := p, sourceId := some cardId }
  faceStatics.all fun ab =>
    match ab with
    | .ruleModifying cond? (.play (.castRestriction unlessCond)) =>
      if cond?.all (EvalExpr.evalCondition g env) then
        EvalExpr.evalCondition g env unlessCond
      else true
    | _ => true

/-- Error message when `face`'s `castRestriction` prevents `p` from casting `cardId`. -/
def castRestrictionError? (g : Game) (p : PlayerId) (cardId : ObjectId) (face : CardDef) :
    Option String :=
  if g.graveyardCastThresholdMet p cardId face then none
  else
    match castOnlyIfGraveyardAtLeast? face with
    | some n => some s!"{face.name} can be cast only with {n} or more other cards in your graveyard"
    | none => some s!"{face.name} can't be cast right now"

/-- Why a mandatory sacrifice additional cost of `face` cannot be paid, if it cannot
(CR 601.2b / 601.2h / 601.3). -/
def mandatorySacrificeError? (g : Game) (p : PlayerId) (checkId : ObjectId)
    (face : CardDef) (displayName : String := face.name)
    (excludeExtra? : Option ObjectId := none) : Option String :=
  match g.mandatorySacrificeFilterForId? checkId face with
  | none => none
  | some pred =>
    let env : EvalEnv := { controller := p, sourceId := some checkId }
    if (g.permanentsOf p).any (fun perm =>
        perm.id != checkId && excludeExtra? != some perm.id &&
          !g.cantSacrificeObject p perm &&
          EvalExpr.evalObjectPred g env (.live perm) pred) then
      none
    else
      let phrase := (CostSpec.ofItem (.sacrifice (.exact 1) (.filter pred))).toInlinePhrase
      let target := if phrase.startsWith "sacrifice " then (phrase.drop 10).copy else phrase
      some s!"{displayName} requires sacrificing {target}"

/-- Whether card face `c` has a legal target to begin casting it: enough unkicked
targets (or an Aura target when `c.spellEffect = none`), or — when `c` has a
target-replacing kicker that may be chosen — enough kicked targets
(CR 115.1 / 601.2b–c / 702.33d,g). -/
def castFaceHasLegalTarget (g : Game) (p : PlayerId) (c : CardDef)
    (tcs : Array TextChange := #[]) (sourceId : Option ObjectId := none) : Bool :=
  let unkickedOk :=
    if c.isModal then
      c.modes.any (fun e =>
        let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        g.modeIsChoosable p m sourceId) ||
        c.allowsZeroTargets
    else
      match c.spellEffect with
      | some e =>
        let e' := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        !e'.requiresTarget || e'.allowsZeroTargets || g.effectHasEnoughTargets p e' sourceId
      | none =>
        if c.isAura then
          c.allowsZeroTargets ||
            !(match sourceId.bind g.findObject? with
              | some obj =>
                let auraObj :=
                  if c == g.baseCard obj then obj
                  else { obj with printed := c, status := { obj.status with faceDown := (c.name == "") } }
                g.legalAuraTargetsOf p auraObj
              | none => g.legalAuraTargets p c sourceId tcs).isEmpty
        else !(g.legalTargetsForFace p c none tcs sourceId).isEmpty
  unkickedOk || g.kickedFaceHasLegalTarget p c tcs sourceId

/-- Characteristics of a face-down Morph spell on the stack (CR 702.37a / 708.2a). -/
def morphSpellFace : CardDef :=
  { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
    manaCost := ManaCost.ofGeneric 3 }

/-- Whether `p` may begin to cast `o` face down via Morph (CR 702.37a,c / 708.2). -/
def canCastMorphFaceDown (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let kwFace := { g.baseCard o with keywords := g.currentKeywords o }
  let fromGraveyard := o.zone == .graveyard o.owner
  let perms := g.playPermissionsFor p o
  let cleanPerms :=
    perms.filter fun pm =>
      !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.prepareSource.isNone
  kwFace.morph.isSome && !fromGraveyard &&
    !g.splitSecondOnStack && !g.combatLocksNonManaAbilities &&
    !g.opponentsCantCastOnActiveTurn p && !g.spellNameForbidden "" &&
    !g.cantCastSpellsThisTurn p &&
    g.mayPlay p o &&
    (if perms.isEmpty then
      g.timingAllowsCast p morphSpellFace (card? := some o)
     else
      cleanPerms.any (fun pm => pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (card? := some o)) ||
        (g.mayCastExiledBySource p o && g.timingAllowsCast p morphSpellFace (card? := some o)))

/-- Whether `p` may begin to cast `o` using its front-face characteristics (CR 601.3). -/
def canCastFrontFace (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let rawFace := g.baseCard o
  let kwFace := { rawFace with keywords := g.currentKeywords o }
  let fromGraveyard := o.zone == .graveyard o.owner
  let hadFlashbackPerm := fromGraveyard && g.flashbackUntilEot o
  let hasPlayableFb :=
    kwFace.flashback.any (fun mc => !mc.symbols.isEmpty) ||
      (hadFlashbackPerm && !rawFace.manaCost.symbols.isEmpty)
  let isFlashbackCast := fromGraveyard && hasPlayableFb
  let perms := g.playPermissionsFor p o
  !g.isLand o && !g.splitSecondOnStack && !g.combatLocksNonManaAbilities &&
  !g.opponentsCantCastOnActiveTurn p && !g.spellNameForbidden (g.name o) &&
  !g.cantCastSpellsThisTurn p &&
  (!fromGraveyard || isFlashbackCast || g.controlsStaticPlayFromZone p o .graveyard) &&
  (o.zone != .library p || g.isCreature o) &&
  g.mayPlay p o &&
  g.graveyardCastThresholdMet p o.id rawFace &&
  (if perms.isEmpty then
    g.timingAllowsCast p rawFace (card? := some o)
   else
    perms.any (fun perm =>
      (perm.ignoreTiming || g.timingAllowsCast p rawFace (card? := some o)) &&
        (!perm.payLifeEqualManaValue || g.canPayLife p (g.objectManaValue o))) ||
      (g.mayCastExiledBySource p o && g.timingAllowsCast p rawFace (card? := some o))) &&
  (g.mandatorySacrificeError? p o.id rawFace).isNone &&
  (!(isFlashbackCast && kwFace.flashbackDiscard) || (g.discardableHandIds p).any (· != o.id)) &&
  -- Untargeted permanents, and untargeted instants/sorceries with a modeled
  -- effect (e.g. Night's Whisper), may be proposed (CR 601.3).
  if rawFace.isModal then
    let tcs := g.evalLayer3 o
    rawFace.modes.any (fun e =>
      let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
      g.modeIsChoosable p m (some o.id)) ||
      rawFace.allowsZeroTargets
  else if rawFace.requiresTarget then
    -- CR 601.2b–c / 702.33d,g: a target-replacing kicker may be chosen, so legal kicked
    -- targets (Galadriel's Dismissal's player) suffice when no unkicked target is legal.
    rawFace.allowsZeroTargets || g.castFaceHasLegalTarget p rawFace (g.evalLayer3 o) (some o.id)
  else rawFace.isPermanentCard || rawFace.spellEffect.isSome || rawFace.isModal

/-- Whether `p` may begin to cast `o` (CR 601.3 / 702.37a). Having enough mana
in the pool is not required; mana abilities are activated at CR 601.2g. Additional
non-mana costs such as sacrificing a permanent must still be payable. -/
def canCast (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.canCastFrontFace p o || g.canCastMorphFaceDown p o

/-- Shared checker for whether `p` can satisfy `o`'s mandatory behold/sacrifice/discard
or generic-mana additional cost choice (`canPayMana` checks affordability of the
generic-mana branch; CR 118.8 / 601.2b,g). -/
def canPayAnnouncedAdditionalWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPayMana : GameObject → CardDef → ManaCost → Bool)
    (origPerm : Option PlayPermission := none)
    (explicitAltCost : Bool := false) (flashback : Option Bool := none)
    (useImplicitPermissions : Bool := true)
    (faceOverride? : Option CardDef := none) : Bool :=
  let rawFace := faceOverride?.getD (g.baseCard o)
  match g.additionalChoiceCostFor? o rawFace with
  | none => true
  | some branches =>
    let env : EvalEnv := { controller := p, sourceId := some o.id }
    branches.any fun branch =>
      branch.items.all fun item =>
        match item with
        | .mana m =>
          let payObj :=
            match faceOverride? with
            | some f =>
              { o with
                id := noSourceSentinelId
                controller := some p
                printed := f
                status := { o.status with faceDown := false } }
            | none => o
          let cost :=
            g.playManaCost { o with controller := some p } rawFace m
              (origPerm := origPerm) (flashback := flashback)
              (explicitAltCost := explicitAltCost)
              (useImplicitPermissions := useImplicitPermissions)
          canPayMana payObj rawFace cost
        | .behold quality =>
          (g.permanentsOf p).any (fun perm => g.hasSubtype perm quality) ||
            (g.player p).hand.any (fun id =>
              id != o.id && (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality))
        | .sacrifice _ (.filter pred) =>
          (g.permanentsOf p).any (fun perm =>
            perm.id != o.id && !g.cantSacrificeObject p perm &&
              EvalExpr.evalObjectPred g env (.live perm) pred)
        | .discard _ .hand =>
          (g.discardableHandIds p).any (fun id => id != o.id)
        | .discard _ (.matching pred) =>
          (g.discardableHandIds p).any (fun id =>
            id != o.id && (g.findObject? id).any (fun c => EvalExpr.evalObjectPred g env (.live c) pred))
        | _ => true

/-- Whether `p` can pay a mandatory additional cost of `o` from `available`
(another card to discard, a permanent to sacrifice, or the generic
alternative). Mana abilities are not activated here. -/
def canPayAnnouncedAdditional (g : Game) (p : PlayerId) (o : GameObject)
    (available : ManaPool) (origPerm : Option PlayPermission := none)
    (explicitAltCost : Bool := false) (flashback : Option Bool := none)
    (useImplicitPermissions : Bool := true) : Bool :=
  -- CR 106.6: pure `ManaSpend` for this spell — Elf, instant/sorcery, Hero,
  -- Villain, and artifact-spell mana may pay; creature-source mana pays only
  -- activated abilities, never a spell (MSH 75).
  let spend : ManaSpend :=
    { spell := true, fromHand := o.zone == .hand p
      castFromZone := some o.zone.kind
      supertypes := g.supertypes o, types := g.types o, subtypes := g.subtypes o
      isCommander := o.isCommander }
  g.canPayAnnouncedAdditionalWith p o (fun _ _ cost => available.canPay cost spend)
    (origPerm := origPerm) (explicitAltCost := explicitAltCost)
    (flashback := flashback) (useImplicitPermissions := useImplicitPermissions)

/-- True when the CR 716.3d exile permission forbids recasting as an Adventure. -/
def adventureExileForbidsRecast (g : Game) (o : GameObject)
    (player? : Option PlayerId := none) : Bool :=
  match player? with
  | some p =>
    let perms := g.playPermissionsFor p o
    !perms.isEmpty && perms.all (·.fromAdventure) && !g.mayCastExiledBySource p o
  | none =>
    if g.livingPlayers.any (fun pl => g.mayCastExiledBySource pl.id o) then
      false
    else
      let perms := g.activePlayPermissions o
      if perms.isEmpty then
        (g.playPermission o).any (·.fromAdventure)
      else
        perms.all (·.fromAdventure)

/-- Select a continuous `.playFromExile` (or `mayCastExiledBySource`) permission
for a one-shot paid resolution cast (`!withoutManaCost` / `!withoutPaying`) only
when timing-legal and strictly improving over the resolving effect's clean
permission (CR 601.1a / 608.2g / 119.4). -/
def paidResolutionOrigPerm? (g : Game) (p : PlayerId) (o : GameObject)
    (ignoreTiming : Bool := true) (face? : Option CardDef := none) : Option PlayPermission :=
  g.selectPlayPermission? p o {
    face?
    strictPaidImprovement := true
    resolutionIgnoreTiming := ignoreTiming
    timingMode := .requireLegal
    ignorePending := true
  }

/-- Whether `prop` was proposed under a forced alternative cost
(`.alternative "withoutManaCost"`, `.alternative "free copy"`, `.alternative "pay life"`,
or a forced resolution permission), forbidding choosing another alternative cost
such as Morph or Impending (CR 118.9a / 707.10f). -/
def isForcedWithoutManaCostProposal (g : Game) (prop : ProposedSpell) : Bool :=
  g.events.reverse.findSome? (fun ev =>
    match ev.change with
    | .rules (.cast (.proposed sid _ _ w)) =>
      if sid == prop.spellId then
        some (w == .alternative "withoutManaCost" ||
          w == .alternative "free copy" ||
          w == .alternative "pay life" ||
          (prop.resolutionCast && w == .alternative "permission" &&
            prop.origPerm.any (fun pm =>
              pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)))
      else none
    | _ => none) |>.getD false

/-- Single timing-legal clean `PlayPermission` (if needed, or `some none` when
casting from a zone that requires no `.playFromExile` grant) for casting `prop`
with alternative face `altFace` (Morph or Impending; CR 118.9a / 601.1a / 702.37a). -/
def proposalAltCleanPerm? (g : Game) (prop : ProposedSpell) (altFace : CardDef) :
    Option (Option PlayPermission) :=
  match g.findObject? prop.spellId with
  | none => none
  | some spell =>
    if prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome ||
        GameEvent.castWithFlashback g.events prop.spellId ||
        (prop.origPerm.bind (·.prepareSource)).isSome ||
        g.isForcedWithoutManaCostProposal prop then
      none
    else
      let p := prop.caster
      let preSpell := { spell with
        id := prop.original.id
        zone := prop.original.zone
        exiledBy := prop.original.exiledBy
        controller := some p }
      let allPerms := g.allPlayPermissionsFor p preSpell
      let resClean : Array PlayPermission :=
        if prop.resolutionCast then
          #[{ player := p, ignoreTiming := prop.resolutionIgnoreTiming }]
        else #[]
      if allPerms.isEmpty && resClean.isEmpty then
        if g.timingAllowsCast p altFace (excludeStackId := some prop.spellId) (card? := some preSpell) then
          some none
        else none
      else
        (g.selectPlayPermission? p preSpell {
          face? := some altFace
          cleanOnly := true
          timingMode := .requireLegal
          excludeStackId := some prop.spellId
          extraCleanPerms := resClean
        }).map some

/-- Keywords of a proposed spell evaluated across both its live `.stack` object
and its origin-zone `preSpell` view (`prop.original.zone`), so origin-zone Layer-6
grants (e.g. Morph/Impending/Sneak/Kicker granted in hand or exile) remain visible
during CR 601.2b announcements (CR 601.2b / 613.1f). Face-down spells on the stack
have no face-up printed or origin-zone keywords (CR 702.37a / 708.2a). -/
def proposedSpellKeywords (g : Game) (prop : ProposedSpell) (spell : GameObject) :
    Array KeywordAbility :=
  if isFaceDownMasked spell then
    g.currentKeywords spell
  else
    let preSpell := { spell with
      id := prop.original.id
      zone := prop.original.zone
      exiledBy := prop.original.exiledBy
      controller := some prop.caster }
    let granted := g.staticSpellKeywordGrants prop.caster spell ++ g.matchingNextSpellKeywords prop.caster spell
    KeywordAbility.merge (KeywordAbility.merge (g.currentKeywords spell) (g.currentKeywords preSpell)) granted

/-- Next unannounced repeatable optional additional cost (`multikicker`, `squad`,
or `replicate`) on `kwFace` / `prop` (CR 601.2b). -/
def nextRepeatableCostTag? (kwFace : CardDef) (prop : ProposedSpell) : Option ParamKeywordTag :=
  if !prop.kickerAnnounced && kwFace.kicker.isNone &&
      kwFace.keywords.any (fun | .multikicker _ => true | _ => false) then
    some .multikicker
  else if !prop.squadAnnounced && kwFace.keywords.any (fun | .squad _ => true | _ => false) then
    some .squad
  else if !prop.replicateAnnounced && kwFace.keywords.any (fun | .replicate _ => true | _ => false) then
    some .replicate
  else none

/-- Whether `prop` may legally offer choosing Morph at CR 601.2b (CR 118.9a / 702.37a). -/
def proposalCanChooseMorph (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.morphAnnounced && prop.chosenAltCast.isNone &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell &&
        let face := { g.baseCard spell with keywords := g.proposedSpellKeywords prop spell }
        face.morph.isSome &&
          prop.original.zone != .graveyard prop.original.owner &&
          !g.spellNameForbidden "" &&
          (g.proposalAltCleanPerm? prop morphSpellFace).isSome

/-- Whether `prop` may legally offer choosing Impending at CR 601.2b (CR 118.9a / 702.176a). -/
def proposalCanChooseImpending (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.impendingAnnounced && prop.chosenAltCast.isNone &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match kwFace.impending with
        | some (_, alt) =>
          (g.proposalAltCleanPerm? prop { rawFace with manaCost := alt }).isSome
        | none => false

/-- Total mana from all announced optional/repeatable additional costs on `prop`
(`additionalGeneric`, `kicker`, `multikicker`, `squad`, and `replicate`). -/
def announcedExtraManaCost (prop : ProposedSpell) (kwFace : CardDef) : ManaCost :=
  let extraGen := ManaCost.ofGeneric prop.additionalGeneric
  let kExtra :=
    if prop.kicked then
      match kwFace.kicker with
      | some kc => kc
      | none =>
        match kwFace.keywords.findSome? (fun | .multikicker cs => some cs.manaCost | _ => none) with
        | some mkc => repeatManaCost mkc prop.timesKicked
        | none => ManaCost.empty
    else ManaCost.empty
  let sqExtra :=
    match kwFace.keywords.findSome? (fun | .squad cs => some cs.manaCost | _ => none) with
    | some sqc => repeatManaCost sqc prop.timesSquad
    | none => ManaCost.empty
  let repExtra :=
    match kwFace.keywords.findSome? (fun | .replicate cs => some cs.manaCost | _ => none) with
    | some rpc => repeatManaCost rpc prop.timesReplicate
    | none => ManaCost.empty
  ((extraGen.addCost kExtra).addCost sqExtra).addCost repExtra

/-- Unified CR 601.2b / 601.2f effective `(costFace, totalManaCost)` for a
proposed spell, consistently applying Morph, Impending, Sneak, Beam Me Up,
Flashback, `origPerm` (including synthetic `withoutManaCost` fallback), `{X}`,
and all announced additional costs (`additionalGeneric`, kicker, multikicker,
squad, replicate, plus any `extraIncrease`). -/
def _root_.Mtg.Engine.ProposedSpell.effectiveFaceAndCost
    (prop : ProposedSpell) (g : Game) (spell : GameObject)
    (extraIncrease : ManaCost := ManaCost.empty)
    (chosenX? : Option Nat := none) : CardDef × ManaCost :=
  let rawFace := g.baseCard spell
  let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
  let isFb := GameEvent.castWithFlashback g.events prop.spellId
  let basePreSpell : GameObject :=
    { spell with
      id := prop.original.id
      zone := prop.original.zone
      exiledBy := prop.original.exiledBy
      controller := some prop.caster
      chosenX := chosenX? <|> spell.chosenX }
  let effPerm : Option PlayPermission :=
    prop.origPerm <|>
      (if prop.alternativeCost && prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
          prop.chosenAltCast.isNone &&
          !g.castFromGraveyard spell.id &&
          !(match prop.original.zone with | .graveyard _ => true | _ => false) then
        some { player := prop.caster, withoutManaCost := true }
      else none)
  let totalExtra := (announcedExtraManaCost prop kwFace).addCost extraIncrease
  match prop.chosenAltCast with
  | some .morph =>
    let morphObj : GameObject :=
      { basePreSpell with
        id := noSourceSentinelId
        printed := morphSpellFace
        adventurerCard := none
        status := { basePreSpell.status with faceDown := true } }
    let cost :=
      g.playManaCost morphObj morphSpellFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
    (morphSpellFace, cost)
  | some .impending =>
    let impFace : CardDef :=
      match kwFace.impending with
      | some (_, alt) => { rawFace with manaCost := alt }
      | none => rawFace
    let cost :=
      g.playManaCost basePreSpell impFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
    (impFace, cost)
  | none =>
    let bmuCost? :=
      prop.beamMeUpCreature.bind fun cid =>
        g.effectiveBeamMeUpCostFor? prop.caster prop.original (some cid)
    let (costFace, hasExplicitAlt) : CardDef × Bool :=
      match prop.sneakAttacker, kwFace.sneakCost, prop.beamMeUpCreature, bmuCost? with
      | some _, some sc, _, _ => ({ rawFace with manaCost := sc }, true)
      | _, _, some _, some bmu => ({ rawFace with manaCost := bmu.mana }, true)
      | _, _, _, _ => (rawFace, prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome)
    let cost :=
      g.playManaCost basePreSpell costFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := hasExplicitAlt)
        (useImplicitPermissions := false)
    (costFace, cost)


/-- Validate front-face timing, prohibitions, targets, and mandatory additional
costs when casting `card` as `face` (either upfront in `castSpell` or when
choosing the printed cost instead of Morph at `announceKicker`; CR 601.2b–c /
601.3 / 702.37a). -/
def validateFrontFaceCast (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef)
    (sneakCost : Option ManaCost := none)
    (sneakAttacker : Option ObjectId := none)
    (origPermOverride : Option PlayPermission := none)
    (excludeIdOverride : Option ObjectId := none) : Except String Unit := do
  let checkId := excludeIdOverride.getD card.id
  -- CR 601.3e / 716.3a: an Adventure is cast with only its alternative (Instant /
  -- Sorcery) characteristics, so a creature-only top-of-library permission (Elven Chorus)
  -- can't cast it.
  if card.zone == .library p && !face.isCreature then
    throw "You may only cast creature spells from the top of your library"
  if g.spellNameForbidden face.name then
    throw s!"Spells named {face.name} can't be cast"
  if face.isLand then
    throw "Lands are played, not cast (CR 305)"
  if let some err := g.castRestrictionError? p card.id face then
    throw err
  let perms := g.playPermissionsFor p card
  let anyIgnoreTiming :=
    match origPermOverride with
    | some pm => pm.ignoreTiming
    | none => perms.any (·.ignoreTiming)
  if !(g.timingAllowsCast p face (excludeStackId := excludeIdOverride) (card? := some card) ||
      anyIgnoreTiming || sneakCost.isSome) then
    throw s!"{face.name} has sorcery speed"
  if face.isModal then
    let tcs := g.evalLayer3 card
    if !face.modes.any (fun e =>
        let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        g.modeIsChoosable p m (some checkId)) &&
        !face.allowsZeroTargets then
      throw s!"{face.name} requires a target"
  else
    let tcs := g.evalLayer3 card
    let eff? := face.spellEffect.map (fun e =>
      g.expandEachOpponentEffect p (if tcs.isEmpty then e else TextChange.applyEffect tcs e)
        (sourceId := some checkId))
    let reqTarget := eff?.map (·.requiresTarget) |>.getD face.requiresTarget
    if reqTarget && !face.allowsZeroTargets &&
        !g.castFaceHasLegalTarget p face tcs (some checkId) then
      throw s!"{face.name} requires a target"
  let gSac :=
    match sneakAttacker with
    | some aid => g.probeAfterSneakReturn p checkId aid
    | none => g
  if let some err := gSac.mandatorySacrificeError? p checkId face then
    throw err

/-- Whether `p` may begin to cast `o` as an Adventure (CR 716.3). -/
def canCastAdventure (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match (g.baseCard o).adventure with
  | none => false
  | some adv =>
    let face := adv.toCardDef
    let fromGraveyard := o.zone == .graveyard o.owner
    let hadFlashbackPerm := fromGraveyard && g.flashbackUntilEot o
    let hasPlayableFb :=
      face.flashback.any (fun mc => !mc.symbols.isEmpty) ||
        (hadFlashbackPerm && !face.manaCost.symbols.isEmpty)
    let isFlashbackCast := fromGraveyard && hasPlayableFb
    let perms := g.playPermissionsFor p o
    let advPerms := perms.filter (!·.fromAdventure)
    !g.splitSecondOnStack &&
    !g.combatLocksNonManaAbilities &&
    !g.opponentsCantCastOnActiveTurn p &&
    !g.spellNameForbidden face.name &&
    !g.cantCastSpellsThisTurn p &&
    !g.adventureExileForbidsRecast o (some p) &&
    (!fromGraveyard || isFlashbackCast || g.controlsStaticPlayFromZone p o .graveyard) &&
    -- CR 601.3e / 716.3a: the Adventure's own (Instant / Sorcery) characteristics decide
    -- whether a creature-only library-top permission applies.
    (o.zone != .library p || face.isCreature) &&
    g.mayPlay p o &&
    g.graveyardCastThresholdMet p o.id face &&
    (if perms.isEmpty then
      g.timingAllowsCast p face (card? := some o)
     else
      advPerms.any (fun perm =>
        (perm.ignoreTiming || g.timingAllowsCast p face (card? := some o)) &&
          (!perm.payLifeEqualManaValue || g.canPayLife p face.manaValue)) ||
        (g.mayCastExiledBySource p o && g.timingAllowsCast p face (card? := some o))) &&
    (g.mandatorySacrificeError? p o.id face).isNone &&
    (!(isFlashbackCast && face.flashbackDiscard) || (g.discardableHandIds p).any (· != o.id)) &&
    let tcs := g.evalLayer3 o
    if face.isModal then
      face.modes.any (fun e =>
        let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        g.modeIsChoosable p m (some o.id)) ||
        face.allowsZeroTargets
    else
      let eff? := face.spellEffect.map (fun e =>
        g.expandEachOpponentEffect p (if tcs.isEmpty then e else TextChange.applyEffect tcs e)
          (sourceId := some o.id))
      let reqTarget := eff?.map (·.requiresTarget) |>.getD face.requiresTarget
      if reqTarget then
        face.allowsZeroTargets || g.castFaceHasLegalTarget p face tcs (some o.id)
      else true

/-- Permanents `p` may sacrifice to pay “sacrifice another creature or artifact”. -/
def sacrificeCreatureOrArtifactChoices (g : Game) (p : PlayerId) (sourceId : ObjectId) :
    Array GameObject :=
  let src := g.findObject? sourceId
  let isSpellSource (s : GameObject) : Bool :=
    s.zone == .stack && g.proposedSpell.all (fun pr => pr.spellId != sourceId || pr.kind == .spell)
  let pred? := src.bind fun s =>
    if isSpellSource s then g.spellSacrificeCostPredFor? s (g.baseCard s) else none
  match pred? with
  | some pred =>
    let env : EvalEnv := { controller := p, sourceId := some sourceId }
    g.permanentsOf p |>.filter fun o =>
      o.id != sourceId && !g.cantSacrificeObject p o && EvalExpr.evalObjectPred g env (.live o) pred
  | none =>
    g.permanentsOf p |>.filter fun o =>
      o.id != sourceId && !g.cantSacrificeObject p o && (g.isCreature o || g.isArtifact o)

/-- Whether tapping `preTappedIds` for mana leaves `prop`'s unpaid post-mana
costs payable (teamwork, behold, sneak-excluded sacrifice, discard, `.crew`,
`.zemoBoast`, and `CostPick`s; CR 601.2g–h / 602.2b). -/
def tapPreservesPostManaCosts (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (preTappedIds : Array ObjectId) : Bool :=
  let teamworkOk :=
    !prop.teamworkPaid || prop.teamworkCreatures.isEmpty ||
      prop.teamworkCreatures.all fun id =>
        !preTappedIds.contains id &&
          (g.findObject? id).any fun o =>
            o.isOnBattlefield && g.isCreature o && g.controlledBy o p && !o.status.tapped
  let beholdOk :=
    match prop.needsBehold with
    | none => true
    | some quality =>
      (g.permanentsOf p).any (fun o => g.hasSubtype o quality) ||
        (g.player p).hand.any (fun id =>
          id != prop.spellId &&
            (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality))
  if !teamworkOk || !beholdOk then false
  else
    let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
    let tapSourceOk :=
      !prop.tapSource ||
        match prop.sourceId with
        | none => true
        | some sid =>
          g.sourceTappedForCost sid (some prop.spellId) sinceIdx || !preTappedIds.contains sid
    if !tapSourceOk then false
    else if prop.kind != .activatedAbility then
      let gSneak := g.probeAfterUnpaidSneak prop
      let excludeId := prop.sourceId.getD prop.spellId
      let sacOk :=
        !prop.needsSacrificeOther ||
          !(gSneak.sacrificeCreatureOrArtifactChoices p excludeId).isEmpty
      let discardOk :=
        !prop.needsDiscardCard || (gSneak.discardableHandIds p).any (· != prop.spellId)
      sacOk && discardOk
    else
      match prop.sourceId, prop.activation with
      | some sid, some ab =>
        let basePicks := costPicksOf ab
        let allPicks := costPicksWithSacrificeOther basePicks
          (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
        let sacSrc :=
          prop.sacrificeSource || ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield
        let discSrc :=
          prop.discardSource || ab.cost.discardSource || ab.cost.exileSourceFromHand
        let zemoOk : Bool :=
          if prop.choiceCostPaid then true
          else
            match ab.cost.exileManaSymbols? with
            | none => true
            | some (col?, minSyms, pred) =>
              g.canPayExileManaSymbols p sid col? minSyms pred
                (excludedIds := if ab.cost.exileSourceFromGraveyard then #[sid] else #[])
        if !zemoOk then false
        else
          let crewN? : Option Nat :=
            if !prop.choiceCostPaid then ab.cost.crewPower? else none
          match crewN? with
          | some n =>
            (g.firstPayableCrewSelection? p sid n allPicks
              (excludeSelf := crewExcludesSelf ab.cost)
              (tapSource := prop.tapSource)
              (sacrificeOrExileSource := sacSrc)
              (discardOrExileHandSource := discSrc)
              (preTappedIds := preTappedIds)).isSome
          | none =>
            allPicks.isEmpty ||
              g.costPicksPayable p (some sid) allPicks
                (tapSource := prop.tapSource)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc)
                (preTappedIds := preTappedIds)
      | _, _ =>
        let excludeId := prop.sourceId.getD prop.spellId
        (!prop.needsSacrificeOther || !(g.sacrificeCreatureOrArtifactChoices p excludeId).isEmpty) &&
          (!prop.needsDiscardCard || !(g.discardableHandIds p).isEmpty)

def payCost (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {})
    (forObject : Option ObjectId := none) :
    Except String Game := do
  let pl := g.player p
  match pl.manaPool.payUnits? cost spend with
  | none => throw s!"{pl.name} cannot pay {cost}"
  | some (_, spentUnits) =>
    return g.record
      (GameEvent.manaSpent g.turnNumber p spentUnits forObject
        (cause := some (.costPayment .mana p forObject)))

/-- Core proposal reversal: unwinds the delimited `.proposalScope` checkpoint,
reapplies CR 734.1 irreversible library actions, runs deferred `postCastCleanup`,
and reports `(g, shouldDrainTasks, needsIdlePriority)` (CR 601.2 / 602.2 /
734.1–734.2). -/
def reverseProposedSpellCore?With (g : Game) (drain : TrampolineDrain) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String (Game × Bool × Bool) := do
  match g.proposedSpell with
  | none => return (g, false, false)
  | some prop =>
    let g := g.popNestedManaProposalScope
    let name := (g.player prop.caster).name
    let ckpt? := g.currentProposalCheckpoint?
    let baseTriggers := (ckpt?.map (·.state.waitingTriggers.size)).getD 0
    let baseEventSize := (ckpt?.map (·.eventsSize)).getD g.events.size
    let allDeparted : Array PlayerId :=
      match ckpt? with
      | some ckpt => g.playersDepartedSinceCheckpoint ckpt
      | none => #[]
    let doReconcileDep := !skipDepartureReconcile && !allDeparted.isEmpty
    let ckptPending : Pending := (ckpt?.map (·.state.pending)).getD .none
    let postScopeDepFrames : Array TaskFrame :=
      if !doReconcileDep then #[]
      else
        match g.currentProposalScope? with
        | none => #[]
        | some (scopeEvSz, _, _) => Id.run do
          let mut scopeIdx := g.tasks.size
          for i in [0:g.tasks.size] do
            if g.tasks[i]!.proposalScopeEventsSize? == some scopeEvSz then
              scopeIdx := i
          let mut out : Array TaskFrame := #[]
          for i in [scopeIdx + 1 : g.tasks.size] do
            let f := g.tasks[i]!
            match f with
            | .sbaFixpoint _ | .driver (.concedeTail _) =>
              out := out.push (f.appendDepartedMany allDeparted)
            | _ => pure ()
          return out
    let reversed :=
      match prop.kind with
      | .spell => "the casting is reversed (CR 601.2 / 734.1)"
      | .activatedAbility => "the activation is reversed (CR 602.2 / 734.1)"
      | .turnFaceUp => "turning it face up is reversed (CR 116.2b / 702.37e / 734.1)"
    let wasSuppressed := g.suppressInteractiveReplay
    let g ← g.reverseToProposalCheckpoint?With drain
    let quiet := wasSuppressed || g.suppressInteractiveReplay
    let hasUnreversedActions := g.events.size > baseEventSize
    let g := g.logMsg s!"{name} cannot pay {prop.cost}; {reversed}"
    let g :=
      match extraLog with
      | some msg => g.logMsg msg
      | none => g
    let g := if g.over || quiet then g else g.runPostCastCleanup
    let g :=
      if !doReconcileDep || g.over then g
      else Id.run do
        let mut g := g
        if !g.over && g.afterRandom.player?.any (fun r => allDeparted.contains r || !g.stillInGame r) then
          g := g.change (.afterRandom .none)
        g := g.appendDepartedManyToTasks allDeparted
        let restoreCkpt := !g.sbaPaused && ckptPending != .none && g.pending == ckptPending
        if restoreCkpt then
          g := g.change (.pending .none)
          let ckptWasRandom : Bool :=
            match ckptPending with | .resolveRandom _ => true | _ => false
          if !quiet && (g.afterRandom == .none || ckptWasRandom) then
            let rBase := g.tasks.size
            g := drain (g.pushTask (.work (.restorePending ckptPending none allDeparted))) rBase
          else
            g := g.chainWork (.restorePending ckptPending none allDeparted)
        for f in postScopeDepFrames do
          g :=
            if g.sbaPaused then
              match g.currentBatch with
              | some (curBid, _) =>
                match g.indexBelowCloseBatch? curBid with
                | some _ => g.insertRestoreAfterOpenBatch f
                | none => g.chainTask f
              | none => g.chainTask f
            else g.pushTask f
        return g
    if quiet || g.suppressInteractiveReplay then
      return (g, false, false)
    let prio := g.priorityInstead prop.caster
    if g.over then
      return (if suppressPriorityGrant then g else g.completeActiveResolutions, false, false)
    if g.pending != .none || g.afterRandom != .none then
      let g :=
        if !suppressPriorityGrant && !prop.resolutionCast then g.ensureControlOwner prio else g
      return (g, false, false)
    if (resumeContinuation || doReconcileDep) && (!g.continuations.isEmpty || !g.tasks.isEmpty) then
      let g :=
        if !suppressPriorityGrant && !prop.resolutionCast then g.ensureControlOwner prio else g
      return (g, true, false)
    if g.continuations.isEmpty && g.tasks.isEmpty then
      let needsIdlePrio :=
        alwaysGrantPriority || g.waitingTriggers.size > baseTriggers ||
          hasUnreversedActions || (!g.over && g.triggerNeedingTargets.isSome)
      if suppressPriorityGrant then
        return (g, false, needsIdlePrio)
      else if needsIdlePrio then
        if !g.over && g.triggerNeedingTargets.isSome then
          let g := g.ensureControlOwner prio
          return (if alwaysGrantPriority then g else g.promptTriggerTargetsIfNeeded, false, false)
        else
          return (g.receivePriorityWith drain prio, false, false)
      else
        let g := if g.priority != prio then g.change (.priority prio) else g
        return (g, false, false)
    else
      return (g, false, false)

/-- Reverse a proposed spell or activated ability to its pre-proposal checkpoint,
preserving CR 734.1 irreversible library actions, running any deferred post-cast
cleanup, and draining enclosing tasks on the trampoline when requested
(CR 601.2 / 602.2 / 734.1–734.2). -/
def reverseProposedSpell?With (g : Game) (drain : TrampolineDrain) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String Game := do
  let (g, shouldDrain, _) ← g.reverseProposedSpellCore?With drain
    (resumeContinuation := resumeContinuation) (extraLog := extraLog)
    (alwaysGrantPriority := alwaysGrantPriority)
    (skipDepartureReconcile := skipDepartureReconcile)
    (suppressPriorityGrant := suppressPriorityGrant)
  if !shouldDrain then
    return g
  else
    let g := if suppressPriorityGrant then g else g.ensureControlOwner g.activePlayer
    return drain g g.activeStopDepth

/-- Non-monadic wrapper around `reverseProposedSpell?With`. -/
def reverseProposedSpellWith (g : Game) (drain : TrampolineDrain) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Game :=
  match g.reverseProposedSpell?With drain (resumeContinuation := resumeContinuation)
      (extraLog := extraLog) (alwaysGrantPriority := alwaysGrantPriority)
      (skipDepartureReconcile := skipDepartureReconcile)
      (suppressPriorityGrant := suppressPriorityGrant) with
  | .ok g' => g'
  | .error msg => g.logMsg msg

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`), reversing any active non-mana
proposal on failure, and returning whether every item in `ids` was paid or
queued across a replacement pause. -/
def payCostPickItemsCheckedWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (abilityId sourceId : Option ObjectId) (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game × Bool :=
  g.payCostPickItemsCheckedCore p abilityId sourceId pick ids
    (counterKinds := counterKinds)
    (onAbort := fun g0 =>
      if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
        g0.reverseProposedSpellWith drain (resumeContinuation := true)
      else g0)

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`) and reversing any active
non-mana proposal if payment fails. -/
def payCostPickItemsWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game :=
  (g.payCostPickItemsCheckedWith drain p abilityId sourceId pick ids
    (counterKinds := counterKinds)).1

/-- Pay `pick` with `ids` for the ability `abilityId` of `sourceId`
(CR 601.2h). The power of a creature sacrificed for an ability that refers
to it is recorded on the ability (Tom, Bert, and William). -/
def payCostPickWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (abilityId sourceId : Option ObjectId) (pick : CostPick)
    (ids : Array ObjectId)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (counterKinds : Array CounterKind := #[]) : Except String Game :=
  g.withProposalActionM .costAction fun g =>
  g.withFreshTaskScopeM fun g => do
  if let .custom (.removeCounters _ kind? _) := pick then
    g.validateRemoveCountersPick p sourceId pick kind? ids
      (tapSource := tapSource)
      (sacrificeOrExileSource := sacrificeOrExileSource)
      (discardOrExileHandSource := discardOrExileHandSource)
      (counterKinds := counterKinds)
  else
    if ids.size != pick.count || ids.toList.eraseDups.length != ids.size then
      throw s!"Choose {pick.count} to {pick.phrase}"
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !g.costPickAllows p sourceId pick o
          (tapSource := tapSource)
          (sacrificeOrExileSource := sacrificeOrExileSource)
          (discardOrExileHandSource := discardOrExileHandSource) then
        throw s!"{g.name o} can't be used to {pick.phrase}"
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  let mut g := g
  if !sacrificeOrExileSource && pick.isBfSacRemoval then
    if let some sid := sourceId then
      if ids.contains sid then
        if let some src := g.findObject? sid then
          if src.isOnBattlefield then
            let effTap :=
              tapSource ||
                g.proposedSpell.any (fun prop =>
                  prop.sourceId == some sid &&
                    (abilityId.isNone || abilityId == some prop.spellId) && prop.tapSource)
            let effAb? :=
              g.proposedSpell.bind fun prop =>
                if prop.sourceId == some sid &&
                    (abilityId.isNone || abilityId == some prop.spellId) then
                  prop.activation
                else none
            let effX := (abilityId.bind g.findObject? |>.bind (·.chosenX)).getD 0
            let effRemovePlusOnes :=
              if g.proposedSpell.any (fun prop =>
                  prop.sourceId == some sid &&
                    (abilityId.isNone || abilityId == some prop.spellId) && prop.removePlusOneX) then
                effX
              else 0
            let forObj := abilityId <|> some sid
            let tapNeeded := effTap && !g.sourceTappedForCost sid forObj sinceIdx
            if !g.controlledBy src p then
              throw "You don't control that permanent"
            if tapNeeded && src.status.tapped then
              throw s!"{g.name src} is already tapped"
            if let some a := effAb? then
              g.validateSourceBattlefieldCounters src forObj a effX effRemovePlusOnes sinceIdx
            if tapNeeded then
              match g.findObject? sid with
              | some curSrc =>
                if !curSrc.isOnBattlefield || !g.controlledBy curSrc p || curSrc.status.tapped then
                  return abortMissingSource g
                g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObj))
              | none => return abortMissingSource g
            if let some a := effAb? then
              let plan := g.sourceCounterPlanForAbility sid forObj a effX effRemovePlusOnes sinceIdx
              match g.paySourceCounterSteps p sid forObj plan with
              | .done g' => g := g'
              | .failed g' _ => return abortMissingSource g'
              | .paused g' rem =>
                let mut g' := g'
                if rem.hasAny then
                  g' := g'.chainWork
                    (.finishActivationExtraCosts p sid forObj false false rem.toExtraCostStage sinceIdx
                      rem.removeIndestructible rem.removePlusOnes? rem.loyaltyDelta? rem.putStun)
                g' := g'.chainWork (.payCostPickItems p abilityId sourceId pick ids counterKinds)
                return g'
  return g.payCostPickItemsWith drain p abilityId sourceId pick ids (counterKinds := counterKinds)

/-- Finish the remaining steps of `payActivationExtraCosts` after an earlier
counter or sacrifice step paused on `Pending.chooseReplacement` or `sbaPaused`. -/
def finishActivationExtraCostsWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (sacrificeSource exileSource : Bool)
    (stage : ActivationExtraCostStage := .sacrificeAndExile)
    (sinceIdx : Nat := 0)
    (removeIndestructible : Bool := false)
    (removePlusOnes : Option Nat := none)
    (loyaltyDelta : Option Int := none)
    (putStun : Bool := false) : Game := Id.run do
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    return g.chainWork
      (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource stage sinceIdx
        removeIndestructible removePlusOnes loyaltyDelta putStun)
  let abortOrNoop (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  let mut g := g
  let counterPlan : SourceCounterPlan :=
    match stage with
    | .removeCounters =>
      { removeIndestructible
        removePlusOnes? := removePlusOnes
        logZeroPlusOnes := true
        loyaltyDelta? := loyaltyDelta
        putStun
        checkAlreadyPaidSince? := some sinceIdx }
    | .stunAndSacrifice =>
      { putStun := true, checkAlreadyPaidSince? := some sinceIdx }
    | .sacrificeAndExile | .exileOnly => {}
  if counterPlan.hasAny then
    match g.paySourceCounterSteps p sourceId forObject counterPlan with
    | .done g' => g := g'
    | .failed g' _ => return abortOrNoop g'
    | .paused g' rem =>
      if rem.hasAny || sacrificeSource || exileSource then
        return g'.chainWork
          (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource
            rem.toExtraCostStage sinceIdx rem.removeIndestructible rem.removePlusOnes?
            rem.loyaltyDelta? rem.putStun)
      return g'
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  if (stage == .removeCounters || stage == .stunAndSacrifice || stage == .sacrificeAndExile) && sacrificeSource then
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .sacrificeBf
    if !ok then return abortOrNoop g'
    g := g'
    if let .chooseReplacement .. := g.pending then
      if exileSource then
        g := g.chainWork
          (.finishActivationExtraCosts p sourceId forObject false exileSource .exileOnly sinceIdx)
      return g
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  if exileSource then
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileBf
    if !ok then
      return if !sacrificeSource then abortOrNoop g' else g'
    g := g'
  return g

/-- Pay `{T}`, life, discard, and/or sacrifice the source, and the source's
counter costs, as part of an activation cost (CR 601.2h / 118.3b / 702.29).
Costs paid with chosen objects are paid by `payCostPickWith`. -/
def payActivationExtraCostsWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceId : ObjectId)
    (tapSource sacrificeSource : Bool) (payLife : Nat := 0)
    (discardSource : Bool := false)
    (ab : Option ActivatedAbility := none) (removePlusOnes : Nat := 0)
    (forObject? : Option ObjectId := none) :
    Except String Game :=
  g.withProposalActionM .costAction fun g =>
  g.withFreshTaskScopeM fun g => do
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let forObject := forObject? <|> g.proposedSpell.map (·.spellId) <|> some sourceId
  let exileSource := ab.any (·.cost.exileSourceFromBattlefield)
  let sacrificeOrExileSource :=
    sacrificeSource || exileSource || ab.any (·.cost.sacrificeSource)
  let rawFromGy := ab.any (·.isFromGraveyard)
  let rawFromHand := discardSource || ab.any (·.isFromHand)
  let rawFromExile := ab.any (·.isFromExile)
  let needsBfSource :=
    tapSource || sacrificeOrExileSource || removePlusOnes > 0 || ab.any (·.needsBattlefieldSource)
  if (rawFromGy && rawFromHand) || (rawFromGy && rawFromExile) || (rawFromHand && rawFromExile) ||
      ((rawFromGy || rawFromHand || rawFromExile) && needsBfSource) then
    throw "Ability cost cannot be paid from that zone"
  let hasUnpaidBfSourceCost : Bool :=
    (tapSource && !g.sourceTappedForCost sourceId forObject sinceIdx) ||
      (sacrificeOrExileSource && !g.sourceSacrificedForCost sourceId forObject sinceIdx) ||
      exileSource ||
      (ab.any (·.cost.isLoyalty) &&
        !(g.proposedSpell.any (·.loyaltyPaid) ||
          g.sourceCounterCostPaidFor sourceId forObject .loyalty (some .loyalty) sinceIdx)) ||
      ((removePlusOnes > 0 || ab.any (·.cost.removeAnyNumberPlusOne)) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .plusOnePlusOne) sinceIdx) ||
      (ab.any (·.cost.removeStoryCounter) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .story) sinceIdx) ||
      (ab.any (·.cost.removeIndestructibleCounter) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .indestructible) sinceIdx) ||
      (ab.any (fun a =>
        a.cost.putStunCounterOnSource &&
          !g.sourceCounterCostPaidFor sourceId forObject .putCounters (some .stun) sinceIdx))
  let alreadySacrificedForCost :=
    !sacrificeOrExileSource && !discardSource && !rawFromGy && !rawFromHand && !rawFromExile &&
      (g.sourceSacrificedForCost sourceId forObject sinceIdx ||
        (!hasUnpaidBfSourceCost && g.sourceRemovedByCostSince p sourceId sinceIdx))
  let alreadyDiscardedFromHandForCost :=
    !sacrificeOrExileSource && !discardSource && !rawFromGy && !rawFromExile && !needsBfSource &&
      ab.any (·.isFromHand) &&
      !ab.any (·.cost.exileSourceFromHand) &&
      g.sourceDiscardedFromHandForCost sourceId forObject sinceIdx
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  let some src := g.findObject? sourceId | do
    if alreadySacrificedForCost || alreadyDiscardedFromHandForCost then
      if !g.canPayLife p payLife then
        throw s!"{(g.player p).name} cannot pay {payLife} life"
      return (← g.payLifeCost p payLife (forObject := forObject))
    throw "The source is no longer in play"
  if ab.any (·.cost.exileSourceFromHand) then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileHand
    return if ok then g' else abortMissingSource g'
  if discardSource then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject (.discardHand (ab.any (·.isCycling)))
    return if ok then g' else abortMissingSource g'
  let fromGraveyardAb := rawFromGy && !rawFromHand && !rawFromExile && !needsBfSource
  if fromGraveyardAb then
    if !(src.zone == .graveyard src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your graveyard"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    if ab.any (·.cost.exileSourceFromGraveyard) then
      let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileGraveyard
      return if ok then g' else abortMissingSource g'
    return g
  let fromHandAb :=
    !discardSource && !ab.any (·.cost.exileSourceFromHand) &&
      ab.any (·.isFromHand) && !rawFromGy && !rawFromExile && !needsBfSource
  if fromHandAb && !alreadyDiscardedFromHandForCost then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    if !g.canPayLife p payLife then
      throw s!"{(g.player p).name} cannot pay {payLife} life"
    return (← g.payLifeCost p payLife (forObject := forObject))
  let fromExileAb := rawFromExile && !rawFromGy && !rawFromHand && !needsBfSource
  if fromExileAb then
    if !(src.zone == .exile && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in exile"
    if !g.canPayLife p payLife then
      throw s!"{(g.player p).name} cannot pay {payLife} life"
    return (← g.payLifeCost p payLife (forObject := forObject))
  if !src.isOnBattlefield then
    if alreadySacrificedForCost || alreadyDiscardedFromHandForCost then
      if !g.canPayLife p payLife then
        throw s!"{(g.player p).name} cannot pay {payLife} life"
      return (← g.payLifeCost p payLife (forObject := forObject))
    throw "The source is no longer on the battlefield"
  if !g.controlledBy src p && !alreadySacrificedForCost then
    throw "You don't control that permanent"
  let tapNeeded := tapSource && !g.sourceTappedForCost sourceId forObject sinceIdx
  if tapNeeded && src.status.tapped then
    throw s!"{g.name src} is already tapped"
  if !g.canPayLife p payLife then
    throw s!"{(g.player p).name} cannot pay {payLife} life"
  let chosenX := ((forObject.bind g.findObject?).bind (·.chosenX)).getD 0
  if let some a := ab then
    g.validateSourceBattlefieldCounters src forObject a chosenX removePlusOnes sinceIdx
  let mut g := g
  if tapNeeded then
    match g.findObject? sourceId with
    | some curSrc =>
      if !curSrc.isOnBattlefield || !g.controlledBy curSrc p || curSrc.status.tapped then
        return abortMissingSource g
      g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObject))
    | none => return abortMissingSource g
  g := (← g.payLifeCost p payLife (forObject := forObject))
  if let some a := ab then
    let plan := g.sourceCounterPlanForAbility sourceId forObject a chosenX removePlusOnes sinceIdx
    if plan.hasAny then
      match g.paySourceCounterSteps p sourceId forObject plan with
      | .done g' => g := g'
      | .failed g' _ => return abortMissingSource g'
      | .paused g' rem =>
        if rem.hasAny || sacrificeSource || exileSource then
          g := g'.chainWork
            (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource
              rem.toExtraCostStage sinceIdx rem.removeIndestructible rem.removePlusOnes?
              rem.loyaltyDelta? rem.putStun)
        else
          g := g'
        return g
  return g.finishActivationExtraCostsWith drain p sourceId forObject sacrificeSource exileSource
    .sacrificeAndExile (sinceIdx := sinceIdx)

private def insertAfterWardDriver (g : Game) : Game :=
  let scopeFloor : Nat := Id.run do
    let mut i := g.tasks.size
    while i > 0 do
      i := i - 1
      if g.tasks[i]!.isProposalScope then return i + 1
    return 0
  let hasAfterWardAboveScope : Bool :=
    (g.tasks.extract scopeFloor g.tasks.size).any fun
      | .driver .afterWard => true
      | _ => false
  if hasAfterWardAboveScope then g
  else
    let insertAt : Nat := Id.run do
      for i in [scopeFloor : g.tasks.size] do
        if !g.tasks[i]!.isDriver then return i
      return g.tasks.size
    let g' := g.change (.insertTask insertAt (.driver .afterWard))
    match g.taskInsertBase with
    | some b => if insertAt <= b then { g' with taskInsertBase := some (b + 1) } else g'
    | none => g'

/-- Trampoline step for `ControlDriver.afterWard` (CR 702.21a / 608.2n):
complete active resolutions, reopen deferred exile/free-copy casts, reverse any
orphaned proposal, prompt trigger targets, and hand off to priority once idle. -/
def stepAfterWardWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g :=
    match g.pending with
    | .payWard .. => g.change (.pending .none)
    | _ => g
  if g.over then
    let g :=
      if g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
        (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (alwaysGrantPriority := true)
      else g
    g.completeActiveResolutions
  else if g.pending != .none || g.afterRandom != .none then
    if g.proposedSpell.isSome then g.insertAfterWardDriver
    else if g.hasControlOwner then g else g.insertBottomDriver .afterWard
  else if g.proposedSpell.isNone &&
      (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
    let g := g.reopenDeferredExileCasts
    if g.over then g.completeActiveResolutions
    else g.chainTask (.driver .afterWard)
  else
    let g := g.completeActiveResolutions
    if g.over then g
    else if g.pending != .none || g.afterRandom != .none || !g.continuations.isEmpty then
      if g.proposedSpell.isSome then g.insertAfterWardDriver
      else if g.hasControlOwner then g else g.insertBottomDriver .afterWard
    else if g.triggerNeedingTargets.isSome then
      let g := g.ensureControlOwner g.activePlayer
      g.promptTriggerTargetsIfNeeded
    else if g.proposedSpell.any (fun prop =>
        !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      let g :=
        (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (alwaysGrantPriority := true)
      if !g.over && g.pending == .none && g.continuations.isEmpty &&
          g.triggerNeedingTargets.isSome then
        g.promptTriggerTargetsIfNeeded
      else g
    else if g.proposedSpell.isSome then g
    else
      g.ensureControlOwner g.activePlayer

/-- Clear `.payWard` once a ward cost is paid or declined, queueing
`ControlDriver.afterWard` above any active `.proposalScope` boundary and below
active `.work`/`.interp` frames, then draining the trampoline (CR 702.21a / 608.2n). -/
def afterWardResolvedWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g :=
    match g.pending with
    | .payWard .. => g.change (.pending .none)
    | _ => g
  let g := g.insertAfterWardDriver
  drain g 0

/-- Run post-cast cleanup, offer any remaining `pendingMayCastFromExile` or
`pendingFreeCopies` casts, and ensure an enclosing priority driver runs when
`grantPriority` is true (CR 601.2i / 117.3c). -/
def finishPostCastWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (grantPriority : Bool := true) : Game :=
  let g := g.runPostCastCleanup
  -- Reopen multi-cast resolution offer after this cast finishes (preserving saved spec).
  let g : Game := g.reopenPendingMayCastFromExile (restrictToPlayer? := some p)
  -- Uldaros Theorix: offer the remaining copies until none can be cast.
  let g : Game := g.reopenPendingFreeCopies (restrictToPlayer? := some p)
  if !grantPriority || g.over then g
  else g.ensureControlOwnerAndDrainIfIdleWith drain p

def becomeCastWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (spell : GameObject)
    (grantPriority : Bool := true) : Game :=
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishBecomeCast p spell.id grantPriority)
  else
    let grantSuspendHaste :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id && prop.grantHasteWhileControlled)
    let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
    let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
    let g := g.changes (clearProp ++ clearCkpt ++ #[EngineChange.castingFromTop false])
    let g :=
      if grantSuspendHaste && g.isCreature spell then
        g.createEffect
          (.layered (.objects #[spell.id]) (.abilities { keywords := #[Keyword.haste] } .none)
            (.whileControlledBy spell.id p))
          (cause := some (.gameRule .spellCast))
      else g
    let g := g.logMsg s!"{(g.player p).name} casts {g.name spell}"
    -- Emrakul, the Exigent Doom: the granted mana ability lasts until the card
    -- is cast from exile, so it can help pay for that spell (ruling 729).
    let g := g.battlefield.foldl (fun g land =>
      (g.colorlessGrantUntilCast land).foldl (fun g cid =>
        if g.followMoved cid == spell.id then
          g.expireEffect (.colorlessGrantUntilCast land.id cid)
        else g) g) g
    -- Theorist's Proxy: the next spell this player casts this turn.
    let g :=
      if g.nextSpellCantBeCountered p && !GameEvent.isUncastStackCopy g.events spell.id then
        let g := g.expireEffect (.nextSpellCantBeCounteredThisTurn p)
        (g.createEffect (.uncounterableThisCast spell.id)).logMsg
          s!"{g.name spell} can't be countered"
      else g
    let g := g.putCastTriggersOnStack p spell
    let liveCmds := g.objects.filter (fun o => o.owner == p && o.isCommander)
    let cmdTypes :=
      if !liveCmds.isEmpty then
        liveCmds.foldl (fun acc o => acc ++ (g.subtypes o).filter CardSubtype.isCreatureType) #[]
      else
        (g.player p).commanderCreatureTypes
    let g :=
      if g.pending == .none && g.isCreature spell &&
          g.ancestryManaSpentOn spell.id &&
          (g.subtypes spell).any (fun sub => sub.isCreatureType && cmdTypes.contains sub) then
        g.beginScry p 1
      else g
    if let .scry .. := g.pending then
      let g := if grantPriority then g.ensureControlOwner p else g
      let needsDeferredPostCast :=
        g.postCastCleanup.isSome || g.pendingMayCastFromExile.isSome ||
          g.pendingFreeCopies.isSome
      if needsDeferredPostCast then
        g.chainWork (.finishPostCast p grantPriority)
      else g
    else
      g.finishPostCastWith drain p grantPriority

/-- After targets are announced, reduce the locked-in cost if the spell cares
about a damaged, tapped, or attacking nontoken target, or the ability about
its target's power, counters, or equip discounts (CR 601.2f). -/
def lockInTargetCostReduction (g : Game) : Game :=
  match g.proposedSpell with
  | none => g
  | some prop =>
    match g.findObject? prop.spellId with
    | none => g
    | some spell =>
      let targets := ((g.stackEntry? spell.id).map (·.targets)).getD #[]
      if targets.isEmpty then g
      else
        let isSpell := prop.kind == .spell
        let (nSpellTargetRed, nSpellTargetInc) : Nat × Nat :=
          if !isSpell then (0, 0)
          else
            let faceStatics := g.staticAbilities spell
            let spellEnv : EvalEnv :=
              { controller := prop.caster
                sourceId := some spell.id
                targetSlots := targets.map (fun t => #[t])
                chosenX := spell.chosenX.getD 0 }
            faceStatics.foldl (fun (redAcc, incAcc) ab =>
              match ab with
              | .costModifier cond? .thisSpell (.reduceGeneric amt) =>
                if (cond?.any Condition.mentionsTarget || amt.mentionsTarget) &&
                    cond?.all (EvalExpr.evalCondition g spellEnv) then
                  (redAcc + (EvalExpr.evalValue g spellEnv amt).toNat, incAcc)
                else (redAcc, incAcc)
              | .costModifier cond? .thisSpell (.increaseGeneric amt) =>
                if (cond?.any Condition.mentionsTarget || amt.mentionsTarget) &&
                    cond?.all (EvalExpr.evalCondition g spellEnv) then
                  (redAcc, incAcc + (EvalExpr.evalValue g spellEnv amt).toNat)
                else (redAcc, incAcc)
              | _ => (redAcc, incAcc)) (0, 0)
        let nActTarget :=
          match prop.activation with
          | some ab =>
            let targetReds := ab.costReductions.filter (·.mentionsTarget)
            if targetReds.isEmpty then 0
            else EvalExpr.evalActivationCostReductions g prop.caster prop.sourceId targetReds targets
          | none => 0
        let nEquip : Nat :=
          match prop.activation, targets[0]? with
          | some ab, some (Target.permanent oid) =>
            match g.findObject? oid with
            | some o =>
              let oEnv : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
              (g.staticAbilities o).foldl (fun acc sab =>
                match sab with
                | .costModifier cond? (.abilities act tag? sc (some tgtPred) none) (.reduceGeneric amt) =>
                  let tagOk := match tag? with
                    | none => true
                    | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
                  let srcOk := match prop.sourceId.bind g.findObject? with
                    | some src => EvalExpr.evalObjectPred g oEnv (.live src) sc.pred
                    | none => true
                  if tagOk && srcOk &&
                      EvalExpr.matchesPlayerFilter g oEnv act prop.caster &&
                      cond?.all (EvalExpr.evalCondition g oEnv) &&
                      EvalExpr.evalObjectPred g oEnv (.live o) tgtPred then
                    acc + (EvalExpr.evalValue g oEnv amt).toNat
                  else acc
                | _ => acc) 0
            | none => 0
          | _, _ => 0
        let g :=
          if nSpellTargetInc == 0 then g
          else g.changeProposal (.cost (prop.cost.addCost (ManaCost.ofGeneric nSpellTargetInc)))
        let nRed := nSpellTargetRed + nActTarget + nEquip
        if nRed == 0 then g
        else g.changeProposal (.reduceCostBy (ManaCost.ofGeneric nRed))

/-- Finish the post-loyalty steps (`clearProposalScope`, `abilityActivated`,
and priority / control-flow resumption) of `becomeActivated`. -/
def finishPostLoyaltyActivatedWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceName : String)
    (sourceId : Option ObjectId := none) (activation : Option ActivatedAbility := none)
    (abilityId : Option ObjectId := none)
    (sourceSnap : Option EventObject := none)
    (srcObj? : Option GameObject := none) : Game :=
  if g.over || !g.stillInGame p ||
      !abilityId.all (fun aid =>
        sourceId == some aid || (g.findObject? aid).any (·.zone == .stack)) then
    if g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else
      let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
      let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
      let g := g.changes (clearProp ++ clearCkpt)
      if !g.over && g.pending == .none && g.afterRandom == .none then
        g.ensureControlOwnerAndDrainIfIdleWith drain p
      else g
  else
    let chosenX :=
      ((abilityId.bind g.findObject?).bind (·.chosenX)).getD 0
    let isEquip := activation.any (·.isEquip)
    let source : EventObject :=
      match (sourceId.bind g.findObject?).map g.snapshot <|> sourceSnap with
      | some src => src
      | none =>
        if isEquip then
          { id := sourceId, name := sourceName, controller := some p, owner := p,
            types := #[.artifact], subtypes := #[.equipment] }
        else
          { id := sourceId, name := sourceName, controller := some p, owner := p }
    let abilityObjId := abilityId.orElse (fun _ => sourceId) |>.getD noSourceSentinelId
    let loyaltyDelta : Option Int :=
      activation.bind (·.cost.netLoyaltyDelta chosenX)
    let isPowerUp : Bool :=
      match activation with
      | some ab => ab.isPowerUp
      | none => srcObj?.any (fun src => (g.baseCard src).activatedAbilities.any (·.isPowerUp))
    let isBoast :=
      activation.any (·.isBoast)
    let abilityIdx : Option Nat :=
      (g.proposedSpell.bind (·.abilityIdx)).orElse fun _ =>
        match srcObj?, activation with
        | some src, some ab => (g.activatedAbilitiesOf src).findIdx? (· == ab)
        | _, _ => none
    let isExhaust : Bool := activation.any (·.isExhaust)
    let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
    let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
    let g := g.changes (clearProp ++ clearCkpt)
    let g := g.record (GameEvent.abilityActivated g.turnNumber abilityObjId source p
      (.nonMana loyaltyDelta isEquip isPowerUp isBoast abilityIdx isExhaust))
    let g := g.logMsg s!"{(g.player p).name} activates {sourceName}"
    g.ensureControlOwnerAndDrainIfIdleWith drain p

/-- Turn face-down permanent `id` face up and reconcile control/linked-exile
state without touching proposal or priority state (CR 708.8 / 708.10). -/
def turnPermanentFaceUp (g : Game) (actor : PlayerId) (id : ObjectId)
    (cause : EventCause := .specialAction .turnFaceUp actor) : Game :=
  match (g.findObject? id).filter (fun o => o.isOnBattlefield && o.status.faceDown) with
  | none => g
  | some o =>
    let pre := g
    let g := g.record (GameEvent.turnedFaceUp g.turnNumber (g.snapshot o) (cause := cause))
    let objName := (g.findObject? id).map g.name |>.getD (g.name o)
    let g := g.logMsg s!"{(g.player actor).name} turns {objName} face up"
    (reconcileControlAfterTransition pre g (cause := some cause)).flushQueuedLinkedExile

/-- Turn each face-down permanent in `ids` face up in order, pausing and
chaining `.finishPostStep (.turnPermanentsFaceUp ...)` if a CR 616.1
replacement is already open or opens during the loop (CR 708.8 / 708.10). -/
def turnPermanentsFaceUp (g : Game) (actor : PlayerId) (ids : Array ObjectId)
    (cause : EventCause) : Game := Id.run do
  let mut g := g
  for i in [0:ids.size] do
    if g.over then return g
    if g.sbaPaused then
      let rem := ids.extract i ids.size
      return g.chainWork (.finishPostStep (.turnPermanentsFaceUp actor rem cause))
    let prevPending := g.pending
    g := g.turnPermanentFaceUp actor ids[i]! (cause := cause)
    if g.sbaPaused || (g.pending != prevPending && g.pending != .none) then
      let rem := ids.extract (i + 1) ids.size
      if !rem.isEmpty then
        g := g.chainWork (.finishPostStep (.turnPermanentsFaceUp actor rem cause))
      return g
  return g

/-- Finish turning a face-down permanent face up once all morph/megamorph/disguise
costs have been paid, deferring `GameEvent.turnedFaceUp`, clearing proposal state,
and granting priority across `Pending.chooseReplacement` (CR 116.2b / 708.8). -/
def completeTurnFaceUpWith (g : Game) (drain : TrampolineDrain) (caster : PlayerId) (spellId : ObjectId) : Game :=
  if g.over || !g.stillInGame caster then
    if !g.over && g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else if g.over then
      g
    else
      let clearPending : Array EngineChange :=
        if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
      let clearProp : Array EngineChange :=
        if g.proposedSpell.isSome then #[.proposedSpell none] else #[]
      let clearCkpt : Array EngineChange :=
        if g.hasProposalScope then #[.clearProposalScope] else #[]
      let changes := clearPending ++ clearProp ++ clearCkpt
      let g := if changes.isEmpty then g else g.changes changes
      if g.over || g.pending != .none || g.afterRandom != .none then g
      else g.ensureControlOwnerAndDrainIfIdleWith drain caster
  else if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishTurnFaceUp caster spellId)
  else
    match (g.findObject? spellId).filter (fun o =>
        o.isOnBattlefield && o.status.faceDown && g.controlledBy o caster) with
    | none =>
      if g.proposedSpell.isSome && g.hasProposalScope then
        g.reverseProposedSpellWith drain (resumeContinuation := true)
      else
        let clearPending : Array EngineChange :=
          if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
        let clearCkpt : Array EngineChange :=
          if g.hasProposalScope then #[.clearProposalScope] else #[]
        let g := g.changes (clearPending ++ #[.proposedSpell none, .consecutivePasses 0] ++ clearCkpt)
        if g.over || g.pending != .none || g.afterRandom != .none then g
        else g.ensureControlOwnerAndDrainIfIdleWith drain caster
    | some _ =>
      let clearPending : Array EngineChange :=
        if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
      let clearCkpt : Array EngineChange :=
        if g.hasProposalScope then #[.clearProposalScope] else #[]
      let g := g.changes (clearPending ++ #[.proposedSpell none, .consecutivePasses 0] ++ clearCkpt)
      let g := g.turnPermanentFaceUp caster spellId (cause := .specialAction .turnFaceUp caster)
      g.ensureControlOwnerAndDrainIfIdleWith drain caster

def becomeActivatedWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceName : String)
    (sourceId : Option ObjectId := none) (activation : Option ActivatedAbility := none)
    (abilityId : Option ObjectId := none)
    (sourceSnapshot : Option EventObject := none)
    (sourceOriginal : Option GameObject := none) : Game :=
  let activation := activation <|> g.proposedSpell.bind (·.activation)
  let abilityId := abilityId <|> g.proposedSpell.map (·.spellId) <|> g.stack.back?.map (·.objectId)
  let sourceSnap :=
    (sourceId.bind g.findObject?).map g.snapshot <|> sourceSnapshot <|>
      g.proposedSpell.map (·.originalSnapshot)
  let srcObj? : Option GameObject :=
    (sourceId.bind g.findObject?) <|> sourceOriginal <|> g.proposedSpell.map (·.original)
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishBecomeActivated p sourceName sourceId activation
      abilityId sourceSnap srcObj?)
  else
    let chosenX :=
      ((abilityId.bind g.findObject?).bind (·.chosenX)).getD 0
    let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD 0
    let unpaidLoyaltyUnpayable : Bool :=
      match activation.bind (·.cost.netLoyaltyDelta chosenX) with
      | none => false
      | some k =>
        if g.proposedSpell.any ProposedSpell.loyaltyPaid ||
            sourceId.any (fun sid =>
              g.sourceCounterCostPaidFor sid abilityId .loyalty (some .loyalty) sinceIdx) then
          false
        else
          match sourceId.bind g.findObject? with
          | none => true
          | some src =>
            !src.isOnBattlefield || !g.controlledBy src p ||
              g.loyaltyActivatedThisTurn src.id ||
              (k < 0 && (src.status.loyaltyCounters : Int) < -k)
    if unpaidLoyaltyUnpayable then
      if g.proposedSpell.isSome && g.hasProposalScope then
        g.reverseProposedSpellWith drain (resumeContinuation := true)
      else
        let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
        let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
        let g := g.changes (clearProp ++ clearCkpt)
        if !g.over && g.pending == .none && g.afterRandom == .none then
          g.ensureControlOwnerAndDrainIfIdleWith drain p
        else g
    else
      (g.withFreshTaskScope fun g =>
        let g :=
          match activation.bind (·.cost.netLoyaltyDelta chosenX) with
          | some k =>
            match sourceId.bind g.findObject? with
            | some src =>
              if !(g.proposedSpell.any ProposedSpell.loyaltyPaid) &&
                  !g.sourceCounterCostPaidFor src.id abilityId .loyalty (some .loyalty) sinceIdx then
                g.payLoyaltyDelta p src k (forObject := abilityId)
              else g
            | none => g
          | none => g
        if let .chooseReplacement .. := g.pending then
          (g.chainWork (.finishPostLoyaltyActivated p sourceName sourceId
            activation abilityId sourceSnap srcObj?), ())
        else
          (g.finishPostLoyaltyActivatedWith drain p sourceName sourceId activation abilityId sourceSnap
            srcObj?, ())).1

/-- Finish paying the proposed activation once its mana is paid and every
chosen cost is paid: tap, life, and the source's own costs, then put it on
the stack (CR 601.2h–i / 602.2b). -/
def completeActivationWith (g : Game) (drain : TrampolineDrain) (prop : ProposedSpell) : Except String Game := do
  if let .chooseReplacement .. := g.pending then
    return (g.change (.consecutivePasses 0)).chainWork .completeActivation
  let some sid := prop.sourceId | throw "The ability has no source"
  let x := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
  let srcSnap := (g.findObject? sid).map g.snapshot |>.orElse (fun _ => some prop.originalSnapshot)
  let fallbackName :=
    if prop.originalSnapshot.name.isEmpty then g.name prop.original
    else prop.originalSnapshot.name
  let srcName := (g.findObject? sid).map g.name |>.getD fallbackName
  let prevBase := g.taskInsertBase
  let runBody (g : Game) : Except String Game := do
    let g ← g.payActivationExtraCostsWith drain prop.caster sid prop.tapSource prop.sacrificeSource
      prop.payLife prop.discardSource prop.activation (if prop.removePlusOneX then x else 0)
    if g.proposedSpell.isNone then
      return g
    if prop.needsSacrificeOther then
      let prompt := s!"{(g.player prop.caster).name} must sacrifice another creature or artifact"
      let sacPending := Pending.resolutionChoice prop.caster (.payProposalCost sid .sacrificeArtifactOrCreature)
      if let .chooseReplacement .. := g.pending then
        return (g.change (.consecutivePasses 0)).chainWork
          (.restorePending sacPending (promptLog := some prompt))
      else
        if (g.sacrificeCreatureOrArtifactChoices prop.caster sid).isEmpty then
          throw "No creature or artifact to sacrifice"
        let g := g.changes #[.pending sacPending, .consecutivePasses 0]
        return g.logMsg prompt
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let clearPending : Array EngineChange :=
      if paused then #[] else #[.pending .none]
    let g := g.changes (clearPending ++ #[.consecutivePasses 0])
    return g.becomeActivatedWith drain prop.caster srcName prop.sourceId prop.activation
      (abilityId := some prop.spellId)
      (sourceSnapshot := srcSnap)
      (sourceOriginal := some prop.original)
  let g1 ← runBody { g with taskInsertBase := some g.tasks.size }
  return { g1 with taskInsertBase := prevBase.map (min · g1.tasks.size) }

/-- Whether the proposed spell or ability still needs targets announced (CR 601.2c). -/
def proposedNeedsTarget (g : Game) (prop : ProposedSpell) : Bool :=
  match g.findObject? prop.spellId with
  | none => false
  | some o =>
    match prop.kind with
    | .spell =>
      match g.currentSpellEffect o with
      | some e => e.requiresTarget
      | none =>
        let bc := g.baseCard o
        if bc.isModal then false
        else bc.requiresTarget || g.isAura o
    | .activatedAbility =>
      match o.abilityEffect with
      | some e => e.requiresTarget
      | none => false
    | .turnFaceUp => false

/-- Write `targets` (and optional damage division) onto the stack entry. -/
def setStackEntryTargets (g : Game) (objectId : ObjectId) (targets : Array Target)
    (dividedDamage : Array Nat := #[]) : Game :=
  let skipped := (g.stackEntry? objectId).map (·.skippedOptionalSlots) |>.getD #[]
  g.record (GameEvent.targeted g.turnNumber objectId targets
    (division := dividedDamage) (skippedOptionalSlots := skipped))

/-- How many modes `p` may choose for `face` (CR 700.2): two for “choose one
or both”, “choose up to two”, and “choose two if you control a [subtype]”
while they do. -/
def maxModesFor (g : Game) (p : PlayerId) (face : CardDef) : Nat :=
  match face.modalSpec? with
  | none => 1
  | some ms =>
    let env : EvalEnv := { controller := p, sourceId := g.proposedSpell.map (·.spellId) }
    match ms.altCountIf? with
    | some (cond, _, altMax) =>
      if EvalExpr.evalCondition g env cond then (EvalExpr.evalValue g env altMax).toNat
      else (EvalExpr.evalValue g env ms.maxModes).toNat
    | none => (EvalExpr.evalValue g env ms.maxModes).toNat

/-- Minimum number of modes required for `face` (CR 700.2b): evaluates `altCountIf?`'s
`altMin` when the condition holds (raising Teamwork spells to `2` while keeping `1` on
optional `"you may choose two/both instead"` and `"choose one or more instead"`), else
`ms.minModes` (`0` for `"choose up to two"`, `2` for `"Choose two —"`, `1` otherwise). -/
def minModesFor (g : Game) (p : PlayerId) (face : CardDef) : Nat :=
  match face.modalSpec? with
  | none => 1
  | some ms =>
    let env : EvalEnv := { controller := p, sourceId := g.proposedSpell.map (·.spellId) }
    match ms.altCountIf? with
    | some (cond, altMin, _) =>
      if EvalExpr.evalCondition g env cond then (EvalExpr.evalValue g env altMin).toNat
      else (EvalExpr.evalValue g env ms.minModes).toNat
    | none => (EvalExpr.evalValue g env ms.minModes).toNat

/-- Add `mode` to the proposed spell's chosen modes. -/
def addProposedExtraMode (g : Game) (mode : Nat) : Game :=
  match g.proposedSpell with
  | none => g
  | some prop =>
    let prev :=
      match g.stackEntry? prop.spellId with
      | some se => se.chosenMode.toArray ++ se.extraModes
      | none => #[]
    g.record (GameEvent.announced g.turnNumber prop.spellId (modes := prev.push mode))

/-- Record the chosen mode on the proposed spell's stack entry (CR 700.2). -/
def setProposedMode (g : Game) (mode : Nat) : Game :=
  match g.proposedSpell with
  | none => g
  | some prop =>
    g.record (GameEvent.announced g.turnNumber prop.spellId (modes := #[mode]))


end Game
end Mtg.Engine
