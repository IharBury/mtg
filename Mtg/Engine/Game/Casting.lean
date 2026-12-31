import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Game.Costs
import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.ActivationCosts

/-!
# Casting Legality, Faces, Costs, Modes & Targets (`Game.Casting`, CR 601)

Pure casting legality, cast timing (flash, sorcery speed), castability from each
zone, restrictions on proposed spells, effective face/cost calculation, target
cost-reduction lock-in, mode bounds, and mana payment (zero `TrampolineDrain`).
Trampoline-draining proposal reversal, activation extra costs, ward, and
cast/activation/face-up completion live in `Mtg.Engine.Game.Casting.Completion`.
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
        | .play (.castAsThoughFlash who .anyObject false none false none _) =>
          EvalExpr.matchesPlayerFilter g env who p && cond?.all (EvalExpr.evalCondition g env)
        | _ => false


/-- Every card face the game knows: each object's card, its other face,
Adventure (CR 716), Omen (CR 721), and prepare spell (CR 723), and each sideboard card.
Alternative names of adventurer, omen, and preparation cards are judged by their
alternative characteristics (CR 201.4f; ruling 745 / TDM Omen ruling). -/
def knownCardFaces (g : Game) : Array CardDef :=
  let faces (c : CardDef) : Array CardDef :=
    #[c] ++ c.otherFace.toArray ++ (c.adventure.map (·.toCardDef)).toArray ++
      (c.omenFace.map (·.toCardDef)).toArray ++
      (c.prepareFace.map (·.toCardDef)).toArray ++ (c.splitFace.map (·.toCardDef)).toArray
  let fromObjects := g.objects.foldl (fun acc o => acc ++ faces o.printed) #[]
  g.players.foldl (fun acc pl => pl.sideboard.foldl (fun acc c => acc ++ faces c) acc) fromObjects

/-- Whether `name` is the name of a nonland card (CR 201.4a, 201.4f). -/
def isNonlandCardName (g : Game) (name : String) : Bool :=
  g.knownCardFaces.any (fun c => c.name == name && !c.isLand)

/-- Whether `name` is the name of any card (CR 201.4a, 201.4f; Sorcerous Spyglass).
Validates against `knownCardFaces` the same way as `isNonlandCardName`, including
land cards and token copies of cards (CR 707.2). -/
def isCardName (g : Game) (name : String) : Bool :=
  g.knownCardFaces.any (fun c => c.name == name)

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

/-- Error message if any battlefield/emblem static `.cantCastSpells` or `.maxSpellsPerTurn`
rule forbids `p` from casting a spell with characteristics `face` (CR 101.2 / 601.2;
e.g. Codie, Vociferous Codex; Deafening Silence). -/
def spellCastRuleForbiddenError? (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef) :
    Option String := Id.run do
  -- CR 702.127a: A half with aftermath can be cast only from its owner's graveyard.
  if face.hasAftermath && card.zone != .graveyard p then
    return some s!"{face.name} has aftermath and can only be cast from your graveyard (CR 702.127a)"
  let mv := g.actualCastManaValue card face
  let spellView := EvalExpr.spellFaceView g card face p mv
  for o in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf o).getD o.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      for ab in g.staticAbilities o do
        match ab with
        | .ruleModifying cond? rm =>
          if cond?.all (EvalExpr.evalCondition g env) then
            for r in rm.flatten do
              match r with
              | .player (.cantCastSpells who pred (some allowedZ) _) =>
                if card.zone.kind != allowedZ &&
                    EvalExpr.matchesPlayerFilter g env who p &&
                    (pred == .anyObject || EvalExpr.evalObjectPred g env spellView pred) then
                  return some s!"{face.name} can't be cast from that zone ({g.name o})"
              | .player (.cantCastSpells who pred none fromZones) =>
                if !fromZones.isEmpty then
                  if fromZones.contains card.zone.kind &&
                      EvalExpr.matchesPlayerFilter g env who p &&
                      (pred == .anyObject || EvalExpr.evalObjectPred g env spellView pred) then
                    return some s!"{face.name} can't be cast from that zone ({g.name o})"
                else if pred != .anyObject && pred != .named .chosenOnSource &&
                    EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env spellView pred then
                  return some s!"{face.name} can't be cast ({g.name o})"
              | .player (.maxSpellsPerTurn who limit pred) =>
                if EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env spellView pred then
                  let castSoFar := g.countMatchingSpellsCastThisTurn p env pred
                  if castSoFar >= limit then
                    return some s!"{g.playerName p} can't cast more than {limit} matching spell(s) each turn ({g.name o})"
              | _ => pure ()
        | _ => pure ()
  for (_, eff) in g.activeEffects do
    match eff with
    | .playerRule q (.cantCastMatchingSpells pred ruleCtrl ruleSrc?) d =>
      if q == p && g.durationActive d then
        let env : EvalEnv := { controller := ruleCtrl, sourceId := ruleSrc? }
        if EvalExpr.evalObjectPred g env spellView pred then
          return some s!"{face.name} can't be cast this turn"
    | _ => pure ()
  return none

/-- All distinct printed or granted More Than Meets the Eye alternative costs on `kwFace`
(CR 702.162a / 601.2b). -/
def spellMoreThanMeetsTheEyeCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .moreThanMeetsTheEye cs => if acc.contains cs then acc else acc.push cs
    | _ => acc) #[]

/-- All distinct printed or granted Dash alternative costs on `kwFace` (CR 702.109a / 601.2b). -/
def spellDashCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .dash cs => if acc.contains cs then acc else acc.push cs
    | _ => acc) #[]

/-- First printed or granted Dash alternative cost on `kwFace`, if any (CR 702.109a). -/
def spellDashCost? (kwFace : CardDef) : Option CostSpec :=
  (spellDashCosts kwFace)[0]?

/-- All distinct printed or granted Spectacle alternative costs on `kwFace` (CR 702.137a / 601.2b). -/
def spellSpectacleCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .spectacle cs => if acc.contains cs then acc else acc.push cs
    | _ => acc) #[]

/-- First printed or granted Spectacle alternative cost on `kwFace`, if any (CR 702.137a). -/
def spellSpectacleCost? (kwFace : CardDef) : Option CostSpec :=
  (spellSpectacleCosts kwFace)[0]?

/-- All distinct printed or granted Freerunning alternative costs on `kwFace` (CR 702.173a / 601.2b). -/
def spellFreerunningCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .freerunning cs => if acc.contains cs then acc else acc.push cs
    | _ => acc) #[]

/-- First printed or granted Freerunning alternative cost on `kwFace`, if any (CR 702.173a). -/
def spellFreerunningCost? (kwFace : CardDef) : Option CostSpec :=
  (spellFreerunningCosts kwFace)[0]?

/-- All distinct printed or granted Surge alternative costs on `kwFace` (CR 702.117a / 601.2b). -/
def spellSurgeCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .surge cs => if acc.contains cs then acc else acc.push cs
    | _ => acc) #[]

/-- First printed or granted Surge alternative cost on `kwFace`, if any (CR 702.117a). -/
def spellSurgeCost? (kwFace : CardDef) : Option CostSpec :=
  (spellSurgeCosts kwFace)[0]?

/-- All distinct printed or granted Prowl alternative costs on `kwFace` (CR 702.76a / 601.2b). -/
def spellProwlCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .prowl cs => if acc.contains cs then acc else acc.push cs
    | _ => acc) #[]

/-- First printed or granted Prowl alternative cost on `kwFace`, if any (CR 702.76a). -/
def spellProwlCost? (kwFace : CardDef) : Option CostSpec :=
  (spellProwlCosts kwFace)[0]?

/-- All distinct printed or granted Emerge `(cost, fromQuality?)` options on `kwFace`
(CR 702.119a–b / 601.2b). Identical `(cost, fromQuality?)` pairs deduplicate while
distinct costs or distinct sacrifice qualities remain separate options. -/
def spellEmergeOptions (kwFace : CardDef) : Array EmergeOption :=
  kwFace.keywords.foldl (fun acc kw =>
    match kw with
    | .emerge cs q? =>
      let opt : EmergeOption := { cost := cs, fromQuality? := q? }
      if acc.contains opt then acc else acc.push opt
    | _ => acc) #[]

/-- First printed or granted Emerge option on `kwFace`, if any (CR 702.119a–b). -/
def spellEmergeOption? (kwFace : CardDef) : Option EmergeOption :=
  (spellEmergeOptions kwFace)[0]?

/-- Every Entwine `CostSpec` instance on `kwFace` in order, preserving multiplicity because each
instance is an independent optional additional cost (CR 702.42a / 113.2c / 601.2b). -/
def spellEntwineCosts (kwFace : CardDef) : Array CostSpec :=
  KeywordAbility.entwineCosts kwFace.keywords

/-- Every Escalate `CostSpec` instance on `kwFace` in order, preserving multiplicity because each
instance is an independent static additional cost per mode chosen beyond the first
(CR 113.2c / 702.120a / 601.2f–h). -/
def spellEscalateCosts (kwFace : CardDef) : Array CostSpec :=
  KeywordAbility.escalateCosts kwFace.keywords

/-- Every Buyback `CostSpec` instance on `kwFace` in order, preserving multiplicity because each
instance is an independent optional additional cost (CR 113.2c / 702.27a / 601.2b). -/
def spellBuybackCosts (kwFace : CardDef) : Array CostSpec :=
  KeywordAbility.buybackCosts kwFace.keywords

/-- Number of modes chosen beyond the first for Escalate (CR 702.120a: `0` when `0` or `1` mode
is chosen, `k` when `k + 1` modes are chosen). -/
@[inline] def escalateExtraModes (chosenModeCount : Nat) : Nat :=
  chosenModeCount - 1

/-- Repeat every Escalate `CostSpec` instance in `escSpecs` `extra` times (`extra = chosenModes - 1`),
preserving multiplicity across all Escalate instances (CR 113.2c / 702.120a). -/
def escalateRepeatedCostSpecs (escSpecs : Array CostSpec) (extra : Nat) : Array CostSpec :=
  if extra == 0 || escSpecs.isEmpty then #[]
  else
    (List.range extra).foldl (fun acc _ => acc ++ escSpecs) #[]

/-- Extract the CR 601.2h non-mana execution items from `specs` (stripping `.mana`,
`.payGenericValue`, `.payLife`, and `.waterbend`, which are accounted for in `prop.cost`,
`prop.payLife`, and `prop.waterbendGenericCap`). Returns `none` when no non-mana items remain. -/
def pendingNonManaCostSpec? (specs : Array CostSpec) : Option CostSpec :=
  let items := specs.foldl (fun acc cs =>
    acc ++ cs.items.filter fun
      | .mana _ | .payGenericValue _ | .payLife _ | .waterbend _ => false
      | _ => true) #[]
  if items.isEmpty then none else some { items }

/-- Match the sole single-item tap-1 Escalate cost shape (`Escalate—Tap an untapped <pred>`)
handled via the pre-target `.chooseEscalateTap` prompt (`Collective Effort`). Returns `none`
for multi-count, mixed, non-tap, or multi-instance Escalate costs, which flow through the
general CR 601.2h pipeline. -/
def soleEscalateTapPred? (escSpecs : Array CostSpec) : Option ObjectPred :=
  if escSpecs.size == 1 then
    match escSpecs[0]? with
    | some cs =>
      match cs.items.toList with
      | [.tapObjects (.count (.const 1)) pred] => some pred
      | _ => none
    | none => none
  else none

/-- Match the sole single-item discard-1 Escalate cost shape (`Escalate—Discard a [pred] card`)
handled via the pre-target `.chooseEscalateDiscard` prompt (`Collective Brutality`). Returns
`none` for multi-count, mixed, entire-hand, non-discard, or multi-instance Escalate costs, which
flow through the general CR 601.2h pipeline. -/
def soleEscalateDiscardPred? (escSpecs : Array CostSpec) : Option (Option ObjectPred) :=
  if escSpecs.size == 1 then
    match escSpecs[0]? with
    | some cs =>
      match cs.items.toList with
      | [.discard (.count (.const 1)) .hand] => some none
      | [.discard (.count (.const 1)) (.matching pr)] => some (some pr)
      | _ => none
    | none => none
  else none

/-- Life payment contributed by Entwine `CostSpec` `cs` (CR 702.42a / 119.4).
When `chosenX? = none`, X-dependent `.payLife` items return `0` (deferred to `announceX`);
when `onlyX = true`, only X-dependent `.payLife` items are summed (preventing double-counting). -/
def entwineLifeCost (g : Game) (prop : ProposedSpell) (cs : CostSpec)
    (chosenX? : Option Nat := none) (onlyX : Bool := false) : Nat :=
  cs.items.foldl (fun acc item =>
    match item with
    | .payLife v =>
      if v.usesChosenX then
        match chosenX? with
        | some x =>
          acc + (EvalExpr.evalValue g { controller := prop.caster, sourceId := some prop.spellId, chosenX := x } v).toNat
        | none => acc
      else if onlyX then acc
      else
        acc + (EvalExpr.evalValue g { controller := prop.caster, sourceId := some prop.spellId } v).toNat
    | _ => acc) 0

/-- Waterbend generic-mana cap contributed by Entwine `CostSpec` `cs` (CR 702.42a / 701.67a).
Uses the same `chosenX?` / `onlyX` split as `entwineLifeCost`. -/
def entwineWaterbendCap (g : Game) (prop : ProposedSpell) (cs : CostSpec)
    (chosenX? : Option Nat := none) (onlyX : Bool := false) : Nat :=
  cs.items.foldl (fun acc item =>
    match item with
    | .waterbend v =>
      if v.usesChosenX then
        match chosenX? with
        | some x =>
          acc + (EvalExpr.evalValue g { controller := prop.caster, sourceId := some prop.spellId, chosenX := x } v).toNat
        | none => acc
      else if onlyX then acc
      else
        acc + (EvalExpr.evalValue g { controller := prop.caster, sourceId := some prop.spellId } v).toNat
    | _ => acc) 0

/-- Mana portion of an announced Entwine `CostSpec` (including `.mana`, `.waterbend`,
and dynamic `.payGenericValue` items, CR 702.42a / 601.2f). -/
def entwineExtraMana (g : Game) (prop : ProposedSpell) (cs : CostSpec)
    (chosenX? : Option Nat := none) : ManaCost :=
  let base := cs.mana
  cs.items.foldl (fun acc item =>
    match item with
    | .payGenericValue v =>
      if v.usesChosenX && chosenX?.isNone then
        acc.addCost { symbols := #[.x] }
      else
        let n := (EvalExpr.evalValue g
          { controller := prop.caster, sourceId := some prop.spellId, chosenX := chosenX?.getD 0 } v).toNat
        if n > 0 then acc.addCost (ManaCost.ofGeneric n) else acc
    | _ => acc) base

/-- Apply CR 107.3b when committing to an alternative cost (`altHasX`) on `prop`:
if `!altHasX && !prop.additionalCostPreservesX rawFace` and either `spell.chosenX.isSome` or
`rawFace.manaCost.containsX`, forces `spell.chosenX := some 0` and recomputes any X-dependent
Entwine / Escalate / Buyback life and waterbend commitments at `X = 0`.
Returns `(g', spell', entLife, escLife, bbLife, wbCap, extraProposalChanges)`. -/
def applyAltCostZeroXReset (g : Game) (prop : ProposedSpell) (spell : GameObject)
    (rawFace : CardDef) (altHasX : Bool) :
    Game × GameObject × Nat × Nat × Nat × Nat × Array ProposalChange :=
  if !altHasX && !prop.additionalCostPreservesX rawFace &&
      (spell.chosenX.isSome || rawFace.manaCost.containsX) then
    let g' := g.changeObject spell.id (.chosenX (some 0))
    let spell' := (g'.findObject? prop.spellId).getD { spell with chosenX := some 0 }
    let entLife0 := prop.entwineCostSpecs.foldl (fun acc cs =>
      acc + g'.entwineLifeCost prop cs (chosenX? := some 0)) 0
    let escLife0 := prop.escalateCostSpecs.foldl (fun acc cs =>
      acc + g'.entwineLifeCost prop cs (chosenX? := some 0)) 0
    let bbLife0 := prop.buybackCostSpecs.foldl (fun acc cs =>
      acc + g'.entwineLifeCost prop cs (chosenX? := some 0)) 0
    let oldAddWb :=
      prop.entwineCostSpecs.foldl (fun acc cs =>
        acc + g.entwineWaterbendCap prop cs (chosenX? := spell.chosenX)) 0 +
      prop.escalateCostSpecs.foldl (fun acc cs =>
        acc + g.entwineWaterbendCap prop cs (chosenX? := spell.chosenX)) 0 +
      prop.buybackCostSpecs.foldl (fun acc cs =>
        acc + g.entwineWaterbendCap prop cs (chosenX? := spell.chosenX)) 0
    let newAddWb :=
      prop.entwineCostSpecs.foldl (fun acc cs =>
        acc + g'.entwineWaterbendCap prop cs (chosenX? := some 0)) 0 +
      prop.escalateCostSpecs.foldl (fun acc cs =>
        acc + g'.entwineWaterbendCap prop cs (chosenX? := some 0)) 0 +
      prop.buybackCostSpecs.foldl (fun acc cs =>
        acc + g'.entwineWaterbendCap prop cs (chosenX? := some 0)) 0
    let wbCap0 := prop.waterbendGenericCap - oldAddWb + newAddWb
    let chgs : Array ProposalChange :=
      (if entLife0 != prop.entwinePayLife then #[.entwinePayLife entLife0] else #[]) ++
      (if escLife0 != prop.escalatePayLife then #[.escalatePayLife escLife0] else #[]) ++
      (if bbLife0 != prop.buybackPayLife then #[.buybackPayLife bbLife0] else #[]) ++
      (if wbCap0 != prop.waterbendGenericCap then #[.waterbendGenericCap wbCap0] else #[])
    (g', spell', entLife0, escLife0, bbLife0, wbCap0, chgs)
  else
    (g, spell, prop.entwinePayLife, prop.escalatePayLife, prop.buybackPayLife, prop.waterbendGenericCap, #[])

/-- Whether an opponent of `p` lost life this turn (including one who later left the game,
CR 702.137a / 800.4i). -/
def spectacleConditionMet (g : Game) (p : PlayerId) : Bool :=
  EvalExpr.evalCondition g { controller := p }
    (.turnHistory (.eventOccurredThisTurn .opponent (.lostLife 1)))

/-- Whether a player was dealt combat damage this turn by a creature that, at the time it dealt
that damage, was an Assassin creature or a commander under `p`'s control (CR 702.173a / 120.8 /
800.4i / 903.3). -/
def freerunningConditionMet (g : Game) (p : PlayerId) : Bool :=
  GameEvent.dealtCombatDamageToPlayerByAssassinOrCommanderThisTurn g.events g.turnNumber p

/-- Whether `p` or one of `p`'s teammates has cast another spell this turn
(CR 702.117a / 102.2 / 102.3 / 800.4i / 810.5). When `excludeSpellId?` is provided,
any `spellCast` event for that exact spell object is excluded. -/
def surgeConditionMet (g : Game) (p : PlayerId)
    (excludeSpellId? : Option ObjectId := none) : Bool :=
  GameEvent.teamCastAnotherSpellThisTurn g.events g.turnNumber (g.teamMembers p) excludeSpellId?

/-- Whether a player was dealt combat damage this turn by a source that, at the time it dealt
that damage, was under `p`'s control and had any of `spellSubtypes`'s creature types
(CR 702.76a / 120.8 / 205.3m / 800.4i). -/
def prowlConditionMetForSubtypes (g : Game) (p : PlayerId)
    (spellSubtypes : Array CardSubtype) : Bool :=
  GameEvent.dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn
    g.events g.turnNumber p spellSubtypes

/-- Whether the CR 702.76a Prowl condition is met for caster `p` and spell `spellObj`, using
`spellObj`'s Layer-4 evaluated subtypes on the stack (CR 702.76a / 205.3m / 613.1c–d / 702.73a). -/
def prowlConditionMet (g : Game) (p : PlayerId) (spellObj : GameObject) : Bool :=
  g.prowlConditionMetForSubtypes p (g.subtypes spellObj)

/-- Printed or granted Evoke alternative cost on `kwFace`, if any (CR 702.74a). -/
def spellEvokeCost? (kwFace : CardDef) : Option CostSpec :=
  kwFace.keywords.findSome? fun
    | .evoke cs => some cs
    | _ => none

/-- Printed or granted Overload alternative cost on `kwFace`, if any (CR 702.96a). -/
def spellOverloadCost? (kwFace : CardDef) : Option CostSpec :=
  kwFace.keywords.findSome? fun
    | .overload cs => some cs
    | _ => none

/-- Printed or granted Cleave alternative cost on `kwFace`, if any (CR 702.148a). -/
def spellCleaveCost? (kwFace : CardDef) : Option CostSpec :=
  kwFace.keywords.findSome? fun
    | .cleave cs => some cs
    | _ => none

/-- Printed or granted Web-slinging alternative cost on `kwFace`, if any (CR 702.188a). -/
def spellWebSlingingCost? (kwFace : CardDef) : Option CostSpec :=
  kwFace.keywords.findSome? fun
    | .webSlinging cs => some cs
    | _ => none

/-- Printed or granted Bestow alternative cost on `kwFace`, if any (CR 702.103a). -/
def spellBestowCost? (kwFace : CardDef) : Option CostSpec :=
  kwFace.keywords.findSome? fun
    | .bestow cs => some cs
    | _ => none

/-- Printed or granted Mutate alternative cost(s) on `kwFace` (CR 702.140a). -/
def spellMutateCosts (kwFace : CardDef) : Array CostSpec :=
  kwFace.keywords.filterMap fun
    | .mutate cs => some cs
    | _ => none

/-- Upper bound on the value chosen for `{X}` on `obj` from any `StaticPlayRule.maxXValue`
(e.g. Open the Way: "X can't be greater than the number of players in the game"). -/
def maxXForSpell? (g : Game) (p : PlayerId) (obj : GameObject) : Option Nat :=
  let env : EvalEnv := { controller := p, sourceId := some obj.id }
  (g.staticAbilities obj).foldl (fun acc ab =>
    match ab with
    | .ruleModifying cond? rm =>
      if cond?.all (EvalExpr.evalCondition g env) then
        rm.flatten.foldl (fun a r =>
          match r with
          | .play (.maxXValue limExpr) =>
            let lim := (EvalExpr.evalValue g env limExpr).toNat
            match a with
            | none => some lim
            | some prev => some (min prev lim)
          | _ => a) acc
      else acc
    | _ => acc) none

/-- Optional `"sacrifice any number of ..."` or `"sacrifice one or more ..."` additional cost
predicate on `face`, if any (e.g. Dargo, Plumb the Forbidden). -/
def optionalSacrificeAnyPred? (face : CardDef) : Option ObjectPred :=
  face.additionalCosts.findSome? fun ac =>
    if ac.optional then
      ac.cost.items.findSome? fun
        | .sacrifice .anyNumber (.filter pred) => some pred
        | .sacrifice .oneOrMore (.filter pred) => some pred
        | _ => none
    else none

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
  if (face.isLegendarySorcery || face.isLegendaryInstant) &&
      !(g.permanentsOf p).any (fun x =>
        g.treatedAsLegendary x && (g.isCreature x || g.isPlaneswalker x)) then
    let kind := if face.isLegendaryInstant then "legendary instant" else "legendary sorcery"
    some s!"{face.name} is a {kind} and can be cast only if you control a legendary creature or planeswalker (CR 205.4e)"
  else if g.graveyardCastThresholdMet p cardId face then none
  else
    match castOnlyIfGraveyardAtLeast? face with
    | some n => some s!"{face.name} can be cast only with {n} or more other cards in your graveyard"
    | none => some s!"{face.name} can't be cast right now"

/-- Creatures controlled by `p` that can currently have `amount` -1 / -1 counters put on them (CR 701.68b / 122.4). -/
def blightCandidates (g : Game) (p : PlayerId) (excludeId? : Option ObjectId := none)
    (amount : Nat := 1) : Array ObjectId :=
  ((g.permanentsOf p).filter fun perm =>
    excludeId?.all (perm.id != ·) &&
      g.isCreature perm && !g.cantPutCountersOn perm .minusOneMinusOne amount).map (·.id)

/-- Count distinct battlefield permanents controlled by `p` and discardable hand cards of `p`
(excluding `excludeId?`) that have subtype `quality` (CR 701.4b). -/
def beholdCandidateCount (g : Game) (p : PlayerId) (quality : CardSubtype)
    (excludeId? : Option ObjectId := none) : Nat :=
  let bfN := ((g.permanentsOf p).filter fun perm =>
    excludeId?.all (perm.id != ·) && g.hasSubtype perm quality).size
  let handN := (((g.findPlayer? p).map (·.hand)).getD #[]).filter (fun id =>
    excludeId?.all (id != ·) &&
      (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality)) |>.size
  bfN + handN

/-- Match both `CostItem.behold` and pre-TDM long-form `"reveal a <Sub> card from your hand
or choose a <Sub> you control"` (`Dragon's Fire`). -/
def beholdCostItem? : CostItem → Option (CardSubtype × Nat × Bool)
  | .behold s c ex => some (s, c, ex)
  | .or #[{ items := #[.reveal (.count (.const 1)) (.hasSubtype (.literal s1))], .. },
          { items := #[.chooseObject (.count (.const 1)) #[{ pred := .all #[.hasSubtype (.literal s2), .controlledBy _], .. }]], .. }] =>
    if s1 == s2 then some (s1, 1, false) else none
  | .or #[{ items := #[.chooseObject (.count (.const 1)) #[{ pred := .all #[.hasSubtype (.literal s1), .controlledBy _], .. }]], .. },
          { items := #[.reveal (.count (.const 1)) (.hasSubtype (.literal s2))], .. }] =>
    if s1 == s2 then some (s1, 1, false) else none
  | _ => none

/-- Why a mandatory sacrifice, behold, blight, or discard additional cost of `face` cannot be paid,
if it cannot (CR 601.2b / 601.2h / 601.3). -/
def mandatorySacrificeError? (g : Game) (p : PlayerId) (checkId : ObjectId)
    (face : CardDef) (displayName : String := face.name)
    (excludeExtra? : Option ObjectId := none) : Option String :=
  let sacErr : Option String :=
    match g.mandatorySacrificeSpecForId? checkId face with
    | some (.count (.const 1), pred) =>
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
    | some (.count valExpr, pred) =>
      let env : EvalEnv := { controller := p, sourceId := some checkId }
      let need := (EvalExpr.evalValue g env valExpr).toNat
      if need == 0 then none
      else
        let eligCount :=
          ((g.permanentsOf p).filter fun perm =>
            perm.id != checkId && excludeExtra? != some perm.id &&
              !g.cantSacrificeObject p perm &&
              EvalExpr.evalObjectPred g env (.live perm) pred).size
        if eligCount ≥ need then none
        else some s!"{displayName} requires sacrificing {need} matching permanent(s)"
    | _ => none
  if sacErr.isSome then sacErr
  else
    let addCosts := g.additionalCostsForId checkId face
    let mandBehold? := addCosts.findSome? fun ac =>
      if !ac.optional && !ac.repeatable then
        ac.cost.items.findSome? fun it => (beholdCostItem? it).map fun (sub, cnt, _) => (sub, cnt)
      else none
    match mandBehold? with
    | some (sub, cnt) =>
      if g.beholdCandidateCount p sub (some checkId) < cnt then
        some s!"{displayName} requires beholding {cnt} {sub}(s)"
      else none
    | none =>
      let mandBlight? := addCosts.findSome? fun ac =>
        if !ac.optional && !ac.repeatable then
          ac.cost.items.findSome? fun
            | .blight amtExpr => if amtExpr == .chosenX then none else some amtExpr
            | _ => none
        else none
      let blightErr : Option String :=
        match mandBlight? with
        | some amtExpr =>
          let env : EvalEnv := { controller := p, sourceId := some checkId }
          let n := (EvalExpr.evalValue g env amtExpr).toNat
          if n > 0 && (g.blightCandidates p (some checkId) n).isEmpty then
            some s!"{displayName} requires blighting {n} (no creature can receive -1/-1 counters)"
          else none
        | none => none
      if blightErr.isSome then blightErr
      else
        let mandDiscard? : Option (Option ObjectPred) := addCosts.findSome? fun ac =>
          if !ac.optional && !ac.repeatable then
            ac.cost.items.findSome? fun
              | .discard (.exact 1) .hand => some none
              | .discard (.exact 1) (.matching pred) => some (some pred)
              | _ => none
          else none
        match mandDiscard? with
        | some pred? =>
          if (g.discardableHandIdsMatching p pred? (some checkId)).isEmpty then
            some s!"{displayName} requires discarding a card"
          else none
        | none =>
          let mandChoose? : Option (Nat × Array ObjectFilter) := addCosts.findSome? fun ac =>
            if !ac.optional && !ac.repeatable then
              ac.cost.items.findSome? fun
                | .chooseObject (.count (.const n)) filters => some (n.toNat, filters)
                | .chooseObject _ filters => some (1, filters)
                | _ => none
            else none
          match mandChoose? with
          | some (need, filters) =>
            if need == 0 then none
            else
              let env : EvalEnv := { controller := p, sourceId := some checkId }
              let cands : Array ObjectId := Id.run do
                let mut out : Array ObjectId := #[]
                for f in filters do
                  for v in EvalExpr.evalObjects g env f.toExpr do
                    if let .live o := v then
                      if o.id != checkId && !out.contains o.id then
                        out := out.push o.id
                return out
              if cands.size ≥ need then none
              else some s!"{displayName} requires choosing {need} matching object(s)"
          | none =>
            let mandTapPicks : Array CostPick :=
              addCosts.foldl (fun acc ac =>
                if !ac.optional && !ac.repeatable then
                  ac.cost.items.foldl (fun a it =>
                    match it with
                    | .tapObjects .. =>
                      match costPickOfItem? it with
                      | some pk => a.push pk
                      | none => a
                    | _ => a) acc
                else acc) #[]
            if mandTapPicks.isEmpty || g.costPicksPayable p (some checkId) mandTapPicks then none
            else some s!"{displayName} requires tapping untapped permanent(s)"

/-- Whether card face `c` has a legal target to begin casting it: enough unkicked
targets (or an Aura target when `c.spellEffect = none`), or — when `c` has a
target-replacing kicker that may be chosen — enough kicked targets
(CR 115.1 / 601.2b–c / 702.33d,g). -/
def castFaceHasLegalTarget (g : Game) (p : PlayerId) (c : CardDef)
    (tcs : Array TextChange := #[]) (sourceId : Option ObjectId := none)
    (allowOverload : Bool := true) (allowCleave : Bool := true) : Bool :=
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
  let overloadOk :=
    allowOverload &&
      ((spellOverloadCost? c).isSome ||
        (sourceId.bind g.findObject?).any (fun o =>
          (g.currentKeywords o).any fun | .overload _ => true | _ => false))
  let cleaveOk :=
    allowCleave &&
      ((spellCleaveCost? c).isSome ||
        (sourceId.bind g.findObject?).any (fun o =>
          (g.currentKeywords o).any fun | .cleave _ => true | _ => false)) &&
      match c.spellEffect with
      | some e =>
        let tr : AstTransform := {
          expr := { onObjectPred := fun | .unlessBracketRemoved _ _ => .anyObject | p => p }
        }
        let eCleave : Effect := {
          targets := tr.mapTargetSpec e.targets
          body := tr.mapInstruction e.body
        }
        let e' := if tcs.isEmpty then eCleave else TextChange.applyEffect tcs eCleave
        !e'.requiresTarget || e'.allowsZeroTargets || g.effectHasEnoughTargets p e' sourceId
      | none => false
  unkickedOk || g.kickedFaceHasLegalTarget p c tcs sourceId ||
    g.giftFaceHasLegalTarget p c tcs sourceId ||
    g.bargainFaceHasLegalTarget p c tcs sourceId || overloadOk || cleaveOk

/-- Permanents `p` controls eligible to be sacrificed for Bargain (CR 702.166a:
artifact, enchantment, or token, not excluded or prevented from being sacrificed). -/
def bargainSacrificeCandidates (g : Game) (p : PlayerId)
    (excludeIds : Array ObjectId := #[]) : Array ObjectId :=
  ((g.permanentsOf p).filter fun perm =>
    !excludeIds.contains perm.id &&
      !g.cantSacrificeObject p perm &&
      (g.isArtifact perm || g.isEnchantment perm || perm.printed.isToken)).map (·.id)

/-- Characteristics of a face-down Morph spell on the stack (CR 702.37a / 708.2a). -/
def morphSpellFace : CardDef :=
  { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
    manaCost := ManaCost.ofGeneric 3 }

/-- Whether `orig` may be cast face down (as a colorless 2/2 non-historic creature spell
with mana value 0, plus `ward {2}` for Disguise) from its origin zone (CR 202.3b / 601.3 /
702.37a–b / 702.168a–b / 708.2a; e.g. Crystal Skull cannot cast a historic card face down from
the top of your library because the face-down spell is not historic, while a clean graveyard
permission matching creature spells of mana value 0 or a clean resolution cast allows casting
face down from graveyard). -/
def canPlayFaceDownFromOrigin (g : Game) (p : PlayerId) (orig : GameObject)
    (resolutionCast : Bool := false) : Bool :=
  let fdProbe := g.morphFaceDownProbe orig
  if orig.zone == .library p then
    resolutionCast ||
      g.controlsCastCreaturesFromTop p ||
      (g.libraryTopPlayPermissionsFor p orig).any (fun pm =>
        pm.isCleanAlt &&
          pm.filter?.all (fun pred => EvalExpr.evalObjectPred g { controller := p } (.live fdProbe) pred)) ||
      g.controlsStaticPlayFromZone p fdProbe .library
  else if match orig.zone with | .graveyard _ => true | _ => false then
    resolutionCast ||
      (g.playPermissionsFor p orig).any (fun pm =>
        pm.fromGraveyard && pm.isCleanAlt &&
          pm.extraCost?.all (fun ec =>
            g.canPayLife p ec.payLife &&
              g.costPicksPayable p (some orig.id) (costPicksOfCostSpec ec) (exileGraveyardSource := true)) &&
          pm.filter?.all (fun pred => EvalExpr.evalObjectPred g { controller := p } (.live fdProbe) pred)) ||
      (isDiscardableCard orig &&
        (g.controlsStaticPlayFromZone p fdProbe .graveyard ||
          (orig.zone == .graveyard p && orig.owner == p &&
            ((g.staticPlayFromZoneExtraCost? p fdProbe .graveyard).any fun (ec, _) =>
              g.canPayLife p ec.payLife &&
                g.costPicksPayable p (some orig.id) (costPicksOfCostSpec ec) (exileGraveyardSource := true)))))
  else true

/-- Whether `p` may begin to cast `o` face down via Morph or Disguise (CR 702.37a–c / 702.168a–b / 708.2). -/
def canCastMorphFaceDown (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let evalO := unmaskExiledForPlay o
  let kwFace := { g.playBaseCard o with keywords := g.currentKeywords evalO }
  let fdFace := morphCharacteristicFace kwFace.disguiseCost?.isSome
  let perms := g.playPermissionsFor p o
  let cleanPerms :=
    perms.filter fun pm =>
      pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace o pm (some fdFace)
  kwFace.morphCost?.isSome &&
    g.canPlayFaceDownFromOrigin p o &&
    !g.splitSecondOnStack && !g.combatLocksNonManaAbilities &&
    !g.opponentsCantCastOnActiveTurn p && !g.spellNameForbidden "" &&
    !g.cantCastSpellsThisTurn p &&
    !g.cantCastCardFromZone p evalO &&
    (g.spellCastRuleForbiddenError? p o fdFace).isNone &&
    g.mayPlay p o &&
    (if perms.isEmpty then
      g.timingAllowsCast p morphSpellFace (card? := some o) &&
        (o.zone != .exile ||
          (g.exiledBySourceExtraCost? p o).all fun ec =>
            g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec))
     else
      cleanPerms.any (fun pm =>
        pm.extraCost?.all (fun ec =>
          g.canPayLife p ec.payLife &&
            g.costPicksPayable p (some o.id) (costPicksOfCostSpec ec)
              (exileGraveyardSource := o.zone == .graveyard p)) &&
          ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
            g.timingAllowsCast p morphSpellFace (card? := some o))) ||
        (g.mayCastExiledBySource p o &&
          (g.exiledBySourceExtraCost? p o).all (fun ec =>
            g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
          g.timingAllowsCast p morphSpellFace (card? := some o)))

/-- Legal player candidates for a `CostItem.havePlayerGainLife` cost, handling
`.chosenBy` before a player has been selected into `env.chosenPlayers`
(CR 118.9 / Invigorate Ruling 2449). -/
def havePlayerGainLifeCandidates (g : Game) (env : EvalEnv) (who : PlayerExpr) : Array PlayerId :=
  let raw :=
    match who with
    | .chosenBy _ _ flt => EvalExpr.evalPlayerFilter g env flt
    | _ => EvalExpr.evalPlayer g env who
  raw.filter fun pid => g.stillInGame pid && !g.playerCantGainLife pid

/-- Candidates `p` may choose to behold `quality` (battlefield permanents controlled by `p`
plus discardable hand cards, excluding `excluded`, CR 701.4). -/
def beholdQualityCandidates (g : Game) (p : PlayerId) (quality : CardSubtype)
    (excluded : Array ObjectId := #[]) (creaturesOnly : Bool := false) :
    Array ObjectId :=
  let perms := ((g.permanentsOf p).filter fun o =>
    !excluded.contains o.id && g.hasSubtype o quality && (!creaturesOnly || g.isCreature o)).map (·.id)
  let hands := (((g.findPlayer? p).map (·.hand)).getD #[]).filter fun id =>
    !excluded.contains id &&
      (g.findObject? id).any fun card =>
        isDiscardableCard card && g.hasSubtype card quality && (!creaturesOnly || g.isCreature card)
  perms ++ hands

/-- Whether `p` can currently pay the non-mana picks, life, and opponent-life-gain
costs of static alternative `CostSpec` `cs` (CR 118.9 / Invigorate Ruling 2449). -/
def canPayStaticAltCostNonMana (g : Game) (p : PlayerId) (spellId : ObjectId) (cs : CostSpec)
    (exileGySource : Bool := false) : Bool :=
  let env : EvalEnv := { controller := p, sourceId := some spellId }
  let nonXLife : Nat :=
    cs.items.foldl (fun acc item =>
      match item with
      | .payLife v =>
        if v.usesChosenX then acc
        else acc + (EvalExpr.evalValue g env v).toNat
      | _ => acc) 0
  let nonXMill : Nat :=
    cs.items.foldl (fun acc item =>
      match item with
      | .mill v =>
        if v.usesChosenX then acc
        else acc + (EvalExpr.evalValue g env v).toNat
      | _ => acc) 0
  let millOk : Bool :=
    nonXMill == 0 || ((g.findPlayer? p).map (·.library.size)).getD 0 ≥ nonXMill
  let itemsOk : Bool :=
    cs.items.all fun item =>
      match item with
      | .mana _ | .payGenericValue _ | .waterbend _ | .payLife _
      | .discard _ .entireHand | .putCounters _ .poison .payer | .mill _ => true
      | .payPlayerCounters (.count (.const _)) _ => true
      | .havePlayerGainLife who _ => !(g.havePlayerGainLifeCandidates env who).isEmpty
      | .behold sub cnt _ => (g.beholdQualityCandidates p sub #[spellId]).size ≥ cnt
      | .sacrifice (.count .chosenX) (.filter _) | .sacrifice (.count (.const 0)) (.filter _)
      | .sacrifice (.countDistinctNames .chosenX) (.filter _) | .sacrifice (.countDistinctNames (.const 0)) (.filter _)
      | .discard (.count .chosenX) .hand | .discard (.count (.const 0)) .hand
      | .discard (.countDistinctNames .chosenX) .hand | .discard (.countDistinctNames (.const 0)) .hand
      | .discard (.count .chosenX) (.matching _) | .discard (.count (.const 0)) (.matching _)
      | .discard (.countDistinctNames .chosenX) (.matching _) | .discard (.countDistinctNames (.const 0)) (.matching _)
      | .exile (.count .chosenX) _ (.filter _) _ | .exile (.count (.const 0)) _ (.filter _) _
      | .exile (.totalManaValueExact .chosenX _) _ (.filter _) _
      | .exile (.countDistinctNames .chosenX) _ (.filter _) _ | .exile (.countDistinctNames (.const 0)) _ (.filter _) _
      | .putIntoGraveyard (.count .chosenX) _ (.filter _) | .putIntoGraveyard (.count (.const 0)) _ (.filter _)
      | .putIntoGraveyard (.countDistinctNames .chosenX) _ (.filter _) | .putIntoGraveyard (.countDistinctNames (.const 0)) _ (.filter _)
      | .removeCounters (.count .chosenX) _ (.filter _) _ _ | .removeCounters (.count (.const 0)) _ (.filter _) _ _
      | .removeCounters (.countDistinctNames .chosenX) _ (.filter _) _ _ | .removeCounters (.countDistinctNames (.const 0)) _ (.filter _) _ _
      | .tapObjects (.count .chosenX) _ | .tapObjects (.count (.const 0)) _
      | .tapObjects (.countDistinctNames .chosenX) _ | .tapObjects (.countDistinctNames (.const 0)) _
      | .untapObjects (.count .chosenX) _ | .untapObjects (.count (.const 0)) _
      | .untapObjects (.countDistinctNames .chosenX) _ | .untapObjects (.countDistinctNames (.const 0)) _
      | .returnToHand (.count .chosenX) (.filter _) | .returnToHand (.count (.const 0)) (.filter _)
      | .returnToHand (.countDistinctNames .chosenX) (.filter _) | .returnToHand (.countDistinctNames (.const 0)) (.filter _)
      | .putOnLibrary (.count .chosenX) _ (.filter _) _ | .putOnLibrary (.count (.const 0)) _ (.filter _) _
      | .putOnLibrary (.countDistinctNames .chosenX) _ (.filter _) _ | .putOnLibrary (.countDistinctNames (.const 0)) _ (.filter _) _
      | .blight .chosenX | .blight (.const 0) => true
      | other => (optionalCostPickOfItem? other).isSome
  let picks := costPicksOfEntwineWithX cs 0
  let playerCtrsOk :=
    cs.fixedPlayerCounterCosts.all fun (k, n) => g.canPayPlayerCounters p k n
  itemsOk &&
    g.canPayLife p nonXLife &&
    playerCtrsOk &&
    millOk &&
    (picks.isEmpty || g.costPicksPayable p (some spellId) picks (exileGraveyardSource := exileGySource))

/-- Whether escape `CostSpec` `cs` is currently payable for `p` casting `rawFace` (`checkId`),
allowing a sacrifice/discard additional cost on `rawFace` to supply graveyard cards
(CR 601.2h / SPG ruling 1994). -/
def escapeCostPayable (g : Game) (p : PlayerId) (checkId : ObjectId) (rawFace : CardDef)
    (cs : CostSpec) : Bool :=
  let hasSacOrDiscAdditional :=
    rawFace.additionalCosts.any fun ac =>
      ac.cost.items.any fun | .sacrifice .. | .discard .. => true | _ => false
  let nonDeferredCs : CostSpec :=
    if !hasSacOrDiscAdditional then cs
    else
      { cs with
        items := cs.items.filter fun
          | .exile _ zs .. => !zs.zones.contains .graveyard
          | _ => true }
  g.canPayLife p cs.payLife &&
    g.canPayStaticAltCostNonMana p checkId nonDeferredCs (exileGySource := true)

/-- All legal non-beam-me-up graveyard cast permissions for `p` casting `o` as `rawFace`
(CR 601.2b / 118.9a / SPG ruling 1998): static graveyard permission (`.normalStatic`),
payable Flashback costs (`.flashback cs`), and payable Escape costs (`.escape cs`). -/
def legalGraveyardCastOptions (g : Game) (p : PlayerId) (o : GameObject) (rawFace : CardDef)
    (hadFlashbackPerm : Bool := g.flashbackUntilEot o)
    (hadHarmonizePerm : Bool := g.harmonizeUntilEot o) : Array GyCastOption := Id.run do
  if o.zone != .graveyard o.owner then return #[]
  let mut out : Array GyCastOption := #[]
  let checkObj := if rawFace == g.baseCard o then o else { o with printed := rawFace }
  let hasExplicitGyPerm :=
    let perms := (g.allPlayPermissionsFor p o).filter (fun pm =>
      pm.fromGraveyard && g.playPermMatchesFace o pm (some rawFace))
    if g.isAdventureFace o (some rawFace) then perms.any (!·.fromAdventure)
    else perms.any (!·.asAdventureOnly)
  if hasExplicitGyPerm || g.controlsNonOneShotStaticPlayFromZone p checkObj .graveyard ||
      g.hasSelfStaticPlayFromZone p o rawFace .graveyard ||
      ((g.staticPlayFromZoneExtraCost? p checkObj .graveyard).any fun (ec, _) =>
        g.costPicksPayable p none (costPicksOfCostSpec ec)) then
    out := out.push .normalStatic
  if let some (eid, ck?, sub?) := g.activeGyOneShotGrant? p checkObj then
    out := out.push (.oneShotStatic eid ck? sub?)
  if o.owner == p then
    for cs in g.playableFlashbackCosts o rawFace hadFlashbackPerm do
      let nonDiscCs : CostSpec := { cs with items := cs.items.filter fun | .discard .. => false | _ => true }
      let extraPicks := costPicksOfCostSpec nonDiscCs
      let fbBeholdOk := cs.items.all fun
        | .behold sub cnt _ => g.beholdCandidateCount p sub (some o.id) ≥ cnt
        | _ => true
      if (!Game.flashbackRequiresDiscard cs || (g.discardableHandIds p).any (· != o.id)) &&
          g.canPayLife p cs.payLife && fbBeholdOk &&
          (extraPicks.isEmpty || g.costPicksPayable p (some o.id) extraPicks) then
        out := out.push (.flashback cs)
    for cs in g.playableHarmonizeCosts o rawFace hadHarmonizePerm do
      let extraPicks := costPicksOfCostSpec cs
      let hBeholdOk := cs.items.all fun
        | .behold sub cnt _ => g.beholdCandidateCount p sub (some o.id) ≥ cnt
        | _ => true
      if g.canPayLife p cs.payLife && hBeholdOk &&
          (extraPicks.isEmpty || g.costPicksPayable p (some o.id) extraPicks) then
        out := out.push (.harmonize cs)
    for cs in g.playableEscapeCosts p o rawFace do
      if g.escapeCostPayable p o.id rawFace cs then
        out := out.push (.escape cs)
    for cs in g.playableMayhemCosts p o rawFace do
      if g.canPayLife p cs.payLife then
        out := out.push (.mayhem cs)
    for cs in g.selfGraveyardExtraCosts p o rawFace do
      if g.canPayLife p cs.payLife &&
          (if isSimpleSelfGyExtraCost cs then
            let needsDisc := cs.items.any fun | .discard .. => true | _ => false
            !needsDisc || !(g.discardableHandIdsMatching p (discardPredOfCostSpec? cs) (some o.id)).isEmpty
          else
            g.costPicksPayable p (some o.id) (costPicksOfCostSpec cs)) then
        out := out.push (.selfGraveyardExtra cs)
    for cs in g.selfGraveyardAltCosts p o rawFace do
      if g.canPayStaticAltCostNonMana p o.id cs then
        out := out.push (.selfGraveyardAlt cs)
    for cs in g.playableGraveyardWarpCosts p o rawFace do
      if g.canPayStaticAltCostNonMana p o.id cs then
        out := out.push (.warp cs)
    for cs in g.playableGraveyardBlitzCosts p o rawFace do
      if g.canPayStaticAltCostNonMana p o.id cs then
        out := out.push (.blitz cs)
    for cs in g.playableGraveyardBestowCosts p o rawFace do
      let bestowProbe := { o with printed := rawFace, status := { o.status with bestowed := true } }
      if !(g.legalAuraTargetsOf p bestowProbe).isEmpty &&
          g.canPayStaticAltCostNonMana p o.id cs (exileGySource := true) then
        out := out.push (.bestow cs)
    if rawFace.otherFace.any (!·.isLand) then
      for cs in rawFace.disturbCosts do
        if g.canPayStaticAltCostNonMana p o.id cs then
          out := out.push (.disturb cs)
    if g.canCastWithJumpStart p o rawFace then
      out := out.push .jumpStart
  return out

/-- True when `face` has Suspend and no printed mana cost (CR 118.6 / 702.62a),
so it cannot be cast for its nonexistent mana cost without an alternative cost. -/
def isNoManaCostSuspendCard (face : CardDef) : Bool :=
  face.manaCost.symbols.isEmpty &&
    face.keywords.any (fun | .suspend _ _ => true | _ => false)

/-- All active static `CostModification.alternativeCost` / `.alternativeFree` options on `spell`
(`face`), on battlefield/command permanents (e.g. Dragon's Smile, Darksteel Monolith), and from
active player rules (`nextSpellPayLifeEqualManaValue`, `nextSpellFree`; CR 118.9a).
Collects every applicable option (deduplicated) rather than stopping at the first source so an
unpayable alternative never hides a legal free/other alternative and casters can choose when
multiple alternatives are legal. -/
def spellStaticAltCostOptions (g : Game) (p : PlayerId) (spell : GameObject) (face : CardDef)
    (origZoneKind : ZoneKind := spell.zone.kind)
    (origPerm? : Option PlayPermission := none) : Array StaticAltCostOption := Id.run do
  let mut out : Array StaticAltCostOption := #[]
  let pushUnique (acc : Array StaticAltCostOption) (opt : StaticAltCostOption) :
      Array StaticAltCostOption :=
    if acc.contains opt then acc else acc.push opt
  let selfEnv : EvalEnv := { controller := p, sourceId := some spell.id }
  let spellObj : GameObject :=
    { spell with
      zone := .stack
      controller := some p
      printed := face
      status := { spell.status with faceDown := (face.name == "") } }
  for ab in g.staticAbilities spellObj do
    match ab with
    | .costModifier cond? .thisSpell (.alternativeCost cs _) =>
      if cond?.all (EvalExpr.evalCondition g selfEnv) then
        out := pushUnique out { cost := cs, onceSourceId? := none, isSelfAlt := true }
    | _ => pure ()
  let mv := g.actualCastManaValue spell face
  let spellView := EvalExpr.spellFaceView g spell face p mv
  let peerObjs := g.battlefield ++ g.zoneObjects .command
  for o in peerObjs do
    let srcCtrl := (g.controllerOf o).getD o.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      for ab in g.staticAbilities o do
        match ab with
        | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly onceEachTurn secondFromZone? exceptCtrlTurn) mod =>
          let fromZOk :=
            match fromZone?, secondFromZone? with
            | none, none => true
            | some z1, none => origZoneKind == z1
            | none, some z2 => origZoneKind == z2
            | some z1, some z2 => origZoneKind == z1 || origZoneKind == z2
          if activeZones.contains o.zone.kind &&
              EvalExpr.matchesPlayerFilter g env casterFilter p &&
              (!duringYourTurnOnly ||
                (if casterFilter.relation == .anyPlayer then g.isOnActiveTeam p else g.isOnActiveTeam srcCtrl)) &&
              (!exceptCtrlTurn || !g.isOnActiveTeam p) &&
              (!onceEachTurn || !g.optionalOnceUsedThisTurn o.id) &&
              notFrom?.all (fun zk => origZoneKind != zk) &&
              fromZOk &&
              nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n) &&
              cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.evalObjectPred g env spellView spellPred then
            match mod with
            | .alternativeFree =>
              out := pushUnique out {
                cost := CostSpec.ofMana ManaCost.zero
                onceSourceId? := if onceEachTurn then some o.id else none
                isSelfAlt := false }
            | .alternativeCost cs _ =>
              let resolvedCs : CostSpec := {
                cs with
                items := cs.items.map fun
                  | .payLife (.objectStat .manaValue .this) => .payLife (.const (Int.ofNat mv))
                  | item => item
              }
              out := pushUnique out {
                cost := resolvedCs
                onceSourceId? := if onceEachTurn then some o.id else none
                isSelfAlt := false }
            | _ => pure ()
        | _ => pure ()
  let ruleEnv : EvalEnv := { controller := p }
  for (_, eff) in g.activeEffects do
    match eff with
    | .playerRule q (.nextSpellPayLifeEqualManaValue spellPred) d =>
      if q == p && g.durationActive d &&
          (match spellPred with
           | .anyObject => true
           | _ => EvalExpr.evalObjectPred g ruleEnv spellView spellPred) then
        out := pushUnique out {
          cost := CostSpec.ofItem (.payLife (.const (Int.ofNat mv)))
          onceSourceId? := none
          isSelfAlt := false }
    | .playerRule q (.nextSpellFree spellPred) d =>
      if q == p && g.durationActive d &&
          (match spellPred with
           | .anyObject => true
           | _ => EvalExpr.evalObjectPred g ruleEnv spellView spellPred) then
        out := pushUnique out {
          cost := CostSpec.ofMana ManaCost.zero
          onceSourceId? := none
          isSelfAlt := false }
    | _ => pure ()
  let activePerms : Array PlayPermission :=
    match origPerm? with
    | some pm => #[pm]
    | none => g.playPermissionsFor p spell
  for pm in activePerms do
    if let some fp := pm.optionalFreeCastFilter? then
      if EvalExpr.evalObjectPred g ruleEnv spellView fp then
        out := pushUnique out {
          cost := CostSpec.ofMana ManaCost.zero
          onceSourceId? := none
          isSelfAlt := false }
  return out

/-- First active static `CostModification.alternativeCost` / `.alternativeFree` on `spell` (`face`),
if any (convenience projection of `spellStaticAltCostOptions`; CR 118.9a). -/
def spellStaticAltCostInfo? (g : Game) (p : PlayerId) (spell : GameObject) (face : CardDef)
    (origZoneKind : ZoneKind := spell.zone.kind) : Option (CostSpec × Option ObjectId × Bool) :=
  (g.spellStaticAltCostOptions p spell face origZoneKind)[0]?.map fun opt =>
    (opt.cost, opt.onceSourceId?, opt.isSelfAlt)

def spellStaticAltCostWithSource? (g : Game) (p : PlayerId) (spell : GameObject) (face : CardDef)
    (origZoneKind : ZoneKind := spell.zone.kind) : Option (CostSpec × Option ObjectId) :=
  (g.spellStaticAltCostInfo? p spell face origZoneKind).map fun (cs, src?, _) => (cs, src?)

/-- Active static `CostModification.alternativeCost` on `spell` (`face`), if any (CR 118.9a). -/
def spellStaticAltCostSpec? (g : Game) (p : PlayerId) (spell : GameObject) (face : CardDef)
    (origZoneKind : ZoneKind := spell.zone.kind) : Option CostSpec :=
  (g.spellStaticAltCostWithSource? p spell face origZoneKind).map Prod.fst

/-- Phased-in battlefield permanents controlled by `caster` that may be sacrificed to pay
an Emerge option with `fromQuality?` (CR 702.119a–c): creatures when `fromQuality? = none`,
or `[quality]` permanents when `fromQuality? = some pred`, excluding `spellId` and permanents
that can't be sacrificed. -/
def eligibleEmergeSacrifices (g : Game) (caster : PlayerId) (spellId : ObjectId)
    (fromQuality? : Option ObjectPred := none) : Array GameObject :=
  match fromQuality? with
  | none =>
    (g.creaturesControlledBy caster).filter fun perm =>
      perm.id != spellId && !g.cantSacrificeObject caster perm
  | some pred =>
    let env : EvalEnv := { controller := caster, sourceId := some spellId }
    (g.permanentsOf caster).filter fun perm =>
      perm.id != spellId && !g.cantSacrificeObject caster perm &&
        EvalExpr.evalObjectPred g env (.live perm) pred

/-- Whether `p` has an available alternative cost to cast a no-mana-cost Suspend card
`o` (`face`) (CR 118.6a). -/
def hasNoManaCostAltCast (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef)
    (perms : Array PlayPermission) (checkId : ObjectId := o.id)
    (origZoneKind : ZoneKind := o.zone.kind) : Bool :=
  perms.any (fun pm =>
    pm.withoutManaCost || pm.payLifeEqualManaValue || pm.foretellCost?.isSome ||
      pm.waterbendManaValue || pm.altCost?.isSome) ||
    (g.spellStaticAltCostOptions p o face (origZoneKind := origZoneKind)).any
      (fun opt => g.canPayStaticAltCostNonMana p checkId opt.cost) ||
    (g.freerunningConditionMet p &&
      let spellObj : GameObject :=
        { o with
          zone := .stack
          controller := some p
          printed := face
          status := { o.status with faceDown := (face.name == "") } }
      let kws := KeywordAbility.merge (g.currentKeywords spellObj) (g.currentKeywords o)
      let granted := g.staticSpellKeywordGrants p spellObj ++ g.matchingNextSpellKeywords p spellObj
      (spellFreerunningCosts { face with keywords := KeywordAbility.merge kws granted }).any
        (g.canPayStaticAltCostNonMana p checkId)) ||
    (g.surgeConditionMet p (some checkId) &&
      let spellObj : GameObject :=
        { o with
          zone := .stack
          controller := some p
          printed := face
          status := { o.status with faceDown := (face.name == "") } }
      let kws := KeywordAbility.merge (g.currentKeywords spellObj) (g.currentKeywords o)
      let granted := g.staticSpellKeywordGrants p spellObj ++ g.matchingNextSpellKeywords p spellObj
      (spellSurgeCosts { face with keywords := KeywordAbility.merge kws granted }).any
        (g.canPayStaticAltCostNonMana p checkId)) ||
    (let spellObj : GameObject :=
       { o with
         zone := .stack
         controller := some p
         printed := face
         status := { o.status with faceDown := (face.name == "") } }
     let kws := KeywordAbility.merge (g.currentKeywords spellObj) (g.currentKeywords o)
     let granted := g.staticSpellKeywordGrants p spellObj ++ g.matchingNextSpellKeywords p spellObj
     let prCosts := spellProwlCosts { face with keywords := KeywordAbility.merge kws granted }
     !prCosts.isEmpty && g.prowlConditionMet p spellObj &&
       prCosts.any (g.canPayStaticAltCostNonMana p checkId)) ||
    (let spellObj : GameObject :=
       { o with
         zone := .stack
         controller := some p
         printed := face
         status := { o.status with faceDown := (face.name == "") } }
     let kws := KeywordAbility.merge (g.currentKeywords spellObj) (g.currentKeywords o)
     let granted := g.staticSpellKeywordGrants p spellObj ++ g.matchingNextSpellKeywords p spellObj
     let emOpts := spellEmergeOptions { face with keywords := KeywordAbility.merge kws granted }
     emOpts.any fun opt =>
       !(g.eligibleEmergeSacrifices p checkId opt.fromQuality?).isEmpty &&
         g.canPayStaticAltCostNonMana p checkId opt.cost)

/-- Whether casting `o` (`face`) from its current zone (respecting any explicit
`origPermOverride`, `sneakCost`, or `sneakAttacker`) can still legally announce a
zone-agnostic alternative cost such as Overload or Cleave at CR 601.2b
(CR 118.9a / 702.96a / 702.148a). -/
def canAnnounceCleanSpellAlt (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef)
    (origPermOverride : Option PlayPermission := none)
    (sneakCost : Option ManaCost := none)
    (sneakAttacker : Option ObjectId := none)
    (excludeStackId : Option ObjectId := none) : Bool :=
  if sneakCost.isSome || sneakAttacker.isSome then false
  else
    match origPermOverride with
    | some pm => pm.isCleanAlt
    | none =>
      if o.zone == .hand p || o.zone == .command then
        g.timingAllowsCast p face (excludeStackId := excludeStackId) (card? := some o) ||
          (g.playPermissionsFor p o).any fun pm =>
            pm.isCleanAlt && !pm.asAdventureOnly && !g.castSpellsOnlyAsSorcery p && pm.ignoreTiming
      else if o.zone == .graveyard o.owner then
        let gyOpts := g.legalGraveyardCastOptions p o face
        let checkObj := if face == g.baseCard o then o else { o with printed := face }
        let hasCleanExplicitGyPerm :=
          let perms := (g.playPermissionsFor p o).filter (fun pm =>
            pm.fromGraveyard && pm.isCleanAlt && g.playPermMatchesFace o pm (some face))
          if g.isAdventureFace o (some face) then perms.any (!·.fromAdventure)
          else perms.any (!·.asAdventureOnly)
        let hasCleanStaticGy :=
          g.controlsStaticPlayFromZone p checkObj .graveyard ||
            g.hasSelfStaticPlayFromZone p o face .graveyard ||
            ((g.staticPlayFromZoneExtraCost? p checkObj .graveyard).any fun (ec, _) =>
              g.costPicksPayable p none (costPicksOfCostSpec ec))
        hasCleanExplicitGyPerm || hasCleanStaticGy ||
          gyOpts.any fun
            | .selfGraveyardExtra _ | .jumpStart => true
            | _ => false
      else if o.zone == .exile then
        let perms := g.playPermissionsFor p o
        perms.any (fun pm =>
          pm.isCleanAlt && !pm.asAdventureOnly &&
            g.playPermMatchesFace o pm (some face) &&
            ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
              g.timingAllowsCast p face (excludeStackId := excludeStackId) (card? := some o)) &&
            pm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec))) ||
          (g.mayCastExiledBySource p o &&
            g.timingAllowsCast p face (excludeStackId := excludeStackId) (card? := some o) &&
            (g.exiledBySourcePlayPermission? p o).all PlayPermission.isCleanAlt)
      else if o.zone == .library p then
        (g.libraryTopPlayPermissionsFor p o).any (fun pm =>
          pm.isCleanAlt && !pm.asAdventureOnly &&
            g.playPermMatchesFace o pm (some face) &&
            ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
              g.timingAllowsCast p face (excludeStackId := excludeStackId) (card? := some o))) ||
          (((g.isCreature o && g.controlsCastCreaturesFromTop p) ||
            g.controlsStaticPlayFromZone p o .library) &&
            g.timingAllowsCast p face (excludeStackId := excludeStackId) (card? := some o))
      else
        true

/-- Whether `p` may begin to cast `o` using its front-face characteristics (CR 601.3). -/
def canCastFrontFace (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let bc0 := g.playBaseCard o
  let rawFace := if bc0.isSplitCard then bc0.leftSplitCardDef else bc0
  let o := if bc0.isSplitCard then { o with printed := rawFace } else o
  let evalO := unmaskExiledForPlay o
  let fromGraveyard := o.zone == .graveyard o.owner
  let gyOpts := if fromGraveyard then g.legalGraveyardCastOptions p evalO rawFace else #[]
  let perms := g.playPermissionsFor p o ++ g.libraryTopPlayPermissionsFor p o
  let frontPerms := perms.filter fun pm =>
    !pm.asAdventureOnly && g.playPermMatchesFace o pm (some rawFace)
  !g.isLand evalO && !g.splitSecondOnStack && !g.combatLocksNonManaAbilities &&
  !g.opponentsCantCastOnActiveTurn p && !g.spellNameForbidden (g.name evalO) &&
  !g.cantCastSpellsThisTurn p &&
  !g.cantCastCardFromZone p evalO &&
  (!Game.isNoManaCostSuspendCard rawFace || g.hasNoManaCostAltCast p o rawFace perms) &&
  (g.spellCastRuleForbiddenError? p evalO rawFace).isNone &&
  (!fromGraveyard || !gyOpts.isEmpty) &&
  (o.zone != .library p || g.isCreature evalO || g.controlsStaticPlayFromZone p evalO .library ||
    !(g.libraryTopPlayPermissionsFor p o).isEmpty) &&
  g.mayPlay p o &&
  g.graveyardCastThresholdMet p o.id rawFace &&
  (if perms.isEmpty then
    g.timingAllowsCast p rawFace (card? := some o) &&
      (o.zone != .exile ||
        (g.exiledBySourceExtraCost? p o).all fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec))
   else
    frontPerms.any (fun perm =>
      ((!g.castSpellsOnlyAsSorcery p && perm.ignoreTiming) || g.timingAllowsCast p rawFace (card? := some o)) &&
        (!perm.payLifeEqualManaValue || g.canPayLife p (g.faceManaValue o (some rawFace))) &&
        perm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec))) ||
      (o.zone == .exile && g.hasSelfStaticPlayFromZone p o rawFace .exile &&
        g.timingAllowsCast p rawFace (card? := some o)) ||
      (g.mayCastExiledBySource p o && g.timingAllowsCast p rawFace (card? := some o) &&
        (g.exiledBySourceExtraCost? p o).all fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec))) &&
  (g.mandatorySacrificeError? p o.id rawFace).isNone &&
  -- Untargeted permanents, and untargeted instants/sorceries with a modeled
  -- effect (e.g. Night's Whisper), may be proposed (CR 601.3).
  if rawFace.isModal then
    let tcs := g.evalLayer3 evalO
    rawFace.modes.any (fun e =>
      let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
      g.modeIsChoosable p m (some o.id)) ||
      rawFace.allowsZeroTargets
  else if rawFace.requiresTarget then
    -- CR 601.2b–c / 702.33d,g: a target-replacing kicker may be chosen, so legal kicked
    -- targets (Galadriel's Dismissal's player) suffice when no unkicked target is legal.
    -- CR 118.9a / 702.96a / 702.148a: Overload/Cleave target relaxation applies only when
    -- a clean alternative cost can still be announced from `o`'s zone.
    let allowCleanAlt := g.canAnnounceCleanSpellAlt p o rawFace
    rawFace.allowsZeroTargets ||
      g.castFaceHasLegalTarget p rawFace (g.evalLayer3 evalO) (some o.id)
        (allowOverload := allowCleanAlt) (allowCleave := allowCleanAlt)
  else rawFace.isPermanentCard || rawFace.spellEffect.isSome || rawFace.isModal

/-- Whether `orig` may be cast converted (as its back face via More Than Meets the Eye,
CR 702.162a / 601.3 / 712.8a,d) from its origin zone. -/
def canPlayConvertedFromOrigin (g : Game) (p : PlayerId) (orig : GameObject)
    (backFace : CardDef) (resolutionCast : Bool := false) : Bool :=
  let backObj : GameObject :=
    { orig with
      printed := backFace
      status := { orig.status with transformed := true } }
  if orig.zone == .library p then
    resolutionCast ||
      (backFace.isCreature && g.controlsCastCreaturesFromTop p) ||
      (g.libraryTopPlayPermissionsFor p orig).any (fun pm =>
        pm.isCleanAlt && g.playPermMatchesFace orig pm (some backFace)) ||
      g.controlsStaticPlayFromZone p backObj .library
  else if match orig.zone with | .graveyard _ => true | _ => false then
    resolutionCast ||
      (g.playPermissionsFor p orig).any (fun pm =>
        pm.fromGraveyard && pm.isCleanAlt &&
          pm.extraCost?.all (fun ec =>
            g.canPayLife p ec.payLife &&
              g.costPicksPayable p (some orig.id) (costPicksOfCostSpec ec) (exileGraveyardSource := true)) &&
          g.playPermMatchesFace orig pm (some backFace)) ||
      (isDiscardableCard orig &&
        (g.controlsStaticPlayFromZone p backObj .graveyard ||
          (orig.zone == .graveyard p && orig.owner == p &&
            ((g.staticPlayFromZoneExtraCost? p backObj .graveyard).any fun (ec, _) =>
              g.canPayLife p ec.payLife &&
                g.costPicksPayable p (some orig.id) (costPicksOfCostSpec ec) (exileGraveyardSource := true)))))
  else true

/-- Whether `p` may begin to cast `o` converted via More Than Meets the Eye (CR 702.162a). -/
def canCastMoreThanMeetsTheEye (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let evalO := unmaskExiledForPlay o
  let bc := g.playBaseCard o
  let kwFace := { bc with keywords := g.currentKeywords evalO }
  let mtmteCosts := spellMoreThanMeetsTheEyeCosts kwFace
  match bc.otherFace with
  | none => false
  | some back =>
    if mtmteCosts.isEmpty || back.isLand then false
    else
      let backFace : CardDef :=
        { back with
          isToken := bc.isToken
          otherFace := some { bc with isToken := bc.isToken, otherFace := none } }
      let backObj : GameObject :=
        { evalO with
          printed := backFace
          status := { evalO.status with transformed := true } }
      let perms := g.playPermissionsFor p o
      let cleanPerms :=
        perms.filter fun pm =>
          pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace o pm (some backFace)
      g.canPlayConvertedFromOrigin p o backFace &&
        !g.splitSecondOnStack && !g.combatLocksNonManaAbilities &&
        !g.opponentsCantCastOnActiveTurn p && !g.spellNameForbidden backFace.name &&
        !g.cantCastSpellsThisTurn p &&
        !g.cantCastCardFromZone p evalO &&
        (g.spellCastRuleForbiddenError? p o backFace).isNone &&
        (g.castRestrictionError? p o.id backFace).isNone &&
        (g.mandatorySacrificeError? p o.id backFace).isNone &&
        g.mayPlay p o &&
        mtmteCosts.any (fun cs => g.canPayStaticAltCostNonMana p o.id cs) &&
        (if perms.isEmpty then
          g.timingAllowsCast p backFace (card? := some o) &&
            (o.zone != .exile ||
              (g.exiledBySourceExtraCost? p o).all fun ec =>
                g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec))
         else
          cleanPerms.any (fun pm =>
            pm.extraCost?.all (fun ec =>
              g.canPayLife p ec.payLife &&
                g.costPicksPayable p (some o.id) (costPicksOfCostSpec ec)
                  (exileGraveyardSource := o.zone == .graveyard p)) &&
              ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
                g.timingAllowsCast p backFace (card? := some o))) ||
            (g.mayCastExiledBySource p o &&
              (g.exiledBySourceExtraCost? p o).all (fun ec =>
                g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
              g.timingAllowsCast p backFace (card? := some o))) &&
        (if backFace.isModal then
          let tcs := g.evalLayer3 backObj
          backFace.modes.any (fun e =>
            let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
            g.modeIsChoosable p m (some o.id)) ||
            backFace.allowsZeroTargets
         else if backFace.requiresTarget then
          backFace.allowsZeroTargets ||
            g.castFaceHasLegalTarget p backFace (g.evalLayer3 backObj) (some o.id)
              (allowOverload := false) (allowCleave := false)
         else backFace.isPermanentCard || backFace.spellEffect.isSome || backFace.isModal)

/-- Whether `p` may begin to cast `o` (CR 601.3 / 702.37a / 702.162a). Having enough mana
in the pool is not required; mana abilities are activated at CR 601.2g. Additional
non-mana costs such as sacrificing a permanent must still be payable. -/
def canCast (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.canCastFrontFace p o || g.canCastMorphFaceDown p o || g.canCastMoreThanMeetsTheEye p o

/-- Back-face `CardDef` (with front face linked as `otherFace`) when `o` is a
modal double-faced card whose back face can be cast as a spell (CR 712.8b). -/
def modalBackFaceCardDef? (g : Game) (o : GameObject) : Option CardDef :=
  let bc := g.playBaseCard o
  match bc.otherFace with
  | some back =>
    if !back.isLand && !back.manaCost.symbols.isEmpty then
      some { back with
        isToken := bc.isToken
        otherFace := some { bc with isToken := bc.isToken, otherFace := none } }
    else none
  | none => none

/-- Back-face `CardDef` (with front face linked as `otherFace`) for any transforming DFC
cast transformed (Siege defeated CR 310.12b or Disturb CR 702.146a). -/
def transformedBackFaceCardDef? (g : Game) (o : GameObject) : Option CardDef :=
  let bc := g.playBaseCard o
  match bc.otherFace with
  | some back =>
    if !back.isLand then
      some { back with
        isToken := bc.isToken
        otherFace := some { bc with isToken := bc.isToken, otherFace := none } }
    else none
  | none => none

/-- Whether `p` may begin to cast the back face of modal double-faced card `o` (CR 712.8b). -/
def canCastBackFace (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match g.modalBackFaceCardDef? o with
  | none => false
  | some backFace =>
    let backObj : GameObject :=
      { o with printed := backFace, status := { o.status with transformed := true } }
    g.canCastFrontFace p backObj

/-- Back-face land `CardDef` (with front face linked as `otherFace`) when `o` is a
modal double-faced card (`isModalDfc == true`) whose back face is a land (CR 712.3 / 712.9). -/
def modalLandBackFaceCardDef? (g : Game) (o : GameObject) : Option CardDef :=
  let bc := g.playBaseCard o
  if !bc.isModalDfc then none
  else
    match bc.otherFace with
    | some back =>
      if back.isLand then
        some { back with
          isToken := bc.isToken
          isModalDfc := true
          otherFace := some { bc with isToken := bc.isToken, isModalDfc := true, otherFace := none } }
      else none
    | none => none

/-- Whether `p` may play the back-face land of modal double-faced card `o` (CR 712.3 / 712.9). -/
def canPlayBackFaceLand (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match g.modalLandBackFaceCardDef? o with
  | none => false
  | some backLand =>
    let backObj : GameObject :=
      { o with printed := backLand, status := { o.status with transformed := true } }
    g.mayPlayLand p backObj

/-- Whether `p` may begin to cast prototype card `o` as a prototyped spell (CR 702.160 / 719.3). -/
def canCastPrototyped (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let bc := g.playBaseCard o
  if isFaceDownMasked o then false
  else
    match bc.prototypeSpec? with
    | none => false
    | some (mc, pw, tw) =>
      let protoObj : GameObject := { o with printed := bc.prototypedCardDef mc pw tw }
      g.canCastFrontFace p protoObj

/-- Synthesize the fused spell `CardDef` combining both halves of a split card
with Fuse (`CR 702.102a–d`): combined mana cost, combined types/subtypes/colors,
left-then-right targets (right target slots shifted by `+left.slots.size`), and
left-then-right sequential resolution. -/
def fusedCardDef? (c : CardDef) : Option CardDef :=
  if !c.hasFuse then none
  else
    match c.splitFace with
    | none => none
    | some sf =>
      let leftSa := c.spellAbility
      let rightSa := sf.spellAbility
      let mergedSa? : Option SpellAbility :=
        match leftSa, rightSa with
        | some l, some r =>
          let slotShift := l.effect.targets.slots.size
          let rShifted := shiftEffectSlotsAndVars slotShift 16 r.effect
          let mergedTargets : TargetSpec := {
            slots := l.effect.targets.slots ++ rShifted.targets.slots
            crossSlotConstraints :=
              l.effect.targets.crossSlotConstraints ++ rShifted.targets.crossSlotConstraints
          }
          let mergedBody : Instruction := .seq #[l.effect.body, rShifted.body]
          some {
            effect := { targets := mergedTargets, body := mergedBody }
            additionalCosts := l.additionalCosts ++ r.additionalCosts
          }
        | some l, none => some l
        | none, some r => some r
        | none, none => none
      let pushU {α : Type} [BEq α] (a b : Array α) : Array α :=
        b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a
      some {
        name := c.combinedName
        manaCost := c.manaCost.addCost sf.manaCost
        colorIndicator :=
          match c.colorIndicator, sf.colorIndicator with
          | some a, some b => some (a.union b)
          | some a, none => some a
          | none, some b => some b
          | none, none => none
        supertypes := pushU c.supertypes sf.supertypes
        types := pushU c.types sf.types
        subtypes := pushU c.subtypes sf.subtypes
        isToken := c.isToken
        keywords := KeywordAbility.merge c.keywords sf.keywords
        spellAbility := mergedSa?
        staticAbilities := c.staticAbilities ++ sf.staticAbilities
      }

/-- Whether `p` may begin to cast the right half of split card `o` (CR 709.3a). -/
def canCastSplitRight (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match (g.playBaseCard o).rightSplitCardDef? with
  | none => false
  | some rightFace =>
    g.canCastFrontFace p { o with printed := rightFace }

/-- Whether `p` may begin to cast both halves of a Fuse split card `o` from hand (CR 702.102a). -/
def canCastFused (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  if o.zone != .hand p then false
  else
    match fusedCardDef? (g.baseCard o) with
    | none => false
    | some fusedFace =>
      g.canCastFrontFace p { o with printed := fusedFace }

/-- Evaluate the minimum number of objects required by a `CostCountSpec` (CR 118.3). -/
def costCountSpecNeed (g : Game) (env : EvalEnv) : CostCountSpec → Nat
  | .count valExpr => (EvalExpr.evalValue g env valExpr).toNat
  | .countDistinctNames valExpr => (EvalExpr.evalValue g env valExpr).toNat
  | _ => 1

/-- Candidate objects `p` may choose to pay a `CostItem.chooseObject` additional cost
(excluding `excludeId`, CR 118.8 / 601.2b,h). -/
def chooseObjectCostCandidates (g : Game) (p : PlayerId) (excludeId : ObjectId)
    (filters : Array ObjectFilter) : Array ObjectId := Id.run do
  let env : EvalEnv := { controller := p, sourceId := some excludeId }
  let mut out : Array ObjectId := #[]
  for f in filters do
    for v in EvalExpr.evalObjects g env f.toExpr do
      if let .live o := v then
        if o.id != excludeId && !out.contains o.id then
          out := out.push o.id
  return out

/-- Candidate cards in `p`'s hand matching `pred` to pay a `CostItem.reveal`
additional cost (excluding `excludeId`, CR 118.8 / 601.2b,h / 701.20). -/
def revealHandCostCandidates (g : Game) (p : PlayerId) (excludeId : ObjectId)
    (pred : ObjectPred) : Array ObjectId :=
  let env : EvalEnv := { controller := p, sourceId := some excludeId }
  (((g.findPlayer? p).map (·.hand)).getD #[]).filter fun id =>
    id != excludeId &&
      (g.findObject? id).any fun card =>
        isDiscardableCard card && EvalExpr.evalObjectPred g env (.live card) pred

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
        | .behold quality cnt _ =>
          g.beholdCandidateCount p quality (some o.id) ≥ cnt
        | .blight amtExpr =>
          let n := (EvalExpr.evalValue g env amtExpr).toNat
          n == 0 || !(g.blightCandidates p (some o.id) n).isEmpty
        | .sacrifice _ (.filter pred) =>
          (g.permanentsOf p).any (fun perm =>
            perm.id != o.id && !g.cantSacrificeObject p perm &&
              EvalExpr.evalObjectPred g env (.live perm) pred)
        | .discard _ .hand =>
          (g.discardableHandIds p).any (fun id => id != o.id)
        | .discard _ (.matching pred) =>
          (g.discardableHandIds p).any (fun id =>
            id != o.id && (g.findObject? id).any (fun c => EvalExpr.evalObjectPred g env (.live c) pred))
        | .forage =>
          g.costPicksPayable p (some o.id) #[.custom .forage]
        | .payLife amtExpr =>
          let n := (EvalExpr.evalValue g env amtExpr).toNat
          n == 0 || g.canPayLife p n
        | .chooseObject cnt filters =>
          let need := g.costCountSpecNeed env cnt
          need == 0 || (g.chooseObjectCostCandidates p o.id filters).size ≥ need
        | .reveal cnt pred =>
          let need := g.costCountSpecNeed env cnt
          need == 0 || (g.revealHandCostCandidates p o.id pred).size ≥ need
        | other =>
          match costPickOfItem? other with
          | some pk => g.costPicksPayable p (some o.id) #[pk]
          | none => true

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
  let hasX := (g.baseCard o).manaCost.containsX
  let anyType :=
    g.spellCanSpendAnyTypeMana { o with controller := some p } (g.baseCard o)
      (origPerm := origPerm) (useImplicitPermissions := useImplicitPermissions)
  let spend : ManaSpend :=
    g.withSpendAsAnyColor p
      { spell := true, fromHand := o.zone == .hand p
        castFromZone := some o.zone.kind
        supertypes := g.supertypes o, types := g.types o, subtypes := g.subtypes o
        isCommander := o.isCommander
        manaValue := g.objectManaValue o
        spellIsColorless := (g.colors o).isColorless
        spellIsMulticolored := (g.colors o).count ≥ 2
        spellColors := g.colors o
        spellHasDevoid := KeywordAbility.hasDevoid (g.currentKeywords o)
        spellNotOwnedByCaster := o.owner != p
        hasXInManaCost := hasX
        costContainsX := hasX
        spendAsAnyType := anyType }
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
    if !prop.gyCastAnnounced || prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome ||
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
        if prop.origPerm.any (fun pm => !pm.isCleanAlt) then
          none
        else if g.timingAllowsCast p altFace (excludeStackId := some prop.spellId) (card? := some preSpell) then
          some prop.origPerm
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
    let stackKws := g.currentKeywords spell
    let preKws := g.currentKeywords preSpell
    let preBaseKws :=
      let raw := (g.baseCard preSpell).keywords
      let tcs := g.evalLayer3 preSpell
      if tcs.isEmpty then raw else raw.map (HasTextChange.applyTextChanges tcs)
    -- Exclude self-static non-battlefield grants (e.g. `Max speed — Escalate {2}`, CR 702.178b)
    -- that already apply to `spell` on the stack so cumulative keywords are not doubled.
    let preOwnSelfKws : Array KeywordAbility :=
      if preSpell.status.faceDown then #[]
      else
        let rawStatics := (g.baseCard preSpell).staticAbilities
        let tcs := g.evalLayer3 preSpell
        let mappedStatics :=
          if tcs.isEmpty then rawStatics
          else rawStatics.map (HasTextChange.applyTextChanges tcs)
        mappedStatics.foldl (fun acc ab =>
          match g.extractNonBattlefieldSelfL6 preSpell prop.caster ab .keywords true with
          | some d => acc ++ d.addKw.filter (keywordFunctionsInZone spell.zone.kind)
          | none => acc) #[]
    let preExtra := (preBaseKws ++ preOwnSelfKws).foldl (fun acc k =>
      match acc.findIdx? (· == k) with
      | some i => acc.eraseIdxIfInBounds i
      | none => acc) preKws
    let granted := g.staticSpellKeywordGrants prop.caster spell ++ g.matchingNextSpellKeywords prop.caster spell
    KeywordAbility.merge (KeywordAbility.merge stackKws preExtra) granted

/-- Every Offspring `(OffspringOrigin, CostSpec)` instance currently on proposed spell `spell`,
preserving exact per-instance origin identity across printed occurrences, stack/origin-zone
Layer 6 effects, CR 400.7b static spell-keyword grants, and one-shot `nextSpellHasKeyword`
grants (CR 702.175a–b). -/
def proposedSpellOffspringInstances (g : Game) (prop : ProposedSpell) (spell : GameObject) :
    Array (OffspringOrigin × CostSpec) :=
  if isFaceDownMasked spell then
    g.currentOffspringInstances spell
  else
    let preSpell := { spell with
      id := prop.original.id
      zone := prop.original.zone
      exiledBy := prop.original.exiledBy
      controller := some prop.caster }
    let stackOff := g.currentOffspringInstances spell
    let preExtraOff :=
      (g.currentOffspringInstances preSpell).filter fun (orig, _) =>
        match orig with
        | .printed _ => false
        | _ => true
    let staticGrants :=
      ((g.staticSpellKeywordGrantsWithTs prop.caster spell).foldl
        (fun (acc, srcCounts) (srcId, kw, _, _) =>
          match kw with
          | .offspring cs =>
            let idx := (srcCounts.find? (·.1 == srcId)).map Prod.snd |>.getD 0
            let srcCounts' :=
              if srcCounts.any (·.1 == srcId) then
                srcCounts.map fun (id, c) => if id == srcId then (id, c + 1) else (id, c)
              else srcCounts.push (srcId, 1)
            (acc.push (.staticSpellGrant srcId idx, cs), srcCounts')
          | _ => (acc, srcCounts))
        ((#[] : Array (OffspringOrigin × CostSpec)), (#[] : Array (ObjectId × Nat)))).1
    let nextGrants :=
      (g.nextSpellKeywordGrants prop.caster).filterMap fun (eid, pred, kw) =>
        match kw with
        | .offspring cs =>
          if g.evalStaticPredFull spell prop.caster spell pred then
            some (.effectGrant eid 0, cs)
          else none
        | _ => none
    stackOff ++ preExtraOff ++ staticGrants ++ nextGrants

/-- Every Entwine `CostSpec` instance currently on proposed spell `spell` (including printed
and Layer-6 / origin-zone / static spell-keyword grants, preserving multiplicity per
CR 702.42a / 113.2c / 601.2b). -/
def proposalEntwineCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) : Array CostSpec :=
  let rawFace := g.baseCard spell
  spellEntwineCosts { rawFace with keywords := g.proposedSpellKeywords prop spell }

/-- Every Escalate `CostSpec` instance currently on proposed spell `spell` (including printed
and Layer-6 / origin-zone / static spell-keyword grants, preserving multiplicity per
CR 702.120a / 113.2c / 601.2f–h). -/
def proposalEscalateCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) : Array CostSpec :=
  let rawFace := g.baseCard spell
  spellEscalateCosts { rawFace with keywords := g.proposedSpellKeywords prop spell }

/-- Every Buyback `CostSpec` instance currently on proposed spell `spell` (including printed
and Layer-6 / origin-zone / static spell-keyword grants, preserving multiplicity per
CR 702.27a / 113.2c / 601.2b). -/
def proposalBuybackCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) : Array CostSpec :=
  let rawFace := g.baseCard spell
  spellBuybackCosts { rawFace with keywords := g.proposedSpellKeywords prop spell }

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
  !prop.morphAnnounced && prop.chosenAltCast.isNone && prop.allowFaceDown &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      let gyPermAllowsFd : Bool :=
        if !prop.resolutionCast && prop.original.zone == .graveyard prop.original.owner &&
            prop.original.owner == prop.caster &&
            (g.allPlayPermissionsFor prop.caster { spell with
              id := prop.original.id
              zone := prop.original.zone
              exiledBy := prop.original.exiledBy
              controller := some prop.caster }).isEmpty then
          let fdProbe := g.morphFaceDownProbe prop.original
          match prop.consumedGyRuleEffectId? with
          | some eid => (g.activeGyOneShotGrant? prop.caster fdProbe).any (·.1 == eid)
          | none =>
            if prop.gyCastChoseNormalStatic then
              g.controlsNonOneShotStaticPlayFromZone prop.caster fdProbe .graveyard ||
                (g.staticPlayFromZoneExtraCost? prop.caster fdProbe .graveyard).isSome
            else true
        else true
      !spell.isAdventureSpell && !spell.isOmenSpell && gyPermAllowsFd &&
        let face := { g.baseCard spell with keywords := g.proposedSpellKeywords prop spell }
        face.morphCost?.isSome &&
          g.canPlayFaceDownFromOrigin prop.caster prop.original
            (resolutionCast := prop.resolutionCast && !prop.resolutionOnlyExplicitPerm) &&
          !g.spellNameForbidden "" &&
          (g.proposalAltCleanPerm? prop (morphCharacteristicFace face.disguiseCost?.isSome)).isSome

/-- Legal distinct More Than Meets the Eye costs available for `prop` at CR 601.2b
(CR 702.162a / 118.9a). -/
def proposalMoreThanMeetsTheEyeCosts (g : Game) (prop : ProposedSpell) (spell : GameObject)
    (rawFace : CardDef) : Array CostSpec :=
  if spell.isAdventureSpell || spell.isOmenSpell || spell.status.transformed || !prop.allowConverted then #[]
  else
    match g.transformedBackFaceCardDef? prop.original with
    | none => #[]
    | some backFace =>
      let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
      (spellMoreThanMeetsTheEyeCosts kwFace).filter fun cs =>
        (g.proposalAltCleanPerm? prop { backFace with manaCost := cs.mana }).isSome &&
          g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing More Than Meets the Eye at CR 601.2b
(CR 702.162a / 118.9a). -/
def proposalCanChooseMoreThanMeetsTheEye (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.moreThanMeetsTheEyeAnnounced && prop.chosenAltCast.isNone && prop.allowConverted &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId, g.transformedBackFaceCardDef? prop.original with
    | some spell, some backFace =>
      let gyPermAllowsConverted : Bool :=
        if !prop.resolutionCast && prop.original.zone == .graveyard prop.original.owner &&
            prop.original.owner == prop.caster &&
            (g.allPlayPermissionsFor prop.caster { spell with
              id := prop.original.id
              zone := prop.original.zone
              exiledBy := prop.original.exiledBy
              controller := some prop.caster }).isEmpty then
          let backProbe : GameObject :=
            { prop.original with
              printed := backFace
              status := { prop.original.status with transformed := true } }
          match prop.consumedGyRuleEffectId? with
          | some eid => (g.activeGyOneShotGrant? prop.caster backProbe).any (·.1 == eid)
          | none =>
            if prop.gyCastChoseNormalStatic then
              g.controlsNonOneShotStaticPlayFromZone prop.caster backProbe .graveyard ||
                (g.staticPlayFromZoneExtraCost? prop.caster backProbe .graveyard).isSome
            else true
        else true
      !spell.isAdventureSpell && !spell.isOmenSpell && !spell.status.transformed &&
        gyPermAllowsConverted &&
        g.canPlayConvertedFromOrigin prop.caster prop.original backFace
          (resolutionCast := prop.resolutionCast && !prop.resolutionOnlyExplicitPerm) &&
        !g.spellNameForbidden backFace.name &&
        (g.spellCastRuleForbiddenError? prop.caster prop.original backFace).isNone &&
        (g.castRestrictionError? prop.caster prop.spellId backFace).isNone &&
        (g.mandatorySacrificeError? prop.caster prop.spellId backFace).isNone &&
        !(g.proposalMoreThanMeetsTheEyeCosts prop spell (g.baseCard spell)).isEmpty
    | _, _ => false

/-- Whether `prop` may legally offer choosing Impending at CR 601.2b (CR 118.9a / 702.176a). -/
def proposalCanChooseImpending (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.impendingAnnounced && prop.chosenAltCast.isNone &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match kwFace.impending with
        | some (_, alt) =>
          (g.proposalAltCleanPerm? prop { rawFace with manaCost := alt }).isSome
        | none => false

/-- Legal static alternative costs offered for `prop` casting `spell` (`rawFace`) at CR 601.2b.
Filters out self-printed alternatives on Adventures/Omens as well as options whose permission or
non-mana costs cannot legally be paid, so an unpayable alternative never hides a playable one. -/
def proposalStaticAltCostOptions (g : Game) (prop : ProposedSpell) (spell : GameObject)
    (rawFace : CardDef) : Array StaticAltCostOption :=
  (g.spellStaticAltCostOptions prop.caster spell rawFace
      (origZoneKind := prop.original.zone.kind) (origPerm? := prop.origPerm)).filter fun opt =>
    ((!spell.isAdventureSpell && !spell.isOmenSpell) || !opt.isSelfAlt) &&
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := opt.cost.mana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId opt.cost

/-- Whether `prop` may legally offer choosing a static `CostModification.alternativeCost` at CR 601.2b. -/
def proposalCanChooseAltCostSpec (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.altCostAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalStaticAltCostOptions prop spell (g.baseCard spell)).isEmpty

/-- Legal Warp costs offered for `prop` casting `spell` (`rawFace`) from hand (CR 702.185a). -/
def proposalWarpCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if spell.isAdventureSpell || spell.isOmenSpell || prop.original.zone != .hand prop.caster then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (g.effectiveWarpCosts prop.caster prop.original kwFace).filter fun cs =>
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing Warp at CR 601.2b (CR 702.185a / 118.9a). -/
def proposalCanChooseWarp (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.warpAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    prop.original.zone == .hand prop.caster &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalWarpCosts prop spell (g.baseCard spell)).isEmpty

/-- Legal Blitz costs offered for `prop` casting `spell` (`rawFace`) from hand (CR 702.152a). -/
def proposalBlitzCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if spell.isAdventureSpell || spell.isOmenSpell || prop.original.zone != .hand prop.caster then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (g.effectiveBlitzCosts prop.caster prop.original kwFace).filter fun cs =>
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing Blitz at CR 601.2b (CR 702.152a / 118.9a). -/
def proposalCanChooseBlitz (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.blitzAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    prop.original.zone == .hand prop.caster &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalBlitzCosts prop spell (g.baseCard spell)).isEmpty

/-- Whether `prop` may legally offer choosing Evoke at CR 601.2b (CR 702.74a / 118.9a). -/
def proposalCanChooseEvoke (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.altCostAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match spellEvokeCost? kwFace with
        | some cs =>
          (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
            g.canPayStaticAltCostNonMana prop.caster prop.spellId cs
        | none => false

/-- Legal distinct Dash costs available for `prop` at CR 601.2b (CR 702.109a / 118.9a). -/
def proposalDashCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if spell.isAdventureSpell || spell.isOmenSpell then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (spellDashCosts kwFace).filter fun cs =>
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing Dash at CR 601.2b (CR 702.109a / 118.9a). -/
def proposalCanChooseDash (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.dashAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalDashCosts prop spell (g.baseCard spell)).isEmpty

/-- Legal distinct Spectacle costs available for `prop` at CR 601.2b (CR 702.137a / 118.9a). -/
def proposalSpectacleCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if spell.isAdventureSpell || spell.isOmenSpell || !g.spectacleConditionMet prop.caster then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (spellSpectacleCosts kwFace).filter fun cs =>
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Legal distinct Emerge `(cost, fromQuality?)` options available for `prop` at CR 601.2b
(CR 702.119a–b / 118.9a). -/
def proposalEmergeOptions (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array EmergeOption :=
  let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
  (spellEmergeOptions kwFace).filter fun opt =>
    !(g.eligibleEmergeSacrifices prop.caster prop.spellId opt.fromQuality?).isEmpty &&
      let altMana := g.entwineExtraMana prop opt.cost (chosenX? := spell.chosenX)
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := altMana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId opt.cost

/-- Payable Emerge `CostSpec`s for `prop` (CR 702.119a–b). -/
def proposalEmergeCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  (g.proposalEmergeOptions prop spell rawFace).map (·.cost)

/-- Whether `prop` may legally offer choosing Emerge at CR 601.2b (CR 702.119a–b / 118.9a). -/
def proposalCanChooseEmerge (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.emergeAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalEmergeOptions prop spell (g.baseCard spell)).isEmpty

/-- Whether `prop` may legally offer choosing Spectacle at CR 601.2b (CR 702.137a / 118.9a). -/
def proposalCanChooseSpectacle (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.spectacleAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    g.spectacleConditionMet prop.caster &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalSpectacleCosts prop spell (g.baseCard spell)).isEmpty

/-- Legal distinct Freerunning costs available for `prop` at CR 601.2b (CR 702.173a / 118.9a). -/
def proposalFreerunningCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if !g.freerunningConditionMet prop.caster then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (spellFreerunningCosts kwFace).filter fun cs =>
      let altMana := g.entwineExtraMana prop cs (chosenX? := spell.chosenX)
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := altMana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing Freerunning at CR 601.2b (CR 702.173a / 118.9a). -/
def proposalCanChooseFreerunning (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.freerunningAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    g.freerunningConditionMet prop.caster &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalFreerunningCosts prop spell (g.baseCard spell)).isEmpty

/-- Legal distinct Surge costs available for `prop` at CR 601.2b (CR 702.117a / 118.9a). -/
def proposalSurgeCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if !g.surgeConditionMet prop.caster (some prop.spellId) then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (spellSurgeCosts kwFace).filter fun cs =>
      let altMana := g.entwineExtraMana prop cs (chosenX? := spell.chosenX)
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := altMana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing Surge at CR 601.2b (CR 702.117a / 118.9a). -/
def proposalCanChooseSurge (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.surgeAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    g.surgeConditionMet prop.caster (some prop.spellId) &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell => !(g.proposalSurgeCosts prop spell (g.baseCard spell)).isEmpty

/-- Legal distinct Prowl costs available for `prop` at CR 601.2b (CR 702.76a / 118.9a). -/
def proposalProwlCosts (g : Game) (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) :
    Array CostSpec :=
  if !g.prowlConditionMet prop.caster spell then #[]
  else
    let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
    (spellProwlCosts kwFace).filter fun cs =>
      let altMana := g.entwineExtraMana prop cs (chosenX? := spell.chosenX)
      (g.proposalAltCleanPerm? prop { rawFace with manaCost := altMana }).isSome &&
        g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Whether `prop` may legally offer choosing Prowl at CR 601.2b (CR 702.76a / 118.9a). -/
def proposalCanChooseProwl (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.prowlAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      g.prowlConditionMet prop.caster spell &&
        !(g.proposalProwlCosts prop spell (g.baseCard spell)).isEmpty

/-- Whether `prop` may legally offer choosing Overload at CR 601.2b (CR 702.96a / 118.9a). -/
def proposalCanChooseOverload (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.overloadAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match spellOverloadCost? kwFace with
        | some cs =>
          (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome
        | none => false

/-- Whether `prop` may legally offer choosing Cleave at CR 601.2b (CR 702.148a / 118.9a). -/
def proposalCanChooseCleave (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.cleaveAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match spellCleaveCost? kwFace with
        | some cs =>
          (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome
        | none => false

/-- Whether `prop` may legally offer choosing Web-slinging at CR 601.2b (CR 702.188a / 118.9a).
Per Ruling 2523, the creature to return need not already be tapped at CR 601.2b because the
player may tap a mana creature during CR 601.2g and return that tapped creature during CR 601.2h. -/
def proposalCanChooseWebSlinging (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.webSlingingAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    !(g.creaturesControlledBy prop.caster).isEmpty &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match spellWebSlingingCost? kwFace with
        | some cs =>
          (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome
        | none => false

/-- Whether `prop` may legally offer choosing Bestow at CR 601.2b (CR 702.103a–b / 118.9a).
Requires a legal creature target for the resulting bestowed Aura spell. -/
def proposalCanChooseBestow (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.bestowAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        match spellBestowCost? kwFace with
        | some cs =>
          let bestowObj := { spell with status := { spell.status with bestowed := true } }
          !(g.legalAuraTargetsOf prop.caster bestowObj).isEmpty &&
            (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
            g.canPayStaticAltCostNonMana prop.caster prop.spellId cs
        | none => false

/-- Whether `prop` may legally offer choosing Mutate at CR 601.2b (CR 702.140a / 118.9a).
Requires a legal non-Human creature target with the same owner as the spell. -/
def proposalCanChooseMutate (g : Game) (prop : ProposedSpell) : Bool :=
  !prop.mutateAnnounced && prop.chosenAltCast.isNone &&
    prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
    !GameEvent.castWithFlashback g.events prop.spellId &&
    !GameEvent.castWithHarmonize g.events prop.spellId &&
    (prop.origPerm.bind (·.prepareSource)).isNone &&
    !g.isForcedWithoutManaCostProposal prop &&
    match g.findObject? prop.spellId with
    | none => false
    | some spell =>
      !spell.isAdventureSpell && !spell.isOmenSpell &&
        let rawFace := g.baseCard spell
        let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
        let mCosts := spellMutateCosts kwFace
        !mCosts.isEmpty &&
          !(g.legalMutateTargetsOf prop.caster spell).isEmpty &&
          mCosts.any fun cs =>
            (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
              g.canPayStaticAltCostNonMana prop.caster prop.spellId cs

/-- Mandatory non-repeatable waterbend additional cost expression on `face`, if any (CR 701.67a). -/
def spellMandatoryWaterbendExpr? (face : CardDef) : Option ValueExpr :=
  face.additionalCosts.findSome? fun ac =>
    if !ac.optional && !ac.repeatable then ac.cost.waterbendExpr? else none

/-- Optional non-repeatable waterbend additional cost expression on `face`, if any (CR 701.67a). -/
def spellOptionalWaterbendExpr? (face : CardDef) : Option ValueExpr :=
  face.additionalCosts.findSome? fun ac =>
    if ac.optional && !ac.repeatable then ac.cost.waterbendExpr? else none

/-- Total mana from all announced optional/repeatable additional costs on `prop`
(`additionalGeneric`, `kicker`, `multikicker`, `squad`, `replicate`, and waterbend). -/
def announcedExtraManaCost (prop : ProposedSpell) (kwFace : CardDef)
    (chosenX? : Option Nat := none) : ManaCost :=
  let extraGen := ManaCost.ofGeneric prop.additionalGeneric
  let kExtra :=
    if prop.kicked then
      if !prop.kickedCosts.isEmpty then
        prop.kickedCosts.foldl ManaCost.addCost ManaCost.empty
      else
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
  let mandWbExtra : ManaCost :=
    match spellMandatoryWaterbendExpr? kwFace with
    | some (.const n) => if n > 0 then ManaCost.ofGeneric n.toNat else ManaCost.empty
    | some .chosenX =>
      match chosenX? with
      | some x => if x > 0 then ManaCost.ofGeneric x else ManaCost.empty
      | none => { symbols := #[.x] }
    | _ => ManaCost.empty
  let optWbExtra : ManaCost :=
    if prop.optionalWaterbendPaid then
      match spellOptionalWaterbendExpr? kwFace with
      | some (.const n) => if n > 0 then ManaCost.ofGeneric n.toNat else ManaCost.empty
      | _ => ManaCost.empty
    else ManaCost.empty
  let offExtra : ManaCost :=
    prop.offspringPaidSpecs.foldl (fun acc cs => acc.addCost cs.mana) ManaCost.empty
  ((((((extraGen.addCost prop.additionalChoiceMana).addCost kExtra).addCost sqExtra).addCost repExtra).addCost offExtra).addCost mandWbExtra).addCost optWbExtra

/-- Unified CR 601.2b / 601.2f effective `(costFace, totalManaCost)` for a
proposed spell, consistently applying Morph, Impending, static `CostSpec`, Sneak, Beam Me Up,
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
  let chosenModes := g.chosenModesOf spell
  let chosenModeCount := chosenModes.size
  let escalateExtra : ManaCost :=
    if chosenModeCount > 1 then
      let escSpecs :=
        if !prop.escalateCostSpecs.isEmpty then prop.escalateCostSpecs
        else escalateRepeatedCostSpecs (spellEscalateCosts kwFace) (escalateExtraModes chosenModeCount)
      escSpecs.foldl (fun acc escCs =>
        acc.addCost (g.entwineExtraMana prop escCs (chosenX? := chosenX? <|> spell.chosenX))) ManaCost.empty
    else ManaCost.empty
  let spreeExtra : ManaCost :=
    match rawFace.modalSpec? with
    | some ms =>
      if ms.modeCosts.isEmpty then ManaCost.empty
      else chosenModes.foldl (fun acc m =>
        match ms.modeCosts[m]? with
        | some mc => acc.addCost mc.mana
        | none => acc) ManaCost.empty
    | none => ManaCost.empty
  let entwineExtra : ManaCost :=
    if prop.entwined then
      let entSpecs :=
        if !prop.entwineCostSpecs.isEmpty then prop.entwineCostSpecs
        else match kwFace.keywords.findSome? fun | .entwine cs => some cs | _ => none with
          | some cs => #[cs]
          | none => #[]
      entSpecs.foldl (fun acc entCs =>
        acc.addCost (g.entwineExtraMana prop entCs (chosenX? := chosenX? <|> spell.chosenX))) ManaCost.empty
    else ManaCost.empty
  let buybackExtra : ManaCost :=
    if prop.buybackPaid then
      prop.buybackCostSpecs.foldl (fun acc bbCs =>
        acc.addCost (g.entwineExtraMana prop bbCs (chosenX? := chosenX? <|> spell.chosenX))) ManaCost.empty
    else ManaCost.empty
  let spliceExtra : ManaCost :=
    prop.splicedCostSpecs.foldl (fun acc cs => acc.addCost cs.mana) ManaCost.empty
  let totalExtra :=
    ((((((announcedExtraManaCost prop kwFace (chosenX? := chosenX? <|> spell.chosenX)).addCost extraIncrease).addCost escalateExtra).addCost spreeExtra).addCost entwineExtra).addCost buybackExtra).addCost spliceExtra
  match prop.chosenAltCast with
  | some .morph =>
    let morphObj : GameObject :=
      { basePreSpell with
        id := noSourceSentinelId
        printed := morphCharacteristicFace kwFace.disguiseCost?.isSome
        adventurerCard := none
        status := { basePreSpell.status with faceDown := true } }
    let cost :=
      g.playManaCost morphObj morphSpellFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
        (offeringReduction? := prop.offeringManaReduction?)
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
        (offeringReduction? := prop.offeringManaReduction?)
    (impFace, cost)
  | some .bestow =>
    let altMana := (prop.altCostSpec?.map (·.mana)).getD ManaCost.empty
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let bestowObj : GameObject :=
      { basePreSpell with status := { basePreSpell.status with bestowed := true } }
    let cost :=
      g.playManaCost bestowObj altFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
        (offeringReduction? := prop.offeringManaReduction?)
    (altFace, cost)
  | some .emerge =>
    let emCs? := (prop.emergeCost?.map (·.cost)).orElse (fun _ => prop.altCostSpec?)
    let altMana :=
      (emCs?.map (g.entwineExtraMana prop · (chosenX? := chosenX? <|> spell.chosenX))).getD ManaCost.empty
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let sacMv := (prop.emergeSacrificeId?.bind g.findObject?).map g.objectManaValue |>.getD 0
    let cost :=
      g.playManaCost basePreSpell altFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
        (extraGenericReduction := sacMv)
        (offeringReduction? := prop.offeringManaReduction?)
    (altFace, cost)
  | some .freerunning | some .surge | some .prowl =>
    let altMana :=
      (prop.altCostSpec?.map (g.entwineExtraMana prop · (chosenX? := chosenX? <|> spell.chosenX))).getD ManaCost.empty
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let cost :=
      g.playManaCost basePreSpell altFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
        (offeringReduction? := prop.offeringManaReduction?)
    (altFace, cost)
  | some .costSpec | some .evoke | some .escape | some .overload | some .cleave | some .freeColorless | some .webSlinging | some .mayhem | some .warp | some .blitz | some .dash | some .spectacle | some .disturb | some .mutate | some .moreThanMeetsTheEye =>
    let altMana := (prop.altCostSpec?.map (·.mana)).getD ManaCost.empty
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let cost :=
      g.playManaCost basePreSpell altFace totalExtra
        (origPerm := effPerm)
        (flashback := some isFb)
        (explicitAltCost := true)
        (useImplicitPermissions := false)
        (offeringReduction? := prop.offeringManaReduction?)
    (altFace, cost)
  | none =>
    let isHarm := GameEvent.castWithHarmonize g.events prop.spellId
    let bmuCost? :=
      prop.beamMeUpCreature.bind fun cid =>
        g.effectiveBeamMeUpCostFor? prop.caster prop.original (some cid)
    let sneakCost? := prop.sneakCost?.orElse (fun _ => kwFace.sneakCost)
    let (costFace, hasExplicitAlt, fbFlag, harmFlag) : CardDef × Bool × Bool × Bool :=
      match prop.sneakAttacker, sneakCost?, prop.beamMeUpCreature, bmuCost?,
          (if isFb then prop.flashbackCostSpec? else none),
          (if isHarm then prop.harmonizeCostSpec? else none) with
      | some _, some sc, _, _, _, _ => ({ rawFace with manaCost := sc }, true, isFb, false)
      | _, _, some _, some bmu, _, _ => ({ rawFace with manaCost := bmu.mana }, true, false, false)
      | _, _, _, _, some fbCs, _ => ({ rawFace with manaCost := fbCs.mana }, true, false, false)
      | _, _, _, _, _, some hCs => ({ rawFace with manaCost := hCs.mana }, true, false, false)
      | _, _, _, _, none, none =>
        (rawFace, prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome || isHarm, isFb, isHarm)
    let cost :=
      g.playManaCost basePreSpell costFace totalExtra
        (origPerm := effPerm)
        (flashback := some fbFlag)
        (explicitAltCost := hasExplicitAlt)
        (useImplicitPermissions := false)
        (harmonize := some harmFlag)
        (offeringReduction? := prop.offeringManaReduction?)
    (costFace, cost)

/-- Maximum generic mana another player may pay toward `prop` via Assist (CR 702.132a).
Since `playManaCost` preserves non-generic pips under `ManaSpend.spendAsAnyType`,
non-generic symbols never become generic for Assist (Ruling 1813). -/
def assistMaxGeneric (_g : Game) (prop : ProposedSpell) (_spell : GameObject) : Nat :=
  prop.cost.genericCount


/-- Validate front-face timing, prohibitions, targets, and mandatory additional
costs when casting `card` as `face` (either upfront in `castSpell` or when
choosing the printed cost instead of Morph at `announceKicker`; CR 601.2b–c /
601.3 / 702.37a). -/
def validateFrontFaceCast (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef)
    (sneakCost : Option ManaCost := none)
    (sneakAttacker : Option ObjectId := none)
    (origPermOverride : Option PlayPermission := none)
    (excludeIdOverride : Option ObjectId := none)
    (allowCleanAlt? : Option Bool := none) : Except String Unit := do
  let checkId := excludeIdOverride.getD card.id
  -- CR 601.3e / 716.3a: an Adventure is cast with only its alternative (Instant /
  -- Sorcery) characteristics, so a creature-only top-of-library permission (Elven Chorus)
  -- can't cast it, whereas an all-spells top-of-library permission (solved Case of the
  -- Lost Witness) allows casting noncreature spells and Adventures.
  if card.zone == .library p && !face.isCreature &&
      !g.controlsStaticPlayFromZone p { card with printed := face } .library &&
      ((g.libraryTopPlayPermissionsFor p card).filter fun pm => g.playPermMatchesFace card pm (some face)).isEmpty then
    throw "You may only cast creature spells from the top of your library"
  if g.spellNameForbidden face.name then
    throw s!"Spells named {face.name} can't be cast"
  if let some err := g.spellCastRuleForbiddenError? p card face then
    throw err
  if face.isLand then
    throw "Lands are played, not cast (CR 305)"
  if let some err := g.castRestrictionError? p card.id face then
    throw err
  let perms := g.playPermissionsFor p card ++ g.libraryTopPlayPermissionsFor p card
  let effPerms := match origPermOverride with | some pm => #[pm] | none => perms
  if Game.isNoManaCostSuspendCard face && sneakCost.isNone &&
      !g.hasNoManaCostAltCast p card face effPerms (checkId := checkId) (origZoneKind := card.zone.kind) then
    throw s!"{face.name} has no mana cost and cannot be cast without an alternative cost (CR 118.6)"
  let requiresSorceryByPerm :=
    match origPermOverride with
    | some pm => pm.sorcerySpeedOnly
    | none => !perms.isEmpty && perms.all (·.sorcerySpeedOnly)
  if requiresSorceryByPerm then
    let sorceryOk :=
      match excludeIdOverride with
      | some sid =>
        !g.over && !(g.stack.any (·.objectId != sid)) &&
          g.step.isMainPhase && g.activePlayer == p && g.priority == p
      | none => g.asSorcery? p
    if !sorceryOk then
      throw s!"You can cast plotted {face.name} only any time you could cast a sorcery (CR 702.170d)"
  let anyIgnoreTiming :=
    !g.castSpellsOnlyAsSorcery p &&
      match origPermOverride with
      | some pm => pm.ignoreTiming
      | none => perms.any (·.ignoreTiming)
  if !(g.timingAllowsCast p face (excludeStackId := excludeIdOverride) (card? := some card) ||
      anyIgnoreTiming || (!g.castSpellsOnlyAsSorcery p && sneakCost.isSome)) then
    throw (if g.castSpellsOnlyAsSorcery p then s!"{g.playerName p} can cast spells only any time they could cast a sorcery" else s!"{face.name} has sorcery speed")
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
    let allowCleanAlt :=
      allowCleanAlt?.getD
        (g.canAnnounceCleanSpellAlt p card face origPermOverride sneakCost sneakAttacker excludeIdOverride)
    if reqTarget && !face.allowsZeroTargets &&
        !g.castFaceHasLegalTarget p face tcs (some checkId)
          (allowOverload := allowCleanAlt) (allowCleave := allowCleanAlt) then
      throw s!"{face.name} requires a target"
  let gSac :=
    match sneakAttacker with
    | some aid => g.probeAfterSneakReturn p checkId aid
    | none => g
  if let some err := gSac.mandatorySacrificeError? p checkId face then
    throw err

/-- Whether `p` may begin to cast `o` as an Adventure (CR 716.3). -/
def canCastAdventure (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match (g.playBaseCard o).adventure with
  | none => false
  | some adv =>
    let face := adv.toCardDef
    let fromGraveyard := o.zone == .graveyard o.owner
    let gyOpts := if fromGraveyard then g.legalGraveyardCastOptions p o face else #[]
    let perms := g.playPermissionsFor p o ++ g.libraryTopPlayPermissionsFor p o
    let advPerms := perms.filter fun pm =>
      !pm.fromAdventure && g.playPermMatchesFace o pm (some face)
    !g.splitSecondOnStack &&
    !g.combatLocksNonManaAbilities &&
    !g.opponentsCantCastOnActiveTurn p &&
    !g.spellNameForbidden face.name &&
    !g.cantCastSpellsThisTurn p &&
    !g.cantCastCardFromZone p o &&
    (g.spellCastRuleForbiddenError? p o face).isNone &&
    !g.adventureExileForbidsRecast o (some p) &&
    (!fromGraveyard || !gyOpts.isEmpty) &&
    -- CR 601.3e / 716.3a: the Adventure's own (Instant / Sorcery) characteristics decide
    -- whether a creature-only library-top permission applies.
    (o.zone != .library p || face.isCreature ||
      g.controlsStaticPlayFromZone p { o with printed := face } .library ||
      !(g.libraryTopPlayPermissionsFor p o).isEmpty) &&
    g.mayPlay p o &&
    g.graveyardCastThresholdMet p o.id face &&
    (if perms.isEmpty then
      g.timingAllowsCast p face (card? := some o)
     else
      advPerms.any (fun perm =>
        ((!g.castSpellsOnlyAsSorcery p && perm.ignoreTiming) || g.timingAllowsCast p face (card? := some o)) &&
          (!perm.payLifeEqualManaValue || g.canPayLife p face.manaValue)) ||
        (g.mayCastExiledBySource p o && g.timingAllowsCast p face (card? := some o))) &&
    (g.mandatorySacrificeError? p o.id face).isNone &&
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
        face.allowsZeroTargets ||
          g.castFaceHasLegalTarget p face tcs (some o.id) (allowOverload := false) (allowCleave := false)
      else true

/-- Maximum generic mana reduction `p` can gain by tapping one untapped creature they control
for Harmonize (CR 702.180a; summoning sickness does not prevent tapping). -/
def maxHarmonizeTapReduction (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).foldl (fun best o =>
    if g.isCreature o && !o.status.tapped then
      max best (g.power o).toNat
    else best) 0

/-- Whether `p` may currently cast the Omen spell on `o` (CR 721.3 / 601.3). -/
def canCastOmen (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match (g.playBaseCard o).omenFace with
  | none => false
  | some om =>
    let face := om.toCardDef
    let fromGraveyard := o.zone == .graveyard o.owner
    let gyOpts := if fromGraveyard then g.legalGraveyardCastOptions p o face else #[]
    let perms := g.playPermissionsFor p o ++ g.libraryTopPlayPermissionsFor p o
    let omenPerms := perms.filter fun pm =>
      !pm.asAdventureOnly && g.playPermMatchesFace o pm (some face)
    !g.splitSecondOnStack &&
    !g.combatLocksNonManaAbilities &&
    !g.opponentsCantCastOnActiveTurn p &&
    !g.spellNameForbidden face.name &&
    !g.cantCastSpellsThisTurn p &&
    !g.cantCastCardFromZone p o &&
    (g.spellCastRuleForbiddenError? p o face).isNone &&
    !g.adventureExileForbidsRecast o (some p) &&
    (!fromGraveyard || !gyOpts.isEmpty) &&
    (o.zone != .library p || face.isCreature ||
      g.controlsStaticPlayFromZone p { o with printed := face } .library ||
      !(g.libraryTopPlayPermissionsFor p o).isEmpty) &&
    g.mayPlay p o &&
    g.graveyardCastThresholdMet p o.id face &&
    (if perms.isEmpty then
      g.timingAllowsCast p face (card? := some o)
     else
      omenPerms.any (fun perm =>
        ((!g.castSpellsOnlyAsSorcery p && perm.ignoreTiming) || g.timingAllowsCast p face (card? := some o)) &&
          (!perm.payLifeEqualManaValue || g.canPayLife p face.manaValue)) ||
        (g.mayCastExiledBySource p o && g.timingAllowsCast p face (card? := some o))) &&
    (g.mandatorySacrificeError? p o.id face).isNone &&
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
        face.allowsZeroTargets ||
          g.castFaceHasLegalTarget p face tcs (some o.id) (allowOverload := false) (allowCleave := false)
      else true

/-- Permanents `p` may sacrifice to pay a spell or ability's sacrifice cost
matching `pred?` (defaulting to another creature or artifact when `pred? = none`). -/
def sacrificeOtherChoicesWithPred (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (pred? : Option ObjectPred) : Array GameObject :=
  match pred? with
  | some pred =>
    let env : EvalEnv := { controller := p, sourceId := some sourceId }
    g.permanentsOf p |>.filter fun o =>
      o.id != sourceId && !g.cantSacrificeObject p o && EvalExpr.evalObjectPred g env (.live o) pred
  | none =>
    g.permanentsOf p |>.filter fun o =>
      o.id != sourceId && !g.cantSacrificeObject p o && (g.isCreature o || g.isArtifact o)

/-- Permanents `p` may sacrifice to pay “sacrifice another creature or artifact”,
honoring `ProposedSpell.sacrificeOtherPred?` when a specific sacrifice branch
was announced (CR 601.2b,h). -/
def sacrificeCreatureOrArtifactChoices (g : Game) (p : PlayerId) (sourceId : ObjectId) :
    Array GameObject :=
  let src := g.findObject? sourceId
  let isSpellSource (s : GameObject) : Bool :=
    s.zone == .stack && g.proposedSpell.all (fun pr => pr.spellId != sourceId || pr.kind == .spell)
  let propPred? : Option ObjectPred :=
    g.proposedSpell.bind fun pr =>
      if pr.spellId == sourceId && pr.kind == .spell then pr.sacrificeOtherPred? else none
  let pred? := propPred?.orElse fun _ =>
    src.bind fun s =>
      if isSpellSource s then g.spellSacrificeCostPredFor? s (g.baseCard s) else none
  g.sacrificeOtherChoicesWithPred p sourceId pred?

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
        (((g.findPlayer? p).map (·.hand)).getD #[]).any (fun id =>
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
      let discardOk := gSneak.proposalDiscardPayable p prop
      let extraChoiceOk :=
        match prop.additionalChoiceCostSpec? with
        | none => true
        | some cs =>
          let picks := costPicksOfCostSpec cs
          picks.isEmpty ||
            gSneak.costPicksPayable p (some prop.spellId) picks (preTappedIds := preTappedIds)
      sacOk && discardOk && extraChoiceOk
    else
      match prop.sourceId, prop.activation with
      | some sid, some ab =>
        let grantorOk :=
          (!ab.cost.exileGrantor ||
            prop.grantorId?.any (fun gid => (g.findObject? gid).any (·.isOnBattlefield))) &&
          (!ab.cost.tapGrantor ||
            prop.grantorId?.any (fun gid =>
              (!prop.tapSource || gid != sid) &&
                (g.findObject? gid).any (fun go =>
                  go.isOnBattlefield && g.controlledBy go p &&
                    !go.status.tapped && !preTappedIds.contains gid)))
        if !grantorOk then false
        else
        let chosenX := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
        let basePicks := costPicksOfWithX ab chosenX
        let allPicks := costPicksWithSacrificeOther basePicks
          (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
        let sacSrc :=
          prop.sacrificeSource || ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield
        let discSrc :=
          prop.discardSource || ab.cost.discardSource || ab.cost.exileSourceFromHand
        let exileGySrc := ab.cost.exileSourceFromGraveyard
        let zemoOk : Bool :=
          if prop.choiceCostPaid then true
          else
            match ab.cost.exileManaSymbols? with
            | none => true
            | some (col?, minSyms, pred) =>
              g.canPayExileManaSymbols p sid col? minSyms pred
                (excludedIds := if exileGySrc then #[sid] else #[])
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
              (preTappedIds := preTappedIds)
              (untapSource := prop.untapSource && !prop.untapSourcePaid)).isSome
          | none =>
            allPicks.isEmpty ||
              g.costPicksPayable p (some sid) allPicks
                (tapSource := prop.tapSource)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc)
                (exileGraveyardSource := exileGySrc)
                (preTappedIds := preTappedIds)
                (untapSource := prop.untapSource && !prop.untapSourcePaid)
      | _, _ =>
        let excludeId := prop.sourceId.getD prop.spellId
        (!prop.needsSacrificeOther || !(g.sacrificeCreatureOrArtifactChoices p excludeId).isEmpty) &&
          g.proposalDiscardPayable p prop

/-- True when `p` can pay `cost` from their mana pool (plus optional static colored-mana life
substitution when `allowLifeSub := true`, e.g. K'rrik, Son of Yawgmoth). -/
def canPayCostNow (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (forSource? : Option ObjectId := none)
    (allowLifeSub : Bool := false) : Bool :=
  match g.findPlayer? p with
  | none => false
  | some pl =>
    let effSpend := g.withSpendAsAnyColor p spend (forSource? := forSource?)
    if pl.manaPool.canPay cost effSpend then true
    else if allowLifeSub && g.costHasLifePayableSymbol p cost then
      let maxLife := if g.canPayLife p 1 then pl.life.toNat else 0
      (g.manaCostLifeVariants p cost maxLife).any fun (lifePaid, mc) =>
        (lifePaid == 0 || g.canPayLife p lifePaid) &&
          (!mc.includesManaPayment || pl.manaPool.canPay mc effSpend)
    else false

def payCost (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {})
    (forObject : Option ObjectId := none)
    (forSource? : Option ObjectId := none)
    (allowLifeSub : Bool := false)
    (isSpellCast : Bool := false) :
    Except String Game := do
  let recordExpend (g0 : Game) (spentCount : Nat) : Game :=
    if isSpellCast && spentCount > 0 then
      let (lo, hi) := g0.turnEventRange g0.turnNumber
      let prevSpent := GameEvent.spellManaSpentThisTurn g0.events g0.turnNumber p lo hi
      g0.record (GameEvent.expended g0.turnNumber p prevSpent (prevSpent + spentCount)
        (cause := some (.costPayment .mana p forObject)))
    else g0
  let some pl := g.findPlayer? p | throw "no such player"
  let effSpend := g.withSpendAsAnyColor p spend (forSource? := forSource?)
  match pl.manaPool.payUnits? cost effSpend with
  | some (_, spentUnits) =>
    let g1 := g.record
      (GameEvent.manaSpent g.turnNumber p spentUnits forObject
        (cause := some (.costPayment .mana p forObject)))
    return recordExpend g1 spentUnits.size
  | none =>
    if allowLifeSub && g.costHasLifePayableSymbol p cost then
      let maxLife := if g.canPayLife p 1 then pl.life.toNat else 0
      let mut found? : Option (Nat × Array ManaUnit) := none
      for (lifePaid, mc) in g.manaCostLifeVariants p cost maxLife do
        if found?.isNone && (lifePaid == 0 || g.canPayLife p lifePaid) then
          if !mc.includesManaPayment then
            found? := some (lifePaid, #[])
          else if let some (_, spentUnits) := pl.manaPool.payUnits? mc effSpend then
            found? := some (lifePaid, spentUnits)
      match found? with
      | some (lifePaid, spentUnits) =>
        let g :=
          if spentUnits.isEmpty then g
          else
            let g1 := g.record (GameEvent.manaSpent g.turnNumber p spentUnits forObject
              (cause := some (.costPayment .mana p forObject)))
            recordExpend g1 spentUnits.size
        if lifePaid > 0 then
          g.payLifeCost p lifePaid (forObject := forObject)
        else pure g
      | none => throw s!"{pl.name} cannot pay {cost}"
    else throw s!"{pl.name} cannot pay {cost}"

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
        let (nSpellTargetRed, nSpellTargetManaReds, nSpellTargetInc, nSpellTargetManaIncs) :
            Nat × Array ManaCost × Nat × Array ManaCost :=
          if !isSpell then (0, #[], 0, #[])
          else
            let faceStatics := g.staticAbilities spell
            let spellEnv : EvalEnv :=
              { controller := prop.caster
                sourceId := some spell.id
                targetSlots := targets.map (fun t => #[t])
                chosenX := spell.chosenX.getD 0 }
            faceStatics.foldl (fun (redAcc, manaRedAcc, incAcc, manaIncAcc) ab =>
              match ab with
              | .costModifier cond? .thisSpell (.reduceGeneric amt) =>
                if (cond?.any Condition.mentionsTarget || amt.mentionsTarget) &&
                    cond?.all (EvalExpr.evalCondition g spellEnv) then
                  (redAcc + (EvalExpr.evalValue g spellEnv amt).toNat, manaRedAcc, incAcc, manaIncAcc)
                else (redAcc, manaRedAcc, incAcc, manaIncAcc)
              | .costModifier cond? .thisSpell (.reduceMana mc _) =>
                if cond?.any Condition.mentionsTarget &&
                    cond?.all (EvalExpr.evalCondition g spellEnv) then
                  (redAcc, manaRedAcc.push mc, incAcc, manaIncAcc)
                else (redAcc, manaRedAcc, incAcc, manaIncAcc)
              | .costModifier cond? .thisSpell (.increaseGeneric amt) =>
                if (cond?.any Condition.mentionsTarget || amt.mentionsTarget) &&
                    cond?.all (EvalExpr.evalCondition g spellEnv) then
                  (redAcc, manaRedAcc, incAcc + (EvalExpr.evalValue g spellEnv amt).toNat, manaIncAcc)
                else (redAcc, manaRedAcc, incAcc, manaIncAcc)
              | .costModifier cond? .thisSpell (.increaseManaPerExtraTarget mc) =>
                if targets.size > 1 && cond?.all (EvalExpr.evalCondition g spellEnv) then
                  let extra := targets.size - 1
                  let repeated : ManaCost := { symbols := Array.flatten (Array.replicate extra mc.symbols) }
                  (redAcc, manaRedAcc, incAcc, manaIncAcc.push repeated)
                else (redAcc, manaRedAcc, incAcc, manaIncAcc)
              | _ => (redAcc, manaRedAcc, incAcc, manaIncAcc)) (0, #[], 0, #[])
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
                | .costModifier cond? (.abilities act tag? sc (some tgtPred) none _ exMana) (.reduceGeneric amt) =>
                  let tagOk := (!exMana || !ab.isManaAbility) && match tag? with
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
        let nBfTargetAct : Nat :=
          match prop.activation with
          | none => 0
          | some ab =>
            let permTargetObjs : Array GameObject :=
              targets.filterMap fun
                | .permanent oid => g.findObject? oid
                | _ => none
            if permTargetObjs.isEmpty then 0
            else
              let (lo, hi) := g.turnEventRange g.turnNumber
              g.battlefieldAndEmblems.foldl (fun acc bObj =>
                let bCtrl := (g.controllerOf bObj).getD bObj.owner
                if !g.stillInGame bCtrl then acc
                else
                  let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
                  (g.staticAbilities bObj).foldl (fun acc sab =>
                    match sab with
                    | .costModifier cond? (.abilities act tag? sc (some tgtPred) nth? yourTurnOnly exMana) (.reduceGeneric amt) =>
                      let isSelfEquipRule :=
                        nth?.isNone && !yourTurnOnly &&
                          permTargetObjs.any (fun tObj => tObj.id == bObj.id)
                      if isSelfEquipRule then acc
                      else
                        let tagOk := (!exMana || !ab.isManaAbility) && match tag? with
                          | none => true
                          | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
                        let srcOk := match prop.sourceId.bind g.findObject? with
                          | some src => sc.zones.zones.contains src.zone.kind && EvalExpr.evalObjectPred g bEnv (.live src) sc.pred
                          | none => true
                        let tgtOk := permTargetObjs.any (fun tObj => EvalExpr.evalObjectPred g bEnv (.live tObj) tgtPred)
                        let turnOk := !yourTurnOnly || g.isOnActiveTeam bCtrl
                        let nthOk :=
                          match nth? with
                          | none => true
                          | some n =>
                            let priorCount := Id.run do
                              let mut cnt : Nat := 0
                              for h : idx in [lo:min hi g.events.size] do
                                match (g.events[idx]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
                                | .rules (.cast (.abilityActivated aid srcSnap q (.nonMana _ isEq isPu _ _ _ _))) =>
                                  if aid != prop.spellId && q == prop.caster &&
                                      (match tag? with | none => true | some (.equip _) => isEq | some .powerUp => isPu | _ => true) &&
                                      EvalExpr.evalObjectPred g bEnv (.lki srcSnap) sc.pred then
                                    let prevTgts := (GameEvent.lastKnownTargetsOf? g.events aid).getD #[]
                                    let prevTgtMatched := prevTgts.any fun
                                      | .permanent pid =>
                                        match g.findObject? pid with
                                        | some po => EvalExpr.evalObjectPred g bEnv (.live po) tgtPred
                                        | none => (g.lastKnownBefore? pid).any (fun eo => EvalExpr.evalObjectPred g bEnv (.lki eo) tgtPred)
                                      | _ => false
                                    if prevTgtMatched then cnt := cnt + 1
                                | _ => pure ()
                              return cnt
                            priorCount + 1 == n
                        if tagOk && srcOk && tgtOk && turnOk && nthOk &&
                            EvalExpr.matchesPlayerFilter g bEnv act prop.caster &&
                            cond?.all (EvalExpr.evalCondition g bEnv) then
                          acc + (EvalExpr.evalValue g bEnv amt).toNat
                        else acc
                    | _ => acc) acc) 0
        let nBfTargetActInc : Nat :=
          match prop.activation with
          | none => 0
          | some ab =>
            let permTargetObjs : Array GameObject :=
              targets.filterMap fun
                | .permanent oid => g.findObject? oid
                | _ => none
            if permTargetObjs.isEmpty then 0
            else
              g.battlefieldAndEmblems.foldl (fun acc bObj =>
                let bCtrl := (g.controllerOf bObj).getD bObj.owner
                if !g.stillInGame bCtrl then acc
                else
                  let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
                  (g.staticAbilities bObj).foldl (fun acc sab =>
                    match sab with
                    | .costModifier cond? (.abilities act tag? sc (some tgtPred) none yourTurnOnly exMana) (.increaseGeneric amt) =>
                      let tagOk := (!exMana || !ab.isManaAbility) && match tag? with
                        | none => true
                        | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
                      let srcOk := match prop.sourceId.bind g.findObject? with
                        | some src => sc.zones.zones.contains src.zone.kind && EvalExpr.evalObjectPred g bEnv (.live src) sc.pred
                        | none => true
                      let tgtOk := permTargetObjs.any (fun tObj => EvalExpr.evalObjectPred g bEnv (.live tObj) tgtPred)
                      let turnOk := !yourTurnOnly || g.isOnActiveTeam bCtrl
                      if tagOk && srcOk && tgtOk && turnOk &&
                          EvalExpr.matchesPlayerFilter g bEnv act prop.caster &&
                          cond?.all (EvalExpr.evalCondition g bEnv) then
                        acc + (EvalExpr.evalValue g bEnv amt).toNat
                      else acc
                    | _ => acc) acc) 0
        let nBfSpellLifeInc : Nat :=
          if prop.activation.isSome then 0
          else
            g.battlefieldAndEmblems.foldl (fun acc bObj =>
              let bCtrl := (g.controllerOf bObj).getD bObj.owner
              if !g.stillInGame bCtrl then acc
              else
                let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
                (g.staticAbilities bObj).foldl (fun acc sab =>
                  match sab with
                  | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly _ secondFromZone? exceptCtrlTurn) (.increaseLife amt) =>
                    let fromZOk :=
                      match fromZone?, secondFromZone? with
                      | none, none => true
                      | some z1, none => prop.original.zone.kind == z1
                      | none, some z2 => prop.original.zone.kind == z2
                      | some z1, some z2 => prop.original.zone.kind == z1 || prop.original.zone.kind == z2
                    if activeZones.contains bObj.zone.kind &&
                        EvalExpr.matchesPlayerFilter g bEnv casterFilter prop.caster &&
                        (!duringYourTurnOnly || g.isOnActiveTeam bCtrl) &&
                        (!exceptCtrlTurn || !g.isOnActiveTeam prop.caster) &&
                        notFrom?.all (fun zk => prop.original.zone.kind != zk) &&
                        fromZOk &&
                        nth?.all (fun n => g.countMatchingSpellsCastThisTurn prop.caster bEnv spellPred + 1 == n) &&
                        cond?.all (EvalExpr.evalCondition g bEnv) &&
                        EvalExpr.evalObjectPred g bEnv (.live spell) spellPred then
                      acc + (EvalExpr.evalValue g bEnv amt).toNat
                    else acc
                  | _ => acc) acc) 0
        let g :=
          if nBfSpellLifeInc == 0 then g
          else g.changeProposal (.payLife (prop.payLife + nBfSpellLifeInc))
        let spellPredMentionsTargets (p : ObjectPred) : Bool :=
          let fold : ExprFold Bool := {
            shortCircuit := id
            onObjectPred := fun op acc => acc || match op with | .targets _ => true | _ => false
          }
          fold.foldObjectPred false p
        let nBfSpellTargetInc : Nat :=
          if !isSpell then 0
          else
            g.battlefieldAndEmblems.foldl (fun acc bObj =>
              let bCtrl := (g.controllerOf bObj).getD bObj.owner
              if !g.stillInGame bCtrl then acc
              else
                let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
                (g.staticAbilities bObj).foldl (fun acc sab =>
                  match sab with
                  | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly _ secondFromZone? exceptCtrlTurn) (.increaseGeneric amt) =>
                    let fromZOk :=
                      match fromZone?, secondFromZone? with
                      | none, none => true
                      | some z1, none => prop.original.zone.kind == z1
                      | none, some z2 => prop.original.zone.kind == z2
                      | some z1, some z2 => prop.original.zone.kind == z1 || prop.original.zone.kind == z2
                    if spellPredMentionsTargets spellPred &&
                        activeZones.contains bObj.zone.kind &&
                        EvalExpr.matchesPlayerFilter g bEnv casterFilter prop.caster &&
                        (!duringYourTurnOnly || g.isOnActiveTeam bCtrl) &&
                        (!exceptCtrlTurn || !g.isOnActiveTeam prop.caster) &&
                        notFrom?.all (fun zk => prop.original.zone.kind != zk) &&
                        fromZOk &&
                        nth?.all (fun n => g.countMatchingSpellsCastThisTurn prop.caster bEnv spellPred + 1 == n) &&
                        cond?.all (EvalExpr.evalCondition g bEnv) &&
                        EvalExpr.evalObjectPred g bEnv (.live spell) spellPred then
                      acc + (EvalExpr.evalValue g bEnv amt).toNat
                    else acc
                  | _ => acc) acc) 0
        let g :=
          if nSpellTargetInc == 0 && nBfSpellTargetInc == 0 && nSpellTargetManaIncs.isEmpty then g
          else
            -- CR 601.2f: apply target-based cost increases (e.g. Fireball, Strive/Twinflame, Kopala) BEFORE reductions.
            let extraInc := nSpellTargetManaIncs.foldl ManaCost.addCost (ManaCost.ofGeneric (nSpellTargetInc + nBfSpellTargetInc))
            let (_, recomputed) := prop.effectiveFaceAndCost g spell
              (extraIncrease := extraInc)
            g.changeProposal (.cost recomputed)
        let g :=
          if nBfTargetActInc == 0 then g
          else
            match prop.activation with
            | some ab =>
              -- CR 601.2f: apply target-based activation cost increases (e.g. Kopala) BEFORE reductions.
              let recomputed :=
                g.activationManaCost prop.caster ab (prop.sourceId.bind g.findObject?)
                  (chosenX := spell.chosenX) (extraIncrease := nBfTargetActInc)
                  (useFirstEquipFree := if prop.altCostAnnounced then prop.alternativeCost else true)
              g.changeProposal (.cost recomputed)
            | none =>
              g.changeProposal (.cost (prop.cost.addCost (ManaCost.ofGeneric nBfTargetActInc)))
        let nBfSpellTargetRed : Nat :=
          if !isSpell then 0
          else
            g.battlefieldAndEmblems.foldl (fun acc bObj =>
              let bCtrl := (g.controllerOf bObj).getD bObj.owner
              if !g.stillInGame bCtrl then acc
              else
                let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
                (g.staticAbilities bObj).foldl (fun acc sab =>
                  match sab with
                  | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly _ secondFromZone? exceptCtrlTurn) (.reduceGeneric amt) =>
                    let fromZOk :=
                      match fromZone?, secondFromZone? with
                      | none, none => true
                      | some z1, none => prop.original.zone.kind == z1
                      | none, some z2 => prop.original.zone.kind == z2
                      | some z1, some z2 => prop.original.zone.kind == z1 || prop.original.zone.kind == z2
                    if spellPredMentionsTargets spellPred &&
                        activeZones.contains bObj.zone.kind &&
                        EvalExpr.matchesPlayerFilter g bEnv casterFilter prop.caster &&
                        (!duringYourTurnOnly || g.isOnActiveTeam bCtrl) &&
                        (!exceptCtrlTurn || !g.isOnActiveTeam prop.caster) &&
                        notFrom?.all (fun zk => prop.original.zone.kind != zk) &&
                        fromZOk &&
                        nth?.all (fun n => g.countMatchingSpellsCastThisTurn prop.caster bEnv spellPred + 1 == n) &&
                        cond?.all (EvalExpr.evalCondition g bEnv) &&
                        EvalExpr.evalObjectPred g bEnv (.live spell) spellPred then
                      acc + (EvalExpr.evalValue g bEnv amt).toNat
                    else acc
                  | _ => acc) acc) 0
        let g := nSpellTargetManaReds.foldl (fun g mc => g.changeProposal (.reduceCostBy mc)) g
        let nRed := nSpellTargetRed + nActTarget + nEquip + nBfTargetAct + nBfSpellTargetRed
        if nRed == 0 then g
        else g.changeProposal (.reduceCostBy (ManaCost.ofGeneric nRed))

/-- Whether the proposed spell or ability still needs targets announced (CR 601.2c). -/
def proposedNeedsTarget (g : Game) (prop : ProposedSpell) : Bool :=
  if prop.overloaded then false
  else
  match g.findObject? prop.spellId with
  | none => false
  | some o =>
    match prop.kind with
    | .spell =>
      match g.currentSpellEffect o with
      | some e =>
        e.requiresTarget &&
          !(g.pruneInactiveOnlyIfSpec prop.caster e.effectiveTargetSpec (some o.id) (some o.id)).isEmpty
      | none =>
        let bc := g.baseCard o
        if bc.isModal then false
        else bc.requiresTarget || g.isAura o || prop.chosenAltCast == some .mutate
    | .activatedAbility =>
      match o.abilityEffect with
      | some e =>
        e.requiresTarget &&
          !(g.pruneInactiveOnlyIfSpec prop.caster e.effectiveTargetSpec prop.sourceId (some o.id)).isEmpty
      | none => false
    | .turnFaceUp | .unlockDoor _ => false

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
