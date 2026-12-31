import Mtg.Engine.Card.ExprPrint
import Mtg.Engine.Card.Targeting
import Mtg.Engine.Card.TriggerPattern

/-!
# Layer-2 Targeting & Trigger-Pattern Oracle Printing (`Mtg.Engine.CardPrint`)

Canonical `ToOracle`, noun-phrase, and clause rendering for `CountRange`,
`TargetDomain`, `TargetSlot`, `TargetSpec`, `TriggerWord`, and `TriggerPattern`,
kept in `-O0` `Mtg.Engine.CardPrint` in parallel with `CostManaPrint` so `-O1`
`Mtg.Engine.CardModel`, `Mtg.Engine.GameCore`, and Stage 1–5
`Mtg.Engine.OracleParser` stay free of `ToOracle` dependencies.
-/

namespace Mtg.Engine

/-! ### `CountRange`, `TargetDomain`, `TargetSlot`, and `TargetSpec` -/

namespace CountRange

/-- Whether this count renders its noun phrase in plural form. -/
def isPlural : CountRange → Bool
  | .exact n => n != 1
  | .exactX => true
  | .upToX => true
  | .upTo n => n != 1
  | .between _ hi => hi != 1
  | .anyNumber => true

private def countWord (n : Nat) : String :=
  if n == 1 then "one" else englishNumber n

/-- Leading Oracle quantifier phrase before `"target"` / `"other target"`. Empty for `.exact 1`. -/
def quantifierPrefix : CountRange → String
  | .exact 1 => ""
  | .exact n => countWord n
  | .exactX => "X"
  | .upToX => "up to X"
  | .upTo n => s!"up to {countWord n}"
  | .between lo hi =>
    if hi == lo + 1 then s!"{countWord lo} or {countWord hi}"
    else s!"{countWord lo} to {countWord hi}"
  | .anyNumber => "any number of"

end CountRange

private def objPredAtoms : ObjectPred → List ObjectPred
  | .all ps => ps.toList
  | p => [p]

private def splitOtherThan (pred : ObjectPred) : Bool × ObjectPred :=
  let atoms := objPredAtoms pred
  let hasOther := atoms.any (fun | .otherThan .this => true | _ => false)
  if !hasOther then (false, pred)
  else
    let rest := atoms.filter (fun | .otherThan .this => false | _ => true)
    (true, ObjectPred.andAll rest.toArray)


/-! ### Canonical `ToOracle` Rendering (`TargetDomain`, `TargetSlot`, `TargetSpec`) -/

private partial def renderObjectFilterForTarget (ctx : PrintCtx) (zones : ZoneSetSpec) (pred : ObjectPred) : String :=
  -- Special concise Oracle phrasing for bare creature-subtype permanent targets:
  -- e.g. `"Elf you control"`, `"Goblin or Orc you control"`.
  let atoms := objPredAtoms pred
  if zones == .battlefield && atoms.contains (.otherThan .triggerSubject) then
    let restAtoms := atoms.filter (· != .otherThan .triggerSubject)
    let restPred := ObjectPred.andAll restAtoms.toArray
    let baseS := renderObjectFilterForTarget ctx zones restPred
    let noun := if restAtoms.contains (.hasType .creature) then "creature" else "permanent"
    s!"{baseS} other than that {noun}"
  else
  let bareCreatureSubtype? : Option String :=
    if zones != .battlefield then none
    else
      match atoms with
      | [.hasSubtype (.literal s), .hasType .creature, .controlledBy { relation := .you, pred := .any }] =>
        if s.isCreatureType then
          some s!"{if ctx.plural then s.pluralName else s.englishName} you control"
        else none
      | [.any ss, .hasType .creature, .controlledBy { relation := .you, pred := .any }] =>
        let subs := ss.toList.filterMap fun
          | .hasSubtype (.literal s) => if s.isCreatureType then some s else none
          | _ => none
        if subs.length == ss.size && !subs.isEmpty then
          let names := subs.map fun s => if ctx.plural then s.pluralName else s.englishName
          some s!"{orJoin names} you control"
        else none
      | _ => none
  match bareCreatureSubtype? with
  | some s => s
  | none =>
    let raw :=
      if zones.zones == #[.graveyard] then
        -- Render graveyard targets using `"from ... graveyard"` after any `with` clauses
        -- (matching standard MTG Oracle wording: `"target creature card with mana value 3 or less from your graveyard"`).
        let base := toOracleStr (ObjectFilter.mk .battlefield pred) { ctx with capitalize := false }
        let base :=
          if !atoms.any (fun | .isKind .card | .isKind .permanentCard => true | _ => false) &&
             !base.endsWith " card" && !base.endsWith " cards" then
            -- Ensure `"card"` head appears when no explicit `.isKind` atom was supplied.
            toOracleStr (ObjectFilter.mk .battlefield (ObjectPred.andAll (atoms.toArray.push .isCard)))
              { ctx with capitalize := false }
          else base
        let gyLoc :=
          match zones.owner with
          | .any => "from a graveyard"
          | .matching { relation := .you, pred := .any } => "from your graveyard"
          | .matching { relation := .opponent, pred := .any } => "from an opponent's graveyard"
          | .matching pf => s!"from {toOracleStr pf { ctx with capitalize := false }}'s graveyard"
          | .ofPlayer .you => "from your graveyard"
          | .ofPlayer pe => s!"from {toOracleStr pe { ctx with capitalize := false }}'s graveyard"
        s!"{base} {gyLoc}"
      else
        let rendered := toOracleStr (ObjectFilter.mk zones pred) { ctx with capitalize := false }
        -- Omit redundant `" on the stack"` when `"spell"` / `"spells"` already implies the stack.
        if zones == .stack && atoms.any (· == .isKind .spell) then
          rendered.replace " on the stack" ""
        else rendered
    -- Idiomatic MTG comma between `"nonland"` and `"nontoken"`.
    (raw.replace "nontoken nonland" "nonland, nontoken").replace "nonland nontoken" "nonland, nontoken"

private def renderPlayerTargetBody (ctx : PrintCtx) (pf : PlayerFilter) : String :=
  match pf.relation, pf.pred with
  | .anyPlayer, .any => if ctx.plural then "players" else "player"
  | .opponent, .any => if ctx.plural then "opponents" else "opponent"
  | .teammate, .any => if ctx.plural then "teammates" else "teammate"
  | .yourTeam, .any => "your team"
  | .you, .any => "you"
  | .anyPlayer, .isDefendingPlayer => "defending player"
  | .anyPlayer, .isChosenPlayer => "the chosen player"
  | .anyPlayer, .isSecretChosenPlayer => "the chosen player"
  | .opponent, .isActivePlayer => "opponent whose turn it is"
  | .anyPlayer, .isActivePlayer => "player whose turn it is"
  | .anyPlayer, .isSeat _ | .anyPlayer, .thatPlayer => "that player"
  | .anyPlayer, .not (.matchesExpr .you) => if ctx.plural then "other players" else "other player"
  | rel, p =>
    let head :=
      match rel with
      | .anyPlayer => if ctx.plural then "players" else "player"
      | .opponent => if ctx.plural then "opponents" else "opponent"
      | .teammate => if ctx.plural then "teammates" else "teammate"
      | .yourTeam => "your team"
      | .you => "you"
    s!"{head} who {toOracleStr p { ctx with capitalize := false }}"

private partial def renderDomainBody (ctx : PrintCtx) : TargetDomain → String
  | .object zones pred => renderObjectFilterForTarget ctx zones pred
  | .player pf => renderPlayerTargetBody ctx pf
  | .anyTarget .any => if ctx.plural then "targets" else "any target"
  | .anyTarget (.otherThan _) => if ctx.plural then "other targets" else "any other target"
  | .anyTarget (.filtered op pf) =>
    match op, pf with
    | .not inner, { relation := .anyPlayer, pred := .any } =>
      let innerS := toOracleStr inner { ctx with plural := false, capitalize := false }
      if ctx.plural then s!"targets that aren't {innerS}"
      else s!"any target that isn't {indefinite innerS} {innerS}"
    | _, _ =>
      s!"{renderObjectFilterForTarget ctx .battlefield op} or {renderPlayerTargetBody ctx pf}"
  | .stackAbility ctrl src kind singleOnly targets? =>
    let ctrlS :=
      if ctrl == PlayerFilter.you then "you control"
      else if ctrl == PlayerFilter.opponent then "an opponent controls"
      else if ctrl == PlayerFilter.any then ""
      else s!"{toOracleStr ctrl { ctx with capitalize := false }} controls"
    let abWord :=
      match kind with
      | .activatedOrTriggered =>
        if ctx.plural then "activated or triggered abilities" else "activated or triggered ability"
      | .activated =>
        if ctx.plural then "activated abilities" else "activated ability"
      | .triggered =>
        if ctx.plural then "triggered abilities" else "triggered ability"
    let srcPart :=
      match src with
      | .all #[] => ""
      | .hasType ty =>
        let w := ty.oracleWord
        s!" from {indefinite w} {w} source"
      | other =>
        let w := toOracleStr (ObjectFilter.mk .battlefield other) { ctx with plural := false, capitalize := false }
        s!" from {indefinite w} {w} source"
    let singlePart := if singleOnly then " with a single target" else ""
    let tgtPart :=
      match targets? with
      | none => ""
      | some tgt => s!" that targets {toOracleStr tgt { ctx with capitalize := false }}"
    let mid := if ctrlS.isEmpty then abWord else s!"{abWord} {ctrlS}"
    s!"{mid}{srcPart}{singlePart}{tgtPart}"
  | .anyOf ds =>
    if ds == #[.object .stack (.isKind .singleTargetSpell), .stackAbility .any .anyObject .activatedOrTriggered true none] then
      if ctx.plural then "spells or abilities with a single target" else "spell or ability with a single target"
    else if let #[.object zs1 (.all #[.isKind .spell, .targets tgt1]),
                  .stackAbility ctrl2 .anyObject .activatedOrTriggered false (some tgt2)] := ds then
      if zs1 == .stack && ctrl2 == .any && tgt1 == tgt2 then
        let head := if ctx.plural then "spells or abilities" else "spell or ability"
        s!"{head} that targets {toOracleStr tgt1 { ctx with capitalize := false }}"
      else
        let parts := ds.map (renderDomainBody ctx)
        let parts := parts.map fun p => p.replace " from a graveyard" " in a graveyard"
        orJoin parts.toList
    else if ds == #[.player .opponent, .object .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .opponent])] then
      "opponent, creature an opponent controls, or planeswalker an opponent controls"
    else if ds == #[.object .stack (.all #[.isSpell, .controlledBy .opponent]), .object .battlefield (.all #[.not (.hasType .land), .controlledBy .opponent])] then
      if ctx.plural then "spells or nonland permanents an opponent controls"
      else "spell or nonland permanent an opponent controls"
    else
      let parts := ds.map (renderDomainBody ctx)
      -- Special `"creature card in a graveyard"` phrasing for multi-zone union.
      let parts := parts.map fun p => p.replace " from a graveyard" " in a graveyard"
      orJoin parts.toList
  | .gameZone => if ctx.plural then "zones" else "zone"
  | .emblemOrTracker => if ctx.plural then "emblems or trackers" else "emblem or tracker"

private def renderGroupConstraintSuffix (ctx : PrintCtx) : GroupTargetConstraint → String
  | .totalManaValueAtMost cap =>
    s!" with total mana value {toOracleStr cap { ctx with capitalize := false }} or less"
  | .totalPowerAtMost cap =>
    s!" with total power {toOracleStr cap { ctx with capitalize := false }} or less"
  | .shareCharacteristic .color => " that share a color"
  | .shareCharacteristic .cardType => " that share a card type"
  | .shareCharacteristic .permanentType => " that share a permanent type"
  | .shareCharacteristic .creatureType => " that share a creature type"
  | .shareCharacteristic .landType => " that share a land type"
  | .shareCharacteristic .subtype => " that share a subtype"
  | .shareCharacteristic .name => " that share a name"
  | .distinctControllers => " with different controllers"
  | .distinctNames => " with different names"
  | .distinctCardTypes => " of each card type"
  | .sameOwner => " from a single graveyard"
  | .sameController => " controlled by the same player"
  | .distinctPowers => " with different powers"
  | .distinctManaValues => " with different mana values"
  | .atLeastOneCombined => ""
  | .minCardTypes n => s!" with {englishNumber n} or more card types among them"
  | .sameToughness => " with equal toughness"

/-- Render one `TargetSlot` to canonical Oracle text (CR 115.1 / 207). -/
def TargetSlot.renderOracle (ctx : PrintCtx) (slot : TargetSlot) : String :=
  let plural := slot.count.isPlural
  let subCtx := { ctx with plural, capitalize := false }
  let domain :=
    match slot.forEach? with
    | some pf =>
      if pf == PlayerFilter.opponent then slot.domain.substituteOpponent .thatPlayer
      else slot.domain
    | none => slot.domain
  let qPfx :=
    if slot.xBound? == some .eventAmount then
      match slot.count with
      | .upToX => "up to that many"
      | .exactX => "that many"
      | _ => slot.count.quantifierPrefix
    else slot.count.quantifierPrefix
  let core : String :=
    match domain with
    | .anyTarget .any =>
      if slot.count == CountRange.exact 1 then "any target"
      else if qPfx.isEmpty then "any target"
      else s!"{qPfx} {if plural then "targets" else "target"}"
    | .anyTarget (.otherThan _) =>
      if slot.count == CountRange.exact 1 then "any other target"
      else if qPfx.isEmpty then "any other target"
      else s!"{qPfx} other {if plural then "targets" else "target"}"
    | .anyTarget (.filtered (.not inner) { relation := .anyPlayer, pred := .any }) =>
      let innerS := toOracleStr inner { ctx with plural := false, capitalize := false }
      if slot.count == CountRange.exact 1 || qPfx.isEmpty then
        s!"any target that isn't {indefinite innerS} {innerS}"
      else s!"{qPfx} targets that aren't {innerS}"
    | .object zones pred =>
      let (hasOther, restPred) := splitOtherThan pred
      let body := renderObjectFilterForTarget subCtx zones restPred
      if hasOther then
        if slot.count == CountRange.exact 1 then s!"another target {body}"
        else s!"{qPfx} other target {body}"
      else
        if qPfx.isEmpty then s!"target {body}"
        else s!"{qPfx} target {body}"
    | .player { relation := .anyPlayer, pred := .not (.matchesExpr .you) }
    | .player { relation := .anyPlayer, pred := .not (.matchesExpr (.triggerPlayer .actor)) } =>
      if slot.count == CountRange.exact 1 then "another target player"
      else s!"{qPfx} other target {if plural then "players" else "player"}"
    | .anyOf #[.object { zones := #[.battlefield], owner := .any } (.otherThan .this), .player { relation := .opponent, pred := .any }] =>
      if slot.count == CountRange.exact 1 then "another target permanent or opponent"
      else if qPfx.isEmpty then "other target permanents or opponents"
      else s!"{qPfx} other target permanents or opponents"
    | .anyOf #[.object { zones := #[.battlefield], owner := .any } (.all #[.otherThan .this, .hasType .battle]), .player { relation := .opponent, pred := .any }] =>
      if slot.count == CountRange.exact 1 then "another target battle or opponent"
      else if qPfx.isEmpty then "other target battles or opponents"
      else s!"{qPfx} other target battles or opponents"
    | .anyOf #[.object { zones := #[.battlefield], owner := .any } (.all #[.otherThan .this, .hasType .creature]), .object { zones := #[.stack], owner := .any } (.isKind .spell)] =>
      let noun := if plural then "creatures or spells" else "creature or spell"
      if slot.count == CountRange.exact 1 then s!"another target {noun}"
      else if qPfx.isEmpty then s!"other target {noun}"
      else s!"{qPfx} other target {noun}"
    | .anyOf #[.object { zones := #[.battlefield], owner := .any } (.all #[.otherThan .this, .hasType .creature]), .object { zones := #[.graveyard], owner := .any } (.all #[.hasType .creature, .isKind .card])] =>
      let noun := if plural then "creatures from the battlefield and/or creature cards from graveyards" else "creature from the battlefield or creature card from a graveyard"
      if slot.count == CountRange.exact 1 then s!"another target {noun}"
      else if qPfx.isEmpty then s!"other target {noun}"
      else s!"{qPfx} other target {noun}"
    | other =>
      let body := renderDomainBody subCtx other
      if qPfx.isEmpty then s!"target {body}"
      else s!"{qPfx} target {body}"
  let gcSfx :=
    match slot.groupConstraint? with
    | some gc => renderGroupConstraintSuffix subCtx gc
    | none => ""
  let core :=
    if slot.groupConstraint? == some .sameOwner && core.endsWith " from a graveyard" then
      (core.dropEnd " from a graveyard".length).copy
    else core
  let randSfx := if slot.atRandom then " chosen at random" else ""
  let chooserSfx :=
    match slot.chooser? with
    | some pf =>
      if pf == PlayerFilter.opponent then " of an opponent's choice"
      else if pf == PlayerFilter.any then " of a player's choice"
      else if pf == ({ relation := .anyPlayer, pred := .matchesExpr (.triggerPlayer .damagedPlayer) } : PlayerFilter) then " of that player's choice"
      else s!" of {toOracleStr pf { ctx with capitalize := false }}'s choice"
    | none => ""
  let full :=
    match slot.forEach? with
    | some pf =>
      let who :=
        if pf == PlayerFilter.opponent then "each opponent"
        else if pf == PlayerFilter.any then "each player"
        else s!"each {toOracleStr pf { ctx with capitalize := false }}"
      s!"for {who}, {core}{gcSfx}{randSfx}{chooserSfx}"
    | none => s!"{core}{gcSfx}{randSfx}{chooserSfx}"
  if ctx.capitalize then capitalizeAscii full else full

instance : ToOracle TargetDomain where
  toOracle ctx d :=
    let s := renderDomainBody { ctx with capitalize := false } d
    if ctx.capitalize then capitalizeAscii s else s

instance : ToOracle TargetSlot where
  toOracle ctx slot := slot.renderOracle ctx

instance : ToOracle TargetSpec where
  toOracle ctx ts :=
    let raw :=
      match ts.slots.toList with
      | [] => ""
      | [s] => s.renderOracle { ctx with capitalize := false }
      | [s0, s1] =>
        let isSecondDistinct :=
          s0 == s1 &&
            ts.crossSlotConstraints.any fun c =>
              c.relation == .distinct && c.slots == #[0, 1]
        if isSecondDistinct then
          s!"{s0.renderOracle { ctx with capitalize := false }} and a second {s1.renderOracle { ctx with capitalize := false }}"
        else
          s!"{s0.renderOracle { ctx with capitalize := false }} and {s1.renderOracle { ctx with capitalize := false }}"
      | ss =>
        String.intercalate " and " (ss.map fun s => s.renderOracle { ctx with capitalize := false })
    if ctx.capitalize then capitalizeAscii raw else raw


namespace TargetSlot

/-- Canonical Oracle noun phrase for this slot. -/
def noun (s : TargetSlot) : String :=
  s.renderOracle {}


end TargetSlot

namespace TargetSpec

/-- Canonical Oracle noun phrase for this targeting specification. -/
def noun (ts : TargetSpec) : String :=
  toOracleStr ts


/-- Canonical Oracle noun for slot `slotIdx` (with its exact `CountRange`
quantifier, e.g. `"up to one target creature"`, `"target player"`). -/
def announcedSlotNoun (ts : TargetSpec) (slotIdx : Nat) : String :=
  match ts.slots[slotIdx]? with
  | some s => s.noun
  | Option.none => ""

/-- Canonical Oracle noun for the `"target"` word containing flat position `pos`. -/
def announcedPosNoun (ts : TargetSpec) (pos : Nat) : String :=
  ts.announcedSlotNoun (ts.slotIndexOfPos pos)


end TargetSpec

/-! ### `TriggerWord` and `TriggerPattern` -/

namespace TriggerWord

def toOracleStr : TriggerWord → String
  | .when => "When"
  | .whenever => "Whenever"
  | .at => "At"

end TriggerWord

instance : ToOracle TriggerWord where
  toOracle ctx w :=
    let s := w.toOracleStr
    if ctx.capitalize then s else s.map Char.toLower


namespace TriggerPattern

/-! ### Canonical `ToOracle` rendering -/

private def subjPhrase (ctx : PrintCtx) (pred : ObjectPred) (plural : Bool := false)
    (zone : ZoneSetSpec := .battlefield) : String :=
  if pred == .sameAs .chosenObject then "the chosen creature"
  else if pred == .all #[.hasType .creature, .controlledBy .you,
      .hasAttachment { zones := { zones := #[.battlefield], owner := .any }, pred := .hasSubtype (.literal .equipment) }] then
    if plural then "equipped creatures you control" else "an equipped creature you control"
  else if pred == .all #[.otherThan .this, .hasType .creature, .controlledBy .you,
      .any #[.hasSubtype (.literal .goblin), .hasSubtype (.literal .orc), .hasSubtype (.literal .army)]] then
    if plural then "other Goblins, Orcs, or Armies you control" else "another Goblin, Orc, or Army you control"
  else
    match pred with
    | .sameAs .this => ctx.selfRef
    | .sameAs .attachedHost => "enchanted creature"
    | .all #[.hasType .land, .sameAs .attachedHost] => "fortified land"
    | .sameAs (.target 0) => "it"
    | .sameAs (.target i) => s!"target {i + 1}"
    | .any #[.sameAs .this, .hasType .creature] => s!"{ctx.selfRef} or another creature"
    | .any #[.sameAs .this, .sameAs .attachedHost] => s!"{ctx.selfRef} or equipped creature"
    | .any #[.sameAs .this, .all #[.hasType .land, .sameAs .attachedHost]] => s!"{ctx.selfRef} or fortified land"
    | _ =>
      let noun := ToOracle.toOracle { ctx with capitalize := false, plural } ({ zones := zone, pred } : ObjectFilter)
      if plural then noun
      else if noun.startsWith "another " || noun.startsWith "other " || noun.startsWith "this " ||
          noun.startsWith "your " || noun.startsWith "equipped " || noun.startsWith "enchanted " ||
          noun.startsWith "fortified " then noun
      else s!"{indefinite noun} {noun}"

private def playerClause (ctx : PrintCtx) (pf : PlayerFilter) : String :=
  if pf == .you then "you"
  else if pf == .opponent then "an opponent"
  else if pf == .any then "a player"
  else ToOracle.toOracle { ctx with capitalize := false } pf

private def pluralVerb (pf : PlayerFilter) (sg pl : String) : String :=
  if pf == .you then pl else sg

@[noinline] private def renderZoneAndCardClause (ctx : PrintCtx) (grouping : BatchGrouping)
    (limit : TriggerLimit) : TriggerPattern → String
  | .zoneChange subj fromZ toZ verb? _ (some causedBy) _ =>
    let batch := grouping == .oncePerBatch
    let ctrlS := if causedBy == .you then "you control" else s!"{playerClause ctx causedBy} controls"
    let cardsS := if batch then "one or more cards" else "a card"
    let fromLib :=
      match subj with
      | .ownedBy { relation := .opponent, pred := .any } => "an opponent's library"
      | .ownedBy { relation := .you, pred := .any } => "your library"
      | .ownedBy pf => s!"{playerClause ctx pf}'s library"
      | _ => "a library"
    if verb? == some .destroy && fromZ.isBattlefieldOnly then
      let subjS :=
        if batch then s!"one or more {subjPhrase ctx subj (plural := true)}"
        else subjPhrase ctx subj (plural := false)
      s!"a spell or ability {ctrlS} destroys {subjS}"
    else if toZ == .exile && fromZ == .library then
      s!"a spell or ability {ctrlS} causes {cardsS} to be exiled from {fromLib}"
    else
      s!"a spell or ability {ctrlS} causes {cardsS} to change zones"
  | .zoneChange subj .library .graveyard (some .mill) (some who) none _ =>
    let w := playerClause ctx who
    let v := pluralVerb who "mills" "mill"
    let cardsS :=
      if subj == .anyObject then
        if grouping == .oncePerBatch then "one or more cards" else "a card"
      else if subj == .not (.hasType .land) then
        if grouping == .oncePerBatch then "one or more nonland cards" else "a nonland card"
      else
        if grouping == .oncePerBatch then s!"one or more {subjPhrase ctx subj (plural := true)}"
        else subjPhrase ctx subj (plural := false)
    s!"{w} {v} {cardsS}"
  | .zoneChange subj .library .graveyard (some .mill) none none _ =>
    let batch := grouping == .oncePerBatch
    let s :=
      if subj == .not (.hasType .land) then
        if batch then "one or more nonland cards" else "a nonland card"
      else if batch then s!"one or more {subjPhrase ctx subj (plural := true)}"
      else subjPhrase ctx subj (plural := false)
    if batch then s!"{s} are milled" else s!"{s} is milled"
  | .zoneChange subj fromZ toZ (some .resolve) none none none =>
    if fromZ.isStackOnly && toZ.isGraveyardOnly then
      match subj with
      | .sameAs .this
      | .all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]] =>
        "this spell is put into a graveyard during its resolution"
      | _ =>
        let batch := grouping == .oncePerBatch
        let s :=
          if batch then s!"one or more {subjPhrase ctx subj (plural := true)}"
          else subjPhrase ctx subj (plural := false)
        if batch then s!"{s} are put into a graveyard during their resolution"
        else s!"{s} is put into a graveyard during its resolution"
    else
      s!"{subjPhrase ctx subj (plural := false)} changes zones"
  | .zoneChange subj fromZ toZ _ _ none enteredTapped? =>
    let batch := grouping == .oncePerBatch
    let tapS :=
      match enteredTapped? with
      | some true => " tapped"
      | some false => " untapped"
      | none => ""
    let s :=
      if batch then s!"one or more {subjPhrase ctx subj (plural := true)}"
      else subjPhrase ctx subj (plural := false)
    if toZ.isBattlefieldOnly then
      if fromZ == .exile then
        if batch then s!"{s} enter{tapS} from exile" else s!"{s} enters{tapS} from exile"
      else if fromZ.isGraveyardOnly then
        let gy :=
          match fromZ with
          | .inZones { owner := .matching pf, .. } =>
            if pf == PlayerFilter.you then "your graveyard"
            else if pf == PlayerFilter.opponent then "an opponent's graveyard"
            else "a graveyard"
          | _ => "a graveyard"
        if batch then s!"{s} enter{tapS} from {gy}" else s!"{s} enters{tapS} from {gy}"
      else
        let splitCtrlUnderYou? : Option ObjectPred :=
          match subj with
          | .all ps =>
            if ps.contains (.controlledBy .you) && ps.contains (.ownedBy .opponent) then
              some (ObjectPred.andAll (ps.filter (· != .controlledBy .you)))
            else none
          | _ => none
        match splitCtrlUnderYou? with
        | some subjNoCtrl =>
          let sNoCtrl :=
            if batch then s!"one or more {subjPhrase ctx subjNoCtrl (plural := true)}"
            else subjPhrase ctx subjNoCtrl (plural := false)
          if batch then s!"{sNoCtrl} enter{tapS} under your control" else s!"{sNoCtrl} enters{tapS} under your control"
        | none =>
          if batch then s!"{s} enter{tapS}" else s!"{s} enters{tapS}"
    else if fromZ.isBattlefieldOnly && toZ.isGraveyardOnly then
      match toZ with
      | .inZones { owner := .matching pf, .. } =>
        if pf == PlayerFilter.you then
          if batch then s!"{s} are put into your graveyard from the battlefield"
          else s!"{s} is put into your graveyard from the battlefield"
        else if pf == PlayerFilter.opponent then
          if batch then s!"{s} are put into an opponent's graveyard from the battlefield"
          else s!"{s} is put into an opponent's graveyard from the battlefield"
        else if subj == .hasType .artifact then
          if batch then "one or more artifacts are put into a graveyard from the battlefield"
          else "an artifact is put into a graveyard from the battlefield"
        else if subj == .all #[.controlledBy .you, .sameAs (.target 0)] then
          "it dies under your control"
        else if let .all #[.controlledBy .you, .sameAs (.target i)] := subj then
          s!"target {i + 1} dies under your control"
        else if batch then s!"{s} die" else s!"{s} dies"
      | _ =>
        if subj == .hasType .artifact then
          if batch then "one or more artifacts are put into a graveyard from the battlefield"
          else "an artifact is put into a graveyard from the battlefield"
        else if subj == .all #[.controlledBy .you, .sameAs (.target 0)] then
          "it dies under your control"
        else if let .all #[.controlledBy .you, .sameAs (.target i)] := subj then
          s!"target {i + 1} dies under your control"
        else if batch then s!"{s} die" else s!"{s} dies"
    else if fromZ.isBattlefieldOnly && toZ == .hand then
      if batch then s!"{s} are returned to their owners' hands"
      else s!"{s} is returned to its owner's hand"
    else if fromZ.isBattlefieldOnly && toZ == .exile then
      if batch then s!"{s} are exiled from the battlefield"
      else s!"{s} is exiled from the battlefield"
    else if toZ == .exile then
      if batch && subj == .any #[.all #[.inZone .battlefield, .hasType .creature, .controlledBy .you], .all #[.inZone .graveyard, .hasType .creature, .ownedBy .you]] then
        "one or more creatures you control and/or creature cards in your graveyard are put into exile"
      else
      let fromS :=
        match fromZ with
        | .inZones { zones := #[.library, .graveyard], owner := .matching pf } =>
          if pf == PlayerFilter.you then "from your library and/or your graveyard"
          else s!"from {playerClause ctx pf}'s library and/or graveyard"
        | .inZones { zones := #[.graveyard, .battlefield], owner := .any }
        | .inZones { zones := #[.battlefield, .graveyard], owner := .any } =>
          "from graveyards and/or the battlefield"
        | .inZones { zones := #[.hand, .library], owner := .matching pf } =>
          if pf == PlayerFilter.you then "from your hand or library" else "from a hand or library"
        | .inZones { zones := #[.library], owner := .matching pf } =>
          if pf == PlayerFilter.you then "from your library" else "from a library"
        | .inZones { zones := #[.graveyard], owner := .matching pf } =>
          if pf == PlayerFilter.you then "from your graveyard" else "from a graveyard"
        | _ => ""
      let tail := if fromS.isEmpty then "" else s!" {fromS}"
      if batch then s!"{s} are put into exile{tail}" else s!"{s} is put into exile{tail}"
    else if fromZ.isBattlefieldOnly && toZ == .notIn .graveyard then
      if batch then s!"{s} leave the battlefield without dying"
      else s!"{s} leaves the battlefield without dying"
    else if fromZ.isBattlefieldOnly then
      if batch then s!"{s} leave the battlefield" else s!"{s} leaves the battlefield"
    else if fromZ.isGraveyardOnly then
      let gy :=
        match fromZ with
        | .inZones { owner := .matching pf, .. } =>
          if pf == PlayerFilter.you then "your graveyard" else "a graveyard"
        | _ => "a graveyard"
      if batch then s!"{s} leave {gy}" else s!"{s} leaves {gy}"
    else if toZ.isGraveyardOnly then
      let gy :=
        match toZ with
        | .inZones { owner := .matching pf, .. } =>
          if pf == PlayerFilter.you then "your graveyard"
          else if pf == PlayerFilter.opponent then "an opponent's graveyard"
          else "a graveyard"
        | _ => "a graveyard"
      let fromS :=
        match fromZ with
        | .inZones { zones := #[.hand, .library], owner := .matching pf } =>
          if pf == PlayerFilter.you then "from your hand or library" else "from a hand or library"
        | .inZones { zones := #[.library], owner := .matching pf } =>
          if pf == PlayerFilter.you then "from your library" else "from a library"
        | .inZones { zones := #[.library], .. } => "from a library"
        | .notIn .battlefield => "from anywhere other than the battlefield"
        | _ => "from anywhere"
      if batch then s!"{s} are put into {gy} {fromS}"
      else s!"{s} is put into {gy} {fromS}"
    else if toZ == .inZones { zones := #[.library], owner := .any } then
      let fromS := if fromZ == .any then "from anywhere" else ""
      let tail := if fromS.isEmpty then "" else s!" {fromS}"
      if batch then s!"{s} are put into a library{tail}"
      else s!"{s} is put into a library{tail}"
    else
      s!"{s} changes zones"
  | .createTokens who tp =>
    let w := playerClause ctx who
    let v := pluralVerb who "creates" "create"
    let batch := grouping == .oncePerBatch
    let noun :=
      if tp == .anyObject then if batch then "one or more tokens" else "a token"
      else if batch then s!"one or more {subjPhrase ctx tp (plural := true)} tokens"
      else s!"{subjPhrase ctx tp (plural := false)} token"
    s!"{w} {v} {noun}"
  | .sacrifice who subj =>
    let w := playerClause ctx who
    let v := pluralVerb who "sacrifices" "sacrifice"
    if grouping == .oncePerBatch then
      s!"{w} {v} one or more {subjPhrase ctx subj (plural := true)}"
    else
      s!"{w} {v} {subjPhrase ctx subj}"
  | .drawCard who exceptFirst nth? =>
    let w := playerClause ctx who
    let v := pluralVerb who "draws" "draw"
    if exceptFirst then
      s!"{w} {v} a card except the first one they draw in each of their draw steps"
    else
      match nth? with
      | some n =>
        let poss := if who == .you then "your" else "their"
        let ord :=
          match n with
          | 1 => "first" | 2 => "second" | 3 => "third" | 4 => "fourth"
          | _ => s!"{n}th"
        s!"{w} {v} {poss} {ord} card in a turn"
      | none =>
        match limit with
        | .nthEachTurn 2 =>
          let poss := if who == .you then "your" else "their"
          s!"{w} {v} {poss} second card each turn"
        | .nthEachTurn n =>
          let poss := if who == .you then "your" else "their"
          s!"{w} {v} {poss} {n}th card each turn"
        | _ => s!"{w} {v} a card"
  | .discard who cp mustBeCycle =>
    let w := playerClause ctx who
    let ftS := if limit == .nthEachTurn 1 then " for the first time each turn" else ""
    if mustBeCycle then
      let objS :=
        if cp == .anyObject then "a card"
        else if cp == .otherThan .this then "another card"
        else subjPhrase ctx cp
      s!"{w} {pluralVerb who "cycles" "cycle"} {objS}{ftS}"
    else if grouping == .oncePerBatch || grouping == .perPlayerInBatch then
      if cp == .anyObject then
        s!"{w} {pluralVerb who "discards" "discard"} one or more cards{ftS}"
      else
        let cpWithCard : ObjectPred :=
          match cp with
          | .all ps => if ps.contains .isCard then cp else .all (ps.push .isCard)
          | p => if p == .isCard then p else .all #[p, .isCard]
        s!"{w} {pluralVerb who "discards" "discard"} one or more {subjPhrase ctx cpWithCard (plural := true)}{ftS}"
    else if cp == .anyObject then
      s!"{w} {pluralVerb who "discards" "discard"} a card{ftS}"
    else if cp == .sameAs .this then
      s!"{w} {pluralVerb who "discards" "discard"} this card{ftS}"
    else
      let cpWithCard : ObjectPred :=
        match cp with
        | .all ps => if ps.contains .isCard then cp else .all (ps.push .isCard)
        | p => if p == .isCard then p else .all #[p, .isCard]
      s!"{w} {pluralVerb who "discards" "discard"} {subjPhrase ctx cpWithCard}{ftS}"
  | .becomesTapped subj yt ft ck? byP? =>
    let batch := grouping == .oncePerBatch
    match byP? with
    | some pf =>
      let whoS := if pf == .you then "you tap" else s!"{playerClause ctx pf} taps"
      let subjS :=
        if batch then s!"one or more untapped {subjPhrase ctx subj (plural := true)}"
        else
          let sp := subjPhrase ctx subj
          let stripped :=
            if sp.startsWith "an " then sp.drop 3 |>.copy
            else if sp.startsWith "a " then sp.drop 2 |>.copy
            else sp
          s!"an untapped {stripped}"
      let base := s!"{whoS} {subjS}"
      let base := if yt then s!"{base} during your turn" else base
      if ft then s!"{base} for the first time each turn" else base
    | none =>
      let s :=
        if batch then s!"one or more {subjPhrase ctx subj (plural := true)}"
        else subjPhrase ctx subj
      let base := if batch then s!"{s} become tapped" else s!"{s} becomes tapped"
      let base :=
        match ck? with
        | some .teamwork => s!"{base} to pay a teamwork cost"
        | _ => base
      let base := if yt then s!"{base} during your turn" else base
      if ft then s!"{base}, if it's the first time that creature has become tapped this turn"
      else base
  | .becomesUntapped subj duringYourUntapStep =>
    if duringYourUntapStep && grouping == .oncePerBatch then
      match subj with
      | .controlledBy { relation := .you, pred := .any } =>
        "you untap one or more permanents during your untap step"
      | _ =>
        s!"you untap one or more {subjPhrase ctx subj (plural := true)} during your untap step"
    else if duringYourUntapStep then
      s!"{subjPhrase ctx subj} becomes untapped during your untap step"
    else s!"{subjPhrase ctx subj} becomes untapped"
  | .exiledWhileActivating subj fromZ ck =>
    let fromS :=
      if fromZ.isBattlefieldOnly then " from the battlefield"
      else if fromZ.isGraveyardOnly then " from a graveyard"
      else ""
    let kindS := match ck with | .craft => "a craft ability" | _ => "an ability"
    s!"{subjPhrase ctx subj} is exiled{fromS} while you're activating {kindS}"
  | .phasesOut subj => s!"{subjPhrase ctx subj} phases out"
  | .phasesIn subj => s!"{subjPhrase ctx subj} phases in"
  | .becomesUnattached att _ => s!"{subjPhrase ctx att} becomes unattached"
  | .becomesAttached att host mvLe =>
    let attS := subjPhrase ctx att
    let hostS := subjPhrase ctx host
    let mvS :=
      if mvLe then
        let isAuraPred : Bool :=
          match att with
          | .hasSubtype (.literal s) => s == .aura
          | .all ps => ps.any fun p => match p with | .hasSubtype (.literal s) => s == .aura | _ => false
          | _ => false
        let refS := if isAuraPred then "that Aura" else "that attachment"
        s!" with mana value less than or equal to {refS}'s mana value"
      else ""
    s!"{attS} becomes attached to {hostS}{mvS}"
  | .becomesPlotted subj =>
    let subjS := if subj == .sameAs .this then "this card" else subjPhrase ctx subj
    s!"{subjS} becomes plotted"
  | .controlLost subj _ (some nc) =>
    s!"{playerClause ctx nc} gains control of {subjPhrase ctx subj} from you"
  | .controlLost subj _ none => s!"you lose control of {subjPhrase ctx subj}"
  | .putCounters putter? kind? subj includePlayers =>
    match grouping with
    | .counterThreshold .lore _ => "a lore counter is put on this Saga"
    | .counterThreshold k #[n] =>
      let ord :=
        match n with
        | 1 => "first" | 2 => "second" | 3 => "third" | 4 => "fourth"
        | 5 => "fifth" | 6 => "sixth" | 7 => "seventh" | 8 => "eighth"
        | 9 => "ninth" | 10 => "tenth" | 11 => "eleventh" | 12 => "twelfth"
        | _ => s!"{n}th"
      let host := if k == .plan then "this enchantment" else subjPhrase ctx subj
      s!"the {ord} {k.oracleName} counter is put on {host}"
    | _ =>
      let cnt :=
        if grouping == .perOccurrence then
          match kind? with
          | some k => s!"{indefinite k.oracleName} {k.oracleName} counter"
          | none => "a counter"
        else
          match kind? with
          | some k => s!"one or more {k.oracleName} counters"
          | none => "one or more counters"
      let hostS :=
        if includePlayers && subj == .anyObject then "a permanent or player"
        else if includePlayers then s!"{subjPhrase ctx subj} or player"
        else if grouping == .oncePerBatch && subj != .sameAs .this && subj != .anyObject then
          s!"one or more {toOracleStr subj { ctx with plural := true, capitalize := false }}"
        else subjPhrase ctx subj
      match putter? with
      | some w =>
        s!"{playerClause ctx w} {pluralVerb w "puts" "put"} {cnt} on {hostS}"
      | none =>
        let cop := if grouping == .perOccurrence then "is" else "are"
        s!"{cnt} {cop} put on {hostS}"
  | .lastCounterRemoved kind subj =>
    s!"the last {kind.oracleName} counter is removed from {subjPhrase ctx subj}"
  | .counterRemoved remover? kind? subj =>
    let batch := grouping == .oncePerBatch
    let ctrS := match kind? with
      | some k => if batch then s!"one or more {k.oracleName} counters" else k.countersPhrase 1
      | none => if batch then "one or more counters" else "a counter"
    match remover? with
    | some who =>
      s!"{playerClause ctx who} {pluralVerb who "removes" "remove"} {ctrS} from {subjPhrase ctx subj}"
    | none =>
      let cop := if batch then "are" else "is"
      s!"{ctrS} {cop} removed from {subjPhrase ctx subj}"
  | .championed subj byObj =>
    s!"{subjPhrase ctx subj} is championed with {subjPhrase ctx byObj}"
  | _ => ""

@[noinline] private def renderCombatDamageLifeClause (ctx : PrintCtx) (grouping : BatchGrouping) :
    TriggerPattern → String
  | .attacks att tgt alone minAtt minPow? mustIncludeSelf exactAtt? firstTimeEachTurn otherAttPred? =>
    let ftS := if firstTimeEachTurn then " for the first time each turn" else ""
    if let some op := otherAttPred? then
      let noun0 := subjPhrase ctx op (plural := false)
      let noun :=
        if noun0.startsWith "an " then (noun0.drop 3).copy
        else if noun0.startsWith "a " then (noun0.drop 2).copy
        else noun0
      s!"{subjPhrase ctx att} and at least one other {noun} attack{ftS}"
    else
    match exactAtt?, minPow? with
    | some k, _ =>
      let nWord := englishNumber k
      let noun := if k == 1 then "creature" else "creatures"
      let tgtS := match tgt with
        | .any => ""
        | .battle => " a battle"
        | .player pf => s!" {playerClause ctx pf}"
        | .playerOrPlaneswalker pf => s!" {playerClause ctx pf} or a planeswalker they control"
      let isYourTeam : Bool :=
        match att with
        | .controlledBy pf => pf == .yourTeam
        | .all ps => ps.contains (.controlledBy .yourTeam)
        | _ => false
      if isYourTeam then s!"your team attacks with exactly {nWord} {noun}{tgtS}{ftS}"
      else s!"you attack with exactly {nWord} {noun}{tgtS}{ftS}"
    | none, some p =>
      if mustIncludeSelf then
        s!"{ctx.selfRef} attacks{ftS}, if you attacked with creatures with total power {p} or greater this combat"
      else s!"you attack with creatures with total power {p} or greater{ftS}"
    | none, none =>
      if mustIncludeSelf && minAtt ≥ 2 then
        if minAtt == 2 && att != .all #[.hasType .creature, .controlledBy .you] && att != .hasType .creature then
          let innerPred := match att with
            | .all ps => ObjectPred.andAll (ps.filter (· != .controlledBy .you))
            | p => p
          let noun0 := subjPhrase ctx innerPred (plural := false)
          let noun :=
            if noun0.startsWith "an " then (noun0.drop 3).copy
            else if noun0.startsWith "a " then (noun0.drop 2).copy
            else noun0
          s!"you attack with {ctx.selfRef} and another {noun}{ftS}"
        else
          let restN := minAtt - 1
          let restWord := if restN == 1 then "one other creature" else s!"{englishNumber restN} other creatures"
          s!"{ctx.selfRef} and at least {restWord} attack{ftS}"
      else if minAtt ≥ 2 then
        let nWord :=
          match minAtt with
          | 2 => "two"
          | 3 => "three"
          | n => toString n
        if tgt == .any && att == .all #[.hasType .creature, .controlledBy .you] then
          s!"you attack with {nWord} or more creatures{ftS}"
        else if tgt == .player .you && att == .all #[.hasType .creature, .controlledBy .opponent] then
          s!"an opponent attacks you with {nWord} or more creatures{ftS}"
        else
          let tgtS := match tgt with
            | .any => ""
            | .battle => " a battle"
            | .player pf => s!" {playerClause ctx pf}"
            | .playerOrPlaneswalker pf =>
            if pf == PlayerFilter.you then " you or a planeswalker you control"
            else s!" {playerClause ctx pf} or a planeswalker they control"
          s!"{nWord} or more {subjPhrase ctx att (plural := true)} attack{tgtS}{ftS}"
      else if grouping == .oncePerBatch || grouping == .perPlayerInBatch then
        let suffix :=
          match tgt with
          | .any => ""
          | .battle => " a battle"
          | .player pf => s!" {playerClause ctx pf}"
          | .playerOrPlaneswalker pf =>
            if pf == PlayerFilter.you then " you or a planeswalker you control"
            else s!" {playerClause ctx pf} or a planeswalker they control"
        if att == .all #[.hasType .creature, .controlledBy .you] && tgt == .any then s!"you attack{ftS}"
        else
          match att, tgt, grouping with
          | .all #[.hasSubtype (.literal s), .controlledBy .you], .any, .oncePerBatch =>
            s!"you attack with one or more {s.pluralName}{ftS}"
          | .hasType .creature, .playerOrPlaneswalker { relation := .opponent, pred := .any }, .oncePerBatch =>
            s!"one or more of your opponents are attacked{ftS}"
          | .hasType .creature, .player { relation := .anyPlayer, pred := .matchesExpr .enchantedPlayer }, .oncePerBatch =>
            s!"enchanted player is attacked{ftS}"
          | .hasType .creature, .player { relation := .you, pred := .any }, .oncePerBatch =>
            s!"a player attacks you{ftS}"
          | .any #[.sameAs .this, .all #[.isCommander, .controlledBy .you]], .any, .oncePerBatch =>
            s!"you attack with {ctx.selfRef} and/or your commander{ftS}"
          | _, _, _ =>
            s!"one or more {subjPhrase ctx att (plural := true)} attack{suffix}{ftS}"
      else
        let (baseAtt, whileSaddled) : ObjectPred × Bool :=
          match att with
          | .all ps =>
            if ps.contains (ObjectPred.hasDesignation .saddled) then
              (ObjectPred.andAll (ps.filter (· != ObjectPred.hasDesignation .saddled)), true)
            else (att, false)
          | _ => (att, false)
        let s :=
          if baseAtt == ObjectPred.sameAs .attachedHost then "equipped creature"
          else subjPhrase ctx baseAtt
        let tgtS :=
          match tgt with
          | .any => ""
          | .battle => " a battle"
          | .player pf => s!" {playerClause ctx pf}"
          | .playerOrPlaneswalker pf =>
            if pf == PlayerFilter.you then " you or a planeswalker you control"
            else s!" {playerClause ctx pf} or a planeswalker they control"
        let aloneS := if alone then " alone" else ""
        let saddledS := if whileSaddled then " while saddled" else ""
        s!"{s} attacks{tgtS}{aloneS}{saddledS}{ftS}"
  | .attacksWithGreaterPower s =>
    let subj := subjPhrase ctx s
    let poss := if s == .sameAs .this then s!"{subj}'s" else "its"
    s!"{subj} and at least one other creature with power greater than {poss} power attack"
  | .attackersUnblocked att tgt =>
    let tgtS := match tgt with
      | .any => ""
      | .battle => " a battle"
      | .player pf => s!" {playerClause ctx pf}"
      | .playerOrPlaneswalker pf => s!" {playerClause ctx pf} or a planeswalker they control"
    if grouping == .oncePerBatch then
      s!"one or more {subjPhrase ctx att (plural := true)} attack{tgtS} and aren't blocked"
    else
      s!"{subjPhrase ctx att} attacks{tgtS} and isn't blocked"
  | .blocks b => s!"{subjPhrase ctx b} blocks"
  | .blocksCreature b a => s!"{subjPhrase ctx b} blocks {subjPhrase ctx a}"
  | .becomesBlocked a minB =>
    if minB <= 1 then s!"{subjPhrase ctx a} becomes blocked"
    else s!"{subjPhrase ctx a} becomes blocked by {englishNumber minB} or more creatures"
  | .becomesBlockedBy a b => s!"{subjPhrase ctx a} becomes blocked by {subjPhrase ctx b}"
  | .exerts s who asItAttacksOnly =>
    let subj :=
      if grouping == .oncePerBatch then s!"one or more {subjPhrase ctx s (plural := true)}"
      else subjPhrase ctx s
    let atkS := if asItAttacksOnly then " as it attacks" else ""
    s!"{playerClause ctx who} {pluralVerb who "exerts" "exert"} {subj}{atkS}"
  | .transformsInto s fn? intoPred? =>
    match fn?, intoPred? with
    | some fn, _ => s!"{subjPhrase ctx s} transforms into {fn}"
    | none, some p =>
      let pS := ToOracle.toOracle { ctx with plural := false, capitalize := false } p
      s!"{subjPhrase ctx s} transforms into {indefinite pS} {pS}"
    | none, none => s!"{subjPhrase ctx s} transforms"
  | .turnedFaceUp s (some who) =>
    s!"{playerClause ctx who} {pluralVerb who "turns" "turn"} {subjPhrase ctx s} face up"
  | .turnedFaceUp s none => s!"{subjPhrase ctx s} is turned face up"
  | .connives s => s!"{subjPhrase ctx s} connives"
  | .explores s rev? =>
    let base :=
      if grouping == .oncePerBatch then s!"one or more {subjPhrase ctx s (plural := true)} explore"
      else s!"{subjPhrase ctx s} explores"
    match rev? with
    | none => base
    | some (.hasType .land) => s!"{base} a land card"
    | some (.not (.hasType .land)) => s!"{base} a nonland card"
    | some p =>
      let pS := ToOracle.toOracle { ctx with plural := false, capitalize := false } p
      s!"{base} {indefinite pS} {pS} card"
  | .evolves s =>
    if grouping == .oncePerBatch then
      s!"one or more {subjPhrase ctx s (plural := true)} evolve"
    else
      s!"{subjPhrase ctx s} evolves"
  | .trains s =>
    if grouping == .oncePerBatch then
      s!"one or more {subjPhrase ctx s (plural := true)} train"
    else
      s!"{subjPhrase ctx s} trains"
  | .mentors m t =>
    s!"{subjPhrase ctx m} mentors {subjPhrase ctx t}"
  | .mutates s =>
    s!"{subjPhrase ctx s} mutates"
  | .becomesDesignation s tag firstTime =>
    if tag == .solved && !firstTime && grouping == .perOccurrence then
      match s with
      | .all #[.hasSubtype (.literal sub), .controlledBy who] =>
        if sub == .«case» then
          s!"{playerClause ctx who} {pluralVerb who "solves" "solve"} a Case"
        else
          s!"{subjPhrase ctx s} becomes solved"
      | _ => s!"{subjPhrase ctx s} becomes solved"
    else
    let tagS := match tag with
      | .classLevel n => s!"level {n}"
      | .solved => "solved"
      | .saddled => "saddled"
      | .monstrous => "monstrous"
      | .suspected => "suspected"
      | .prepared => "prepared"
      | .harnessed => "harnessed"
      | .goaded => "goaded"
      | .ringBearer => "the Ring-bearer"
      | .echoUnpaid => "echo unpaid"
      | .renowned => "renowned"
    let ftS := if firstTime then " for the first time each turn" else ""
    if grouping == .oncePerBatch then
      s!"one or more {subjPhrase ctx s (plural := true)} become {tagS}{ftS}"
    else
      s!"{subjPhrase ctx s} becomes {tagS}{ftS}"
  | .damageDealt src rec combatOnly noncombatOnly duringYourTurn exactAmt? minAmt? eqTough singleTgt? firstTimeEachTurn =>
    let dmg :=
      if combatOnly then "combat damage"
      else if noncombatOnly then "noncombat damage"
      else "damage"
    let turnS := if duringYourTurn then " during your turn" else ""
    let ftS := if firstTimeEachTurn then " for the first time each turn" else ""
    let eqToughS := if eqTough then " equal to that creature's toughness" else ""
    if let some tgtP := singleTgt? then
      let s := subjPhrase ctx src
      let tgtS := toOracleStr tgtP { ctx with plural := false, capitalize := false }
      s!"{s} that targets only a single {tgtS} deals {dmg} to that {tgtS}{turnS}{ftS}"
    else if let (some n, .perSourceInBatch) := (exactAmt?, grouping) then
      let srcS :=
        if src == .controlledBy .you then "a source you control"
        else subjPhrase ctx src
      s!"{srcS} deals {dmg}, if at least one permanent or player was dealt exactly {n} of that damage"
    else
      let amtS :=
        match exactAmt?, minAmt? with
        | some n, _ => s!"exactly {n} {dmg}"
        | none, some n => s!"{n} or more {dmg}"
        | none, none => dmg
      match src, rec with
      | .anyObject, .object objFilter =>
        s!"{subjPhrase ctx objFilter.pred (zone := objFilter.zones)} is dealt {amtS}{turnS}{eqToughS}{ftS}"
      | .anyObject, .player pf =>
        if grouping == .oncePerBatch then
          let who := if pf == .opponent then "one or more of your opponents" else s!"one or more {playerClause ctx pf}"
          s!"{who} are dealt {amtS}{turnS}{ftS}"
        else s!"{playerClause ctx pf} is dealt {amtS}{turnS}{ftS}"
      | _, _ =>
        let batch := grouping == .oncePerBatch || grouping == .perPlayerInBatch
        let s :=
          if batch then s!"one or more {subjPhrase ctx src (plural := true)}"
          else if src == .sameAs .attachedHost then "equipped creature"
          else if src == .controlledBy .you then "a source you control"
          else if src == .controlledBy .opponent then "a source an opponent controls"
          else if src == .isKind .damageSource then "a source"
          else subjPhrase ctx src
        let v := if batch then "deal" else "deals"
        match rec with
        | .any =>
          if exactAmt?.isNone then s!"{s} {v} {amtS}{turnS}{eqToughS}{ftS}"
          else s!"{s} {v} {amtS} to a player or permanent{turnS}{eqToughS}{ftS}"
        | .player pf =>
          let recS :=
            if (grouping == BatchGrouping.oncePerBatch || grouping == BatchGrouping.perSourceInBatch) && pf == PlayerFilter.opponent then "your opponents"
            else if (grouping == BatchGrouping.oncePerBatch || grouping == BatchGrouping.perSourceInBatch) && pf == PlayerFilter.any then "one or more players"
            else playerClause ctx pf
          s!"{s} {v} {amtS} to {recS}{turnS}{ftS}"
        | .object f =>
          let recS := subjPhrase ctx f.pred (zone := f.zones)
          s!"{s} {v} {amtS} to {recS}{turnS}{eqToughS}{ftS}"
        | .playerOrObject pf f =>
          let objS0 := ToOracle.toOracle { ctx with capitalize := false } f
          let objS :=
            if objS0 == "permanent you control" then "a permanent you control"
            else if objS0 == "creature" then "a creature"
            else objS0
          s!"{s} {v} {amtS} to {playerClause ctx pf} or {objS}{turnS}{eqToughS}{ftS}"
        | .ownerOfSource =>
          s!"{s} {v} {amtS} to its owner{turnS}{ftS}"
  | .damagePrevented rec =>
    match rec with
    | .player pf => s!"damage that would be dealt to {playerClause ctx pf} is prevented"
    | .object f => s!"damage that would be dealt to {subjPhrase ctx f.pred (zone := f.zones)} is prevented"
    | .playerOrObject pf f =>
      s!"damage that would be dealt to {playerClause ctx pf} or {subjPhrase ctx f.pred (zone := f.zones)} is prevented"
    | .ownerOfSource => "damage that would be dealt to its owner is prevented"
    | .any => "damage is prevented"
  | .excessDamageDealt _ rec noncombatOnly =>
    let dmgW := if noncombatOnly then "excess noncombat damage" else "excess damage"
    let batch := grouping == .oncePerBatch
    match rec with
    | .object f =>
      if batch then s!"one or more {subjPhrase ctx f.pred (plural := true) (zone := f.zones)} are dealt {dmgW}"
      else s!"{subjPhrase ctx f.pred (zone := f.zones)} is dealt {dmgW}"
    | .player pf =>
      if batch then s!"one or more {playerClause ctx pf} are dealt {dmgW}"
      else s!"{playerClause ctx pf} is dealt {dmgW}"
    | _ => s!"a creature is dealt {dmgW}"
  | .gainLife who none => s!"{playerClause ctx who} {pluralVerb who "gains" "gain"} life"
  | .gainLife who (some sp) =>
    let spS := (ToOracle.toOracle { ctx with plural := false, capitalize := false } (ObjectFilter.mk .stack sp)).replace " on the stack" ""
    let spPhrase := if spS.endsWith " spell" then spS else s!"{spS} spell"
    let whoObj := if who == .you then "you" else playerClause ctx who
    s!"{indefinite spPhrase} {spPhrase} causes {whoObj} to gain life"
  | .loseLife who exactAmt? (some fromCtrl) duringTheirTurn firstTime =>
    let amtS := match exactAmt? with | some n => s!"exactly {n} life" | none => "life"
    let ctrlS := if fromCtrl == .you then "you control" else s!"{playerClause ctx fromCtrl} controls"
    let whoObj := if who == .you then "you" else playerClause ctx who
    let sfx :=
      if duringTheirTurn && firstTime then " for the first time during each of their turns"
      else if duringTheirTurn then " during their turn"
      else if firstTime then " for the first time each turn"
      else ""
    s!"a spell or ability {ctrlS} causes {whoObj} to lose {amtS}{sfx}"
  | .loseLife who (some n) none duringTheirTurn firstTime =>
    if grouping == .oncePerBatch && who == .opponent && !duringTheirTurn && !firstTime then
      s!"one or more opponents each lose exactly {n} life"
    else
      let sfx :=
        if duringTheirTurn && firstTime then " for the first time during each of their turns"
        else if duringTheirTurn then " during their turn"
        else if firstTime then " for the first time each turn"
        else ""
      s!"{playerClause ctx who} {pluralVerb who "loses" "lose"} exactly {n} life{sfx}"
  | .loseLife who none none duringTheirTurn firstTime =>
    let base :=
      if grouping == .oncePerBatch && who == .opponent then
        "one or more opponents lose life"
      else
        s!"{playerClause ctx who} {pluralVerb who "loses" "lose"} life"
    if duringTheirTurn && firstTime then s!"{base} for the first time during each of their turns"
    else if duringTheirTurn then s!"{base} during their turn"
    else if firstTime then s!"{base} for the first time each turn"
    else base
  | _ => ""

@[noinline] private def renderCastActivateClause (ctx : PrintCtx) (grouping : BatchGrouping := .perOccurrence) : TriggerPattern → String
  | .castSpell caster sp fromZ? manaSpent? prep nth? tgt? manaSym? duringTurnOf? hasX notFromZ? onlySingleTgt requireTargets notOwnedByCaster otherThanFirst =>
    let w := playerClause ctx caster
    let v := pluralVerb caster "casts" "cast"
    if sp == .sameAs .this then
      let selfFromS :=
        match fromZ?, notFromZ? with
        | some .hand, _ => if caster == PlayerFilter.you then " from your hand" else " from their hand"
        | some .graveyard, _ => " from a graveyard"
        | some .exile, _ => " from exile"
        | some .library, _ => " from a library"
        | some .command, _ => " from the command zone"
        | some _, _ => ""
        | none, some .hand =>
          if caster == PlayerFilter.you then " from anywhere other than your hand"
          else " from anywhere other than their hand"
        | none, some z => s!" from anywhere other than {z.englishName}"
        | none, none => ""
      s!"{w} {v} this spell{selfFromS}"
    else if sp == .sameAs .attachedHost || sp == .attachedTo .this false then s!"{w} {v} enchanted card"
    else if sp == .sameAs (.target 0) then s!"{w} {v} it"
    else if let .sameAs (.target i) := sp then s!"{w} {v} target {i + 1}"
    else
      let (sp, fromYourGy) : ObjectPred × Bool :=
        if fromZ? == some .graveyard then
          match sp with
          | .ownedBy { relation := .you, pred := .any } => (.anyObject, true)
          | .all ps =>
            if ps.contains (.ownedBy .you) then (ObjectPred.andAll (ps.filter (· != .ownedBy .you)), true)
            else (sp, false)
          | _ => (sp, false)
        else (sp, false)
      let spS :=
        if prep then "a prepare spell"
        else if sp == .anyObject then "a spell"
        else
          match sp with
          | .not (.hasType .creature) => "a noncreature spell"
          | .hasType .creature => "a creature spell"
          | .hasType .artifact => "an artifact spell"
          | .hasType .enchantment => "an enchantment spell"
          | .hasType .instant => "an instant spell"
          | .hasType .sorcery => "a sorcery spell"
          | .isKind .permanentCard => "a permanent spell"
          | .any #[.hasType .instant, .hasType .sorcery] => "an instant or sorcery spell"
          | .any #[.hasType .artifact, .hasType .creature] => "an artifact or creature spell"
          | .hasColor (.literal c) => s!"{indefinite c.englishName} {c.englishName} spell"
          | .hasSubtype (.literal s) => s!"{indefinite s.englishName} {s.englishName} spell"
          | .hasSubtype .chosenOnSource => "a spell of the chosen type"
          | .stat .manaValue .le (.const n) false => s!"a spell with mana value {n} or less"
          | .statParity .manaValue .chosenOnSource => "a spell with mana value of the chosen quality"
          | _ =>
            let (spClean, isPermSpell) :=
              match sp with
              | .all ps =>
                if ps.contains (ObjectPred.isKind .permanentCard) then
                  (ObjectPred.andAll (ps.filter (· != ObjectPred.isKind .permanentCard)), true)
                else (sp, false)
              | _ => (sp, false)
            let base := ToOracle.toOracle { ctx with capitalize := false } ({ zones := .stack, pred := spClean } : ObjectFilter)
            let base := (base.replace " on the stack" "").replace " permanent" ""
            let base :=
              if isPermSpell then
                let noSpell := if base.endsWith " spell" then (base.dropEnd 6).copy else base
                s!"{noSpell} permanent spell"
              else if base == "spell" || base.startsWith "spell " || base.endsWith " spell" then base
              else s!"{base} spell"
            s!"{indefinite base} {base}"
      let turnTail :=
        match duringTurnOf? with
        | some { relation := .opponent, pred := .any } => " during each opponent's turn"
        | some { relation := .you, pred := .any } => " during each of your turns"
        | some pf => s!" during {playerClause ctx pf}'s turn"
        | none => ""
      let spS :=
        match nth? with
        | some 1 =>
          let poss := if caster == PlayerFilter.you then "your" else "their"
          let stripped := if spS.startsWith "a " then (spS.drop 2).copy else if spS.startsWith "an " then (spS.drop 3).copy else spS
          if duringTurnOf?.isSome then s!"{poss} first {stripped}{turnTail}"
          else s!"{poss} first {stripped} each turn"
        | some 2 =>
          let poss := if caster == PlayerFilter.you then "your" else "their"
          let stripped := if spS.startsWith "a " then (spS.drop 2).copy else if spS.startsWith "an " then (spS.drop 3).copy else spS
          if duringTurnOf?.isSome then s!"{poss} second {stripped}{turnTail}"
          else s!"{poss} second {stripped} each turn"
        | some 3 =>
          let poss := if caster == PlayerFilter.you then "your" else "their"
          let stripped := if spS.startsWith "a " then (spS.drop 2).copy else if spS.startsWith "an " then (spS.drop 3).copy else spS
          if duringTurnOf?.isSome then s!"{poss} third {stripped}{turnTail}"
          else s!"{poss} third {stripped} each turn"
        | some n =>
          let poss := if caster == PlayerFilter.you then "your" else "their"
          let stripped := if spS.startsWith "a " then (spS.drop 2).copy else if spS.startsWith "an " then (spS.drop 3).copy else spS
          if duringTurnOf?.isSome then s!"{poss} {n}th {stripped}{turnTail}"
          else s!"{poss} {n}th {stripped} each turn"
        | none => s!"{spS}{turnTail}"
      let xS := if hasX then " with {X} in its mana cost" else ""
      let manaSymS :=
        match manaSym? with
        | some c => s!" with one or more {c.englishName} mana symbols in its mana cost"
        | none => ""
      let fromS :=
        match fromZ?, notFromZ? with
        | some .hand, _ => if caster == PlayerFilter.you then " from your hand" else " from their hand"
        | some .graveyard, _ => if fromYourGy then " from your graveyard" else " from a graveyard"
        | some .exile, _ => " from exile"
        | some .library, _ => " from a library"
        | some .command, _ => " from the command zone"
        | some _, _ => ""
        | none, some .hand =>
          if caster == PlayerFilter.you then " from anywhere other than your hand"
          else " from anywhere other than their hand"
        | none, some z => s!" from anywhere other than {z.englishName}"
        | none, none => ""
      let onlyS := if onlySingleTgt then "only " else ""
      let tgtS :=
        match tgt? with
        | none =>
          if onlySingleTgt then " with a single target"
          else if requireTargets then " with one or more targets"
          else ""
        | some (.object f) => s!" that targets {onlyS}{subjPhrase ctx f.pred (zone := f.zones)}"
        | some (.player pf) => s!" that targets {onlyS}{playerClause ctx pf}"
        | some (.playerOrObject pf f) =>
          s!" that targets {onlyS}{playerClause ctx pf} or {subjPhrase ctx f.pred (zone := f.zones)}"
        | some .ownerOfSource => s!" that targets {onlyS}its owner"
        | some .any => if onlySingleTgt then " that has a single target" else " that has a target"
      let manaS :=
        match manaSpent? with
        | some .fromTreasure => ", if mana from a Treasure was spent to cast it"
        | some .fromSnow => ", if {S} was spent to cast it"
        | some .fromSource => ", if mana produced by this permanent was spent to cast it"
        | some (.ofColor c) => s!", if {c.englishName} mana was spent to cast it"
        | some .byAnotherPlayer => ", if another player spent mana to cast it"
        | some (.manaTypes ts) =>
          s!", if {manaSymbolsText ts} was spent to cast it"
        | _ => ""
      let notOwnedS :=
        if notOwnedByCaster then
          if caster == PlayerFilter.you then " you don't own" else " they don't own"
        else ""
      let otherThanFirstS :=
        if otherThanFirst then
          if caster == PlayerFilter.you then " other than your first spell that turn"
          else " other than their first spell that turn"
        else ""
      s!"{w} {v} {spS}{notOwnedS}{xS}{manaSymS}{fromS}{tgtS}{otherThanFirstS}{manaS}"
  | .copySpell copier sp =>
    let w := playerClause ctx copier
    let v := pluralVerb copier "copies" "copy"
    let spS :=
      match sp with
      | .anyObject => "a spell"
      | .hasType .instant => "an instant spell"
      | .hasType .sorcery => "a sorcery spell"
      | .any #[.hasType .instant, .hasType .sorcery] => "an instant or sorcery spell"
      | _ =>
        let base := ToOracle.toOracle { ctx with capitalize := false } ({ zones := .stack, pred := sp } : ObjectFilter)
        let base := (base.replace " on the stack" "").replace " permanent" ""
        let base := if base.endsWith " spell" then base else s!"{base} spell"
        s!"{indefinite base} {base}"
    s!"{w} {v} {spS}"
  | .playLand who land fromZ? notFromZ? =>
    let w := playerClause ctx who
    let v := pluralVerb who "plays" "play"
    let landS :=
      if land == .hasType .land || land == .anyObject then "a land"
      else subjPhrase ctx land
    let fromS :=
      match fromZ?, notFromZ? with
      | some .exile, _ => " from exile"
      | some .graveyard, _ => " from a graveyard"
      | some .hand, _ => if who == PlayerFilter.you then " from your hand" else " from their hand"
      | some .library, _ => " from a library"
      | some z, _ => s!" from {z.englishName}"
      | none, some .hand =>
        if who == PlayerFilter.you then " from anywhere other than your hand"
        else " from anywhere other than their hand"
      | none, some z => s!" from anywhere other than {z.englishName}"
      | none, none => ""
    s!"{w} {v} {landS}{fromS}"
  | .activateAbility act src kind hasX permOnly fromZone? targets? onlySingleTgt sacPerm =>
    let w := playerClause ctx act
    let v := pluralVerb act "activates" "activate"
    let xS := if hasX then " with {X} in its activation cost" else ""
    let sacS := if sacPerm then ", if one or more permanents were sacrificed to activate it" else ""
    let permS := if permOnly then " of a permanent" else ""
    let onlyS := if onlySingleTgt then "only " else ""
    let tgtS :=
      match targets? with
      | none => if onlySingleTgt then " with a single target" else ""
      | some (.object f) => s!" that targets {onlyS}{subjPhrase ctx f.pred (zone := f.zones)}"
      | some (.player pf) => s!" that targets {onlyS}{playerClause ctx pf}"
      | some (.playerOrObject pf f) =>
        s!" that targets {onlyS}{subjPhrase ctx f.pred (zone := f.zones)} or {playerClause ctx pf}"
      | some .ownerOfSource => s!" that targets {onlyS}its owner"
      | some .any => if onlySingleTgt then " that has a single target" else " that has a target"
    let (srcClean, inYourGy) : ObjectPred × Bool :=
      if fromZone? == some .graveyard then
        match src with
        | .ownedBy { relation := .you, pred := .any } => (.isKind .card, true)
        | .all ps =>
          if ps.contains (.ownedBy .you) then (ObjectPred.andAll (ps.filter (· != .ownedBy .you)), true)
          else (src, false)
        | _ => (src, false)
      else (src, false)
    let zoneS := match fromZone? with
      | some .graveyard => if inYourGy then " in your graveyard" else " in a graveyard"
      | some .exile => " in exile"
      | some .hand => " in your hand"
      | some z => s!" in {z.englishName}"
      | none => ""
    let rawSrcS := subjPhrase ctx srcClean
    let srcOfS :=
      if !permOnly && fromZone?.isNone && rawSrcS.startsWith "a permanent " then
        s!"a source {(rawSrcS.drop "a permanent ".length).copy}"
      else
        s!"{rawSrcS}{zoneS}"
    match kind with
    | .loyalty minRem =>
      if minRem == 0 then
        if src == .anyObject && fromZone?.isNone then s!"{w} {v} a loyalty ability{xS}"
        else s!"{w} {v} a loyalty ability{xS} of {srcOfS}"
      else s!"{w} {v} a loyalty ability{xS}, if you removed {minRem} or more loyalty counters to activate it"
    | .manaAbility =>
      if act == .any && src == .sameAs .this && fromZone?.isNone && !hasX && !permOnly then
        s!"a mana ability of {ctx.selfRef} resolves"
      else if src == .anyObject && fromZone?.isNone then s!"{w} {v} a mana ability{permS}{xS}"
      else s!"{w} {v} a mana ability{xS} of {srcOfS}"
    | .tappedForMana (some mt) _ _ =>
      let tapVerb := pluralVerb act "taps" "tap"
      let subj := if src == .anyObject then "a permanent" else subjPhrase ctx src
      s!"{w} {tapVerb} {subj} for \{{mt.letter}}"
    | .tappedForMana none true false =>
      let subj := if src == .anyObject then "a permanent" else subjPhrase ctx src
      s!"{subj}'s ability causes {w} to add one or more mana of the chosen color"
    | .tappedForMana none true true =>
      let subj := if src == .anyObject then "a permanent" else subjPhrase ctx src
      if act == .any then
        s!"{subj} is tapped for mana of the chosen color"
      else
        let tapVerb := pluralVerb act "taps" "tap"
        s!"{w} {tapVerb} {subj} for mana of the chosen color"
    | .tappedForMana none false _ =>
      if act == .any && src == .all #[.hasType .land, .sameAs .attachedHost] then
        "fortified land is tapped for mana"
      else
        let tapVerb := pluralVerb act "taps" "tap"
        let subj := if src == .anyObject then "a permanent" else subjPhrase ctx src
        s!"{w} {tapVerb} {subj} for mana"
    | .powerUp =>
      if src == .anyObject && fromZone?.isNone then s!"{w} {v} a power-up ability{permS}{xS}"
      else s!"{w} {v} a power-up ability{xS} of {srcOfS}"
    | .exhaust =>
      if src == .anyObject && fromZone?.isNone then s!"{w} {v} an exhaust ability{permS}{xS}"
      else s!"{w} {v} an exhaust ability{xS} of {srcOfS}"
    | .exhaustNonMana =>
      if src == .anyObject && fromZone?.isNone then s!"{w} {v} an exhaust ability{permS}{xS} that isn't a mana ability"
      else s!"{w} {v} an exhaust ability{xS} of {srcOfS} that isn't a mana ability"
    | .nonMana =>
      let onBfS := if permOnly && src != .anyObject && fromZone?.isNone then " on the battlefield" else ""
      if src == .anyObject && fromZone?.isNone then s!"{w} {v} an ability{permS}{xS} that isn't a mana ability{sacS}"
      else if sacPerm then s!"{w} {v} an ability{xS} of {srcOfS}{onBfS} that isn't a mana ability{sacS}"
      else s!"{w} {v} an ability{xS} of {srcOfS}{onBfS}, if it isn't a mana ability"
    | .any =>
      if src == .anyObject && fromZone?.isNone then s!"{w} {v} an ability{permS}{xS}{tgtS}{sacS}"
      else s!"{w} {v} an ability{xS} of {srcOfS}{tgtS}{sacS}"
  | .becomesTarget subj byCtrl srcKind firstTime onlyTarget =>
    let what :=
      match srcKind with
      | .spellOrAbility => "a spell or ability"
      | .spell => "a spell"
      | .ability => "an ability"
      | .activatedAbility => "an activated ability"
      | .backupAbility => "a backup ability"
    let ctrlS :=
      if byCtrl == .you then " you control"
      else if byCtrl == .opponent then " an opponent controls"
      else ""
    let onlyS := if onlyTarget then " that targets only it" else ""
    let firstS := if firstTime then " for the first time each turn" else ""
    match subj with
    | .playerOrPermanent => s!"a player or permanent becomes the target of {what}{ctrlS}{onlyS}{firstS}"
    | .object p =>
      if grouping == .oncePerBatch then
        s!"one or more {subjPhrase ctx p (plural := true)} become the target of {what}{ctrlS}{onlyS}{firstS}"
      else
        s!"{subjPhrase ctx p} becomes the target of {what}{ctrlS}{onlyS}{firstS}"
  | .spellCountered sp none =>
    if sp == .anyObject then "a spell is countered"
    else if sp == .sameAs .this then "this spell is countered"
    else s!"{subjPhrase ctx sp (zone := .stack)} is countered"
  | .spellCountered sp (some byCtrl) =>
    let ctrlS := if byCtrl == .you then "you control" else s!"{playerClause ctx byCtrl} controls"
    let spS :=
      if sp == .anyObject then "a spell"
      else if sp == .sameAs .this then "this spell"
      else subjPhrase ctx sp (zone := .stack)
    s!"a spell or ability {ctrlS} counters {spS}"
  | _ => ""

@[noinline] private def renderStepAndPlayerClause (ctx : PrintCtx) : TriggerPattern → String
  | .playerAction who act duringYourTurn firstTimeEachTurn =>
    let w := playerClause ctx who
    let dytS := if duringYourTurn then " during your turn" else ""
    let ftS := if firstTimeEachTurn then " for the first time each turn" else ""
    let base := match act with
      | .scry => s!"{w} {pluralVerb who "scries" "scry"}"
      | .scryToBottom =>
        let poss := if who == PlayerFilter.you then "your" else "their"
        s!"{w} {pluralVerb who "chooses" "choose"} to put one or more cards on the bottom of {poss} library while scrying"
      | .surveil => s!"{w} {pluralVerb who "surveils" "surveil"}"
      | .proliferate => s!"{w} {pluralVerb who "proliferates" "proliferate"}"
      | .timeTravel => s!"{w} {pluralVerb who "time travels" "time travel"}"
      | .ringTempts => "the Ring tempts you"
      | .chooseRingBearer => s!"{w} {pluralVerb who "chooses" "choose"} a creature as your Ring-bearer"
      | .manaAdded => s!"{w} {pluralVerb who "adds" "add"} mana"
      | .losesGame => s!"{w} {pluralVerb who "loses" "lose"} the game"
      | .faceDilemma => s!"{w} {pluralVerb who "faces" "face"} a dilemma"
      | .randomAction =>
        s!"{w} {pluralVerb who "discards" "discard"} one or more cards at random, select one or more targets at random, choose one or more modes at random, flip one or more coins, or roll one or more dice"
      | .searchOwnLibrary =>
        let poss := if who == PlayerFilter.you then "your" else "their"
        s!"{w} {pluralVerb who "searches" "search"} {poss} library"
      | .commitCrime =>
        s!"{w} {pluralVerb who "commits" "commit"} a crime"
      | .becomesMonarch =>
        s!"{w} {pluralVerb who "becomes" "become"} the monarch"
      | .winCoinFlip =>
        s!"{w} {pluralVerb who "wins" "win"} a coin flip"
      | .manifestDread =>
        s!"{w} {pluralVerb who "manifests" "manifest"} dread"
      | .expend n =>
        s!"{w} {pluralVerb who "expends" "expend"} {n}"
      | .forage =>
        s!"{w} {pluralVerb who "forages" "forage"}"
      | .giveGift =>
        s!"{w} {pluralVerb who "gives" "give"} a gift"
      | .collectEvidence =>
        s!"{w} {pluralVerb who "collects" "collect"} evidence"
      | .investigate =>
        s!"{w} {pluralVerb who "investigates" "investigate"}"
      | .winClash =>
        s!"{w} {pluralVerb who "wins" "win"} a clash"
      | .discover =>
        s!"{w} {pluralVerb who "discovers" "discover"}"
      | .finishVoting =>
        "players finish voting"
    s!"{base}{dytS}{ftS}"
  | .stepBegins step who firstOnly firstOfGame =>
    if firstOfGame then
      s!"the beginning of the first {step.englishName} of the game"
    else
    let firstPfx := if firstOnly then "first " else ""
    let eachTurnSfx := if firstOnly then " each turn" else ""
    match step, who with
    | .upkeep, .player pf =>
      if pf == .you then s!"the beginning of your {firstPfx}upkeep{eachTurnSfx}"
      else if pf == .opponent then s!"the beginning of each opponent's {firstPfx}upkeep{eachTurnSfx}"
      else if pf == { relation := .anyPlayer, pred := .isChosenPlayer } then
        s!"the beginning of the chosen player's {firstPfx}upkeep{eachTurnSfx}"
      else s!"the beginning of each {firstPfx}upkeep{eachTurnSfx}"
    | .upkeep, .enchantedPlayer =>
      s!"the beginning of enchanted player's {firstPfx}upkeep{eachTurnSfx}"
    | .upkeep, .controllerOf .attachedHost =>
      s!"the beginning of the {firstPfx}upkeep of enchanted creature's controller{eachTurnSfx}"
    | .upkeep, .controllerOf _ => s!"the beginning of that player's {firstPfx}upkeep{eachTurnSfx}"
    | .draw, .player pf =>
      if pf == .you then "the beginning of your draw step"
      else if pf == .opponent then "the beginning of each opponent's draw step"
      else "the beginning of each draw step"
    | .draw, .enchantedPlayer => "the beginning of enchanted player's draw step"
    | .precombatMain, .player pf =>
      if pf == .you then "the beginning of your first main phase"
      else "the beginning of each first main phase"
    | .postcombatMain, .player pf =>
      if pf == .you then "the beginning of your second main phase"
      else "the beginning of each second main phase"
    | .beginningOfCombat, .player pf =>
      if pf == .you then "the beginning of combat on your turn"
      else if pf == .opponent then "the beginning of combat on each opponent's turn"
      else "the beginning of each combat"
    | .end, .player pf =>
      if pf == .you then "the beginning of your end step"
      else if pf == .opponent then "the beginning of each opponent's end step"
      else if pf == { relation := .anyPlayer, pred := .isMonarch } then
        "the beginning of the monarch's end step"
      else if (match pf.pred with | .matchesExpr (.stepPlayers _) => true | _ => false) then
        "the beginning of that player's end step"
      else "the beginning of each end step"
    | .endOfCombat, .player pf =>
      if pf == .you then "the beginning of your end of combat step"
      else if pf == .opponent then "the beginning of each opponent's end of combat step"
      else "the beginning of each end of combat step"
    | .end, .enchantedPlayer => "the beginning of enchanted player's end step"
    | st, .enchantedPlayer => s!"the beginning of enchanted player's {firstPfx}{st.englishName}{eachTurnSfx}"
    | st, _ => s!"the beginning of {firstPfx}{st.englishName}{eachTurnSfx}"
  | .stackObjectResolves _ => "the final chapter ability of a Saga you control resolves"
  | .abilityTriggers s causeAttacking =>
    if causeAttacking then
      if s == .anyObject then "a creature attacking causes a triggered ability to trigger"
      else s!"a creature attacking causes a triggered ability of {subjPhrase ctx s} to trigger"
    else
      if s == .anyObject then "an ability triggers"
      else s!"an ability of {subjPhrase ctx s} triggers"
  | .bend who kinds =>
    let verbs := kinds.toList.map fun k =>
      if who == .you then k.oracleName else s!"{k.oracleName}s"
    s!"{playerClause ctx who} {orJoin verbs}"
  | .stateCondition cond =>
    ToOracle.toOracle { ctx with capitalize := false } cond
  | .saddlesOrCrews crew _ duringYourMainPhase =>
    let s := subjPhrase ctx crew
    let mainS := if duringYourMainPhase then " during your main phase" else ""
    s!"{s} saddles a Mount or crews a Vehicle{mainS}"
  | .exploits exploiter sacrificed =>
    let s := subjPhrase ctx exploiter
    let sacS := ToOracle.toOracle { ctx with plural := false, capitalize := false } sacrificed
    s!"{s} exploits {indefinite sacS} {sacS}"
  | .attacksInBand ctrl minC =>
    let nW := if minC == 2 then "two" else toString minC
    let ctrlS := if ctrl == .you then "you control" else s!"{playerClause ctx ctrl} controls"
    s!"{nW} or more creatures {ctrlS} attack in a band"
  | .paysTax payer srcCtrl =>
    let pS := playerClause ctx payer
    let v := pluralVerb payer "pays" "pay"
    let cS := if srcCtrl == .you then "you control" else s!"{playerClause ctx srcCtrl} controls"
    s!"{pS} {v} a tax from a spell or permanent {cS}"
  | .playLandOrCastSpell who pred =>
    let w := playerClause ctx who
    let pv := pluralVerb who "plays" "play"
    let cv := pluralVerb who "casts" "cast"
    if pred == .anyObject then
      s!"{w} {pv} a land or {cv} a spell"
    else
      match pred with
      | .cardTypeCount .ge n => s!"{w} {pv} a card with {englishNumber n} or more card types"
      | .isKind .exiledWithSource => s!"{w} {pv} a land or {cv} a spell from among cards exiled with {ctx.selfRef}"
      | _ =>
        let cS := subjPhrase ctx (ObjectPred.andAll #[.isKind .card, pred]) (zone := .allZones)
        s!"{w} {pv} {cS}"
  | .gainCardAdvantage who =>
    let w := playerClause ctx who
    let v := pluralVerb who "gains" "gain"
    s!"{w} {v} card advantage from a spell"
  | .enchantedZoneCardMove =>
    "one or more cards enter or leave enchanted zone"
  | .unlockThisDoor =>
    "you unlock this door"
  | .fullyUnlockRoom who =>
    s!"{playerClause ctx who} {pluralVerb who "fully unlocks" "fully unlock"} a Room"
  | .setSchemeInMotion true _ =>
    "you set this scheme in motion"
  | .setSchemeInMotion false true =>
    "you set a non-ongoing scheme in motion"
  | .setSchemeInMotion false false =>
    "you set a scheme in motion"
  | .hauntedCreatureDies =>
    "the creature it haunts dies"
  | .entersViaEscapeReplacement =>
    "it enters this way"
  | .getPlayerCounters who kind =>
    let w := playerClause ctx who
    let v := pluralVerb who "gets" "get"
    let kS := if kind == .energy then "{E}" else s!"{kind.oracleName} counters"
    s!"{w} {v} one or more {kS}"
  | .rollDie who minRes =>
    let w := playerClause ctx who
    let v := pluralVerb who "rolls" "roll"
    if minRes <= 1 then s!"{w} {v} a die"
    else s!"{w} {v} a {minRes} or higher"
  | .planeswalkToThis => s!"you planeswalk to {ctx.selfRef}"
  | .planeswalkAwayFromThis => s!"you planeswalk away from {ctx.selfRef}"
  | .planeswalk => "a player planeswalks"
  | .chaosEnsues => "chaos ensues"
  | .encounterThis => s!"you encounter {ctx.selfRef}"
  | .rollPlanarDie who blankOnly =>
    let w := playerClause ctx who
    let v := pluralVerb who "rolls" "roll"
    if blankOnly then s!"{w} {v} a blank on the planar die"
    else s!"{w} {v} the planar die"
  | _ => ""

/-- Render the trigger clause after the leading `When` / `Whenever` / `At` word,
incorporating `BatchGrouping` and `TriggerLimit` where they belong in the clause
(e.g. `"one or more"`, `"their second card"`, `"the Nth plan counter"`). -/
def renderClause (ctx : PrintCtx) (grouping : BatchGrouping := .perOccurrence)
    (limit : TriggerLimit := .unlimited) : TriggerPattern → String
  | pat@(.zoneChange ..) | pat@(.createTokens ..) | pat@(.sacrifice ..)
  | pat@(.drawCard ..) | pat@(.discard ..) | pat@(.becomesTapped ..)
  | pat@(.becomesUntapped ..) | pat@(.phasesOut ..) | pat@(.phasesIn ..) | pat@(.becomesUnattached ..)
  | pat@(.becomesAttached ..) | pat@(.becomesPlotted ..)
  | pat@(.controlLost ..) | pat@(.putCounters ..) | pat@(.lastCounterRemoved ..)
  | pat@(.counterRemoved ..) | pat@(.championed ..) | pat@(.exiledWhileActivating ..) =>
    renderZoneAndCardClause ctx grouping limit pat
  | .gainLife who none =>
    let base := s!"{playerClause ctx who} {pluralVerb who "gains" "gain"} life"
    if limit == .nthEachTurn 1 then s!"{base} for the first time each turn" else base
  | pat@(.gainLife _ (some _)) =>
    renderCombatDamageLifeClause ctx grouping pat
  | .loseLife who none none false false =>
    let base :=
      if grouping == .oncePerBatch && who == .opponent then "one or more opponents lose life"
      else s!"{playerClause ctx who} {pluralVerb who "loses" "lose"} life"
    if limit == .nthEachTurn 1 then s!"{base} for the first time each turn" else base
  | pat@(.attacks ..) | pat@(.attacksWithGreaterPower ..) | pat@(.attackersUnblocked ..) | pat@(.blocks ..) | pat@(.blocksCreature ..) | pat@(.becomesBlocked ..) | pat@(.becomesBlockedBy ..)
  | pat@(.exerts ..) | pat@(.transformsInto ..) | pat@(.turnedFaceUp ..) | pat@(.connives ..) | pat@(.explores ..) | pat@(.evolves ..) | pat@(.trains ..) | pat@(.mentors ..) | pat@(.mutates ..) | pat@(.becomesDesignation ..) | pat@(.damageDealt ..) | pat@(.excessDamageDealt ..) | pat@(.damagePrevented ..) | pat@(.loseLife ..) =>
    renderCombatDamageLifeClause ctx grouping pat
  | pat@(.castSpell ..) | pat@(.copySpell ..) | pat@(.playLand ..)
  | pat@(.activateAbility ..) | pat@(.becomesTarget ..)
  | pat@(.spellCountered ..) =>
    renderCastActivateClause ctx grouping pat
  | pat@(.playerAction ..) | pat@(.stepBegins ..) | pat@(.stackObjectResolves ..)
  | pat@(.abilityTriggers ..) | pat@(.bend ..) | pat@(.stateCondition ..)
  | pat@(.saddlesOrCrews ..) | pat@(.exploits ..)
  | pat@(.attacksInBand ..) | pat@(.paysTax ..) | pat@(.playLandOrCastSpell ..)
  | pat@(.gainCardAdvantage ..) | pat@(.enchantedZoneCardMove)
  | pat@(.unlockThisDoor) | pat@(.fullyUnlockRoom ..) | pat@(.setSchemeInMotion ..)
  | pat@(.hauntedCreatureDies) | pat@(.entersViaEscapeReplacement)
  | pat@(.getPlayerCounters ..) | pat@(.rollDie ..)
  | pat@(.planeswalkToThis) | pat@(.planeswalkAwayFromThis) | pat@(.planeswalk) | pat@(.chaosEnsues)
  | pat@(.encounterThis) | pat@(.rollPlanarDie ..) =>
    renderStepAndPlayerClause ctx pat
  | .whenCond inner (.castPred (.teamworkPaid .triggerSubject)) =>
    s!"{inner.renderClause ctx grouping limit} using teamwork"
  | .whenCond (.gainLife who none) .isYourTurn =>
    let base := s!"{playerClause ctx who} {pluralVerb who "gains" "gain"} life"
    if limit == .nthEachTurn 1 then s!"{base} for the first time during each of your turns"
    else s!"{base} during your turn"
  | .whenCond (.getPlayerCounters who kind) .isYourTurn =>
    s!"{(TriggerPattern.getPlayerCounters who kind).renderClause ctx grouping limit} during your turn"
  | .whenCond (.drawCard who) (.playerPred .activePlayer (.isOpponentOf .you)) =>
    s!"{playerClause ctx who} {pluralVerb who "draws" "draw"} a card during an opponent's turn"
  | .whenCond inner cond =>
    s!"{inner.renderClause ctx grouping limit} while {ToOracle.toOracle { ctx with capitalize := false } cond}"
  | .or a b =>
    match a, b with
    | .planeswalkToThis, .stepBegins .upkeep (.player { relation := .you, pred := .any }) false false =>
      s!"you planeswalk to {ctx.selfRef} and at the beginning of your upkeep"
    | .planeswalkToThis, .stepBegins .upkeep _ false true =>
      s!"you planeswalk to {ctx.selfRef} and at the beginning of the first upkeep of the game"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .attacks (.sameAs .this) .any false 1 none false none false none =>
      s!"{ctx.selfRef} enters or attacks"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .hauntedCreatureDies =>
      s!"{ctx.selfRef} enters or the creature it haunts dies"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .attacks (.all #[.sameAs .this, .hasDesignation .saddled]) .any false 1 none false none false none =>
      s!"{ctx.selfRef} enters and whenever it attacks while saddled"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .transformsInto (.sameAs .this) (some fn) none =>
      s!"{ctx.selfRef} enters or transforms into {fn}"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .transformsInto (.sameAs .this) none (some p) =>
      let pS := ToOracle.toOracle { ctx with plural := false, capitalize := false } p
      s!"{ctx.selfRef} enters or transforms into {indefinite pS} {pS}"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .turnedFaceUp (.sameAs .this) none =>
      s!"{ctx.selfRef} enters or is turned face up"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .becomesTapped (.sameAs .this) false false none none =>
      s!"{ctx.selfRef} enters or becomes tapped"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .becomesDesignation (.sameAs .this) .monstrous =>
      s!"{ctx.selfRef} enters or becomes monstrous"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .zoneChange (.sameAs .this) (.inZones { zones := #[.battlefield], .. }) (.inZones { zones := #[.graveyard], .. }) none none none none =>
      s!"{ctx.selfRef} enters or dies"
    | .zoneChange (.all #[.hasType .enchantment, .controlledBy { relation := .you, pred := .any }]) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .fullyUnlockRoom { relation := .you, pred := .any } =>
      if grouping == .oncePerBatch then
        "one or more enchantments you control enter and whenever you fully unlock a Room"
      else
        "an enchantment you control enters and whenever you fully unlock a Room"
    | .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none none none,
      .playLandOrCastSpell who pred =>
      s!"{ctx.selfRef} enters and whenever {(TriggerPattern.playLandOrCastSpell who pred).renderClause ctx grouping limit}"
    | .attacks (.sameAs .this) .any false 1 none false none false none,
      .becomesTarget (.object (.sameAs .this)) .opponent .spell false false =>
      s!"{ctx.selfRef} attacks or becomes the target of a spell an opponent controls"
    | .or (.attacks (.sameAs .this) .any false 1 none false none false none) (.blocks (.sameAs .this)),
      .becomesTarget (.object (.sameAs .this)) .any .spell false false =>
      s!"{ctx.selfRef} attacks, blocks, or becomes the target of a spell"
    | .attacks (.sameAs .attachedHost) .any false 1 none false none false none,
      .blocks (.sameAs .attachedHost) =>
      "enchanted creature attacks or blocks"
    | .playerAction who .scry false false, .playerAction _ .surveil false false =>
      s!"{playerClause ctx who} scry or surveil"
    | .castSpell who (.sameAs .this) none none false none none none none false none false false false,
      .discard who' (.sameAs .this) true =>
      if who == who' then
        s!"{playerClause ctx who} {pluralVerb who "casts or cycles" "cast or cycle"} {ctx.selfRef}"
      else
        s!"{renderCastActivateClause ctx grouping a} or {renderStepAndPlayerClause ctx b}"
    | a@(.castSpell who sp none none false none none none none false none false false false),
      b@(.copySpell who' sp') =>
      if who == who' && sp == sp' then
        let spS :=
          match sp with
          | .any #[.hasType .instant, .hasType .sorcery] => "an instant or sorcery spell"
          | .hasType .instant => "an instant spell"
          | .hasType .sorcery => "a sorcery spell"
          | _ => "a spell"
        s!"{playerClause ctx who} {pluralVerb who "casts or copies" "cast or copy"} {spS}"
      else
        s!"{renderCastActivateClause ctx grouping a} or {renderCastActivateClause ctx grouping b}"
    | a@(.castSpell who (.all #[]) (some z) none false none none none none false none false false false),
      b@(.zoneChange (.hasType .land) (.inZones { zones := #[z'], owner := .any })
        (.inZones { zones := #[.battlefield], owner := .any }) (some .playLand) (some who') none none) =>
      if z == z' && who == who' then
        let w := playerClause ctx who
        let v := pluralVerb who "plays" "play"
        let fromS := match z with
          | .exile => "from exile"
          | .graveyard => "from a graveyard"
          | .hand => "from your hand"
          | .library => "from a library"
          | _ => s!"from {z.englishName}"
        s!"{w} {v} a card {fromS}"
      else
        s!"{renderCastActivateClause ctx grouping a} or {renderZoneAndCardClause ctx grouping limit b}"
    | a@(.playLand who (.hasType .land) (some z) none),
      b@(.castSpell who' (.all #[]) (some z') none false none none none none false none false false false) =>
      if z == z' && who == who' then
        let w := playerClause ctx who
        let playV := pluralVerb who "plays" "play"
        let castV := pluralVerb who "casts" "cast"
        let fromS := match z with
          | .exile => "from exile"
          | .graveyard => "from a graveyard"
          | .hand => "from your hand"
          | .library => "from a library"
          | _ => s!"from {z.englishName}"
        s!"{w} {playV} a land {fromS} or {castV} a spell {fromS}"
      else
        s!"{renderCastActivateClause ctx grouping a} or {renderCastActivateClause ctx grouping b}"
    | a@(.playLand who (.hasType .land) none (some z)),
      b@(.castSpell who' (.all #[]) none none false none none none none false (some z') false false false) =>
      if z == z' && who == who' then
        let w := playerClause ctx who
        let playV := pluralVerb who "plays" "play"
        let castV := pluralVerb who "casts" "cast"
        let fromS := match z with
          | .hand => if who == PlayerFilter.you then "from anywhere other than your hand" else "from anywhere other than their hand"
          | _ => s!"from anywhere other than {z.englishName}"
        s!"{w} {playV} a land or {castV} a spell {fromS}"
      else
        s!"{renderCastActivateClause ctx grouping a} or {renderCastActivateClause ctx grouping b}"
    | a@(.drawCard who false (some 1)), b@(.drawCard who' false (some 2)) =>
      if who == who' then
        let w := playerClause ctx who
        let v := pluralVerb who "draws" "draw"
        let poss := if who == .you then "your" else "their"
        s!"{w} {v} {poss} first or second card each turn"
      else
        s!"{renderZoneAndCardClause ctx grouping limit a} or {renderZoneAndCardClause ctx grouping limit b}"
    | a@(.damageDealt ..), b@(.loseLife ..) =>
      s!"{renderCombatDamageLifeClause ctx grouping a} and whenever {renderCombatDamageLifeClause ctx grouping b}"
    | a@(.attacks pred .any false 1 none false none false none),
      b@(.zoneChange (.all ps) (.notIn .battlefield) (.inZones { zones := #[.battlefield], owner := .any }) none none none none) =>
      if ps == #[pred, .combatRole .attacking] ||
          (match pred with
           | .all p0 => ps == p0.push (.combatRole .attacking)
           | _ => false) then
        let subj :=
          if grouping == .oncePerBatch then s!"one or more {subjPhrase ctx pred (plural := true)}"
          else subjPhrase ctx pred (plural := false)
        s!"{subj} {if grouping == .oncePerBatch then "attack or enter attacking" else "attacks or enters attacking"}"
      else
        s!"{renderCombatDamageLifeClause ctx grouping a} or {renderZoneAndCardClause ctx grouping limit b}"
    | .stepBegins .precombatMain (.player { relation := .you, pred := .any }) false,
      .stepBegins .postcombatMain (.player { relation := .you, pred := .any }) false =>
      "the beginning of each of your main phases"
    | .or p1 p2, p3 =>
      let renderDisj (p : TriggerPattern) (s : String) : String :=
        match p with
        | .drawCard who false (some 2) =>
          let w := playerClause ctx who
          let v := pluralVerb who "draws" "draw"
          let poss := if who == .you then "your" else "their"
          s!"{w} {v} {poss} second card each turn"
        | _ => s
      let s1 := renderDisj p1 (p1.renderClause ctx grouping limit)
      let s2 := renderDisj p2 (p2.renderClause ctx grouping limit)
      let s3 := renderDisj p3 (p3.renderClause ctx grouping limit)
      let prefixes : List String := ["an opponent ", "a player ", "you "]
      match prefixes.find? (fun pfx => s1.startsWith pfx && s2.startsWith pfx && s3.startsWith pfx) with
      | some pfx =>
        s!"{s1}, {(s2.drop pfx.length).copy}, or {(s3.drop pfx.length).copy}"
      | none =>
        let isStepB := match p3 with | .stepBegins _ _ _ => true | _ => false
        if isStepB then
          s!"{s1} or {s2} and at {s3}"
        else
          s!"{s1} or {s2} or {s3}"
    | a', b' =>
      let isStepB := match b' with | .stepBegins _ _ _ => true | _ => false
      if isStepB then
        s!"{a'.renderClause ctx grouping limit} and at {b'.renderClause ctx grouping limit}"
      else
        s!"{a'.renderClause ctx grouping limit} or {b'.renderClause ctx grouping limit}"

instance : ToOracle TriggerPattern where
  toOracle ctx p :=
    let w := ToOracle.toOracle ctx p.defaultWord
    s!"{w} {p.renderClause { ctx with capitalize := false }}"

end TriggerPattern


end Mtg.Engine
