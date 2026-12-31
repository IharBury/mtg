import Mtg.Engine.Card.CardDefPrint
import Mtg.Engine.Game

/-!
# Text rendering of a game for the console demo.
-/

namespace Mtg.Demo.Render

open Mtg.Engine
open Mtg.Engine.Game

/-- Owner and controller of an object (CR 108.3, 110.2). Permanents always
have both. `group = none` prints both so an ungrouped line is unambiguous.
When the listing is grouped under a controller (`some gp`), omit owner and
controller unless they differ from that heading (`gp = none` is the
no-controller group). -/
def controlClause (g : Game) (o : GameObject) (group : Option (Option PlayerId) := none) :
    String :=
  let ctrl := g.controllerOf o
  let showOwner :=
    match group with
    | none => true
    | some gp => gp != some o.owner
  let showController :=
    match group with
    | none => true
    | some gp => ctrl != gp
  let owned := s!"owned by {g.playerName o.owner}"
  let controlled :=
    match ctrl with
    | some p => s!"controlled by {g.playerName p}"
    | none => "no controller"
  let parts : List String :=
    (if showOwner then [owned] else []) ++
    (if showController then [controlled] else [])
  match parts with
  | [] => ""
  | ps => s!" ({String.intercalate ", " ps})"

/-- Identity of an object for cross-references (blocker, Aura host, ability source).
A token's name includes `(token)`. -/
def objectRef (g : Game) (id : ObjectId) : String :=
  match g.findObject? id with
  | some o => s!"{o.id} {g.nameWithToken o}"
  | none => toString id

/-- Source of an activated or triggered ability on the stack (CR 113.7). -/
def sourceClause (g : Game) (o : GameObject) : String :=
  match o.sourceId with
  | none => ""
  | some sid => s!" *source {objectRef g sid}*"

/-- Identity of a target for stack listings (CR 115). Players print by
seat name; objects use `objectRef`. -/
def targetRef (g : Game) : Target → String
  | .player pid => g.playerName pid
  | .permanent oid | .card oid => objectRef g oid

/-- One announced target, with divided damage when that was chosen (CR 601.2d). -/
def describeStackTarget (g : Game) (e : StackEntry) (i : Nat) (hi : i < e.targets.size) : String :=
  let name := targetRef g (e.targets[i]'hi)
  match e.dividedDamage[i]? with
  | some n => s!"{name} for {n}"
  | none => name

/-- True when every announced target of `e` belongs to one instance of the
word “target” (chosen together) rather than successive instances. -/
def targetsShareOneTargetWord (g : Game) (e : StackEntry) : Bool :=
  match g.findObject? e.objectId with
  | some o => !(g.targetSpecOf o).isMultiSlot
  | none => true

/-- Join same-instance targets with `and`; successive “target” words with
`; then`. -/
def targetListSeparator (g : Game) (e : StackEntry) : String :=
  if targetsShareOneTargetWord g e then " and " else "; then "

/-- Announced targets of a stack object (CR 115 / 601.2c). Nothing prints
until a target is chosen; choosing none prints `*no target*` (CR 603.3d).
Several targets of one “target” word are listed with `and`; each further
instance is listed after `; then`. -/
def targetClause (g : Game) (e : StackEntry) : String :=
  if e.targets.isEmpty then
    if e.targetsAnnounced then " *no target*" else ""
  else
    let refs := (List.finRange e.targets.size).map (fun i => describeStackTarget g e i.val i.isLt)
    s!" *targeting {String.intercalate (targetListSeparator g e) refs}*"

/-- Leading space when `s` is nonempty; otherwise empty. -/
def spacedSuffix (s : String) : String :=
  if s.isEmpty then "" else s!" {s}"

/-- Keywords and abilities printed after a card's name (and P/T). -/
def faceExtras (c : CardDef) : String :=
  spacedSuffix c.keywordsAndAbilities

/-- How well leftover Oracle `line` matches a stacked ability's structured text. -/
def abilityLineScore (line abilityText : String) : Nat :=
  let words :=
    abilityText.splitOn " " |>.map (fun s => s.trimAscii.copy) |>.filter (fun w => w.length >= 4)
  (words.filter (fun w => (line.splitOn w).length > 1)).length

/-- Printed text of one stacked ability. Sibling abilities of the source card
are omitted. Prefers leftover Oracle wording when a unique line exists or a
leftover line matches `abilityText`. -/
def textForStackedAbility (c : CardDef) (abilityText : String) : String :=
  match c.leftoverOracleLines with
  | [] => abilityText
  | [line] => line
  | lines =>
    match lines.find? (fun line => line == abilityText) with
    | some line => line
    | none =>
      let (bestScore, bestLine) :=
        lines.foldl
          (fun (acc : Nat × String) line =>
            let s := abilityLineScore line abilityText
            if s > acc.1 then (s, line) else acc)
          (0, abilityText)
      if bestScore > 0 then bestLine else abilityText

/-- Extras after a stack object's name (and, for a creature spell, types and
P/T). An ability on the stack shows only that ability, not other abilities
printed on the source card. Spells still show their full printed extras. -/
def stackFaceExtras (g : Game) (o : GameObject) : String :=
  let face := g.baseCard o
  let s :=
    match o.triggeredAbility, o.abilityEffect with
    | some t, _ => textForStackedAbility face (TriggeredAbility.toNotation t)
    | none, some e => textForStackedAbility face (Effect.toOracle { capitalize := true } e)
    | none, none => face.keywordsAndAbilities
  spacedSuffix s

/-- Type line and current P/T of a creature spell on the stack (CR 205.1a /
208.2). Characteristic-defining abilities still apply (CR 604.3). Abilities
and noncreature spells omit this. -/
def stackCreatureStats (g : Game) (o : GameObject) : String :=
  if g.isCreature o then
    let (pw, tgh) := g.snapshotPT o
    s!" {g.typeLine o} {pw}/{tgh}"
  else ""

/-- Kicker status of a stack spell (CR 702.33a–c), if it was kicked. -/
def kickerClause (g : Game) (o : GameObject) : String :=
  if o.triggeredAbility.isSome || o.abilityEffect.isSome then ""
  else
    let n := GameEvent.timesKicked g.events o.id
    if n == 0 then ""
    else if n == 1 then " *kicked*"
    else s!" *kicked {n} times*"

/-- Promised gift recipient of a stack spell (CR 702.174a), if any. -/
def giftClause (g : Game) (o : GameObject) : String :=
  if o.triggeredAbility.isSome || o.abilityEffect.isSome then ""
  else
    match g.giftPromisedTo? o.id with
    | some opp => s!" *gift promised to {g.playerName opp}*"
    | none => ""

/-- One object on the stack, including announced targets (CR 115 / 601.2c),
kicker status (CR 702.33a–c), and any promised gift (CR 702.174a). A creature
spell also prints its types and P/T. `withId` prefixes the object id, matching
zone listings and `state`. -/
def stackObjectLine (g : Game) (e : StackEntry) (withId : Bool := true) : String :=
  match g.findObject? e.objectId with
  | none => if withId then s!"{e.objectId} (missing)" else "(missing)"
  | some o =>
    let id := if withId then s!"{o.id} " else ""
    s!"{id}{g.nameWithToken o}{stackCreatureStats g o}{stackFaceExtras g o}{kickerClause g o}{giftClause g o}{targetClause g e}{sourceClause g o} (controlled by {g.playerName e.controller})"

/-- Like `faceExtras`, but includes keywords and evasion granted by other permanents
or continuous effects. -/
def objectFaceExtras (g : Game) (o : GameObject) : String :=
  let base := (g.baseCard o).keywordsAndAbilitiesOf (g.effectiveKeywords o)
  let extra :=
    if g.hasCantBeBlocked o && (base.splitOn "can't be blocked").length == 1 then
      if base.isEmpty then "can't be blocked" else s!"{base} can't be blocked"
    else base
  spacedSuffix extra

/-- Player who would activate `o`'s abilities (controller, else owner). -/
def abilityActivator (g : Game) (o : GameObject) : PlayerId :=
  (g.controllerOf o).getD o.owner

/-- Parenthetical when `o` can be played or an ability can be activated
without paying mana (CR 118.9). Play-from-exile permissions are rendered
separately by `exilePlayPermissionClause`. -/
def withoutPayingManaClause (g : Game) (o : GameObject) : String :=
  let play :=
    if o.isOnBattlefield then ""
    else if !(g.activePlayPermissions o).isEmpty then ""
    else if g.playsWithoutPayingManaCost o then
      " (may be cast without paying its mana cost)"
    else ""
  let abs := g.activatedAbilitiesOf o
  let activate :=
    if !abs.isEmpty &&
        abs.any (fun ab =>
          ab.cost.mana.includesManaPayment &&
            g.activatesWithoutPayingManaCost (abilityActivator g o) ab)
    then " (may be activated without paying its mana cost)"
    else ""
  play ++ activate

/-- Permanent that linked-exiled `o` until it leaves the battlefield (CR 610.3). -/
def linkedExileSource? (g : Game) (o : GameObject) : Option GameObject :=
  g.battlefield.find? (fun src => src.linkedExile.contains o.id)

/-- Cards `o` has linked-exiled (CR 610.3 `linkedExile` or CR 607.2a
`leaveTriggerExile`) that are still in exile. -/
def linkedExiledCards (g : Game) (o : GameObject) : Array GameObject :=
  let ids := o.linkedExile.foldl (fun acc id => if acc.contains id then acc else acc.push id) #[]
  let ids := o.leaveTriggerExile.foldl (fun acc id => if acc.contains id then acc else acc.push id) ids
  ids.filterMap (fun id =>
    match g.findObject? id with
    | some e => if e.zone == .exile then some e else none
    | none => none)

/-- Battlefield marker for cards this permanent has linked-exiled (CR 610.3). -/
def linkedExileClause (g : Game) (o : GameObject) : String :=
  let cards := linkedExiledCards g o
  if cards.isEmpty then ""
  else
    let refs := cards.toList.map (fun e => objectRef g e.id)
    s!" *exiling {String.intercalate ", " refs}*"

/-- Exile marker naming the permanent that must leave for `o` to return (CR 610.3). -/
def exileUntilLeavesClause (g : Game) (o : GameObject) : String :=
  match linkedExileSource? g o with
  | some src => s!" *exiled until {objectRef g src.id} leaves the battlefield*"
  | none => ""

/-- Counters currently on a permanent, in canonical `CounterKind.all` order
(CR 122.1). Empty when the permanent has no counters. -/
def countersClause (o : GameObject) : String :=
  let entries := o.status.toCounterBag.toList.map fun (k, n) => s!"{k.oracleName}×{n}"
  spacedSuffix (String.intercalate ", " entries)

/-- Battlefield line for one permanent: id, name (a token is marked `(token)`),
current type line (CR 205.1a), P/T when it is a creature, all counters on it
(CR 122.1), then keywords, control, status (including who an attacker is
attacking, CR 508.1), and cards it has exiled until it leaves (CR 610.3). -/
def objectLine (g : Game) (o : GameObject) (group : Option (Option PlayerId) := none) :
    String :=
  let tap := if o.status.tapped then " (tapped)" else ""
  let sick :=
    if g.hasSummoningSickness o then
      " (summoning sickness)"
    else ""
  let atk :=
    if o.status.attacking then
      let dest :=
        match o.status.attackingTarget with
        | some (.planeswalker id) | some (.battle id) =>
          match g.findObject? id with
          | some tgt => objectRef g tgt.id
          | none => g.playerName (g.defendingPlayerOf o)
        | _ => g.playerName (g.defendingPlayerOf o)
      if o.status.blocked then s!" *attacking {dest}, blocked*" else s!" *attacking {dest}*"
    else ""
  let blk :=
    if o.status.blocking.isEmpty then ""
    else
      let refs := o.status.blocking.toList.map (objectRef g)
      s!" *blocking {String.intercalate ", " refs}*"
  let types := s!" {g.typeLine o}"
  let pt :=
    if g.isCreature o then
      let (pw, tgh) := g.snapshotPT o
      s!" {pw}/{tgh}"
    else ""
  let ench :=
    match o.attachedTo with
    | none => ""
    | some hostId =>
      if g.isEquipment o then
        s!" *equipping {objectRef g hostId}*"
      else
        s!" *enchanting {objectRef g hostId}*"
  let linked := linkedExileClause g o
  let dmg :=
    if o.status.damage > 0 then s!" dmg:{o.status.damage}" else ""
  let exileIfDies :=
    if g.untilEotExileIfDies o then " *exile if dies*" else ""
  s!"{o.id} {g.nameWithToken o}{types}{pt}{countersClause o}{objectFaceExtras g o}{withoutPayingManaClause g o}{controlClause g o group}{tap}{sick}{atk}{blk}{ench}{linked}{dmg}{exileIfDies}"

/-- Printed Oracle face. `CardDef.summary` starts with the name; a token
uses `nameWithToken` in that position. -/
def printedFace (o : GameObject) : String :=
  let summary := o.printed.summary
  if o.printed.isToken && summary.startsWith o.name then
    o.nameWithToken ++ summary.drop o.name.length
  else if o.printed.isToken then
    s!"{o.nameWithToken} {summary}"
  else
    summary

/-- Printed face of a card in hand, graveyard, or exile: object id plus Oracle
summary (mana cost, type line, P/T, keywords and abilities). Lands omit a
mana cost rather than printing `{0}` (CR 202.1b / 118.6). A token's name
includes `(token)`. -/
def printedCardLine (o : GameObject) : String :=
  s!"{o.id} {printedFace o}"

def handLine (g : Game) (id : ObjectId) : String :=
  match g.findObject? id with
  | none => s!"{id} (missing)"
  | some o => s!"{printedCardLine o}{withoutPayingManaClause g o}"

/-- Printed mana cost to play `o` from exile when someone has permission.
Lands and other cards with no mana cost omit it rather than printing `{0}`
(CR 202.1b / 118.6). A granted “without paying its mana cost” permission
prints `{0}` (CR 107.4d / 118.5 / 118.9). -/
def exilePlayManaCost (g : Game) (o : GameObject) : String :=
  let perms := g.activePlayPermissions o
  if perms.isEmpty then ""
  else
    let mc := (g.playBaseCard o).manaCost
    if perms.any (·.withoutManaCost) && mc.includesManaPayment then
      toString ManaCost.zero
    else
      toString mc

/-- Who may play `o` from exile, if anyone (CR 701.18 / 716.3d), including
when the permission replaces the mana cost with `{0}`. -/
def exilePlayPermissionClause (g : Game) (o : GameObject) : String :=
  let perms := g.activePlayPermissions o
  if perms.isEmpty then ""
  else
    let grantees :=
      perms.foldl (fun (acc : Array (PlayerId × Bool)) perm =>
        match hidx : acc.findIdx? (fun (q, _) => q == perm.player) with
        | some idx =>
          have hlt : idx < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp hidx).1
          let (_, wasFree) := acc[idx]'hlt
          acc.set idx (perm.player, wasFree || perm.withoutManaCost) hlt
        | none => acc.push (perm.player, perm.withoutManaCost)) #[]
    String.join (grantees.toList.map fun (p, isFree) =>
      let free := if isFree then " without paying its mana cost" else ""
      s!" (may be played by {g.playerName p}{free})")

/-- One card in exile: printed face (mana cost, type line, P/T), a granted play
permission if any, and a linked-exile return condition (CR 610.3) if any. -/
def exileLine (g : Game) (o : GameObject) : String :=
  s!"{printedCardLine o}{exilePlayPermissionClause g o}{exileUntilLeavesClause g o}"

/-- Whether `viewer` may look at card faces in `z` (CR 400.2, 401.2, 402.3).
`none` is omniscient: public zones and hands are shown, but libraries stay
face-down even to their owner except for cards they are scrying (CR 701.22). -/
def canSeeZoneFaces (viewer : Option PlayerId) : Zone → Bool
  | .library _ => false
  | .hand p =>
    match viewer with
    | none => true
    | some v => v == p
  | .outside p =>
    match viewer with
    | none => true
    | some v => v == p
  | .battlefield | .graveyard _ | .stack | .exile | .command | .ante => true

/-- Whether `viewer` may look at the cards `scrying` is looking at (CR 701.22,
701.25, 701.29, 724.4). Under CR 724.4, information visible to a controlled
player is visible to both that player and their controller. `none` is omniscient. -/
def canSeeScry (g : Game) (viewer : Option PlayerId) (scrying : PlayerId) : Bool :=
  match viewer with
  | none => true
  | some v => v == scrying || g.controllingPlayerOf? scrying == some v

/-- Whether `viewer` may look at the library cards `searching` is viewing
while searching (CR 400.2, 701.23a, 724.5). `none` is omniscient. -/
def canSeeSearch (g : Game) (viewer : Option PlayerId) (searching : PlayerId) : Bool :=
  match viewer with
  | none => true
  | some v => v == searching || g.controllingPlayerOf? searching == some v

/-- A pending look at library cards (scry, or a Cosmic Cube may-cast) with
the wording pieces shared by the board block and the player section. -/
structure LibraryLook where
  player : PlayerId
  /-- Owner of the library whose cards are being looked at (defaults to `player`,
  differs for CR 701.29 fateseal where `player` looks at `opponent`'s library). -/
  libraryOwner : PlayerId := player
  /-- Looked-at cards, last = current top. -/
  ids : Array ObjectId
  /-- Board-block heading (`Scry`, `May cast`). -/
  boardTitle : String
  /-- Player-section label (`scry 2`, `may cast`). -/
  label : String
  /-- Extra parenthetical detail (`mana value ≤ 3`). -/
  detail : Option String := none
  /-- What other players see instead of the faces (`is scrying 2`). -/
  hiddenActivity : String

/-- The pending library look, if a player is looking at cards. -/
def libraryLook? (g : Game) : Option LibraryLook :=
  match g.pending with
  | .scry p n _ =>
    some { player := p, ids := g.scryLookedIds p n, boardTitle := "Scry",
           label := s!"scry {n}", hiddenActivity := s!"is scrying {n}" }
  | .surveil p n _ =>
    some { player := p, ids := g.scryLookedIds p n, boardTitle := "Surveil",
           label := s!"surveil {n}", hiddenActivity := s!"is surveilling {n}" }
  | .fateseal p opp n _ =>
    some { player := p, libraryOwner := opp, ids := g.scryLookedIds opp n, boardTitle := "Fateseal",
           label := s!"fateseal {n} ({g.playerName opp})",
           hiddenActivity := s!"is fatesealing {n} ({g.playerName opp}'s library)" }
  | .resolutionChoice p (.castDuringResolution spec) =>
    if spec.isLookedLibrary then
      some { player := p, ids := spec.eligible, boardTitle := "May cast", label := "may cast",
             detail := spec.maxManaValue?.map (fun mv => s!"mana value ≤ {mv}"),
             hiddenActivity := "is looking at cards" }
    else
      match spec.cleanup with
      | .investigateOnDecline .. =>
        some { player := p, ids := spec.eligible, boardTitle := "Chosen card", label := "may cast",
               detail := some "without paying its mana cost, or decline to investigate",
               hiddenActivity := "is resolving The Seventh Doctor" }
      | _ => none
  | .resolutionChoice p (.chooseOption (.susanPlaneswalkOrder top0 top1 ..)) =>
    some { player := p, ids := #[top0, top1], boardTitle := "Top two planar cards",
           label := "order planar deck",
           detail := some "mode 0 keeps first on top, mode 1 keeps second on top",
           hiddenActivity := "is looking at the top two cards of their planar deck" }
  | _ => none

/-- Cards currently being looked at from `p`'s library (last = current top).
Empty if no pending look inspects `p`'s library. -/
def scryLook (g : Game) (p : PlayerId) : Array ObjectId :=
  match libraryLook? g with
  | some look => if look.libraryOwner == p then look.ids else #[]
  | none => #[]

/-- A looked-at library card: object id plus the face, as when looking at a
card in hand. -/
def scryCardLine (g : Game) (id : ObjectId) : String :=
  handLine g id

/-- Board-state section for a pending scry. Other players see that a scry is
happening, not the card faces. -/
def scryLookBlock (g : Game) (viewer : Option PlayerId := none) : Option String :=
  match libraryLook? g with
  | none => none
  | some look =>
    if canSeeScry g viewer look.player then
      let cards := look.ids.toList.map (scryCardLine g)
      if cards.isEmpty then none
      else
        let detail := (look.detail.map (· ++ ", ")).getD ""
        some <|
          s!"{look.boardTitle} ({detail}top last):\n  " ++
            String.intercalate "\n  " cards
    else
      some s!"{g.playerName look.player} {look.hiddenActivity}"

/-- Looking-at lines inside a player's `state` block while they scry. -/
def scryLookSection (g : Game) (pl : Player) (viewer : Option PlayerId) : Option String :=
  match libraryLook? g with
  | none => none
  | some look =>
    if look.player != pl.id then none
    else if canSeeScry g viewer look.player then
      let cards := look.ids.toList.map (scryCardLine g)
      if cards.isEmpty then none
      else
        let detail := (look.detail.map (", " ++ ·)).getD ""
        some <| String.intercalate "\n"
          (s!"  Looking at ({look.label}{detail}, top last):" ::
            cards.map (fun c => s!"    {c}"))
    else
      some s!"  Looking at ({look.label}): (hidden)"

/-- Permanents currently attached to `hostId`. -/
def attachmentsOf (g : Game) (hostId : ObjectId) : Array GameObject :=
  g.attachmentsOfId hostId

/-- True when `o` is attached to a permanent on the battlefield. -/
def attachedToBattlefield (g : Game) (o : GameObject) : Bool :=
  match o.attachedTo.bind g.findObject? with
  | some host => host.isOnBattlefield
  | none => false

/-- Unattached permanents from `os` in three unlabeled subgroups: creatures
(including creature-lands), non-creature non-lands, then non-creature lands.
Attached permanents are omitted here; they print under their host. Empty
subgroups are dropped. -/
def battlefieldSubgroups (g : Game) (os : Array GameObject) : Array (Array GameObject) :=
  let hosts := os.filter (fun o => !attachedToBattlefield g o)
  #[
    hosts.filter (g.isCreature ·),
    hosts.filter (fun o => !g.isCreature o && !g.isLand o),
    hosts.filter (fun o => !g.isCreature o && g.isLand o)
  ].filter (fun sg => !sg.isEmpty)

/-- Lines for one unattached host and the permanents attached to it. -/
def battlefieldHostLines (g : Game) (o : GameObject)
    (group : Option (Option PlayerId)) : Array String :=
  Id.run do
    let mut lines : Array String := #[objectLine g o group]
    for att in attachmentsOf g o.id do
      lines := lines.push s!"  {objectLine g att group}"
    return lines

/-- Lines for unattached permanents in `os`, grouped by kind. Each host is
followed by what is attached to it (from the whole battlefield), indented
two extra spaces so attached permanents sit next to their host. -/
def battlefieldPermanentLines (g : Game) (os : Array GameObject)
    (group : Option (Option PlayerId)) : List String :=
  Id.run do
    let mut lines : Array String := #[]
    for sg in battlefieldSubgroups g os do
      for o in sg do
        lines := lines ++ battlefieldHostLines g o group
    return lines.toList

/-- Permanents grouped by controller, in seat order (CR 110.2). Empty groups
are omitted. Permanents attached to another battlefield permanent are listed
with that host rather than in their own controller's group. Within each
controller, unattached permanents are split into unlabeled subgroups:
creatures, non-creature non-lands, then non-creature lands. Permanents with
no controller are listed last. The `Option PlayerId` is the group heading
(`none` = no controller). -/
def battlefieldGroups (g : Game) : Array (String × Option PlayerId × Array GameObject) :=
  Id.run do
    let mut groups : Array (String × Option PlayerId × Array GameObject) := #[]
    for pl in g.players do
      let ps := (g.permanentsOf pl.id).filter (fun o => !attachedToBattlefield g o)
      if !ps.isEmpty then
        groups := groups.push (pl.name, some pl.id, ps)
    let uncontrolled := g.battlefield.filter (fun o =>
      (g.controllerOf o).isNone && !attachedToBattlefield g o)
    if !uncontrolled.isEmpty then
      groups := groups.push ("(no controller)", none, uncontrolled)
    return groups

/-- Shared-zone battlefield lines grouped under each controller's name.
Owner and controller are omitted on each permanent unless they differ from
the group heading. Attached permanents are indented under their host. -/
def battlefieldGroupLines (g : Game) : List String :=
  Id.run do
    let mut lines : Array String := #[]
    for (label, group, os) in battlefieldGroups g do
      lines := lines.push s!"{label}:"
      for line in battlefieldPermanentLines g os (some group) do
        lines := lines.push s!"  {line}"
    return lines.toList

/-- One shared battlefield for the board snapshot, grouped by controller. -/
def battlefieldBlock (g : Game) : String :=
  let n := g.battlefield.size
  let title := s!"Battlefield ({n})"
  let lines := battlefieldGroupLines g
  if lines.isEmpty then s!"{title}: (empty)"
  else title ++ ":\n  " ++ String.intercalate "\n  " lines

/-- Per-player private and graveyard information. The shared battlefield is
rendered separately by `battlefieldBlock`. -/
def playerBlock (g : Game) (pl : Player) (viewer : Option PlayerId := none) : String :=
  let marker := if pl.id == g.activePlayer then " (active)" else ""
  let handText :=
    if canSeeZoneFaces viewer (.hand pl.id) || g.handRevealedThisTurn pl.id then
      let hand := pl.hand.toList.map fun id =>
        let base := handLine g id
        if g.isIndividuallyRevealedInHand id then s!"{base} (revealed)" else base
      if hand.isEmpty then "  (empty)" else String.intercalate "\n  " hand
    else
      let revIds := pl.hand.filter (g.isIndividuallyRevealedInHand ·)
      if revIds.isEmpty then
        "  (hidden)"
      else
        let revLines := revIds.toList.map fun id => s!"{handLine g id} (revealed)"
        let hiddenCount := pl.hand.size - revIds.size
        let lines :=
          if hiddenCount == 0 then revLines
          else revLines ++ [s!"({hiddenCount} hidden)"]
        String.intercalate "\n  " lines
  let gy := pl.graveyard.toList.map (handLine g)
  let gyText := if gy.isEmpty then "  (empty)" else String.intercalate "\n  " gy
  let scryLines : List String :=
    match scryLookSection g pl viewer with
    | some s => [s]
    | none => []
  String.intercalate "\n" (
    [s!"{pl.name}{marker} — life {pl.life} — library {pl.library.size} — GY {pl.graveyard.size} — mana {pl.manaPool}"] ++
    scryLines ++
    [s!"  Hand ({pl.hand.size}):",
     "  " ++ handText,
     s!"  Graveyard ({pl.graveyard.size}):",
     "  " ++ gyText])

def stackBlock (g : Game) : String :=
  if g.stack.isEmpty then "Stack: (empty)"
  else
    let lines := g.stack.toList.reverse.map (fun e => s!"  {stackObjectLine g e true}")
    "Stack (top first):\n" ++ String.intercalate "\n" lines

/-- Locked-in total cost of a proposed spell or ability (CR 601.2f / 602.2b). -/
def proposedCostNotation (prop : ProposedSpell) : String :=
  let sacOther :=
    if !prop.needsSacrificeOther then none
    else if prop.kind == .spell then
      some "Sacrifice an artifact or creature"
    else
      some "Sacrifice another creature or artifact"
  let discardOther :=
    if prop.needsDiscardCard then some "Discard a card" else none
  let discardJumpStart :=
    if prop.needsJumpStartDiscard then some "Discard a card (jump-start)" else none
  let parts : List String :=
    (if prop.cost.symbols.isEmpty then [] else [toString prop.cost]) ++
    (if prop.tapSource then ["{T}"] else []) ++
    (if prop.sacrificeSource then ["Sacrifice"] else []) ++
    sacOther.toList ++
    discardOther.toList ++
    discardJumpStart.toList
  String.intercalate ", " parts

/-- Cost notation while the player may still pay (CR 601.2g / 602.2b). -/
def pendingCostNotation (g : Game) : Option String :=
  match g.pending with
  | .activateManaAbilities _ =>
    match g.proposedSpell with
    | some prop =>
      let cost := proposedCostNotation prop
      if cost.isEmpty then none else some cost
    | none => none
  | _ => none

/-- Board line for a cost that still needs to be paid. -/
def pendingCostLine (g : Game) : Option String :=
  pendingCostNotation g |>.map (fun cost => s!"Cost: {cost}")

/-- Snapshot section for a cost that still needs to be paid. -/
def costBlock (g : Game) : Option String :=
  pendingCostLine g

/-- Names of legal combat-damage recipients for `source`, including the
defending player when unblocked or trampling (CR 510.1a–d / 702.19). -/
def combatDamageTargetRefs (g : Game) (source : GameObject) (forAttackers : Bool) :
    List String :=
  let creatures :=
    (g.legalCombatDamageRecipients source forAttackers).toList.map (fun o =>
      objectRef g o.id)
  if g.canAssignCombatDamageToDefendingPlayer source forAttackers then
    let destRef :=
      match source.status.attackingTarget with
      | some (.planeswalker id) | some (.battle id) =>
        match g.findObject? id with
        | some tgt => objectRef g tgt.id
        | none => g.playerName (g.defendingPlayerOf source)
      | _ => g.playerName (g.defendingPlayerOf source)
    creatures ++ [destRef]
  else creatures

/-- One assigning creature: how much damage it must assign and to whom. -/
def combatDamageSourceLine (g : Game) (source : GameObject) (forAttackers : Bool) :
    String :=
  let dmg := g.combatDamageToAssign source forAttackers
  let targets := combatDamageTargetRefs g source forAttackers
  if targets.isEmpty then
    let why :=
      if forAttackers then "no remaining blockers" else "not blocking any creatures"
    s!"{objectRef g source.id} assigns no combat damage ({why})"
  else
    s!"{objectRef g source.id} assigns {dmg}; legal: {String.intercalate ", " targets}"

/-- Snapshot section listing combat damage each creature must assign and the
legal recipients, while a player is announcing CR 510.1. -/
def combatDamageAssignmentBlock (g : Game) : Option String :=
  match g.pending with
  | .assignCombatDamage _ forAttackers =>
    let lines :=
      (g.creaturesAssigningCombatDamage forAttackers).toList.map (fun o =>
        s!"  {combatDamageSourceLine g o forAttackers}")
    if lines.isEmpty then none
    else some ("Assign combat damage:\n" ++ String.intercalate "\n" lines)
  | _ => none

/-- Snapshot section listing which legendary permanents a player may keep
under the legend rule (CR 704.5j). -/
def legendRuleBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseLegend p name ids =>
    let lines :=
      ids.toList.filterMap (fun id =>
        match g.findObject? id with
        | some o => some s!"  {objectRef g o.id}"
        | none => none)
    if lines.isEmpty then none
    else
      some <|
        s!"{g.playerName p} chooses which {name} to keep (CR 704.5j):\n" ++
          String.intercalate "\n" lines
  | _ => none

/-- One waiting triggered ability: source id (for `stack`), name, and text. -/
def waitingTriggerLine (g : Game) (wt : WaitingTrigger) : String :=
  let text := textForStackedAbility wt.source.printed (TriggeredAbility.toNotation wt.ability)
  s!"{wt.source.id} {g.nameWithToken wt.source} {text}"

/-- Snapshot section listing waiting triggered abilities a player must put
on the stack in an order they choose (CR 603.3b). -/
def triggerOrderBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseTriggerToStack p =>
    let wts := g.waitingTriggersOf p
    let lines :=
      (List.finRange wts.size).map (fun idx =>
        s!"  [{idx.val}] {waitingTriggerLine g wts[idx.val]}")
    if lines.isEmpty then none
    else
      some <|
        s!"{g.playerName p} chooses the order of triggered abilities (CR 603.3b):\n" ++
          String.intercalate "\n" lines
  | _ => none

/-- Top-choice label for a pending library top-or-bottom placement choice, or
`none` when the pending prompt is not a library placement choice. -/
def libraryPlacementTopLabel? (g : Game) : Option String :=
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.interp true topLabel ..) ..)) =>
    some topLabel
  | _ => none

/-- Snapshot and prompt section for a pending library top-or-bottom placement
choice, showing the `mode 1` / `mode 2` commands. -/
def libraryPlacementBlock (g : Game) : Option String :=
  match g.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp true topLabel cardId? ..) ..)) =>
    let who := g.playerName p
    let card :=
      match cardId? with
      | some id => objectRef g id
      | none => "the card"
    let title :=
      if topLabel == "top" then
        s!"{who} puts {card} on top or bottom of their library:"
      else
        s!"{who} puts {card} {topLabel} or on the bottom of their library:"
    let topDesc :=
      if topLabel == "top" then "put on top of your library"
      else s!"put {topLabel} of your library"
    some <|
      s!"{title}\n" ++
      s!"  mode 1  {topDesc}\n" ++
      "  mode 2  put on the bottom of your library"
  | _ => none

/-- Information about the topmost entering-battlefield work step when
`g.pending` is `.chooseReplacement` (CR 614.1c / 616.1). Face-down entries omit
`name?` and `card?` so hidden card identities are never leaked. -/
private structure EnteringTaskInfo where
  name? : Option String
  card? : Option CardDef
  alreadyTapped : Bool

private def enteringTaskInfo? (g : Game) : Option EnteringTaskInfo :=
  g.tasks.findSomeRev? fun
    | .work (.move (id := origId) (dest := .battlefield) (faceDown? := faceDown?)
        (tapped := tapped) (transformed := transformed) (overridePrinted := overridePrinted?)
        (enterMods := enterMods) (etbResume? := etbResume?) ..) =>
      let isFd := faceDown? == some true ||
        enterMods.contains .faceDown || enterMods.contains .manifest ||
        enterMods.contains .cloak || enterMods.contains .faceDownForest ||
        enterMods.contains .faceDownCyberman
      let alreadyTapped := tapped || etbResume?.any (fun (st, _) => st.cur.status.tapped)
      if isFd then
        some { name? := none, card? := none, alreadyTapped }
      else
        let card? : Option CardDef :=
          (etbResume?.map (fun (st, _) => st.cur.printed)).orElse fun _ =>
            overridePrinted?.orElse fun _ =>
              match g.findObject? origId with
              | some o =>
                if transformed then
                  some (o.printed.otherFace.getD (g.baseCard o))
                else if o.zone == .exile && o.status.faceDown then
                  some (g.unmaskedCopiableValues o)
                else
                  some (g.baseCard o)
              | none => none
        let name? : Option String :=
          match etbResume? with
          | some (st, _) => some st.cur.printed.name
          | none =>
            match overridePrinted? with
            | some c => some c.name
            | none =>
              match g.findObject? origId with
              | some o =>
                if transformed then
                  some ((o.printed.otherFace.map (·.name)).getD (g.name o))
                else if o.zone == .exile && o.status.faceDown then
                  some (g.unmaskedCopiableValues o).name
                else
                  some (g.name o)
              | none => none
        some { name?, card?, alreadyTapped }
    | .work (.createToken (card := card) (tapped := tapped) (etbResume? := etbResume?) ..) =>
      let alreadyTapped := tapped || etbResume?.any (fun (st, _) => st.cur.status.tapped)
      let c := (etbResume?.map (fun (st, _) => st.cur.printed)).getD card
      some { name? := some s!"{c.name} (token)", card? := some c, alreadyTapped }
    | .work (.conjureCards (cards := cards) (destZone := .battlefield) (tapped := tapped)
        (etbResume? := etbResume?) ..) =>
      let alreadyTapped := tapped || etbResume?.any (fun (st, _) => st.cur.status.tapped)
      let c? := (etbResume?.map (fun (st, _) => st.cur.printed)).orElse fun _ => cards[0]?
      some { name? := c?.map (·.name), card? := c?, alreadyTapped }
    | _ => none

/-- Public name of the permanent or card currently pausing on an ETB
replacement choice (CR 614.1c / 616.1), avoiding hidden face-down names. -/
private def enteringReplacementName? (g : Game) (choices : Array ReplacementId) : Option String :=
  ((enteringTaskInfo? g).bind (·.name?)).orElse fun _ =>
    choices.findSome? fun c =>
      c.object.bind g.findObject? |>.map g.nameWithToken

/-- True when the entering permanent is already marked tapped (e.g. by Root Maze
or an instruction putting it onto the battlefield tapped). -/
private def enteringAlreadyTapped (g : Game) : Bool :=
  (enteringTaskInfo? g).any (·.alreadyTapped)

/-- Printed `(power, toughness, keyword)` options for an `.asEntersChoosePtAndKeyword`
replacement (e.g. Corrupted Shapeshifter). -/
private def ptAndKeywordOptionsOf (g : Game) (choices : Array ReplacementId) :
    Array (Int × Int × KeywordAbility) :=
  let card? : Option CardDef :=
    ((enteringTaskInfo? g).bind (·.card?)).orElse fun _ =>
      choices.findSome? fun c =>
        c.object.bind g.findObject? |>.map g.baseCard
  match card? with
  | none => #[]
  | some c =>
    (c.staticAbilities.findSome? fun ab =>
      match ab with
      | .replacement _ spec =>
        spec.flatten.findSome? fun
          | .asEntersChoosePtAndKeyword opts => some opts
          | _ => none
      | _ => none).getD #[]

/-- Human-readable label for one `mode <n>` option in `replacementChoiceBlock`. -/
private def describeReplacementChoice (g : Game) (choices : Array ReplacementId)
    (c : ReplacementId) : String :=
  match c.kind with
  | .asEntersChooseColor col => col.englishName.toLower
  | .asEntersChooseTwoColors c1 c2 => s!"{c1.englishName.toLower} and {c2.englishName.toLower}"
  | .asEntersBuddyList sub => sub.englishName
  | .asEntersChooseCreatureType sub => sub.englishName
  | .asEntersChoosePlaneswalkerType sub => sub.englishName
  | .asEntersChooseCardType ct => ct.oracleWord
  | .asEntersChooseBasicLandType sub => sub.englishName
  | .asEntersChooseAnchor anch => anch
  | .asEntersChooseNumber nv => toString nv
  | .asEntersPayLife amt => s!"pay {amt} life"
  | .asEntersChooseCardName nm => nm
  | .asEntersChooseOdd odd => if odd then "odd" else "even"
  | .asEntersChoosePtAndKeyword idx =>
    match (ptAndKeywordOptionsOf g choices)[idx]? with
    | some (p0, t0, kw) => s!"{p0}/{t0} {ToOracle.toOracle {} kw}"
    | none => s!"option {idx + 1}"
  | .entersWithSagaLoreChoice n => s!"chapter {n}"
  | .riotPlusOneCounter _ => "+1/+1 counter"
  | .riotHaste _ => "haste"
  | .entersWithChosenCounter _ kind _ => s!"{kind.oracleName} counter"
  | .asEntersChooseProtector prot => g.playerName prot
  | .asEntersChoosePlayer chosenP => g.playerName chosenP
  | .entersTappedAndAttacking (some tgt) =>
    match tgt with
    | .player pid => g.playerName pid
    | .planeswalker oid | .battle oid => objectRef g oid
  | .asEntersAttachAura hid => objectRef g hid
  | .entersUntappedPayLife n => s!"pay {n} life"
  | .entersTappedDeclinePayLife => "don't pay life (enter tapped)"
  | .entersTappedSelf => "enter tapped"
  | .entersTappedGlobal =>
    match c.grantor.bind g.findObject? with
    | some src => s!"{objectRef g src.id} (enter tapped)"
    | none => "enter tapped"
  | .entersUntapped =>
    match c.grantor.bind g.findObject? with
    | some src => s!"{objectRef g src.id} (enter untapped)"
    | none => "enter untapped"
  | .dredgeDraw cid n =>
    let nm := ((g.findObject? cid).map g.name).getD "card"
    s!"dredge {n} ({nm})"
  | .declineDredgeDraw => "draw normally"
  | .discardToLibraryTop => "put discarded card on top of your library"
  | .discardToGraveyardDeclineLeng => "discard to your graveyard"
  | _ =>
    match c.grantor.bind g.findObject? with
    | some src => objectRef g src.id
    | none =>
      match c.object.bind g.findObject? with
      | some o => objectRef g o.id
      | none => "apply this replacement effect"

private def replacementModeLines (g : Game) (choices : Array ReplacementId) : String :=
  let lines := (List.finRange choices.size).map fun i =>
    s!"  mode {i.val + 1}  {describeReplacementChoice g choices choices[i.val]}"
  String.intercalate "\n" lines

/-- Snapshot and prompt section for a pending replacement-effect choice
(CR 614 / 616.1), showing the interactive commands (such as `accept` / `decline`
for shock-land life payment, `choose <id>`, `name <...>`, or 1-based `mode <n>`). -/
@[noinline] def replacementChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseReplacement p choices =>
    if choices.isEmpty then none
    else
      let who := g.playerName p
      let taskInfo? := enteringTaskInfo? g
      let subject := (enteringReplacementName? g choices).getD "it"
      let alreadyTapped := taskInfo?.any (·.alreadyTapped)
      if let some n := choices.findSome? (fun c =>
          match c.kind with | .entersUntappedPayLife n => some n | _ => none) then
        if alreadyTapped then
          some <|
            s!"{who} may pay {n} life as {subject} enters (it will enter tapped either way):\n" ++
            s!"  accept   pay {n} life (still enters tapped)\n" ++
            "  decline  let it enter tapped"
        else
          some <|
            s!"{who} may pay {n} life as {subject} enters (if you don't, it enters tapped):\n" ++
            s!"  accept   pay {n} life\n" ++
            "  decline  let it enter tapped"
      else if choices.any (fun c => c.kind == .entersTappedDeclineBehold) then
        let sub := (choices.findSome? (fun c =>
          match c.kind with | .entersUntappedBehold _ s => some s.englishName | _ => none)).getD "card"
        if alreadyTapped then
          some <|
            s!"{who} may behold a {sub} as {subject} enters (it will enter tapped either way):\n" ++
            s!"  choose <id>  behold that {sub} (or accept; still enters tapped)\n" ++
            "  decline      let it enter tapped"
        else
          some <|
            s!"{who} may behold a {sub} as {subject} enters (if you don't, it enters tapped):\n" ++
            s!"  choose <id>  behold that {sub} (or accept)\n" ++
            "  decline      let it enter tapped"
      else if choices.any (fun c => c.kind == .entersTappedDeclineRevealHand) then
        if alreadyTapped then
          some <|
            s!"{who} may reveal a matching card from hand as {subject} enters (it will enter tapped either way):\n" ++
            "  choose <id>  reveal that card (or accept; still enters tapped)\n" ++
            "  decline      let it enter tapped"
        else
          some <|
            s!"{who} may reveal a matching card from hand as {subject} enters (if you don't, it enters tapped):\n" ++
            "  choose <id>  reveal that card (or accept)\n" ++
            "  decline      let it enter tapped"
      else if choices.any (fun c => c.kind == .declineMayEnterTappedGetCounters) then
        let ctrDesc :=
          match choices.findSome? (fun c =>
              if c.kind == .mayEnterTappedGetCounters then c.counterKind else none) with
          | some k => s!" and get {k.oracleName} counter(s)"
          | none => ""
        some <|
          s!"{who} may have {subject} enter tapped:\n" ++
          s!"  accept   enter tapped{ctrDesc}\n" ++
          "  decline  don't enter tapped for this ability"
      else if choices.any (fun c => c.kind == .declineEntersAsCopy) then
        let eot :=
          if choices.any (fun c => match c.kind with | .entersAsCopyCreatureUntilEot _ => true | _ => false) then
            " of a creature until end of turn"
          else ""
        some <|
          s!"{who} may have {subject} enter as a copy{eot}:\n" ++
          "  choose <id>  enter as a copy of that permanent (or accept)\n" ++
          "  decline      do not enter as a copy"
      else if choices.any (fun c => match c.kind with | .unleashDecline _ => true | _ => false) then
        some <|
          s!"{who} may have {subject} enter with a +1/+1 counter (unleash):\n" ++
          "  accept   enter with a +1/+1 counter\n" ++
          "  decline  enter without a +1/+1 counter"
      else if choices.any (fun c => match c.kind with | .devourDone _ => true | _ => false) then
        some <|
          s!"{who} may sacrifice a permanent to devour as {subject} enters:\n" ++
          "  choose <id>  sacrifice that permanent\n" ++
          "  decline      finish devouring"
      else if choices.any (fun c => match c.kind with | .amplifyDone _ => true | _ => false) then
        some <|
          s!"{who} may reveal a matching card from hand for amplify as {subject} enters:\n" ++
          "  choose <id>  reveal that card\n" ++
          "  decline      finish amplifying"
      else if choices.any (fun c => match c.kind with | .entersRemovingAllCounters ids => ids.isEmpty | _ => false) then
        some <|
          s!"{who} may remove all counters from a permanent as {subject} enters:\n" ++
          "  choose <id>  remove all counters from that permanent\n" ++
          "  decline      finish removing counters"
      else if choices.any (fun c => match c.kind with | .entersExilingCardsForCounters ids => ids.isEmpty | _ => false) then
        some <|
          s!"{who} may exile a card as {subject} enters:\n" ++
          "  choose <id>  exile that card\n" ++
          "  decline      finish exiling cards"
      else if choices.any (fun c => match c.kind with | .entersDiscardingForKeywordCounters ids => ids.isEmpty | _ => false) then
        some <|
          s!"{who} may discard a matching card as {subject} enters:\n" ++
          "  choose <id>  discard that card\n" ++
          "  decline      finish discarding"
      else if choices.any (fun c => c.kind == .declineAsEntersBounceForCounters) then
        some <|
          s!"{who} may return a permanent to its owner's hand as {subject} enters:\n" ++
          "  choose <id>  return that permanent\n" ++
          "  decline      do not return a permanent"
      else if choices.any (fun c => c.kind == .asEntersChooseCreatureTypePrompt) then
        some <|
          s!"{who} chooses a creature type as {subject} enters:\n" ++
          "  name <type>"
      else if choices.any (fun c => match c.kind with | .asEntersChooseCreatureType _ => true | _ => false) then
        some <| s!"{who} chooses a creature type as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => c.kind == .asEntersChoosePlaneswalkerTypePrompt) then
        some <|
          s!"{who} chooses a planeswalker type as {subject} enters:\n" ++
          "  name <type>"
      else if choices.any (fun c => match c.kind with | .asEntersChoosePlaneswalkerType _ => true | _ => false) then
        some <| s!"{who} chooses a planeswalker type as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => c.kind == .asEntersChooseCardNamePrompt) then
        some <|
          s!"{who} names a nonland card as {subject} enters:\n" ++
          "  name <card name>"
      else if choices.any (fun c => c.kind == .asEntersChooseAnyCardNamePrompt) then
        some <|
          s!"{who} names a card as {subject} enters:\n" ++
          "  name <card name>"
      else if choices.any (fun c => c.kind == .asEntersPayLifePrompt) then
        some <|
          s!"{who} pays any amount of life as {subject} enters:\n" ++
          "  x <amount>"
      else if choices.any (fun c => match c.kind with | .asEntersChooseOdd _ => true | _ => false) then
        some <|
          s!"{who} chooses even or odd as {subject} enters:\n" ++
          "  mode 1  even\n" ++
          "  mode 2  odd"
      else if choices.any (fun c => match c.kind with | .asEntersChooseNumber _ => true | _ => false) then
        some <| s!"{who} chooses a number as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChoosePtAndKeyword _ => true | _ => false) then
        some <| s!"{who} chooses base power/toughness and keyword as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChooseColor _ => true | _ => false) then
        some <| s!"{who} chooses a color as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChooseTwoColors _ _ => true | _ => false) then
        some <| s!"{who} chooses two colors as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChooseBasicLandType _ => true | _ => false) then
        some <| s!"{who} chooses a basic land type as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChooseCardType _ => true | _ => false) then
        some <| s!"{who} chooses a card type as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersBuddyList _ => true | _ => false) then
        some <| s!"{who} chooses a creature type for their buddy list as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChooseAnchor _ => true | _ => false) then
        some <| s!"{who} makes a choice as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .entersWithSagaLoreChoice _ => true | _ => false) then
        some <| s!"{who} chooses a starting chapter for {subject} (read ahead):\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .riotPlusOneCounter _ | .riotHaste _ => true | _ => false) then
        some <| s!"{who} chooses a riot option for {subject}:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .entersWithChosenCounter .. => true | _ => false) then
        some <| s!"{who} chooses a counter for {subject}:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChooseProtector _ => true | _ => false) then
        some <| s!"{who} chooses a protector for {subject}:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersChoosePlayer _ => true | _ => false) then
        some <| s!"{who} chooses a player as {subject} enters:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .entersTappedAndAttacking (some _) => true | _ => false) then
        some <| s!"{who} chooses what {subject} enters attacking:\n{replacementModeLines g choices}"
      else if choices.any (fun c => match c.kind with | .asEntersAttachAura _ => true | _ => false) then
        some <| s!"{who} chooses what to attach {subject} to (choose <id> or mode <n>):\n{replacementModeLines g choices}"
      else if choices.any (fun c => c.kind == .declineReplaceTokens) then
        some <|
          s!"{who} may replace the created tokens:\n" ++
          "  accept   replace the tokens\n" ++
          "  decline  create the normal tokens"
      else
        let title :=
          match taskInfo?.bind (·.name?) with
          | some nm => s!"{who} chooses which replacement effect applies next as {nm} enters (CR 616.1):"
          | none =>
            match choices.findSome? (fun (c : ReplacementId) => c.object.bind g.findObject? |>.map g.nameWithToken) with
            | some nm => s!"{who} chooses which replacement effect applies next for {nm} (CR 616.1):"
            | none => s!"{who} chooses which replacement effect applies next (CR 616.1):"
        some <| s!"{title}\n{replacementModeLines g choices}"
  | _ => none

/-- One card shown while searching a zone (CR 701.23a). Cards matching the
search criteria are prefixed with `*`; non-matching cards align with them. -/
def searchLibraryCardLine (g : Game) (eligible : Array ObjectId) (id : ObjectId) : String :=
  let mark := if eligible.contains id then "*" else " "
  s!"  {mark} {handLine g id}"

/-- Snapshot and prompt section for a pending library search (CR 701.23).
Optional and multi-zone searches prompt `accept` / `decline` before revealing
any library cards; once searching, the searching player (or omniscient view)
sees the entire library with eligible cards marked `*` (CR 701.23a), while
other players see only that a search is in progress (CR 400.2). -/
def librarySearchBlock (g : Game) (viewer : Option PlayerId := none) : Option String :=
  match g.pending with
  | .resolutionChoice p (.chooseBool _ _ _ _ (.maySearch _ _ kind searchZones) ..) =>
    let who := g.playerName p
    if searchZones.contains .hand then
      some <|
        s!"{who} may search their hand and/or library for {kind} (CR 701.23):\n" ++
        "  accept   look at your entire library and hand (shuffles afterward)\n" ++
        "  decline  search only your hand (library is not shuffled)"
    else if searchZones.contains .graveyard then
      some <|
        s!"{who} may search their library and/or graveyard for {kind} (CR 701.23):\n" ++
        "  accept   look at your entire library and graveyard (shuffles afterward)\n" ++
        "  decline  search only your graveyard (library is not shuffled)"
    else
      some <|
        s!"{who} may search their library for {kind} (CR 701.23):\n" ++
        "  accept   look at your entire library (shuffles afterward)\n" ++
        "  decline  do not search (library is not shuffled)"
  | .resolutionChoice p (.chooseObjects spec) =>
    match spec.searchDisplay? with
    | none => none
    | some sdi =>
      let who := g.playerName p
      let eligible := g.liveObjectCandidates p spec
      let count := match spec.policy with | .range _ hi _ _ => hi | _ => 1
      let kind := sdi.kind
      let isHandOnly := !sdi.shufflesLibrary && sdi.zones == #[.hand]
      let isGyOnly := !sdi.shufflesLibrary && sdi.zones == #[.graveyard]
      let isOutsideOnly := !sdi.shufflesLibrary && sdi.zones == #[.outside]
      let isHandOrLib := sdi.zones.contains .hand && sdi.zones.contains .library
      let isGyOrLib := sdi.zones.contains .graveyard && sdi.zones.contains .library
      let isOutsideOrLib := sdi.zones.contains .outside && sdi.zones.contains .library
      if isHandOnly then
        if canSeeSearch g viewer p then
          let lines := eligible.toList.map (searchLibraryCardLine g eligible)
          let hint :=
            if eligible.isEmpty then "  decline  finish searching (find nothing)"
            else if count == 1 then "  choose <id> (marked *)  or  decline (find nothing)"
            else s!"  choose <id>... (up to {count} marked *)  or  decline (find nothing)"
          some <| String.intercalate "\n"
            ([s!"{who} searches their hand for {kind} (library is not shuffled):",
              hint] ++ lines)
        else
          some s!"{who} is searching their hand for {kind} (hidden)"
      else if isGyOnly then
        let lines := eligible.toList.map (searchLibraryCardLine g eligible)
        let hint :=
          if eligible.isEmpty then "  decline  finish searching (find nothing)"
          else if count == 1 then "  choose <id> (marked *)  or  decline (find nothing)"
          else s!"  choose <id>... (up to {count} marked *)  or  decline (find nothing)"
        some <| String.intercalate "\n"
          ([s!"{who} searches their graveyard for {kind} (library is not shuffled):",
            hint] ++ lines)
      else if isOutsideOnly then
        if viewer == none || viewer == some p then
          let lines := eligible.toList.map (searchLibraryCardLine g eligible)
          let hint :=
            if eligible.isEmpty then "  decline  finish searching (find nothing)"
            else if count == 1 then "  choose <id> (marked *)  or  decline (find nothing)"
            else s!"  choose <id>... (up to {count} marked *)  or  decline (find nothing)"
          some <| String.intercalate "\n"
            ([s!"{who} searches outside the game for {kind} (library is not shuffled):",
              hint] ++ lines)
        else if viewer.any (fun vp => g.controllingPlayerOf? p == some vp) then
          some s!"{who} is searching outside the game for {kind} (hidden)\n  decline  finish searching (cannot choose cards from outside the game under CR 724.5b)"
        else
          some s!"{who} is searching outside the game for {kind} (hidden)"
      else if canSeeSearch g viewer p then
        let libOwner :=
          match spec.action with
          | .finishSearch _ _ _ _ _ lo? _ _ _ s? => lo?.getD (s?.getD p)
          | _ => p
        let lib := ((g.findPlayer? libOwner).map (·.library)).getD #[]
        let canSearchOutside :=
          isOutsideOrLib && g.canChooseOutsideGame ((g.controllingPlayerOf? p).getD p) libOwner
        let handEligible :=
          if isHandOrLib then
            eligible.filter (fun id => (g.findObject? id).any (·.zone == .hand libOwner))
          else #[]
        let gyEligible :=
          if isGyOrLib then
            eligible.filter (fun id => (g.findObject? id).any (·.zone == .graveyard libOwner))
          else #[]
        let outEligible :=
          if canSearchOutside && (viewer == none || viewer == some libOwner) then
            eligible.filter (fun id => (g.findObject? id).any (·.zone == .outside libOwner))
          else #[]
        let hint :=
          if eligible.isEmpty then
            "  decline  finish searching (find nothing)"
          else if sdi.tappedThenHand && count > 1 then
            s!"  choose <id>... (up to {count} marked *; first to battlefield tapped, rest to hand)  or  decline (find nothing)"
          else if sdi.distinctNames && count > 1 then
            s!"  choose <id>... (up to {count} with different names marked *)  or  decline (find nothing)"
          else if count == 1 then
            "  choose <id> (marked *)  or  decline (find nothing)"
          else
            s!"  choose <id>... (up to {count} marked *)  or  decline (find nothing)"
        let handLines : List String :=
          if handEligible.isEmpty then []
          else
            "  Eligible in hand:" :: handEligible.toList.map (searchLibraryCardLine g eligible)
        let gyLines : List String :=
          if gyEligible.isEmpty then []
          else
            "  Eligible in graveyard:" :: gyEligible.toList.map (searchLibraryCardLine g eligible)
        let outLines : List String :=
          if outEligible.isEmpty then []
          else
            "  Eligible outside the game:" :: outEligible.toList.map (searchLibraryCardLine g eligible)
        let libHeader :=
          let suffix := if eligible.isEmpty then "" else "; * = eligible"
          let countStr := if lib.size == 1 then "1 card" else s!"{lib.size} cards"
          s!"  Library ({countStr}, top last{suffix}):"
        let libLines : List String :=
          if lib.isEmpty then [libHeader, "    (empty)"]
          else libHeader :: lib.toList.map (searchLibraryCardLine g eligible)
        let zoneLabel :=
          if isGyOrLib && canSearchOutside then "library, graveyard, and outside the game"
          else if isGyOrLib then "library and graveyard"
          else if canSearchOutside then "library and outside the game"
          else "library"
        let title :=
          if eligible.isEmpty then
            s!"{who} searches their {zoneLabel} for {kind} (CR 701.23a; no matching cards; library will be shuffled):"
          else
            s!"{who} searches their {zoneLabel} for {kind} (CR 701.23a; library will be shuffled):"
        some <| String.intercalate "\n" ([title, hint] ++ handLines ++ gyLines ++ outLines ++ libLines)
      else
        let zoneLabel :=
          if isGyOrLib && isOutsideOrLib then "library, graveyard, and outside the game"
          else if isGyOrLib then "library and graveyard"
          else if isOutsideOrLib then "library and outside the game"
          else "library"
        some s!"{who} is searching their {zoneLabel} for {kind} (hidden)"
  | _ => none

/-- Pending prompt while announcing targets (CR 601.2c). Several targets of
one instance of the word “target” are chosen together; each further
instance is a later announcement. -/
def chooseTargetsPending (g : Game) (p : PlayerId) : String :=
  let name := g.playerName p
  match g.objectAwaitingTargets with
  | none => s!" [choose targets (CR 601.2c, {name})]"
  | some o =>
    let spec := g.targetSpecOf o
    let maxN := (g.announcedTargetBounds o).2
    if spec.dividedDamage?.isSome ||
        (!spec.isMultiSlot && maxN > 1) then
      s!" [choose targets of this \"target\" word together (CR 601.2c, {name})]"
    else if spec.isMultiSlot then
      let curPos := g.currentTargetSlot o
      let slotNoun := spec.announcedPosNoun curPos
      if curPos == 0 then
        s!" [choose the first \"target\" word ({slotNoun}, CR 601.2c, {name})]"
      else
        s!" [choose the next \"target\" word ({slotNoun}, CR 601.2c, {name})]"
    else
      s!" [choose targets (CR 601.2c, {name})]"

private def renderIndexed {α : Type} (xs : Array α) (f : α → String) : List String :=
  (List.finRange xs.size).map fun i => s!"{i.val} {f xs[i.val]}"

@[noinline] private def chooseOptionHeaderText (g : Game) (p : PlayerId) (kind : OptionChoiceKind) : String :=
  match kind with
  | .mode target available prompt =>
    match target with
    | .interp true topLabel .. => s!"choose {topLabel} (mode 1) or bottom (mode 2)"
    | .interp false .. => prompt
    | .stackTrigger _ minTotal maxTotal chosen =>
      ModeChoiceTarget.triggerModePrompt minTotal maxTotal chosen.size
    | .stackTriggerUnused .. => s!"choose an unused mode {available}"
    | .replaceDraw .. => "choose land (0) or nonland (1) for draw replacement"
    | .meldLibraryOrder .. => prompt
  | .subtype types .. =>
    s!"choose a creature type: {String.intercalate ", " (renderIndexed types toString)}"
  | .gollumChooseKind _ _ =>
    "choose land (mode 0) or nonland (mode 1)"
  | .gollumChooseOpponent _ _ opponents =>
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent to guess: {String.intercalate ", " names}"
  | .gollumOppGuess owner chosenIsLand =>
    let kW := if chosenIsLand then "land" else "nonland"
    s!"guess whether the top card of {g.playerName owner}'s library is {kW}: 0 yes, 1 no"
  | .equipFreeAlt normalCost freeCost printedCost =>
    let printedStr := OptionChoiceKind.formatEquipCost normalCost printedCost
    s!"choose equip cost: 0 {freeCost} (alternative cost), 1 {printedStr} (printed cost)"
  | .cardType opts prompt =>
    s!"{prompt}: {String.intercalate ", " (renderIndexed opts CardType.oracleWord)}"
  | .parity prompt | .landOrNonland prompt | .leftOrRight prompt => prompt
  | .keyword _ options _ =>
    let names : List String := renderIndexed options (ToOracle.toOracle {})
    "choose a keyword: " ++ String.intercalate ", " names
  | .player players _ prompt =>
    let names := (List.finRange players.size).map fun i =>
      s!"mode {i.val + 1} {g.playerName players[i.val]}"
    s!"{prompt}: {String.intercalate ", " names}"
  | .chooseTransformOpponent _ opponents =>
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent: {String.intercalate ", " names}"
  | .color manaLeft restriction? prompt addSpec =>
    if manaLeft > 0 then
      let suffix := match restriction? with | some u => s!" ({u.label})" | none => ""
      let opts := String.intercalate ", "
        (renderIndexed addSpec.options fun
          | ManaType.colored c => c.englishName.toLower
          | ManaType.colorless => "colorless")
      let total := manaLeft * max 1 addSpec.perPick
      s!"choose a color for {total} more mana{suffix}: {opts}"
    else prompt
  | .counterKind tid kinds .. =>
    let objName := ((g.findObject? tid).map (fun (o : GameObject) => g.nameWithToken o)).getD s!"object {tid.raw}"
    let opts := String.intercalate ", " (renderIndexed kinds CounterKind.oracleName)
    s!"choose a counter kind to remove from {objName}: {opts}, or decline"
  | .counterModify tid kinds mode =>
    let objName := ((g.findObject? tid).map (fun (o : GameObject) => g.nameWithToken o)).getD s!"object {tid.raw}"
    let opts := String.intercalate ", " (renderIndexed kinds CounterKind.oracleName)
    match mode with
    | .removeCounters lo hi chosen _ =>
      let tail := if chosen.size ≥ lo then ", or decline to finish" else ""
      s!"choose a counter to remove from {objName} ({chosen.size}/{hi}): {opts}{tail}"
    | .putAnother _ =>
      s!"choose a counter kind on {objName} to put another of: {opts}"
    | .putChoice _ =>
      s!"choose a counter kind to put on {objName}: {opts}"
    | .moveCountersTo destId kind maxCount _ _ _ _ minTotal movedSoFar =>
      let dstName := ((g.findObject? destId).map g.name).getD s!"object {destId.raw}"
      let loS := if minTotal > movedSoFar then s!"{minTotal - movedSoFar}" else "0"
      s!"choose {loS}–{maxCount} {kind.oracleName} counter(s) to move from {objName} onto {dstName} (mode <n> or decline)"
    | .moveOneAnyTo destId _ =>
      let dstName := ((g.findObject? destId).map g.name).getD s!"object {destId.raw}"
      s!"choose a counter to move from {objName} onto {dstName}: {opts}"
    | .putUpTo kind maxCount _ =>
      s!"choose 0–{maxCount} {kind.oracleName} counter(s) to put on {objName} (mode <n> or decline)"
  | .attackTarget remaining .. =>
    let atkName := match remaining[0]? with
      | some atkId => ((g.findObject? atkId).map g.name).getD s!"#{atkId.raw}"
      | none => "the attacking creature"
    s!"choose what {atkName} is attacking ({remaining.size} left): choose <id> or mode"
  | .targetChooser candidates =>
    let names := renderIndexed candidates g.playerName
    s!"choose a player to choose a target (CR 601.2c): {String.intercalate ", " names}"
  | .assistPlayer candidates =>
    let names := renderIndexed candidates g.playerName
    s!"choose another player to assist (or decline): {String.intercalate ", " names}"
  | .assistManaWindow =>
    "may activate mana abilities to assist (CR 702.132a), then pay or decline"
  | .payBlockTax _ _ tax _ _ =>
    s!"may activate mana abilities and pay \{{tax}} to block (CR 509.1e–f), then pay/accept or decline"
  | .assistPay maxGeneric =>
    s!"choose 0–{maxGeneric} generic mana to pay with assist (chooseX/mode), or decline"
  | .secretBid .. =>
    "secretly choose a number 0 or greater (chooseX/mode)"
  | .secretBidWinner tied winningBid =>
    let names := renderIndexed tied g.playerName
    s!"choose an opponent tied for highest bid ({winningBid}): {String.intercalate ", " names}"
  | .demonstrateOpponent _ opponents =>
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent to also copy the spell (demonstrate): {String.intercalate ", " names}"
  | .attachAuraToPlayer auraId opponents _ _ =>
    let aName := ((g.findObject? auraId).map g.name).getD "the Aura"
    let names := renderIndexed opponents g.playerName
    s!"choose a player to attach {aName} to: {String.intercalate ", " names}"
  | .offspring _ _ cost =>
    s!"pay offspring cost {ToOracle.toOracle {} cost}? (mode 0 = yes, mode 1 / decline = no)"
  | .flashbackCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a flashback cost (CR 702.34a): {String.intercalate ", " opts}"
  | .harmonizeCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a harmonize cost (CR 702.180a): {String.intercalate ", " opts}"
  | .sneakCost options =>
    let opts := renderIndexed options ManaCost.toNotation
    s!"choose a sneak cost (CR 702.190a): {String.intercalate ", " opts}"
  | .warpCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a warp cost (CR 702.185a): {String.intercalate ", " opts}"
  | .staticAltCost options =>
    let opts := renderIndexed options (fun o => o.cost.toNotation)
    s!"choose an alternative cost (CR 118.9a): {String.intercalate ", " opts}"
  | .blitzCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a blitz cost (CR 702.152a): {String.intercalate ", " opts}"
  | .dashCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a dash cost (CR 702.109a): {String.intercalate ", " opts}"
  | .moreThanMeetsTheEyeCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a More Than Meets the Eye cost (CR 702.162a): {String.intercalate ", " opts}"
  | .spectacleCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a spectacle cost (CR 702.137a): {String.intercalate ", " opts}"
  | .freerunningCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a freerunning cost (CR 702.173a): {String.intercalate ", " opts}"
  | .surgeCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a surge cost (CR 702.117a): {String.intercalate ", " opts}"
  | .prowlCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a prowl cost (CR 702.76a): {String.intercalate ", " opts}"
  | .mutateCost options =>
    let opts := renderIndexed options CostSpec.toNotation
    s!"choose a mutate cost (CR 702.140a): {String.intercalate ", " opts}"
  | .mutateOverOrUnder spellId targetId =>
    let sName := ((g.findObject? spellId).map g.name).getD "the mutating spell"
    let tName := ((g.findObject? targetId).map g.name).getD "the target creature"
    s!"put {sName} on top of (mode 0) or under (mode 1) {tName} (CR 702.140c)"
  | .secretChooseOpponent _ _ opponents _ =>
    let names := opponents.toList.mapIdx fun i opp => s!"{i}={g.playerName opp}"
    s!"secretly choose an opponent (mode <n>): {String.intercalate ", " names}"
  | .secretCouncilVoteOtherPlayer (isOptional := isOpt) .. =>
    let nominees := (g.apnapOrder.filter g.stillInGame).filter (· != p)
    let names := nominees.toList.mapIdx fun i opp => s!"{i}={g.playerName opp}"
    let tail := if isOpt then ", or decline" else ""
    s!"secretly vote{if isOpt then " an additional time" else ""} for another player (mode <n>): {String.intercalate ", " names}{tail}"
  | .secretCouncilVotePlayer (isOptional := isOpt) .. =>
    let nominees := g.apnapOrder.filter g.stillInGame
    let names := nominees.toList.mapIdx fun i pl => s!"{i}={g.playerName pl}"
    let tail := if isOpt then ", or decline" else ""
    s!"secretly vote{if isOpt then " an additional time" else ""} for a player (mode <n>): {String.intercalate ", " names}{tail}"
  | .seventhDoctorGuess ctrl _ _ =>
    let artCount := (g.battlefield.filter fun o => g.controlledBy o ctrl && g.isArtifact o).size
    s!"guess whether the chosen card's mana value is greater than {artCount}: 0 greater, 1 not greater"
  | .toymakerChooseNumber _ avail _ _ =>
    let opts := avail.toList.mapIdx fun i n => s!"{i}={n}"
    s!"secretly choose an unused number (mode <idx> or name <n>): {String.intercalate ", " opts}"
  | .toymakerChooseOpponent _ _ _ opponents _ =>
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent to guess for The Toymaker's Trap: {String.intercalate ", " names}"
  | .toymakerOppGuess ctrl _ _ _ =>
    s!"guess which number (1–5) {g.playerName ctrl} chose for The Toymaker's Trap (mode 0=1..4=5 or name 1..5)"
  | .chooseNamedAnchor options _ _ =>
    let labels := options.toList.mapIdx fun i nm => s!"{i}={nm}"
    s!"choose: {String.intercalate ", " labels}"
  | .susanPlaneswalkOrder .. =>
    "choose which of the top two planar cards to put on top (mode 0 or mode 1; the other goes on the bottom)"
  | .ignorePlanarDieRoll rolls remIgnores _ =>
    let desc := rolls.toList.mapIdx fun i r =>
      let lbl := if r == 1 then "planeswalk" else if r == 2 then "chaos" else "blank"
      s!"{i}={lbl}"
    s!"choose a planar die roll to ignore ({remIgnores} remaining): {String.intercalate ", " desc}"
  | .thePitTokenChoice .. =>
    "choose a token to create (mode 0 = first option, mode 1 = second option)"
  | .secretBinaryChoiceDamage _ _ optA optB .. =>
    s!"secretly choose {optA} (mode 0 / accept) or {optB} (mode 1 / decline)"
  | .extraSurveil _ baseN rem chosenExtra =>
    let b0 := rem[0]?.getD 0
    s!"look at an additional {b0} card(s) while surveilling {baseN + chosenExtra} (accept/mode 1 or decline/mode 0)"
  | .chooseCommanderColor cmdId _ =>
    let nm := ((g.findObject? cmdId).map g.name).getD "commander"
    s!"choose a color for {nm} before the game begins (CR 105.4): 0 white, 1 blue, 2 black, 3 red, 4 green"
  | .plotCost cardId options =>
    let cName := ((g.findObject? cardId).map g.name).getD "the card"
    let opts := renderIndexed options fun (mc, life) =>
      if life > 0 then s!"{mc.toNotation} + pay {life} life" else mc.toNotation
    s!"choose a plot cost for {cName} (CR 702.170a): {String.intercalate ", " opts}"
  | .graveyardCastPermission options =>
    let describe : GyCastOption → String
      | .normalStatic => "cast normally from graveyard"
      | .oneShotStatic .. => "cast from graveyard (one-shot permission)"
      | .flashback cs => s!"flashback {CostSpec.toNotation cs}"
      | .harmonize cs => s!"harmonize {CostSpec.toNotation cs}"
      | .escape cs => s!"escape {CostSpec.toNotation cs}"
      | .mayhem cs => s!"mayhem {CostSpec.toNotation cs}"
      | .selfGraveyardExtra cs => s!"cast from graveyard (+ {CostSpec.toNotation cs})"
      | .selfGraveyardAlt cs => s!"cast from graveyard ({CostSpec.toNotation cs})"
      | .warp cs => s!"warp {CostSpec.toNotation cs}"
      | .blitz cs => s!"blitz {CostSpec.toNotation cs}"
      | .bestow cs => s!"bestow {CostSpec.toNotation cs}"
      | .disturb cs => s!"disturb {CostSpec.toNotation cs}"
      | .jumpStart => "jump-start (discard a card, exile when leaving stack)"
    let opts := renderIndexed options describe
    s!"choose how to cast from graveyard (CR 601.2b): {String.intercalate ", " opts}"
  | .payLifeAmount maxLife prompt =>
    s!"{prompt} (0–{maxLife}, chooseX/mode or decline)"
  | .payPlayerCounters _ minAmt maxAmt prompt =>
    s!"{prompt} ({minAmt}–{maxAmt}, chooseX/mode or decline)"
  | .payManaX _ prompt _ _ =>
    s!"{prompt}"
  | .collectEvidenceX _ prompt =>
    s!"{prompt}"
  | .numberRange lo hi prompt =>
    s!"{prompt} ({lo}–{hi}, mode <n>)"
  | .entwine cost =>
    s!"pay entwine {CostSpec.toNotation cost} to choose all modes (CR 702.42a, accept/mode 0, or decline/mode 1)"
  | .buyback cost =>
    s!"pay buyback {CostSpec.toNotation cost} to return this spell to its owner's hand as it resolves (CR 702.27a, accept/mode 0, or decline/mode 1)"
  | .chooseNamedCopyCard _ options =>
    let names := renderIndexed options (fun c => c.toCardDef.name)
    s!"choose a card name to copy: {String.intercalate ", " names}"
  | .cardName _ prompt _ _ _ _ =>
    s!"{prompt} (name <card>)"
  | .tapOrUntap _ _ prompt =>
    s!"{prompt} (mode 0 = tap, mode 1 = untap)"
  | .searchHandOrGraveyard .. =>
    "put searched card into your hand (mode 0) or graveyard (mode 1)"
  | .searchHandOrBattlefield _ tapped .. =>
    s!"put searched card into your hand (mode 0) or onto the battlefield{if tapped then " tapped" else ""} (mode 1)"
  | .eachMayDiscardHandAndDraw drawCount .. =>
    s!"may discard your hand and draw {drawCount} cards (accept/mode 0, or decline/mode 1)"
  | .drawUpTo maxCards _ _ prompt =>
    s!"{prompt} (0–{maxCards}, mode <n> or decline)"
  | .optionalBehold quality =>
    s!"may behold a {quality} as an additional cost (accept/mode 0, or decline/mode 1)"
  | .optionalBlight amount =>
    s!"may blight {amount} as an additional cost (accept/mode 0, or decline/mode 1)"
  | .optionalWaterbend wbMc =>
    s!"may waterbend {wbMc} as an additional cost (accept/mode 0, or decline/mode 1)"
  | .optionalCollectEvidence amount =>
    s!"may collect evidence {amount} as an additional cost (accept/mode 0, or decline/mode 1)"
  | .distributeCounters kind remaining candidates _ _ =>
    let names := renderIndexed candidates fun oid =>
      ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
    s!"distribute {remaining} {kind.oracleName} counter(s): {String.intercalate ", " names}"
  | .damageRecipient candidates _ _ amount _ _ =>
    let names := renderIndexed candidates fun
      | .player pid => g.playerName pid
      | .permanent oid => ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
      | .card oid => ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
    s!"choose recipient for {amount} damage: {String.intercalate ", " names}"
  | .divideDamageAtResolution srcId _ remaining candidates _ _ =>
    let srcName := ((g.findObject? srcId).map g.name).getD s!"#{srcId.raw}"
    let names := renderIndexed candidates fun oid =>
      ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
    s!"divide {remaining} damage from {srcName}: {String.intercalate ", " names}"
  | .optionalChooseTypeBehold count =>
    s!"may choose a creature type and behold {count} creatures of that type (name <type>, or decline)"
  | .miracleReveal cardId cost =>
    let nm := ((g.findObject? cardId).map g.name).getD "drawn card"
    s!"may reveal {nm} for miracle {cost.toNotation} (accept/mode 0, or decline/mode 1)"
  | .removeCountersAmong options chosen _ maxCount? exactCount =>
    let opts := renderIndexed options fun (oid, k) =>
      let nm := ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
      s!"{k.oracleName} on {nm}"
    let countS := match maxCount? with
      | some m => s!"{chosen.size}/{m} chosen"
      | none => s!"{chosen.size} chosen"
    let tail := if exactCount then "" else ", or decline to finish"
    s!"choose a counter to remove ({countS}): {String.intercalate ", " opts}{tail}"
  | .clashOpponent _ opponents _ =>
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent to clash with (CR 701.30b): {String.intercalate ", " names}"
  | .fatesealOpponent _ opponents amount =>
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent to fateseal {amount} (CR 701.29a): {String.intercalate ", " names}"
  | .clashPlacement remaining .. =>
    let nm := match remaining[0]? with
      | some (_, cid) => ((g.findObject? cid).map g.name).getD "revealed card"
      | none => "revealed card"
    s!"clash (CR 701.30a): leave {nm} on top (mode 0 / decline) or put on bottom (mode 1 / accept)"
  | .muldrothaType options =>
    let names := renderIndexed options fun (_, ct) => ct.englishName
    s!"choose which permanent type to cast this spell as: {String.intercalate ", " names}"
  | .auguryType options =>
    let names := renderIndexed options fun (_, ct) => ct.englishName
    s!"choose which nonland card type to cast this spell as: {String.intercalate ", " names}"
  | .redistributeLife tgtP available _ _ _ =>
    let opts := renderIndexed available fun (donorId, life) => s!"{g.playerName donorId}'s {life}"
    s!"redistribute life totals (CR 119.5): choose which life total {g.playerName tgtP} gets: {String.intercalate ", " opts}"
  | .endure targetId _ amt _ =>
    let nm := ((g.findObject? targetId).map g.name).getD "permanent"
    s!"endure {amt} (CR 701.63a): put {amt} +1/+1 counter(s) on {nm} (mode 0 / accept) or create a {amt}/{amt} white Spirit token (mode 1 / decline)"
  | .emergeCost options =>
    let opts := renderIndexed options fun opt => KeywordAbility.toOracleStr {} opt.toKeywordAbility
    s!"choose an emerge cost (CR 702.119): {String.intercalate ", " opts}"
  | .madnessCost cardId options _ _ =>
    let nm := ((g.findObject? cardId).map g.name).getD "exiled card"
    let opts := renderIndexed options CostSpec.toNotation
    s!"cast {nm} for its madness cost (CR 702.35a): {String.intercalate ", " opts}, or decline"
  | .spliceCards candidates _ =>
    let opts := renderIndexed candidates fun (cid, cs) =>
      let nm := ((g.findObject? cid).map g.name).getD s!"#{cid.raw}"
      s!"{nm} ({CostSpec.toNotation cs})"
    s!"may splice a card from hand (CR 702.47a): {String.intercalate ", " opts}, or decline"
  | .siegeProtector battleId opponents _ =>
    let nm := ((g.findObject? battleId).map g.name).getD "Siege"
    let names := renderIndexed opponents g.playerName
    s!"choose an opponent to protect {nm} (CR 310.12a / 704.5x–y): {String.intercalate ", " names}"

@[noinline] private def resolutionChoiceHeaderText (g : Game) (viewer : Option PlayerId)
    (p : PlayerId) (choice : ResolutionChoice) : String :=
  match choice with
  -- 1. chooseBool
  | .chooseBool prompt _ _ _ kind _ guard =>
    match kind with
    | .maySearch _ _ kind searchZones =>
      if searchZones.contains .hand then
        s!"may search library as well as hand for {kind}: accept, or decline for hand only"
      else if searchZones.contains .graveyard then
        s!"may search library as well as graveyard for {kind}: accept, or decline for graveyard only"
      else
        s!"may search for {kind}: accept, or decline"
    | .beginOnBattlefield ids =>
      s!"may begin the game with it on the battlefield ({ids.size} left): accept, or decline"
    | .optionalBottom _ _ =>
      if canSeeScry g viewer p then prompt
      else "may put the top card of their library on the bottom of their library"
    | _ =>
      match guard.hiddenPrompt? with
      | some hidden => if canSeeScry g viewer p then prompt else hidden
      | none => prompt
  -- 2. chooseObjects
  | .chooseObjects spec =>
    match spec.searchDisplay? with
    | some sdi =>
      let eligible := g.liveObjectCandidates p spec
      let count := match spec.policy with | .range _ hi _ _ => hi | _ => 1
      let kind := sdi.kind
      if !sdi.shufflesLibrary && sdi.zones == #[ZoneKind.hand] then
        if canSeeSearch g viewer p then
          s!"search hand for {kind}: choose up to {count} of {eligible.size} card(s), or decline to find nothing"
        else
          s!"searching hand for {kind}"
      else if !sdi.shufflesLibrary && sdi.zones == #[ZoneKind.graveyard] then
        s!"search graveyard for {kind}: choose up to {count} of {eligible.size} card(s), or decline to find nothing"
      else if !sdi.shufflesLibrary && sdi.zones == #[ZoneKind.outside] then
        if viewer == none || viewer == some p then
          s!"search outside the game for {kind}: choose up to {count} of {eligible.size} card(s), or decline to find nothing"
        else
          s!"searching outside the game for {kind}"
      else if canSeeSearch g viewer p then
        if eligible.isEmpty then
          s!"search for {kind}: no matching cards (decline to finish and shuffle)"
        else if sdi.distinctNames && count > 1 then
          s!"search for {kind}: choose up to {count} of {eligible.size} card(s) with different names, or decline to find nothing"
        else
          s!"search for {kind}: choose up to {count} of {eligible.size} card(s), or decline to find nothing"
      else
        s!"searching library for {kind}"
    | none => spec.prompt
  -- 3. orderObjects
  | .orderObjects ids _ prompt onTop copyOrder? =>
    if copyOrder?.isSome then
      s!"{prompt}: choose <id> ... with the last target resolving first"
    else if onTop then
      s!"put {ids.size} card(s) on top in any order: choose <id> ... with the last card on top"
    else
      s!"put {ids.size} card(s) on the bottom in any order: choose <id> ... with the first card on the bottom"
  -- 4. chooseOption
  | .chooseOption kind =>
    chooseOptionHeaderText g p kind
  -- 5. castDuringResolution
  | .castDuringResolution spec =>
    if spec.isLookedLibrary then
      s!"may cast a looked-at spell (mana value ≤ {spec.maxManaValue?.getD 0})"
    else spec.prompt
  -- 6. retargetStackObjects
  | .retargetStackObjects targets slotIdx _ strictErrors mustChange =>
    if mustChange then
      "must choose a new target for the spell: choose <id> or mode <player>"
    else if !strictErrors then
      "may choose a new target for the spell: choose <id>, or decline to keep it"
    else if slotIdx == 0 then
      s!"choose a new target for the copy ({targets.size} left): choose <id>, or decline to keep it"
    else
      s!"choose a new target for slot {slotIdx + 1} of the copy ({targets.size} left): choose <id>, or decline to keep it"
  -- 7. payProposalCost
  | .payProposalCost _ kind =>
    match kind with
    | .costPicks picks paid =>
      let w := (picks[0]?.map CostPick.phrase).getD "pay the cost"
      let cancel := if paid then "" else ", or decline to cancel"
      s!"choose what to {w}: choose <id> ...{cancel}"
    | .counterKinds _ paid tid kinds .. =>
      let objName := ((g.findObject? tid).map (fun (o : GameObject) => g.nameWithToken o)).getD s!"object {tid.raw}"
      let opts := String.intercalate ", " (renderIndexed kinds CounterKind.oracleName)
      let cancel := if paid then "" else ", or decline to cancel"
      s!"choose a counter kind to remove from {objName}: {opts}{cancel}"
    | .crew _ n => s!"choose creatures with total power {n} to crew: choose <id> ..., or decline"
    | .zemoBoastExile _ =>
      "exile black cards with 15+ black mana symbols from your graveyard: choose <id> ..., or decline"
    | .teamworkCreatures need => s!"tap creatures for teamwork {need} (CR 702.194)"
    | .sacrificeArtifactOrCreature => "sacrifice a creature or artifact"
    | .discardCard filter? =>
      match filter? with
      | some (.hasType .land) => "discard a land card as an additional cost"
      | _ => "discard a card as an additional cost"
    | .beholdQuality quality _ =>
      s!"behold a {quality} (choose a {quality} you control or reveal a {quality} card from your hand)"
    | .delve maxCards =>
      s!"exile up to {maxCards} card(s) from your graveyard for delve: choose <id> ..., or decline"
    | .waterbend maxTaps =>
      s!"tap up to {maxTaps} untapped artifact(s)/creature(s) for waterbend: choose <id> ..., or decline"
    | .harmonizeTap =>
      "may tap an untapped creature you control to reduce the harmonize cost (CR 702.180a): choose <id>, or decline"
    | .havePlayerGainLife amt opponents =>
      let names := renderIndexed opponents g.playerName
      s!"choose an opponent to gain {amt} life: {String.intercalate ", " names}"
  -- 8. chooseEnteringAttackTarget
  | .chooseEnteringAttackTarget remaining _ _ =>
    let options := match remaining[0]? with | some item => item.options | none => #[]
    let names := renderIndexed options fun
      | AttackTarget.player pid => g.playerName pid
      | AttackTarget.planeswalker oid | AttackTarget.battle oid =>
        let nm := ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
        s!"{nm} (#{oid.raw})"
    s!"choose what it enters attacking ({remaining.size} left): {String.intercalate ", " names}"

@[noinline] private def chooseReplacementHeaderTag (g : Game) (p : PlayerId)
    (choices : Array ReplacementId) : String :=
  let who := g.playerName p
  let alreadyTapped := enteringAlreadyTapped g
  let modeRange := if choices.isEmpty then "0 choices" else s!"mode 1–{choices.size}"
  if let some n := choices.findSome? (fun (c : ReplacementId) =>
      match c.kind with | .entersUntappedPayLife n => some n | _ => none) then
    if alreadyTapped then
      s!" [pay {n} life (accept; still enters tapped), or decline ({who})]"
    else
      s!" [pay {n} life (accept), or it enters tapped (decline) ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersTappedDeclineBehold) then
    if alreadyTapped then
      s!" [may behold (choose <id> / accept; still enters tapped), or decline ({who})]"
    else
      s!" [may behold (choose <id> / accept), or it enters tapped (decline) ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersTappedDeclineRevealHand) then
    if alreadyTapped then
      s!" [may reveal a matching card from hand (choose <id> / accept; still enters tapped), or decline ({who})]"
    else
      s!" [may reveal a matching card from hand (choose <id> / accept), or it enters tapped (decline) ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.declineMayEnterTappedGetCounters) then
    s!" [may enter tapped (accept), or decline ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.declineEntersAsCopy) then
    if choices.any (fun c => match c.kind with | .entersAsCopyCreatureUntilEot _ => true | _ => false) then
      s!" [may enter as a copy of a creature until end of turn (choose <id> / accept), or decline ({who})]"
    else
      s!" [may enter as a copy (choose <id> / accept), or decline ({who})]"
  else if choices.any (fun c => match c.kind with | .entersTappedAndAttacking (some _) => true | _ => false) then
    s!" [choose who/what the entering creature is attacking ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseColor _ => true | _ => false) then
    let opts := (List.finRange choices.size).filterMap fun i =>
      match choices[i.val].kind with
      | .asEntersChooseColor col => some s!"mode {i.val + 1} {col.englishName.toLower}"
      | _ => none
    s!" [choose a color as it enters: {String.intercalate ", " opts} ({who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseTwoColors _ _ => true | _ => false) then
    s!" [choose two colors as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersBuddyList _ => true | _ => false) then
    let opts := (List.finRange choices.size).filterMap fun i =>
      match choices[i.val].kind with
      | .asEntersBuddyList sub => some s!"mode {i.val + 1} {sub.englishName}"
      | _ => none
    s!" [choose a creature type to write on your buddy list as it enters: {String.intercalate ", " opts} ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersChooseCreatureTypePrompt) then
    s!" [choose a creature type as it enters: name <type> ({who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseCreatureType _ => true | _ => false) then
    let opts := (List.finRange choices.size).filterMap fun i =>
      match choices[i.val].kind with
      | .asEntersChooseCreatureType sub => some s!"mode {i.val + 1} {sub.englishName}"
      | _ => none
    s!" [choose a creature type as it enters: {String.intercalate ", " opts} ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersChoosePlaneswalkerTypePrompt) then
    s!" [choose a planeswalker type as it enters: name <type> ({who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChoosePlaneswalkerType _ => true | _ => false) then
    let opts := (List.finRange choices.size).filterMap fun i =>
      match choices[i.val].kind with
      | .asEntersChoosePlaneswalkerType sub => some s!"mode {i.val + 1} {sub.englishName}"
      | _ => none
    s!" [choose a planeswalker type as it enters: {String.intercalate ", " opts} ({who})]"
  else if choices.any (fun (c : ReplacementId) => match c.kind with | .devourDone _ => true | _ => false) then
    s!" [sacrifice a creature to devour (choose <id>), or decline to finish ({who})]"
  else if choices.any (fun (c : ReplacementId) => match c.kind with | .unleashDecline _ => true | _ => false) then
    s!" [enter with a +1/+1 counter (unleash) (accept), or decline ({who})]"
  else if choices.any (fun (c : ReplacementId) => match c.kind with | .amplifyDone _ => true | _ => false) then
    s!" [reveal a matching card from hand for amplify (choose <id>), or decline to finish ({who})]"
  else if choices.any (fun (c : ReplacementId) => match c.kind with | .entersRemovingAllCounters ids => ids.isEmpty | _ => false) then
    s!" [remove all counters from a permanent (choose <id>), or decline to finish ({who})]"
  else if choices.any (fun (c : ReplacementId) => match c.kind with | .entersExilingCardsForCounters ids => ids.isEmpty | _ => false) then
    s!" [exile a card as it enters (choose <id>), or decline to finish ({who})]"
  else if choices.any (fun (c : ReplacementId) => match c.kind with | .entersDiscardingForKeywordCounters ids => ids.isEmpty | _ => false) then
    s!" [discard a matching card as it enters (choose <id>), or decline to finish ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.declineAsEntersBounceForCounters) then
    s!" [may return a permanent to its owner's hand as it enters (choose <id>), or decline ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersChooseCardNamePrompt) then
    s!" [name a nonland card as it enters: name <card name> ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersChooseAnyCardNamePrompt) then
    s!" [name a card as it enters: name <card name> ({who})]"
  else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersPayLifePrompt) then
    s!" [pay any amount of life as it enters: x <amount> ({who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseOdd _ => true | _ => false) then
    s!" [choose even (mode 1) or odd (mode 2) as it enters ({who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseNumber _ => true | _ => false) then
    s!" [choose a number as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChoosePtAndKeyword _ => true | _ => false) then
    let opts := (List.finRange choices.size).map fun i =>
      s!"mode {i.val + 1} {describeReplacementChoice g choices choices[i.val]}"
    s!" [choose base P/T and keyword as it enters: {String.intercalate ", " opts} ({who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseCardType _ => true | _ => false) then
    s!" [choose a card type as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseBasicLandType _ => true | _ => false) then
    s!" [choose a basic land type as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseAnchor _ => true | _ => false) then
    let opts := (List.finRange choices.size).filterMap fun i =>
      match choices[i.val].kind with
      | .asEntersChooseAnchor anch => some s!"{anch} (mode {i.val + 1})"
      | _ => none
    s!" [choose {String.intercalate " or " opts} as it enters ({who})]"
  else if choices.any (fun c => match c.kind with | .entersWithSagaLoreChoice _ => true | _ => false) then
    let opts := (List.finRange choices.size).filterMap fun i =>
      match choices[i.val].kind with
      | .entersWithSagaLoreChoice n => some s!"chapter {n} (mode {i.val + 1})"
      | _ => none
    s!" [read ahead: choose starting chapter: {String.intercalate ", " opts} ({who})]"
  else if choices.any (fun c => match c.kind with | .riotPlusOneCounter _ | .riotHaste _ => true | _ => false) then
    s!" [choose riot option ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .entersWithChosenCounter .. => true | _ => false) then
    s!" [choose a counter as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChooseProtector _ => true | _ => false) then
    s!" [choose a protector as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersChoosePlayer _ => true | _ => false) then
    s!" [choose a player as it enters ({modeRange}, {who})]"
  else if choices.any (fun c => match c.kind with | .asEntersAttachAura _ => true | _ => false) then
    s!" [choose what to attach it to (choose <id> / {modeRange}, {who})]"
  else if choices.any (fun c => c.kind == .declineReplaceTokens) then
    s!" [may replace the created tokens (accept), or decline ({who})]"
  else
    s!" [choose which replacement effect applies next ({modeRange}, CR 616.1, {who})]"

/-- Proposed spell name, active kicker cost (`CostSpec` + `xCantBeZero`),
and `(index, total)` when multiple distinct kicker costs exist (CR 702.33a–b).
Includes origin-zone Layer-6 keyword grants via `proposedSpellKeywords`. -/
private def proposedKickerInfo (g : Game) :
    Option String × Option (CostSpec × Bool) × Nat × Nat :=
  match g.proposedSpell with
  | none => (none, none, 0, 0)
  | some prop =>
    let face :=
      match g.findObject? prop.spellId with
      | some o => { g.baseCard o with keywords := g.proposedSpellKeywords prop o }
      | none => g.baseCard prop.original
    let kickers : Array (CostSpec × Bool) := face.keywords.filterMap fun
      | .kicker cs xnz => some (cs, xnz)
      | _ => none
    (some face.name, kickers[prop.kickerNextIdx]?, prop.kickerNextIdx, kickers.size)

/-- Proposed spell name and multikicker `CostSpec` (CR 702.33c), including
origin-zone Layer-6 keyword grants via `proposedSpellKeywords`. -/
private def proposedMultikickerInfo (g : Game) : Option String × Option CostSpec :=
  match g.proposedSpell with
  | none => (none, none)
  | some prop =>
    let face :=
      match g.findObject? prop.spellId with
      | some o => { g.baseCard o with keywords := g.proposedSpellKeywords prop o }
      | none => g.baseCard prop.original
    let mk? := face.keywords.findSome? fun
      | .multikicker cs => some cs
      | _ => none
    (some face.name, mk?)

/-- Format a kicker or multikicker `CostSpec` as an action phrase (e.g.
`"pay {1}{W}"`, `"sacrifice an artifact or creature"`, or
`"pay {X} (X can't be 0)"`), or `none` when empty. -/
private def kickerCostActionPhrase? (cost : CostSpec) (xCantBeZero : Bool := false) :
    Option String :=
  let base? :=
    if cost.isManaOnly && !cost.isEmpty then
      some s!"pay {cost.manaCost}"
    else
      let phrase := cost.toInlinePhrase
      if phrase.isEmpty then none
      else if phrase.startsWith "{" then some s!"pay {phrase}"
      else some phrase
  base?.map fun base => if xCantBeZero then s!"{base} (X can't be 0)" else base

/-- Short label for a kicker or multikicker `CostSpec` in a prompt title (e.g.
`"{1}{W}"`, `"sacrifice an artifact or creature"`, or `"{X} (X can't be 0)"`). -/
private def kickerCostLabel? (cost : CostSpec) (xCantBeZero : Bool := false) :
    Option String :=
  let base? :=
    if cost.isManaOnly && !cost.isEmpty then some (toString cost.manaCost)
    else
      let phrase := cost.toInlinePhrase
      if phrase.isEmpty then none else some phrase
  base?.map fun base => if xCantBeZero then s!"{base} (X can't be 0)" else base

@[noinline] private def pendingHeaderTag (g : Game) (viewer : Option PlayerId) : String :=
  match g.pending with
  | .none => ""
  | .declareAttackers => " [declare attackers]"
  | .declareBlockers => " [declare blockers]"
  | .activateManaAbilities _ =>
    match pendingCostNotation g with
    | some cost => s!" [activate mana abilities (CR 601.2g); cost {cost}]"
    | none => " [activate mana abilities (CR 601.2g)]"
  | .chooseMode p =>
    s!" [choose a mode (CR 601.2b, {g.playerName p})]"
  | .chooseX p =>
    s!" [choose a value for X (CR 107.3a / 601.2b, {g.playerName p})]"
  | .chooseTargets p =>
    chooseTargetsPending g p
  | .declareMulligan p =>
    s!" [mulligan: {g.playerName p} may keep or mulligan (CR 103.5)]"
  | .putOnBottom p n =>
    let cards := if n == 1 then "1 card" else s!"{n} cards"
    s!" [mulligan: {g.playerName p} puts {cards} on the bottom (CR 103.5)]"
  | .scry p n _ =>
    s!" [scry {n} ({g.playerName p})]"
  | .surveil p n _ =>
    s!" [surveil {n} ({g.playerName p})]"
  | .fateseal p opp n _ =>
    s!" [fateseal {n} ({g.playerName p} -> {g.playerName opp})]"
  | .chooseAdditionalCost p =>
    s!" [choose an additional cost (CR 601.2b, {g.playerName p})]"
  | .assignCombatDamage p true =>
    s!" [assign combat damage (CR 510.1c, {g.playerName p})]"
  | .assignCombatDamage p false =>
    s!" [assign combat damage (CR 510.1d, {g.playerName p})]"
  | .chooseLegend p name _ =>
    s!" [legend rule: {g.playerName p} keeps one {name} (CR 704.5j)]"
  | .chooseTriggerToStack p =>
    s!" [choose trigger order (CR 603.3b, {g.playerName p})]"
  | .payWard p _ cost chosen =>
    let who := g.playerName p
    match cost.soleGenericMana? with
    | some n =>
      s!" [pay \{{n}} or let the spell be countered (ward, {who})]"
    | none =>
      if cost == CostSpec.sacrificeLegendaryArtifactOrCreature then
        s!" [sacrifice a legendary artifact or creature or let the spell be countered (ward, {who})]"
      else
        match cost.items.toList with
        | [.sacrifice (.count (.const n)) (.filter .anyObject)] =>
          let need := if n > 0 then n.toNat else 1
          let paid := chosen.size
          let left := need - paid
          if paid == 0 then
            s!" [sacrifice {left} permanents or let the spell be countered (ward, {who})]"
          else
            s!" [sacrifice {left} more permanent(s) (ward, {who})]"
        | [.mana m] =>
          s!" [pay {m} or let the spell be countered (ward, {who})]"
        | _ =>
          s!" [{cost.toInlinePhrase} or let the spell be countered (ward, {who})]"
  | .chooseAlternativeCast p choice =>
    let label :=
      match choice with
      | .morph => "morph (CR 702.37)"
      | .impending => "impending (CR 702.176)"
      | .costSpec => "alternative cost (CR 118.9a)"
      | .evoke => "evoke (CR 702.74)"
      | .escape => "escape (CR 702.138)"
      | .overload => "overload (CR 702.96)"
      | .cleave => "cleave (CR 702.148)"
      | .freeColorless => "alternative {0} cost (CR 118.9a)"
      | .webSlinging => "web-slinging (CR 702.188)"
      | .mayhem => "mayhem (CR 702.187)"
      | .bestow => "bestow (CR 702.103)"
      | .warp => "warp (CR 702.185)"
      | .blitz => "blitz (CR 702.152)"
      | .dash => "dash (CR 702.109)"
      | .spectacle => "spectacle (CR 702.137)"
      | .freerunning => "freerunning (CR 702.173)"
      | .mutate => "mutate (CR 702.140)"
      | .surge => "surge (CR 702.117)"
      | .prowl => "prowl (CR 702.76)"
      | .emerge => "emerge (CR 702.119)"
      | .disturb => "disturb (CR 702.146)"
      | .moreThanMeetsTheEye => "More Than Meets the Eye (CR 702.162)"
    s!" [announce {label} (alt or decline, {g.playerName p})]"
  | .chooseKicker p =>
    let (_, _, idx, total) := proposedKickerInfo g
    if total > 1 && idx < total then
      s!" [announce kicker {idx + 1} of {total} (kick or decline, CR 702.33b, {g.playerName p})]"
    else
      s!" [announce kicker (kick or decline, CR 702.33, {g.playerName p})]"
  | .chooseRepeatableCost p tag =>
    match tag with
    | .multikicker =>
      s!" [announce multikicker (kick <n> or decline, CR 702.33c, {g.playerName p})]"
    | .squad =>
      s!" [announce squad (squad <n> or decline, CR 702.157, {g.playerName p})]"
    | .replicate =>
      s!" [announce replicate (replicate <n> or decline, CR 702.56, {g.playerName p})]"
    | _ =>
      s!" [announce additional cost (repeat <n> or decline, {g.playerName p})]"
  | .chooseGift p =>
    let opps := g.livingOpponents p
    let cmdHint :=
      if opps.isEmpty then "decline"
      else
        let giftOpts := String.intercalate ", " (opps.toList.map fun opp => s!"gift {opp.name}")
        s!"{giftOpts}, or decline"
    s!" [announce gift ({cmdHint}, CR 702.174, {g.playerName p})]"
  | .chooseTeamwork p =>
    s!" [announce teamwork (teamwork or decline, CR 702.194, {g.playerName p})]"
  | .chooseProliferate p n =>
    s!" [proliferate ({n} more, CR 701.34, {g.playerName p})]"
  | .chooseTimeTravel p n =>
    s!" [time travel ({n} more, CR 701.56, {g.playerName p})]"
  | .resolutionChoice p choice =>
    let who := g.playerName p
    let what := resolutionChoiceHeaderText g viewer p choice
    s!" [{what} ({who})]"
  | .resolveRandom req =>
    match req with
    | .shuffleLibrary p =>
      s!" [shuffle {g.playerName p}'s library (--norandom)]"
    | .orderInto _ dest _ cloak? =>
      if cloak?.isSome then
        " [supply a random order to cloak face down (--norandom)]"
      else
        let destName :=
          match dest with
          | .library p => s!"{g.playerName p}'s library"
          | .hand p => s!"{g.playerName p}'s hand"
          | .graveyard p => s!"{g.playerName p}'s graveyard"
          | .battlefield => "the battlefield"
          | .stack => "the stack"
          | .exile => "exile"
          | .command => "command"
          | .ante => "ante"
          | .outside p => s!"{g.playerName p}'s cards outside the game"
        s!" [supply a random order into {destName} (--norandom)]"
    | .chooseObject _ =>
      " [pick the randomly chosen object (--norandom)]"
    | .chooseIndex n =>
      if n == 2 then " [coin toss (--norandom)]"
      else s!" [random index 0..{n - 1} (--norandom)]"
  | .chooseReplacement p choices =>
    chooseReplacementHeaderTag g p choices

def header (g : Game) (viewer : Option PlayerId := none) : String :=
  let viewTag :=
    match viewer with
    | none => ""
    | some p => s!" [{g.playerName p}'s view]"
  let pending := pendingHeaderTag g viewer
  let result :=
    match g.result with
    | none => ""
    | some (.won p) => s!"  RESULT: {g.playerName p} wins"
    | some .draw => "  RESULT: draw"
  if g.openingHandsPending then
    s!"Opening hands{viewTag}{pending}{result}"
  else
    s!"Turn {g.turnNumber} · {g.step} · priority: {g.playerName g.priority}{viewTag}{pending}{result}"

/-- True when `viewer` is permitted to see the face of an exiled object `o`
(CR 406.3 / 702.143a / 724.4). Face-up exiled cards are visible to everyone;
face-down exiled cards are hidden from every player (including their owner)
unless an instruction allows `viewer` to look at them (Foretell `foretoldBy`,
an active `.playFromExile` permission with `mayLookAt` / `faceDown`, or a
recorded `PlayerEvent.lookedAt` for `o`), and only while the authorized player
remains in the game. -/
def canSeeExiledObject (g : Game) (o : GameObject) (viewer : Option PlayerId) : Bool :=
  match viewer with
  | none => true
  | some vp =>
    if !o.status.faceDown then true
    else
      let canLookAs (p : PlayerId) : Bool :=
        g.stillInGame p && (vp == p || g.controllingPlayerOf? p == some vp)
      let byForetell :=
        match o.status.foretoldBy with
        | some fp => canLookAs fp
        | none => false
      let byPlayPerm :=
        (g.activePlayPermissions o).any (fun pm =>
          (pm.mayLookAt || pm.faceDown) && canLookAs pm.player) ||
        (g.playPermissionEntriesOf o.id).any fun (_, grantee, pm, _) =>
          pm.prepareSource.isNone && (pm.mayLookAt || pm.faceDown) && canLookAs grantee
      let byLookedAt :=
        g.events.any fun ev =>
          match ev.change with
          | .rules (.player (.lookedAt p ids)) => ids.contains o.id && canLookAs p
          | _ => false
      byForetell || byPlayPerm || byLookedAt

/-- True when a `ResolutionChoice.chooseObjects` prompt presents cards that were
already revealed to all players (CR 701.16a), so every viewer may see them even
while they sit in a hidden zone such as `Zone.outside` or `Zone.library`. -/
def isRevealedObjectChoice (spec : ObjectChoiceSpec) : Bool :=
  match spec.action with
  | .extrapolatePick _
  | .finishSearchOppHand ..
  | .finishSearchOppDest ..
  | .discardFromRevealedHand ..
  | .exileOnePerControlledColor ..
  | .takeOnePerCardType ..
  | .takeOnePerExactColorPair .. => true
  | _ => false

/-- True when `viewer` may see the candidate objects in `live` for `chooser`'s
pending object choice (CR 400.2, 406.3, 701.16a, 724.4, 724.5b). -/
def canSeeObjectChoice (g : Game) (viewer : Option PlayerId) (chooser : PlayerId)
    (spec : ObjectChoiceSpec) (live : Array ObjectId) : Bool :=
  match viewer with
  | none => true
  | some vp =>
    if isRevealedObjectChoice spec then true
    else if vp == chooser then true
    else if g.controllingPlayerOf? chooser == some vp then
      live.all fun id =>
        match g.findObject? id with
        | some o => match o.zone with | .outside owner => owner == vp | _ => true
        | none => true
    else
      live.all fun id =>
        match g.findObject? id with
        | none => true
        | some o =>
          match o.zone with
          | .exile => canSeeExiledObject g o (some vp)
          | .hand owner =>
            canSeeZoneFaces (some vp) (.hand owner) ||
              g.handRevealedThisTurn owner ||
              g.isIndividuallyRevealedInHand o.id ||
              g.controllingPlayerOf? owner == some vp
          | z => canSeeZoneFaces (some vp) z

/-- True when `viewer` may see the cards `chooser` is ordering (CR 400.2, 724.4). -/
def canSeeOrderObjects (g : Game) (viewer : Option PlayerId) (chooser : PlayerId)
    (live : Array ObjectId) : Bool :=
  match viewer with
  | none => true
  | some vp =>
    if vp == chooser || g.controllingPlayerOf? chooser == some vp then true
    else
      live.all fun id =>
        match g.findObject? id with
        | none => true
        | some o =>
          match o.zone with
          | .exile => canSeeExiledObject g o (some vp)
          | .hand owner =>
            canSeeZoneFaces (some vp) (.hand owner) ||
              g.handRevealedThisTurn owner ||
              g.isIndividuallyRevealedInHand o.id ||
              g.controllingPlayerOf? owner == some vp
          | z => canSeeZoneFaces (some vp) z

/-- One candidate object line for a pending object-choice or ordering prompt. -/
def objectChoiceCandidateLine (g : Game) (id : ObjectId) : String :=
  match g.findObject? id with
  | none => s!"{id} (missing)"
  | some o =>
    match o.zone with
    | .battlefield => objectLine g o
    | .exile => exileLine g o
    | .stack =>
      match g.stack.find? (fun e => e.objectId == o.id) with
      | some e => stackObjectLine g e true
      | none => s!"{o.id} {g.nameWithToken o}{stackCreatureStats g o}{stackFaceExtras g o}{kickerClause g o}{giftClause g o}{sourceClause g o}"
    | _ => handLine g id

/-- Command hint for a pending `ResolutionChoice.chooseObjects` prompt. -/
def objectChoiceHint (spec : ObjectChoiceSpec) (liveCount : Nat) : String :=
  let formatRange (lo hi : Nat) (canDecline : Bool) (quals : List String) : String :=
    let effMin := Nat.min lo liveCount
    let effMax := Nat.min hi liveCount
    let qStr := String.intercalate ", " quals
    if effMax == 0 then
      if canDecline then "decline" else "choose <id>"
    else
      let base :=
        if effMin == 1 && effMax == 1 then
          if qStr.isEmpty then "choose <id>" else s!"choose <id> ({qStr})"
        else if effMin == effMax && effMin > 1 then
          let ids := if effMin == 2 then "<id> <id>" else "<id>..."
          let detail := if qStr.isEmpty then s!"{effMin}" else s!"{effMin} {qStr}"
          s!"choose {ids} ({detail})"
        else if effMin == 0 && effMax == 1 then
          if qStr.isEmpty then "choose <id>" else s!"choose <id> ({qStr})"
        else if effMin == 0 then
          let detail := if qStr.isEmpty then s!"up to {effMax}" else s!"up to {effMax} {qStr}"
          s!"choose <id>... ({detail})"
        else
          let detail := if qStr.isEmpty then s!"{effMin}–{effMax}" else s!"{effMin}–{effMax} {qStr}"
          s!"choose <id>... ({detail})"
      if canDecline then s!"{base}  or  decline" else base
  match spec.policy with
  | .range lo hi canDecline distinctNames maxTotalMv? =>
    let effMax := Nat.min hi liveCount
    let quals : List String :=
      (if distinctNames && effMax > 1 then ["with different names"] else []) ++
      (if spec.distinctPowers && effMax > 1 then ["with different powers"] else []) ++
      (if spec.distinctManaValues && effMax > 1 then ["with different mana values"] else []) ++
      (if spec.shareLandType && effMax > 1 then ["sharing a land type"] else []) ++
      (match maxTotalMv? with | some cap => [s!"total mana value ≤ {cap}"] | none => []) ++
      (match spec.minCardTypes? with | some k => [s!"at least {k} card types"] | none => [])
    formatRange lo hi canDecline quals
  | .discardOrType count escapeType =>
    if count == 1 then "choose <id>"
    else s!"choose <id>... ({count}, or 1 {escapeType.oracleWord} card)"
  | .costPick pick _ canDecline =>
    let lo :=
      match pick.atLeastMin? with
      | some n => n
      | none => if pick.isVariableCount then 1 else pick.count
    let hi := if pick.isVariableCount then liveCount else pick.count
    let effMax := Nat.min hi liveCount
    let quals : List String :=
      (if pick.requiresDistinctNames && effMax > 1 then ["with different names"] else []) ++
      (if pick.requiresSharedCardType && effMax > 1 then ["sharing a card type"] else [])
    formatRange lo hi canDecline quals
  | .maxTotalPower maxPw =>
    s!"choose <id>... (total power ≤ {maxPw})  or  decline"
  | .party =>
    "choose <id>... (up to 4 forming a party)  or  decline"

/-- True when the player may answer `spec` with `decline`. -/
def objectChoiceCanDecline (spec : ObjectChoiceSpec) : Bool :=
  match spec.policy with
  | .range _ _ canDecline _ _ => canDecline
  | .costPick _ _ canDecline => canDecline
  | .maxTotalPower _ | .party => true
  | .discardOrType .. => false

/-- Snapshot and prompt section listing the legal options for a pending
non-search `ResolutionChoice.chooseObjects` or `ResolutionChoice.orderObjects`
choice (such as revealing cards from outside the game for *Extrapolate the
Impossible*, choosing among revealed cards, learning a Lesson, or ordering
looked-at cards), respecting hidden-zone privacy for `viewer` (CR 400.2,
406.3, 701.16a, 724.4, 724.5b). -/
def objectChoiceBlock (g : Game) (viewer : Option PlayerId := none) : Option String :=
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    if spec.searchDisplay?.isSome then none
    else
      let live := g.liveObjectCandidates p spec
      let who := g.playerName p
      if live.isEmpty then
        let hasForbiddenOutside :=
          spec.candidates.any fun id =>
            (g.findObject? id).any (g.isControlledOutsideForbidden p spec)
        if hasForbiddenOutside then
          if viewer.any (fun vp => g.controllingPlayerOf? p == some vp) && objectChoiceCanDecline spec then
            some <| s!"{who}: {spec.prompt} (hidden)\n  decline (cannot choose cards from outside the game under CR 724.5b)"
          else
            some s!"{who}: {spec.prompt} (hidden)"
        else none
      else
        if canSeeObjectChoice g viewer p spec live then
          let hint := s!"  {objectChoiceHint spec live.size}"
          let lines := live.toList.map fun id => s!"  {objectChoiceCandidateLine g id}"
          some <| String.intercalate "\n" (s!"{who}: {spec.prompt}" :: hint :: lines)
        else if viewer.any (fun vp => g.controllingPlayerOf? p == some vp) && objectChoiceCanDecline spec then
          some <| s!"{who}: {spec.prompt} (hidden)\n  decline (cannot choose cards from outside the game under CR 724.5b)"
        else
          some s!"{who}: {spec.prompt} (hidden)"
  | .resolutionChoice p (.orderObjects ids _ prompt onTop copyOrder?) =>
    let live := ids.filter fun id => (g.findObject? id).isSome
    if live.isEmpty then none
    else
      let who := g.playerName p
      if canSeeOrderObjects g viewer p live then
        let hint :=
          if copyOrder?.isSome then "  choose <id>... (last target resolves first)"
          else if onTop then "  choose <id>... (last card on top)"
          else "  choose <id>... (first card on bottom)"
        let lines := live.toList.map fun id => s!"  {objectChoiceCandidateLine g id}"
        some <| String.intercalate "\n" (s!"{who}: {prompt}" :: hint :: lines)
      else
        some s!"{who}: {prompt} (hidden)"
  | _ => none

/-- Snapshot and prompt section listing the numbered `mode <n>` choices when a
resolving effect asks a player to choose a player (for example, choosing an
opponent in multiplayer *Extrapolate the Impossible*). -/
def playerChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .resolutionChoice p (.chooseOption (.player players _ prompt)) =>
    if players.isEmpty then none
    else
      let who := g.playerName p
      let lines :=
        (List.finRange players.size).map fun i =>
          s!"  mode {i.val + 1}  {g.playerName players[i.val]}"
      some <| String.intercalate "\n" (s!"{who}: {prompt}" :: lines)
  | _ => none

/-- Snapshot and prompt section for a pending kicker or multikicker announcement
(CR 702.33 / 601.2b), showing the current kicker cost and the `kick` / `decline`
commands. -/
@[noinline] def kickerChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseKicker p =>
    let who := g.playerName p
    let (spellName?, costInfo?, idx, total) := proposedKickerInfo g
    let ruleTag :=
      if total > 1 && idx < total then s!" (kicker {idx + 1} of {total}, CR 702.33b)"
      else " (CR 702.33)"
    let costLabel? := costInfo?.bind fun (cs, xnz) => kickerCostLabel? cs xnz
    let title :=
      match spellName?, costLabel? with
      | some nm, some lbl => s!"{who} may pay the kicker cost ({lbl}) for {nm}{ruleTag}:"
      | some nm, none => s!"{who} may kick {nm}{ruleTag}:"
      | none, some lbl => s!"{who} may pay the kicker cost ({lbl}){ruleTag}:"
      | none, none => s!"{who} may kick the spell{ruleTag}:"
    let kickDesc :=
      match costInfo?.bind (fun (cs, xnz) => kickerCostActionPhrase? cs xnz) with
      | some d => s!"{d} to kick"
      | none => "pay the kicker cost"
    let declineDesc :=
      if total > 1 then "do not pay this kicker cost (or kick none)"
      else "do not kick (or kick none)"
    let entries : List (String × String) := [("kick", kickDesc), ("decline", declineDesc)]
    let width := entries.foldl (fun w (cmd, _) => Nat.max w cmd.length) 0
    let lines := entries.map fun (cmd, desc) =>
      let pad := String.ofList (List.replicate (width - cmd.length + 2) ' ')
      s!"  {cmd}{pad}{desc}"
    some <| String.intercalate "\n" (title :: lines)
  | .chooseRepeatableCost p .multikicker =>
    let who := g.playerName p
    let (spellName?, cost?) := proposedMultikickerInfo g
    let costLabel? := cost?.bind fun cs => kickerCostLabel? cs false
    let title :=
      match spellName?, costLabel? with
      | some nm, some lbl =>
        s!"{who} may pay the multikicker cost ({lbl}) any number of times for {nm} (CR 702.33c):"
      | some nm, none =>
        s!"{who} may pay multikicker any number of times for {nm} (CR 702.33c):"
      | none, some lbl =>
        s!"{who} may pay the multikicker cost ({lbl}) any number of times (CR 702.33c):"
      | none, none =>
        s!"{who} may pay multikicker any number of times (CR 702.33c):"
    let kickDesc :=
      match cost?.bind (fun cs => kickerCostActionPhrase? cs false) with
      | some d => s!"{d} <n> times (bare kick pays once)"
      | none => "pay multikicker <n> times (bare kick pays once)"
    let entries : List (String × String) :=
      [("kick <n>", kickDesc), ("decline", "do not kick (or kick 0 / kick none)")]
    let width := entries.foldl (fun w (cmd, _) => Nat.max w cmd.length) 0
    let lines := entries.map fun (cmd, desc) =>
      let pad := String.ofList (List.replicate (width - cmd.length + 2) ' ')
      s!"  {cmd}{pad}{desc}"
    some <| String.intercalate "\n" (title :: lines)
  | _ => none

/-- Proposed spell name and `GiftKind` (including origin-zone Layer-6 grants)
while announcing a gift (CR 702.174 / 601.2b). -/
private def proposedGiftInfo (g : Game) : Option String × Option GiftKind :=
  match g.proposedSpell with
  | none => (none, none)
  | some prop =>
    let face :=
      match g.findObject? prop.spellId with
      | some o => { g.baseCard o with keywords := g.proposedSpellKeywords prop o }
      | none => g.baseCard prop.original
    (some face.name, face.giftKind?)

/-- Snapshot and prompt section for a pending gift announcement
(CR 702.174 / 601.2b), listing each living opponent who may be promised the
gift (`gift <name>`) and `decline` / `gift none`. -/
@[noinline] def giftChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseGift p =>
    let who := g.playerName p
    let (spellName?, giftKind?) := proposedGiftInfo g
    let giftItem := (giftKind?.map GiftKind.oraclePhrase).getD "a gift"
    let what :=
      match giftKind? with
      | some k => s!"{k.oraclePhrase} as a gift"
      | none => "a gift"
    let title :=
      match spellName? with
      | some nm => s!"{who} may promise an opponent {what} for {nm} (CR 702.174):"
      | none => s!"{who} may promise an opponent {what} (CR 702.174):"
    let opps := g.livingOpponents p
    let hasPlayerNamed (key : String) : Bool :=
      g.players.any (fun pl => pl.name.map Char.toLower == key)
    let declineDesc :=
      if hasPlayerNamed "none" then "do not promise a gift"
      else "do not promise a gift (or gift none)"
    let entries : List (String × String) :=
      (match opps.toList with
       | [opp] =>
         let aliases :=
           if hasPlayerNamed "opponent" then " (or gift)"
           else " (or gift / gift opponent)"
         [(s!"gift {opp.name}", s!"promise {giftItem} to {opp.name}{aliases}")]
       | list =>
         list.map fun opp => (s!"gift {opp.name}", s!"promise {giftItem} to {opp.name}")) ++
      [("decline", declineDesc)]
    let width := entries.foldl (fun w (cmd, _) => Nat.max w cmd.length) 0
    let lines := entries.map fun (cmd, desc) =>
      let pad := String.ofList (List.replicate (width - cmd.length + 2) ' ')
      s!"  {cmd}{pad}{desc}"
    some <| String.intercalate "\n" (title :: lines)
  | _ => none

private def formatPromptEntries (title : String) (entries : List (String × String)) : String :=
  let width := entries.foldl (fun w (cmd, _) => Nat.max w cmd.length) 0
  let lines := entries.map fun (cmd, desc) =>
    let pad := String.ofList (List.replicate (width - cmd.length + 2) ' ')
    s!"  {cmd}{pad}{desc}"
  String.intercalate "\n" (title :: lines)

/-- Snapshot and prompt section for a pending mandatory additional-cost choice
(CR 601.2b), listing every branch of the spell's additional-cost choice
(`sacrifice`, `discard`, `forage`, `behold`, `blight`, `pay-life`, `pay-extra`,
or `mode <n>`), and omitting `pay-extra` when no branch is a mana payment. -/
@[noinline] def additionalCostChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseAdditionalCost p =>
    let who := g.playerName p
    let spell? := g.proposedSpell.bind fun prop => g.findObject? prop.spellId
    let spellName? := spell?.map g.name
    let branches :=
      match spell? with
      | some spell => (g.additionalChoiceCostFor? spell (g.baseCard spell)).getD #[]
      | none => #[]
    let env : EvalEnv := { controller := p, sourceId := spell?.map (·.id) }
    let branchEntry (i : Nat) (cs : CostSpec) : String × String :=
      if Game.isManaAdditionalBranch cs then
        let desc :=
          match cs.soleGenericMana? with
          | some n => s!"pay \{{n}} as an additional cost"
          | none => s!"pay {cs.mana} as an additional cost"
        ("pay-extra", desc)
      else if cs.items.contains .forage then
        ("forage", "forage (exile three cards from your graveyard or sacrifice a Food)")
      else if let some (q, cnt) := cs.items.findSome? (fun
          | .behold quality cnt _ => some (quality, cnt) | _ => none) then
        let what := if cnt == 1 then s!"a {q}" else s!"{cnt} {q}s"
        ("behold", s!"behold {what}")
      else if let some amtExpr := cs.items.findSome? (fun
          | .blight amtExpr => some amtExpr | _ => none) then
        let n := (EvalExpr.evalValue g env amtExpr).toNat
        ("blight", s!"blight {n}")
      else if let some amtExpr := cs.items.findSome? (fun
          | .payLife amtExpr => some amtExpr | _ => none) then
        let n := (EvalExpr.evalValue g env amtExpr).toNat
        ("pay-life", s!"pay {n} life")
      else if cs.items.any (fun | .sacrifice .. => true | _ => false) then
        let phrase := cs.toInlinePhrase
        ("sacrifice", if phrase.isEmpty then "sacrifice an artifact or creature" else phrase)
      else if cs.items.any (fun | .discard .. => true | _ => false) then
        let phrase := cs.toInlinePhrase
        ("discard", if phrase.isEmpty then "discard a card" else phrase)
      else
        let phrase := cs.toInlinePhrase
        (s!"mode {i + 1}", if phrase.isEmpty then "choose this additional cost" else phrase)
    let rawEntries : List (Nat × String × String) :=
      (List.finRange branches.size).filterMap fun i =>
        let cs := branches[i.val]
        if Game.isSupportedAdditionalBranch cs then
          let (cmd, desc) := branchEntry i.val cs
          some (i.val, cmd, desc)
        else none
    let entries : List (String × String) :=
      if rawEntries.isEmpty then
        if branches.isEmpty then [("pay-extra", "pay extra mana as an additional cost")]
        else []
      else
        let (_, accRev) :=
          rawEntries.foldl (fun (seen, acc) (i, cmd, desc) =>
            let finalCmd := if seen.contains cmd then s!"mode {i + 1}" else cmd
            (finalCmd :: seen, (finalCmd, desc) :: acc)) ([], [])
        accRev.reverse
    let title :=
      match spellName? with
      | some nm => s!"{who} must choose an additional cost for {nm} (CR 601.2b):"
      | none => s!"{who} must choose an additional cost (CR 601.2b):"
    some (formatPromptEntries title entries)
  | _ => none

/-- Human-readable name and rule tag for an `AlternativeCastChoice`. -/
private def alternativeCastChoiceLabel : AlternativeCastChoice → String
  | .morph => "morph (CR 702.37)"
  | .impending => "impending (CR 702.176)"
  | .costSpec => "alternative cost (CR 118.9a)"
  | .evoke => "evoke (CR 702.74)"
  | .escape => "escape (CR 702.138)"
  | .overload => "overload (CR 702.96)"
  | .cleave => "cleave (CR 702.148)"
  | .freeColorless => "alternative {0} cost (CR 118.9a)"
  | .webSlinging => "web-slinging (CR 702.188)"
  | .mayhem => "mayhem (CR 702.187)"
  | .bestow => "bestow (CR 702.103)"
  | .warp => "warp (CR 702.185)"
  | .blitz => "blitz (CR 702.152)"
  | .dash => "dash (CR 702.109)"
  | .spectacle => "spectacle (CR 702.137)"
  | .freerunning => "freerunning (CR 702.173)"
  | .mutate => "mutate (CR 702.140)"
  | .surge => "surge (CR 702.117)"
  | .prowl => "prowl (CR 702.76)"
  | .emerge => "emerge (CR 702.119)"
  | .disturb => "disturb (CR 702.146)"
  | .moreThanMeetsTheEye => "More Than Meets the Eye (CR 702.162)"

/-- Snapshot and prompt section for a pending alternative casting cost choice
(CR 118.9a / 601.2b), showing `alt` / `accept` and `decline` / `alt none`. -/
@[noinline] def alternativeCastChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseAlternativeCast p choice =>
    let who := g.playerName p
    let label := alternativeCastChoiceLabel choice
    let spellName? : Option String :=
      g.proposedSpell.map fun prop =>
        match g.findObject? prop.spellId with
        | some o => (g.baseCard o).name
        | none => (g.baseCard prop.original).name
    let title :=
      match spellName? with
      | some nm => s!"{who} may cast {nm} using {label}:"
      | none => s!"{who} may cast the spell using {label}:"
    let altDesc :=
      match choice with
      | .morph => "cast face down for {3} (or accept)"
      | .freeColorless => "cast for {0} (or accept)"
      | _ => "cast using the alternative cost (or accept)"
    some (formatPromptEntries title
      [("alt", altDesc), ("decline", "pay the normal cost (or alt none)")])
  | _ => none

/-- Proposed spell name and repeatable cost (`squad`, `replicate`, etc.) while
announcing how many times to pay a non-multikicker repeatable cost (CR 601.2b). -/
private def proposedRepeatableCostInfo (g : Game) (tag : ParamKeywordTag) :
    Option String × Option CostSpec :=
  match g.proposedSpell with
  | none => (none, none)
  | some prop =>
    let face :=
      match g.findObject? prop.spellId with
      | some o => { g.baseCard o with keywords := g.proposedSpellKeywords prop o }
      | none => g.baseCard prop.original
    let cost? :=
      match tag with
      | .squad => face.keywords.findSome? fun | .squad cs => some cs | _ => none
      | .replicate => face.keywords.findSome? fun | .replicate cs => some cs | _ => none
      | _ => none
    (some face.name, cost?)

/-- Snapshot and prompt section for a pending non-multikicker repeatable
additional cost (`squad`, `replicate`, etc., CR 702.157a / 702.56a / 601.2b). -/
@[noinline] def repeatableCostChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseRepeatableCost p tag =>
    if tag == .multikicker then none
    else
      let who := g.playerName p
      let (spellName?, cost?) := proposedRepeatableCostInfo g tag
      let costLabel? := cost?.bind fun cs => kickerCostLabel? cs false
      let (cmd, noun, ruleTag) :=
        match tag with
        | .squad => ("squad", "squad", "CR 702.157a")
        | .replicate => ("replicate", "replicate", "CR 702.56a")
        | _ => ("repeat", "this additional cost", "CR 601.2b")
      let title :=
        match spellName?, costLabel? with
        | some nm, some lbl =>
          s!"{who} may pay the {noun} cost ({lbl}) any number of times for {nm} ({ruleTag}):"
        | some nm, none =>
          s!"{who} may pay {noun} any number of times for {nm} ({ruleTag}):"
        | none, some lbl =>
          s!"{who} may pay the {noun} cost ({lbl}) any number of times ({ruleTag}):"
        | none, none =>
          s!"{who} may pay {noun} any number of times ({ruleTag}):"
      let payDesc :=
        match cost?.bind (fun cs => kickerCostActionPhrase? cs false) with
        | some d => s!"{d} <n> times (bare {cmd} pays once)"
        | none => s!"pay {noun} <n> times (bare {cmd} pays once)"
      some (formatPromptEntries title
        [(s!"{cmd} <n>", payDesc),
         ("decline", s!"do not pay {noun} (or {cmd} 0 / {cmd} none)")])
  | _ => none

/-- Snapshot and prompt section for a pending teamwork announcement
(CR 702.194 / 601.2b), showing `teamwork` / `accept` and `decline` / `teamwork none`. -/
@[noinline] def teamworkChoiceBlock (g : Game) : Option String :=
  match g.pending with
  | .chooseTeamwork p =>
    let who := g.playerName p
    let (spellName?, need?) : Option String × Option Nat :=
      match g.proposedSpell with
      | none => (none, none)
      | some prop =>
        let face :=
          match g.findObject? prop.spellId with
          | some o => { g.baseCard o with keywords := g.proposedSpellKeywords prop o }
          | none => g.baseCard prop.original
        (some face.name, face.teamwork)
    let title :=
      match spellName?, need? with
      | some nm, some n => s!"{who} may pay teamwork {n} for {nm} (CR 702.194):"
      | some nm, none => s!"{who} may pay the teamwork cost for {nm} (CR 702.194):"
      | none, some n => s!"{who} may pay teamwork {n} (CR 702.194):"
      | none, none => s!"{who} may pay the teamwork cost (CR 702.194):"
    let payDesc :=
      match need? with
      | some n => s!"tap creatures with total power {n} or more (or accept)"
      | none => "pay the teamwork cost (or accept)"
    some (formatPromptEntries title
      [("teamwork", payDesc), ("decline", "do not pay teamwork (or teamwork none)")])
  | _ => none

def snapshot (g : Game) (viewer : Option PlayerId := none) : String :=
  let players := g.players.toList.map (fun pl => playerBlock g pl viewer)
  let exiled := g.zoneObjects .exile
  let exileBlock :=
    if exiled.isEmpty then []
    else
      let lines := exiled.toList.map fun o =>
        if !canSeeExiledObject g o viewer then
          s!"  {o.id} (face-down exiled card owned by {g.playerName o.owner})"
        else
          s!"  {exileLine g o}"
      ["Exile:\n" ++ String.intercalate "\n" lines]
  let cost :=
    match costBlock g with
    | some line => [line]
    | none => []
  let assign :=
    match combatDamageAssignmentBlock g with
    | some block => [block]
    | none => []
  let legend :=
    match legendRuleBlock g with
    | some block => [block]
    | none => []
  let triggerOrder :=
    match triggerOrderBlock g with
    | some block => [block]
    | none => []
  let librarySearch :=
    match librarySearchBlock g viewer with
    | some block => [block]
    | none => []
  let libraryPlacement :=
    match libraryPlacementBlock g with
    | some block => [block]
    | none => []
  let objectChoice :=
    match objectChoiceBlock g viewer with
    | some block => [block]
    | none => []
  let playerChoice :=
    match playerChoiceBlock g with
    | some block => [block]
    | none => []
  let additionalCostChoice :=
    match additionalCostChoiceBlock g with
    | some block => [block]
    | none => []
  let alternativeCastChoice :=
    match alternativeCastChoiceBlock g with
    | some block => [block]
    | none => []
  let kickerChoice :=
    match kickerChoiceBlock g with
    | some block => [block]
    | none => []
  let repeatableCostChoice :=
    match repeatableCostChoiceBlock g with
    | some block => [block]
    | none => []
  let teamworkChoice :=
    match teamworkChoiceBlock g with
    | some block => [block]
    | none => []
  let giftChoice :=
    match giftChoiceBlock g with
    | some block => [block]
    | none => []
  let replacement :=
    match replacementChoiceBlock g with
    | some block => [block]
    | none => []
  String.intercalate "\n\n"
    (header g viewer :: cost ++ assign ++ legend ++ triggerOrder ++ librarySearch ++
      libraryPlacement ++ objectChoice ++ playerChoice ++ additionalCostChoice ++
      alternativeCastChoice ++ kickerChoice ++ repeatableCostChoice ++ teamworkChoice ++
      giftChoice ++ replacement ++
      [stackBlock g, battlefieldBlock g] ++ players ++ exileBlock)

/-- Hide draws, library rearrangements, and face-down exile card names that `viewer`
is not allowed to see (CR 401.2, 402.3, 406.3, 103.5, 701.22, 701.25, 701.29, 724.4).
Other log lines are public. -/
def redactLogLine (g : Game) (viewer : PlayerId) (line : String) : String :=
  Id.run do
    let canSeeFaceDownName (cardName : String) : Bool :=
      (g.zoneObjects .exile).any fun o =>
        o.status.faceDown && o.printed.name == cardName && canSeeExiledObject g o (some viewer)
    for pl in g.players do
      if pl.id != viewer then
        let drawPrefix := s!"{pl.name} draws "
        if line.startsWith drawPrefix then
          return s!"{pl.name} draws a card"
      if !canSeeScry g (some viewer) pl.id then
        let putsPrefix := s!"{pl.name} puts "
        if line.startsWith putsPrefix then
          if line.endsWith " on the bottom of their library" then
            return s!"{pl.name} puts a card on the bottom of their library"
          if line.endsWith " on top of their library" then
            return s!"{pl.name} puts a card on top of their library"
          for opp in g.players do
            if opp.id != pl.id then
              if line.endsWith s!" on the bottom of {opp.name}'s library" then
                return s!"{pl.name} puts a card on the bottom of {opp.name}'s library"
              if line.endsWith s!" on top of {opp.name}'s library" then
                return s!"{pl.name} puts a card on top of {opp.name}'s library"
      let exilePrefix := s!"{pl.name} exiles "
      let impulseFdSuffix := " face down and may play it until the end of their next turn"
      if line.startsWith exilePrefix && line.endsWith impulseFdSuffix then
        let rest := (line.drop exilePrefix.length).copy
        let cardName := (rest.dropEnd impulseFdSuffix.length).copy
        if cardName != "a card" && !canSeeFaceDownName cardName then
          return s!"{pl.name} exiles a card face down and may play it until the end of their next turn"
    let fdSuffix := " is exiled face down"
    if line.endsWith fdSuffix then
      let cardName := (line.dropEnd fdSuffix.length).copy
      if cardName != "A card" && !canSeeFaceDownName cardName then
        return "A card is exiled face down"
    return line

/-- New log lines starting at `startIdx`, optionally redacted for `viewer`. -/
def newLog (g : Game) (startIdx : Nat) (viewer : Option PlayerId := none) : Array String :=
  let lines := g.log.extract startIdx g.log.size
  match viewer with
  | none => lines
  | some p => lines.map (redactLogLine g p)

/-- Current life total, matching the snapshot's `life N` fragment. -/
def lifeLine (pl : Player) : String :=
  s!"{pl.name} — life {pl.life}"

/-- Players whose life totals differ between two game states. -/
def changedLifeTotals (before after : Game) : Array Player :=
  after.players.filter (fun pl => (before.findPlayer? pl.id).map (·.life) != some pl.life)

/-- Current mana pool, matching the snapshot's `mana {pool}` fragment. -/
def manaLine (pl : Player) : String :=
  s!"{pl.name} — mana {pl.manaPool}"

/-- Players whose mana pools differ between two game states. -/
def changedManaPools (before after : Game) : Array Player :=
  after.players.filter (fun pl => (before.findPlayer? pl.id).map (·.manaPool) != some pl.manaPool)

/-- Player-facing name of a zone, using seat names rather than `Player N`. -/
def zoneLabel (g : Game) : Zone → String
  | .library p => s!"{g.playerName p}'s library"
  | .hand p => s!"{g.playerName p}'s hand"
  | .graveyard p => s!"{g.playerName p}'s graveyard"
  | .battlefield => "battlefield"
  | .stack => "stack"
  | .exile => "exile"
  | .command => "command"
  | .ante => "ante"
  | .outside p => s!"{g.playerName p}'s cards outside the game"

/-- Object identities currently occupying `z`, in zone order. -/
def zoneObjectIds (g : Game) : Zone → Array ObjectId
  | .library p => ((g.findPlayer? p).map (·.library)).getD #[]
  | .hand p => ((g.findPlayer? p).map (·.hand)).getD #[]
  | .graveyard p => ((g.findPlayer? p).map (·.graveyard)).getD #[]
  | .stack => g.stack.map (fun e => e.objectId)
  | .battlefield => g.battlefield.map (·.id)
  | .exile => (g.zoneObjects .exile).map (·.id)
  | .command => (g.zoneObjects .command).map (·.id)
  | .ante => (g.zoneObjects .ante).map (·.id)
  | .outside p => ((g.zoneObjects .outside).filter (fun o => o.zone == .outside p)).map (·.id)

/-- Every zone the demo tracks, in a stable print order. -/
def allZones (g : Game) : Array Zone :=
  Id.run do
    let mut zs : Array Zone := #[]
    for pl in g.players do
      zs := zs.push (.library pl.id)
      zs := zs.push (.hand pl.id)
      zs := zs.push (.graveyard pl.id)
    return zs.push .battlefield |>.push .stack |>.push .exile |>.push .command |>.push .ante

/-- Visible battlefield lines, including counters (CR 122.1), tap/combat/damage
status (CR 110.5), and summoning sickness on creatures (CR 302.6). -/
def battlefieldView (g : Game) : Array String :=
  g.battlefield.map (objectLine g)

/-- Visible stack lines, including announced targets (CR 115 / 601.2c) and
creature types and P/T. -/
def stackView (g : Game) : Array String :=
  g.stack.map (fun e => stackObjectLine g e true)

/-- True when a single event is pure engine bookkeeping that cannot alter any
rendered battlefield or stack line. -/
private def isViewInertEvent : GameEvent → Bool
  | .engine _ c _ =>
    match c with
    | .priority _ | .consecutivePasses _ | .pending _ | .logMsg _ | .log _
    | .proposedSpell _ | .proposal _ | .proposalChanges _
    | .pushProposalScope .. | .clearProposalScope | .beginProposalAction _ | .endProposalAction
    | .pushTask _ | .popTask | .insertTask .. | .setTasks _
    | .waitingTriggers _ | .enqueueWaitingTriggers _ | .sbaChecked | .proposalReversed ..
    | .replacementOrder _ | .cleanupGivesPriority _ | .pendingBlockerAssignments _
    | .blockersQueue _ | .mulliganToDeclare _ | .willMulligan _ | .pushWillMulligan _
    | .mulliganToBottom _ | .awaitingOpeningBegin _ => true
    | _ => false
  | .rules .. => false

/-- True when `after` progressed from `before` strictly through inert engine
bookkeeping events with unchanged turn/step/activePlayer/night/objects/players/effects. -/
private def isViewInertDelta (before after : Game) : Bool :=
  if !(before.events.size < after.events.size &&
      before.turnNumber == after.turnNumber &&
      before.step == after.step &&
      before.activePlayer == after.activePlayer &&
      before.isNight == after.isNight &&
      before.activeEffects.size == after.activeEffects.size &&
      before.objects.size == after.objects.size &&
      before.players.size == after.players.size &&
      (before.events.isEmpty || before.events.back? == after.events[before.events.size - 1]?)) then
    false
  else
    let rec go (i : Nat) : Bool :=
      if h : i < after.events.size then
        if !isViewInertEvent after.events[i] then false
        else go (i + 1)
      else true
    termination_by after.events.size - i
    go before.events.size

/-- Two-pass bounds-proven view-difference checker shared by `battlefieldViewChanged`
and `stackViewChanged`: checks structurally modified elements first, skips full
rendering across inert engine deltas, and short-circuits on the first differing line. -/
private def arrayViewChanged {α : Type} (before after : Game) (xsB xsA : Array α)
    (structDiff : α → α → Bool) (lineDiff : α → α → Bool) : Bool :=
  if hsz : xsB.size = xsA.size then
    if xsB.isEmpty then false
    else
      let rec pass1 (i : Nat) (checked : Array Bool) (hchk : checked.size = xsB.size)
          (anyDiff : Bool) : Bool ⊕ (Bool × { c : Array Bool // c.size = xsB.size }) :=
        if hi : i < xsB.size then
          let b := xsB[i]
          let a := xsA[i]'(by omega)
          if structDiff b a then
            if lineDiff b a then .inl true
            else
              let checked' := checked.set i true (by omega)
              pass1 (i + 1) checked' (by simp [checked', hchk]) true
          else
            pass1 (i + 1) checked hchk anyDiff
        else .inr (anyDiff, ⟨checked, hchk⟩)
      termination_by xsB.size - i
      let rec pass2 (i : Nat) (checked : Array Bool) (hchk : checked.size = xsB.size) : Bool :=
        if hi : i < xsB.size then
          if !(checked[i]'(by omega)) then
            if lineDiff xsB[i] (xsA[i]'(by omega)) then true
            else pass2 (i + 1) checked hchk
          else pass2 (i + 1) checked hchk
        else false
      termination_by xsB.size - i
      match pass1 0 (Array.replicate xsB.size false) Array.size_replicate false with
      | .inl res => res
      | .inr (anyDiff, ⟨checked, hchk⟩) =>
        if !anyDiff && isViewInertDelta before after then false
        else pass2 0 checked hchk
  else true

/-- Short-circuit equivalent of `battlefieldView before != battlefieldView after`:
checks size/empty first, tests structurally modified permanents first so common
changes (tap, damage, counters, combat) exit on the first line, skips rendering
entirely across inert engine deltas (such as priority passes), and short-circuits
on the first differing rendered line otherwise. -/
private def battlefieldViewChanged (before after : Game) : Bool :=
  arrayViewChanged before after before.battlefield after.battlefield
    (fun b a => b != a)
    (fun b a => objectLine before b != objectLine after a)

/-- Short-circuit equivalent of `stackView before != stackView after`. -/
private def stackViewChanged (before after : Game) : Bool :=
  arrayViewChanged before after before.stack after.stack
    (fun eb ea => eb != ea || before.findObject? eb.objectId != after.findObject? ea.objectId)
    (fun eb ea => stackObjectLine before eb true != stackObjectLine after ea true)

/-- Zones whose occupants, order, visible status, or scry look differ between
two game states. Tapping or untapping a land does not move it, but it does
change the battlefield (CR 110.5 / 701.26), so the demo reprints that zone.
Announcing or changing targets does not move a spell or ability, but it does
change the stack (CR 115 / 601.2c), so the demo reprints that zone.
Starting or finishing a scry does not move library cards, but the scrying
player may look at the top cards (CR 701.22), so the demo reprints that
library. -/
def changedZones (before after : Game) : Array Zone :=
  (allZones after).filter (fun z =>
    match z with
    | .battlefield => battlefieldViewChanged before after
    | .stack => stackViewChanged before after
    | .library p =>
      zoneObjectIds before z != zoneObjectIds after z ||
        scryLook before p != scryLook after p
    | .hand p =>
      zoneObjectIds before z != zoneObjectIds after z ||
        before.individuallyRevealedHandIds p != after.individuallyRevealedHandIds p
    | _ => zoneObjectIds before z != zoneObjectIds after z)

def zoneLine (g : Game) (z : Zone) (id : ObjectId) (viewer : Option PlayerId := none) : String :=
  match g.findObject? id with
  | none => s!"{id} (missing)"
  | some o =>
    match z with
    | .hand _ | .graveyard _ => handLine g id
    | .battlefield => objectLine g o
    | .stack =>
      match g.stack.find? (fun e => e.objectId == o.id) with
      | some e => stackObjectLine g e true
      | none => s!"{o.id} {g.nameWithToken o}{stackCreatureStats g o}{stackFaceExtras g o}{kickerClause g o}{giftClause g o}{sourceClause g o}"
    | .exile =>
      if !canSeeExiledObject g o viewer then
        s!"{o.id} (face-down exiled card owned by {g.playerName o.owner})"
      else
        exileLine g o
    | _ => s!"{o.id} {g.nameWithToken o}{faceExtras (g.baseCard o)}"

/-- Current contents of `z`. Hidden zones show only their size (CR 400.2),
except that a scrying player (or omniscient view) sees the looked-at library
cards (CR 701.22). -/
def zoneBlock (g : Game) (z : Zone) (viewer : Option PlayerId := none) : String :=
  let ids := zoneObjectIds g z
  let shown :=
    match z with
    | .stack => ids.reverse
    | _ => ids
  let title := s!"zone {zoneLabel g z} ({shown.size})"
  match z with
  | .library owner =>
    match libraryLook? g with
    | some look =>
      if look.libraryOwner != owner || look.ids.isEmpty || !canSeeScry g viewer look.player then
        title
      else
        let lines := look.ids.toList.map (scryCardLine g)
        title ++ ":\n  looking at (top last):\n  " ++ String.intercalate "\n  " lines
    | none => title
  | .hand owner =>
    let handRevealed := g.handRevealedThisTurn owner
    if canSeeZoneFaces viewer (.hand owner) || handRevealed then
      if shown.isEmpty then
        s!"{title}: (empty)"
      else
        let lines := shown.toList.map fun id =>
          let base := zoneLine g z id viewer
          if g.isIndividuallyRevealedInHand id then s!"{base} (revealed)" else base
        title ++ ":\n  " ++ String.intercalate "\n  " lines
    else
      let revIds := shown.filter (g.isIndividuallyRevealedInHand ·)
      if revIds.isEmpty then
        title
      else
        let revLines := revIds.toList.map fun id => s!"{zoneLine g z id viewer} (revealed)"
        let hiddenCount := shown.size - revIds.size
        let lines :=
          if hiddenCount == 0 then revLines
          else revLines ++ [s!"({hiddenCount} hidden)"]
        title ++ ":\n  " ++ String.intercalate "\n  " lines
  | _ =>
    if !canSeeZoneFaces viewer z then
      title
    else if shown.isEmpty then
      s!"{title}: (empty)"
    else
      let lines :=
        match z with
        | .battlefield => battlefieldGroupLines g
        | _ => shown.toList.map (fun id => zoneLine g z id viewer)
      title ++ ":\n  " ++ String.intercalate "\n  " lines

end Mtg.Demo.Render
