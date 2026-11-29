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
  let owned := s!"owned by {g.player o.owner |>.name}"
  let controlled :=
    match ctrl with
    | some p => s!"controlled by {g.player p |>.name}"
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
  | .player pid => (g.player pid).name
  | .permanent oid | .card oid => objectRef g oid

/-- One announced target, with divided damage when that was chosen (CR 601.2d). -/
def describeStackTarget (g : Game) (e : StackEntry) (i : Nat) : String :=
  let name := targetRef g (e.targets[i]!)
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
    Id.run do
      let mut refs : Array String := #[]
      for i in [0:e.targets.size] do
        refs := refs.push (describeStackTarget g e i)
      return s!" *targeting {String.intercalate (targetListSeparator g e) refs.toList}*"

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
  if g.isCreature o then s!" {g.typeLine o} {g.power o}/{g.toughness o}" else ""

/-- One object on the stack, including announced targets (CR 115 / 601.2c).
A creature spell also prints its types and P/T. `withId` prefixes the object
id, matching zone listings and `state`. -/
def stackObjectLine (g : Game) (e : StackEntry) (withId : Bool := true) : String :=
  match g.findObject? e.objectId with
  | none => if withId then s!"{e.objectId} (missing)" else "(missing)"
  | some o =>
    let id := if withId then s!"{o.id} " else ""
    s!"{id}{g.nameWithToken o}{stackCreatureStats g o}{stackFaceExtras g o}{targetClause g e}{sourceClause g o} (controlled by {g.player e.controller |>.name})"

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
  let perms := g.activePlayPermissions o
  let play :=
    if !perms.isEmpty then ""
    else if g.playsWithoutPayingManaCost o then
      " (may be cast without paying its mana cost)"
    else ""
  let activate :=
    if (g.activatedAbilitiesOf o).any (g.activatesWithoutPayingManaCost (abilityActivator g o))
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
        match o.status.attackingPlaneswalker?.bind g.findObject? with
        | some pw => objectRef g pw.id
        | none => (g.player (g.defendingPlayerOf o)).name
      if o.status.blocked then s!" *attacking {dest}, blocked*" else s!" *attacking {dest}*"
    else ""
  let blk :=
    if o.status.blocking.isEmpty then ""
    else
      let refs := o.status.blocking.toList.map (objectRef g)
      s!" *blocking {String.intercalate ", " refs}*"
  let types := s!" {g.typeLine o}"
  let pt :=
    if g.isCreature o then s!" {g.power o}/{g.toughness o}" else ""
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
    let mc := (g.baseCard o).manaCost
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
        match acc.findIdx? (fun (q, _) => q == perm.player) with
        | some idx =>
          let (_, wasFree) := acc[idx]!
          acc.set! idx (perm.player, wasFree || perm.withoutManaCost)
        | none => acc.push (perm.player, perm.withoutManaCost)) #[]
    String.join (grantees.toList.map fun (p, isFree) =>
      let free := if isFree then " without paying its mana cost" else ""
      s!" (may be played by {(g.player p).name}{free})")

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

/-- Whether `viewer` may look at the cards `scrying` is looking at (CR 701.22).
`none` is omniscient. -/
def canSeeScry (viewer : Option PlayerId) (scrying : PlayerId) : Bool :=
  match viewer with
  | none => true
  | some v => v == scrying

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
  | .mayCastFromLooked p ids maxMv =>
    some { player := p, ids, boardTitle := "May cast", label := "may cast",
           detail := some s!"mana value ≤ {maxMv}",
           hiddenActivity := "is looking at cards" }
  | _ => none

/-- Cards `p` is looking at while scrying or choosing a Cosmic Cube cast
(last = current top). Empty if `p` is not looking. -/
def scryLook (g : Game) (p : PlayerId) : Array ObjectId :=
  match libraryLook? g with
  | some look => if look.player == p then look.ids else #[]
  | none => #[]

/-- A looked-at library card: object id plus the face, as when looking at a
card in hand. -/
def scryCardLine (g : Game) (id : ObjectId) : String :=
  handLine g id

/-- Lines for the cards `p` is looking at while scrying `n` (last = current top). -/
def scryLookedLines (g : Game) (p : PlayerId) (n : Nat) : List String :=
  (g.scryLookedIds p n).toList.map (scryCardLine g)

/-- Board-state section for a pending scry. Other players see that a scry is
happening, not the card faces. -/
def scryLookBlock (g : Game) (viewer : Option PlayerId := none) : Option String :=
  match libraryLook? g with
  | none => none
  | some look =>
    if canSeeScry viewer look.player then
      let cards := look.ids.toList.map (scryCardLine g)
      if cards.isEmpty then none
      else
        let detail := (look.detail.map (· ++ ", ")).getD ""
        some <|
          s!"{look.boardTitle} ({detail}top last):\n  " ++
            String.intercalate "\n  " cards
    else
      some s!"{(g.player look.player).name} {look.hiddenActivity}"

/-- Looking-at lines inside a player's `state` block while they scry. -/
def scryLookSection (g : Game) (pl : Player) (viewer : Option PlayerId) : Option String :=
  match libraryLook? g with
  | none => none
  | some look =>
    if look.player != pl.id then none
    else if canSeeScry viewer look.player then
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
    if canSeeZoneFaces viewer (.hand pl.id) then
      let hand := pl.hand.toList.map (handLine g)
      if hand.isEmpty then "  (empty)" else String.intercalate "\n  " hand
    else
      "  (hidden)"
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
  let parts : List String :=
    (if prop.cost.symbols.isEmpty then [] else [toString prop.cost]) ++
    (if prop.tapSource then ["{T}"] else []) ++
    (if prop.sacrificeSource then ["Sacrifice"] else []) ++
    sacOther.toList ++
    discardOther.toList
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
    let dest := g.defendingPlayerOf source
    creatures ++ [(g.player dest).name]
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
        s!"{(g.player p).name} chooses which {name} to keep (CR 704.5j):\n" ++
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
      (Array.range wts.size).toList.map (fun idx =>
        s!"  [{idx}] {waitingTriggerLine g wts[idx]!}")
    if lines.isEmpty then none
    else
      some <|
        s!"{(g.player p).name} chooses the order of triggered abilities (CR 603.3b):\n" ++
          String.intercalate "\n" lines
  | _ => none

/-- Top-choice label for a pending `Pending.chooseLibraryPlacement` when it is
a library top-or-bottom choice, or `none` when it is a generic branch choice. -/
def libraryPlacementTopLabel? (g : Game) : Option String :=
  match g.pending with
  | .chooseLibraryPlacement _ id? =>
    let branch? :=
      g.currentInterpWait?.bind fun st =>
        match st.stack.back? with
        | some (.chooseBranch branches isLib) => some (branches, isLib)
        | _ => none
    match branch? with
    | some (branches, isLib) =>
      if !isLib && id?.isNone then none
      else
        let label :=
          match branches[0]? with
          | some (.moveZone _ (.library _ (.fromTop (.const 1)) false) _ _) =>
            "second from the top"
          | some (.moveZone _ (.library _ (.fromTop (.const 2)) false) _ _) =>
            "third from the top"
          | _ => "top"
        some label
    | none => some "top"
  | _ => none

/-- Snapshot and prompt section for a pending library top-or-bottom placement
choice (`Pending.chooseLibraryPlacement`), showing the `mode 1` / `mode 2`
commands. -/
def libraryPlacementBlock (g : Game) : Option String :=
  match g.pending, libraryPlacementTopLabel? g with
  | .chooseLibraryPlacement p id?, some topLabel =>
    let who := (g.player p).name
    let card :=
      match id? with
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
  | _, _ => none

/-- True when a pending `Pending.mayResolve` offers an optional library search. -/
def isOptionalLibrarySearchMayResolve (g : Game) : Bool :=
  match g.currentInterpWait? with
  | some st =>
    match st.stack.back? with
    | some (.branchOnChoice (.player (.searchLibrary _)) .noop) => true
    | _ => false
  | none => false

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
  | .resolutionChoice p (.maySearchLibrary _ _ dest _ kind) =>
    let who := (g.player p).name
    if dest == .battlefieldFromHandOrLibrary then
      some <|
        s!"{who} may search their hand and/or library for {kind} (CR 701.23):\n" ++
        "  accept   look at your entire library and hand (shuffles afterward)\n" ++
        "  decline  search only your hand (library is not shuffled)"
    else
      some <|
        s!"{who} may search their library for {kind} (CR 701.23):\n" ++
        "  accept   look at your entire library (shuffles afterward)\n" ++
        "  decline  do not search (library is not shuffled)"
  | .resolutionChoice p (.mayThen (.player (.searchLibrary _)) _) =>
    let who := (g.player p).name
    some <|
      s!"{who} may search their library (CR 701.23):\n" ++
      "  accept   look at your entire library (shuffles afterward)\n" ++
      "  decline  do not search (library is not shuffled)"
  | .mayResolve p =>
    if isOptionalLibrarySearchMayResolve g then
      let who := (g.player p).name
      some <|
        s!"{who} may search their library (CR 701.23):\n" ++
        "  accept   look at your entire library (shuffles afterward)\n" ++
        "  decline  do not search (library is not shuffled)"
    else none
  | .resolutionChoice p (.searchLibrary eligible count dest _ kind) =>
    let who := (g.player p).name
    if dest == .battlefieldFromHandOnly then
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
    else if canSeeSearch g viewer p then
      let lib := (g.player p).library
      let handEligible :=
        if dest == .battlefieldFromHandOrLibrary then
          eligible.filter (fun id => (g.findObject? id).any (·.zone == .hand p))
        else #[]
      let hint :=
        if eligible.isEmpty then
          "  decline  finish searching (find nothing)"
        else if dest == .battlefieldTappedThenHand && count > 1 then
          s!"  choose <id>... (up to {count} marked *; first to battlefield tapped, rest to hand)  or  decline (find nothing)"
        else if dest == .handDistinctNames && count > 1 then
          s!"  choose <id>... (up to {count} with different names marked *)  or  decline (find nothing)"
        else if count == 1 then
          "  choose <id> (marked *)  or  decline (find nothing)"
        else
          s!"  choose <id>... (up to {count} marked *)  or  decline (find nothing)"
      let handLines : List String :=
        if handEligible.isEmpty then []
        else
          "  Eligible in hand:" :: handEligible.toList.map (searchLibraryCardLine g eligible)
      let libHeader :=
        let suffix := if eligible.isEmpty then "" else "; * = eligible"
        let countStr := if lib.size == 1 then "1 card" else s!"{lib.size} cards"
        s!"  Library ({countStr}, top last{suffix}):"
      let libLines : List String :=
        if lib.isEmpty then [libHeader, "    (empty)"]
        else libHeader :: lib.toList.map (searchLibraryCardLine g eligible)
      let title :=
        if eligible.isEmpty then
          s!"{who} searches their library for {kind} (CR 701.23a; no matching cards; library will be shuffled):"
        else
          s!"{who} searches their library for {kind} (CR 701.23a; library will be shuffled):"
      some <| String.intercalate "\n" ([title, hint] ++ handLines ++ libLines)
    else
      some s!"{who} is searching their library for {kind} (hidden)"
  | .resolutionChoice p (.visionQuestZones _ _ x) =>
    let who := (g.player p).name
    some <|
      s!"{who} may search their library and/or graveyard for an artifact creature card (mana value ≤ {x}, CR 701.23):\n" ++
      "  accept   look at your entire library and graveyard (shuffles afterward)\n" ++
      "  decline  search only your graveyard (library is not shuffled)"
  | .resolutionChoice p (.visionQuestPick ids x shuffle) =>
    let who := (g.player p).name
    if shuffle then
      if canSeeSearch g viewer p then
        let lib := (g.player p).library
        let gyEligible := ids.filter (fun id => (g.findObject? id).any (·.zone == .graveyard p))
        let hint :=
          if ids.isEmpty then "  decline  finish searching (find nothing)"
          else "  choose <id> (marked *)  or  decline (find nothing)"
        let gyLines : List String :=
          if gyEligible.isEmpty then []
          else
            "  Eligible in graveyard:" :: gyEligible.toList.map (searchLibraryCardLine g ids)
        let libHeader :=
          let suffix := if ids.isEmpty then "" else "; * = eligible"
          let countStr := if lib.size == 1 then "1 card" else s!"{lib.size} cards"
          s!"  Library ({countStr}, top last{suffix}):"
        let libLines : List String :=
          if lib.isEmpty then [libHeader, "    (empty)"]
          else libHeader :: lib.toList.map (searchLibraryCardLine g ids)
        let title :=
          if ids.isEmpty then
            s!"{who} searches their library and graveyard for an artifact creature card (mana value ≤ {x}, CR 701.23a; no matching cards; library will be shuffled):"
          else
            s!"{who} searches their library and graveyard for an artifact creature card (mana value ≤ {x}, CR 701.23a; library will be shuffled):"
        some <| String.intercalate "\n" ([title, hint] ++ gyLines ++ libLines)
      else
        some s!"{who} is searching their library and graveyard (hidden)"
    else
      let lines := ids.toList.map (searchLibraryCardLine g ids)
      let hint :=
        if ids.isEmpty then "  decline  finish searching (find nothing)"
        else "  choose <id> (marked *)  or  decline (find nothing)"
      some <| String.intercalate "\n"
        ([s!"{who} searches their graveyard for an artifact creature card (mana value ≤ {x}; library is not shuffled):",
          hint] ++ lines)
  | _ => none

/-- Pending prompt while announcing targets (CR 601.2c). Several targets of
one instance of the word “target” are chosen together; each further
instance is a later announcement. -/
def chooseTargetsPending (g : Game) (p : PlayerId) : String :=
  let name := (g.player p).name
  match g.objectAwaitingTargets with
  | none => s!" [choose targets (CR 601.2c, {name})]"
  | some o =>
    let spec := g.targetSpecOf o
    let maxN := (g.announcedTargetBounds o).2
    if (o.triggeredAbility.bind TriggeredAbility.dividedDamage?).isSome ||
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

def header (g : Game) (viewer : Option PlayerId := none) : String :=
  let viewTag :=
    match viewer with
    | none => ""
    | some p => s!" [{g.player p |>.name}'s view]"
  let pending :=
    match g.pending with
    | .none => ""
    | .declareAttackers => " [declare attackers]"
    | .declareBlockers => " [declare blockers]"
    | .activateManaAbilities _ =>
      match pendingCostNotation g with
      | some cost => s!" [activate mana abilities (CR 601.2g); cost {cost}]"
      | none => " [activate mana abilities (CR 601.2g)]"
    | .chooseMode p =>
      s!" [choose a mode (CR 601.2b, {g.player p |>.name})]"
    | .chooseX p =>
      s!" [choose a value for X (CR 107.3a / 601.2b, {g.player p |>.name})]"
    | .chooseTargets p =>
      chooseTargetsPending g p
    | .sacrificePermanent p _ =>
      s!" [sacrifice a creature or artifact ({g.player p |>.name})]"
    | .discardForAdditionalCost p =>
      s!" [discard a card as an additional cost ({g.player p |>.name})]"
    | .sacrificeCreature p =>
      s!" [sacrifice a creature ({g.player p |>.name})]"
    | .declareMulligan p =>
      s!" [mulligan: {g.player p |>.name} may keep or mulligan (CR 103.5)]"
    | .putOnBottom p n =>
      let cards := if n == 1 then "1 card" else s!"{n} cards"
      s!" [mulligan: {g.player p |>.name} puts {cards} on the bottom (CR 103.5)]"
    | .scry p n _ =>
      s!" [scry {n} ({g.player p |>.name})]"
    | .surveil p n _ =>
      s!" [surveil {n} ({g.player p |>.name})]"
    | .mayDiscardDraw p n =>
      s!" [may discard a card, then draw {n} ({g.player p |>.name})]"
    | .chooseAdditionalCost p =>
      s!" [choose an additional cost (CR 601.2b, {g.player p |>.name})]"
    | .chooseSacrificeCreature p _ _ =>
      s!" [sacrifice a creature ({g.player p |>.name})]"
    | .chooseDiscardCard p _ =>
      s!" [discard a card ({g.player p |>.name})]"
    | .assignCombatDamage p true =>
      s!" [assign combat damage (CR 510.1c, {g.player p |>.name})]"
    | .assignCombatDamage p false =>
      s!" [assign combat damage (CR 510.1d, {g.player p |>.name})]"
    | .chooseLegend p name _ =>
      s!" [legend rule: {g.player p |>.name} keeps one {name} (CR 704.5j)]"
    | .chooseTriggerToStack p =>
      s!" [choose trigger order (CR 603.3b, {g.player p |>.name})]"
    | .mayPayGeneric p n =>
      s!" [may pay \{{n}} ({g.player p |>.name})]"
    | .chooseLibraryPlacement p _ =>
      match libraryPlacementTopLabel? g with
      | some topLabel =>
        s!" [choose {topLabel} (mode 1) or bottom (mode 2) ({g.player p |>.name})]"
      | none =>
        s!" [choose one ({g.player p |>.name})]"
    | .mayAttachEquipment p .. =>
      s!" [may attach Equipment ({g.player p |>.name})]"
    | .mayResolve p =>
      if isOptionalLibrarySearchMayResolve g then
        s!" [may search library ({g.player p |>.name}): accept or decline]"
      else
        s!" [may ({g.player p |>.name}): accept or decline]"
    | .tapHumans p =>
      s!" [tap Humans ({g.player p |>.name})]"
    | .payOrLetCounter p n spellId? =>
      if spellId?.isNone then
        s!" [pay \{{n}} or let the effect happen ({g.player p |>.name})]"
      else
        s!" [pay \{{n}} or let the spell be countered ({g.player p |>.name})]"
    | .payWard p _ cost chosen =>
      let who := g.player p |>.name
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
    | .recruitDiscard p =>
      s!" [recruit: discard a card ({g.player p |>.name})]"
    | .chooseKicker p =>
      s!" [announce kicker (CR 702.33, {g.player p |>.name})]"
    | .chooseRepeatableCost p tag =>
      let label :=
        match tag with
        | .multikicker => "multikicker (CR 702.33c)"
        | .squad => "squad (CR 702.157)"
        | .replicate => "replicate (CR 702.56)"
        | _ => "additional cost"
      s!" [announce {label} times ({g.player p |>.name})]"
    | .chooseGift p =>
      s!" [announce gift (CR 702.174, {g.player p |>.name})]"
    | .chooseTeamwork p =>
      s!" [announce teamwork (CR 702.194, {g.player p |>.name})]"
    | .chooseTeamworkCreatures p need =>
      s!" [tap creatures for teamwork {need} (CR 702.194, {g.player p |>.name})]"
    | .maySacrificeAnotherBolg p _ =>
      s!" [may sacrifice another creature ({g.player p |>.name})]"
    | .mayCastFromLooked p _ maxMv =>
      s!" [may cast a looked-at spell (mana value ≤ {maxMv}, {g.player p |>.name})]"
    | .mayPutLandFromHand p =>
      s!" [may put a land from hand onto the battlefield tapped ({g.player p |>.name})]"
    | .chooseTriggerOr p =>
      s!" [choose one ({g.player p |>.name})]"
    | .maySacArtifactOrDiscard p _ =>
      s!" [may sacrifice an artifact or discard a card ({g.player p |>.name})]"
    | .mayPutArtifactFromHand p _ =>
      s!" [may put an artifact from hand onto the battlefield ({g.player p |>.name})]"
    | .mayCastExiledElseDamage p cardId n .. =>
      let name :=
        match g.findObject? cardId with
        | some o => g.nameWithToken o
        | none => "the exiled card"
      s!" [may cast {name}, or {n} damage to each opponent ({g.player p |>.name})]"
    | .chooseProliferate p n =>
      s!" [proliferate ({n} more, CR 701.34, {g.player p |>.name})]"
    | .resolutionChoice p choice =>
      let what :=
        match choice with
        | .discardFromRevealedHand v _ => s!"choose a card from {(g.player v).name}'s hand to discard"
        | .mayWheel n .. => s!"may discard your hand and draw {n}"
        | .maySacrificePlaneswalker => "may sacrifice a planeswalker"
        | .topOrBottomDamage id .. =>
          let name := ((g.findObject? id).map (fun (o : GameObject) => g.nameWithToken o)).getD "the card"
          s!"put {name} on top (and be dealt damage) or on the bottom"
        | .sphinxsApproach _ => "may exile five cards named Sphinx's Approach"
        | .extrapolateReveal => "may reveal two cards from outside the game"
        | .extrapolatePick _ _ => "choose one of the revealed cards"
        | .mayPutMilledPermanent _ _ => "may put a milled permanent card into your hand"
        | .mayThen (.player (.searchLibrary _)) _ => "may search library (accept or decline)"
        | .mayThen .. => "may do it (accept or decline)"
        | .mayPayThen n .. => s!"may pay \{{n}} (accept or decline)"
        | .mayDiscardThen .. => "may discard a card (choose or decline)"
        | .discardThen .. => "discard a card"
        | .discardThenStun n _ => s!"discard {n} card(s)"
        | .maySacrificeThen .. => "may sacrifice a permanent (choose or decline)"
        | .mayMovePlusOne _ => "may remove a +1/+1 counter (accept or decline)"
        | .exileFromRevealedHand _ _ => "choose a nonland card to exile"
        | .castCopiesFree _ n left => s!"may cast up to {left} copies with total mana value {n} or less (cast or decline)"
        | .triggerModes _ n _ => if n == 2 then "choose two modes" else "choose a mode"
        | .upToTriggerModes _ n _ => s!"choose up to {n} mode(s), or decline to finish"
        | .stackTriggerUnusedMode _ _ available _ =>
          s!"choose an unused mode {available}"
        | .stackHydeMode _ =>
          "choose one: 0 +1/+1 counter, 1 remove a counter and draw"
        | .allianceMode _ available =>
          s!"choose an Alliance mode not yet chosen {available}: 0 \{G}\{G}\{G}, 1 +1/+1 on each creature, 2 scry 2 then draw"
        | .gollumMode _ available =>
          s!"choose a mode not yet chosen {available}: 0 +1/+1, 1 each opponent loses 2 and you gain 2, 2 draw"
        | .chooseKeyword _ options =>
          let names : List String :=
            (List.range options.size).map (fun i => s!"{i} {ToOracle.toOracle {} options[i]!}")
          "choose a keyword: " ++ String.intercalate ", " names
        | .sacrificeCreatureEach .. => "sacrifice a creature"
        | .discardTwo .. => "discard two cards"
        | .mayMoveAllCounters .. => "may move all counters (accept or decline)"
        | .crew _ _ n => s!"choose creatures with total power {n} to crew: choose <id> ..., or decline"
        | .costPicks _ picks paid =>
          let what := (picks[0]?.map CostPick.phrase).getD "pay the cost"
          let cancel := if paid then "" else ", or decline to cancel"
          s!"choose what to {what}: choose <id> ...{cancel}"
        | .chooseCostCounterKinds _ _ paid tid kinds _ _ nextInstr? =>
          let objName := ((g.findObject? tid).map (fun (o : GameObject) => g.nameWithToken o)).getD s!"object {tid.raw}"
          let opts := String.intercalate ", "
            ((List.range kinds.size).map (fun i => s!"{i} {CounterKind.oracleName kinds[i]!}"))
          let cancel :=
            if nextInstr?.isSome then ", or decline"
            else if paid then ""
            else ", or decline to cancel"
          s!"choose a counter kind to remove from {objName}: {opts}{cancel}"
        | .mayPayPickThen pick .. => s!"may {pick.phrase}: choose <id>, or decline"
        | .chooseCreatureType types =>
          s!"choose a creature type: {String.intercalate ", " ((List.range types.size).map (fun i => s!"{i} {types[i]!}"))}"
        | .maySacrificeAnotherCreatureForPower _ =>
          "may sacrifice another creature: choose <id>, or decline"
        | .maySacrificeAnotherForDrawTreasure _ =>
          "may sacrifice another creature or artifact: choose <id>, or decline"
        | .maySacrificeThese n _ =>
          s!"may sacrifice {n}: choose <id> ..., or decline"
        | .mayPaySymbolsThen .. => "may pay the cost (accept), or decline"
        | .attachAnyEquipment _ eligible =>
          s!"attach any number of Equipment ({eligible.size}): choose <id> ..., or decline"
        | .sacrificeLeastPower _ => "choose a creature tied for the least power: choose <id>"
        | .addManaColors left use =>
          s!"choose a color for {left} more mana ({use.label}): 0 white, 1 blue, 2 black, 3 red, 4 green"
        | .mayPayExtort _ => "extort: pay {W/B} (accept), or decline"
        | .mayDrawThenDiscard n k => s!"may draw {n} cards, then discard {k} (accept or decline)"
        | .sacrificeNontokenEach .. => "sacrifice a nontoken creature: choose <id>"
        | .mayCreateTokens _ n _ => s!"may create {n} token(s) (accept or decline)"
        | .mayBecomeBasePT _ pw tw => s!"may have base power and toughness become {pw}/{tw} (accept or decline)"
        | .mayRevealToHand _ eligible anyOrder =>
          let order := if anyOrder then " The rest go on the bottom in any order." else ""
          s!"may reveal one of {eligible.size} card(s): choose <id>, or decline.{order}"
        | .nickFuryPut _ eligible =>
          s!"may put one of {eligible.size} card(s) onto the battlefield: choose <id>, or decline"
        | .nickFuryMayTransform _ _ => "may transform it (accept), or decline"
        | .orderLibraryBottom ids =>
          s!"put {ids.size} card(s) on the bottom in any order: choose <id> ... with the first card on the bottom"
        | .chooseCards ids max purpose =>
          let what :=
            match purpose with
            | .toHand true => "choose one card for your hand"
            | .toHand false => s!"choose up to {max} card(s) for your hand"
            | .creaturesToBattlefield => "put any number of creature cards onto the battlefield"
            | .landsTappedGainLife _ => "put any number of land cards onto the battlefield tapped"
            | .keepDestroyRest => s!"choose up to {max} creature(s) to keep"
            | .amassArmy subtype n _ => s!"choose an Army to amass {subtype}s {n}"
            | .putCounters kind n _ => s!"choose up to {max} permanent(s) to put {kind.countersPhrase n} on"
          s!"{what} ({ids.size} card(s)): choose <id> ..., or decline"
        | .blackGatePlayer _ players =>
          let names := (List.range players.size).map (fun i =>
            s!"{i} {(g.player players[i]!).name}")
          s!"choose a player with the most life: {String.intercalate ", " names}"
        | .mayPayManaForReflexive cost maxTimes _ _ =>
          let shown := String.join (cost.toList.map toString)
          if maxTimes > 1 then s!"may pay {shown} up to {maxTimes} times: mode <times>, or decline"
          else s!"may pay {shown}: accept or decline"
        | .mayTapSourceThen .. => "may tap it: accept or decline"
        | .hawkeyeModes left _ _ =>
          s!"choose up to {left} modes: 0 Net, 1 Explosive, 2 Boomerang (mode <n>), or decline to stop"
        | .discardThenDraw => "discard a card, then draw: choose <id>"
        | .newTargetsForCopies copies =>
          s!"choose a new target for the copy ({copies.size} left): choose <id>, or decline to keep it"
        | .newTargetsForCopySlot copies slotIdx _ =>
          s!"choose a new target for slot {slotIdx + 1} of the copy ({copies.size} left): choose <id>, or decline to keep it"
        | .mayCastCascade .. => "cascade: cast the exiled card without paying its mana cost (accept), or decline"
        | .mayCastGrima .. => "may cast the exiled instant or sorcery without paying its mana cost (accept), or decline"
        | .palantirMayDraw .. => "may have that player draw a card (accept), or decline"
        | .mayCastCopy _ => "may cast the copy without paying its mana cost (accept), or decline"
        | .mayDiscardHandBalin _ => "may discard your hand, then draw that many (accept), or decline"
        | .mayDiscardHandDrawFixed n => s!"may discard your hand and draw {n} (accept), or decline"
        | .sacrificeDamager .. => "choose a creature that dealt combat damage: choose <id>"
        | .mayCastInstantSorceryFromHand eligible =>
          s!"may cast an instant or sorcery from your hand ({eligible.size}): choose <id>, or decline"
        | .mayCastUpToFromExile eligible left =>
          s!"may cast up to {left} of {eligible.size} exiled cards without paying their mana costs: choose <id>, or decline"
        | .mayCastSuspended cardId =>
          let nm := ((g.findObject? cardId).map g.name).getD s!"#{cardId.raw}"
          s!"may cast suspended {nm} without paying its mana cost (accept / choose #{cardId.raw}), or decline"
        | .hydeMode _ => "choose one: 0 +1/+1 counter, 1 remove a counter and draw"
        | .hydeRemoveCounter _ => "remove a counter from a creature you control: choose <id>"
        | .sheHulkMayDamage amount _ _ =>
          s!"may have The Sensational She-Hulk deal {amount} damage (accept), or decline"
        | .widowMayCounter .. =>
          "may put a +1/+1 counter on Black Widow (accept); otherwise you may cast the exiled card"
        | .ultronMayPay _ => "may pay {2} to copy the artifact (accept), or decline"
        | .visionMode _ available =>
          let names := available.toList.map (fun m =>
            if m == 0 then "0 double strike"
            else if m == 1 then "1 indestructible"
            else "2 draw a card")
          s!"choose one that hasn't been chosen this turn: {String.intercalate ", " names}"
        | .moonstoneMayExile _ =>
          "may exile the discarded card and play it until the end of your next turn (accept), or decline"
        | .tricksterLibrary .. =>
          "put that creature second from the top of your library (top), or on the bottom (bottom)"
        | .mayDrawThenEachOpponentDraws n =>
          s!"may draw {n} (accept); if you do, each opponent draws a card"
        | .mayPutHeroFromHandOrDraw ids =>
          s!"may put a Hero creature card from your hand onto the battlefield ({ids.size}), or decline to draw"
        | .oddOrEvenDestroy _ => "choose even (0) or odd (1)"
        | .visionQuestZones .. =>
          "search your library as well (accept), or only your graveyard (decline)"
        | .visionQuestPick ids _ shuffle =>
          if shuffle && !canSeeSearch g viewer p then
            "searching library and graveyard"
          else if ids.isEmpty then
            "search for an artifact creature card: no matching cards (decline to finish and shuffle)"
          else
            s!"choose an artifact creature card ({ids.size}), or decline to find nothing"
        | .kingpinMayPay2Life => "may pay 2 life (accept), or decline"
        | .daredevilMayExile _ => "may exile the top card of your library (accept), or decline"
        | .exploreMayGraveyard _ =>
          "may put the revealed card into your graveyard (accept), or decline"
        | .mayChangeSpellTarget .. =>
          "may choose a new target for the spell: choose <id>, or decline to keep it"
        | .mayCastCards eligible withoutPaying exileInstead _ =>
          let pay := if withoutPaying then "without paying" else "paying its cost"
          let exile := if exileInstead then ", exiling an instant or sorcery instead" else ""
          s!"may cast one of {eligible.size} card(s) {pay}{exile}: cast <id>, or decline"
        | .mayCastFromGraveyard eligible =>
          s!"may cast an artifact, instant, or sorcery from your graveyard ({eligible.size} card(s)): cast <id>, or decline"
        | .maySearchLibrary _ _ dest _ kind =>
          if dest == SearchDest.battlefieldFromHandOrLibrary then
            s!"may search library as well as hand for {kind}: accept, or decline for hand only"
          else
            s!"may search for {kind}: accept, or decline"
        | .searchLibrary eligible count dest _ kind =>
          if dest == SearchDest.battlefieldFromHandOnly then
            if canSeeSearch g viewer p then
              s!"search hand for {kind}: choose up to {count} of {eligible.size} card(s), or decline to find nothing"
            else
              s!"searching hand for {kind}"
          else if canSeeSearch g viewer p then
            if eligible.isEmpty then
              s!"search for {kind}: no matching cards (decline to finish and shuffle)"
            else if dest == SearchDest.handDistinctNames && count > 1 then
              s!"search for {kind}: choose up to {count} of {eligible.size} card(s) with different names, or decline to find nothing"
            else
              s!"search for {kind}: choose up to {count} of {eligible.size} card(s), or decline to find nothing"
          else
            s!"searching library for {kind}"
        | .zemoBoastExile .. =>
          "exile black cards with 15+ black mana symbols from your graveyard: choose <id> ..., or decline"
        | .riddlesSplit looked =>
          s!"separate {looked.size} cards into a face-up pile (choose <id> ...) and a face-down pile, or decline for all face-down"
        | .riddlesChoosePile .. =>
          "choose the face-up pile for that player's hand (accept), or the face-down pile (decline)"
        | .palisadeCreatureType types =>
          s!"choose a creature type: {String.intercalate ", " ((List.range types.size).map (fun i => s!"{i} {types[i]!}"))}"
        | .worldsPutCreatures eligible =>
          s!"may put any number of creature cards from your hand ({eligible.size}): choose <id> ..., or decline"
        | .revealPutCreatures _ creatures anyNumber =>
          if anyNumber then
            s!"put any number of creature cards ({creatures.size}): choose <id> ..., or decline"
          else
            s!"may put a creature card ({creatures.size}): choose <id>, or decline"
        | .chooseEnteringAttackTarget remaining _ _ =>
          let options := match remaining[0]? with | some item => item.options | none => #[]
          let names := (List.range options.size).map (fun i =>
            match options[i]! with
            | AttackTarget.player pid => s!"{i} {(g.player pid).name}"
            | AttackTarget.planeswalker oid | AttackTarget.battle oid =>
              let nm := ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
              s!"{i} {nm} (#{oid.raw})")
          s!"choose what it enters attacking ({remaining.size} left): {String.intercalate ", " names}"
        | .chooseTokenCopyObject ids _ count .. =>
          let names := ids.toList.map fun oid =>
            let nm := ((g.findObject? oid).map g.name).getD s!"#{oid.raw}"
            s!"{nm} (#{oid.raw})"
          s!"choose an object to copy ({count} token(s)): choose <id> from {String.intercalate ", " names}"
        | .mayBeginOnBattlefield ids =>
          s!"may begin the game with it on the battlefield ({ids.size} left): accept, or decline"
        | .replaceDrawRevealLandOrNonland .. =>
          "choose land (0) or nonland (1) for draw replacement"
        | .orderLibraryTop ids =>
          s!"put {ids.size} card(s) on top in any order: choose <id> ... with the last card on top"
        | .chooseColorForStep =>
          "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"
        | .reselectAttackTarget remaining _ _ =>
          let atkName := match remaining[0]? with
            | some atkId => ((g.findObject? atkId).map g.name).getD s!"#{atkId.raw}"
            | none => "the attacking creature"
          s!"choose what {atkName} is attacking ({remaining.size} left): choose <id> or mode"
      s!" [{what} ({g.player p |>.name})]"
    | .mayHaveVillainConnive p _ villainId =>
      let who :=
        match g.findObject? villainId with
        | some o => g.nameWithToken o
        | none => "the Villain"
      s!" [may have {who} connive ({g.player p |>.name})]"
    | .resolveRandom req =>
      match req with
      | .shuffleLibrary p =>
        s!" [shuffle {(g.player p).name}'s library (--norandom)]"
      | .orderInto _ dest _ =>
        let destName :=
          match dest with
          | .library p => s!"{(g.player p).name}'s library"
          | .hand p => s!"{(g.player p).name}'s hand"
          | .graveyard p => s!"{(g.player p).name}'s graveyard"
          | .battlefield => "the battlefield"
          | .stack => "the stack"
          | .exile => "exile"
          | .command => "command"
          | .ante => "ante"
          | .outside p => s!"{(g.player p).name}'s cards outside the game"
        s!" [supply a random order into {destName} (--norandom)]"
      | .chooseObject _ =>
        " [pick the randomly chosen object (--norandom)]"
      | .chooseIndex n =>
        if n == 2 then " [coin toss (--norandom)]"
        else s!" [random index 0..{n - 1} (--norandom)]"
    | .chooseReplacement p choices =>
      let who := g.player p |>.name
      if let some n := choices.findSome? (fun (c : ReplacementId) =>
          match c.kind with | .entersUntappedPayLife n => some n | _ => none) then
        s!" [pay {n} life (accept), or it enters tapped (decline) ({who})]"
      else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersTappedDeclineBehold) then
        s!" [behold to enter untapped (choose <id> / accept), or enter tapped (decline) ({who})]"
      else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersTappedDeclineRevealHand) then
        s!" [reveal a matching land from hand to enter untapped (choose <id> / accept), or enter tapped (decline) ({who})]"
      else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.declineEntersAsCopy) then
        s!" [may enter as a copy of a creature until end of turn (choose <id> / accept), or decline ({who})]"
      else if choices.any (fun c => match c.kind with | .asEntersChooseColor _ => true | _ => false) then
        s!" [choose a color as it enters: 0 white, 1 blue, 2 black, 3 red, 4 green ({who})]"
      else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersChooseCreatureTypePrompt) then
        s!" [choose a creature type as it enters: name <type> ({who})]"
      else if choices.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.asEntersChooseCardNamePrompt) then
        s!" [name a nonland card as it enters: name <card name> ({who})]"
      else if choices.any (fun c => match c.kind with | .asEntersChooseOdd _ => true | _ => false) then
        s!" [choose even (0) or odd (1) as it enters ({who})]"
      else if choices.any (fun c => match c.kind with | .asEntersChooseCardType _ => true | _ => false) then
        s!" [choose a card type as it enters ({who})]"
      else if choices.any (fun c => match c.kind with | .asEntersChooseAnchor _ => true | _ => false) then
        s!" [choose Mardu (0) or Jeskai (1) as it enters ({who})]"
      else
        s!" [choose which replacement effect applies next ({choices.size} choices, CR 616.1, {who})]"
  let result :=
    match g.result with
    | none => ""
    | some (.won p) => s!"  RESULT: {g.player p |>.name} wins"
    | some .draw => "  RESULT: draw"
  if g.openingHandsPending then
    s!"Opening hands{viewTag}{pending}{result}"
  else
    s!"Turn {g.turnNumber} · {g.step} · priority: {g.player g.priority |>.name}{viewTag}{pending}{result}"

def snapshot (g : Game) (viewer : Option PlayerId := none) : String :=
  let players := g.players.toList.map (fun pl => playerBlock g pl viewer)
  let exiled := g.objects.filter (fun o => o.zone == .exile)
  let exileBlock :=
    if exiled.isEmpty then []
    else
      let lines := exiled.toList.map (fun o => s!"  {exileLine g o}")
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
  String.intercalate "\n\n"
    (header g viewer :: cost ++ assign ++ legend ++ triggerOrder ++ librarySearch ++
      libraryPlacement ++
      [stackBlock g, battlefieldBlock g] ++ players ++ exileBlock)

/-- Hide draws and library rearrangements that `viewer` is not allowed to see
(CR 401.2, 402.3, 103.5, 701.22). Other log lines are public. -/
def redactLogLine (g : Game) (viewer : PlayerId) (line : String) : String :=
  Id.run do
    for pl in g.players do
      if pl.id != viewer then
        let drawPrefix := s!"{pl.name} draws "
        if line.startsWith drawPrefix then
          return s!"{pl.name} draws a card"
        let putsPrefix := s!"{pl.name} puts "
        if line.startsWith putsPrefix && line.endsWith " on the bottom of their library" then
          return s!"{pl.name} puts a card on the bottom of their library"
        if line.startsWith putsPrefix && line.endsWith " on top of their library" then
          return s!"{pl.name} puts a card on top of their library"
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
  after.players.filter (fun pl => (before.player pl.id).life != pl.life)

/-- Current mana pool, matching the snapshot's `mana {pool}` fragment. -/
def manaLine (pl : Player) : String :=
  s!"{pl.name} — mana {pl.manaPool}"

/-- Players whose mana pools differ between two game states. -/
def changedManaPools (before after : Game) : Array Player :=
  after.players.filter (fun pl => (before.player pl.id).manaPool != pl.manaPool)

/-- Player-facing name of a zone, using seat names rather than `Player N`. -/
def zoneLabel (g : Game) : Zone → String
  | .library p => s!"{g.player p |>.name}'s library"
  | .hand p => s!"{g.player p |>.name}'s hand"
  | .graveyard p => s!"{g.player p |>.name}'s graveyard"
  | .battlefield => "battlefield"
  | .stack => "stack"
  | .exile => "exile"
  | .command => "command"
  | .ante => "ante"
  | .outside p => s!"{g.player p |>.name}'s cards outside the game"

/-- Object identities currently occupying `z`, in zone order. -/
def zoneObjectIds (g : Game) : Zone → Array ObjectId
  | .library p => (g.player p).library
  | .hand p => (g.player p).hand
  | .graveyard p => (g.player p).graveyard
  | .stack => g.stack.map (fun e => e.objectId)
  | .battlefield => g.battlefield.map (·.id)
  | .exile => g.objects.filter (fun o => o.zone == .exile) |>.map (·.id)
  | .command => g.objects.filter (fun o => o.zone == .command) |>.map (·.id)
  | .ante => g.objects.filter (fun o => o.zone == .ante) |>.map (·.id)
  | .outside p => g.objects.filter (fun o => o.zone == .outside p) |>.map (·.id)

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
    | .battlefield => battlefieldView before != battlefieldView after
    | .stack => stackView before != stackView after
    | .library p =>
      zoneObjectIds before z != zoneObjectIds after z ||
        scryLook before p != scryLook after p
    | _ => zoneObjectIds before z != zoneObjectIds after z)

def zoneLine (g : Game) (z : Zone) (id : ObjectId) : String :=
  match g.findObject? id with
  | none => s!"{id} (missing)"
  | some o =>
    match z with
    | .hand _ | .graveyard _ => handLine g id
    | .battlefield => objectLine g o
    | .stack =>
      match g.stack.find? (fun e => e.objectId == o.id) with
      | some e => stackObjectLine g e true
      | none => s!"{o.id} {g.nameWithToken o}{stackCreatureStats g o}{stackFaceExtras g o}{sourceClause g o}"
    | .exile => exileLine g o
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
    let looked := scryLook g owner
    if looked.isEmpty || !canSeeScry viewer owner then
      title
    else
      let lines := looked.toList.map (scryCardLine g)
      title ++ ":\n  looking at (top last):\n  " ++ String.intercalate "\n  " lines
  | _ =>
    if !canSeeZoneFaces viewer z then
      title
    else if shown.isEmpty then
      s!"{title}: (empty)"
    else
      let lines :=
        match z with
        | .battlefield => battlefieldGroupLines g
        | _ => shown.toList.map (zoneLine g z)
      title ++ ":\n  " ++ String.intercalate "\n  " lines

end Mtg.Demo.Render
