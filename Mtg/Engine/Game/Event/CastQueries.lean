import Mtg.Engine.Game.Event.Tasks

/-!
# Cast, Stack & LKI `GameEvent` Queries (`Game.Event.CastQueries`)

Stack/cast-history queries (`stackSpellIdOf` through `expiredEffects`), compiling
in parallel with `Event.TurnQueries` and `Event.Constructors`.
-/

namespace Mtg.Engine
namespace GameEvent

/-- If `id` is a permanent that entered the battlefield from the stack (or later
left the battlefield), return the stack `ObjectId` it resolved from (CR 400.7d);
otherwise `id`. -/
def stackSpellIdOf (events : Array GameEvent) (id : ObjectId) : ObjectId :=
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.zone (.moved before after .stack .battlefield verb ..)) =>
      if verb != .counter && after.id == some cur then before.id.getD cur else cur
    | .rules (.zone (.moved before after .battlefield _ ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | _ => cur) id

/-- Resolve `spell` back through `ZoneEvent.moved` (`.stack → .battlefield`) and
`StackObjectEvent.copied` to the root spell id on the stack (CR 400.7d / 707.10). -/
def rootCopiedSpellId (events : Array GameEvent) (spell : ObjectId) : ObjectId :=
  let sid := stackSpellIdOf events spell
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.stackObject (.copied original copy _)) =>
      if copy.id == some cur then original else cur
    | _ => cur) sid

/-- Last known targets of stack object `oid` from `events`, walking backward through
`CastEvent.targeted` and `StackObjectEvent.copied` ancestry so copied stack spells
retain their inherited (or retargeted) targets after leaving the stack
(CR 608.2h / 707.10c). -/
def lastKnownTargetsOf? (events : Array GameEvent) (oid : ObjectId) : Option (Array Target) :=
  if oid == noSourceSentinelId then none
  else Id.run do
    let mut curId := oid
    for h : revIdx in [0:events.size] do
      have hrev : revIdx < events.size := h.upper
      let idx := events.size - 1 - revIdx
      match (events[idx]'(by omega)).change with
      | .rules (.cast (.targeted tid ts _ _)) =>
        if tid == curId then return some ts
      | .rules (.stackObject (.copied original copy _)) =>
        if copy.id == some curId then
          curId := original
      | _ => pure ()
    return none

/-- Whether `id` (or the spell `id` resolved from, CR 400.7d) is an uncast stack
copy created directly on `.stack` via `StackObjectEvent.copied` (CR 707.10), as
opposed to a cast card-copy (`CR 707.12` / Ruling 742). -/
def isUncastStackCopy (events : Array GameEvent) (id : ObjectId) : Bool :=
  let sid := stackSpellIdOf events id
  let createdViaStackCopy :=
    events.any fun e =>
      match e.change with
      | .rules (.stackObject (.copied _ copy _)) =>
        copy.id == some sid || copy.id == some id
      | .rules (.zone (.moved _ after _ .stack ..)) =>
        after.isCopy && (after.id == some sid || after.id == some id)
      | _ => false
  let hasCastEvent :=
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
      | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
      | _ => false
  createdViaStackCopy && !hasCastEvent

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast and is not
an uncast stack copy (CR 707.10 / 707.12). -/
def wasCast (events : Array GameEvent) (id : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events id then false
  else
    let sid := stackSpellIdOf events id
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
      | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
      | .rules (.zone (.moved before after .stack .battlefield ..)) =>
        (after.id == some id || after.id == some sid) && !before.isCopy && !after.isCopy
      | .rules (.zone (.moved _ after _ .stack .cast ..)) =>
        after.id == some sid || after.id == some id
      | _ => false

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast during `turn`
and is not an uncast stack copy (CR 702.16 / Emrakul, the World Anew). -/
def wasCastThisTurn (events : Array GameEvent) (turn : Nat) (id : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events id then false
  else
    let sid := stackSpellIdOf events id
    events.any fun e =>
      e.turn == turn &&
        match e.change with
        | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
        | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
        | .rules (.zone (.moved _ after _ .stack .cast ..)) =>
          after.id == some sid || after.id == some id
        | _ => false

/-- The cast of `spell` (or the spell `spell` resolved from, CR 400.7d) was from a graveyard. -/
def castFromGraveyard (events : Array GameEvent) (spell : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ (.graveyard _))) => s.id == some sid || s.id == some spell
      | .rules (.cast (.proposed obj _ (.graveyard _) _)) => obj == sid || obj == spell
      | .rules (.cast (.proposed obj _ _ (.alternative "flashback"))) => obj == sid || obj == spell
      | .rules (.cast (.proposed obj _ _ (.alternative "harmonize"))) => obj == sid || obj == spell
      | .rules (.cast (.proposed obj _ _ (.alternative "escape"))) => obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.graveyard _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false

/-- The cast of `spell` (or the spell `spell` resolved from, CR 400.7d) was from a hand. -/
def castFromHand (events : Array GameEvent) (spell : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ (.hand _))) => s.id == some sid || s.id == some spell
      | .rules (.cast (.proposed obj _ (.hand _) _)) => obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.hand _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false

/-- The cast of `spell` was from its controller's own hand (CR 702.88a Rebound). -/
def castFromControllersHand (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s caster (.hand owner))) =>
        (s.id == some sid || s.id == some spell) && owner == caster
      | .rules (.cast (.proposed obj caster (.hand owner) _)) =>
        (obj == sid || obj == spell) && owner == caster
      | _ => false

/-- The cast of `spell` happened during its controller's main phase (CR 601.2i, e.g. Return to Dust).
Copies of spells are never cast and return `false`. -/
def castDuringControllersMainPhase (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) =>
        (s.id == some sid || s.id == some spell) && s.castDuringMainPhase
      | _ => false

/-- `spell` was proposed as a prepared spell copy (`way == .alternative "prepare"`). -/
def isPreparedSpell (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "prepare"))) => obj == sid || obj == spell
    | _ => false

/-- `spell` was proposed or announced for its flashback cost (CR 702.34a). -/
def castWithFlashback (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "flashback"))) => obj == sid || obj == spell
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell) && costs.contains .flashback
    | _ => false

/-- `spell` was cast using its jump-start ability (CR 702.133a).
Uncast copies of a spell on the stack were not cast using jump-start (CR 707.10). -/
def castWithJumpStart (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.proposed obj _ _ (.alternative "jump-start"))) => obj == sid || obj == spell
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == sid || obj == spell) && costs.contains .jumpStart
      | _ => false

/-- `spell` was proposed or announced for its harmonize cost (CR 702.180a). -/
def castWithHarmonize (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "harmonize"))) => obj == sid || obj == spell
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell) && costs.contains .harmonize
    | _ => false

/-- `spell` (or the spell it is a stack copy of, CR 707.10) was proposed or announced
for its mutate cost (CR 702.140a). -/
def castWithMutate (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "mutate"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .mutate
    | _ => false

/-- `spell` was proposed or announced for its evoke cost (CR 702.74a). -/
def castForEvoke (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "evoke"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .evoke
    | _ => false

/-- `spell` was proposed or announced for its warp cost (CR 702.185a). -/
def castForWarp (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "warp"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .warp
    | _ => false

/-- `spell` (or the spell it is a stack copy of) was cast via its own printed static alternative cost
(CR 118.9 / 707.10, e.g. Baleful Mastery). -/
def wasSelfAltCostPaid (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .selfAltCost
    | _ => false

/-- `spell` (or the stack spell it resolved from, CR 400.7d) was proposed or announced for its
blitz cost (CR 702.152a). Uncast stack copies of a blitzed spell were not cast and did not pay
their own blitz cost (CR 707.10), so this matches only `sid`/`spell` and rejects
`isUncastStackCopy`. -/
def castForBlitz (events : Array GameEvent) (spell : ObjectId) : Bool :=
  if isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.proposed obj _ _ (.alternative "blitz"))) =>
        obj == sid || obj == spell
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == sid || obj == spell) && costs.contains .blitz
      | _ => false

/-- `spell` (or the stack spell it resolved from, CR 400.7d) was proposed or announced for its
dash cost (CR 702.109a). Uncast stack copies of a dashed spell were not cast and did not pay
their own dash cost (CR 707.10), so this matches only `sid`/`spell` and rejects
`isUncastStackCopy`. -/
def castForDash (events : Array GameEvent) (spell : ObjectId) : Bool :=
  if isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.proposed obj _ _ (.alternative "dash"))) =>
        obj == sid || obj == spell
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == sid || obj == spell) && costs.contains .dash
      | _ => false

/-- `spell` (or the stack spell it resolved from, CR 400.7d) was cast at non-sorcery time using
its own flash-with-cleanup-sacrifice ability (e.g. Necromancy ruling 166). -/
def castWithFlashSacrificeAtCleanup (events : Array GameEvent) (spell : ObjectId) : Bool :=
  if isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == sid || obj == spell) && costs.contains .flashSacrificeAtCleanup
      | _ => false

/-- Number of Phyrexian mana symbols paid with 2 life while casting `spell`
(CR 107.4f / 702.150a Compleated; ignores non-Phyrexian life payments and non-cast entries). -/
def phyrexianLifePaidCount (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == sid || obj == spell || obj == root then
        acc + (costs.filter (· == .phyrexianLife)).size
      else acc
    | _ => acc) 0

/-- `spell` (or the spell that became permanent `spell` as it resolved, CR 400.7d)
escaped: it was cast from a graveyard with an escape ability (CR 702.138b).
Uncast copies of a spell on the stack (and tokens they become per CR 707.10f)
were not cast from a graveyard, so they did not escape (CR 702.138b / 707.10). -/
def castForEscape (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    let fromGy := events.any fun e =>
      match e.change with
      | .rules (.cast (.proposed obj _ (.graveyard _) _)) =>
        obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.graveyard _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false
    let withEscape := events.any fun e =>
      match e.change with
      | .rules (.cast (.proposed obj _ (.graveyard _) (.alternative "escape"))) =>
        obj == sid || obj == spell
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == sid || obj == spell) && costs.contains .escape
      | _ => false
    fromGy && withEscape

/-- `spell` was proposed or announced for its mayhem cost (CR 702.187b). -/
def castForMayhem (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "mayhem"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .mayhem
    | _ => false

/-- `spell` (or the spell it was copied from) was proposed or announced for its madness cost
(CR 702.35a / 707.10). -/
def castForMadness (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "madness"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .madness
    | _ => false

/-- `spell` was proposed or announced for its web-slinging cost (CR 702.188a). -/
def castForWebSlinging (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "web-slinging"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .webSlinging
    | _ => false

/-- `spell` was a foretold card before it was cast from exile (CR 702.143c).
Uncast copies of a foretold spell on the stack were not foretold (CR 707.10). -/
def wasCastForetold (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.proposed obj _ _ (.alternative "foretell"))) =>
        obj == sid || obj == spell
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == sid || obj == spell) && costs.contains .foretell
      | _ => false

/-- `spell` was proposed or announced for its bestow cost (CR 702.103a). -/
def castForBestow (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "bestow"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .bestow
    | _ => false

/-- `spell` (or the spell it was copied from) was proposed or announced for its freerunning
cost (CR 702.173a / 707.10 / 400.7d). -/
def castForFreerunning (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "freerunning"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .freerunning
    | _ => false

/-- `spell` (or the spell it resolved from / was copied from) was proposed or announced for its
surge cost (CR 702.117a / 707.10 / 400.7d). -/
def castForSurge (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "surge"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .surge
    | _ => false

/-- `spell` (or the spell it resolved from / was copied from) was proposed or announced for its
prowl cost (CR 702.76a / 707.10 / 400.7d). -/
def castForProwl (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "prowl"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .prowl
    | _ => false

/-- `spell` (or the spell it resolved from / was copied from) was proposed or announced for its
emerge cost (CR 702.119a–b / 707.10 / 400.7d). -/
def castForEmerge (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "emerge"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) &&
        costs.any fun | .emerge _ => true | _ => false
    | _ => false

/-- `spell` (or the spell it was copied from) was cast for its overload cost (CR 702.96a / 707.10). -/
def castOverloaded (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "overload"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .overload
    | _ => false

/-- `spell` (or the spell it was copied from) was cast for its cleave cost (CR 702.148a / 707.10). -/
def castWithCleave (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "cleave"))) =>
      obj == sid || obj == spell || obj == root
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == sid || obj == spell || obj == root) && costs.contains .cleave
    | _ => false

/-- Pre-cast `ObjectId` that moved onto `.stack` to become `spell` (CR 400.7), or `spell` itself. -/
def castOriginIdOf (events : Array GameEvent) (spell : ObjectId) : ObjectId :=
  let sid := stackSpellIdOf events spell
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.zone (.moved before after _ .stack ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | _ => cur) sid

/-- Number of times `spell` (or the spell it resolved/copied from) was kicked (CR 702.33a–c / 707.10). -/
def timesKicked (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.foldl (fun s c =>
          match c with
          | .kicker => s + 1
          | .multikicker n => s + n
          | _ => s) acc
      else acc
    | _ => acc) 0

/-- Whether `spell` (or the spell it resolved/copied from) was kicked with its specific `cost` kicker
(CR 702.33b / 707.10, e.g. Wastescape Battlemage). -/
def wasKickedWith (events : Array GameEvent) (spell : ObjectId) (cost : ManaCost) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .kickerCost mc => mc == cost | _ => false)
    | _ => false

/-- Number of times `spell`'s squad cost was paid (CR 702.157a / 707.10). -/
def timesSquad (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .squad n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of offspring costs paid for `spell` (CR 702.175a–b / 707.10). -/
def timesOffspring (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.foldl (fun s c =>
          match c with
          | .offspring n _ => s + n
          | _ => s) acc
      else acc
    | _ => acc) 0

/-- Per-instance paid `OffspringOrigin` records for `spell` (CR 702.175a–b / 707.10).
Each entry identifies the exact printed occurrence or grant source paid during announcement
so removing a paid instance (printed or granted) never causes a distinct unpaid instance
— even one with an identical cost — to trigger. -/
def paidOffspringOrigins (events : Array GameEvent) (spell : ObjectId) : Array OffspringOrigin :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.foldl (fun s c =>
          match c with
          | .offspring n orig =>
            if n == 0 then s else s ++ Array.replicate n orig
          | _ => s) acc
      else acc
    | _ => acc) #[]

/-- Number of times `spell`'s replicate cost was paid (CR 702.56a / 707.10). -/
def timesReplicate (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .replicate n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of casualty costs paid for `spell` (CR 702.153a / 707.10). -/
def timesCasualty (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .casualty n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of conspire costs paid for `spell` (CR 702.78a / 707.10). -/
def timesConspire (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .conspire n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Total number of mode occurrences chosen for `spell` (CR 700.2 / Riku of Many Paths).
Counts every time a mode was chosen, including repeated modes. -/
def modesChosenCount (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj modes _ _)) =>
      if (obj == spell || obj == sid || obj == root) && !modes.isEmpty then
        some modes.size
      else none
    | _ => none).getD 0

/-- `spell` was kicked (or copied from a kicked spell, CR 702.33 / 707.10 / 400.7d). -/
def wasKicked (events : Array GameEvent) (spell : ObjectId) : Bool :=
  timesKicked events spell > 0

/-- `spell` (or the spell it resolved from / was copied from on the stack) was bargained
(CR 702.166b / 707.10 / 400.7d). Copies of permanents created on the battlefield
were not bargained (WOE ruling 102). -/
def wasBargained (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .bargain _ => true | _ => false)
    | _ => false

/-- `spell` was cast with its Entwine cost paid (or copied from an entwined spell,
CR 702.42a–b / 707.10 / 400.7d). -/
def wasEntwined (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .entwine => true | _ => false)
    | _ => false

/-- `spell` was cast with a Buyback cost paid (or copied from a bought-back spell,
CR 702.27a / 707.10 / 400.7d). -/
def wasBuybackPaid (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .buyback => true | _ => false)
    | _ => false

/-- Recipient promised a gift as `spell` was cast (or copied, CR 707.10 / 400.7d). -/
def giftPromisedTo? (events : Array GameEvent) (spell : ObjectId) : Option PlayerId :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.findSome? (fun | .gift p => some p | _ => none)
      else none
    | _ => none

/-- A gift was promised as `spell` was cast (or copied, CR 707.10). -/
def giftPromised (events : Array GameEvent) (spell : ObjectId) : Bool :=
  (giftPromisedTo? events spell).isSome

/-- `spell` was cast using teamwork (or copied from a teamwork spell, CR 707.10). -/
def teamwork (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .teamwork _ => true | _ => false)
    | _ => false

/-- Sneak attack target recorded when `spell` was cast (or copied, CR 707.10).
Returns `some atkTarget?` when sneak was paid, or `none` when sneak was not paid. -/
def sneakAttackTarget? (events : Array GameEvent) (spell : ObjectId) : Option (Option AttackTarget) :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.findSome? (fun | .sneak _ atk => some atk | _ => none)
      else none
    | _ => none

/-- `spell` (or its copied root) had its sneak cost paid during `turn` (CR 702.190a). -/
def sneakPaidOnTurn (events : Array GameEvent) (spell : ObjectId) (turn : Nat) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    e.turn == turn &&
      match e.change with
      | .rules (.cast (.announced obj _ _ costs)) =>
        (obj == spell || obj == sid || obj == root) &&
          costs.any (fun | .sneak _ _ => true | _ => false)
      | _ => false

/-- `spell` (or the spell it was copied from) had a `quality` card or permanent
beheld as an additional cost to cast it (CR 701.4 / 707.10). -/
def beheldFor (events : Array GameEvent) (spell : ObjectId) (quality : CardSubtype) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.beheld _ q)), some (.costPayment .behold _ (some aid)) =>
      q == quality && (aid == spell || aid == sid || aid == root)
    | _, _ => false

/-- `spell` (or the spell it was copied from) had an optional additional cost paid
as it was cast (CR 118.8 / 707.10, e.g. Hulk's Thunderclap). -/
def additionalCostPaid (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any fun
          | .kicker | .entwine | .behold _ | .chooseTypeAndBehold _ _ | .sacrifice _ | .discard _ | .gift _ | .teamwork _ | .waterbend _ | .collectEvidence _ => true
          | .multikicker n | .squad n | .replicate n | .casualty n | .conspire n | .blight n | .genericMana n => n > 0
          | _ => false
    | _ => false

/-- `spell` was cast by `caster` from any zone other than `caster`'s hand (CR 400.7d / 707.10,
e.g. Alex Wilder, Runaway). Uncast copies return `false`. -/
def castByFromOtherThanHand (events : Array GameEvent) (spell : ObjectId) (caster : PlayerId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s q fromZ)) =>
        (s.id == some sid || s.id == some spell) && q == caster && fromZ != .hand caster
      | .rules (.cast (.proposed obj q fromZ _)) =>
        (obj == sid || obj == spell) && q == caster && fromZ != .hand caster
      | _ => false

/-- `spell` was cast for its beam me up cost (or copied from a beam-me-up spell, CR 702.196a / 707.10). -/
def beamMeUpPaid (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .beamMeUp _ => true | _ => false)
    | .rules (.cast (.proposed obj _ _ (.alternative "beam me up"))) =>
      obj == spell || obj == sid || obj == root
    | _ => false

/-- Value of X announced for `id` (or the spell `id` resolved/moved/copied from, CR 107.3a /
107.3m / 400.7d / 707.10). A spell countered onto the battlefield (e.g. *Desertion*,
`toZone == .battlefield && verb == .counter`) did not resolve into that permanent, so its `X`
does not carry over (CR 107.3m). -/
def chosenXOf? (events : Array GameEvent) (id : ObjectId) : Option Nat :=
  let moveOrigin :=
    events.foldr (fun e cur =>
      match e.change with
      | .rules (.zone (.moved before after .stack toZone verb ..)) =>
        if !(toZone == .battlefield && verb == .counter) && after.id == some cur then
          before.id.getD cur
        else cur
      | _ => cur) id
  let root := rootCopiedSpellId events moveOrigin
  events.findSomeRev? fun e =>
    match e.change with
    | .engine (.object obj (.chosenX (some x))) =>
      if obj == id || obj == moveOrigin || obj == root then some x else none
    | .rules (.cast (.announced obj _ (some x) _)) =>
      if obj == id || obj == moveOrigin || obj == root then some x else none
    | .rules (.zone (.moved before after .stack toZone verb ..)) =>
      if !(toZone == .battlefield && verb == .counter) &&
          (after.id == some id || before.id == some moveOrigin || before.id == some root) then
        before.chosenX.orElse (fun _ => after.chosenX)
      else none
    | .rules (.stackObject (.copied orig copy _)) =>
      if copy.id == some id || orig == moveOrigin || orig == root then copy.chosenX else none
    | _ => none

/-- Cards exiled from a graveyard to pay the boast activation cost of `abilityId` (MSH 227). -/
def boastExiledOf (events : Array GameEvent) (abilityId : ObjectId) : Array ObjectId :=
  events.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ after _ .exile ..)), some (.costPayment .exile _ (some aid)) =>
      if aid == abilityId then
        match after.id with
        | some id => acc.push id
        | none => acc
      else acc
    | _, _ => acc) #[]

/-- Last-known `before` snapshot for `id` from `ZoneEvent.moved`,
`ZoneEvent.ceasedToExist`, or `PermanentEvent.phasedOut` (CR 113.7a / 608.2h /
702.26b). Stops at `PermanentEvent.phasedIn` (so stale pre-phase-out LKI is
never returned after phasing back in), prefers a prior `!before.phasedOut`
`PermanentEvent.phasedOut` snapshot over a phased-out `.moved`/`.ceasedToExist`
`before` snapshot, and matches `before.id == some id` only so post-departure
moves under a new `ObjectId` never overwrite an earlier life's departure
snapshot (CR 400.7). -/
def lastKnownBefore? (events : Array GameEvent) (id : ObjectId) : Option EventObject := Id.run do
  let mut phasedOutFallback? : Option EventObject := none
  for h : rev in [0:events.size] do
    have hrev : rev < events.size := h.upper
    let i := events.size - 1 - rev
    match (events[i]'(by omega)).change with
    | .rules (.permanent (.phasedIn eo _)) =>
      if eo.id == some id then
        return phasedOutFallback?
    | .rules (.zone (.moved before _ ..)) =>
      if before.id == some id then
        if before.zone == .battlefield && before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
        else
          return some before
    | .rules (.zone (.ceasedToExist before)) =>
      if before.id == some id then
        if before.zone == .battlefield && before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
        else
          return some before
    | .rules (.permanent (.phasedOut before _)) =>
      if before.id == some id then
        if !before.phasedOut then
          return some before
        else
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
    | _ => pure ()
  return phasedOutFallback?

/-- `id` entered from a spell cast for its impending cost (or a copy of one on
the stack, CR 702.176 / 707.10, ruling 970). -/
def castForImpending (events : Array GameEvent) (id : ObjectId) : Bool :=
  let announcedImpending (spellId : ObjectId) : Bool :=
    let rootId := rootCopiedSpellId events spellId
    events.any fun e =>
      match e.change with
      | .rules (.cast (.announced oid _ _ costs)) =>
        (oid == spellId || oid == rootId) && costs.any (fun | .impending _ => true | _ => false)
      | _ => false
  events.any fun e =>
    match e.change with
    | .rules (.continuousEffect (.created _ eff)) => eff == .notACreature id
    | .rules (.zone (.moved before after .stack .battlefield ..)) =>
      after.id == some id && before.id.any announcedImpending
    | _ => false

/-- All rules events caused by a one-shot effect in `events`, paired with their
`EffectId`s, in chronological order (CR 610). -/
def oneShotEffectsWithId (events : Array GameEvent) : Array (EffectId × RulesEvent) :=
  events.foldl (fun acc e =>
    match e.cause?.bind EventCause.oneShotEffectId?, e.change with
    | some id, .rules r =>
      match r with
      | .continuousEffect .. | .delayedTrigger .. => acc
      | _ => acc.push (id, r)
    | _, _ => acc) #[]

/-- All continuous effects created in `events` with their `EffectId`s, in chronological order (CR 611). -/
def createdEffectsWithId (events : Array GameEvent) : Array (EffectId × ContinuousEffectSpec) :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.created id eff)) => acc.push (id, eff)
    | _ => acc) #[]

/-- All continuous effects created in `events`, in chronological order (CR 611). -/
def createdEffects (events : Array GameEvent) : Array ContinuousEffectSpec :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.created _ eff)) => acc.push eff
    | _ => acc) #[]

/-- All continuous effects that expired in `events` with their `EffectId`s, in chronological order (CR 611). -/
def expiredEffectsWithId (events : Array GameEvent) : Array (EffectId × ContinuousEffectSpec) :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.expired id spec?)) =>
      let eff? := spec?.orElse fun _ =>
        events.findSomeRev? (fun ev =>
          match ev.change with
          | .rules (.continuousEffect (.created cid eff)) =>
            if cid == id then some eff else none
          | _ => none)
      match eff? with
      | some eff => acc.push (id, eff)
      | none => acc
    | _ => acc) #[]

/-- All continuous effects that expired in `events`, in chronological order (CR 611). -/
def expiredEffects (events : Array GameEvent) : Array ContinuousEffectSpec :=
  (expiredEffectsWithId events).map (·.2)

end GameEvent
end Mtg.Engine
