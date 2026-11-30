import Mtg.Engine.Card.KeywordExpand

/-!
# Card definitions (CR 108, 109.3, section 2)

Printed Oracle characteristics: `PrintedStat` (CR 208.1–2), `DeckLimit`
(CR 100.2a), `SubFaceKind` / `SubFace` (CR 716 Adventure & CR 723 Prepare sub-faces),
and the slim 21-field `CardDef` with structural `BEq` and canonical `ToOracle` /
`renderFullOracle` printing.
-/

namespace Mtg.Engine

/-- Printed side of a creature's power/toughness box (CR 208.1 / 208.2 / 208.2a).
`star 0` prints `*`, `star k` prints `k+*`; when `*` is undetermined it counts as
0 so the stat evaluates to `addend` (CR 208.2a). -/
inductive PrintedStat where
  | fixed (n : Int)
  | star (addend : Int := 0)
deriving DecidableEq, Repr, Inhabited, BEq

namespace PrintedStat

/-- Value used when a `*` CDA cannot be determined (CR 208.2a: `*` is 0, `1+*` is 1). -/
def undeterminedValue : PrintedStat → Int
  | .fixed n => n
  | .star k => k

/-- Alias for `undeterminedValue`. -/
abbrev undetermined := undeterminedValue

/-- Canonical Oracle rendering of one side of a P/T box (CR 208.1 / 208.2a). -/
def toOracleStr : PrintedStat → String
  | .fixed n => toString n
  | .star k => if k == 0 then "*" else s!"{k}+*"

instance : ToString PrintedStat where
  toString := toOracleStr

instance : ToOracle PrintedStat where
  toOracle _ s := s.toOracleStr

end PrintedStat

/-- Constructed-play deck-limit override printed on a card (CR 100.2a). -/
inductive DeckLimit where
  /-- `"A deck can have any number of cards named <name>."` -/
  | unlimited
  /-- `"A deck can have up to N cards named <name>."` -/
  | maxCopies (n : Nat)
deriving DecidableEq, Repr, Inhabited, BEq

namespace DeckLimit

/-- Canonical Oracle rules line for a deck-limit override (CR 100.2a). -/
def toOracleLine (name : String := "this card") : DeckLimit → String
  | .unlimited => s!"A deck can have any number of cards named {name}."
  | .maxCopies n => s!"A deck can have up to {englishNumber n} cards named {name}."

instance : ToOracle DeckLimit where
  toOracle ctx d := d.toOracleLine ctx.selfRef

end DeckLimit

/-- Discriminator for secondary sub-faces stored in `CardDef.subFaces`. -/
inductive SubFaceKind where
  /-- CR 716 Adventure sub-face (`//ADV//`). -/
  | adventure
  /-- CR 723 Preparation card prepare-spell sub-face (`//PREP//`). -/
  | prepare
deriving DecidableEq, Repr, Inhabited, BEq

/-- Alternative characteristics of a card's secondary sub-face (CR 716 Adventure
or CR 723 prepare spell), unified with `SpellAbility` and `StaticAbility`. -/
structure SubFace where
  kind : SubFaceKind
  name : String
  manaCost : ManaCost := ManaCost.empty
  colorIndicator : Option ColorSet := none
  supertypes : Array Supertype := #[]
  types : Array CardType := #[.sorcery]
  subtypes : Array Subtype := #[]
  keywords : Array KeywordAbility := #[]
  spellAbility : Option SpellAbility := none
  staticAbilities : Array StaticAbility := #[]
deriving Repr, Inhabited, BEq

/-- Printed (Oracle) characteristics of a card — slim 21-field representation
(12 CR 201–212 characteristics, `keywords` CR 702, 4 CR 113.3a–d ability
containers, and 4 CR 100.2a / 111.1 / 712 / 716 / 723 structural fields). -/
structure CardDef where
  name : String
  manaCost : ManaCost := ManaCost.empty
  /-- Explicit color indicator, if any (CR 107.13 / 202.2 / 204.1). -/
  colorIndicator : Option ColorSet := none
  supertypes : Array Supertype := #[]
  types : Array CardType := #[]
  subtypes : Array Subtype := #[]
  /-- This object is a token (CR 111). -/
  isToken : Bool := false
  /-- Printed power (CR 208.1–3). -/
  power : Option PrintedStat := none
  /-- Printed toughness (CR 208.1–3). -/
  toughness : Option PrintedStat := none
  /-- Printed loyalty number (CR 209.1). While this planeswalker is not on
  the battlefield, its loyalty is this number. It enters the battlefield
  with that many loyalty counters. -/
  loyalty : Option Int := none
  /-- Printed defense number (CR 210.1). While this battle is not on
  the battlefield, its defense is this number. It enters the battlefield
  with that many defense counters. -/
  defense : Option Nat := none
  /-- Printed hand modifier (CR 211.1). The lower-left corner of a vanguard:
  a number preceded by a plus sign, a number preceded by a minus sign, or
  zero. It modifies its owner's starting hand size and maximum hand size. -/
  handModifier : Option Int := none
  /-- Printed life modifier (CR 212.1). The lower-right corner of a vanguard:
  a number preceded by a plus sign, a number preceded by a minus sign, or
  zero. It modifies its owner's starting life total. -/
  lifeModifier : Option Int := none
  /-- Parameterized CR 702 keyword abilities, retaining multiplicity for
  cumulative keywords (Prowess, Cascade, Ward, Toxic, Affinity, Exalted). -/
  keywords : Array KeywordAbility := #[]
  /-- Spell ability (CR 113.3a), carrying the resolution `effect` and any
  printed `additionalCosts`. -/
  spellAbility : Option SpellAbility := none
  /-- Printed activated abilities (CR 602), including mana abilities (CR 605.1a)
  and loyalty abilities (CR 606.2). Basic-land intrinsic mana abilities are
  synthesized from Layer 4 basic land types per CR 305.6. -/
  activatedAbilities : Array ActivatedAbility := #[]
  /-- Triggered abilities (CR 603), including Saga chapter abilities (CR 715.2)
  and modal triggered abilities (carrying their modes in `effect.body` via
  `Instruction.chooseModes`). -/
  triggeredAbilities : Array TriggeredAbility := #[]
  /-- Printed stratified static abilities (CR 604 / 613 / 614–616 / 303.4a). -/
  staticAbilities : Array StaticAbility := #[]
  /-- Back face of a double-faced card (CR 712). -/
  otherFace : Option CardDef := none
  /-- Secondary sub-faces such as Adventure (CR 716) and prepare spells (CR 723). -/
  subFaces : Array SubFace := #[]
  /-- Constructed-play deck-limit override (CR 100.2a). -/
  deckLimitOverride : Option DeckLimit := none
deriving Repr, Inhabited

/-- Structural equality on `CardDef` recursing over `otherFace : Option CardDef`. -/
private partial def beqCardDef (a b : CardDef) : Bool :=
  a.name == b.name &&
  a.manaCost == b.manaCost &&
  a.colorIndicator == b.colorIndicator &&
  a.supertypes == b.supertypes &&
  a.types == b.types &&
  a.subtypes == b.subtypes &&
  a.isToken == b.isToken &&
  a.power == b.power &&
  a.toughness == b.toughness &&
  a.loyalty == b.loyalty &&
  a.defense == b.defense &&
  a.handModifier == b.handModifier &&
  a.lifeModifier == b.lifeModifier &&
  a.keywords == b.keywords &&
  a.spellAbility == b.spellAbility &&
  a.activatedAbilities == b.activatedAbilities &&
  a.triggeredAbilities == b.triggeredAbilities &&
  a.staticAbilities == b.staticAbilities &&
  a.subFaces == b.subFaces &&
  a.deckLimitOverride == b.deckLimitOverride &&
  match a.otherFace, b.otherFace with
  | none, none => true
  | some fa, some fb => beqCardDef fa fb
  | _, _ => false

instance : BEq CardDef := ⟨beqCardDef⟩

namespace CardDef

/-- Append one `KeywordAbility` onto `c.keywords`, preserving cumulative multiplicity. -/
def withKeyword (c : CardDef) (k : KeywordAbility) : CardDef :=
  { c with keywords := KeywordAbility.add c.keywords k }

/-- All printed activated abilities on `c`, including CR 702.1 keyword-expanded
activated abilities (Equip CR 702.6, Cycling/Typecycling CR 702.29, Crew CR 702.122). -/
def allActivatedAbilities (c : CardDef) : Array ActivatedAbility :=
  let kwAct := (KeywordAbility.expandAll c.keywords).activatedAbilities.filter fun ab =>
    !c.activatedAbilities.contains ab
  c.activatedAbilities ++ kwAct

/-- True when `c.keywords` contains `.simple s`. -/
@[inline] def hasSimpleKeyword (c : CardDef) (s : SimpleKeyword) : Bool :=
  KeywordAbility.hasSimple c.keywords s

/-- Printed prowess count on `c` (CR 702.108b). -/
def prowessCount (c : CardDef) : Nat :=
  KeywordAbility.prowessCount c.keywords

/-- Printed cascade count on `c` (CR 702.85). -/
def cascadeCount (c : CardDef) : Nat :=
  KeywordAbility.cascadeCount c.keywords

/-- Printed ward `CostSpec`s on `c`, preserving multiplicity (CR 702.21b). -/
def wardCosts (c : CardDef) : Array CostSpec :=
  KeywordAbility.wardCosts c.keywords

/-- Printed Gift variant on `c`, if any (CR 702.174d–i). -/
def giftKind? (c : CardDef) : Option GiftKind :=
  c.keywords.findSome? fun | .gift kind => some kind | _ => none

/-- True when `c` has a Gift keyword ability (CR 702.174). -/
def hasGift (c : CardDef) : Bool :=
  c.giftKind?.isSome

/-- Printed Kicker `CostSpec`, if any (CR 702.33). -/
def kickerCost? (c : CardDef) : Option CostSpec :=
  c.keywords.findSome? fun | .kicker cost => some cost | _ => none

/-- Printed Kicker mana cost, if any (CR 702.33). -/
def kicker (c : CardDef) : Option ManaCost :=
  c.kickerCost?.map CostSpec.manaCost

/-- Printed Teamwork power threshold, if any (CR 702.194). -/
def teamwork (c : CardDef) : Option Nat :=
  c.keywords.findSome? fun | .teamwork n => some n | _ => none

/-- Printed Flashback `CostSpec`, if any (CR 702.34). -/
def flashbackCost? (c : CardDef) : Option CostSpec :=
  c.keywords.findSome? fun | .flashback cost => some cost | _ => none

/-- Printed Flashback mana cost, if any (CR 702.34). -/
def flashback (c : CardDef) : Option ManaCost :=
  c.flashbackCost?.map CostSpec.manaCost

/-- True when Flashback on `c` also requires discarding a card (CR 702.34a). -/
def flashbackDiscard (c : CardDef) : Bool :=
  match c.flashbackCost? with
  | some cs => cs.items.any fun | .discard _ _ => true | _ => false
  | none => false

/-- Printed Beam me up `CostSpec`, if any (CR 702.196). -/
def beamMeUpCost? (c : CardDef) : Option CostSpec :=
  c.keywords.findSome? fun | .beamMeUp cost => some cost | _ => none

/-- Printed Crew power threshold, if any (CR 702.122). -/
def crew (c : CardDef) : Option Nat :=
  c.keywords.findSome? fun | .crew n => some n | _ => none

/-- True when `c` has Daybound (CR 702.145). -/
def daybound (c : CardDef) : Bool :=
  KeywordAbility.hasDaybound c.keywords

/-- Printed Morph turn-face-up `CostSpec`, if any (CR 702.37e). -/
def morphCost? (c : CardDef) : Option CostSpec :=
  c.keywords.findSome? fun | .morph cost => some cost | _ => none

/-- Printed Morph turn-face-up mana cost, if any (CR 702.37e). -/
def morph (c : CardDef) : Option ManaCost :=
  c.morphCost?.map CostSpec.manaCost

/-- Printed Impending `(counters, CostSpec)`, if any (CR 702.176). -/
def impendingSpec? (c : CardDef) : Option (Nat × CostSpec) :=
  c.keywords.findSome? fun | .impending n cost => some (n, cost) | _ => none

/-- Printed Impending `(counters, ManaCost)`, if any (CR 702.176). -/
def impending (c : CardDef) : Option (Nat × ManaCost) :=
  c.impendingSpec?.map fun (n, cs) => (n, cs.manaCost)

/-- Printed bare Cycling `CostSpec`, if any (CR 702.29a). -/
def cyclingCost? (c : CardDef) : Option CostSpec :=
  c.keywords.findSome? fun | .cycling none cost => some cost | _ => none

/-- Printed bare Cycling mana cost, if any (CR 702.29a). -/
def cycling (c : CardDef) : Option ManaCost :=
  c.cyclingCost?.map CostSpec.manaCost

/-- Printed Toxic total on `c` (CR 702.164b). -/
def toxic (c : CardDef) : Nat :=
  KeywordAbility.toxicTotal c.keywords

/-- True when `t` is among this card's types. -/
def hasType (c : CardDef) (t : CardType) : Bool := c.types.any (· == t)

/-- True when `s` is among this card's subtypes, including CR 702.73a changeling
expansion for creature and kindred cards. -/
def hasSubtype (c : CardDef) (s : CardSubtype) : Bool :=
  c.subtypes.any (· == s.englishName) ||
    (KeywordAbility.hasChangeling c.keywords && (c.hasType .creature || c.hasType .kindred) && !s.isNoncreature)

/-- True when `s` is among this card's supertypes. -/
def hasSupertype (c : CardDef) (s : Supertype) : Bool := c.supertypes.any (· == s)

def isLand (c : CardDef) : Bool := c.hasType .land
def isCreature (c : CardDef) : Bool := c.hasType .creature
def isArtifact (c : CardDef) : Bool := c.hasType .artifact
def isInstant (c : CardDef) : Bool := c.hasType .instant
def isSorcery (c : CardDef) : Bool := c.hasType .sorcery
def isInstantOrSorcery (c : CardDef) : Bool := c.types.any CardType.isInstantOrSorcery
def isEnchantment (c : CardDef) : Bool := c.hasType .enchantment
def isPlaneswalker (c : CardDef) : Bool := c.hasType .planeswalker
def isBattle (c : CardDef) : Bool := c.hasType .battle
def isVanguard (c : CardDef) : Bool := c.hasType .vanguard
def isPermanentCard (c : CardDef) : Bool := c.types.any CardType.isPermanentType
/-- Aura subtype on an Enchantment (CR 303.4). -/
def isAura (c : CardDef) : Bool :=
  c.isEnchantment && c.hasSubtype .aura
/-- Equipment subtype on an Artifact (CR 301.5). -/
def isEquipment (c : CardDef) : Bool :=
  c.isArtifact && c.hasSubtype .equipment

/-- Resolving spell `Effect` carried by `c.spellAbility`, if any.
Permanent cards carrying only casting modifiers (such as additional costs on a
creature spell) store `effect := {}` inside `spellAbility` and report `none`
here so `faceModellingError?` distinguishes them from unmodeled instants/sorceries. -/
def spellEffect (c : CardDef) : Option Effect :=
  match c.spellAbility with
  | none => none
  | some sa =>
    if sa.effect.body == .noop && !c.isInstantOrSorcery && !sa.additionalCosts.isEmpty then
      none
    else some sa.effect

/-- Additional casting costs carried by `c.spellAbility` (CR 118.8 / 601.2b,f,h). -/
def additionalCosts (c : CardDef) : Array AdditionalCostSpec :=
  (c.spellAbility.map (·.additionalCosts)).getD #[]

/-- Set or replace the `SubFace` of `sf.kind` in `c.subFaces`. -/
def withSubFace (c : CardDef) (sf : SubFace) : CardDef :=
  match c.subFaces.findIdx? (·.kind == sf.kind) with
  | some i => { c with subFaces := c.subFaces.set! i sf }
  | none => { c with subFaces := c.subFaces.push sf }

/-- Adventure sub-face on `c`, if any (CR 716). -/
def adventure (c : CardDef) : Option SubFace :=
  c.subFaces.find? (·.kind == .adventure)

/-- Prepare sub-face on `c`, if any (CR 723). -/
def prepareFace (c : CardDef) : Option SubFace :=
  c.subFaces.find? (·.kind == .prepare)

/-- True when a deck can contain any number of copies of `c` (CR 100.2a). -/
def anyNumberInDeck (c : CardDef) : Bool :=
  c.deckLimitOverride == some .unlimited

/-- Printed power value, evaluating undetermined `*` to its addend (CR 208.2a). -/
def powerValue (c : CardDef) : Option Int :=
  c.power.map PrintedStat.undeterminedValue

/-- Printed toughness value, evaluating undetermined `*` to its addend (CR 208.2a). -/
def toughnessValue (c : CardDef) : Option Int :=
  c.toughness.map PrintedStat.undeterminedValue

/-- Mandatory additional costs on `c` (CR 118.8 / 601.2b,h). -/
def mandatoryAdditionalCosts (c : CardDef) : Array CostSpec :=
  c.additionalCosts.filterMap fun a => if a.optional then none else some a.cost

/-- If `c` has a mandatory choice additional cost (`"A or B"` announced at CR 601.2b),
return its branches. -/
def additionalChoiceCost? (c : CardDef) : Option (Array CostSpec) :=
  c.mandatoryAdditionalCosts.findSome? fun cs =>
    cs.items.findSome? fun
      | .or choices => some choices
      | _ => none

/-- Color from color indicator, otherwise from mana cost (CR 202.2). -/
def colors (c : CardDef) : ColorSet :=
  match c.colorIndicator with
  | some cs => cs
  | none => c.manaCost.colors

/-- Commander color identity of this face: mana cost, color indicator, and
basic land types (CR 903.4). Does not look at the other face. -/
def faceColorIdentity (c : CardDef) : ColorSet :=
  let fromCost :=
    match c.colorIndicator with
    | some cs => c.manaCost.colors.union cs
    | none => c.manaCost.colors
  c.subtypes.foldl (fun acc s =>
    match manaForBasicLandType s with
    | some col => acc.insert col
    | none => acc) fromCost

/-- Combined color identity of both faces of a DFC (CR 903.4 / MSH 18). -/
def colorIdentity (c : CardDef) : ColorSet :=
  match c.otherFace with
  | none => c.faceColorIdentity
  | some back => c.faceColorIdentity.union back.faceColorIdentity

/-- Names a player may choose for “choose a card name”, including an
Adventure face (Gatherer ruling on adventurer cards). -/
def choosableNames (c : CardDef) : Array String :=
  match c.adventure with
  | some adv => #[c.name, adv.name]
  | none => #[c.name]

/-- Timing of a sorcery: also the default for permanent spells without flash (CR 302.1, 307.1). -/
def hasSorcerySpeed (c : CardDef) : Bool :=
  !c.isInstant && !c.isLand && !KeywordAbility.hasFlash c.keywords

def hasInstantSpeed (c : CardDef) : Bool :=
  c.isInstant || KeywordAbility.hasFlash c.keywords

/-- Extract a fixed Empower Planeswalker count from an `Instruction` tree, if any.
Only inspects top-level instructions and `.seq` steps (not modes inside `.chooseModes`). -/
def extractEmpowerAmount : Instruction → Option Nat
  | .player (.empowerPlaneswalker _ (.const n)) => if n > 0 then some n.toNat else none
  | .seq steps => steps.attach.foldl (fun acc ⟨s, _⟩ => acc <|> extractEmpowerAmount s) none
  | _ => none

/-- Unified `ModalSpec` for a modal spell (CR 700.2). -/
def modalSpec? (c : CardDef) : Option ModalSpec :=
  c.spellEffect.bind (·.modalSpec?)

/-- Modal spell with “Choose one” (CR 700.2). -/
def isModal (c : CardDef) : Bool :=
  c.modalSpec?.isSome

/-- Modes of a modal spell; empty when the card is not modal. -/
def modes (c : CardDef) : Array Effect :=
  match c.modalSpec? with
  | some ms => ms.modes
  | none => #[]

/-- Fixed Empower Planeswalker amount carried directly on `c.spellEffect`, if any. -/
def empowerPlaneswalkerAmount? (c : CardDef) : Option Nat :=
  c.spellEffect.bind (fun e => extractEmpowerAmount e.body)

/-- Whether casting this card requires choosing a target (CR 115.1, 303.4). -/
def requiresTarget (c : CardDef) : Bool :=
  c.isAura ||
  match c.modalSpec? with
  | some ms => !ms.modes.isEmpty && ms.modes.all (·.requiresTarget)
  | none =>
    match c.spellEffect with
    | some e => e.requiresTarget
    | none => false

/-- True when the printed spell may be announced with zero targets. -/
def allowsZeroTargets (c : CardDef) : Bool :=
  match c.spellEffect with
  | some e => e.allowsZeroTargets
  | none => false

/-- True when the printed effect is classified as `k`. -/
def hasCastKind (c : CardDef) (k : SpellCastKind) : Bool :=
  c.spellEffect.any (fun e => e.castKind == k)

/-- True when a modal mode is classified as `k`. -/
def hasModeCastKind (c : CardDef) (k : SpellCastKind) : Bool :=
  c.modes.any (fun e => e.castKind == k)

/-- True when this card has an Adventure (CR 716). -/
def hasAdventure (c : CardDef) : Bool :=
  c.adventure.isSome

def manaValue (c : CardDef) : Nat := c.manaCost.manaValue

/-- Basic land types on this card produce the corresponding mana (CR 305.6). -/
def basicLandMana (c : CardDef) : Array Color :=
  c.subtypes.filterMap manaForBasicLandType

/-- Mana types produced by activated abilities gated on this land entering this
turn or controlling a basic land (MSH conditional dual lands). -/
def enteredOrBasicAddMana (c : CardDef) : Array ManaType :=
  c.activatedAbilities.foldl (fun acc ab =>
    if ab.condition? == some ActivatedAbility.condEnteredThisTurnOrControlBasicLand then
      match ab.manaProduction? with
      | some mp => acc ++ mp.spec.staticPossibleTypes
      | none => acc
    else acc) #[]

/-- True when a `{T}: Add` ability requires this land entered this turn or
a basic land you control. -/
def requiresEnteredOrBasicAdd (c : CardDef) : Bool :=
  c.activatedAbilities.any (fun ab =>
    ab.condition? == some ActivatedAbility.condEnteredThisTurnOrControlBasicLand)

/-- All mana types this card's intrinsic basic-land types and printed activated
mana abilities can statically produce (CR 305.6 / 605.1a). -/
def manaAbilities (c : CardDef) : Array ManaType :=
  let basic := if c.isLand then c.basicLandMana.map ManaType.colored else #[]
  let fromActivated := c.activatedAbilities.foldl (fun acc ab =>
    match ab.manaProduction? with
    | some mp => acc ++ mp.spec.staticPossibleTypes
    | none => acc) #[]
  (basic ++ fromActivated).foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]

/-- Lowercase ASCII for comparing Oracle keyword lines to `KeywordAbility.toOracleList`. -/
def lowerAscii (s : String) : String :=
  s.map Char.toLower

/-- Drop a trailing Oracle reminder parenthetical, e.g. `Menace (This creature...)`. -/
def stripReminderParenthetical (s : String) : String :=
  match s.splitOn "(" with
  | [] => s
  | head :: _ => head.trimAscii.copy

/-- True when `line` restates modeled keywords, e.g. `Haste` or `Reach, deathtouch`.
A line that is only a parenthetical (e.g. basic-land `{T}: Add` reminder text)
is not a keyword restatement. -/
def isKeywordRestatement (k : Array KeywordAbility) (line : String) : Bool :=
  let kw := KeywordAbility.toOracleList k
  let cleaned := stripReminderParenthetical ((line.replace "." "").trimAscii.copy)
  if cleaned.isEmpty then false
  else
    let parts := cleaned.splitOn "," |>.map (fun s => s.trimAscii.copy) |>.filter (fun s => !s.isEmpty)
    !parts.isEmpty && parts.all (fun p => kw.any (fun w => w == lowerAscii p))

/-- Gatherer delimiter between an adventurer card's primary and Adventure faces. -/
def isAdventureDelimiter (line : String) : Bool :=
  line == "//ADV//" || line.startsWith "//ADV//"

/-- Drop a leading `//ADV//` marker. The remainder (Adventure name and mana
cost) is kept so leftover Oracle text does not lose printed mana symbols. -/
def stripAdventureDelimiter (line : String) : Option String :=
  if line == "//ADV//" then none
  else if line.startsWith "//ADV//" then
    let rest := (line.drop "//ADV//".length).trimAscii.copy
    if rest.isEmpty then none else some rest
  else some line

/-- `({T}: Add {R}.)` for each basic land type on a land (CR 305.6). -/
def basicLandReminderLines (c : CardDef) : List String :=
  if !c.isLand then []
  else c.basicLandMana.toList.map fun col => s!"(\{T}: Add \{{col.letter}}.)"

/-- True when CR 601.2b must announce a choice additional cost (e.g. sacrifice-or-pay,
discard-or-pay, behold-or-pay). -/
def announcesAdditionalCost (c : CardDef) : Bool :=
  c.additionalChoiceCost?.isSome

/-- Additional cost lines printed on `c`. -/
def additionalCostLines (c : CardDef) : List String :=
  c.additionalCosts.toList.map AdditionalCostSpec.toOracleLine

/-- Deck-limit rules line printed on `c`, if any (CR 100.2a). -/
def deckLimitLines (c : CardDef) : List String :=
  match c.deckLimitOverride with
  | none => []
  | some lim => [lim.toOracleLine c.name]

/-- Modal header string matching `parseModes` for round-trip Oracle rendering. -/
def modalHeader (ms : ModalSpec) : String :=
  match ms.altCountIf? with
  | some (.castPred (.teamworkPaid .this), _, _) =>
    "Choose one. If this spell was cast using teamwork, choose both instead —"
  | some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal sub) } (.const 1)), _, _)
  | some (.exists (.inZones { zones := #[.battlefield], .. } (.all #[.hasSubtype (.literal sub), .controlledBy _])), _, _) =>
    s!"Choose one. If you control a {sub}, you may choose two instead —"
  | some (cond, .const 1, .const n) =>
    if n >= 3 then
      s!"Choose one. If {ToOracle.toOracle { capitalize := false } cond}, choose one or more instead —"
    else
      s!"Choose one. If {ToOracle.toOracle { capitalize := false } cond}, you may choose two instead —"
  | some (cond, _, .const 2) =>
    s!"Choose one. If {ToOracle.toOracle { capitalize := false } cond}, you may choose two instead —"
  | _ =>
    if ms.unusedThisTurn then "Choose one that hasn't been chosen this turn —"
    else if ms.unusedEver then "Choose one that hasn't been chosen —"
    else if ms.minModes == .const 1 && ms.maxModes == .const 2 then
      "Choose one or both —"
    else if ms.minModes == .const 2 && ms.maxModes == .const 2 then
      "Choose two —"
    else
      "Choose one —"

/-- Render a `SpellAbility`'s rules lines (additional costs + effect or modal block). -/
def renderSpellAbilityLines (sa : SpellAbility) (isInstantOrSorcery : Bool := true) : List String :=
  let addLines := sa.additionalCosts.toList.map AdditionalCostSpec.toOracleLine
  let effLines :=
    if sa.effect.body == .noop && !isInstantOrSorcery then []
    else
      match sa.effect.modalSpec? with
      | some ms =>
        let modeStrs := ms.modes.toList.map fun (m : Effect) =>
          let s := m.toOracle { capitalize := true }
          if s.isEmpty || s.endsWith "." then s else s!"{s}."
        [s!"{modalHeader ms} • {String.intercalate " • " modeStrs}"]
      | none =>
        let s := sa.effect.toOracle { capitalize := true }
        if s.isEmpty then []
        else if s.endsWith "." || s.endsWith "\"" then [s]
        else [s!"{s}."]
  addLines ++ effLines

/-- Spell effect, or `Choose one —` when the spell is modal. -/
def spellLines (c : CardDef) : List String :=
  match c.modalSpec? with
  | some ms =>
    [s!"{modalHeader ms} • {String.intercalate " • " (ms.modes.toList.map Effect.toNotation)}"]
  | none =>
    match c.spellEffect with
    | some e =>
      let note := Effect.toNotation e
      if note.isEmpty then [] else [note]
    | none => []

/-- Oracle line for a triggered ability; Saga chapter triggers render with
their printed Roman numeral chapter header so `renderFullOracle` round-trips
through `parseChapterHeader`. -/
def triggeredNotation (ab : TriggeredAbility) : String :=
  match ab.chapterNumbers? with
  | some ns =>
    let body := (TriggeredAbility.resolutionPhrase ab.effect).trimAscii.copy
    let body := if body.endsWith "." || body.endsWith "\"" then body else s!"{body}."
    s!"{formatChapterRoman ns} — {capitalizeAscii body}"
  | none => ab.toNotation

/-- Render a `SubFace`'s summary lines for demo `abilitiesText` (omitting `//ADV//` / `//PREP//`
markers and sub-face type line). -/
def subFaceSummaryLines (a : SubFace) : List String :=
  let header :=
    if a.manaCost.symbols.isEmpty then a.name else s!"{a.name} {a.manaCost}"
  let kwLines := KeywordAbility.renderOracleLines a.keywords
  let staticLines := a.staticAbilities.toList.map StaticAbility.toNotation
  let spellPart :=
    match a.spellAbility with
    | some sa =>
      let addLines := sa.additionalCosts.toList.map AdditionalCostSpec.toOracleLine
      let eff := sa.effect.toNotation
      addLines ++ (if eff.isEmpty then [] else [eff])
    | none => []
  header :: (kwLines ++ staticLines ++ spellPart)

/-- Canonical rules-text ability lines for this face (basic-land reminders, deck
limit, additional costs, activated abilities, static abilities, triggered
abilities, station striations, and spell ability). Activated bare-cycling
abilities duplicated by `KeywordAbility.cycling none _` are deduplicated when
`dedupCycling` is true. -/
def abilityOracleLines (c : CardDef) (dedupCycling : Bool := false) : List String :=
  let hasCyclingKw := c.keywords.any fun | .cycling none _ => true | _ => false
  let acts :=
    if dedupCycling && hasCyclingKw then
      c.activatedAbilities.filter fun ab =>
        !(ab.isCycling && ab.effect.body == Instruction.drawFixed 1)
    else c.activatedAbilities
  let regularStatics := c.staticAbilities.filter (!·.isStationStriation)
  let stationStatics := c.staticAbilities.filter (·.isStationStriation)
  c.basicLandReminderLines ++
  c.deckLimitLines ++
  c.additionalCostLines ++
  acts.toList.map (ActivatedAbility.toOracle {}) ++
  regularStatics.toList.map StaticAbility.toNotation ++
  c.triggeredAbilities.toList.map triggeredNotation ++
  stationStatics.toList.map StaticAbility.toNotation ++
  c.spellLines

/-- Modeled ability lines for display and leftover checks. Keyword-only lines are
omitted; those print with `KeywordAbility`. -/
def leftoverOracleLines (c : CardDef) : List String :=
  let all := c.abilityOracleLines ++ c.subFaces.toList.flatMap subFaceSummaryLines
  all.filter fun line => !isKeywordRestatement c.keywords line

/-- Abilities to print in the demo, taken from the modeled fields. -/
def abilitiesText (c : CardDef) : String :=
  let all := c.abilityOracleLines ++ c.subFaces.toList.flatMap subFaceSummaryLines
  String.intercalate "; " all

/-- Keywords `k` plus modeled abilities. -/
def keywordsAndAbilitiesOf (c : CardDef) (k : Array KeywordAbility) : String :=
  String.intercalate " "
    ([KeywordAbility.renderSummary k, c.abilitiesText].filter (fun s => !s.isEmpty))

/-- Keywords and abilities shown next to a card in the demo. -/
def keywordsAndAbilities (c : CardDef) : String :=
  c.keywordsAndAbilitiesOf c.keywords

def typeLine (c : CardDef) : String :=
  formatTypeLine c.supertypes c.types c.subtypes

/-- Printed `power/toughness`, if this object has one.
A creature with neither a number nor a star prints `*/*`. Any other object
with neither prints nothing (CR 208.3). -/
def formatPowerToughness (power toughness : Option PrintedStat) (isCreature : Bool) : Option String :=
  match power, toughness with
  | none, none => if isCreature then some "*/*" else none
  | p, t =>
    let ps := match p with | some s => s.toOracleStr | none => "*"
    let ts := match t with | some s => s.toOracleStr | none => "*"
    some s!"{ps}/{ts}"

def ptString (c : CardDef) : String :=
  (formatPowerToughness c.power c.toughness c.isCreature).getD ""

/-- Name, printed mana cost if any, type line, P/T, then keywords and abilities.
Cards with no mana cost (lands, and other objects whose cost cannot be paid)
omit the cost rather than printing `{0}` (CR 202.1b / 118.6). -/
def summary (c : CardDef) : String :=
  String.intercalate " "
    ([c.name, toString c.manaCost, c.typeLine, c.ptString, c.keywordsAndAbilities].filter
      (fun s => !s.isEmpty))

instance : ToString CardDef where
  toString := summary

private def renderModifierInt (n : Int) : String :=
  if n > 0 then s!"+{n}" else toString n

private def renderColorSetNames (cs : ColorSet) : String :=
  String.intercalate ", " (Color.all.filter cs.contains |>.map Color.englishName)

/-- Canonical full Oracle lines for a `SubFace` (`//ADV//` or `//PREP//` block). -/
def renderSubFaceOracleLines (a : SubFace) : List String :=
  let marker := match a.kind with | .adventure => "//ADV//" | .prepare => "//PREP//"
  let cost := if a.manaCost.symbols.isEmpty then [] else [toString a.manaCost]
  let color :=
    match a.colorIndicator with
    | some cs => [s!"Color indicator: {renderColorSetNames cs}"]
    | none => []
  let kwLines := KeywordAbility.renderOracleLines a.keywords
  let staticLines := a.staticAbilities.toList.map StaticAbility.toNotation
  let spellPart :=
    match a.spellAbility with
    | some sa => renderSpellAbilityLines sa true
    | none => []
  [marker, a.name] ++ cost ++ [formatTypeLine a.supertypes a.types a.subtypes] ++
    color ++ kwLines ++ staticLines ++ spellPart

/-- Canonical full Oracle text for one face of `c` (excluding `otherFace`),
reconstructed purely via `ToOracle`. -/
def renderFaceOracle (c : CardDef) : String :=
  let cost := if c.manaCost.symbols.isEmpty then [] else [toString c.manaCost]
  let pt := match formatPowerToughness c.power c.toughness c.isCreature with
    | some s => [s]
    | none => []
  let color :=
    match c.colorIndicator with
    | some cs => [s!"Color indicator: {renderColorSetNames cs}"]
    | none => []
  let token := if c.isToken then ["Token"] else []
  let isPlainCycling : KeywordAbility → Bool
    | .cycling none _ => true
    | _ => false
  let nonCyclingKws := c.keywords.filter (!isPlainCycling ·)
  let cyclingKws := c.keywords.filter isPlainCycling
  let kwLines := KeywordAbility.renderOracleLines nonCyclingKws
  let cyclingLines := KeywordAbility.renderOracleLines cyclingKws
  let abilityLines := c.abilityOracleLines (dedupCycling := true)
  let loyalty := match c.loyalty with | some n => [s!"Loyalty: {n}"] | none => []
  let defense := match c.defense with | some n => [s!"Defense: {n}"] | none => []
  let handMod := match c.handModifier with | some n => [s!"Hand: {renderModifierInt n}"] | none => []
  let lifeMod := match c.lifeModifier with | some n => [s!"Life: {renderModifierInt n}"] | none => []
  let subLines := c.subFaces.toList.flatMap renderSubFaceOracleLines
  String.intercalate "\n"
    ([c.name] ++ cost ++ [c.typeLine] ++ pt ++ color ++ token ++
      kwLines ++ abilityLines ++ cyclingLines ++ loyalty ++ defense ++ handMod ++ lifeMod ++ subLines)

/-- Canonical full Oracle text for `c` (including `//` back face and `//ADV//` /
`//PREP//` sub-faces), reconstructed purely from the AST via `ToOracle`. -/
partial def renderFullOracle (c : CardDef) : String :=
  let face := c.renderFaceOracle
  match c.otherFace with
  | none => face
  | some back => face ++ "\n//\n" ++ renderFullOracle back

instance : ToOracle CardDef where
  toOracle _ c := c.renderFullOracle

/-- True when this card itself has improvise (CR 702.126). -/
def hasImprovise (c : CardDef) : Bool :=
  KeywordAbility.hasImprovise c.keywords

/-- True when this permanent's printed static abilities grant improvise to noncreature spells. -/
def grantsImproviseToNoncreature (c : CardDef) : Bool :=
  c.staticAbilities.any fun
    | .continuous _ sc mod =>
      sc == StaticAbility.scopeNoncreatureSpellsYouControl &&
        mod.flatten.any fun
          | .grantKeywords ks => KeywordAbility.hasImprovise ks
          | _ => false
    | _ => false

/-- True when this permanent has a printed boast activated ability (CR 702.142). -/
def hasBoast (c : CardDef) : Bool :=
  c.activatedAbilities.any (·.isBoast)

/-- Sneak alternative cost, if any (CR 702.190). -/
def sneakCost (c : CardDef) : Option ManaCost :=
  c.keywords.findSome? fun | .sneak cost => some cost.manaCost | _ => none

/-- True when this card's printed static abilities include `"enters prepared"`. -/
def entersPrepared (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyReplacement fun _ spec =>
      match spec with
      | .entersWithDesignation .prepared => true
      | _ => false

/-- True when this card's printed static abilities include `"enters with an indestructible counter"`. -/
def entersWithIndestructibleCounter (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyReplacement fun _ spec =>
      match spec with
      | .entersWithCounters .self .indestructible (.const n) false => n > 0
      | _ => false

/-- True when this card has printed protection from the chosen card type or a printed static
ability granting protection from the chosen card type.
Checked at Layer 1 in Layer-4 fast paths to avoid Layer 4↔Layer 6 recursion. -/
def hasProtectionFromChosenCardType (c : CardDef) : Bool :=
  c.keywords.contains (.protection .chosenCardType) ||
  c.staticAbilities.any fun ab =>
    ab.anyRule (fun _ r =>
      match r with
      | .player (.protectionFrom _ .chosenCardType) => true
      | _ => false) ||
    match ab with
    | .continuous _ _ mod =>
      mod.flatten.any fun
        | .grantKeywords ks => ks.contains (.protection .chosenCardType)
        | _ => false
    | _ => false

/-- True when this card has `"As this enters, choose Mardu or Jeskai."` (Layer 1 anchor check). -/
def isMarduOrJeskaiChoice (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyReplacement fun _ spec =>
      match spec with
      | .asEntersChoose (.namedAnchors opts) => opts == #["Mardu", "Jeskai"]
      | _ => false

/-- True when this card has a printed `"This spell can't be countered."` static ability. -/
def cantBeCountered (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyRule fun _ r =>
      match r with
      | .play (.spellCantBeCountered none) => true
      | _ => false

/-- True when this card has `"This planeswalker can be your commander."` (CR 903.3). -/
def canBeCommander (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyRule fun _ r =>
      match r with
      | .play .canBeCommander => true
      | _ => false

/-- True when this card has an opening-hand battlefield placement static ability (CR 103.6). -/
def mayBeginOnBattlefield (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyRule fun _ r =>
      match r with
      | .play .mayBeginOnBattlefield => true
      | _ => false

/-- Equip worthy: legendary non-Villain creature that's red or white. -/
def isWorthy (c : CardDef) : Bool :=
  c.hasSupertype .legendary &&
    !c.hasSubtype .villain &&
    (c.colors.contains .red || c.colors.contains .white)

/-- Equip worthy keyword on this Equipment (MSH). -/
def hasEquipWorthy (c : CardDef) : Bool :=
  c.allActivatedAbilities.any (·.isEquipWorthy)

/-- True when this face has any printed Saga chapter triggered abilities (CR 715.2). -/
def hasSagaChapters (c : CardDef) : Bool :=
  c.triggeredAbilities.any (·.isSagaChapter)

/-- Printed Saga chapter triggered abilities on this face (CR 715.2). -/
def sagaChapters (c : CardDef) : Array TriggeredAbility :=
  c.triggeredAbilities.filter (·.isSagaChapter)

/-- Printed final chapter number across this face's chapter abilities (CR 715.2d). -/
def finalChapterNumber (c : CardDef) : Nat :=
  TriggeredAbility.finalChapterNumberOf c.triggeredAbilities

/-- Spell, modal, and sub-face effects on this face.
Saga chapters live in `triggeredAbilities` and are validated there via
`Effect.doesNothingAsTrigger`. -/
def spellLikeEffects (c : CardDef) : Array Effect :=
  let modes :=
    match c.modalSpec? with
    | some ms => ms.modes
    | none =>
      match c.spellEffect with
      | some e => #[e]
      | none => #[]
  let subEffs := c.subFaces.filterMap fun sf => sf.spellAbility.map (·.effect)
  modes ++ subEffs

/-- Why this face is not fully parsed or its effects are not fully modelled.
Does not look at `otherFace`. -/
def faceModellingError? (c : CardDef) : Option String :=
  let spell : Option String :=
    c.spellLikeEffects.foldl (fun acc e =>
      match acc with
      | some err => some err
      | none =>
        if e.doesNothingAsSpell then
          some s!"{c.name} is not fully modelled: {e.toNotation}"
        else none) none
  let activated : Option String :=
    c.activatedAbilities.foldl (fun acc ab =>
      match acc with
      | some err => some err
      | none =>
        if ab.manaProduction?.isNone && ab.effect.doesNothingAsActivated then
          some s!"{c.name} activated ability is not fully modelled: {ab.effect.toNotation}"
        else none) none
  let triggered : Option String :=
    c.triggeredAbilities.foldl (fun acc ab =>
      match acc with
      | some err => some err
      | none =>
        if ab.activeZones.isEmpty then
          some s!"{c.name} triggered ability has empty activeZones: {ab.toNotation}"
        else
          match ab.modalSpec? with
          | some ms =>
            let minNeeded := match ms.minModes with | .const n => n.toNat | _ => 1
            if ms.modes.size < minNeeded then
              some s!"{c.name} modal triggered ability requires {minNeeded} modes but has {ms.modes.size}: {ab.toNotation}"
            else
              ms.modes.foldl (fun mAcc m =>
                match mAcc with
                | some err => some err
                | none =>
                  if m.doesNothingAsTrigger then
                    some s!"{c.name} modal triggered ability mode is not fully modelled: {m.toNotation}"
                  else none) none
          | none =>
            if ab.effect.doesNothingAsTrigger then
              some s!"{c.name} triggered ability is not fully modelled: {ab.toNotation}"
            else none) none
  spell <|> activated <|> triggered

/-- Why `c` or its back face is not fully parsed or fully modelled.
`none` when every rules line was recognized and every spell, mode,
sub-face, Saga chapter, activated ability, and triggered ability resolves. -/
def modellingError? (c : CardDef) : Option String :=
  c.faceModellingError? <|> (c.otherFace.bind faceModellingError?)

end CardDef

namespace SubFace

/-- Resolving spell `Effect` carried by `a.spellAbility`, if any. -/
def spellEffect (a : SubFace) : Option Effect :=
  a.spellAbility.map (·.effect)

/-- Additional casting costs carried by `a.spellAbility` (CR 118.8). -/
def additionalCosts (a : SubFace) : Array AdditionalCostSpec :=
  (a.spellAbility.map (·.additionalCosts)).getD #[]

/-- Fixed Empower Planeswalker amount carried on this alternate face's spell effect. -/
def empowerPlaneswalkerAmount? (a : SubFace) : Option Nat :=
  a.spellEffect.bind (fun e => CardDef.extractEmpowerAmount e.body)

/-- Alternative spell characteristics for an Adventure on the stack (CR 716.3b)
or the copy created when a preparation permanent becomes prepared (CR 723.3c). -/
def toCardDef (a : SubFace) : CardDef := {
  name := a.name
  manaCost := a.manaCost
  colorIndicator := a.colorIndicator
  supertypes := a.supertypes
  types := a.types
  subtypes := a.subtypes
  keywords := a.keywords
  spellAbility := a.spellAbility
  staticAbilities := a.staticAbilities
}

/-- True when this sub-face's effect is classified as `k`. -/
def hasCastKind (a : SubFace) (k : SpellCastKind) : Bool :=
  a.spellEffect.any (fun e => e.castKind == k)

end SubFace

/-- Constructed-play four-of rule applies to non-basic-land English names (CR 100.2a). -/
def isBasicLandCard (c : CardDef) : Bool :=
  c.isLand && c.hasSupertype .basic

/-- A land card with the given land type (CR 205.3i / 305.7). -/
def isLandTypeCard (c : CardDef) (landType : CardSubtype) : Bool :=
  c.isLand && c.hasSubtype landType

/-- A card with the Forest land type (CR 205.3i / 305.7). -/
def isForestCard (c : CardDef) : Bool :=
  isLandTypeCard c .forest

/-! ### Static Mana-Spent Interest Summary (CR 106.6 / 614.1c) -/

/-- Owner-independent summary of which attributes of mana spent to cast a spell
(`ManaSpentPred` / `ValueExpr.manaSpent` / `.sunburst`) an AST or card face
observes (CR 106.6). Precompiled in `Mtg.Engine.CardModel` so runtime auto-pay
uniqueness checks do not walk the Card AST in `Demo.lean`. -/
structure StaticManaSpentInterest where
  fromTreasure : Bool := false
  fromSource : Bool := false
  colors : Array Color := #[]
  anyAmount : Bool := false
  anyColorCount : Bool := false
  riders : Array SpellRiderSpec := #[]
deriving BEq, Repr, Inhabited

namespace StaticManaSpentInterest

private def pushUnique {α : Type} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

def isEmpty (i : StaticManaSpentInterest) : Bool :=
  !i.fromTreasure && !i.fromSource && i.colors.isEmpty &&
    !i.anyAmount && !i.anyColorCount && i.riders.isEmpty

def merge (a b : StaticManaSpentInterest) : StaticManaSpentInterest :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else
    { fromTreasure := a.fromTreasure || b.fromTreasure
      fromSource := a.fromSource || b.fromSource
      colors := b.colors.foldl pushUnique a.colors
      anyAmount := a.anyAmount || b.anyAmount
      anyColorCount := a.anyColorCount || b.anyColorCount
      riders := b.riders.foldl pushUnique a.riders }

/-- Apply Layer-3 color-word `TextChange`s to observed mana colors (CR 612.1 / 613.1c). -/
def applyTextChanges (tcs : Array TextChange) (i : StaticManaSpentInterest) :
    StaticManaSpentInterest :=
  if tcs.isEmpty || i.colors.isEmpty then i
  else
    { i with
      colors := i.colors.foldl (fun acc c =>
        pushUnique acc (HasTextChange.applyTextChanges tcs c)) #[] }

end StaticManaSpentInterest

/-- Per-face mana-spent interest breakdown distinguishing battlefield/command
permanents, full spell faces, and abilities active in non-battlefield zones. -/
structure CardManaSpentInterest where
  /-- Interest from `keywords`, `allActivatedAbilities`, `triggeredAbilities`,
  and `staticAbilities` (everything active on the battlefield or command zone). -/
  permanent : StaticManaSpentInterest := {}
  /-- Interest from `spellAbility` (`effect` + `additionalCosts`) plus `permanent`. -/
  spell : StaticManaSpentInterest := {}
  /-- Interest from `allActivatedAbilities` and `triggeredAbilities` active in
  each non-battlefield zone (`hand`, `graveyard`, `exile`, `library`, `stack`, etc.). -/
  byNonBfZone : Array (ZoneKind × StaticManaSpentInterest) := #[]
deriving BEq, Repr, Inhabited

def CardManaSpentInterest.forNonBfZone (ci : CardManaSpentInterest) (zk : ZoneKind) :
    StaticManaSpentInterest :=
  match ci.byNonBfZone.find? (·.1 == zk) with
  | some (_, i) => i
  | none => {}

private def manaSpentPredStaticInterest : ManaSpentPred → StaticManaSpentInterest
  | .fromTreasure => { fromTreasure := true }
  | .fromSource => { fromSource := true }
  | .ofColor c => { colors := #[c] }
  | .amount _ _ => { anyAmount := true }
  | .colorCount _ _ => { anyColorCount := true }
  | .withRider r => { riders := #[r] }

mutual
private partial def valExprManaInterest : ValueExpr → StaticManaSpentInterest
  | .manaSpent oe distinctColors =>
    let base : StaticManaSpentInterest :=
      if distinctColors then { anyColorCount := true } else { anyAmount := true }
    base.merge (objExprManaInterest oe)
  | .binary _ lhs rhs => (valExprManaInterest lhs).merge (valExprManaInterest rhs)
  | .objectStat _ oe
  | .counterCount _ oe
  | .castCount _ oe
  | .aggregate _ _ oe
  | .basicLandTypeCount oe
  | .cardTypeCount oe
  | .subtypeCount _ oe
  | .colorCountAmong oe
  | .manaSymbols _ oe => objExprManaInterest oe
  | .playerMetric _ who => playerExprManaInterest who
  | .maxControlled who pred =>
    (playerFilterManaInterest who).merge (objPredManaInterest pred)
  | .const _ | .chosenX | .eventAmount | .stepMetric _ _ | .chosenNumberOnSource => {}

private partial def playerFilterManaInterest (pf : PlayerFilter) : StaticManaSpentInterest :=
  playerPredManaInterest pf.pred

private partial def playerPredManaInterest : PlayerPred → StaticManaSpentInterest
  | .all ps | .anyOf ps => ps.foldl (fun acc p => acc.merge (playerPredManaInterest p)) {}
  | .not p => playerPredManaInterest p
  | .metric _ _ rhs => valExprManaInterest rhs
  | .controls f minCnt => (objFilterManaInterest f).merge (valExprManaInterest minCnt)
  | .matchesExpr who => playerExprManaInterest who
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer | .isDefendingPlayer
  | .isSeat _ | .thatPlayer => {}

private partial def playerExprManaInterest : PlayerExpr → StaticManaSpentInterest
  | .controllerOf oe | .ownerOf oe => objExprManaInterest oe
  | .matching _ pred => playerPredManaInterest pred
  | .randomPlayer pf => playerFilterManaInterest pf
  | .chosenBy chooser _ filter =>
    (playerExprManaInterest chooser).merge (playerFilterManaInterest filter)
  | .you | .activePlayer | .defendingPlayer | .monarch | .target _
  | .triggerPlayer _ | .stepPlayers _ => {}

private partial def zoneOwnerManaInterest : ZoneOwnerSpec → StaticManaSpentInterest
  | .any => {}
  | .matching pf => playerFilterManaInterest pf
  | .ofPlayer who => playerExprManaInterest who

private partial def zoneSetManaInterest (zs : ZoneSetSpec) : StaticManaSpentInterest :=
  zoneOwnerManaInterest zs.owner

private partial def objFilterManaInterest (f : ObjectFilter) : StaticManaSpentInterest :=
  (zoneSetManaInterest f.zones).merge (objPredManaInterest f.pred)

private partial def combatRoleManaInterest : CombatRolePred → StaticManaSpentInterest
  | .attackingPlayer who => playerExprManaInterest who
  | .blockingObject att => objExprManaInterest att
  | .attacking | .attackingAlone | .blocking | .blocked | .unblocked => {}

private partial def objOrPlayerManaInterest : ObjectOrPlayerExpr → StaticManaSpentInterest
  | .object oe => objExprManaInterest oe
  | .player who => playerExprManaInterest who
  | .either oe who => (objExprManaInterest oe).merge (playerExprManaInterest who)

private partial def recipFilterManaInterest : RecipientFilter → StaticManaSpentInterest
  | .player pf => playerFilterManaInterest pf
  | .object f => objFilterManaInterest f
  | .playerOrObject pf f => (playerFilterManaInterest pf).merge (objFilterManaInterest f)
  | .any => {}

private partial def objExprManaInterest : ObjectExpr → StaticManaSpentInterest
  | .topOfLibrary who cnt => (playerExprManaInterest who).merge (valExprManaInterest cnt)
  | .inZones zs pred => (zoneSetManaInterest zs).merge (objPredManaInterest pred)
  | .filter oe pred => (objExprManaInterest oe).merge (objPredManaInterest pred)
  | .extremum _ _ oe | .targetsOf oe | .linkedExile oe | .linkedObjects oe => objExprManaInterest oe
  | .union oes => oes.foldl (fun acc oe => acc.merge (objExprManaInterest oe)) {}
  | .diff a b => (objExprManaInterest a).merge (objExprManaInterest b)
  | .this | .target _ | .allTargets | .attachedHost | .triggerSubject
  | .stepObjects _ | .costPaidObjects => {}

private partial def objPredManaInterest : ObjectPred → StaticManaSpentInterest
  | .all ps | .any ps => ps.foldl (fun acc p => acc.merge (objPredManaInterest p)) {}
  | .not p => objPredManaInterest p
  | .stat _ _ rhs | .counterCount _ _ rhs => valExprManaInterest rhs
  | .combatRole role => combatRoleManaInterest role
  | .controlledBy pf | .ownedBy pf => playerFilterManaInterest pf
  | .attachedTo oe | .shares _ oe => objExprManaInterest oe
  | .hasAttachment f => objFilterManaInterest f
  | .targets tgt => objOrPlayerManaInterest tgt
  | .dealtDamageThisTurn _ recip? _ => recip?.map recipFilterManaInterest |>.getD {}
  | .receivedCounterThisTurn _ byP? => byP?.map playerFilterManaInterest |>.getD {}
  | .hasType _ | .hasSupertype _ | .hasSubtype _ | .hasColor _ | .colorCount _ _
  | .named _ | .hasKeyword _ | .statParity _ _ | .isToken _ | .isFaceDown _ | .isCopy _
  | .isCommander | .isKind _ | .tapped _ | .phasedOut _ | .hasDesignation _
  | .sameAs _ | .otherThan _ | .wasCast | .castFrom _ | .enteredThisTurn
  | .attackedThisTurn | .wasDealtDamageThisTurn | .putIntoGraveyardFromBattlefieldThisTurn
  | .chosenAnchorIs _ => {}
end

private def countRangeManaInterest : ExprCountRange → StaticManaSpentInterest
  | .exact n | .upTo n => valExprManaInterest n
  | .between lo hi => (valExprManaInterest lo).merge (valExprManaInterest hi)
  | .anyNumber => {}

private def eventPatManaInterest : EventPattern → StaticManaSpentInterest
  | .permanentEntered p | .permanentDied p _ | .permanentLeftBattlefield p
  | .attackedWith p _ | .castSpell p | .discardedCard p | .permanentReturnedToHand p
  | .exerted p => objPredManaInterest p
  | .drewCard _ | .milledCard _ | .gainedLife _ | .lostLife _
  | .dealtDamage _ _ | .activatedLoyalty | .beheld _ | .proliferated | .facedDilemma _ => {}

private def eventHistoryManaInterest : EventHistoryPred → StaticManaSpentInterest
  | .scriedThisTurn who | .surveilledThisTurn who => playerFilterManaInterest who
  | .eventOccurredThisTurn who pat | .eventOccurredLastTurn who pat =>
    (playerFilterManaInterest who).merge (eventPatManaInterest pat)
  | .firstResolutionThisTurn | .nthResolutionThisTurn _ | .optionalOnceUnusedThisTurn => {}

private def durManaInterest : DurationExpr → StaticManaSpentInterest
  | .untilNextTurnOf who | .untilEndOfNextTurnOf who => playerExprManaInterest who
  | .whileControlledBy oe who => (objExprManaInterest oe).merge (playerExprManaInterest who)
  | .whileOnBattlefield oe | .untilLeavesBattlefield oe
  | .whileHasCounter oe _ | .whileInZone oe _ | .whileTapped oe => objExprManaInterest oe
  | .untilEndOfTurn | .untilEndOfCombat | .untilEndOfStepOrPhase _
  | .untilStepOrPhase _ | .indefinite => {}

private partial def condManaInterest : Condition → StaticManaSpentInterest
  | .castPred (.manaSpentMatches mp _) => manaSpentPredStaticInterest mp
  | .castPred _ => {}
  | .cmp _ lhs rhs => (valExprManaInterest lhs).merge (valExprManaInterest rhs)
  | .exists oe | .allShare oe _ => objExprManaInterest oe
  | .forAll oe pred => (objExprManaInterest oe).merge (objPredManaInterest pred)
  | .playerPred who pred => (playerExprManaInterest who).merge (playerPredManaInterest pred)
  | .turnHistory hp => eventHistoryManaInterest hp
  | .all cs | .any cs => cs.foldl (fun acc c => acc.merge (condManaInterest c)) {}
  | .not c => condManaInterest c
  | .stepSucceeded _ | .duringStep _ | .duringPhase _ | .isYourTurn | .isNight => {}

private def costCountManaInterest : CostCountSpec → StaticManaSpentInterest
  | .count n | .totalPowerAtLeast n | .totalManaValueAtLeast n
  | .totalManaSymbolsAtLeast _ n => valExprManaInterest n
  | .anyNumber => {}

private def selfOrFilterManaInterest : SelfOrFilter → StaticManaSpentInterest
  | .self => {}
  | .filter pred => objPredManaInterest pred

private def discardTargetManaInterest : DiscardCostTarget → StaticManaSpentInterest
  | .matching pred => objPredManaInterest pred
  | .self | .hand | .random => {}

private def counterTargetManaInterest : CounterCostTarget → StaticManaSpentInterest
  | .filter pred => objPredManaInterest pred
  | .self | .payer => {}

mutual
private partial def costItemManaInterest : CostItem → StaticManaSpentInterest
  | .tapObjects cnt f | .reveal cnt f =>
    (costCountManaInterest cnt).merge (objPredManaInterest f)
  | .payLife amt | .waterbend amt => valExprManaInterest amt
  | .sacrifice cnt what | .removeCounters cnt _ what | .returnToHand cnt what =>
    (costCountManaInterest cnt).merge (selfOrFilterManaInterest what)
  | .discard cnt what =>
    (costCountManaInterest cnt).merge (discardTargetManaInterest what)
  | .exile cnt zs what _ | .putOnLibrary cnt zs what _ =>
    (costCountManaInterest cnt)
      |>.merge (zoneSetManaInterest zs)
      |>.merge (selfOrFilterManaInterest what)
  | .putCounters cnt _ tgt =>
    (valExprManaInterest cnt).merge (counterTargetManaInterest tgt)
  | .or choices => choices.foldl (fun acc c => acc.merge (costSpecManaInterest c)) {}
  | .mana _ | .loyalty _ | .tapSelf | .untapSelf | .behold _ => {}

private partial def costSpecManaInterest (cs : CostSpec) : StaticManaSpentInterest :=
  cs.items.foldl (fun acc item => acc.merge (costItemManaInterest item)) {}
end

private def groupConstraintManaInterest : GroupTargetConstraint → StaticManaSpentInterest
  | .totalManaValueAtMost cap => valExprManaInterest cap
  | .shareCharacteristic _ | .distinctControllers | .distinctNames | .distinctCardTypes => {}

private def recipPredManaInterest : RecipientPred → StaticManaSpentInterest
  | .filtered op pf => (objPredManaInterest op).merge (playerFilterManaInterest pf)
  | .any | .otherThan _ => {}

private partial def targetDomainManaInterest : TargetDomain → StaticManaSpentInterest
  | .object zs pred => (zoneSetManaInterest zs).merge (objPredManaInterest pred)
  | .player pf => playerFilterManaInterest pf
  | .anyTarget rp => recipPredManaInterest rp
  | .stackAbility ctrl sp => (playerFilterManaInterest ctrl).merge (objPredManaInterest sp)
  | .anyOf ds => ds.foldl (fun acc d => acc.merge (targetDomainManaInterest d)) {}

private def targetSlotManaInterest (s : TargetSlot) : StaticManaSpentInterest :=
  (targetDomainManaInterest s.domain)
    |>.merge (s.division?.map (fun (_, v) => valExprManaInterest v) |>.getD {})
    |>.merge (s.groupConstraint?.map groupConstraintManaInterest |>.getD {})
    |>.merge (s.forEach?.map playerFilterManaInterest |>.getD {})
    |>.merge (s.altDomainIf?.map (fun (c, d) =>
      (condManaInterest c).merge (targetDomainManaInterest d)) |>.getD {})

private def targetSpecManaInterest (ts : TargetSpec) : StaticManaSpentInterest :=
  let sI := ts.slots.foldl (fun acc s => acc.merge (targetSlotManaInterest s)) {}
  ts.crossSlotConstraints.foldl (fun acc c =>
    match c.relation with
    | .distinct => acc
    | .group gc => acc.merge (groupConstraintManaInterest gc)) sI

private def qualityFilterManaInterest : QualityFilter → StaticManaSpentInterest
  | .objectPred p => objPredManaInterest p
  | .color _ | .cardType _ | .subtype _ | .multicolored => {}

private def protQualityManaInterest : ProtectionQuality → StaticManaSpentInterest
  | .quality p => objPredManaInterest p
  | .color _ | .cardType _ | .chosenCardType | .subtype _
  | .everything | .allColors | .colorless => {}

def KeywordAbility.manaSpentInterest : KeywordAbility → StaticManaSpentInterest
  | .hexproof fq? => fq?.map qualityFilterManaInterest |>.getD {}
  | .ward c | .kicker c | .multikicker c | .squad c | .replicate c
  | .flashback c | .morph c | .impending _ c | .suspend _ c | .sneak c | .beamMeUp c =>
    costSpecManaInterest c
  | .protection pq => protQualityManaInterest pq
  | .landwalk p => objPredManaInterest p
  | .affinity f => objFilterManaInterest f
  | .equip f c => (objPredManaInterest f).merge (costSpecManaInterest c)
  | .cycling f? c =>
    (f?.map objPredManaInterest |>.getD {}).merge (costSpecManaInterest c)
  | .simple .sunburst => { anyColorCount := true }
  | .simple _ | .toxic _ | .gift _ | .crew _ | .teamwork _ | .hideaway _ => {}

def CostSpec.manaSpentInterest (cs : CostSpec) : StaticManaSpentInterest :=
  costSpecManaInterest cs

private def turnOwnerManaInterest : TurnOwnerSpec → StaticManaSpentInterest
  | .player who => playerFilterManaInterest who
  | .controllerOf oe => objExprManaInterest oe

private def attackTargetManaInterest : AttackTargetFilter → StaticManaSpentInterest
  | .any => {}
  | .player who | .playerOrPlaneswalker who => playerFilterManaInterest who

private def targetSubjManaInterest : TargetSubjectFilter → StaticManaSpentInterest
  | .object p => objPredManaInterest p
  | .playerOrPermanent => {}

private def zoneEndpointManaInterest : ZoneEndpointSpec → StaticManaSpentInterest
  | .inZones zs => zoneSetManaInterest zs
  | .any | .notIn _ => {}

private partial def trigPatManaInterest : TriggerPattern → StaticManaSpentInterest
  | .zoneChange subj fz tz _ act? =>
    (objPredManaInterest subj)
      |>.merge (zoneEndpointManaInterest fz)
      |>.merge (zoneEndpointManaInterest tz)
      |>.merge (act?.map playerFilterManaInterest |>.getD {})
  | .createTokens who tp => (playerFilterManaInterest who).merge (objPredManaInterest tp)
  | .sacrifice who subj => (playerFilterManaInterest who).merge (objPredManaInterest subj)
  | .drawCard who _ | .gainLife who | .loseLife who | .playerAction who _ =>
    playerFilterManaInterest who
  | .discard who cp _ => (playerFilterManaInterest who).merge (objPredManaInterest cp)
  | .becomesTapped subj _ _ _ | .becomesUntapped subj | .phasesOut subj
  | .blocks subj | .becomesBlocked subj | .exerts subj | .spellCountered subj
  | .stackObjectResolves subj _ | .abilityTriggers subj => objPredManaInterest subj
  | .becomesUnattached att host => (objPredManaInterest att).merge (objPredManaInterest host)
  | .controlLost subj fc => (objPredManaInterest subj).merge (playerFilterManaInterest fc)
  | .putCounters putter? _ subj =>
    (putter?.map playerFilterManaInterest |>.getD {}).merge (objPredManaInterest subj)
  | .attacks att tgt _ _ _ _ => (objPredManaInterest att).merge (attackTargetManaInterest tgt)
  | .damageDealt src recip _ _ _ => (objPredManaInterest src).merge (recipFilterManaInterest recip)
  | .castSpell caster sp _ manaSpent? _ _ tgt? =>
    (playerFilterManaInterest caster)
      |>.merge (objPredManaInterest sp)
      |>.merge (manaSpent?.map manaSpentPredStaticInterest |>.getD {})
      |>.merge (tgt?.map recipFilterManaInterest |>.getD {})
  | .activateAbility act src _ => (playerFilterManaInterest act).merge (objPredManaInterest src)
  | .becomesTarget subj byC _ => (targetSubjManaInterest subj).merge (playerFilterManaInterest byC)
  | .stepBegins _ whoseTurn => turnOwnerManaInterest whoseTurn
  | .whenCond inner cond => (trigPatManaInterest inner).merge (condManaInterest cond)
  | .or a b => (trigPatManaInterest a).merge (trigPatManaInterest b)

private def staticSubjManaInterest : StaticSubject → StaticManaSpentInterest
  | .self => {}
  | .matching f => objFilterManaInterest f

private def tagManaInterest : ActivationMechanicTag → StaticManaSpentInterest
  | .equip (some p) => objPredManaInterest p
  | .equip none | .cycling _ | .boast | .powerUp | .exhaust | .crew _ | .station | .loyalty => {}

private def staticPlayerRuleManaInterest : StaticPlayerRule → StaticManaSpentInterest
  | .maxHandSize w _ | .additionalLands w _ | .cantGainLife w
  | .cantLoseGame w | .cantWinGame w | .lifeTotalCantChange w
  | .gainDesignation w _ | .controlPlayer w
  | .dontLoseForZeroLife w | .cantAttack w => playerFilterManaInterest w
  | .cantSacrifice w p => (playerFilterManaInterest w).merge (objPredManaInterest p)
  | .hexproof w fq? =>
    (playerFilterManaInterest w).merge (fq?.map qualityFilterManaInterest |>.getD {})
  | .protectionFrom w q => (playerFilterManaInterest w).merge (protQualityManaInterest q)
  | .cantCastSpells w sp => (playerFilterManaInterest w).merge (objPredManaInterest sp)
  | .activateAsThoughHaste w sc => (playerFilterManaInterest w).merge (objFilterManaInterest sc)
  | .extraAbilityActivation tag sc _ => (tagManaInterest tag).merge (objFilterManaInterest sc)
  | .forbidAbilityActivation w tag => (playerFilterManaInterest w).merge (tagManaInterest tag)

private def staticPlayRuleManaInterest : StaticPlayRule → StaticManaSpentInterest
  | .lookAtTopOfLibrary w _ => playerFilterManaInterest w
  | .mayPlayFrom w _ p _ _ _ _ _ _ _ _ _ | .castAsThoughFlash w p _ _
  | .nextSpellCantBeCountered w p | .activateLoyaltyAsInstant w p =>
    (playerFilterManaInterest w).merge (objPredManaInterest p)
  | .grantKeywordToSpells w p kw _ =>
    (playerFilterManaInterest w)
      |>.merge (objPredManaInterest p)
      |>.merge (kw.manaSpentInterest)
  | .spellCantBeCountered p? => p?.map objPredManaInterest |>.getD {}
  | .castRestriction c => condManaInterest c
  | .mayBeginOnBattlefield | .canBeCommander => {}

private def staticCombatRuleManaInterest : StaticCombatRule → StaticManaSpentInterest
  | .cantAttack s | .cantAttackAlone s | .attacksEachCombatIfAble s | .goaded s
  | .mayExertAsItAttacks s _ | .attackDespiteDefender s
  | .maxAttackersPerPermanent s _ | .cantBeBlocked s
  | .minBlockers s _ | .maxBlockers s _ | .assignNegativePowerAsPositive s =>
    staticSubjManaInterest s
  | .cantAttackUnless s c => (staticSubjManaInterest s).merge (condManaInterest c)
  | .attackTax ap df cs =>
    (objPredManaInterest ap)
      |>.merge (playerFilterManaInterest df)
      |>.merge (costSpecManaInterest cs)
  | .attackPlaneswalkerTax ap pp cs =>
    (objPredManaInterest ap)
      |>.merge (objPredManaInterest pp)
      |>.merge (costSpecManaInterest cs)
  | .cantAttackPlayer ap df pw? =>
    (objPredManaInterest ap)
      |>.merge (playerFilterManaInterest df)
      |>.merge (pw?.map objPredManaInterest |>.getD {})
  | .cantBlock s c? => (staticSubjManaInterest s).merge (c?.map condManaInterest |>.getD {})
  | .cantBlockMatching bp ap => (objPredManaInterest bp).merge (objPredManaInterest ap)
  | .cantBeBlockedBy s bp => (staticSubjManaInterest s).merge (objPredManaInterest bp)
  | .assignCombatDamageByToughness sc _ => objFilterManaInterest sc

private def staticTriggerRuleManaInterest : StaticTriggerRule → StaticManaSpentInterest
  | .extraTrigger sc _ ev? =>
    (objFilterManaInterest sc).merge (ev?.map eventPatManaInterest |>.getD {})
  | .suppressEnteringTriggers sc => objFilterManaInterest sc

private def staticGameRuleManaInterest : StaticGameRule → StaticManaSpentInterest
  | .doesntUntapDuringUntapStep s c? =>
    (staticSubjManaInterest s).merge (c?.map condManaInterest |>.getD {})
  | .cantBecomeUntapped s | .mayChooseNotToUntap s | .cantBeBeamedUp s
  | .crewStationPowerMultiplier s _ => staticSubjManaInterest s
  | .cantBeTargetedBy s sp _ _ => (staticSubjManaInterest s).merge (objPredManaInterest sp)
  | .lockNonManaDuringPhase _ w | .legendRuleDisabled w => playerFilterManaInterest w
  | .planeswalkersSurviveZeroLoyalty sc | .cantHaveCountersPutOn sc _ | .cantPhaseIn sc
  | .untapDuringOthersUntapStep sc => objFilterManaInterest sc

private def costTargetManaInterest : CostTargetSpec → StaticManaSpentInterest
  | .thisSpell => {}
  | .spells caster pred _ _ _ => (playerFilterManaInterest caster).merge (objPredManaInterest pred)
  | .abilities act tag? sc tgt? _ =>
    (playerFilterManaInterest act)
      |>.merge (tag?.map tagManaInterest |>.getD {})
      |>.merge (objFilterManaInterest sc)
      |>.merge (tgt?.map objPredManaInterest |>.getD {})

private def costModManaInterest : CostModification → StaticManaSpentInterest
  | .reduceGeneric v | .increaseGeneric v => valExprManaInterest v
  | .alternativeFree => {}

private partial def ruleModManaInterest : RuleModification → StaticManaSpentInterest
  | .player r => staticPlayerRuleManaInterest r
  | .play r => staticPlayRuleManaInterest r
  | .combat r => staticCombatRuleManaInterest r
  | .trigger r => staticTriggerRuleManaInterest r
  | .game r => staticGameRuleManaInterest r
  | .costMod tgt mod _ => (costTargetManaInterest tgt).merge (costModManaInterest mod)
  | .all rules => rules.foldl (fun acc r => acc.merge (ruleModManaInterest r)) {}

private def destOwnerManaInterest : DestOwnerSpec → StaticManaSpentInterest
  | .player who => playerExprManaInterest who
  | .controller | .owner => {}

private def destZoneManaInterest : DestZoneSpec → StaticManaSpentInterest
  | .battlefield u | .hand u => destOwnerManaInterest u
  | .library u pos _ =>
    let posI := match pos with | .fromTop off => valExprManaInterest off | _ => {}
    (destOwnerManaInterest u).merge posI
  | .graveyard | .exile => {}

private def grantPlayPermManaInterest (gp : GrantPlayPermSpec) : StaticManaSpentInterest :=
  (durManaInterest gp.duration)
    |>.merge (gp.maxTotalManaValue?.map valExprManaInterest |>.getD {})
    |>.merge (gp.condition?.map condManaInterest |>.getD {})
    |>.merge (gp.filter?.map objPredManaInterest |>.getD {})

private def delayedReturnManaInterest : DelayedReturnSpec → StaticManaSpentInterest
  | .immediately _ u | .atNextEndStep _ u | .returnThenExileAtEndStep _ u =>
    destOwnerManaInterest u
  | .returnIfThenExileAtEndStep p _ u =>
    (objPredManaInterest p).merge (destOwnerManaInterest u)

private def moveChoiceManaInterest (ch : MoveChoiceSpec) : StaticManaSpentInterest :=
  let chooserI := match ch.chooser with | .player w => playerExprManaInterest w | _ => {}
  chooserI
    |>.merge (countRangeManaInterest ch.count)
    |>.merge (ch.filter?.map objPredManaInterest |>.getD {})
    |>.merge (ch.groupConstraint?.map groupConstraintManaInterest |>.getD {})
    |>.merge (ch.unlessMatching?.map objPredManaInterest |>.getD {})

private def moveModsManaInterest (mods : MoveMods) : StaticManaSpentInterest :=
  let base :=
    (mods.attachTo?.map objExprManaInterest |>.getD {})
      |>.merge (mods.delayedReturn?.map delayedReturnManaInterest |>.getD {})
      |>.merge (mods.grantPlayPerm?.map grantPlayPermManaInterest |>.getD {})
      |>.merge (mods.choice?.map moveChoiceManaInterest |>.getD {})
  let withCnt := mods.enterCounters.foldl (fun acc (_, v) => acc.merge (valExprManaInterest v)) base
  let withCntIf := mods.enterCountersIf.foldl (fun acc (p, _, v) =>
    acc.merge (objPredManaInterest p) |>.merge (valExprManaInterest v)) withCnt
  mods.enterKeywords.foldl (fun acc kw => acc.merge kw.manaSpentInterest) withCntIf

private def enterModsManaInterest (mods : EnterMods) : StaticManaSpentInterest :=
  let delayedI :=
    match mods.delayedAction? with
    | some (.sacrificeAtEndStepUnless cond) => condManaInterest cond
    | _ => {}
  let base := (mods.attachTo?.map objExprManaInterest |>.getD {}).merge delayedI
  let withCnt := mods.counters.foldl (fun acc (_, v) => acc.merge (valExprManaInterest v)) base
  mods.grantKeywordsUntilEot.foldl (fun acc kw => acc.merge kw.manaSpentInterest) withCnt

private def recipExprManaInterest : RecipientExpr → StaticManaSpentInterest
  | .objects oe => objExprManaInterest oe
  | .players who => playerExprManaInterest who
  | .both oe who => (objExprManaInterest oe).merge (playerExprManaInterest who)
  | .targetSlot _ | .allTargets => {}

private def damageOpManaInterest : DamageOp → StaticManaSpentInterest
  | .deal src to amt _ =>
    (objExprManaInterest src)
      |>.merge (recipExprManaInterest to)
      |>.merge (valExprManaInterest amt)
  | .fight a b _ => (objExprManaInterest a).merge (objExprManaInterest b)

private def lifeOpManaInterest : LifeOp → StaticManaSpentInterest
  | .gain w a | .lose w a | .set w a =>
    (playerExprManaInterest w).merge (valExprManaInterest a)

private def counterModeManaInterest : CounterModifyMode → StaticManaSpentInterest
  | .put _ cnt | .distribute _ cnt => valExprManaInterest cnt
  | .remove _ cnt => countRangeManaInterest cnt
  | .moveAll fromObj _ | .moveOne fromObj _
  | .copyFromLki fromObj | .copyMissingKeywords fromObj => objExprManaInterest fromObj
  | .double _ | .putAnotherOfChosen => {}

private def permOpManaInterest : PermanentOp → StaticManaSpentInterest
  | .modifyCounters mode oe ch? =>
    (counterModeManaInterest mode)
      |>.merge (objExprManaInterest oe)
      |>.merge (ch?.map moveChoiceManaInterest |>.getD {})
  | .setTapped oe _ ch? | .assimilate oe ch? _ =>
    (objExprManaInterest oe).merge (ch?.map moveChoiceManaInterest |>.getD {})
  | .attach a b _ => (objExprManaInterest a).merge (objExprManaInterest b)
  | .phaseOut oe p? => (objExprManaInterest oe).merge (p?.map playerExprManaInterest |>.getD {})
  | .transform oe | .turnFaceUp oe | .setDesignation oe _ _ | .reselectAttackTarget oe _ =>
    objExprManaInterest oe
  | .shareKeywords fromSc toObjs _ dur =>
    (objFilterManaInterest fromSc)
      |>.merge (objExprManaInterest toObjs)
      |>.merge (durManaInterest dur)

private def manaPaletteManaInterest : ManaPoolPalette → StaticManaSpentInterest
  | .commanderColorIdentity who => playerExprManaInterest who
  | .colorsAmong oe | .typesLandsCouldProduce oe => objExprManaInterest oe
  | .explicit _ | .anyColor | .chosenColorOnSource => {}

private def manaProdManaInterest (prod : ManaProductionSpec) : StaticManaSpentInterest :=
  match prod.spec with
  | .sequence items => items.foldl (fun acc (_, v) => acc.merge (valExprManaInterest v)) {}
  | .oneOf pal amt | .combination pal amt =>
    (manaPaletteManaInterest pal).merge (valExprManaInterest amt)
  | .colorAmong pal _ => manaPaletteManaInterest pal

private def playerOpManaInterest : PlayerOp → StaticManaSpentInterest
  | .drawCards w amt | .scry w amt | .surveil w amt | .amass w _ amt | .discover w amt =>
    (playerExprManaInterest w).merge (valExprManaInterest amt)
  | .empowerPlaneswalker _ amt => valExprManaInterest amt
  | .proliferate w amt tgt? =>
    (playerExprManaInterest w)
      |>.merge (valExprManaInterest amt)
      |>.merge (tgt?.map objExprManaInterest |>.getD {})
  | .addMana w prod => (playerExprManaInterest w).merge (manaProdManaInterest prod)
  | .explore oe | .connive oe => objExprManaInterest oe
  | .shuffle w | .temptWithRing w => playerExprManaInterest w
  | .setStatus w _ cond? =>
    (playerExprManaInterest w).merge (cond?.map condManaInterest |>.getD {})
  | .choose w kind =>
    let kI := match kind with
      | .keyword ks => ks.foldl (fun acc kw => acc.merge kw.manaSpentInterest) {}
      | .creatureType | .color | .oddOrEven | .playerWithMostLife => {}
    (playerExprManaInterest w).merge kI
  | .inspectLibrary spec =>
    let srcI := match spec.source with
      | .topCards w cnt _ | .millCards w cnt =>
        (playerExprManaInterest w).merge (valExprManaInterest cnt)
      | .revealUntil w pred cnt _ =>
        (playerExprManaInterest w)
          |>.merge (objPredManaInterest pred)
          |>.merge (valExprManaInterest cnt)
      | .allButBottom w | .outsideTheGame w _ => playerExprManaInterest w
    let actI := match spec.action with
      | .takeMatching pred cnt dest mods _ _ =>
        (objPredManaInterest pred)
          |>.merge (countRangeManaInterest cnt)
          |>.merge (destZoneManaInterest dest)
          |>.merge (moveModsManaInterest mods)
      | .splitIntoPiles sp ch _ d1 d2 _ =>
        (playerExprManaInterest sp)
          |>.merge (playerExprManaInterest ch)
          |>.merge (destZoneManaInterest d1)
          |>.merge (destZoneManaInterest d2)
      | .distributeEachOpponent dest mods | .moveAll dest mods =>
        (destZoneManaInterest dest).merge (moveModsManaInterest mods)
      | .none => {}
    (playerExprManaInterest spec.chooser).merge srcI |>.merge actI
  | .searchLibrary spec =>
    let secI :=
      match spec.secondDest? with
      | none => {}
      | some (d2, m2) => (destZoneManaInterest d2).merge (moveModsManaInterest m2)
    (playerExprManaInterest spec.searcher)
      |>.merge (zoneSetManaInterest spec.zones)
      |>.merge (objPredManaInterest spec.filter)
      |>.merge (countRangeManaInterest spec.count)
      |>.merge (spec.groupConstraint?.map groupConstraintManaInterest |>.getD {})
      |>.merge (destZoneManaInterest spec.dest)
      |>.merge (moveModsManaInterest spec.mods)
      |>.merge secI
      |>.merge (spec.untapIf?.map condManaInterest |>.getD {})
  | .reveal w oe cnt? =>
    (playerExprManaInterest w)
      |>.merge (objExprManaInterest oe)
      |>.merge (cnt?.map countRangeManaInterest |>.getD {})

private def turnOpManaInterest : TurnOp → StaticManaSpentInterest
  | .extraTurn w rule? =>
    (playerExprManaInterest w).merge (rule?.map ruleModManaInterest |>.getD {})
  | .extraPhase _ _ _ _ _ | .extraStep _ _ | .endPhase _ => {}

private def stackOpManaInterest : StackOp → StaticManaSpentInterest
  | .counterStack oe _ _ | .chooseNewTargets oe _ => objExprManaInterest oe
  | .copyStackObject oe copies _ =>
    (objExprManaInterest oe).merge (valExprManaInterest copies)
  | .mayCastOrPlay oe perm =>
    (objExprManaInterest oe).merge (grantPlayPermManaInterest perm)

private def forEachManaInterest : ForEachSpec → StaticManaSpentInterest
  | .eachPlayer pf => playerFilterManaInterest pf
  | .eachObject oe => objExprManaInterest oe
  | .repeatTimes cnt => valExprManaInterest cnt
  | .eachTargetSlot => {}

mutual
private partial def copyModManaInterest : CopyModification → StaticManaSpentInterest
  | .addKeywords ks => ks.foldl (fun acc kw => acc.merge kw.manaSpentInterest) {}
  | .addAbilities gas => gas.foldl (fun acc ga => acc.merge (grantedAbilityManaInterest ga)) {}
  | .setName _ | .setBasePT _ _ | .addSupertypes _ | .addTypes _
  | .addSubtypes _ | .replaceCreatureSubtypes _ | .addColors _ | .removeSupertype _ => {}

private partial def tokenSpecManaInterest : TokenSpec → StaticManaSpentInterest
  | .predefined _ => {}
  | .custom cs =>
    let base :=
      (cs.power?.map valExprManaInterest |>.getD {})
        |>.merge (cs.toughness?.map valExprManaInterest |>.getD {})
    let withKw := cs.keywords.foldl (fun acc kw => acc.merge kw.manaSpentInterest) base
    cs.abilities.foldl (fun acc ga => acc.merge (grantedAbilityManaInterest ga)) withKw
  | .copyOf oe cmods =>
    cmods.foldl (fun acc cm => acc.merge (copyModManaInterest cm)) (objExprManaInterest oe)

private partial def staticRepManaInterest : StaticReplacementSpec → StaticManaSpentInterest
  | .entersTapped subj unlessCond? =>
    (staticSubjManaInterest subj).merge (unlessCond?.map condManaInterest |>.getD {})
  | .entersTappedUnlessPay cost => costSpecManaInterest cost
  | .entersWithCounters subj _ cnt _ =>
    (staticSubjManaInterest subj).merge (valExprManaInterest cnt)
  | .asEntersMayCopy f dur mods _ =>
    let base := (objFilterManaInterest f).merge (durManaInterest dur)
    mods.foldl (fun acc cm => acc.merge (copyModManaInterest cm)) base
  | .exileInsteadOfDying sc bt? =>
    (objFilterManaInterest sc).merge (bt?.map tokenSpecManaInterest |>.getD {})
  | .multiplyTokens who _ | .extraDraw who _ _ | .unspentManaBecomesColorless who
  | .modifyLifeGain who _ _ | .replaceDrawWithRevealUntil who _ =>
    playerFilterManaInterest who
  | .extraTokenWith who tp tok _ | .replaceTokens who tp tok =>
    (playerFilterManaInterest who)
      |>.merge (objPredManaInterest tp)
      |>.merge (tokenSpecManaInterest tok)
  | .extraDrawOnConnive who sc _ =>
    (playerFilterManaInterest who).merge (objFilterManaInterest sc)
  | .modifyCountersPut sc _ byP? _ _ =>
    (objFilterManaInterest sc).merge (byP?.map playerFilterManaInterest |>.getD {})
  | .preventDamage subj amt? =>
    (staticSubjManaInterest subj).merge (amt?.map valExprManaInterest |>.getD {})
  | .preventDamageToPlayer who amt? =>
    (playerFilterManaInterest who).merge (amt?.map valExprManaInterest |>.getD {})
  | .modifyDamage sc _ recip _ addAmt =>
    (objFilterManaInterest sc)
      |>.merge (recipFilterManaInterest recip)
      |>.merge (valExprManaInterest addAmt)
  | .healOtherDamageWhenDealt subj => staticSubjManaInterest subj
  | .entersUntapped sc | .entersTappedAndAttacking sc | .saveFromDestroyRemoveCounters sc _ =>
    objFilterManaInterest sc
  | .all specs => specs.foldl (fun acc s => acc.merge (staticRepManaInterest s)) {}
  | .entersWithDesignation _ | .asEntersChoose _
  | .exileOnLeaveStack | .entersTappedAndAttackingSameDefender => {}

private partial def contModManaInterest : ContinuousModification → StaticManaSpentInterest
  | .grantKeywords ks | .loseKeywords ks =>
    ks.foldl (fun acc kw => acc.merge kw.manaSpentInterest) {}
  | .grantActivated abs => abs.foldl (fun acc ab => acc.merge (actManaInterest ab)) {}
  | .grantTriggered abs => abs.foldl (fun acc ab => acc.merge (trigManaInterest ab)) {}
  | .grantStatic sas => sas.foldl (fun acc sa => acc.merge (staticManaInterest sa)) {}
  | .copyActivatedFrom sc => objFilterManaInterest sc
  | .setBasePT p? t? =>
    (p?.map valExprManaInterest |>.getD {}).merge (t?.map valExprManaInterest |>.getD {})
  | .modifyPT p t => (valExprManaInterest p).merge (valExprManaInterest t)
  | .gainControl who => playerExprManaInterest who
  | .exchangeControl oe => objExprManaInterest oe
  | .becomeCopyOf oe mods =>
    mods.foldl (fun acc cm => acc.merge (copyModManaInterest cm)) (objExprManaInterest oe)
  | .applyRule rule => ruleModManaInterest rule
  | .all mods => mods.foldl (fun acc m => acc.merge (contModManaInterest m)) {}
  | .modifyTypes _ | .addAllCreatureTypes | .modifyColors _ | .loseAllAbilities => {}

private partial def staticManaInterest : StaticAbility → StaticManaSpentInterest
  | .characteristicDefining (.setPT p? t?) =>
    (p?.map valExprManaInterest |>.getD {}).merge (t?.map valExprManaInterest |>.getD {})
  | .characteristicDefining _ => {}
  | .continuous cond? sc mod =>
    (cond?.map condManaInterest |>.getD {})
      |>.merge (objFilterManaInterest sc)
      |>.merge (contModManaInterest mod)
  | .ruleModifying cond? rule =>
    (cond?.map condManaInterest |>.getD {}).merge (ruleModManaInterest rule)
  | .costModifier cond? appliesTo mod =>
    (cond?.map condManaInterest |>.getD {})
      |>.merge (costTargetManaInterest appliesTo)
      |>.merge (costModManaInterest mod)
  | .replacement cond? spec =>
    (cond?.map condManaInterest |>.getD {}).merge (staticRepManaInterest spec)
  | .enchantRestriction slot => targetSlotManaInterest slot

private partial def effectManaInterest (eff : Effect) : StaticManaSpentInterest :=
  (targetSpecManaInterest eff.targets).merge (instrManaInterest eff.body)

private partial def actManaInterest (ab : ActivatedAbility) : StaticManaSpentInterest :=
  let base :=
    (costSpecManaInterest ab.cost)
      |>.merge (effectManaInterest ab.effect)
      |>.merge (ab.condition?.map condManaInterest |>.getD {})
      |>.merge (ab.tag?.map tagManaInterest |>.getD {})
  ab.costReductions.foldl (fun acc r =>
    acc
      |>.merge (valExprManaInterest r.amount)
      |>.merge (r.condition?.map condManaInterest |>.getD {})) base

private partial def trigManaInterest (ab : TriggeredAbility) : StaticManaSpentInterest :=
  if ab.isManaSpentCastScry then {}
  else
    (trigPatManaInterest ab.pattern)
      |>.merge (ab.interveningIf?.map condManaInterest |>.getD {})
      |>.merge (effectManaInterest ab.effect)

private partial def grantedAbilityManaInterest : GrantedAbility → StaticManaSpentInterest
  | .keyword kw => kw.manaSpentInterest
  | .activated ab => actManaInterest ab
  | .triggered ab => trigManaInterest ab
  | .static sa => staticManaInterest sa

private partial def instrManaInterest : Instruction → StaticManaSpentInterest
  | .noop => {}
  | .seq steps => steps.foldl (fun acc s => acc.merge (instrManaInterest s)) {}
  | .bind _ step cont => (instrManaInterest step).merge (instrManaInterest cont)
  | .ifCond cond t e =>
    (condManaInterest cond)
      |>.merge (instrManaInterest t)
      |>.merge (instrManaInterest e)
  | .optional who cost? y n _ =>
    (playerExprManaInterest who)
      |>.merge (cost?.map costSpecManaInterest |>.getD {})
      |>.merge (instrManaInterest y)
      |>.merge (instrManaInterest n)
  | .unlessPays payer cost u =>
    (playerExprManaInterest payer)
      |>.merge (costSpecManaInterest cost)
      |>.merge (instrManaInterest u)
  | .chooseModes spec =>
    let base :=
      (valExprManaInterest spec.minModes)
        |>.merge (valExprManaInterest spec.maxModes)
        |>.merge (spec.altCountIf?.map (fun (c, lo, hi) =>
          (condManaInterest c)
            |>.merge (valExprManaInterest lo)
            |>.merge (valExprManaInterest hi)) |>.getD {})
    spec.modes.foldl (fun acc m => acc.merge (effectManaInterest m)) base
  | .forEach iter _ body =>
    (forEachManaInterest iter).merge (instrManaInterest body)
  | .queueReflexiveTrigger ab => trigManaInterest ab
  | .installEffect op =>
    match op with
    | .applyContinuous dur oe mod =>
      (durManaInterest dur)
        |>.merge (objExprManaInterest oe)
        |>.merge (contModManaInterest mod)
    | .applyRule dur rule => (durManaInterest dur).merge (ruleModManaInterest rule)
    | .applyReplacement dur spec => (durManaInterest dur).merge (staticRepManaInterest spec)
    | .createDelayedTrigger spec =>
      (trigPatManaInterest spec.pattern)
        |>.merge (durManaInterest spec.duration)
        |>.merge (spec.interveningIf?.map condManaInterest |>.getD {})
        |>.merge (effectManaInterest spec.effect)
  | .moveZone oe dest _ mods =>
    (objExprManaInterest oe)
      |>.merge (destZoneManaInterest dest)
      |>.merge (moveModsManaInterest mods)
  | .create op =>
    match op with
    | .tokens who cnt spec mods =>
      (playerExprManaInterest who)
        |>.merge (valExprManaInterest cnt)
        |>.merge (tokenSpecManaInterest spec)
        |>.merge (enterModsManaInterest mods)
    | .emblem who emb =>
      let sI := emb.staticAbilities.foldl (fun acc sa => acc.merge (staticManaInterest sa))
        (playerExprManaInterest who)
      let tI := emb.triggeredAbilities.foldl (fun acc ab => acc.merge (trigManaInterest ab)) sI
      emb.activatedAbilities.foldl (fun acc ab => acc.merge (actManaInterest ab)) tI
  | .permanent op => permOpManaInterest op
  | .damage op => damageOpManaInterest op
  | .life op => lifeOpManaInterest op
  | .player op => playerOpManaInterest op
  | .turn op => turnOpManaInterest op
  | .stack op => stackOpManaInterest op
end

def Effect.manaSpentInterest (eff : Effect) : StaticManaSpentInterest :=
  effectManaInterest eff

def Instruction.manaSpentInterest (instr : Instruction) : StaticManaSpentInterest :=
  instrManaInterest instr

def ActivatedAbility.manaSpentInterest (ab : ActivatedAbility) : StaticManaSpentInterest :=
  actManaInterest ab

def TriggeredAbility.manaSpentInterest (ab : TriggeredAbility) : StaticManaSpentInterest :=
  trigManaInterest ab

def StaticAbility.manaSpentInterest (sa : StaticAbility) : StaticManaSpentInterest :=
  staticManaInterest sa

/-- Mana-spent interest of `c`'s abilities active in non-battlefield zone `zk`
(short-circuits immediately when no ability on `c` lists `zk` in `activeZones`). -/
def CardDef.manaSpentInterestForZone (c : CardDef) (zk : ZoneKind) : StaticManaSpentInterest :=
  Id.run do
    let mut res : StaticManaSpentInterest := {}
    for ab in c.allActivatedAbilities do
      if ab.activeZones.contains zk then
        res := res.merge ab.manaSpentInterest
    for ab in c.triggeredAbilities do
      if ab.activeZones.contains zk then
        res := res.merge ab.manaSpentInterest
    return res

/-- Full static mana-spent interest summary of `c` (permanent abilities, spell
abilities, and non-battlefield zone-indexed abilities). -/
def CardDef.manaSpentInterest (c : CardDef) : CardManaSpentInterest :=
  Id.run do
    let mut perm : StaticManaSpentInterest := {}
    let mut byZone : Array (ZoneKind × StaticManaSpentInterest) := #[]
    let addZone (arr : Array (ZoneKind × StaticManaSpentInterest)) (zk : ZoneKind)
        (mi : StaticManaSpentInterest) : Array (ZoneKind × StaticManaSpentInterest) :=
      if zk == .battlefield || mi.isEmpty then arr
      else
        match arr.findIdx? (·.1 == zk) with
        | some i =>
          let (_, prev) := arr[i]!
          arr.set! i (zk, prev.merge mi)
        | none => arr.push (zk, mi)
    for kw in c.keywords do
      perm := perm.merge kw.manaSpentInterest
    for ab in c.allActivatedAbilities do
      let mi := ab.manaSpentInterest
      perm := perm.merge mi
      if !mi.isEmpty then
        for zk in ab.activeZones do
          byZone := addZone byZone zk mi
    for ab in c.triggeredAbilities do
      let mi := ab.manaSpentInterest
      perm := perm.merge mi
      if !mi.isEmpty then
        for zk in ab.activeZones do
          byZone := addZone byZone zk mi
    for sa in c.staticAbilities do
      perm := perm.merge sa.manaSpentInterest
    let mut sp := perm
    if let some sa := c.spellAbility then
      sp := sp.merge sa.effect.manaSpentInterest
      for ac in sa.additionalCosts do
        sp := sp.merge ac.cost.manaSpentInterest
    return { permanent := perm, spell := sp, byNonBfZone := byZone }

end Mtg.Engine
