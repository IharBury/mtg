import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.KeywordExpand

/-!
# Card definitions (CR 108, 109.3, section 2)

Printed Oracle characteristics: `PrintedStat` (CR 208.1–2), `DeckLimit`
(CR 100.2a), `SubFaceKind` / `SubFace` (CR 716 Adventure & CR 723 Prepare sub-faces),
and the slim 21-field `CardDef` with structural `BEq` and canonical `ToOracle` /
card characteristics and AST predicates (`renderFullOracle`, `summary`,
and `modellingError?` live in `Mtg.Engine.Card.CardDefPrint`).
-/

namespace Mtg.Engine

/-- Printed side of a creature's power/toughness box (CR 208.1 / 208.2 / 208.2a).
`star 0` prints `*`, `star k` prints `k+*`; when `*` is undetermined it counts as
0 so the stat evaluates to `addend` (CR 208.2a). -/
inductive PrintedStat where
  | fixed (n : Int)
  | star (addend : Int := 0)
deriving DecidableEq, Inhabited, BEq

namespace PrintedStat

/-- Value used when a `*` CDA cannot be determined (CR 208.2a: `*` is 0, `1+*` is 1). -/
def undeterminedValue : PrintedStat → Int
  | .fixed n => n
  | .star k => k

/-- Alias for `undeterminedValue`. -/
abbrev undetermined := undeterminedValue

end PrintedStat

/-- Constructed-play deck-limit override printed on a card (CR 100.2a). -/
inductive DeckLimit where
  /-- `"A deck can have any number of cards named <name>."` -/
  | unlimited
  /-- `"A deck can have up to N cards named <name>."` -/
  | maxCopies (n : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Discriminator for secondary sub-faces stored in `CardDef.subFaces`. -/
inductive SubFaceKind where
  /-- CR 716 Adventure sub-face (`//ADV//`). -/
  | adventure
  /-- CR 723 Preparation card prepare-spell sub-face (`//PREP//`). -/
  | prepare
deriving DecidableEq, Inhabited, BEq

/-- Alternative characteristics of a card's secondary sub-face (CR 716 Adventure
or CR 723 prepare spell), unified with `SpellAbility` and `StaticAbility`. -/
structure SubFace where
  kind : SubFaceKind
  name : String
  manaCost : ManaCost := ManaCost.empty
  colorIndicator : Option ColorSet := none
  supertypes : Array Supertype := #[]
  types : Array CardType := #[.sorcery]
  subtypes : Array CardSubtype := #[]
  keywords : Array KeywordAbility := #[]
  spellAbility : Option SpellAbility := none
  staticAbilities : Array StaticAbility := #[]
deriving Inhabited, BEq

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
  subtypes : Array CardSubtype := #[]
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
deriving Inhabited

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

/-- All printed Flashback `CostSpec`s on `c` (CR 702.34). -/
def flashbackCosts (c : CardDef) : Array CostSpec :=
  c.keywords.filterMap fun | .flashback cost => some cost | _ => none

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
  c.subtypes.any (· == s) ||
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
  c.modalSpec?.any (fun ms => !ms.chooseAtResolution)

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

/-- True when the printed spell may be announced with zero targets (including
modal spells with `minModes == 0`, such as "Choose up to two", CR 700.2b). -/
def allowsZeroTargets (c : CardDef) : Bool :=
  match c.modalSpec? with
  | some ms => ms.minModes == .const 0
  | none =>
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

/-- True when CR 601.2b must announce a choice additional cost (e.g. sacrifice-or-pay,
discard-or-pay, behold-or-pay). -/
def announcesAdditionalCost (c : CardDef) : Bool :=
  c.additionalChoiceCost?.isSome

def typeLine (c : CardDef) : String :=
  formatTypeLine c.supertypes c.types c.subtypes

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

/-- True when this card has `"<name> can be your commander."` (CR 903.3). -/
def canBeCommander (c : CardDef) : Bool :=
  c.staticAbilities.any fun ab =>
    ab.anyRule fun _ r =>
      match r with
      | .play .canBeCommander => true
      | _ => false

/-- Pre-game Commander deckbuilding rulebreaker exception carried by `c`, if any (MBC). -/
def rulebreaker? (c : CardDef) : Option RulebreakerSpec :=
  c.staticAbilities.findSome? fun ab =>
    match ab with
    | .ruleModifying _ r =>
      r.flatten.findSome? fun
        | .play (.rulebreaker spec) => some spec
        | _ => none
    | _ => none

/-- True when `c` is a legendary sorcery (CR 205.4e). -/
def isLegendarySorcery (c : CardDef) : Bool :=
  c.hasSupertype .legendary && c.isSorcery

/-- True when `c` has printed `Start your engines!` (CR 702.179). -/
def hasStartYourEngines (c : CardDef) : Bool :=
  c.keywords.contains .startYourEngines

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

end CardDef

namespace NamedCardToken

/-- Printed Oracle characteristics of a CR 111.11 named-card reference token
(with `isToken := true`, retaining mana cost, colors, supertypes, types, subtypes,
P/T, keywords, and abilities). -/
def toCardDef : NamedCardToken → CardDef
  | .akromaAngelOfWrath => {
      name := "Akroma, Angel of Wrath"
      manaCost := ManaCost.ofGenericAndColors 5 [.white, .white, .white]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.angel]
      isToken := true
      power := some (.fixed 6)
      toughness := some (.fixed 6)
      keywords := #[
        Keyword.flying, Keyword.firstStrike, Keyword.vigilance,
        Keyword.trample, Keyword.haste,
        .protection (.color (.literal .black)),
        .protection (.color (.literal .red))
      ]
    }
  | .scrybSprites => {
      name := "Scryb Sprites"
      manaCost := ManaCost.ofGenericAndColors 0 [.green]
      types := #[.creature]
      subtypes := #[.faerie]
      isToken := true
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      keywords := #[Keyword.flying]
    }
  | .lordOfThePit => {
      name := "Lord of the Pit"
      manaCost := ManaCost.ofGenericAndColors 4 [.black, .black, .black]
      types := #[.creature]
      subtypes := #[.demon]
      isToken := true
      power := some (.fixed 7)
      toughness := some (.fixed 7)
      keywords := #[Keyword.flying, Keyword.trample]
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        effect := {
          body := .bind ⟨0⟩
            (.moveZone
              (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you]))
              .graveyard .sacrifice
              { choice? := some { chooser := .controller, count := .exact (.const 1) } })
            (Instruction.ifThen (.not (.stepSucceeded ⟨0⟩))
              (.damage (.deal .this (.players .you) (.const 7))))
        }
      }]
    }
  | .baneslayerAngel => {
      name := "Baneslayer Angel"
      manaCost := ManaCost.ofGenericAndColors 3 [.white, .white]
      types := #[.creature]
      subtypes := #[.angel]
      isToken := true
      power := some (.fixed 5)
      toughness := some (.fixed 5)
      keywords := #[
        Keyword.flying, Keyword.firstStrike, Keyword.lifelink,
        .protection (.subtype (.literal .demon)),
        .protection (.subtype (.literal .dragon))
      ]
    }
  | .giantBadger => {
      name := "Giant Badger"
      manaCost := ManaCost.ofGenericAndColors 1 [.green, .green]
      types := #[.creature]
      subtypes := #[(CardSubtype.ofName? "Badger").getD .beast]
      isToken := true
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      triggeredAbilities := #[{
        word := .whenever
        pattern := .blocks (.sameAs .this)
        effect := {
          body := Instruction.pumpFixed .this 2 2
        }
      }]
    }
  | .blackLotus => {
      name := "Black Lotus"
      manaCost := ManaCost.zero
      types := #[.artifact]
      isToken := true
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
        effect := {
          body := .player (.addMana .you { spec := .oneOf .anyColor (.const 3) })
        }
      }]
    }
  | .ferozsBan => {
      name := "Feroz's Ban"
      manaCost := ManaCost.ofGeneric 6
      types := #[.artifact]
      isToken := true
      staticAbilities := #[
        .costModifier none (.spells .any (.hasType .creature)) (.increaseGeneric (.const 2))
      ]
    }

end NamedCardToken

namespace NamedConjuredCard

/-- Printed Oracle characteristics of a conjured non-token card (`isToken := false`),
matching official Gatherer Oracle text for all 13 cards conjured by MBA. -/
def toCardDef : NamedConjuredCard → CardDef
  | .moxRuby => {
      name := "Mox Ruby"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .red, .const 1)] }) }
      }]
    }
  | .moxEmerald => {
      name := "Mox Emerald"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .green, .const 1)] }) }
      }]
    }
  | .moxPearl => {
      name := "Mox Pearl"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .white, .const 1)] }) }
      }]
    }
  | .moxSapphire => {
      name := "Mox Sapphire"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .blue, .const 1)] }) }
      }]
    }
  | .moxJet => {
      name := "Mox Jet"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItem .tapSelf
        effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .black, .const 1)] }) }
      }]
    }
  | .ancestralRecall => {
      name := "Ancestral Recall"
      manaCost := ManaCost.ofGenericAndColors 0 [.blue]
      types := #[.instant]
      spellAbility := some {
        effect := {
          targets := TargetSpec.player
          body := .player (.drawCards (.target 0) (.const 3))
        }
      }
    }
  | .blackLotus => {
      name := "Black Lotus"
      manaCost := ManaCost.zero
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
        effect := {
          body := .player (.addMana .you { spec := .oneOf .anyColor (.const 3) })
        }
      }]
    }
  | .timetwister => {
      name := "Timetwister"
      manaCost := ManaCost.ofGenericAndColors 2 [.blue]
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          body := .seq #[
            .forEach (.eachPlayer .any) ⟨0⟩
              (.moveZone
                (.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer (.stepPlayers ⟨0⟩) } .anyObject)
                (.library .owner .shuffledIn false) .shuffleIntoLibrary {}),
            .player (.drawCards (.matching .anyPlayer .any) (.const 7))
          ]
        }
      }
    }
  | .timeWalk => {
      name := "Time Walk"
      manaCost := ManaCost.ofGenericAndColors 1 [.blue]
      types := #[.sorcery]
      spellAbility := some {
        effect := {
          body := .turn (.extraTurn .you none)
        }
      }
    }
  | .fblthpTheLost => {
      name := "Fblthp, the Lost"
      manaCost := ManaCost.ofGenericAndColors 1 [.blue]
      supertypes := #[.legendary]
      types := #[.creature]
      subtypes := #[.homunculus]
      power := some (.fixed 1)
      toughness := some (.fixed 1)
      triggeredAbilities := #[
        {
          word := .when
          pattern := TriggerPattern.thisEnters
          effect := {
            body := .ifCond
              (.any #[
                .thisMatches (.history (.enteredFrom .library true)),
                .castPred (.castFrom .library .this true)
              ])
              (.player (.drawCards .you (.const 2)))
              (.player (.drawCards .you (.const 1)))
          }
        },
        {
          word := .when
          pattern := .becomesTarget (.object (.sameAs .this)) .any .spell
          effect := {
            body := .moveZone .this (.library .owner .shuffledIn false) .shuffleIntoLibrary {}
          }
        }
      ]
    }
  | .stabWound => {
      name := "Stab Wound"
      manaCost := ManaCost.ofGenericAndColors 2 [.black]
      types := #[.enchantment]
      subtypes := #[.aura]
      staticAbilities := #[
        .continuous none ObjectFilter.enchantedCreature (.modifyPT (.const (-2)) (.const (-2)))
      ]
      triggeredAbilities := #[{
        word := .at
        pattern := TriggerPattern.stepEnchantedControllerUpkeep
        effect := {
          body := .life (.lose (.controllerOf .attachedHost) (.const 2))
        }
      }]
    }
  | .foodFight => {
      name := "Food Fight"
      manaCost := ManaCost.ofGenericAndColors 1 [.red]
      types := #[.enchantment]
      staticAbilities := #[
        .continuous none
          { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
          (.grantActivated #[{
            cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .sacrifice (.exact 1) .self]
            effect := {
              targets := TargetSpec.anyTarget
              body := .damage (.deal .this (.targetSlot 0)
                (.binary .add (.const 1)
                  (.aggregate .count .one
                    (.inZones .battlefield
                      (.all #[.controlledBy .you, .named (.literal "Food Fight")])))))
            }
          }])
      ]
    }
  | .chitterspitter => {
      name := "Chitterspitter"
      manaCost := ManaCost.ofGenericAndColors 2 [.green]
      types := #[.artifact]
      activatedAbilities := #[{
        cost := CostSpec.ofItems #[.mana (ManaCost.ofGenericAndColors 0 [.green]), .tapSelf]
        effect := {
          body := .create (.tokens .you (.const 1)
            (TokenSpec.creature #[.squirrel] 1 1 (ColorSet.singleton .green)))
        }
      }]
      triggeredAbilities := #[{
        word := .at
        pattern := TriggerPattern.stepYourUpkeep
        effect := {
          body := .optional .you
            (some (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.isToken true)))))
            (.permanent (.modifyCounters (.put .acorn (.const 1)) .this))
            .noop
        }
      }]
      staticAbilities := #[
        .continuous none
          { zones := .battlefield, pred := .all #[.hasSubtype (.literal .squirrel), .controlledBy .you] }
          (.modifyPT (.counterCount (some .acorn) .this) (.counterCount (some .acorn) .this))
      ]
    }

end NamedConjuredCard

namespace ConjureSpec

/-- Resolve a `ConjureSpec` (with repeat count `count`) into the array of conjured `CardDef`s. -/
def toCardDefs (spec : ConjureSpec) (count : Nat := 1) : Array CardDef :=
  match spec with
  | .namedCard c => Array.replicate count c.toCardDef
  | .powerNine =>
    Id.run do
      let mut acc : Array CardDef := #[]
      for _ in [:count] do
        for c in NamedConjuredCard.powerNine do
          acc := acc.push c.toCardDef
      return acc

end ConjureSpec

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
deriving BEq, Inhabited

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
deriving BEq, Inhabited

private def manaSpentPredStaticInterest : ManaSpentPred → StaticManaSpentInterest
  | .fromTreasure => { fromTreasure := true }
  | .fromSource => { fromSource := true }
  | .ofColor c => { colors := #[c] }
  | .amount _ _ => { anyAmount := true }
  | .colorCount _ _ => { anyColorCount := true }
  | .withRider r => { riders := #[r] }
  | .byAnotherPlayer => {}

private def manaSpentFold : AstFold StaticManaSpentInterest := {
  expr := {
    onValueExpr := fun v acc =>
      match v with
      | .manaSpent _ distinctColors =>
        acc.merge (if distinctColors then { anyColorCount := true } else { anyAmount := true })
      | _ => acc
    onManaSpentPred := fun mp acc => acc.merge (manaSpentPredStaticInterest mp)
  }
  onKeyword := fun kw acc =>
    match kw with
    | .simple .sunburst => acc.merge { anyColorCount := true }
    | _ => acc
  skipTriggered := TriggeredAbility.isManaSpentCastScry
}

def KeywordAbility.manaSpentInterest (kw : KeywordAbility) : StaticManaSpentInterest :=
  manaSpentFold.foldKeywordAbility {} kw

def CostSpec.manaSpentInterest (cs : CostSpec) : StaticManaSpentInterest :=
  manaSpentFold.foldCostSpec {} cs

def Effect.manaSpentInterest (eff : Effect) : StaticManaSpentInterest :=
  manaSpentFold.foldEffect {} eff

def Instruction.manaSpentInterest (instr : Instruction) : StaticManaSpentInterest :=
  manaSpentFold.foldInstruction {} instr

def ActivatedAbility.manaSpentInterest (ab : ActivatedAbility) : StaticManaSpentInterest :=
  manaSpentFold.foldActivatedAbility {} ab

def TriggeredAbility.manaSpentInterest (ab : TriggeredAbility) : StaticManaSpentInterest :=
  manaSpentFold.foldTriggeredAbility {} ab

def StaticAbility.manaSpentInterest (sa : StaticAbility) : StaticManaSpentInterest :=
  manaSpentFold.foldStaticAbility {} sa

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
