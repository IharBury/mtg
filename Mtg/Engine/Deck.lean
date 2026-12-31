import Mtg.Engine.Card.CardDef

/-!
# Deck construction (CR 100.2)

Constructed decks have a minimum size of 60. A constructed deck may contain
any number of basic land cards and no more than four of any other English
name.
-/

namespace Mtg.Engine

/-- How a deck is validated before a game begins. -/
inductive Format where
  /-- CR 100.2a: minimum 60, four-of except basic lands. -/
  | constructed
  /-- CR 100.2b: minimum 40, duplicates unrestricted. -/
  | limited
deriving DecidableEq, Repr, Inhabited, BEq

namespace Format

def minDeckSize : Format → Nat
  | .constructed => 60
  | .limited => 40

def englishName : Format → String
  | .constructed => "constructed"
  | .limited => "limited"

instance : ToString Format where
  toString := englishName

end Format

inductive DeckError where
  | tooSmall (got required : Nat)
  | tooManyCopies (cardName : String) (got : Nat)
deriving Repr

namespace DeckError

def message : DeckError → String
  | .tooSmall got required =>
    s!"Deck has {got} cards; minimum is {required}"
  | .tooManyCopies cardName got =>
    s!"Deck has {got} copies of {cardName}; constructed maximum is 4"

instance : ToString DeckError where
  toString := message

end DeckError

/-- Increment the copy count of `name` in an association list, appending
`(name, 1)` when `name` is not yet present. -/
def incName (acc : List (String × Nat)) (name : String) : List (String × Nat) :=
  match acc with
  | [] => [(name, 1)]
  | (k, n) :: rest =>
    if k == name then (k, n + 1) :: rest
    else (k, n) :: incName rest name

/-- Count copies of each English name. -/
def countNames (cards : Array CardDef) : List (String × Nat) :=
  cards.foldl (fun acc c => incName acc c.name) []

/-- Maximum copies of `c` permitted in a constructed deck, or `none` when
unlimited (basic lands and cards with an unlimited deck-limit override; CR 100.2a). -/
def cardDeckCopyLimit? (c : CardDef) : Option Nat :=
  if isBasicLandCard c then none
  else
    match c.deckLimitOverride with
    | some .unlimited => none
    | some (.maxCopies k) => some k
    | none => some 4

/-- Validate constructed copy-count entries against `cards` (CR 100.2a). -/
def checkConstructedCounts (cards : Array CardDef) :
    List (String × Nat) → Except DeckError Unit
  | [] => .ok ()
  | (name, n) :: rest =>
    let limit? : Option Nat :=
      match cards.find? (fun c => c.name == name) with
      | some c => cardDeckCopyLimit? c
      | none => some 4
    match limit? with
    | some maxAllowed =>
      if n > maxAllowed then .error (.tooManyCopies name n)
      else checkConstructedCounts cards rest
    | none => checkConstructedCounts cards rest

/-- Declarative validity specification for a deck in format `fmt` (CR 100.2). -/
def DeckValid (fmt : Format) (cards : Array CardDef) : Prop :=
  fmt.minDeckSize ≤ cards.size ∧
  (fmt = .constructed →
    ∀ (name : String) (c : CardDef) (maxAllowed : Nat),
      cards.find? (fun card => card.name == name) = some c →
      cardDeckCopyLimit? c = some maxAllowed →
      cards.toList.countP (fun card => card.name == name) ≤ maxAllowed)

/-- Validate a deck against format construction rules (CR 100.2). Basic
lands and cards saying a deck can have any number of them are not limited to
four (ruling 769). -/
def validateDeck (fmt : Format) (cards : Array CardDef) : Except DeckError Unit := do
  let need := fmt.minDeckSize
  if cards.size < need then
    throw (.tooSmall cards.size need)
  if fmt == .constructed then
    checkConstructedCounts cards (countNames cards)
  return ()

def isLegalDeck (fmt : Format) (cards : Array CardDef) : Bool :=
  match validateDeck fmt cards with
  | .ok _ => true
  | .error _ => false

/-! ### Commander deck construction & Rulebreaker exceptions (CR 903 / MBC) -/

def colorSetSubset (sub sup : ColorSet) : Bool :=
  Color.all.all fun c => !sub.contains c || sup.contains c

def manaTypeColors (t : ManaType) : ColorSet :=
  match t with
  | .colored c => ColorSet.singleton c
  | .colorless => ColorSet.empty

def costSpecColors (cs : CostSpec) : ColorSet :=
  cs.items.attach.foldl (fun acc ⟨item, hitem⟩ =>
    match item with
    | .mana mc => acc.union mc.colors
    | .or branches =>
      branches.attach.foldl (fun a ⟨b, hb⟩ =>
        have h1 : sizeOf b < sizeOf branches := Array.sizeOf_lt_of_mem hb
        have h2 : sizeOf (CostItem.or branches) < sizeOf cs.items := Array.sizeOf_lt_of_mem hitem
        have h3 : sizeOf cs.items < sizeOf cs := by cases cs; simp; omega
        a.union (costSpecColors b)) acc
    | _ => acc) ColorSet.empty
termination_by sizeOf cs
decreasing_by
  simp only [CostItem.or.sizeOf_spec] at h2
  omega

def manaSpecColors : ManaSpec → ColorSet
  | .sequence items =>
    items.foldl (fun acc (t, _) => acc.union (manaTypeColors t)) ColorSet.empty
  | .oneOf (.explicit ts) _ | .combination (.explicit ts) _ | .colorAmong (.explicit ts) _ =>
    ts.foldl (fun acc t => acc.union (manaTypeColors t)) ColorSet.empty
  | _ => ColorSet.empty

def keywordColors : KeywordAbility → ColorSet
  | .ward c | .equip _ c | .cycling _ c | .kicker c _ | .flashback c | .harmonize c
  | .morph c | .megamorph c | .disguise c | .impending _ c | .sneak c | .beamMeUp c | .squad c
  | .multikicker c | .suspend _ c | .replicate c | .evoke c | .escape c
  | .foretell c | .plot c | .bestow c | .overload c | .cleave c | .entwine c | .escalate c | .buyback c
  | .unearth c | .encore c | .eternalize c | .embalm c | .mayhem c | .miracle c | .webSlinging c
  | .echo c | .transmute c | .scavenge c | .offspring c | .madness c | .emerge c _ | .disturb c | .moreThanMeetsTheEye c | .splice _ c
  | .freerunning c | .surge c | .prowl c | .reconfigure c | .recover c | .fortify c | .auraSwap c
  | .mutate c | .craft _ _ c _ => costSpecColors c
  | .prototype mc _ _ => mc.colors
  | _ => ColorSet.empty

def instructionManaColors : AstFold ColorSet := {
  onKeyword := fun kw acc => acc.union (keywordColors kw)
  onInstruction := fun instr acc =>
    match instr with
    | .player (.addMana _ mp) => acc.union (manaSpecColors mp.spec)
    | .player (.parley c _ _ false) => acc.union (ColorSet.singleton c)
    | .unlessPays _ cs _ => acc.union (costSpecColors cs)
    | .optional _ (some opt) _ _ => acc.union (costSpecColors opt)
    | _ => acc
}

def faceFullColorIdentity (c : CardDef) : ColorSet :=
  let s0 := c.faceColorIdentity
  let s1 := c.keywords.foldl (fun acc kw => acc.union (keywordColors kw)) s0
  let s2 := c.additionalCosts.foldl (fun acc ac => acc.union (costSpecColors ac.cost)) s1
  let s4 := c.activatedAbilities.foldl (fun acc ab =>
    let a1 := acc.union (costSpecColors ab.cost)
    instructionManaColors.foldEffect a1 ab.effect) s2
  let s5 := c.triggeredAbilities.foldl (fun acc ab =>
    instructionManaColors.foldEffect acc ab.effect) s4
  let s6 := c.staticAbilities.foldl (fun acc ab =>
    instructionManaColors.foldStaticAbility acc ab) s5
  let s7 := match c.spellEffect with
    | some eff => instructionManaColors.foldEffect s6 eff
    | none => s6
  let s8 := match c.adventure with
    | some adv =>
      let a0 := s7.union adv.manaCost.colors
      match adv.spellEffect with
      | some eff => instructionManaColors.foldEffect a0 eff
      | none => a0
    | none => s7
  let s9 := match c.prepareFace with
    | some pf =>
      let a0 := s8.union pf.manaCost.colors
      match pf.spellEffect with
      | some eff => instructionManaColors.foldEffect a0 eff
      | none => a0
    | none => s8
  let s10 := match c.splitFace with
    | some sf =>
      let a0 := s9.union sf.manaCost.colors
      match sf.spellEffect with
      | some eff => instructionManaColors.foldEffect a0 eff
      | none => a0
    | none => s9
  match c.omenFace with
  | some of =>
    let a0 := s10.union of.manaCost.colors
    match of.spellEffect with
    | some eff => instructionManaColors.foldEffect a0 eff
    | none => a0
  | none => s10

/-- Full CR 903.4 color identity of `c`, including mana cost, color indicator,
basic land subtypes, and colored mana symbols in rules text and alternate faces. -/
def cardFullColorIdentity (c : CardDef) : ColorSet :=
  match c.otherFace with
  | none => faceFullColorIdentity c
  | some back => (faceFullColorIdentity c).union (faceFullColorIdentity back)

/-- True when `c` is a creature card outside the battlefield (CR 903.3 / 113.6a),
including cards like *Grist, the Hunger Tide* whose static ability makes them a
creature in every zone other than the battlefield and outside the game. -/
def isCreatureOutsideBattlefield (c : CardDef) : Bool :=
  c.isCreature ||
    c.staticAbilities.any fun
      | .continuous (some (.not (.exists (.inZones z (.sameAs .this))))) sc mod =>
        z == .battlefield && sc.pred == .sameAs .this &&
          (sc.zones.zones.contains .outside || sc.zones.zones.contains .command) &&
          mod.flatten.any (fun | .modifyTypes tm => tm.types.contains .creature | _ => false)
      | _ => false

/-- True when `c` can be designated as a commander (CR 903.3): a legendary
creature (including off-battlefield creatures like *Grist, the Hunger Tide*)
or a card whose text says it can be your commander. -/
def isEligibleCommander (c : CardDef) : Bool :=
  (c.hasSupertype .legendary && isCreatureOutsideBattlefield c) || c.canBeCommander

/-- Labels on `Partner—[label]` keywords carried by `c` (CR 702.124i). -/
def CardDef.partnerLabels (c : CardDef) : Array String :=
  c.keywords.filterMap fun
    | .partnerLabel lbl => some lbl
    | _ => none

/-- Partner names on `Partner with [name]` keywords carried by `c` (CR 702.124j). -/
def CardDef.partnerWithNames (c : CardDef) : Array String :=
  c.keywords.filterMap fun
    | .partnerWith nm => some nm
    | _ => none

/-- CR 702.124m: True when `c` is "the Doctor" — a legendary Time Lord Doctor creature card
with no other creature types (and no changeling / all-creature-types CDA). -/
def isTheDoctorCard (c : CardDef) : Bool :=
  let hasAllCreatureTypes :=
    c.hasSimpleKeyword .changeling ||
      c.staticAbilities.any fun
        | .characteristicDefining .allCreatureTypes => true
        | _ => false
  let creatureSubtypes := c.subtypes.filter (·.kind == .creature)
  c.hasSupertype .legendary && isCreatureOutsideBattlefield c && !hasAllCreatureTypes &&
    creatureSubtypes.size == 2 &&
    creatureSubtypes.contains .timeLord && creatureSubtypes.contains .doctor

/-- CR 702.124f / 702.124h / 702.124i / 702.124j / 702.124m: Two commanders can legally partner
if both have bare `Partner` (702.124h), both have `Partner—[label]` with the same
label (702.124i), each has `Partner with [the other's name]` (702.124j), or one has
`Doctor's companion` and the other is the Doctor (702.124m). Different partner abilities
cannot be combined (702.124f). -/
def canPartnerCommanders (c1 c2 : CardDef) : Bool :=
  (c1.hasSimpleKeyword (.mechanic .partner) && c2.hasSimpleKeyword (.mechanic .partner)) ||
  (c1.partnerLabels.any fun l => c2.partnerLabels.contains l) ||
  (c1.partnerWithNames.contains c2.name && c2.partnerWithNames.contains c1.name) ||
  (c1.hasSimpleKeyword (.mechanic .doctorsCompanion) && isTheDoctorCard c2) ||
  (c2.hasSimpleKeyword (.mechanic .doctorsCompanion) && isTheDoctorCard c1)

/-- Pure printed-card evaluation of a pre-game `RulebreakerSpec` predicate.
Per CR 202.3e, `{X}` in a card's mana cost is 0 in a deck. -/
def cardMatchesDeckPred (c : CardDef) : ObjectPred → Bool
  | .all ps => ps.attach.all fun ⟨p, _⟩ => cardMatchesDeckPred c p
  | .any ps => ps.attach.any fun ⟨p, _⟩ => cardMatchesDeckPred c p
  | .not inner => !cardMatchesDeckPred c inner
  | .hasType t => c.types.contains t
  | .hasSupertype s => c.supertypes.contains s
  | .hasSubtype (.literal s) => c.subtypes.contains s
  | .stat .manaValue op (.const n) => op.eval (Int.ofNat c.manaValue) n
  | .isKind .permanentCard => c.isPermanentCard
  | .isKind .card => true
  | _ => false

inductive CommanderDeckError where
  | noCommander
  | invalidCommander (cardName : String)
  | invalidPartnerCommanders (count : Nat)
  | wrongDeckSize (got required : Nat) (allowLarger : Bool := false)
  | duplicateCard (cardName : String) (got : Nat)
  | invalidColorIdentity (cardName : String)
  | invalidExtraColorChoice (color : Color)
deriving DecidableEq, Repr, BEq

namespace CommanderDeckError

def message : CommanderDeckError → String
  | .noCommander => "Commander deck must have at least one commander"
  | .invalidCommander name => s!"{name} cannot be your commander (CR 903.3)"
  | .invalidPartnerCommanders n =>
    if n > 2 then
      s!"Commander deck has {n} commanders; maximum is 2 with partner (CR 702.124)"
    else
      "Commander deck can have two commanders only if both have compatible partner abilities (CR 702.124)"
  | .wrongDeckSize got req false =>
    s!"Commander deck has {got} cards (including commanders); must be exactly {req} (CR 903.5a)"
  | .wrongDeckSize got req true =>
    s!"Commander deck has {got} cards (including commanders); minimum is {req}"
  | .duplicateCard name got =>
    s!"Commander deck has {got} copies of {name}; singleton maximum is 1 (CR 903.5b)"
  | .invalidColorIdentity name =>
    s!"{name} is outside the commander's color identity (CR 903.5c)"
  | .invalidExtraColorChoice col =>
    s!"Chosen extra color {col.englishName} is already in the commander's color identity"

instance : ToString CommanderDeckError where
  toString := message

end CommanderDeckError

/-- Maximum copies of `c` permitted in a Commander deck, or `none` when unlimited
(basic lands and cards with an unlimited deck-limit override; CR 903.5b). -/
def commanderDeckCopyLimit? (c : CardDef) : Option Nat :=
  if isBasicLandCard c then none
  else
    match c.deckLimitOverride with
    | some .unlimited => none
    | some (.maxCopies k) => some k
    | none => some 1

/-- Validate that every designated commander satisfies `isEligibleCommander` (CR 903.3). -/
def checkEligibleCommanders : List CardDef → Except CommanderDeckError Unit
  | [] => .ok ()
  | cmd :: rest =>
    if !isEligibleCommander cmd then .error (.invalidCommander cmd.name)
    else checkEligibleCommanders rest

/-- Validate Commander singleton copy-count entries against `allCards` (CR 903.5b). -/
def checkCommanderCounts (allCards : Array CardDef) :
    List (String × Nat) → Except CommanderDeckError Unit
  | [] => .ok ()
  | (name, cnt) :: rest =>
    let maxAllowed? : Option Nat :=
      match allCards.find? (fun c => c.name == name) with
      | some c => commanderDeckCopyLimit? c
      | none => some 1
    match maxAllowed? with
    | some maxAllowed =>
      if cnt > maxAllowed then .error (.duplicateCard name cnt)
      else checkCommanderCounts allCards rest
    | none => checkCommanderCounts allCards rest

/-- Combined CR 903.4 color identity of all designated commanders (including a pre-game
chosen color for commanders with `RulebreakerSpec.chooseCommanderColor` such as Clara Oswald
when `extraColor?` is supplied). -/
def commanderColorIdentity (commanders : Array CardDef)
    (extraColor? : Option Color := none) : ColorSet :=
  let base := commanders.foldl (fun acc c => acc.union (cardFullColorIdentity c)) ColorSet.empty
  let hasChooseColor :=
    (commanders.filterMap CardDef.rulebreaker?).any fun
      | .chooseCommanderColor => true
      | _ => false
  match hasChooseColor, extraColor? with
  | true, some c => base.insert c
  | _, _ => base

/-- True when a `RulebreakerSpec.anyColorIdentity` on a commander exempts `card`
from the commander color identity restriction. -/
def cardAllowedByAnyColorRulebreaker (rbs : Array RulebreakerSpec) (card : CardDef) : Bool :=
  rbs.any fun
    | .anyColorIdentity pred _ => cardMatchesDeckPred card pred
    | _ => false

/-- True when `card` passes color identity without needing an `extraColorFor` allowance. -/
def cardDirectlyAllowedInCommanderCI (cmdCI : ColorSet) (anyBasicLandsAllowed : Bool)
    (rbs : Array RulebreakerSpec) (card : CardDef) : Bool :=
  colorSetSubset (cardFullColorIdentity card) cmdCI ||
    (anyBasicLandsAllowed && isBasicLandCard card) ||
    cardAllowedByAnyColorRulebreaker rbs card

/-- Collect main-deck cards requiring an `extraColorFor` color-identity allowance,
rejecting any card outside `cmdCI` with no applicable Rulebreaker exception. -/
def collectExtraColorCandidates (cmdCI : ColorSet) (anyBasicLandsAllowed : Bool)
    (rbs : Array RulebreakerSpec) (extraColorSpecs : Array ObjectPred) :
    List CardDef → Array CardDef → Except CommanderDeckError (Array CardDef)
  | [], acc => .ok acc
  | card :: rest, acc =>
    if cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card then
      collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs rest acc
    else if extraColorSpecs.any (cardMatchesDeckPred card) then
      collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs rest (acc.push card)
    else
      .error (.invalidColorIdentity card.name)

/-- Validate that every `extraColorFor` candidate fits inside `expanded`. -/
def checkExpandedColorIdentity (expanded : ColorSet) :
    List CardDef → Except CommanderDeckError Unit
  | [] => .ok ()
  | card :: rest =>
    if !colorSetSubset (cardFullColorIdentity card) expanded then
      .error (.invalidColorIdentity card.name)
    else checkExpandedColorIdentity expanded rest

/-- Declarative validity specification for a Commander deck (`commanders` +
main-deck `cards`) under CR 903.5, CR 702.124 (Partner), and any commander
`RulebreakerSpec`s. -/
def CommanderDeckValid (commanders cards : Array CardDef)
    (extraColor? : Option Color := none) : Prop :=
  let rbs : Array RulebreakerSpec := commanders.filterMap CardDef.rulebreaker?
  let hasNoMaxSize : Bool := rbs.any fun | .noMaxDeckSize => true | _ => false
  let totalSize : Nat := commanders.size + cards.size
  let allCards : Array CardDef := commanders ++ cards
  let cmdCI : ColorSet := commanderColorIdentity commanders extraColor?
  let hasChooseColor : Bool :=
    rbs.any fun
      | .chooseCommanderColor => true
      | _ => false
  let anyBasicLandsAllowed : Bool :=
    rbs.any fun
      | .anyColorIdentity _ true | .extraColorFor _ true => true
      | _ => false
  let extraColorSpecs : Array ObjectPred :=
    rbs.filterMap fun
      | .extraColorFor pred _ => some pred
      | .chooseCommanderColor => some .anyObject
      | _ => none
  let extraCandidates : List CardDef :=
    cards.toList.filter fun card =>
      !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card
  0 < commanders.size ∧
  commanders.size ≤ 2 ∧
  (∀ c1 c2, commanders.toList = [c1, c2] → canPartnerCommanders c1 c2 = true) ∧
  (∀ cmd ∈ commanders.toList, isEligibleCommander cmd = true) ∧
  (if hasNoMaxSize then 100 ≤ totalSize else totalSize = 100) ∧
  (∀ (name : String) (c : CardDef) (maxAllowed : Nat),
    allCards.find? (fun card => card.name == name) = some c →
    commanderDeckCopyLimit? c = some maxAllowed →
    allCards.toList.countP (fun card => card.name == name) ≤ maxAllowed) ∧
  (∀ ec, extraColor? = some ec → !extraColorSpecs.isEmpty → hasChooseColor = false → cmdCI.contains ec = false) ∧
  (∀ card ∈ extraCandidates, extraColorSpecs.any (cardMatchesDeckPred card) = true) ∧
  (extraCandidates ≠ [] →
    match extraColor? with
    | some ec =>
      ∀ card ∈ extraCandidates,
        colorSetSubset (cardFullColorIdentity card) (cmdCI.insert ec) = true
    | none =>
      ∃ col : Color, (hasChooseColor = true ∨ cmdCI.contains col = false) ∧
        ∀ card ∈ extraCandidates,
          colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col) = true)

/-- Validate a Commander deck (`commanders` + main-deck `cards`) under CR 903.5,
CR 702.124 (Partner), and any `RulebreakerSpec` carried by the designated `commanders`.
Rulebreaker abilities on cards in `cards` (not designated as commanders) do NOT apply. -/
def validateCommanderDeck (commanders : Array CardDef) (cards : Array CardDef)
    (extraColor? : Option Color := none) : Except CommanderDeckError Unit := do
  if commanders.isEmpty then
    throw .noCommander
  if commanders.size > 2 then
    throw (.invalidPartnerCommanders commanders.size)
  if h2 : commanders.size = 2 then
    if !canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega)) then
      throw (.invalidPartnerCommanders 2)
  checkEligibleCommanders commanders.toList
  let rbs : Array RulebreakerSpec := commanders.filterMap CardDef.rulebreaker?
  let hasNoMaxSize := rbs.any fun | .noMaxDeckSize => true | _ => false
  let totalSize := commanders.size + cards.size
  if hasNoMaxSize then
    if totalSize < 100 then
      throw (.wrongDeckSize totalSize 100 true)
  else
    if totalSize != 100 then
      throw (.wrongDeckSize totalSize 100 false)
  -- CR 903.5b: Singleton across commanders + main deck (except basic lands & deck-limit overrides).
  let allCards := commanders ++ cards
  checkCommanderCounts allCards (countNames allCards)
  -- CR 903.5c–d + Rulebreaker color-identity exceptions.
  let cmdCI : ColorSet := commanderColorIdentity commanders extraColor?
  let hasChooseColor : Bool :=
    rbs.any fun
      | .chooseCommanderColor => true
      | _ => false
  let anyBasicLandsAllowed : Bool :=
    rbs.any fun
      | .anyColorIdentity _ true | .extraColorFor _ true => true
      | _ => false
  let extraColorSpecs : Array ObjectPred :=
    rbs.filterMap fun
      | .extraColorFor pred _ => some pred
      | .chooseCommanderColor => some .anyObject
      | _ => none
  -- Validate explicit extraColor? if supplied for an `extraColorFor` rulebreaker.
  if let some ec := extraColor? then
    if !extraColorSpecs.isEmpty && !hasChooseColor && cmdCI.contains ec then
      throw (.invalidExtraColorChoice ec)
  -- Collect cards that need an `extraColorFor` allowance beyond `cmdCI`.
  let extraCandidates ←
    collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[]
  if h : 0 < extraCandidates.size then
    match extraColor? with
    | some ec =>
      checkExpandedColorIdentity (cmdCI.insert ec) extraCandidates.toList
    | none =>
      let validColors := Color.all.filter fun col =>
        (hasChooseColor || !cmdCI.contains col) &&
          let expanded := cmdCI.insert col
          extraCandidates.all fun card => colorSetSubset (cardFullColorIdentity card) expanded
      if validColors.isEmpty then
        throw (.invalidColorIdentity (extraCandidates[0]'h).name)
  return ()

def isLegalCommanderDeck (commanders : Array CardDef) (cards : Array CardDef)
    (extraColor? : Option Color := none) : Bool :=
  (validateCommanderDeck commanders cards extraColor?).isOk

/-! ### Companion deck validation (CR 702.139a) -/

/-- The `CompanionRequirement` carried by `c`, if `c` has a companion ability (CR 702.139a). -/
def CardDef.companionRequirement? (c : CardDef) : Option CompanionRequirement :=
  c.keywords.findSome? fun
    | .companion req => some req
    | _ => none

/-- Effective starting-deck mana value of `c` (CR 702.139a / 709.4b / 202.3e):
front face only for DFCs/adventures, sum of both halves for split cards, X = 0. -/
private def companionCardManaValue (c : CardDef) : Nat :=
  match c.splitFace with
  | some sf => c.manaCost.manaValue + sf.manaCost.manaValue
  | none => c.manaCost.manaValue

/-- Whether permanent card `c` has an activated ability in the starting deck
(CR 702.139a / 305.6 / 602.1; Zirda rulings 14756 & 14823): includes printed
activated abilities, keyword-expanded activated abilities (Cycling, Equip, Crew,
etc.), and intrinsic basic-land-type mana abilities (`Plains`, `Island`, `Swamp`,
`Mountain`, `Forest`). Checks only the front face for DFCs/adventures. -/
private def cardHasDeckActivatedAbility (c : CardDef) : Bool :=
  !c.allActivatedAbilities.isEmpty ||
    (c.isLand && c.subtypes.any fun s => s.basicLandManaColor?.isSome)

/-- Check whether single card `c` satisfies per-card companion requirement `req`
in a starting deck (CR 702.139a). Checks only front face for DFCs and adventures;
for split cards, combines both halves' mana symbols/values (CR 709.4b). -/
def cardSatisfiesCompanion (req : CompanionRequirement) (c : CardDef) : Bool :=
  let mc : ManaCost :=
    match c.splitFace with
    | some sf => { symbols := c.manaCost.symbols ++ sf.manaCost.symbols }
    | none => c.manaCost
  match req with
  | .noDuplicateManaSymbols => req.cardSatisfies mc
  | .mvAtLeastOrLand minMv => c.isLand || companionCardManaValue c ≥ minMv
  | .minExtraDeckCards _ | .pauperExpansionSymbols => true
  | .evenManaValues => companionCardManaValue c % 2 == 0
  | .oddManaValuesOrLand => c.isLand || companionCardManaValue c % 2 == 1
  | .creaturesAreSubtypes subtypes =>
    !c.isCreature || c.hasSimpleKeyword .changeling ||
      subtypes.any fun s => c.subtypes.contains s
  | .permanentMvAtMost maxMv => !c.isPermanentCard || companionCardManaValue c ≤ maxMv
  | .nonlandDistinctNames => true
  | .nonlandShareCardType => true
  | .permanentsHaveActivatedAbility => !c.isPermanentCard || cardHasDeckActivatedAbility c

/-- Nonland card types eligible for Umori's shared-card-type requirement (CR 205.2a). -/
private def umoriNonlandCardTypes : Array CardType :=
  #[.creature, .artifact, .enchantment, .instant, .sorcery, .planeswalker, .battle, .kindred]

/-- Validate that `comp` has a companion ability and `startingDeck`
(including commanders in Commander, excluding sideboard) satisfies both per-card
and deck-wide companion constraints (CR 702.139a). -/
def validateCompanion (comp : CardDef) (startingDeck : Array CardDef) : Except String Unit := do
  let some req := comp.companionRequirement?
    | throw s!"{comp.name} does not have a companion ability (CR 702.139a)"
  for c in startingDeck do
    if !cardSatisfiesCompanion req c then
      throw s!"{c.name} violates {comp.name}'s companion requirement: {req.oracleText} (CR 702.139a)"
  match req with
  | .nonlandDistinctNames =>
    let mut seen : Array String := #[]
    for c in startingDeck do
      if !c.isLand then
        if seen.contains c.name then
          throw s!"Duplicate nonland card {c.name} violates {comp.name}'s companion requirement: {req.oracleText} (CR 702.139a)"
        seen := seen.push c.name
  | .nonlandShareCardType =>
    let nonlands := startingDeck.filter (!·.isLand)
    if !nonlands.isEmpty &&
        !umoriNonlandCardTypes.any (fun ct => nonlands.all fun c => c.hasType ct) then
      throw s!"Nonland cards do not share a card type, violating {comp.name}'s companion requirement: {req.oracleText} (CR 702.139a)"
  | _ => pure ()
  return ()

end Mtg.Engine
