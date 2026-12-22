import Mtg.Engine.Card.CardDef

/-!
# Test-Only AST Smart Constructors

Smart constructors for `ManaPool`, `ManaSpendRestriction`, `CostSpec`,
`KeywordAbility`, `GrantedAbility`, `TargetDomain`, `TargetSpec`,
`Instruction`, `Effect`, `ActivationCostReduction`, `ActivatedAbility`,
`TriggerPattern`, `TriggeredAbility`, and `StaticAbility` used solely by the
test suites. Keeping them outside precompiled `Mtg.Engine.CardModel` trims
model C codegen without affecting production card parsing or rules execution.

This module intentionally contains no `#guard`s so downstream test modules can
import it cleanly.
-/

namespace Mtg.Engine

namespace ManaPool

def elfWhite (p : ManaPool) : Nat := p.getElf (.colored .white)
def elfGreen (p : ManaPool) : Nat := p.getElf (.colored .green)
def heroWhite (p : ManaPool) : Nat := p.getHero (.colored .white)
def villainBlack (p : ManaPool) : Nat := p.getVillain (.colored .black)
def creatureGreen (p : ManaPool) : Nat := p.getCreature (.colored .green)
/-- Blue mana that cannot be spent to cast a nonartifact spell (Hydraulic Helper). -/
def cantNonartifactBlue (p : ManaPool) : Nat := p.countRestricted (.colored .blue) .cantNonartifact

end ManaPool

namespace ManaSpendRestriction

/-- Spend only to cast spells of `subtype` (CR 106.6). -/
def subtypeSpell (subtype : CardSubtype) : ManaSpendRestriction :=
  .onlyForSpells (.hasSubtype subtype)

/-- Spend only to cast `<subtype>`, Equipment, and Saga spells (CR 106.6). -/
def subtypeEquipmentSagaSpell (subtype : CardSubtype) : ManaSpendRestriction :=
  .onlyForSpells (.or (.hasSubtype subtype) (.or (.hasSubtype .equipment) (.hasSubtype .saga)))

/-- Spend only to cast noncreature spells (CR 106.6). -/
def noncreatureSpell : ManaSpendRestriction :=
  .onlyForSpells (.not (.hasType .creature))

/-- Spend only to cast a legendary spell, which then can't be countered (CR 106.6 / 106.12). -/
def legendarySpell : ManaSpendRestriction :=
  .onlyForSpells (.hasSupertype .legendary) #[.cantBeCountered]

/-- Spend only to cast Dwarf, Equipment, and Saga spells (CR 106.6). -/
def dwarfEquipmentSagaSpell : ManaSpendRestriction :=
  subtypeEquipmentSagaSpell .dwarf

/-- Spend only to cast Equipment spells or activate equip abilities (CR 106.6). -/
def equipmentOrEquip : ManaSpendRestriction :=
  .onlyForSpellsOrAbilities (.hasSubtype .equipment) .equip

/-- Spend only to cast artifact spells (CR 106.6). -/
def artifactSpell : ManaSpendRestriction :=
  .onlyForSpells (.hasType .artifact)

/-- Spend only to cast Dragon spells (CR 106.6). -/
def dragonSpell : ManaSpendRestriction :=
  subtypeSpell .dragon

end ManaSpendRestriction

namespace CostSpec

/-- Replace all `.mana` items in `c` with `m` (omitting if `m` is empty). -/
def withMana (c : CostSpec) (m : ManaCost) : CostSpec :=
  let nonMana := c.items.filter fun | .mana _ => false | _ => true
  let items := if m.symbols.isEmpty then nonMana else #[CostItem.mana m] ++ nonMana
  { c with items }

def discardEnchantmentInstantOrSorcery : CostSpec :=
  ofItem (.discard (.exact 1) (.matching (.any #[.hasType .enchantment, .hasType .instant, .hasType .sorcery])))

def sacrificeCreatureOrPlaneswalker : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.any #[.hasType .creature, .hasType .planeswalker])))

def sacrificePermanents (n : Nat) : CostSpec :=
  ofItem (.sacrifice (.exact n) (.filter .anyObject))

def discardCardOrPayGeneric (n : Nat) : CostSpec :=
  ofItem (.or #[discardCard, ofGeneric n])

def sacrificeArtifactOrCreatureOrPayGeneric (n : Nat) : CostSpec :=
  ofItem (.or #[sacrificeArtifactOrCreature, ofGeneric n])

def sacrificeCreatureOrPlaneswalkerOrPayGeneric (n : Nat) : CostSpec :=
  ofItem (.or #[sacrificeCreatureOrPlaneswalker, ofGeneric n])

def beholdOrPayGeneric (sub : CardSubtype) (n : Nat) : CostSpec :=
  ofItem (.or #[ofItem (.behold sub), ofGeneric n])

def getPoisonCounters (n : Nat) : CostSpec :=
  ofItem (.putCounters (.const n) .poison .payer)

end CostSpec

namespace KeywordAbility

/-- Landwalk for any land subtype (e.g. `.swamp` → swampwalk, CR 702.14). -/
def subtypeLandwalk (sub : CardSubtype) : KeywordAbility :=
  .landwalk (.hasSubtype (.literal sub))

end KeywordAbility

namespace GrantedAbility

/-- `"Whenever this token attacks, scry n."` -/
def onAttackScry (n : Nat) : GrantedAbility :=
  .triggered {
    word := .whenever
    pattern := .thisAttacks
    effect := {
      body := .player (.scry .you (.const (Int.ofNat n)))
    }
  }

end GrantedAbility

namespace TargetDomain

def anotherCreatureYouControl : TargetDomain :=
  .object .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])

def oppTappedCreature : TargetDomain :=
  .object .battlefield (.all #[.tapped true, .hasType .creature, .controlledBy .opponent])

def artifactOrCreatureYouControl : TargetDomain :=
  .object .battlefield (.all #[.any #[.hasType .artifact, .hasType .creature], .controlledBy .you])

def oppNonland : TargetDomain :=
  .object .battlefield (.all #[.not (.hasType .land), .controlledBy .opponent])

def attackingCreatureWithoutFlying : TargetDomain :=
  .object .battlefield (.all #[.combatRole .attacking, .hasType .creature, .not (.hasKeyword (.simple .flying))])

def creatureYouControlAnySubtype (ss : Array CardSubtype) : TargetDomain :=
  if ss.isEmpty then creatureYouControl
  else
    let subPred := ObjectPred.orAny (ss.map fun s => .hasSubtype (.literal s))
    if ss.all CardSubtype.isCreatureType then
      .object .battlefield (.all #[subPred, .hasType .creature, .controlledBy .you])
    else
      .object .battlefield (.all #[subPred, .controlledBy .you])

def creatureSpell : TargetDomain :=
  .object .stack (.all #[.hasType .creature, .isKind .spell])

def creatureSpellPTAtMost (n : Nat) : TargetDomain :=
  .object .stack (.all #[
    .hasType .creature,
    .isKind .spell,
    .any #[.stat .power .le (.const n), .stat .toughness .le (.const n)]
  ])

def defendingPlayerCreature : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer])

def creaturePowerAtLeast (n : Int) : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .stat .power .ge (.const n)])

def creaturePowerAtMost (n : Int) : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .stat .power .le (.const n)])

def creatureYouControlPowerAtMost (n : Int) : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .controlledBy .you, .stat .power .le (.const n)])

def anotherCreatureYouControlPowerAtMost (n : Int) : TargetDomain :=
  .object .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you, .stat .power .le (.const n)])

def oppCreaturePowerAtMost (n : Int) : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent, .stat .power .le (.const n)])

def permanentYouControl : TargetDomain :=
  .object .battlefield (.controlledBy .you)

def oppPermanent : TargetDomain :=
  .object .battlefield (.controlledBy .opponent)

def legendaryCreatureYouControl : TargetDomain :=
  .object .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])

def oppArtifact : TargetDomain :=
  .object .battlefield (.all #[.hasType .artifact, .controlledBy .opponent])

def artifactYouControl : TargetDomain :=
  .object .battlefield (.all #[.hasType .artifact, .controlledBy .you])

def attackingCreature : TargetDomain :=
  .object .battlefield (.all #[.combatRole .attacking, .hasType .creature])

def attackingOrBlockingCreature : TargetDomain :=
  .object .battlefield (.all #[.any #[.combatRole .attacking, .combatRole .blocking], .hasType .creature])

def attackingAloneCreatureYouControl : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .controlledBy .you, .combatRole .attackingAlone])

def equipmentYouControl : TargetDomain :=
  .object .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you])

def creatureOrLandYouControl : TargetDomain :=
  .object .battlefield (.all #[.any #[.hasType .creature, .hasType .land], .controlledBy .you])

def creatureMvAtMost (n : Nat) : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .stat .manaValue .le (.const n)])

def creatureToughnessAtLeast (n : Int) : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .stat .toughness .ge (.const n)])

def enchantmentMvAtLeast (n : Nat) : TargetDomain :=
  .object .battlefield (.all #[.hasType .enchantment, .stat .manaValue .ge (.const n)])

def oppCreatureDealtDamageThisTurn : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent, .history (.dealtDamageThisTurn false Option.none)])

def nonlandNontoken : TargetDomain :=
  .object .battlefield (.all #[.not (.hasType .land), .isToken false])

def creatureOrPlaneswalker : TargetDomain :=
  .object .battlefield (.any #[.hasType .creature, .hasType .planeswalker])

def planeswalkerYouControl : TargetDomain :=
  .object .battlefield (.all #[.hasType .planeswalker, .controlledBy .you])

def oppCreatureOrPlaneswalker : TargetDomain :=
  .object .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .opponent])

def elfInYourGraveyard : TargetDomain :=
  .object .yourGraveyard (.all #[.hasSubtype (.literal .elf), .isKind .card])

def oppGraveyardCard : TargetDomain :=
  .object .opponentGraveyard .isCard

def creatureCardInYourGraveyard : TargetDomain :=
  .object .yourGraveyard (.all #[.hasType .creature, .isKind .card])

def creatureCardInYourGraveyardMvAtMost (n : Nat) : TargetDomain :=
  .object .yourGraveyard (.all #[.hasType .creature, .isKind .card, .stat .manaValue .le (.const n)])

def equipmentInstantOrSorceryInYourGraveyard : TargetDomain :=
  .object .yourGraveyard (.all #[
    .any #[.hasSubtype (.literal .equipment), .hasType .instant, .hasType .sorcery],
    .isKind .card
  ])

def artEnchCardInYourGraveyard : TargetDomain :=
  .object .yourGraveyard (.all #[.any #[.hasType .artifact, .hasType .enchantment], .isKind .card])

end TargetDomain

namespace TargetSpec

def anotherCreatureYouControl : TargetSpec := ofDomain .anotherCreatureYouControl

def anyOtherTarget : TargetSpec := ofDomain (.anyTarget (.otherThan .this))

def oppTappedCreature : TargetSpec := ofDomain .oppTappedCreature

def artifactOrCreatureYouControl : TargetSpec := ofDomain .artifactOrCreatureYouControl

def oppNonland : TargetSpec := ofDomain .oppNonland

def attackingCreatureWithoutFlying : TargetSpec := ofDomain .attackingCreatureWithoutFlying

def creatureYouControlAnySubtype (ss : Array CardSubtype) : TargetSpec := ofDomain (.creatureYouControlAnySubtype ss)

def creatureSpell : TargetSpec := ofDomain .creatureSpell

def creatureSpellPTAtMost (n : Nat) : TargetSpec := ofDomain (.creatureSpellPTAtMost n)

def defendingPlayerCreature : TargetSpec := ofDomain .defendingPlayerCreature

def creaturePowerAtLeast (n : Int) : TargetSpec := ofDomain (.creaturePowerAtLeast n)

def creaturePowerAtMost (n : Int) : TargetSpec := ofDomain (.creaturePowerAtMost n)

def creatureYouControlPowerAtMost (n : Int) : TargetSpec := ofDomain (.creatureYouControlPowerAtMost n)

def anotherCreatureYouControlPowerAtMost (n : Int) : TargetSpec := ofDomain (.anotherCreatureYouControlPowerAtMost n)

def oppCreaturePowerAtMost (n : Int) : TargetSpec := ofDomain (.oppCreaturePowerAtMost n)

def permanentYouControl : TargetSpec := ofDomain .permanentYouControl

def oppPermanent : TargetSpec := ofDomain .oppPermanent

def legendaryCreatureYouControl : TargetSpec := ofDomain .legendaryCreatureYouControl

def oppArtifact : TargetSpec := ofDomain .oppArtifact

def artifactYouControl : TargetSpec := ofDomain .artifactYouControl

def attackingCreature : TargetSpec := ofDomain .attackingCreature

def attackingOrBlockingCreature : TargetSpec := ofDomain .attackingOrBlockingCreature

def attackingAloneCreatureYouControl : TargetSpec := ofDomain .attackingAloneCreatureYouControl

def equipmentYouControl : TargetSpec := ofDomain .equipmentYouControl

def creatureOrLandYouControl : TargetSpec := ofDomain .creatureOrLandYouControl

def creatureMvAtMost (n : Nat) : TargetSpec := ofDomain (.creatureMvAtMost n)

def creatureMvAtMostOrAnyIfTeamwork (n : Nat) : TargetSpec :=
  single {
    domain := .creatureMvAtMost n
    altDomainIf? := some (.castPred (.teamworkPaid .this), .creature)
  }

def creatureToughnessAtLeast (n : Int) : TargetSpec := ofDomain (.creatureToughnessAtLeast n)

def enchantmentMvAtLeast (n : Nat) : TargetSpec := ofDomain (.enchantmentMvAtLeast n)

def oppCreatureDealtDamageThisTurn : TargetSpec := ofDomain .oppCreatureDealtDamageThisTurn

def nonlandNontoken : TargetSpec := ofDomain .nonlandNontoken

def creatureOrPlaneswalker : TargetSpec := ofDomain .creatureOrPlaneswalker

def planeswalkerYouControl : TargetSpec := ofDomain .planeswalkerYouControl

def oppCreatureOrPlaneswalker : TargetSpec := ofDomain .oppCreatureOrPlaneswalker

def elfInYourGraveyard : TargetSpec := ofDomain .elfInYourGraveyard

def oppGraveyardCard : TargetSpec := ofDomain .oppGraveyardCard

def creatureCardInYourGraveyard : TargetSpec := ofDomain .creatureCardInYourGraveyard

def creatureCardInYourGraveyardMvAtMost (n : Nat) : TargetSpec := ofDomain (.creatureCardInYourGraveyardMvAtMost n)

def creatureCardInYourGraveyardMvAtMostOrAnyIfTeamwork (n : Nat) : TargetSpec :=
  single {
    domain := .creatureCardInYourGraveyardMvAtMost n
    altDomainIf? := some (.castPred (.teamworkPaid .this), .creatureCardInYourGraveyard)
  }

def equipmentInstantOrSorceryInYourGraveyard : TargetSpec := ofDomain .equipmentInstantOrSorceryInYourGraveyard

def artEnchCardInYourGraveyard : TargetSpec := ofDomain .artEnchCardInYourGraveyard

def stackAbilityFromSource (ty : CardType) : TargetSpec := ofDomain (.stackAbility .you (.hasType ty))

def twoCreaturesOrLandsYouControl : TargetSpec :=
  single { domain := .creatureOrLandYouControl, count := .exact 2 }

def twoPlayers : TargetSpec :=
  single { domain := .anyPlayer, count := .exact 2 }

def twoArtifactsYouControl : TargetSpec :=
  ofSlots #[.of .artifactYouControl, .of .artifactYouControl]
    #[{ slots := #[0, 1], relation := .distinct }]

def upToTwoCreaturesTotalMvAtMost (n : Nat) : TargetSpec :=
  single {
    domain := .creature
    count := .upTo 2
    groupConstraint? := some (.totalManaValueAtMost (.const n))
  }

def playerThenCreature : TargetSpec :=
  ofSlots #[.of .anyPlayer, .of .creature]

def creatureYouControlThenOppCreature : TargetSpec :=
  ofSlots #[.of .creatureYouControl, .of .oppCreature]

def oppCreatureThenUpToOneCreatureYouControl : TargetSpec :=
  ofSlots #[.of .oppCreature, { domain := .creatureYouControl, count := .upTo 1 }]

def equipmentYouControlThenCreatureYouControl : TargetSpec :=
  ofSlots #[.of .equipmentYouControl, { domain := .creatureYouControl, count := .upTo 1 }]

def upToOneEquipmentThenCreatureYouControl : TargetSpec :=
  ofSlots #[{ domain := .equipmentYouControl, count := .upTo 1 }, .of .creatureYouControl]

def upToOneCreatureThenPlayer : TargetSpec :=
  ofSlots #[{ domain := .creature, count := .upTo 1 }, .of .anyPlayer]

def creatureYouControlThenOppCreatureOrPlaneswalker : TargetSpec :=
  ofSlots #[.of .creatureYouControl, .of .oppCreatureOrPlaneswalker]

def planeswalkerYouControlThenOppCreatureOrPlaneswalker : TargetSpec :=
  ofSlots #[.of .planeswalkerYouControl, .of .oppCreatureOrPlaneswalker]

/-- `"for each opponent, up to one target <pred> that player controls"` (CR 601.2c). -/
def forEachOpponentControlled (pred : ObjectPred) (count : CountRange := .upTo 1) : TargetSpec :=
  single {
    domain := .object .battlefield (ObjectPred.andAll #[pred, .controlledBy .opponent])
    count
    forEach? := some .opponent
  }

/-- `"for each player, up to one target <pred> that player controls"` (CR 601.2c). -/
def forEachPlayerControlled (pred : ObjectPred) (count : CountRange := .upTo 1) : TargetSpec :=
  single {
    domain := .object .battlefield (ObjectPred.andAll #[pred, .controlledBy .thatPlayer])
    count
    forEach? := some .any
  }

end TargetSpec

namespace Instruction

def setBasePTFixed (who : ObjectExpr) (p t : Int)
    (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  setBasePT who (.const p) (.const t) dur

def doublePT (who : ObjectExpr) (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who
    (.modifyPT (.objectStat .power who) (.objectStat .toughness who)))

def pumpAndTrample (who : ObjectExpr) (p t : Int) : Instruction :=
  .installEffect (.applyContinuous .untilEndOfTurn who
    (.all #[.modifyPT (.const p) (.const t), .grantKeywords #[Keyword.trample]]))

def tapAndStun (who : ObjectExpr) (n : ValueExpr := .const 1) : Instruction :=
  .seq #[tap who, putCounters who .stun n]

def millFixed (n : Nat) (who : PlayerExpr := .you) : Instruction :=
  mill (.const (Int.ofNat n)) who

def scryFixed (n : Nat) (who : PlayerExpr := .you) : Instruction :=
  scry (.const (Int.ofNat n)) who

def surveilFixed (n : Nat) (who : PlayerExpr := .you) : Instruction :=
  surveil (.const (Int.ofNat n)) who

def addSimpleMana (types : Array ManaType) (who : PlayerExpr := .you) : Instruction :=
  addMana { spec := .sequence (types.map fun t => (t, .const 1)) } who

/-- If the object referred to by `ref` would die this turn, exile it instead. -/
def exileIfDiesThisTurn (ref : ObjectRef := .target 0) : Instruction :=
  .installEffect (.applyReplacement .untilEndOfTurn
    (.exileInsteadOfDying { zones := .battlefield, pred := .sameAs ref } none))

/-- Amass `subtype` `n`. -/
def amassFixed (n : Nat) (subtype : CardSubtype := .goblin)
    (who : PlayerExpr := .you) : Instruction :=
  amass (.const (Int.ofNat n)) subtype who

end Instruction

namespace Effect

def dealDamageToCreature (amount : Nat) : Effect :=
  mkSpell .creature (Instruction.dealDamageFixed (.targetSlot 0) amount)

def sourceGets (power toughness : Int) : Effect :=
  mkAbility .none (Instruction.pumpFixed .this power toughness)

def putPlusOnePlusOneOnSource (n : Nat) : Effect :=
  mkAbility .none (Instruction.putPlusOne .this n)

end Effect

namespace ActivationCostReduction

/-- "This ability costs `{n}` less to activate if you control a legendary creature." -/
def ifControlLegendary (n : Nat) : ActivationCostReduction :=
  { amount := .const (Int.ofNat n)
    condition? := some (.exists (.inZones .battlefield (.all #[
      .hasSupertype .legendary, .hasType .creature, .controlledBy .you]))) }

/-- "This ability costs `{n}` less to activate for each Equipment you control." -/
def perEquipment (n : Nat := 1) : ActivationCostReduction :=
  let eqCount := ValueExpr.count (.inZones .battlefield (.all #[
    .hasSubtype (.literal .equipment), .controlledBy .you]))
  { amount := if n == 1 then eqCount else .binary .mul (.const (Int.ofNat n)) eqCount }

/-- "This ability costs `{n}` less to activate if it targets a creature with
power `maxPower` or less." -/
def ifTargetPowerAtMost (n : Nat) (maxPower : Int) : ActivationCostReduction :=
  { amount := .const (Int.ofNat n)
    condition? := some (.all #[
      .exists (.target 0),
      .forAll (.target 0) (.all #[.hasType .creature, .stat .power .le (.const maxPower)])]) }

/-- "This ability costs `{1}` less to activate for each +1/+1 counter on that
creature." -/
def perPlusOneOnTarget : ActivationCostReduction :=
  { amount := .counterCount (some .plusOnePlusOne) (.target 0) }

end ActivationCostReduction

namespace ActivatedAbility

/-- `{T}, Sacrifice this permanent: Add three mana of any one color.` (Lotus). -/
def manaTapSacrificeThreeOfOneColor : ActivatedAbility :=
  manaAbility (.oneOf .anyColor (.const 3))
    (CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])

/-- `{T}: Add one mana of the chosen color.` -/
def manaTapChosenColor : ActivatedAbility :=
  manaAbility (.oneOf .chosenColorOnSource (.const 1))

end ActivatedAbility

namespace TriggerPattern

def thisCreatureDies : TriggerPattern := permanentDies (.all #[.sameAs .this, .hasType .creature])

def thisLeaves : TriggerPattern := permanentLeaves (.sameAs .this)

def thisAttacksAlone : TriggerPattern := .attacks (.sameAs .this) .any (alone := true)

def thisBecomesBlocked : TriggerPattern := .becomesBlocked (.sameAs .this)

def thisBecomesTapped : TriggerPattern := .becomesTapped (.sameAs .this)

def thisTappedForTeamwork : TriggerPattern :=
  .becomesTapped (.sameAs .this) (costKind? := some .teamwork)

def thisDealsCombatDamageToPlayerOrBattle : TriggerPattern :=
  .damageDealt (.sameAs .this) (.playerOrObject .any (bfFilter (.hasType .battle))) (combatOnly := true)

def thisDealsCombatDamageToPlayerOrPlaneswalker : TriggerPattern :=
  .damageDealt (.sameAs .this) (.playerOrObject .any (bfFilter (.hasType .planeswalker))) (combatOnly := true)

def spellTargetsThis : TriggerPattern :=
  .becomesTarget (.object (.sameAs .this)) .any .spell

def equippedAttacks : TriggerPattern := .attacks (.sameAs .attachedHost)

def equippedBecomesTapped : TriggerPattern := .becomesTapped (.sameAs .attachedHost)

def equippedDealsCombatDamageToPlayer : TriggerPattern :=
  .damageDealt (.sameAs .attachedHost) (.player .any) (combatOnly := true)

def enchantedAttacksOrBlocks : TriggerPattern :=
  .or (.attacks (.sameAs .attachedHost)) (.blocks (.sameAs .attachedHost))

def subtypeYouControlEnters (sub : CardSubtype) : TriggerPattern :=
  permanentEnters (.all #[.hasSubtype (.literal sub), .controlledBy .you])

def forestYouControlEnters : TriggerPattern := subtypeYouControlEnters .forest

def mountainYouControlEnters : TriggerPattern := subtypeYouControlEnters .mountain

def artifactYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.hasType .artifact, .controlledBy .you])

def creatureYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.hasType .creature, .controlledBy .you])

def equipmentYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.hasType .artifact, .hasSubtype (.literal .equipment), .controlledBy .you])

def tokenYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.isToken true, .controlledBy .you])

def anotherCreatureYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])

def anotherNontokenArtifactYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.otherThan .this, .isToken false, .hasType .artifact, .controlledBy .you])

def anotherNontokenSubtypeYouControlEnters (sub : CardSubtype) : TriggerPattern :=
  permanentEnters (.all #[.otherThan .this, .isToken false, .hasSubtype (.literal sub), .controlledBy .you])

def anotherVillainOrArtifactYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.otherThan .this, .controlledBy .you,
    .any #[.hasSubtype (.literal .villain), .hasType .artifact]])

def thisOrAnotherSubtypeYouControlEnters (sub : CardSubtype) : TriggerPattern :=
  permanentEnters (.any #[.sameAs .this, .all #[.hasSubtype (.literal sub), .controlledBy .you]])

def creatureYouControlDies : TriggerPattern :=
  permanentDies (.all #[.hasType .creature, .controlledBy .you])

def nontokenCreatureYouControlDies : TriggerPattern :=
  permanentDies (.all #[.isToken false, .hasType .creature, .controlledBy .you])

def otherCreaturesDie : TriggerPattern :=
  permanentDies (.all #[.otherThan .this, .hasType .creature])

def anotherCreatureOrPlaneswalkerYouControlDies : TriggerPattern :=
  permanentDies (.all #[.otherThan .this, .controlledBy .you,
    .any #[.hasType .creature, .hasType .planeswalker]])

def villainYouControlDies : TriggerPattern :=
  permanentDies (.all #[.hasType .creature, .hasSubtype (.literal .villain), .controlledBy .you])

def attackingCreatureYouControlDies : TriggerPattern :=
  permanentDies (.all #[.hasType .creature, .combatRole .attacking, .controlledBy .you])

def anotherNonlandYouControlReturnedToHand : TriggerPattern :=
  .zoneChange (.all #[.otherThan .this, .not (.hasType .land), .controlledBy .you])
    .battlefield .hand

def creatureCardLeavesYourGy : TriggerPattern :=
  .zoneChange (.all #[.hasType .creature, .isKind .card]) .yourGraveyard (.notIn .graveyard)

def creatureCardPutIntoYourGy : TriggerPattern :=
  .zoneChange (.all #[.hasType .creature, .isKind .card]) .any .yourGraveyard

def youAttackWithSubtype (sub : CardSubtype) : TriggerPattern :=
  .attacks (.all #[.hasSubtype (.literal sub), .controlledBy .you])

def youAttackWithTwoOrMoreToPlayer : TriggerPattern :=
  .attacks (.all #[.hasType .creature, .controlledBy .you]) (.player .any) (minAttackers := 2)

def youAttackWithTotalPower (n : Int) : TriggerPattern :=
  .attacks (.all #[.hasType .creature, .controlledBy .you]) .any (minTotalPower? := some n)

def creatureYouControlAttacks : TriggerPattern :=
  .attacks (.all #[.hasType .creature, .controlledBy .you])

def creatureYouControlAttacksAlone : TriggerPattern :=
  .attacks (.all #[.hasType .creature, .controlledBy .you]) .any (alone := true)

def creatureYouControlAttacksPlayerAlone : TriggerPattern :=
  .attacks (.all #[.hasType .creature, .controlledBy .you]) (.player .any) (alone := true)

def creatureAttacksYouOrYourPlaneswalker : TriggerPattern :=
  .attacks (.hasType .creature) (.playerOrPlaneswalker .you)

def merfolkYouControlAttackPlayer : TriggerPattern :=
  .attacks (.all #[.hasSubtype (.literal .merfolk), .controlledBy .you]) (.player .any)

def opponentSmallCreatureBlocks : TriggerPattern :=
  .blocks (.all #[.hasType .creature, .controlledBy .opponent,
    .any #[.stat .power .le (.const 1), .stat .toughness .le (.const 1)]])

def opponentsDealtCombatDamageYourTurn : TriggerPattern :=
  .damageDealt .anyObject (.player .opponent) (combatOnly := true) (duringYourTurn := true)

def heroesYouControlDealDamageToPlayer : TriggerPattern :=
  .damageDealt (.all #[.hasSubtype (.literal .hero), .controlledBy .you]) (.player .any)

def armyYouControlCombatDamageToPlayer : TriggerPattern :=
  .damageDealt (.all #[.hasSubtype (.literal .army), .controlledBy .you]) (.player .any) (combatOnly := true)

def creatureYouControlDealtDamage : TriggerPattern :=
  .damageDealt .anyObject (.object (bfFilter (.all #[.hasType .creature, .controlledBy .you])))

def opponentCastsSpell : TriggerPattern := .castSpell .opponent .anyObject

def youCastCreature : TriggerPattern := .castSpell .you (.hasType .creature)

def youCastSubtype (sub : CardSubtype) : TriggerPattern :=
  .castSpell .you (.hasSubtype (.literal sub))

def youCastWithTreasure : TriggerPattern :=
  .castSpell .you .anyObject (manaSpent? := some .fromTreasure)

def youCastSecondSpell : TriggerPattern :=
  .castSpell .you .anyObject (nthOfFilter? := some 2)

def anyPlayerCastsSecondSpell : TriggerPattern :=
  .castSpell .any .anyObject (nthOfFilter? := some 2)

def opponentCastsFirstNoncreature : TriggerPattern :=
  .castSpell .opponent (.not (.hasType .creature)) (nthOfFilter? := some 1)

def opponentCastsMatchingParity : TriggerPattern :=
  .castSpell .opponent (.statParity .manaValue .chosenOnSource)

def youCastTargetingCreatureYouControl : TriggerPattern :=
  .castSpell .you .anyObject
    (targets? := some (.object (bfFilter (.all #[.hasType .creature, .controlledBy .you]))))

def youCastTargetingCreature : TriggerPattern :=
  .castSpell .you .anyObject (targets? := some (.object (bfFilter (.hasType .creature))))

def youCastInstantSorceryTargetingArtifactOrLand : TriggerPattern :=
  .castSpell .you (.any #[.hasType .instant, .hasType .sorcery])
    (targets? := some (.object (bfFilter (.any #[.hasType .artifact, .hasType .land]))))

def youCastEquipmentOrTargetingCreatureYouControl : TriggerPattern :=
  .or (.castSpell .you (.hasSubtype (.literal .equipment)))
      youCastTargetingCreatureYouControl

def youActivateCreatureAbility : TriggerPattern :=
  .activateAbility .you (.hasType .creature) .any (permanentOnly := true)

def youActivateLoyaltyAbility (minRemoved : Nat := 0) : TriggerPattern :=
  .activateAbility .you .anyObject (.loyalty minRemoved)

def opponentActivatesLoyaltyAbility : TriggerPattern :=
  .activateAbility .opponent .anyObject (.loyalty 0)

def youTargetPlayerOrPermanentWithAbility : TriggerPattern :=
  .becomesTarget .playerOrPermanent .you .ability

def youPutCountersOnGoblinOrcArmy : TriggerPattern :=
  .putCounters (some .you) none (.all #[.controlledBy .you,
    .any #[.hasSubtype (.literal .goblin), .hasSubtype (.literal .orc), .hasSubtype (.literal .army)]])

def youPutLoyaltyCounters : TriggerPattern :=
  .putCounters (some .you) (some .loyalty) (.hasType .planeswalker)

def youPutPlusOneOnCreature : TriggerPattern :=
  .putCounters (some .you) (some .plusOnePlusOne) (.hasType .creature)

def youPutPlusOneOnOtherCreature : TriggerPattern :=
  .putCounters (some .you) (some .plusOnePlusOne) (.all #[.otherThan .this, .hasType .creature])

def youPutPlusOneOnOtherHeroYouControl : TriggerPattern :=
  .putCounters (some .you) (some .plusOnePlusOne)
    (.all #[.otherThan .this, .hasSubtype (.literal .hero), .controlledBy .you])

def youSacrificeToken : TriggerPattern := .sacrifice .you (.isToken true)

def creaturesYouControlBecomeTapped : TriggerPattern :=
  .becomesTapped (.all #[.hasType .creature, .controlledBy .you])

def creatureYouControlFirstTappedYourTurn : TriggerPattern :=
  .becomesTapped (.all #[.hasType .creature, .controlledBy .you])
    (onlyDuringYourTurn := true) (firstTimeThisTurn := true)

def finalSagaChapterResolves : TriggerPattern :=
  .stackObjectResolves (.all #[.hasSubtype (.literal .saga), .controlledBy .you])

def youScry : TriggerPattern := .playerAction .you .scry

def youScryOrSurveil : TriggerPattern :=
  .or (.playerAction .you .scry) (.playerAction .you .surveil)

def theRingTemptsYou : TriggerPattern := .playerAction .you .ringTempts

def youChooseRingBearer : TriggerPattern := .playerAction .you .chooseRingBearer

def enterOrAttack : TriggerPattern := .or thisEnters thisAttacks

def castGreenOrForestEnters : TriggerPattern := .or (youCastColor .green) forestYouControlEnters

def enterOrOpponentDrawsExceptFirst : TriggerPattern :=
  .or thisEnters (.drawCard .opponent (exceptFirstDrawStep := true))

end TriggerPattern

namespace TriggeredAbility

/-- `"you control a creature with power ≥ n"` (Ferocious = 4). -/
def condControlCreaturePowerAtLeast (n : Int) : Condition :=
  .exists (.inZones .battlefield (.all #[
    .hasType .creature, .controlledBy .you, .stat .power .ge (.const n)]))

/-- `"you gained n or more life this turn"`. -/
def condGainedLifeAtLeast (n : Nat) : Condition :=
  .cmp .ge (.playerMetric .lifeGainedThisTurn .you) (.const n)

/-- `"you've drawn n or more cards this turn"`. -/
def condDrawnAtLeast (n : Nat) : Condition :=
  .cmp .ge (.playerMetric .cardsDrawnThisTurn .you) (.const n)

/-- `"two or more creatures died this turn"` (`n = 2`) or `"three or more ..."` (`n = 3`). -/
def condCreaturesDiedThisTurn (n : Nat) : Condition :=
  .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature) n))

/-- `"an opponent was dealt noncombat damage last turn"`. -/
def condOpponentDealtNoncombatDamageLastTurn : Condition :=
  .turnHistory (.eventOccurredLastTurn .opponent (.dealtDamage false true))

/-- `"it isn't a token"` (the source object). -/
def condSourceNotToken : Condition :=
  Condition.thisMatches (.isToken false)

/-- `"you cast it"` (the source object). -/
def condSourceWasCast : Condition :=
  Condition.thisMatches .wasCast

/-- `"this permanent has counters on it"`. -/
def condSourceHasCounters : Condition :=
  Condition.thisMatches (.counterCount none .ge (.const 1))

/-- `"its power is greater than this creature's power or its toughness is greater than this creature's toughness"`. -/
def condTriggerSubjectGreaterPT : Condition :=
  .all #[
    .exists .triggerSubject,
    .any #[
      .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this),
      .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]

/-- `"you control six or more lands"`. -/
def condControlLandsAtLeast (n : Nat) : Condition :=
  .cmp .ge
    (.aggregate .count .one (.inZones .battlefield (.all #[
      .hasType .land, .controlledBy .you])))
    (.const n)

/-- `"this creature isn't prepared"`. -/
def condSourceNotPrepared : Condition :=
  Condition.thisMatches (.not (.hasDesignation .prepared))

/-- `"this creature is equipped"` (supports CR 608.2h LKI when source departed). -/
def condSourceIsEquipped : Condition :=
  Condition.thisMatches (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) })

/-- `"an artifact entered the battlefield under your control this turn"`. -/
def condArtifactEnteredThisTurn : Condition :=
  .turnHistory (.eventOccurredThisTurn .you (.permanentEntered (.hasType .artifact)))

/-- `"you control another Hero"`. -/
def condControlAnotherSubtype (sub : CardSubtype) : Condition :=
  .exists (.inZones .battlefield (.all #[
    .otherThan .this, .hasSubtype (.literal sub), .controlledBy .you]))

/-- `"you have fewer than n cards in hand"`. -/
def condHandSizeLessThan (n : Nat) : Condition :=
  .cmp .lt (.playerMetric .handSize .you) (.const n)

/-- `"you attacked with a {sub} or a {sub} entered under your control this turn"`. -/
def condAttackedOrEnteredSubtype (sub : CardSubtype) : Condition :=
  .any #[
    .turnHistory (.eventOccurredThisTurn .you (.attackedWith (.hasSubtype (.literal sub)) 1)),
    .turnHistory (.eventOccurredThisTurn .you (.permanentEntered (.hasSubtype (.literal sub))))]

/-- `"you're the monarch"`. -/
def condYouAreMonarch : Condition :=
  .playerPred .you .isMonarch

end TriggeredAbility

namespace StaticAbility

/-- Canonical battlefield filter for creatures you control of subtype `sub`. -/
def scopeCreaturesOfSubtypeYouControl (sub : CardSubtype) : ObjectFilter :=
  { zones := .battlefield
    pred := .all #[.hasType .creature, .hasSubtype (.literal sub), .controlledBy .you] }

/-- Canonical battlefield filter for permanents you control of subtype `sub`. -/
def scopeSubtypeYouControl (sub : CardSubtype) : ObjectFilter :=
  { zones := .battlefield, pred := .all #[.hasSubtype (.literal sub), .controlledBy .you] }

/-- Canonical battlefield filter for other permanents you control of subtype `sub`. -/
def scopeOtherSubtypeYouControl (sub : CardSubtype) : ObjectFilter :=
  { zones := .battlefield
    pred := .all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you] }

/-- Canonical battlefield filter for other permanents you control of any subtype in `subs`. -/
def scopeOtherSubtypesYouControl (subs : Array CardSubtype) : ObjectFilter :=
  { zones := .battlefield
    pred := .all #[.otherThan .this, anySubtypePred subs, .controlledBy .you] }

/-- Condition: you control a permanent with any subtype in `subs`. -/
def condControlAnySubtype (subs : Array CardSubtype) : Condition :=
  .exists (.inZones .battlefield (.all #[anySubtypePred subs, .controlledBy .you]))

/-- `This creature can't block unless you control a ...` (empty = can't block at all). -/
def cantBlockUnlessYouControl (subtypes : Array CardSubtype) : StaticAbility :=
  if subtypes.isEmpty then cantBlock
  else .ruleModifying none (.combat (.cantBlock .self (some (condControlAnySubtype subtypes))))

/-- `This creature can't be blocked except by N or more creatures.` -/
def cantBeBlockedExceptBy (n : Nat) : StaticAbility :=
  .ruleModifying none (.combat (.minBlockers .self n))

/-- `This creature can't be blocked by creatures with power N or greater.` -/
def cantBeBlockedByPowerAtLeast (n : Int) : StaticAbility :=
  .ruleModifying none (.combat (.cantBeBlockedBy .self (.all #[.hasType .creature, .stat .power .ge (.const n)])))

/-- `As long as you have an enduring story, creatures can't attack you unless their controller pays {N} for each.` -/
def creaturesCantAttackYouUnlessPayIfEnduringStory (n : Nat) : StaticAbility :=
  .ruleModifying (some condEnduringStory)
    (.combat (.attackTax (.hasType .creature) .you (CostSpec.ofGeneric n)))

/-- `Creatures with flying can't attack you or block creatures you control.` -/
def flyingCantAttackYouOrBlockYours : StaticAbility :=
  let flier : ObjectPred := .all #[.hasType .creature, .hasKeyword (.simple .flying)]
  .ruleModifying none (.all #[
    .combat (.cantAttackPlayer flier .you),
    .combat (.cantBlockMatching flier (.all #[.hasType .creature, .controlledBy .you]))
  ])

/-- `Other <subtypes> you control have trample.` (empty = `Other creatures you control have trample.`). -/
def otherCreaturesHaveTrample (subtypes : Array CardSubtype) : StaticAbility :=
  .continuous none (scopeOtherCreaturesOfSubtypesYouControl subtypes) (.grantKeywords #[Keyword.trample])

/-- `Creatures you control get +P/+T.` -/
def creaturesYouControlGet (power toughness : Int) : StaticAbility :=
  .continuous none scopeCreaturesYouControl (.modifyPT (.const power) (.const toughness))

/-- `Creatures you control get +2/+2 and have flying.` -/
def creaturesYouControlGetAndHave (power toughness : Int) (k : Array KeywordAbility) : StaticAbility :=
  .continuous none scopeCreaturesYouControl
    (.all #[.modifyPT (.const power) (.const toughness), .grantKeywords k])

/-- `Creatures you control of the chosen type get +P/+T.` -/
def chosenTypeCreaturesGet (power toughness : Int) : StaticAbility :=
  .continuous none
    { zones := .battlefield
      pred := .all #[.hasType .creature, .hasSubtype .chosenOnSource, .controlledBy .you] }
    (.modifyPT (.const power) (.const toughness))

/-- `Legendary creatures you control get +P/+T and have ward {w}.` -/
def legendaryCreaturesGetAndWard (power toughness : Int) (ward : Nat) : StaticAbility :=
  .continuous none
    { zones := .battlefield
      pred := .all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you] }
    (.all #[.modifyPT (.const power) (.const toughness), .grantKeywords #[.ward (CostSpec.ofGeneric ward)]])

/-- `Armies you control have trample.` -/
def armiesYouControlHaveTrample : StaticAbility :=
  .continuous none (scopeCreaturesOfSubtypeYouControl .army) (.grantKeywords #[Keyword.trample])

/-- `Creatures you control have <keywords>.` -/
def creaturesYouControlHave (k : Array KeywordAbility) : StaticAbility :=
  .continuous none scopeCreaturesYouControl (.grantKeywords k)

/-- `During your turn, this creature has first strike.` -/
def firstStrikeDuringYourTurn : StaticAbility :=
  .continuous (some .isYourTurn) scopeSelf (.grantKeywords #[Keyword.firstStrike])

/-- `As long as an opponent was dealt noncombat damage this turn, this creature has flying and haste.` -/
def flyingHasteIfOpponentDealtNoncombat : StaticAbility :=
  .continuous (some condOpponentDealtNoncombatDamageThisTurn) scopeSelf
    (.grantKeywords #[Keyword.flying, Keyword.haste])

/-- `During your turn, creatures you control that are equipped have <keywords>.` -/
def equippedCreaturesHaveKeywordsDuringYourTurn (k : Array KeywordAbility) : StaticAbility :=
  .continuous (some .isYourTurn)
    { zones := .battlefield
      pred := .all #[
        .hasType .creature,
        .controlledBy .you,
        .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }
      ] }
    (.grantKeywords k)

/-- `As long as there are <min> or more creature cards in your graveyard, this creature gets +P/+T and is all creature types.` -/
def getsAndAllTypesIfGyCreatureCards (min : Nat) (power toughness : Int) : StaticAbility :=
  .continuous (some (condGyCreatureCardsAtLeast min)) scopeSelf
    (.all #[.modifyPT (.const power) (.const toughness), .addAllCreatureTypes])

/-- `As long as you control an artifact creature or a Plan, this has indestructible.` -/
def indestructibleIfArtifactCreatureOrPlan : StaticAbility :=
  .continuous
    (some (.exists (.inZones .battlefield (.all #[
      .any #[.all #[.hasType .artifact, .hasType .creature], .hasSubtype (.literal .plan)],
      .controlledBy .you
    ]))))
    scopeSelf (.grantKeywords #[Keyword.indestructible])

/-- `Enchanted creature gets +P/+T.` -/
def enchantedCreatureGets (power toughness : Int) : StaticAbility :=
  .continuous none scopeEnchantedCreature (.modifyPT (.const power) (.const toughness))

/-- `Equipped creature has <keywords>.` -/
def equippedCreatureHasKeywords (k : Array KeywordAbility) : StaticAbility :=
  .continuous none scopeEquippedCreature (.grantKeywords k)

/-- `Equipped creature gets +P/+T and has <keywords>.` -/
def equippedCreatureGetsAndHas (power toughness : Int) (k : Array KeywordAbility) : StaticAbility :=
  .continuous none scopeEquippedCreature
    (.all #[.modifyPT (.const power) (.const toughness), .grantKeywords k])

/-- `Equipped creature gets +P/+T and has ward {w}.` -/
def equippedCreatureGetsAndWard (power toughness : Int) (ward : Nat) : StaticAbility :=
  .continuous none scopeEquippedCreature
    (.all #[.modifyPT (.const power) (.const toughness), .grantKeywords #[.ward (CostSpec.ofGeneric ward)]])

/-- `Enchanted creature gets +P/+T and has <keywords> and ward {w}.` -/
def enchantedCreatureGetsHasAndWard (power toughness : Int) (k : Array KeywordAbility) (ward : Nat) : StaticAbility :=
  .continuous none scopeEnchantedCreature
    (.all #[.modifyPT (.const power) (.const toughness),
            .grantKeywords (k.push (.ward (CostSpec.ofGeneric ward)))])

/-- `Enchanted creature gets +P/+T, has <keywords>, and is a legendary <subtypes> in addition to its other types.` -/
def enchantedCreatureGetsHasAndTypes (power toughness : Int) (k : Array KeywordAbility)
    (types : Array CardSubtype) : StaticAbility :=
  let mods : Array ContinuousModification :=
    #[.modifyPT (.const power) (.const toughness), .grantKeywords k] ++
    (if types.isEmpty then #[]
     else #[.modifyTypes { mode := .addDedup, subtypes := types, supertypes := #[.legendary] }])
  .continuous none scopeEnchantedCreature (ContinuousModification.ofArray mods)

/-- `Enchanted permanent is a Construct creature with base power and toughness 5/5 in addition to its other types.` -/
def enchantedIsConstruct55 : StaticAbility :=
  .continuous none scopeEnchantedPermanent
    (.all #[
      .modifyTypes { mode := .addDedup, types := #[.artifact, .creature], subtypes := #[.construct] },
      .setBasePT (some (.const 5)) (some (.const 5))
    ])

/-- `Enchanted creature is a <subtype> and can't attack or block.` -/
def enchantedIsOnlySubtypeCantAttackOrBlock (subtype : CardSubtype) : StaticAbility :=
  .continuous none scopeEnchantedCreature
    (.all #[
      .modifyTypes { mode := .setAndKeepNoncreatureSubtypes, subtypes := #[subtype] },
      .applyRule (.all #[.combat (.cantAttack .self), .combat (.cantBlock .self)])
    ])

/-- `Enchanted creature loses all abilities and can't become untapped.` -/
def enchantedLosesAbilitiesCantUntap : StaticAbility :=
  .continuous none scopeEnchantedCreature
    (.all #[.loseAllAbilities, .applyRule (.game (.cantBecomeUntapped .self))])

/-- `Equipped creature has <keywords> and can't be blocked.` -/
def equippedCreatureHasKeywordsAndCantBeBlocked (k : Array KeywordAbility) : StaticAbility :=
  .continuous none scopeEquippedCreature
    (.all #[.grantKeywords k, .grantStatic #[cantBeBlocked]])

/-- `During your turn, equipped creature has hexproof and can't be blocked.` -/
def equippedHexproofUnblockableDuringYourTurn : StaticAbility :=
  .continuous (some .isYourTurn) scopeEquippedCreature
    (.all #[.grantKeywords #[Keyword.hexproof], .grantStatic #[cantBeBlocked]])

/-- `Equipped creature gets +1/+0 and has flying and "Whenever this creature attacks, you gain 1 life."` -/
def equippedGetsFlyingAndAttackGainLife : StaticAbility :=
  .continuous none scopeEquippedCreature
    (.all #[
      .modifyPT (.const 1) (.const 0),
      .grantKeywords #[Keyword.flying],
      .grantTriggered #[TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 1)]
    ])

/-- `Equipped creature gets +P/+T and has trample and "Whenever this creature deals combat damage to a player or planeswalker, create that many Treasure tokens."` -/
def equippedGetsTrampleAndCombatTreasures (power toughness : Int) : StaticAbility :=
  .continuous none scopeEquippedCreature
    (.all #[
      .modifyPT (.const power) (.const toughness),
      .grantKeywords #[Keyword.trample],
      .grantTriggered #[TriggeredAbility.ofPattern .thisDealsCombatDamageToPlayerOrPlaneswalker
        (Instruction.createTokens .treasure .eventAmount)]
    ])

/-- `Other <subtypes> you control have "{T}: Add <mana>."` -/
def otherSubtypeHaveTapAddOneOf (subtypes : Array CardSubtype) (mana : Array ManaType) : StaticAbility :=
  .continuous none (scopeOtherSubtypesYouControl subtypes)
    (.grantActivated #[ActivatedAbility.manaAbility (.oneOf (.explicit mana) (.const 1)) CostSpec.tapOnly])

/-- `Planeswalkers you control have "<activated ability>."` -/
def planeswalkersYouControlHave (abilities : Array ActivatedAbility) : StaticAbility :=
  .continuous none scopePlaneswalkersYouControl (.grantActivated abilities)

/-- `Planeswalkers you control have "No more than one creature can attack this planeswalker each combat."` -/
def planeswalkersAttackedByOneAtMost : StaticAbility :=
  .continuous none scopePlaneswalkersYouControl
    (.grantStatic #[.ruleModifying none (.combat (.maxAttackersPerPermanent .self 1))])

/-- `This has all activated abilities of all <subtype> cards in your graveyard.` -/
def copyActivatedFromGySubtype (subtype : CardSubtype) : StaticAbility :=
  .continuous none scopeSelf
    (.copyActivatedFrom { zones := .yourGraveyard
                          pred := .all #[.isCard, .hasSubtype (.literal subtype)] })

def powerEqualCardsInHand : StaticAbility :=
  .characteristicDefining (.setPT (some (.playerMetric .handSize .you)) none)

def powerEqualSubtypeYouControl (subtype : CardSubtype) : StaticAbility :=
  .characteristicDefining
    (.setPT (some (countBf (.all #[.hasSubtype (.literal subtype), .controlledBy .you]))) none)

def noMaximumHandSize : StaticAbility :=
  .ruleModifying none (.player (.maxHandSize .you none))

def maximumHandSize (n : Nat) : StaticAbility :=
  .ruleModifying none (.player (.maxHandSize .you (some n)))

def flashIfYouControlSubtype (sub : CardSubtype) : StaticAbility :=
  .ruleModifying (some (condControlSubtype sub))
    (.play (.castAsThoughFlash .you .anyObject (thisSpell := true)))

def flashIfOpponentCastThisTurn : StaticAbility :=
  .ruleModifying (some condOpponentCastSpellThisTurn) (.play (.castAsThoughFlash .you .anyObject))

def castOnlyIfGraveyardAtLeast (n : Nat) : StaticAbility :=
  .ruleModifying none (.play (.castRestriction (condOtherCardsInGraveyardAtLeast n)))

def extraTriggerIfEnduringStorySubtype (subtype : CardSubtype) : StaticAbility :=
  .ruleModifying (some condEnduringStory)
    (.trigger (.extraTrigger (scopeSubtypeYouControl subtype) 1))

def extraTriggerAnotherYouControl (subtypes : Array CardSubtype) (types : Array CardType) : StaticAbility :=
  let predParts : Array ObjectPred :=
    subtypes.map (fun s => .hasSubtype (.literal s)) ++ types.map ObjectPred.hasType
  let kindPred : ObjectPred :=
    match predParts.toList with
    | [p] => p
    | _ => .any predParts
  .ruleModifying none
    (.trigger (.extraTrigger { zones := .battlefield
                               pred := .all #[.otherThan .this, kindPred, .controlledBy .you] } 1))

def costReductionIfYouControl (n : Nat) (sub : CardSubtype) : StaticAbility :=
  .costModifier (some (condControlSubtype sub)) .thisSpell (.reduceGeneric (.const n))

def subtypeSpellsCostLess (subtype : CardSubtype) (n : Nat) : StaticAbility :=
  .costModifier none (.spells .you (.hasSubtype (.literal subtype))) (.reduceGeneric (.const n))

def typeSpellsCostLess (ty : CardType) (n : Nat) : StaticAbility :=
  .costModifier none (.spells .you (.hasType ty)) (.reduceGeneric (.const n))

def supertypeSpellsCostLess (s : Supertype) (n : Nat) : StaticAbility :=
  .costModifier none (.spells .you (.hasSupertype s)) (.reduceGeneric (.const n))

def opponentsNoncreatureSpellsCostMore (n : Nat := 1) : StaticAbility :=
  .costModifier none (.spells .opponent (.not (.hasType .creature))) (.increaseGeneric (.const n))

def otherPowerUpCostsLess (n : Nat) : StaticAbility :=
  .costModifier none (.abilities .you (some .powerUp) scopeOtherCreaturesYouControl) (.reduceGeneric (.const n))

def entersTappedUnlessLegendary : StaticAbility :=
  entersTappedUnless condControlLegendaryCreature

def entersTappedUnlessAnySubtype (subs : Array CardSubtype) : StaticAbility :=
  entersTappedUnless (condControlLandAnySubtype subs)

def entersTappedUnlessNBasics (n : Nat) : StaticAbility :=
  entersTappedUnless (condControlNBasicLands n)

def exileOppDeathCreateWolf : StaticAbility :=
  .replacement none (.exileInsteadOfDying scopeOpponentsCreatures (some .wolf))

end StaticAbility

end Mtg.Engine
