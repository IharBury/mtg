import Mtg.Engine.Card.ActivatedAbility
import Mtg.Engine.Card.Targeting
import Mtg.Engine.Card.Token

/-!
# Stratified Static Abilities (CR 113.3d / 303.4a / 601.2f / 602.2b / 604 / 611.3 / 613 / 614–616)

CR-stratified 6-constructor `StaticAbility` AST replacing the retired flat
static-ability and raw-printed representations:

1. `characteristicDefining (cda : CdaSpec)` — CR 604.3 (all zones: Layer 4/5/7a CDAs)
2. `continuous (cond? : Option Condition) (scope : ObjectFilter) (mod : ContinuousModification)`
   — CR 611.3 / 613 Layers 4–7d
3. `ruleModifying (cond? : Option Condition) (rule : RuleModification)`
   — CR 604 / 101.2 player, play, combat, trigger, and game rules
4. `costModifier (cond? : Option Condition) (appliesTo : CostTargetSpec) (mod : CostModification)`
   — CR 601.2f / 602.2b spell and ability cost modifiers
5. `replacement (cond? : Option Condition) (spec : StaticReplacementSpec)`
   — CR 614 / 615 replacement and prevention effects
6. `enchantRestriction (filter : TargetSlot)` — CR 303.4a Aura enchant restriction

Every static-ability `inductive` stays under `< 100` constructors (`< 42%` of the
Lean 4 C runtime `LeanMaxCtorTag = 243` ceiling), carries zero card- or set-named
constructors, implements functorial Layer 3 `HasTextChange`, and renders
canonical Oracle text through `ToOracle` / `toNotation`.
-/

namespace Mtg.Engine

/-! ### 1. Continuous Modification Helpers -/

namespace ContinuousModification

/-- Flatten nested `.all` modifications in printed order. -/
def flatten : ContinuousModification → Array ContinuousModification
  | .all ms => ms.attach.foldl (fun acc ⟨m, _⟩ => acc ++ flatten m) #[]
  | m => #[m]

/-- Combine an array of modifications into a canonical single `ContinuousModification`. -/
def ofArray (ms : Array ContinuousModification) : ContinuousModification :=
  let flat := ms.foldl (fun acc m => acc ++ flatten m) #[]
  match flat.toList with
  | [m] => m
  | _ => .all flat

end ContinuousModification

/-! ### 6. Canonical Scope & Condition Builders -/

namespace StaticAbility

/-- Canonical battlefield filter matching the source permanent itself. -/
def scopeSelf : ObjectFilter :=
  { zones := .battlefield, pred := .sameAs .this }

/-- Canonical battlefield filter matching the creature equipped by this Equipment. -/
abbrev scopeEquippedCreature : ObjectFilter := ObjectFilter.equippedCreature

/-- Canonical battlefield filter matching the land fortified by this Fortification (CR 301.6). -/
abbrev scopeFortifiedLand : ObjectFilter := ObjectFilter.fortifiedLand

/-- Canonical battlefield filter matching the creature enchanted by this Aura. -/
abbrev scopeEnchantedCreature : ObjectFilter := ObjectFilter.enchantedCreature

/-- Canonical battlefield filter matching the permanent enchanted by this Aura. -/
abbrev scopeEnchantedPermanent : ObjectFilter := ObjectFilter.enchantedPermanent

/-- Canonical battlefield filter for creatures you control. -/
def scopeCreaturesYouControl : ObjectFilter :=
  { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }

/-- Canonical battlefield filter for other creatures you control. -/
def scopeOtherCreaturesYouControl : ObjectFilter :=
  { zones := .battlefield
    pred := .all #[.otherThan .this, .hasType .creature, .controlledBy .you] }

/-- Canonical battlefield filter for creatures your opponents control. -/
def scopeOpponentsCreatures : ObjectFilter :=
  { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .opponent] }

/-- Canonical battlefield filter for lands you control. -/
def scopeLandsYouControl : ObjectFilter :=
  { zones := .battlefield, pred := .all #[.hasType .land, .controlledBy .you] }

/-- Canonical battlefield filter for planeswalkers you control. -/
def scopePlaneswalkersYouControl : ObjectFilter :=
  { zones := .battlefield, pred := .all #[.hasType .planeswalker, .controlledBy .you] }

/-- Canonical battlefield filter for permanents you control. -/
def scopePermanentsYouControl : ObjectFilter :=
  { zones := .battlefield, pred := .controlledBy .you }

/-- Canonical battlefield filter for permanents an opponent controls. -/
def scopeOpponentsPermanents : ObjectFilter :=
  { zones := .battlefield, pred := .controlledBy .opponent }

/-- Canonical `ObjectPred` matching any subtype in `subs`. -/
def anySubtypePred (subs : Array CardSubtype) : ObjectPred :=
  match subs.toList with
  | [s] => .hasSubtype (.literal s)
  | _ => .any (subs.map fun s => .hasSubtype (.literal s))

/-- Canonical battlefield filter for other creatures you control of any subtype in `subs`.
Empty `subs` yields `scopeOtherCreaturesYouControl`. -/
def scopeOtherCreaturesOfSubtypesYouControl (subs : Array CardSubtype) : ObjectFilter :=
  if subs.isEmpty then scopeOtherCreaturesYouControl
  else
    { zones := .battlefield
      pred := .all #[.otherThan .this, .hasType .creature, anySubtypePred subs, .controlledBy .you] }

/-- Canonical stack filter for instant and sorcery spells you control. -/
def scopeInstantSorcerySpellsYouControl : ObjectFilter :=
  { zones := .stack
    pred := .all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .spell, .controlledBy .you] }

/-- Canonical stack filter for noncreature spells you control. -/
def scopeNoncreatureSpellsYouControl : ObjectFilter :=
  { zones := .stack
    pred := .all #[.not (.hasType .creature), .isKind .spell, .controlledBy .you] }

/-- Canonical recipient filter for an opponent or a permanent an opponent controls. -/
def recipientOppOrOppPermanent : RecipientFilter :=
  .playerOrObject .opponent scopeOpponentsPermanents

/-- Scale `v` by integer factor `k` (`k = 1` keeps `v` bare). -/
def scaledValue (k : Int) (v : ValueExpr) : ValueExpr :=
  if k == 1 then v else .binary .mul (.const k) v

/-- Count of objects matching `pred` on the battlefield. -/
def countBf (pred : ObjectPred) : ValueExpr :=
  .aggregate .count .one (.inZones .battlefield pred)

/-- Condition: you have an enduring story. -/
def condEnduringStory : Condition :=
  .playerPred .you (.hasDesignation .enduringStory)

/-- Condition: you have max speed (CR 702.178a / 702.179c: your speed is 4). -/
def condMaxSpeed : Condition :=
  .cmp .ge (.playerMetric .speed .you) (.const 4)

/-- Condition: there are `n` or more cards in your graveyard (e.g. Threshold with `n = 7`). -/
def condGraveyardAtLeast (n : Nat) : Condition :=
  .cmp .ge (.playerMetric .graveyardSize .you) (.const n)

/-- Condition: there are `n` or more other cards in your graveyard. -/
def condOtherCardsInGraveyardAtLeast (n : Nat) : Condition :=
  .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.otherThan .this))) (.const n)

/-- Condition: there are `n` or more creature cards in your graveyard. -/
def condGyCreatureCardsAtLeast (n : Nat) : Condition :=
  .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const n)

/-- Condition: you control a permanent with subtype `sub`. -/
def condControlSubtype (sub : CardSubtype) : Condition :=
  .exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you]))

/-- Condition: you control another permanent with subtype `sub`. -/
def condControlOtherSubtype (sub : CardSubtype) : Condition :=
  .exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you]))

/-- Condition: you control a land with any subtype in `subs`. -/
def condControlLandAnySubtype (subs : Array CardSubtype) : Condition :=
  .exists (.inZones .battlefield (.all #[.hasType .land, anySubtypePred subs, .controlledBy .you]))

/-- Condition: you control a legendary creature. -/
def condControlLegendaryCreature : Condition :=
  .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))

/-- Condition: you control a planeswalker. -/
def condControlPlaneswalker : Condition :=
  .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you]))

/-- Condition: you control a commander. -/
def condControlCommander : Condition :=
  .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you]))

/-- Condition: you control `n` or more basic lands. -/
def condControlNBasicLands (n : Nat) : Condition :=
  .cmp .ge (countBf (.all #[.hasSupertype .basic, .hasType .land, .controlledBy .you])) (.const n)

/-- Condition: an opponent has `n` or more poison counters (Corrupted: `n = 3`). -/
def condOpponentPoisonAtLeast (n : Nat) : Condition :=
  .playerPred (.matching .opponent (.metric .poisonCounters .ge (.const n))) .any

/-- Condition: you've scried or surveilled this turn. -/
def condScriedOrSurveilledThisTurn : Condition :=
  .any #[.turnHistory (.scriedThisTurn .you), .turnHistory (.surveilledThisTurn .you)]

/-- Condition: a creature died this turn. -/
def condCreatureDiedThisTurn : Condition :=
  .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature)))

/-- Condition: you've cast a noncreature spell this turn. -/
def condCastNoncreatureThisTurn : Condition :=
  .turnHistory (.eventOccurredThisTurn .you (.castSpell (.not (.hasType .creature))))

/-- Condition: an opponent has cast a spell this turn. -/
def condOpponentCastSpellThisTurn : Condition :=
  .turnHistory (.eventOccurredThisTurn .opponent (.castSpell .anyObject))

/-- Condition: an opponent was dealt noncombat damage this turn. -/
def condOpponentDealtNoncombatDamageThisTurn : Condition :=
  .turnHistory (.eventOccurredThisTurn .opponent (.dealtDamage false true))

/-- Condition: this spell targets a creature matching `pred`. -/
def condTargetsCreature (pred : ObjectPred) : Condition :=
  .all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, pred])]

/-- Condition: there are `n` or more lore counters among Sagas you control. -/
def condSagaLoreCountersAtLeast (n : Nat) : Condition :=
  .cmp .ge
    (.aggregate .sum (.counterCount (some .lore))
      (.inZones .battlefield (.all #[.hasSubtype (.literal .saga), .controlledBy .you])))
    (.const n)

/-- Condition: this permanent has a counter of kind `k` on it. -/
def condSelfHasCounter (k : CounterKind) : Condition :=
  .forAll .this (.counterCount (some k) .ge (.const 1))

/-! ### 7. Canonical CR-Semantic Smart Constructors -/

/-- `This creature can't be blocked.` (CR 509.1b). -/
def cantBeBlocked : StaticAbility :=
  .ruleModifying none (.combat (.cantBeBlocked .self))

/-- `This creature can't block.` (CR 509.1b). -/
def cantBlock : StaticAbility :=
  .ruleModifying none (.combat (.cantBlock .self none))

/-- `This creature can't be blocked by more than N creature(s).` -/
def cantBeBlockedByMoreThan (n : Nat) : StaticAbility :=
  .ruleModifying none (.combat (.maxBlockers .self n))

/-- `This creature can't be blocked if its power is N or less.` -/
def cantBeBlockedIfPowerAtMost (n : Int) : StaticAbility :=
  .ruleModifying (some (.forAll .this (.stat .power .le (.const n)))) (.combat (.cantBeBlocked .self))

/-- `This creature attacks each combat if able.` -/
def attacksEachCombatIfAble : StaticAbility :=
  .ruleModifying none (.combat (.attacksEachCombatIfAble .self))

/-- `If this creature's power is negative, it assigns combat damage as though its power were positive.` -/
def negativePowerAssignsAsPositive : StaticAbility :=
  .ruleModifying none (.combat (.assignNegativePowerAsPositive .self))

/-- `Other <subtypes> creatures you control get +P/+T.` -/
def otherCreaturesGet (subtypes : Array CardSubtype) (power toughness : Int) : StaticAbility :=
  .continuous none (scopeOtherCreaturesOfSubtypesYouControl subtypes)
    (.modifyPT (.const power) (.const toughness))

/-- `As long as you've put one or more +1/+1 counters on this creature this turn, it has flying.` -/
def flyingIfPlusOneThisTurn : StaticAbility :=
  .continuous
    (some (.forAll .this (.history (.receivedCounterThisTurn (some .plusOnePlusOne) (some .you)))))
    scopeSelf (.grantKeywords #[Keyword.flying])

/-- `As long as there are N or more lore counters among Sagas you control, this has hexproof and indestructible.` -/
def hexproofIndestructibleIfLore (n : Nat) : StaticAbility :=
  .continuous (some (condSagaLoreCountersAtLeast n)) scopeSelf
    (.grantKeywords #[Keyword.hexproof, Keyword.indestructible])

/-- `Corrupted — As long as an opponent has three or more poison counters, creatures you control with toxic have lifelink.` -/
def corruptedToxicLifelink : StaticAbility :=
  .continuous (some (condOpponentPoisonAtLeast 3))
    { zones := .battlefield
      pred := .all #[.hasType .creature, .controlledBy .you, .hasKeyword (.param .toxic)] }
    (.grantKeywords #[Keyword.lifelink])

/-- `You and creatures you control have protection from the chosen card type.` -/
def protectionFromChosenCardType : StaticAbility :=
  .continuous none scopeCreaturesYouControl
    (.all #[.grantKeywords #[.protection .chosenCardType],
            .applyRule (.player (.protectionFrom .you .chosenCardType))])

/-- `Equipped creature gets +P/+T.` -/
def equippedCreatureGets (power toughness : Int) : StaticAbility :=
  .continuous none scopeEquippedCreature (.modifyPT (.const power) (.const toughness))

/-- `Creatures you control have "{T}: Add one mana of any color."` -/
def grantCreaturesTapAddAnyColor : StaticAbility :=
  .continuous none scopeCreaturesYouControl
    (.grantActivated #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) CostSpec.tapOnly])

/-- `Lands you control have "{T}: Add one mana of any color."` -/
def grantLandsTapAnyColor : StaticAbility :=
  .continuous none scopeLandsYouControl
    (.grantActivated #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) CostSpec.tapOnly])

/-- `Instant and sorcery spells you control have split second.` (CR 702.61). -/
def instantSorcerySplitSecond : StaticAbility :=
  .continuous none scopeInstantSorcerySpellsYouControl (.grantKeywords #[Keyword.splitSecond])

/-- `Noncreature spells you cast have improvise.` (CR 702.126). -/
def noncreatureSpellsHaveImprovise : StaticAbility :=
  .continuous none scopeNoncreatureSpellsYouControl (.grantKeywords #[Keyword.improvise])

/-- Dynamic Layer 7c: `This creature gets +N/+0 for each Mountain you control.` -/
def powerPerMountain (n : Nat) : StaticAbility :=
  let cnt := countBf (.all #[.hasSubtype (.literal .mountain), .controlledBy .you])
  .continuous none scopeSelf (.modifyPT (scaledValue n cnt) (.const 0))

/-- Dynamic Layer 7c: `This creature gets +1/+1 for each unspent mana you have.` -/
def powerPerUnspentMana : StaticAbility :=
  let v := ValueExpr.playerMetric .unspentMana .you
  .continuous none scopeSelf (.modifyPT v v)

/-- Dynamic Layer 7c: `This creature gets +2/+0 for every seven cards in your graveyard.` -/
def powerPerSevenInGraveyard : StaticAbility :=
  let v : ValueExpr :=
    .binary .mul (.const 2) (.binary .divFloor (.playerMetric .graveyardSize .you) (.const 7))
  .continuous none scopeSelf (.modifyPT v (.const 0))

/-- Dynamic Layer 7c: `This creature gets +P/+0 for each graveyard with seven or more cards in it.` -/
def powerPerFatGraveyard (power : Int) : StaticAbility :=
  let cnt : ValueExpr :=
    .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7)))
  .continuous none scopeSelf (.modifyPT (scaledValue power cnt) (.const 0))

/-- Dynamic Layer 7c: `This creature gets +1/+0 for each creature and planeswalker card in your graveyard.` -/
def powerPerCreatureAndPlaneswalkerCard : StaticAbility :=
  let cnt : ValueExpr :=
    .aggregate .count .one
      (.inZones .yourGraveyard (.all #[.isCard, .any #[.hasType .creature, .hasType .planeswalker]]))
  .continuous none scopeSelf (.modifyPT cnt (.const 0))

-- Characteristic-defining abilities (CR 604.3)

def powerToughnessEqualLandsYouControl : StaticAbility :=
  let n := countBf (.all #[.hasType .land, .controlledBy .you])
  .characteristicDefining (.setPT (some n) (some n))

def ptEqualGraveyardCardTypes : StaticAbility :=
  let n : ValueExpr := .cardTypeCount (.inZones .anyGraveyard .isCard)
  .characteristicDefining (.setPT (some n) (some (.binary .add n (.const 1))))

-- Player, Play, Trigger, and Game rule-modifying statics

def extraLandIfOtherSubtype (sub : CardSubtype) : StaticAbility :=
  .ruleModifying (some (condControlOtherSubtype sub)) (.player (.additionalLands .you 1))

def opponentsCantGainLife : StaticAbility :=
  .ruleModifying none (.player (.cantGainLife .opponent))

def cantLoseAndOpponentsCantWin : StaticAbility :=
  .ruleModifying none (.all #[.player (.cantLoseGame .you), .player (.cantWinGame .opponent)])

def opponentsCantCastOnYourTurn : StaticAbility :=
  .ruleModifying (some .isYourTurn) (.player (.cantCastSpells .opponent .anyObject))

def chosenNameSpellsCantBeCast : StaticAbility :=
  .ruleModifying none (.player (.cantCastSpells .any (.named .chosenOnSource)))

def activateCreaturesAsThoughHaste : StaticAbility :=
  .ruleModifying none (.player (.activateAsThoughHaste .you scopeCreaturesYouControl))

def extraPowerUpActivation : StaticAbility :=
  .ruleModifying none (.player (.extraAbilityActivation .powerUp scopePermanentsYouControl 1))

def mayLookAtTopAnytime : StaticAbility :=
  .ruleModifying none (.play (.lookAtTopOfLibrary .you))

def mayCastCreaturesFromTop : StaticAbility :=
  .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature)))

def mayPlayLandsFromTop : StaticAbility :=
  .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .land) (landsAllowed := true)))

def mayPlayLandsFromGraveyard : StaticAbility :=
  .ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .land) (landsAllowed := true)))

def castExiledWithSevenInGraveyard : StaticAbility :=
  .ruleModifying (some (condGraveyardAtLeast 7))
    (.play (.mayPlayFrom .you .exile .anyObject (linkedExile := true) (castAnyColorMana := true)))

def castFromHandFreeUpToCreatures : StaticAbility :=
  let nCreatures := countBf (.all #[.hasType .creature, .controlledBy .you])
  .ruleModifying none
    (.play (.mayPlayFrom .you .hand (.stat .manaValue .le nCreatures) (freeCast := true)))

def firstCreatureHasFlash : StaticAbility :=
  .ruleModifying none (.play (.castAsThoughFlash .you (.hasType .creature) (nthEachTurn? := some 1)))

def spellCantBeCountered : StaticAbility :=
  .ruleModifying none (.play (.spellCantBeCountered none))

def mayBeginOnBattlefield : StaticAbility :=
  .ruleModifying none (.play .mayBeginOnBattlefield)

def canBeCommander : StaticAbility :=
  .ruleModifying none (.play .canBeCommander)

def enteringArtifactsCreaturesDontTrigger : StaticAbility :=
  .ruleModifying none
    (.trigger (.suppressEnteringTriggers { zones := .battlefield
                                           pred := .any #[.hasType .artifact, .hasType .creature] }))

def noSpellsOrAbilitiesDuringCombat : StaticAbility :=
  .ruleModifying none (.game (.lockNonManaDuringPhase .combat .any))

def planeswalkersSurviveZeroLoyalty : StaticAbility :=
  .ruleModifying none (.game (.planeswalkersSurviveZeroLoyalty scopePlaneswalkersYouControl))

def creaturesCantGetMinusCounters : StaticAbility :=
  .ruleModifying none (.game (.cantHaveCountersPutOn scopeCreaturesYouControl (some .minusOneMinusOne)))

-- Cost modifiers (CR 601.2f / 602.2b)

def costReductionIfCreatureDied (n : Nat) : StaticAbility :=
  .costModifier (some condCreatureDiedThisTurn) .thisSpell (.reduceGeneric (.const n))

def costReductionIfTargetDamaged (n : Nat) : StaticAbility :=
  .costModifier (some (condTargetsCreature (.history .wasDealtDamageThisTurn))) .thisSpell (.reduceGeneric (.const n))

def costReductionIfTargetTapped (n : Nat) : StaticAbility :=
  .costModifier (some (condTargetsCreature (.tapped true))) .thisSpell (.reduceGeneric (.const n))

def costReductionIfTargetAttackingNontoken (n : Nat) : StaticAbility :=
  .costModifier (some (condTargetsCreature (.all #[.combatRole .attacking, .isToken false])))
    .thisSpell (.reduceGeneric (.const n))

def costReductionIfTargetAttacking (n : Nat) : StaticAbility :=
  .costModifier (some (condTargetsCreature (.combatRole .attacking))) .thisSpell (.reduceGeneric (.const n))

def costReductionEqualFlyingPower : StaticAbility :=
  let v : ValueExpr :=
    .aggregate .sum (.stat .power)
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .hasKeyword (.simple .flying)]))
  .costModifier none .thisSpell (.reduceGeneric v)

def costReductionGreatestPower : StaticAbility :=
  let v : ValueExpr :=
    .aggregate .max (.stat .power)
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
  .costModifier none .thisSpell (.reduceGeneric v)

def costReductionGreatestToughness : StaticAbility :=
  let v : ValueExpr :=
    .aggregate .max (.stat .toughness)
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
  .costModifier none .thisSpell (.reduceGeneric v)

def costReductionEqualOppArtifacts : StaticAbility :=
  .costModifier none .thisSpell (.reduceGeneric (.maxControlled .opponent (.hasType .artifact)))

def costsLessIfCastNoncreature (n : Nat := 2) : StaticAbility :=
  .costModifier (some condCastNoncreatureThisTurn) .thisSpell (.reduceGeneric (.const n))

def freeCastIfControlCommander : StaticAbility :=
  .costModifier (some condControlCommander) .thisSpell .alternativeFree

def firstCreatureCostsLess (n : Nat) : StaticAbility :=
  .costModifier none (.spells .you (.hasType .creature) (nthEachTurn? := some 1)) (.reduceGeneric (.const n))

def costReductionNotFromHand (n : Nat) : StaticAbility :=
  .costModifier none (.spells .you .anyObject (notFromZone? := some .hand)) (.reduceGeneric (.const n))

def eminenceSubtypeSpellsCostLess (sub : CardSubtype) (n : Nat) : StaticAbility :=
  .costModifier none
    (.spells .you (.all #[.otherThan .this, .hasSubtype (.literal sub)])
      (activeZones := #[.battlefield, .command]))
    (.reduceGeneric (.const n))

def instantSorceryCostReductionEqualEquippedPower : StaticAbility :=
  .costModifier none
    (.spells .you (.any #[.hasType .instant, .hasType .sorcery]))
    (.reduceGeneric (.objectStat .power .attachedHost))

def instantSorceryCostLessEqualPower : StaticAbility :=
  .costModifier none
    (.spells .you (.all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .ge (.const 4)]))
    (.reduceGeneric (.objectStat .power .this))

def equipAbilitiesTargetingThisCostLess (n : Nat) : StaticAbility :=
  .costModifier none
    (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .anyObject }
      (targetPred? := some (.sameAs .this)))
    (.reduceGeneric (.const n))

def firstEquipFreeIfEnduringStory : StaticAbility :=
  .costModifier (some condEnduringStory)
    (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .anyObject }
      (nthEachTurn? := some 1))
    .alternativeFree

-- Replacement & prevention statics (CR 614 / 615)

def entersTapped : StaticAbility :=
  .replacement none (.entersTapped .self none)

/-- CR 614.1c / 701.27j / 701.28h: This double-faced permanent enters transformed/converted. -/
def entersBackFaceUp : StaticAbility :=
  .replacement none (.entersBackFaceUp .self)

def entersTappedUnless (cond : Condition) : StaticAbility :=
  .replacement none (.entersTapped .self (some cond))

def entersTappedUnlessPayLife (n : Nat) : StaticAbility :=
  .replacement none (.entersTappedUnlessPay (CostSpec.ofItems #[.payLife (.const n)]))

def entersTappedUnlessBehold (sub : CardSubtype) : StaticAbility :=
  .replacement none (.entersTappedUnlessPay (CostSpec.ofItems #[.behold sub]))

def entersTappedChooseColor : StaticAbility :=
  .replacement none (.all #[.entersTapped .self none, .asEntersChoose .color])

def entersWithCounters (kind : CounterKind) (count : ValueExpr) : StaticAbility :=
  .replacement none (.entersWithCounters .self kind count false)

def entersWithPlusOneCounters (n : Nat) : StaticAbility :=
  entersWithCounters .plusOnePlusOne (.const n)

def entersWithXPlusOne : StaticAbility :=
  entersWithCounters .plusOnePlusOne .chosenX

def entersWithIndestructibleCounter : StaticAbility :=
  entersWithCounters .indestructible (.const 1)

def entersWithShield (n : Nat) : StaticAbility :=
  entersWithCounters .shield (.const n)

def entersWithHopePerCreature : StaticAbility :=
  entersWithCounters .hope (countBf (.all #[.hasType .creature, .controlledBy .you]))

def othersEnterWithPlusOneEqualToughness : StaticAbility :=
  .replacement none
    (.entersWithCounters (.matching scopeOtherCreaturesYouControl) .plusOnePlusOne
      (.objectStat .toughness .this) true)

def entersPrepared : StaticAbility :=
  .replacement none (.entersWithDesignation .prepared)

def asEntersChooseCreatureType : StaticAbility :=
  .replacement none (.asEntersChoose .creatureType)

def asEntersChooseOddEven : StaticAbility :=
  .replacement none (.asEntersChoose .oddOrEven)

def asEntersChooseCardType : StaticAbility :=
  .replacement none (.asEntersChoose .cardType)

def asEntersChooseNonlandCardName : StaticAbility :=
  .replacement none (.asEntersChoose .nonlandCardName)

def asEntersChooseNamedAnchors (options : Array String) : StaticAbility :=
  .replacement none (.asEntersChoose (.namedAnchors options))

def asEntersMayCopyCreatureHasteUntilEot : StaticAbility :=
  .replacement none
    (.asEntersMayCopy { zones := .battlefield, pred := .hasType .creature }
      .untilEndOfTurn #[.addKeywords #[Keyword.haste]])

def exileOpponentsDyingCreatures : StaticAbility :=
  .replacement none (.exileInsteadOfDying scopeOpponentsCreatures none)

def tokenDoubling : StaticAbility :=
  .replacement none (.multiplyTokens .you 2)

def foodAlsoCreatesTreasure : StaticAbility :=
  .replacement none (.extraTokenWith .you (.hasSubtype (.literal .food)) .treasure 1)

def artifactTokensBecomeDragons : StaticAbility :=
  .replacement none (.replaceTokens .you (.hasType .artifact) .dragon55flying)

def drawTwoExceptFirstDrawStep : StaticAbility :=
  .replacement none (.extraDraw .you 2 true)

def extraDrawOnConnive : StaticAbility :=
  .replacement none (.extraDrawOnConnive .you scopeCreaturesYouControl 1)

def extraPlusOneCounter : StaticAbility :=
  .replacement none (.modifyCountersPut scopeCreaturesYouControl (some .plusOnePlusOne) none 1)

def extraCounterOnPermanents : StaticAbility :=
  .replacement none (.modifyCountersPut scopePermanentsYouControl none (some .you) 1)

def preventAllDamageToThis : StaticAbility :=
  .replacement none (.preventDamage .self none)

def noncombatDamagePlusOne : StaticAbility :=
  .replacement none
    (.modifyDamage scopePermanentsYouControl true recipientOppOrOppPermanent 1 (.const 1))

def noncombatDamagePlusSourcePower : StaticAbility :=
  .replacement none
    (.modifyDamage scopePermanentsYouControl true recipientOppOrOppPermanent 1 (.objectStat .power .this))

def equippedDealsDoubleDamage : StaticAbility :=
  .replacement none (.modifyDamage scopeEquippedCreature false .any 2 (.const 0))

def healOtherDamageWhenDealt : StaticAbility :=
  .replacement none (.healOtherDamageWhenDealt .self)

def unspentManaBecomesColorless : StaticAbility :=
  .replacement none (.unspentManaBecomesColorless .you)

-- Aura Enchant restrictions (CR 303.4a)

/-- `Enchant artifact or non-Aura enchantment` (CR 303.4a). -/
def enchantArtifactOrNonAuraEnchantment : StaticAbility :=
  .enchantRestriction {
    domain := .object .battlefield (.any #[
      .hasType .artifact,
      .all #[.not (.hasSubtype (.literal .aura)), .hasType .enchantment]
    ])
  }

/-- `Enchant creature you control` (CR 303.4a). -/
def enchantCreatureYouControl : StaticAbility :=
  .enchantRestriction {
    domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
  }

/-! ### 8. Structural Predicates & Projections -/

/-- True when `ab` is a power/toughness characteristic-defining ability (CR 604.3 / 707.9d). -/
def isPTDefiningCDA : StaticAbility → Bool
  | .characteristicDefining (.setPT _ _) => true
  | _ => false

/-- True when `ab` is a color characteristic-defining ability (CR 604.3 / 707.9d). -/
def isColorDefiningCDA : StaticAbility → Bool
  | .characteristicDefining (.setColors _) => true
  | _ => false

/-- True when `ab` is unconditional self `"can't be blocked"` (CR 509.1b). -/
def isCantBeBlocked : StaticAbility → Bool
  | .ruleModifying none (.combat (.cantBeBlocked .self)) => true
  | _ => false

/-- Enchant target slot if `ab` is an Aura `enchantRestriction` (CR 303.4a). -/
def enchantRestriction? : StaticAbility → Option TargetSlot
  | .enchantRestriction slot => some slot
  | _ => none

/-- True when `ab` contains a `StaticReplacementSpec` matching `p`. -/
def anyReplacement (ab : StaticAbility) (p : Option Condition → StaticReplacementSpec → Bool) : Bool :=
  match ab with
  | .replacement cond? spec => spec.flatten.any (p cond?)
  | _ => false

/-- Zero-allocation variant of `anyReplacement` for condition-independent leaf predicates. -/
def anyReplacementLeaf (ab : StaticAbility) (p : StaticReplacementSpec → Bool) : Bool :=
  match ab with
  | .replacement _ spec => spec.anyLeaf p
  | _ => false

/-- Zero-allocation predicate check across all leaf `ContinuousModification`s inside nested `.all`. -/
private def contModAnyLeaf (p : ContinuousModification → Bool) : ContinuousModification → Bool
  | .all ms => ms.attach.any (fun ⟨m, _⟩ => contModAnyLeaf p m)
  | m => p m
termination_by m => sizeOf m

/-- Zero-allocation variant of `anyRule` for condition- and scope-independent leaf predicates. -/
def anyRuleLeaf (ab : StaticAbility) (p : RuleModification → Bool) : Bool :=
  match ab with
  | .ruleModifying _ rule => rule.anyLeaf p
  | .continuous _ _ mod =>
    contModAnyLeaf (fun
      | .applyRule r => r.anyLeaf p
      | _ => false) mod
  | _ => false

/-- Fold over every `RuleModification` inside `ab`, passing the enclosing
`Option ObjectFilter` scope (`none` for `.ruleModifying`, `some sc` for `.continuous`). -/
def foldRulesWithScope {α : Type} (ab : StaticAbility) (init : α)
    (f : α → Option Condition → Option ObjectFilter → RuleModification → α) : α :=
  match ab with
  | .ruleModifying cond? rule => rule.flatten.foldl (fun acc r => f acc cond? none r) init
  | .continuous cond? sc mod =>
    mod.flatten.foldl (fun acc m =>
      match m with
      | .applyRule r => r.flatten.foldl (fun a x => f a cond? (some sc) x) acc
      | _ => acc) init
  | _ => init

/-- True when `ab` contains a `RuleModification` matching `p`, passing the enclosing
`Option ObjectFilter` scope (`none` for `.ruleModifying`, `some sc` for `.continuous`). -/
def anyRuleWithScope (ab : StaticAbility)
    (p : Option Condition → Option ObjectFilter → RuleModification → Bool) : Bool :=
  match ab with
  | .ruleModifying cond? rule => rule.flatten.any (p cond? none)
  | .continuous cond? sc mod =>
    mod.flatten.any fun
      | .applyRule r => r.flatten.any (p cond? (some sc))
      | _ => false
  | _ => false

/-- True when `ab` contains a `RuleModification` matching `p` (ignoring any enclosing
`.continuous` object scope; use `anyRuleWithScope` or `Game.ruleScopeMatches` for
`StaticSubject`-bearing object rules). -/
def anyRule (ab : StaticAbility) (p : Option Condition → RuleModification → Bool) : Bool :=
  ab.anyRuleWithScope fun cond? _ r => p cond? r

/-- True when `scope` is the canonical self filter. -/
def isScopeSelf (sc : ObjectFilter) : Bool :=
  match sc with
  | { zones := { zones := #[.battlefield], owner := .any }, pred := .sameAs .this } => true
  | _ => false

/-- True when every modification in `mod` is representable by a CR 722.2 Station striation
(`N+ | [P/T] <abilities>`). -/
def isStationStriationMod (mod : ContinuousModification) : Bool :=
  let flat := mod.flatten
  let hasAddCreature := flat.any fun
    | .modifyTypes tm =>
      (tm.mode == .add || tm.mode == .addDedup) && tm.types == #[.creature] &&
      tm.subtypes.isEmpty && tm.supertypes.isEmpty
    | _ => false
  let ptCount := flat.foldl (fun n m =>
    match m with
    | .setBasePT (some (.const _)) (some (.const _)) => n + 1
    | _ => n) 0
  !flat.isEmpty && ptCount ≤ 1 &&
  flat.all fun
    | .modifyTypes tm =>
      ptCount == 1 && (tm.mode == .add || tm.mode == .addDedup) && tm.types == #[.creature] &&
      tm.subtypes.isEmpty && tm.supertypes.isEmpty
    | .setBasePT (some (.const _)) (some (.const _)) => hasAddCreature
    | .grantKeywords _ | .grantActivated _ | .grantTriggered _ | .grantStatic _ => true
    | _ => false

/-- Extract `(threshold, mod)` if `ab` is a CR 722.2 Station symbol static ability
(`As long as this permanent has N or more charge counters on it, ...`). -/
def stationStriation? : StaticAbility → Option (Nat × ContinuousModification)
  | .continuous (some (.cmp .ge (.counterCount (some .charge) .this) (.const n))) sc mod =>
    if sc == scopeSelf && n > 0 && isStationStriationMod mod then some (n.toNat, mod) else none
  | _ => none

/-- True when `ab` is a CR 722.2 Station symbol static ability (`N+ | ...`). -/
def isStationStriation (ab : StaticAbility) : Bool :=
  ab.stationStriation?.isSome

/-- True when `scope` is the canonical equipped-creature filter. -/
def isScopeEquippedCreature (sc : ObjectFilter) : Bool :=
  match sc with
  | { zones := { zones := #[.battlefield], owner := .any }
      pred := .all #[.hasType .creature, .hasAttachment {
        zones := { zones := #[.battlefield], owner := .any }
        pred := .all #[.sameAs .this, .hasSubtype (.literal s)] }] } =>
    s == .equipment
  | _ => false

/-- True when `scope` is the canonical fortified-land filter (CR 301.6). -/
def isScopeFortifiedLand (sc : ObjectFilter) : Bool :=
  match sc with
  | { zones := { zones := #[.battlefield], owner := .any }
      pred := .all #[.hasType .land, .hasAttachment {
        zones := { zones := #[.battlefield], owner := .any }
        pred := .all #[.sameAs .this, .hasSubtype (.literal s)] }] } =>
    s == .fortification
  | _ => false

/-- True when `scope` is the canonical enchanted-creature filter. -/
def isScopeEnchantedCreature (sc : ObjectFilter) : Bool :=
  match sc with
  | { zones := { zones := #[.battlefield], owner := .any }
      pred := .all #[.hasType .creature, .hasAttachment {
        zones := { zones := #[.battlefield], owner := .any }
        pred := .all #[.sameAs .this, .hasSubtype (.literal s)] }] } =>
    s == .aura
  | _ => false

/-- True when `scope` is the canonical enchanted-permanent filter. -/
def isScopeEnchantedPermanent (sc : ObjectFilter) : Bool :=
  match sc with
  | { zones := { zones := #[.battlefield], owner := .any }
      pred := .hasAttachment {
        zones := { zones := #[.battlefield], owner := .any }
        pred := .all #[.sameAs .this, .hasSubtype (.literal s)] } } =>
    s == .aura
  | _ => false

/-- True when `scope` targets the attached host of an Aura, Equipment, or Fortification. -/
def isAttachedHostScope (sc : ObjectFilter) : Bool :=
  isScopeEquippedCreature sc || isScopeFortifiedLand sc ||
    isScopeEnchantedCreature sc || isScopeEnchantedPermanent sc

end StaticAbility

end Mtg.Engine
