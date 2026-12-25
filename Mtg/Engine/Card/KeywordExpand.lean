import Mtg.Engine.Card.ActivatedAbility
import Mtg.Engine.Card.StaticAbility
import Mtg.Engine.Card.TriggeredAbility

/-!
# Keyword Expansion (CR 702.1)

Pure projection `KeywordAbility.expand : KeywordAbility → ExpandedKeyword`
translating every CR 702 keyword ability directly into the unified Phase-8
`ActivatedAbility`, `TriggeredAbility`, `StaticAbility`, `SpecialActionSpec`,
`AdditionalCostSpec`, `AlternativeCostSpec`, and `Instruction` AST anchored to
the 6 November 2026 Comprehensive Rules:

- Intrinsic `ActivatedAbility`s: Equip (CR 702.6a), Cycling / Typecycling
  (CR 702.29a,e), Transmute (CR 702.53a–b), Transfigure (CR 702.71a), Reinforce
  (CR 702.77a–b), Scavenge (CR 702.97a), Outlast (CR 702.107a), Crew (CR 702.122a).
- Special actions (`SpecialActionSpec`, CR 116.2b): Morph's turn-face-up
  special action (CR 702.37e — kept distinct from `ActivatedAbility` so
  Split second CR 702.61b does not forbid it).
- Intrinsic `TriggeredAbility`s: Prowess (CR 702.108a), Exalted (CR 702.83a),
  Decayed's attack trigger scheduling an end-of-combat delayed sacrifice
  (CR 702.147a / 603.7 / 511.2), Ward (CR 702.21a), Cascade (CR 702.85a),
  Myriad (CR 702.116a), Undying (CR 702.93a), Extort (CR 702.101a),
  Impending's intervening-if end-step trigger (CR 702.176a / 603.4), and
  Gift's intervening-if permanent ETB trigger (CR 702.174b / 603.4).
- Intrinsic `StaticAbility`s: Changeling CDA (CR 702.73a), Decayed `"can't
  block"` (CR 702.147a), Affinity (CR 702.41a), Ascend (CR 702.131b), Storied,
  Flashback's leave-the-stack exile replacement (CR 702.34a), Impending's ETB
  time counters and Layer-4 noncreature static (CR 702.176a), and Sneak's ETB
  tapped-and-attacking same-defender modification (CR 702.190b / 506.2 / 506.3a).
- Alternative and additional casting costs (`AlternativeCostSpec` /
  `AdditionalCostSpec`): Morph's `{3}` face-down alternative cast (CR 702.37a/c),
  Flashback (CR 702.34a), Impending (CR 702.176a), Sneak (CR 702.190a), Kicker
  (CR 702.33a), Teamwork (CR 702.194a), and Gift (CR 702.174a).
- Prepended instant/sorcery spell `Instruction`s: Gift (CR 702.174b/j),
  Ascend (CR 702.131a), and Storied.
-/

namespace Mtg.Engine

/-- A keyword-generated special action (CR 116.2b,f). Kept distinct from
`ActivatedAbility` so Split second (CR 702.61b) never forbids it. -/
inductive SpecialActionSpec where
  /-- Morph turn-face-up special action (CR 702.37e / 116.2b): reveal the
  printed morph cost, pay `cost`, and turn the face-down permanent face up. -/
  | turnFaceUp (cost : CostSpec)
  /-- Suspend from hand special action (CR 702.62a / 116.2f): pay `cost` and
  exile the card from your hand with `counters` time counters on it. -/
  | suspendFromHand (counters : Nat) (cost : CostSpec)
  /-- Foretell from hand special action (CR 702.143a / 116.2h): during your turn,
  pay `{2}` and exile this card from your hand face down; cast on a later turn for `cost`. -/
  | foretellFromHand (cost : CostSpec)
  /-- Companion special action (CR 702.139a / 116.2g): once per game as a sorcery,
  pay `{3}` to put your revealed companion from outside the game into your hand. -/
  | companionToHand (req : CompanionRequirement)
  /-- Plot from hand special action (CR 702.170a / 116.2k): during your main phase while the
  stack is empty, pay `cost` and exile this card face up from your hand; it becomes plotted. -/
  | plotFromHand (cost : CostSpec)
deriving Inhabited, BEq, HasTextChange

/-- Result of expanding one or more `KeywordAbility` values directly into unified
Phase-8 CR 113.3 abilities, special actions, costs, and prepended spell
`Instruction`s. -/
structure ExpandedKeyword where
  activatedAbilities : Array ActivatedAbility := #[]
  triggeredAbilities : Array TriggeredAbility := #[]
  staticAbilities : Array StaticAbility := #[]
  specialActions : Array SpecialActionSpec := #[]
  additionalCosts : Array AdditionalCostSpec := #[]
  alternativeCosts : Array AlternativeCostSpec := #[]
  spellInstructions : Array Instruction := #[]
deriving Inhabited, BEq

namespace ExpandedKeyword

def empty : ExpandedKeyword := {}

def merge (a b : ExpandedKeyword) : ExpandedKeyword :=
  { activatedAbilities := a.activatedAbilities ++ b.activatedAbilities
    triggeredAbilities := a.triggeredAbilities ++ b.triggeredAbilities
    staticAbilities := a.staticAbilities ++ b.staticAbilities
    specialActions := a.specialActions ++ b.specialActions
    additionalCosts := a.additionalCosts ++ b.additionalCosts
    alternativeCosts := a.alternativeCosts ++ b.alternativeCosts
    spellInstructions := a.spellInstructions ++ b.spellInstructions }

def mergeAll (xs : Array ExpandedKeyword) : ExpandedKeyword :=
  xs.foldl merge empty

/-- True when this expansion introduces an unconditional `"can't block"` restriction
(Decayed CR 702.147a). Conditional `"can't block"` restrictions (such as Unleash CR 702.98a)
return `false`. -/
def hasCantBlock (e : ExpandedKeyword) : Bool :=
  e.staticAbilities.any fun ab =>
    ab.anyRule fun cond? r =>
      match cond?, r with
      | none, .combat (.cantBlock .self none) => true
      | _, _ => false

/-- True when this expansion introduces the Changeling Layer-4 CDA (CR 702.73a). -/
def hasChangelingCda (e : ExpandedKeyword) : Bool :=
  e.staticAbilities.any fun
    | .characteristicDefining .allCreatureTypes => true
    | _ => false

end ExpandedKeyword

namespace KeywordAbility

/-- CR 702.131a–b: You control ten or more permanents. -/
def condAscendTenPermanents : Condition :=
  .cmp .ge (.aggregate .count .one (.inZones .battlefield (.controlledBy .you))) (.const 10)

/-- HOB Storied: You control three or more storied (historic) permanents. -/
def condStoriedThreePermanents : Condition :=
  .cmp .ge
    (.aggregate .count .one (.inZones .battlefield (.all #[.controlledBy .you, ObjectPred.storied])))
    (.const 3)

/-- CR 702.152a: Triggered ability granted by Blitz's battlefield static
("When this permanent is put into a graveyard from the battlefield, draw a card."). -/
def blitzDiesDrawTrigger : TriggeredAbility :=
  { word := .when
    pattern := .zoneChange (.sameAs .this) .battlefield .graveyard
    effect := { body := .player (.drawCards .you (.const 1)) } }

/-- CR 702.39a: Target domain for Provoke (`"target creature defending player controls"`). -/
def provokeTargetDomain : TargetDomain :=
  .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer])

/-- CR 702.39a: Triggered ability represented by Provoke:
`"Whenever this creature attacks, you may choose to have target creature defending player controls
block this creature this combat if able. If you do, untap that creature."` -/
def provokeTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := .attacks (.sameAs .this)
    effect := {
      targets := TargetSpec.ofDomain provokeTargetDomain
      body := .optional .you none
        (.seq #[
          .installEffect (.applyRule .untilEndOfCombat
            (.combat (.mustBlockObject
              (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))),
          .permanent (.setTapped (.target 0) false)
        ])
        .noop } }

/-- CR 702.59a: Return-to-hand instruction executed when the player pays Recover's cost
(`"return this card from your graveyard to your hand"`). -/
def recoverReturnInstr : Instruction :=
  .moveZone (.inZones .yourGraveyard (.sameAs .this)) (.hand .owner) .returnToHand {}

/-- CR 702.59a: Fallback exile instruction executed when the player declines or cannot pay
Recover's cost (`"Otherwise, exile this card."`). -/
def recoverExileInstr : Instruction :=
  .moveZone (.inZones .yourGraveyard (.sameAs .this)) .exile .exile {}

/-- CR 702.59a: Optional resolution body of `Recover [cost]`:
`"you may pay [cost]. If you do, return this card from your graveyard to your hand. Otherwise,
exile this card."` -/
def recoverBody (cost : CostSpec) : Instruction :=
  .optional .you (some cost) recoverReturnInstr recoverExileInstr

/-- CR 702.59a: Graveyard-only triggered ability represented by `Recover [cost]`:
`"When a creature is put into your graveyard from the battlefield, you may pay [cost]. If you do,
return this card from your graveyard to your hand. Otherwise, exile this card."` -/
def recoverTrigger (cost : CostSpec) : TriggeredAbility :=
  { word := .when
    pattern := .zoneChange (.hasType .creature) .battlefield .yourGraveyard
    activeZones := #[.graveyard]
    effect := { body := recoverBody cost } }

/-- CR 702.176a: This permanent's impending cost was paid and it has a time counter on it. -/
def condImpendingActive : Condition :=
  .all #[.castPred (.impendingPaid .this), .cmp .ge (.counterCount (some .time) .this) (.const 1)]

/-- CR 702.161a: Layer 4 type-adding modification for Living metal
(`"artifact creature in addition to its other types"`). -/
def livingMetalTypeMod : TypeSetMod :=
  { mode := .add, types := #[.artifact, .creature] }

/-- CR 702.125a: Spell cost-reduction static ability for Undaunted
(`"This spell costs {1} less to cast for each opponent you have."`). -/
def undauntedCostMod : StaticAbility :=
  .costModifier none .thisSpell (.reduceGeneric (.playerMetric .opponentsCount .you))

/-- CR 702.41a: Spell cost-reduction static ability for Affinity
(`"This spell costs {1} less to cast for each [text] you control."`). -/
def affinityCostMod (forWhat : ObjectFilter) : StaticAbility :=
  .costModifier none .thisSpell
    (.reduceGeneric (.aggregate .count .one (.inZones forWhat.zones forWhat.pred)))

/-- Pure Phase-8 `Instruction` granting the promised gift to the chosen opponent
(CR 702.174d–i). -/
def giftGrantInstruction (kind : GiftKind) : Instruction :=
  let opp : PlayerExpr := .triggerPlayer .giftOpponent
  match kind with
  | .food => .create (.tokens opp (.const 1) TokenSpec.food)
  | .card => .player (.drawCards opp (.const 1))
  | .tappedFish => .create (.tokens opp (.const 1) TokenSpec.fish11blue { tapped := true })
  | .extraTurn => .turn (.extraTurn opp none)
  | .treasure => .create (.tokens opp (.const 1) TokenSpec.treasure)
  | .octopus => .create (.tokens opp (.const 1) TokenSpec.octopus88blue)

/-- Construct the CR 702.6a sorcery-speed Equip activated ability. -/
def equipActivatedAbility (filter : ObjectPred) (cost : CostSpec) : ActivatedAbility :=
  let isDefault :=
    filter == .anyObject || filter == .hasType .creature ||
      filter == .all #[.hasType .creature, .controlledBy .you]
  let subtype? : Option CardSubtype :=
    match filter with
    | .hasSubtype (.literal sub) => some sub
    | .all #[.hasType .creature, .hasSubtype (.literal sub), .controlledBy .you] => some sub
    | _ => none
  let isWorthy :=
    filter == ObjectPred.worthy ||
      match filter with
      | .all ps => ps.contains ObjectPred.worthy
      | _ => false
  let (extraPred?, spec) : Option ObjectPred × TargetSpec :=
    if isDefault then
      (none, .creatureYouControl)
    else if isWorthy then
      (some ObjectPred.worthy, Effect.equipEffect none true |>.targets)
    else
      match subtype? with
      | some sub =>
        (some (.hasSubtype (.literal sub)), (Effect.equipEffect (some sub) false).targets)
      | none =>
        let basePred : ObjectPred :=
          match filter with
          | .all ps =>
            let hasC := ps.contains (.hasType .creature)
            let hasY := ps.contains (.controlledBy .you)
            let ps := if hasC then ps else #[.hasType .creature] ++ ps
            let ps := if hasY then ps else ps.push (.controlledBy .you)
            .all ps
          | other => .all #[.hasType .creature, other, .controlledBy .you]
        (some filter, .ofDomain (.object .battlefield basePred))
  { cost
    effect := { targets := spec
                body := .permanent (.attach .this (.target 0)) }
    timing := .sorcery
    tag? := some (.equip extraPred?) }

/-- Construct the CR 702.29a / 702.29e hand-zone Cycling / Typecycling activated ability. -/
def cyclingActivatedAbility (typeFilter? : Option ObjectPred) (cost : CostSpec) : ActivatedAbility :=
  let fullCost := cost.append (CostSpec.ofItem (.discard (.exact 1) .self))
  let (eff, subLabel?) : Effect × Option String :=
    match typeFilter? with
    | none =>
      ({ body := Instruction.drawFixed 1 }, none)
    | some (.hasSubtype (.literal sub)) =>
      ({ body := .player (.searchLibrary {
            zones := .libraryOf .you
            filter := .hasSubtype (.literal sub)
            count := .upTo (.const 1)
            dest := .hand .controller
            reveal := true
            shuffle := true }) },
       some sub.englishName)
    | some (.all #[.hasSupertype .basic, .hasType .land]) =>
      ({ body := .player (.searchLibrary {
            zones := .libraryOf .you
            filter := .all #[.hasSupertype .basic, .hasType .land]
            count := .upTo (.const 1)
            dest := .hand .controller
            reveal := true
            shuffle := true }) },
       some "Basic land")
    | some (.hasSupertype sup) =>
      ({ body := .player (.searchLibrary {
            zones := .libraryOf .you
            filter := .hasSupertype sup
            count := .upTo (.const 1)
            dest := .hand .controller
            reveal := true
            shuffle := true }) },
       some sup.englishName)
    | some (.hasType ty) =>
      ({ body := .player (.searchLibrary {
            zones := .libraryOf .you
            filter := .hasType ty
            count := .upTo (.const 1)
            dest := .hand .controller
            reveal := true
            shuffle := true }) },
       some ty.englishName)
    | some pred =>
      ({ body := .player (.searchLibrary {
            zones := .libraryOf .you
            filter := pred
            count := .upTo (.const 1)
            dest := .hand .controller
            reveal := true
            shuffle := true }) },
       none)
  { cost := fullCost
    effect := eff
    activeZones := #[.hand]
    tag? := some (.cycling subLabel?) }

private def expandSimplePlaytest : PlaytestSimpleKeyword → ExpandedKeyword
  | .annihinfect =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer))
            .graveyard .sacrifice
            { choice? := some {
                chooser := .player .defendingPlayer
                count := .exact (.playerMetric .poisonCounters .defendingPlayer) } } } }] }
  | .nimble =>
    { staticAbilities := #[
        .ruleModifying none (.combat (.cantBeBlockedBy .self
          (.all #[.hasType .creature, .stat .power .ge (.const 3)])))] }
  | .daunt =>
    { staticAbilities := #[
        .ruleModifying none (.combat (.cantBeBlockedBy .self
          (.all #[.hasType .creature, .stat .power .le (.const 2)])))] }
  | .planeswalkerwalk =>
    { staticAbilities := #[
        .ruleModifying
          (some (.exists (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .defendingPlayer]))))
          (.combat (.cantBeBlocked .self))] }
  | .hope =>
    { staticAbilities := #[
        .replacement (some (.thisMatches (.combatRole .attacking))) (.preventDamage .self none)] }
  | .planet =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := { body := .moveZone (.topOfLibrary .you (.const 5)) .exile .exile { linkToSource := true } } }] }
  | .grazingType =>
    { staticAbilities := #[
        .replacement none (.entersWithCounters .self .milk
          (.binary .mul (.const 5)
            (.aggregate .count .one
              (.inZones .battlefield (.all #[
                .any #[.hasSubtype (.literal .forest), .hasSubtype (.literal .plant)],
                .controlledBy .you]))))
          false)] }
  | .coststorm =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisCast
        effect := {
          body := .stack (.copyStackObject .this
            (.distinctManaValueCount (.spellsCastThisTurn .you true)) true) } }] }
  | _ => {}

private def expandPlaytestKeyword : PlaytestParamKeyword → ExpandedKeyword
  | .shackle cost =>
    { activatedAbilities := #[{
        cost
        timing := .sorcery
        tag? := some .shackle
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield
            (.all #[.hasType .creature, .not (.controlledBy .you)]))
          body := .permanent (.attach .this (.target 0)) } }] }
  | .host cost =>
    { activatedAbilities := #[{
        cost
        timing := .sorcery
        tag? := some .host
        effect := {
          targets := TargetSpec.creature
          body := .permanent (.hostAtRealm (.target 0) .this) } }] }
  | .equipmentSwap cost =>
    { activatedAbilities := #[{
        cost
        tag? := some .equipmentSwap
        effect := { body := .permanent (.swapEquipmentWithHand .this) } }] }
  | .spaceship n =>
    { staticAbilities := #[
        .replacement none (.entersWithCounters .self .plusOnePlusOne (.const (Int.ofNat n)) false),
        .replacement none (.preventDamage .self none none false none none false false (some .plusOnePlusOne))] }
  | .negamorph cost =>
    { alternativeCosts := #[{
        cost := CostSpec.ofGeneric 3
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        faceDown := true
        keywordTag? := some (.playtest .negamorph) }]
      specialActions := #[.turnFaceUp (cost.append (CostSpec.ofItem (.putCounters (.const 1) .minusOneMinusOne .self)))] }
  | .flashforward cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.exile]
        keywordTag? := some (.playtest .flashforward) }] }
  | .assistKicker cost =>
    { additionalCosts := #[{
        cost
        optional := true
        keywordTag? := some .kicker }] }
  | .landCasualty power =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .optional .you
            (some (CostSpec.ofItem (.sacrifice (.exact 1)
              (.filter (.all #[.hasType .creature, .stat .power .ge (.const (Int.ofNat power))])))))
            (.create (.tokens .you (.const 1) (.copyOf .this #[]) {}))
            .noop } }] }
  | _ => {}

/-- CR 702.55a permanent Haunt triggered ability:
`"When this permanent is put into a graveyard from the battlefield, exile it haunting target creature."` -/
def hauntPermanentTrigger : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisDies
    activeZones := #[.battlefield]
    effect := {
      targets := TargetSpec.creature
      body := .moveZone .this .exile .exile
        { hauntTarget? := some (.target 0) } } }

/-- CR 702.55a instant or sorcery spell Haunt triggered ability:
`"When this spell is put into a graveyard during its resolution, exile it haunting target creature."` -/
def hauntSpellTrigger : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisSpellResolvedToGraveyard
    activeZones := #[.stack]
    effect := {
      targets := TargetSpec.creature
      body := .moveZone .this .exile .exile
        { hauntTarget? := some (.target 0) } } }

/-- Pure CR 702.1 expansion of one `KeywordAbility` into its exact intrinsic
unified activated abilities, triggered abilities, static/replacement abilities,
special actions, additional/alternative casting costs, and prepended spell
`Instruction`s. -/
def expand : KeywordAbility → ExpandedKeyword
  -- CR 702.147a: Decayed = static "can't block" + attack trigger scheduling
  -- end-of-combat delayed sacrifice (CR 603.7 / 511.2).
  | .simple .decayed =>
    { staticAbilities := #[.ruleModifying none (.combat (.cantBlock .self none))]
      triggeredAbilities := #[{
        word := .when
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .installEffect (.createDelayedTrigger {
            pattern := .stepBegins .endOfCombat (.player .any)
            duration := .untilEndOfCombat
            oneShot := true
            effect := { body := Instruction.sacrifice .this } }) } }] }
  -- CR 702.83a: Exalted
  | .simple .exalted =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.all #[.hasType .creature, .controlledBy .you]) .any true
        effect := {
          body := Instruction.pumpFixed .triggerSubject 1 1 } }] }
  -- CR 702.91a: Battle cry
  | .simple (.mechanic .battleCry) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := Instruction.pumpFixed
            (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]))
            1 0 } }] }
  -- CR 702.121a: Melee
  | .simple (.mechanic .melee) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .installEffect (.applyContinuous .untilEndOfTurn .this
            (.modifyPT (.playerMetric .opponentsAttackedThisCombat .you)
              (.playerMetric .opponentsAttackedThisCombat .you))) } }] }
  -- CR 702.125a: Undaunted
  | .simple (.mechanic .undaunted) =>
    { staticAbilities := #[undauntedCostMod] }
  -- CR 702.73a: Changeling Layer-4 CDA
  | .simple .changeling =>
    { staticAbilities := #[.characteristicDefining .allCreatureTypes] }
  -- CR 702.131a–b: Ascend (permanent static + instant/sorcery spell instruction)
  | .simple .ascend =>
    { staticAbilities := #[
        .ruleModifying (some condAscendTenPermanents) (.player (.gainDesignation .you .citysBlessing))]
      spellInstructions := #[
        .player (.setPlayerDesignation .you .citysBlessing (some condAscendTenPermanents))] }
  -- HOB Storied (permanent static + instant/sorcery spell instruction)
  | .simple .storied =>
    { staticAbilities := #[
        .ruleModifying (some condStoriedThreePermanents) (.player (.gainDesignation .you .enduringStory))]
      spellInstructions := #[
        .player (.setPlayerDesignation .you .enduringStory (some condStoriedThreePermanents))] }
  -- CR 702.108a: Prowess
  | .simple .prowess =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .castSpell .you (.not (.hasType .creature))
        effect := {
          body := Instruction.pumpFixed .this 1 1 } }] }
  -- CR 702.85a: Cascade
  | .simple .cascade =>
    { triggeredAbilities := #[TriggeredAbility.onCastCascade] }
  -- CR 702.116a: Myriad
  | .simple .myriad =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .forEach (.eachPlayer { relation := .opponent, pred := .not .isDefendingPlayer }) ⟨0⟩
            (Instruction.may .you none
              (.create (.tokens .you (.const 1) (.copyOf .this #[])
                { tapped := true, attacking := true, attackingPlayer? := some (.stepPlayers ⟨0⟩),
                  delayedAction? := some .exileAtEndOfCombat }))) } }] }
  -- CR 702.93a: Undying (CR 603.4 intervening-if: no +1/+1 counters)
  | .simple .undying =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .zoneChange (.sameAs .this) .battlefield .graveyard
        interveningIf? := some (.cmp .eq (.counterCount (some .plusOnePlusOne) .this) (.const 0))
        effect := {
          body := .moveZone .this (.battlefield .owner) .put
            { enterCounters := #[(.plusOnePlusOne, .const 1)] } } }] }
  -- CR 702.79a: Persist (CR 603.4 intervening-if: no -1/-1 counters)
  | .simple (.mechanic .persist) =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .zoneChange (.sameAs .this) .battlefield .graveyard
        interveningIf? := some (.cmp .eq (.counterCount (some .minusOneMinusOne) .this) (.const 0))
        effect := {
          body := .moveZone .this (.battlefield .owner) .put
            { enterCounters := #[(.minusOneMinusOne, .const 1)] } } }] }
  -- CR 702.101a: Extort
  | .simple .extort =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .castSpell .you .anyObject
        effect := {
          body := Instruction.may .you
            (some (CostSpec.ofMana { symbols := #[.hybrid .white .black] }))
            (.bind ⟨0⟩ (.life (.lose .opponents (.const 1)))
              (.life (.gain .you (.stepMetric .lifeChanged ⟨0⟩)))) } }] }
  -- CR 702.21a: Ward [cost]
  | .ward cost =>
    { triggeredAbilities := #[TriggeredAbility.onWard cost] }
  -- CR 702.41a: Affinity for [filter]
  | .affinity forWhat =>
    { staticAbilities := #[affinityCostMod forWhat] }
  -- CR 702.6a: Equip [filter] [cost] (sorcery-speed activated ability)
  | .equip filter cost =>
    { activatedAbilities := #[equipActivatedAbility filter cost] }
  -- CR 702.67a: Fortify [cost] ("[Cost]: Attach this Fortification to target land you control.
  -- Activate only as a sorcery.")
  | .fortify cost =>
    { activatedAbilities := #[ActivatedAbility.fortifyAbility cost] }
  -- CR 702.65a: Aura swap [cost] ("[Cost]: You may exchange this permanent with an Aura card in your hand.")
  | .auraSwap cost =>
    { activatedAbilities := #[ActivatedAbility.auraSwapAbility cost] }
  -- CR 702.29a / 702.29e: Cycling / Typecycling [cost] (hand-zone activated ability)
  | .cycling typeFilter? cost =>
    { activatedAbilities := #[cyclingActivatedAbility typeFilter? cost] }
  -- CR 702.33a: Kicker [cost] (optional additional cost)
  | .kicker cost _ =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .kicker)] }
  -- CR 702.33c: Multikicker [cost] (repeatable optional additional cost)
  | .multikicker cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .multikicker) (repeatable := true)] }
  -- CR 702.157a: Squad [cost] (repeatable additional cost + ETB token-copy trigger)
  | .squad cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .squad) (repeatable := true)]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        interveningIf? := some (.cmp .gt (.castCount .squad .this) (.const 0))
        effect := {
          body := .create (.tokens .you (.castCount .squad .this) (.copyOf .this #[]) {}) } }] }
  -- CR 702.175a–b: Offspring [cost] (optional additional cost; ETB 1/1 token-copy trigger per paid instance)
  | .offspring cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .offspring)]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        interveningIf? := some (.castPred (.offspringPaid .this))
        effect := {
          body := .create (.tokens .you (.const 1) (.copyOf .this #[.setBasePT 1 1]) {}) } }] }
  -- CR 702.56a: Replicate [cost] (repeatable additional cost + cast copy trigger)
  | .replicate cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .replicate) (repeatable := true)]
      triggeredAbilities := #[{
        word := .when
        pattern := .castSpell .you (.sameAs .this)
        activeZones := #[.stack]
        interveningIf? := some (.cmp .gt (.castCount .replicate .this) (.const 0))
        effect := {
          body := .stack (.copyStackObject .this (.castCount .replicate .this) true) } }] }
  -- CR 702.62a: Suspend N—[cost] (hand special action + exile upkeep time-counter removal;
  -- the cast-on-last-time-counter-removed trigger fires directly from counter removal in exile).
  | .suspend counters cost =>
    { specialActions := #[.suspendFromHand counters cost]
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        activeZones := #[.exile]
        interveningIf? := some (.cmp .ge (.counterCount (some .time) .this) (.const 1))
        effect := {
          body := .permanent (.modifyCounters (.remove (some .time) (.exact (.const 1))) .this) } }] }
  -- CR 702.75a: Hideaway N (ETB trigger exiling one of top N face down linked to this permanent)
  | .counted .hideaway count =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .player (.inspectLibrary {
            source := .topCards .you (.const count) false
            action := .takeMatching .anyObject (.exact (.const 1)) .exile
              { enterFaceDown := true, linkToSource := true }
            rest := .bottomRandom }) } }] }
  -- CR 702.174a–b,j / 603.4: Gift [kind]
  | .gift kind =>
    { additionalCosts := #[AdditionalCostSpec.opt {} (some .gift)]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        interveningIf? := some (.castPred (.giftPromised .this))
        effect := {
          body := giftGrantInstruction kind } }]
      spellInstructions := #[
        Instruction.ifThen (.castPred (.giftPromised .this)) (giftGrantInstruction kind)] }
  -- CR 702.34a: Flashback [cost] (graveyard alternative cost + leave-stack exile replacement)
  | .flashback cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.graveyard]
        keywordTag? := some .flashback }]
      staticAbilities := #[
        .replacement (some (.castPred (.castFrom .graveyard .this))) .exileOnLeaveStack] }
  -- CR 702.37a/c/e / 116.2b: Morph [cost]
  | .morph cost =>
    { alternativeCosts := #[{
        cost := CostSpec.ofGeneric 3
        fromZones := #[.hand]
        keywordTag? := some .morph
        faceDown := true }]
      specialActions := #[.turnFaceUp cost] }
  -- CR 702.37b / 116.2b: Megamorph [cost]
  | .megamorph cost =>
    { alternativeCosts := #[{
        cost := CostSpec.ofGeneric 3
        fromZones := #[.hand]
        keywordTag? := some .megamorph
        faceDown := true }]
      specialActions := #[.turnFaceUp cost] }
  -- CR 702.168a / 116.2b: Disguise [cost]
  | .disguise cost =>
    { alternativeCosts := #[{
        cost := CostSpec.ofGeneric 3
        fromZones := #[.hand]
        keywordTag? := some .disguise
        faceDown := true }]
      specialActions := #[.turnFaceUp cost] }
  -- CR 702.176a / 603.4: Impending N—[cost]
  | .impending counters cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand]
        keywordTag? := some .impending }]
      staticAbilities := #[
        .replacement (some (.castPred (.impendingPaid .this)))
          (.entersWithCounters .self .time (.const counters) false),
        .continuous (some condImpendingActive) StaticAbility.scopeSelf
          (.modifyTypes { mode := .add, removeTypes := #[.creature] })]
      triggeredAbilities := #[TriggeredAbility.impendingEndStep] }
  -- CR 702.190a–b / 506.2 / 506.3a: Sneak [cost]
  | .sneak cost =>
    { alternativeCosts := #[{
        cost := CostSpec.sneakFullCost cost
        fromZones := #[.hand]
        condition? := some (.duringStep .declareBlockers)
        keywordTag? := some .sneak }]
      staticAbilities := #[
        .replacement (some (.castPred (.sneakPaid .this))) .entersTappedAndAttackingSameDefender] }
  -- CR 702.122a: Crew N (activated ability)
  | .crew power onceEachTurn =>
    { activatedAbilities := #[ActivatedAbility.crewAbility power onceEachTurn] }
  -- CR 702.171a: Saddle N (sorcery-speed activated ability)
  | .counted .saddle power =>
    { activatedAbilities := #[ActivatedAbility.saddleAbility power] }
  -- CR 702.92a: Living weapon (ETB trigger creating 0/0 black Phyrexian Germ and attaching)
  | .livingWeapon =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .bind ⟨0⟩
            (.create (.tokens .you (.const 1) TokenSpec.phyrexianGerm {}))
            (.permanent (.attach .this (.stepObjects ⟨0⟩) true))
        } }] }
  -- CR 702.144a: Demonstrate (cast trigger optionally copying spell for you and an opponent)
  | .demonstrate =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .castSpell .you (.sameAs .this)
        activeZones := #[.stack]
        effect := {
          body := .stack (.demonstrateCopy .this)
        } }] }
  -- CR 702.184a: Station (sorcery-speed activated ability)
  | .simple .station =>
    { activatedAbilities := #[ActivatedAbility.stationAbility] }
  -- CR 702.196a: Beam me up [cost] (graveyard alternative cost + leave-stack exile replacement)
  | .beamMeUp cost =>
    { alternativeCosts := #[{
        cost := CostSpec.beamMeUpFullCost cost
        fromZones := #[.graveyard]
        keywordTag? := some .beamMeUp }]
      staticAbilities := #[
        .replacement (some (.castPred (.beamMeUpPaid .this))) .exileOnLeaveStack] }
  -- CR 702.74a: Evoke [cost] (alternative cost from any castable zone + ETB sacrifice trigger)
  | .evoke cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .evoke }]
      triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        interveningIf? := some (.castPred (.evokePaid .this))
        effect := { body := Instruction.sacrifice .this } }] }
  -- CR 702.138a: Escape [cost] (graveyard alternative cost; no leave-stack exile)
  | .escape cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.graveyard]
        keywordTag? := some .escape }] }
  -- CR 702.72a–c: Champion a/an [object] (linked ETB sacrifice-unless-exile + LTB return)
  | .champion filter =>
    let otherMatch : ObjectPred :=
      .all #[.otherThan .this, filter, .controlledBy .you]
    { triggeredAbilities := #[
        { word := .when
          pattern := TriggerPattern.thisEnters
          effect := {
            body := .bind ⟨0⟩
              (.optional .you none
                (.moveZone (.inZones .battlefield otherMatch) .exile .exile
                  { linkToSource := true
                    championExile := true
                    choice? := some { chooser := .controller, count := .exact (.const 1) } })
                .noop)
              (Instruction.ifThen (.not (.exists (.stepObjects ⟨0⟩))) (Instruction.sacrifice .this)) } },
        { word := .when
          pattern := TriggerPattern.permanentLeaves (.sameAs .this)
          effect := {
            body := .moveZone (.linkedExile .this) (.battlefield .owner) .put {} } }
      ] }
  -- CR 702.63a–b: Vanishing [N] (ETB N time counters when N > 0, upkeep removal, last-removed sacrifice)
  | .counted .vanishing counters =>
    { staticAbilities :=
        if counters > 0 then
          #[.replacement none (.entersWithCounters .self .time (.const counters) false)]
        else #[]
      triggeredAbilities := #[
        { word := .at
          pattern := .stepBegins .upkeep (.player .you)
          interveningIf? := some (.cmp .ge (.counterCount (some .time) .this) (.const 1))
          effect := {
            body := .permanent (.modifyCounters (.remove (some .time) (.exact (.const 1))) .this) } },
        { word := .when
          pattern := .lastCounterRemoved .time (.sameAs .this)
          effect := { body := Instruction.sacrifice .this } }
      ] }
  -- CR 702.40a: Storm (cast trigger copying this spell for each other spell cast before it this turn)
  | .simple (.mechanic .storm) =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .castSpell .you (.sameAs .this)
        activeZones := #[.stack]
        effect := {
          body := .stack (.copyStackObject .this (.castCount .storm .this) true) } }] }
  -- CR 702.96a: Overload [cost] (alternative casting cost replacing "target" with "each")
  | .overload cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .overload }] }
  -- CR 702.148a: Cleave [cost] (alternative casting cost removing square-bracketed text)
  | .cleave cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .cleave }] }
  -- CR 702.188a: Web-slinging [cost] (alternative casting cost returning a tapped creature you control)
  | .webSlinging cost =>
    { alternativeCosts := #[{
        cost := CostSpec.webSlingingFullCost cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .webSlinging }] }
  -- CR 702.189a–b: Firebending N (attack trigger adding N {R} retained until end of combat)
  | .counted .firebending count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .player (.addMana .you {
            spec := .fixed (Array.replicate count (.colored .red))
            dontLoseUntilEndOfCombat := true
            isFirebending := true }) } }] }
  -- CR 702.189a–b: Firebending X, where X is `amount`
  | .firebendingX amount =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .player (.addMana .you {
            spec := .sequence #[(.colored .red, amount)]
            dontLoseUntilEndOfCombat := true
            isFirebending := true }) } }] }
  -- CR 702.100a–d: Evolve (intervening-if ETB trigger for creatures you control with
  -- greater P or T; CR 702.100c: a creature can't have greater P/T than a noncreature
  -- permanent; CR 702.100b: `.evolve` emits `PermanentEvent.evolved` when >= 1 +1/+1
  -- counter is actually placed as a result of this evolve ability resolving).
  | .simple (.mechanic .evolve) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .zoneChange (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])
          (.notIn .battlefield) .battlefield
        interveningIf? := some (.all #[
          .exists .this,
          .forAll .this (.hasType .creature),
          .exists .triggerSubject,
          .forAll .triggerSubject (.hasType .creature),
          .any #[
            .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this),
            .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]])
        effect := {
          body := .permanent (.evolve .this) } }] }
  -- CR 702.187c: Costless `Mayhem` (`cost.items.isEmpty`, e.g. Oscorp Industries) is a
  -- graveyard play permission (handled by `mayPlayLandWithMayhem`), not an alternative cost.
  -- CR 702.187b: `Mayhem [cost]` is an alternative graveyard casting cost if discarded this turn.
  | .mayhem cost =>
    if cost.items.isEmpty then {}
    else
      { alternativeCosts := #[{
          cost
          fromZones := #[.graveyard]
          condition? := some (.forAll .this (.history .discardedThisTurn))
          keywordTag? := some .mayhem }] }
  -- CR 702.84a: Unearth [cost] (graveyard sorcery-speed activated ability; returns with haste,
  -- delayed end-step exile, and leave-battlefield replacement to exile unless already exiling)
  | .unearth cost =>
    { activatedAbilities := #[{
        cost
        timing := .sorcery
        activeZones := #[.graveyard]
        effect := {
          body := .bind ⟨0⟩
            (.moveZone (.inZones .yourGraveyard (.sameAs .this)) (.battlefield .controller) .put
              { exileIfWouldLeaveBattlefield := true })
            (.ifCond (.stepSucceeded ⟨0⟩)
              (.seq #[
                .installEffect (.applyContinuous .indefinite (.stepObjects ⟨0⟩)
                  (.grantKeywords #[Keyword.haste])),
                .installEffect (.createDelayedTrigger {
                  pattern := .stepBegins .end (.player .any)
                  duration := .indefinite
                  oneShot := true
                  effect := { body := .moveZone (.stepObjects ⟨0⟩) .exile .exile } })
              ])
              .noop) } }] }
  -- CR 702.94a: Miracle [cost] (alternative cost when drawn as first card of turn)
  | .miracle cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand]
        keywordTag? := some .miracle }] }
  -- CR 702.120a: Escalate [cost] (additional cost per mode chosen beyond the first)
  | .escalate cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .escalate)] }
  -- CR 702.42a: Entwine [cost] (optional additional cost to choose all modes)
  | .entwine cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .entwine)] }
  -- CR 702.27a: Buyback [cost] (optional additional cost + resolve-to-hand replacement)
  | .buyback cost =>
    { additionalCosts := #[AdditionalCostSpec.opt cost (some .buyback)] }
  -- CR 702.194a: Teamwork N (optional additional cost)
  | .teamwork count =>
    { additionalCosts := #[AdditionalCostSpec.opt (CostSpec.teamworkCost count) (some .teamwork)] }
  -- CR 702.191a: Increment (intervening-if cast trigger for spells with mana spent > power or toughness)
  | .simple (.mechanic .increment) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .castSpell .you .anyObject
        interveningIf? := some (.all #[
          .forAll .this (.hasType .creature),
          .any #[
            .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this),
            .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)]])
        effect := {
          body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) } }] }
  -- CR 702.153a: Casualty N (optional additional cost sacrificing a creature with power ≥ N;
  -- independent paid casualty instances trigger copies on cast per CR 702.153b)
  | .counted .casualty power =>
    { additionalCosts := #[AdditionalCostSpec.opt
        (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.all #[
          .hasType .creature,
          .controlledBy .you,
          .stat .power .ge (.const power)]))))
        (some (.counted .casualty))] }
  -- CR 702.78a–b: Conspire (optional additional cost tapping two untapped creatures you control
  -- that each share a color with this spell; independent paid conspire instances trigger copies on cast)
  | .simple (.mechanic .conspire) =>
    { additionalCosts := #[AdditionalCostSpec.opt
        (CostSpec.ofItem (.tapObjects (.exact 2) (.all #[
          .hasType .creature,
          .tapped false,
          .controlledBy .you,
          .shares .color .this])))
        none] }
  -- CR 702.166a: Bargain (optional additional cost sacrificing an artifact, enchantment, or token)
  | .simple (.mechanic .bargain) =>
    { additionalCosts := #[AdditionalCostSpec.opt
        (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.all #[
          .any #[.hasType .artifact, .hasType .enchantment, .isToken true],
          .controlledBy .you]))))
        none] }
  -- CR 702.114a: Devoid (Layer-5 CDA: this object is colorless in all zones)
  | .simple (.mechanic .devoid) =>
    { staticAbilities := #[.characteristicDefining (.setColors ColorSet.empty)] }
  -- CR 702.69a: Gravestorm (cast trigger copying this spell for each permanent put into a graveyard
  -- from the battlefield this turn)
  | .simple (.mechanic .gravestorm) =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .castSpell .you (.sameAs .this)
        activeZones := #[.stack]
        effect := {
          body := .stack (.copyStackObject .this
            (.countTurnEvents .died .any .anyObject) true) } }] }
  -- CR 702.81a: Retrace (may cast this card from your graveyard by discarding a land card in
  -- addition to paying its other costs)
  | .simple (.mechanic .retrace) =>
    { staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard
        .anyObject false false false false false none none false false none
        (extraCost? := some (CostSpec.ofItem (.discard (.exact 1) (.matching (.hasType .land)))))
        (thisCardOnly := true)))] }
  -- CR 702.127a: Aftermath (cast this half only from your graveyard; exile it instead if cast from
  -- a graveyard and it would leave the stack)
  | .simple (.mechanic .aftermath) =>
    { staticAbilities := #[
        .ruleModifying none (.play (.mayPlayFrom .you .graveyard
          .anyObject false false false false false none none false false none
          (thisCardOnly := true))),
        .replacement (some (.castPred (.castFrom .graveyard .this))) .exileOnLeaveStack
      ] }
  -- CR 702.133a: Jump-start (two static abilities: cast this card from your graveyard if the
  -- resulting spell is an instant or sorcery spell by discarding a card as an additional cost,
  -- and exile it instead of putting it anywhere else any time it would leave the stack)
  | .simple (.mechanic .jumpStart) =>
    { staticAbilities := #[
        .ruleModifying none (.play (.mayPlayFrom .you .graveyard
          (.any #[.hasType .instant, .hasType .sorcery]) false false false false false none none false false none
          (extraCost? := some (CostSpec.ofItem (.discard (.exact 1) .hand)))
          (thisCardOnly := true))),
        .replacement (some (.castPred (.jumpStartPaid .this))) .exileOnLeaveStack
      ] }
  -- CR 702.86a: Annihilator N (whenever this creature attacks, defending player sacrifices N permanents)
  | .counted .annihilator count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
            { choice? := some { chooser := .player .defendingPlayer, count := .exact (.const count) } } } }] }
  -- CR 702.86a: Annihilator X, where X is `amount` (e.g. Ulamog, the Defiler)
  | .annihilatorX amount =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
            { choice? := some { chooser := .player .defendingPlayer, count := .exact amount } } } }] }
  -- CR 702.30a: Echo [cost] (at the beginning of your upkeep, if this permanent came under your
  -- control since the beginning of your last upkeep, sacrifice it unless you pay its echo cost).
  -- Only clear `echoUnpaid` / sacrifice if `you` still control this permanent on resolution
  -- (CR 701.21a / 702.30a: a control change in response must keep `echoUnpaid` for the new controller).
  | .echo cost =>
    { triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        interveningIf? := some (.thisMatches (.hasDesignation .echoUnpaid))
        effect := {
          body := .seq #[
            .ifCond (.thisMatches (.controlledBy .you))
              (.permanent (.setDesignation .this .echoUnpaid false))
              .noop,
            .unlessPays .you cost
              (.ifCond (.thisMatches (.controlledBy .you)) (Instruction.sacrifice .this) .noop)
          ] } }] }
  -- CR 702.141a: Encore [cost] (exile this card from your graveyard as a sorcery: for each
  -- opponent, create a token copy that attacks that opponent this turn if able; haste; sac at end step)
  | .encore cost =>
    { activatedAbilities := #[{
        cost := cost.append (CostSpec.ofItem (.exile (.exact 1) .yourGraveyard .self))
        timing := .sorcery
        activeZones := #[.graveyard]
        effect := {
          body := .forEach (.eachPlayer .opponent) ⟨0⟩
            (.create (.tokens .you (.const 1) (.copyOf .this #[])
              { mustAttackPlayer? := some (.stepPlayers ⟨0⟩)
                grantKeywordsIndefinite := #[Keyword.haste]
                delayedAction? := some .sacrificeAtEndStep })) } }] }
  -- CR 702.129a: Eternalize [cost] (exile this card from your graveyard as a sorcery:
  -- create a token copy that's a 4/4 black Zombie in addition to its other types with no mana cost)
  | .eternalize cost =>
    { activatedAbilities := #[{
        cost := cost.append (CostSpec.ofItem (.exile (.exact 1) .yourGraveyard .self))
        timing := .sorcery
        activeZones := #[.graveyard]
        effect := {
          body := .create (.tokens .you (.const 1)
            (.copyOf .this #[
              .setBasePT 4 4,
              .setColors (.singleton .black),
              .addSubtypes #[.zombie],
              .removeManaCost
            ]) {}) } }] }
  -- CR 702.128a: Embalm [cost] (exile this card from your graveyard as a sorcery:
  -- create a token copy that's a white Zombie in addition to its other types with no mana cost)
  | .embalm cost =>
    { activatedAbilities := #[{
        cost := cost.append (CostSpec.ofItem (.exile (.exact 1) .yourGraveyard .self))
        timing := .sorcery
        activeZones := #[.graveyard]
        effect := {
          body := .create (.tokens .you (.const 1)
            (.copyOf .this #[
              .setColors (.singleton .white),
              .addSubtypes #[.zombie],
              .removeManaCost
            ]) { isEmbalmed := true }) } }] }
  -- CR 702.103a: Bestow [cost] (alternative Aura cast cost; handled specially during proposal & resolution)
  | .bestow cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .bestow }] }
  -- CR 702.124j: Partner with [name] (ETB triggered ability: target player may search their
  -- library for a card named [name], reveal it, put it into their hand, then shuffle)
  | .partnerWith partnerName =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield
        effect := {
          targets := TargetSpec.ofDomain (.player .any)
          body := Instruction.may (.target 0) none
            (.player (.searchLibrary {
              searcher := .target 0
              zones := .libraryOf (.target 0)
              filter := .named (.literal partnerName)
              count := .upTo (.const 1)
              dest := .hand .owner
              reveal := true
              shuffle := true })) } }] }
  -- CR 702.58a: Graft N (enters with N +1/+1 counters; whenever another creature enters,
  -- if this permanent has a +1/+1 counter on it, you may move a +1/+1 counter from this permanent onto it)
  | .counted .graft count =>
    { staticAbilities :=
        if count > 0 then #[StaticAbility.entersWithCounters .plusOnePlusOne (.const (Int.ofNat count))]
        else #[]
      triggeredAbilities := #[{
        word := .whenever
        pattern := .permanentEnters (.all #[.otherThan .this, .hasType .creature])
        interveningIf? := some (.cmp .ge (.counterCount (some .plusOnePlusOne) .this) (.const 1))
        effect := {
          body := .optional .you none
            (.permanent (.modifyCounters (.moveOne .this .plusOnePlusOne) .triggerSubject))
            .noop } }] }
  -- CR 702.43a: Modular N (enters with N +1/+1 counters; when this permanent is put into a
  -- graveyard from the battlefield, you may put a +1/+1 counter on target artifact creature
  -- for each +1/+1 counter on this permanent)
  | .counted .modular count =>
    { staticAbilities :=
        if count > 0 then #[StaticAbility.entersWithCounters .plusOnePlusOne (.const (Int.ofNat count))]
        else #[]
      triggeredAbilities := #[{
        word := .when
        pattern := .thisDies
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .artifact, .hasType .creature]))
          body := .optional .you none
            (.permanent (.modifyCounters (.put .plusOnePlusOne (.counterCount (some .plusOnePlusOne) .this)) (.target 0)))
            .noop } }] }
  -- CR 702.135a–b: Afterlife N (when this permanent is put into a graveyard from the battlefield,
  -- create N 1/1 white and black Spirit creature tokens with flying; cumulative per CR 702.135b)
  | .counted .afterlife count =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .zoneChange (.sameAs .this) .battlefield .graveyard
        effect := {
          body := .create (.tokens .you (.const count) TokenSpec.afterlifeSpirit) } }] }
  -- CR 702.45a–b: Bushido N (whenever this creature blocks or becomes blocked,
  -- it gets +N/+N until end of turn; cumulative per CR 702.45b)
  | .counted .bushido count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this))
        effect := {
          body := Instruction.pumpFixed .this (Int.ofNat count) (Int.ofNat count) } }] }
  -- CR 702.143a: Foretell [cost] (special action from hand for {2}; cast from exile on a later turn for [cost])
  | .foretell cost =>
    { specialActions := #[.foretellFromHand cost]
      alternativeCosts := #[{
        cost
        fromZones := #[.exile]
        keywordTag? := some .foretell }] }
  -- CR 702.139a: Companion (special action from outside the game for {3} as a sorcery)
  | .companion req =>
    { specialActions := #[.companionToHand req] }
  -- CR 702.170a / 116.2k: Plot [cost] (special action from hand as a sorcery; later-turn
  -- sorcery-speed free cast from exile is granted by the plotted status per CR 702.170d)
  | .plot cost =>
    { specialActions := #[.plotFromHand cost] }
  -- CR 702.70a–b: Poisonous N (whenever this creature deals combat damage to a player,
  -- that player gets N poison counters; cumulative per CR 702.70b)
  | .counted .poisonous count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
        grouping := .perPlayerInBatch
        effect := {
          body := .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat count))) } }] }
  -- CR 702.115a–b: Ingest (whenever this creature deals combat damage to a player,
  -- that player exiles the top card of their library; cumulative per CR 702.115b)
  | .simple (.mechanic .ingest) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
        grouping := .perPlayerInBatch
        effect := {
          body := .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {} } }] }
  -- CR 702.68a–b: Frenzy N (whenever this creature attacks and isn't blocked,
  -- it gets +N/+0 until end of turn; cumulative per CR 702.68b)
  | .counted .frenzy count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attackersUnblocked (.sameAs .this) .any
        effect := {
          body := Instruction.pumpFixed .this (Int.ofNat count) 0 } }] }
  -- CR 702.134a–b: Mentor (whenever this creature attacks, put a +1/+1 counter on
  -- target attacking creature with lesser power; cumulative per CR 702.134b)
  | .simple (.mechanic .mentor) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield (.all #[
            .hasType .creature,
            .combatRole .attacking,
            .stat .power .lt (.objectStat .power .this)
          ]))
          body := .permanent (.mentor (.target 0)) } }] }
  -- CR 702.24a–b: Cumulative upkeep [cost] (at the beginning of your upkeep, if this
  -- permanent is on the battlefield, put an age counter on it, then you may pay [cost]
  -- for each age counter on it; if you don't, sacrifice it; cumulative per CR 702.24b)
  | .cumulativeUpkeep cost =>
    { triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        interveningIf? := some (.exists (.inZones .battlefield (.sameAs .this)))
        effect := {
          body := .permanent (.cumulativeUpkeep cost) } }] }
  -- CR 702.130a–b: Afflict N (whenever this creature becomes blocked,
  -- defending player loses N life; cumulative per CR 702.130b)
  | .counted .afflict count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .becomesBlocked (.sameAs .this)
        effect := {
          body := .life (.lose .defendingPlayer (.const (Int.ofNat count))) } }] }
  -- CR 702.23a–c: Rampage N (whenever this creature becomes blocked, it gets +N/+N
  -- until end of turn for each creature blocking it beyond the first; calculated once
  -- on resolution per CR 702.23b; cumulative per CR 702.23c)
  | .counted .rampage count =>
    let blockersCount : ValueExpr :=
      .aggregate .count .one
        (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))
    let beyondFirst : ValueExpr :=
      .binary .max (.const 0) (.binary .sub blockersCount (.const 1))
    let bonus : ValueExpr :=
      .binary .mul (.const (Int.ofNat count)) beyondFirst
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .becomesBlocked (.sameAs .this)
        effect := {
          body := .installEffect (.applyContinuous .untilEndOfTurn .this
            (.modifyPT bonus bonus)) } }] }
  -- CR 702.182a: Job select (when this Equipment enters, create a 1/1 colorless Hero
  -- creature token, then attach this Equipment to it; cumulative per CR 113.2c)
  | .simple (.mechanic .jobSelect) =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .bind ⟨0⟩
            (.create (.tokens .you (.const 1) TokenSpec.jobSelectHero {}))
            (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) } }] }
  -- CR 702.163a: For Mirrodin! (when this Equipment enters, create a 2/2 red Rebel
  -- creature token, then attach this Equipment to it; cumulative per CR 113.2c)
  | .simple (.mechanic .forMirrodin) =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .bind ⟨0⟩
            (.create (.tokens .you (.const 1) TokenSpec.forMirrodinRebel {}))
            (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) } }] }
  -- CR 702.107a: Outlast [cost] ("[Cost], {T}: Put a +1/+1 counter on this creature. Activate only as a sorcery.")
  | .outlast cost =>
    { activatedAbilities := #[ActivatedAbility.outlastAbility cost] }
  -- CR 702.77a–b: Reinforce N—[cost] ("[Cost], Discard this card: Put N +1/+1 counters on target
  -- creature." Functions only while the card is in a player's hand, while existing in all zones.)
  | .reinforce count cost =>
    { activatedAbilities := #[ActivatedAbility.reinforceAbility count cost] }
  -- CR 702.71a: Transfigure [cost] ("[Cost], Sacrifice this permanent: Search your library for a
  -- creature card with the same mana value as this permanent and put it onto the battlefield.
  -- Then shuffle. Activate only as a sorcery.")
  | .transfigure cost =>
    { activatedAbilities := #[ActivatedAbility.transfigureAbility cost] }
  -- CR 702.53a–b: Transmute [cost] ("[Cost], Discard this card: Search your library for a card
  -- with the same mana value as the discarded card, reveal that card, and put it into your hand.
  -- Then shuffle your library. Activate only as a sorcery." Functions only while the card is in a
  -- player's hand, while existing in all zones.)
  | .transmute cost =>
    { activatedAbilities := #[ActivatedAbility.transmuteAbility cost] }
  -- CR 702.97a: Scavenge [cost] ("[Cost], Exile this card from your graveyard: Put a number of
  -- +1/+1 counters equal to the power of the card you exiled on target creature. Activate only
  -- as a sorcery." Functions only while the card is in a graveyard.)
  | .scavenge cost =>
    { activatedAbilities := #[ActivatedAbility.scavengeAbility cost] }
  -- CR 702.185a: Warp [cost] (alternative casting cost from hand; delayed end-step exile &
  -- later-turn exile casting permission installed on resolution per CR 608.3g / 702.185a)
  | .warp cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand]
        keywordTag? := some .warp }] }
  -- CR 702.49a, 702.49c: Ninjutsu [cost] (hand-zone activated ability returning an unblocked
  -- attacking creature you control to put this card onto the battlefield tapped and attacking
  -- the same defender)
  | .ninjutsu cost =>
    { activatedAbilities := #[{
        cost := CostSpec.sneakFullCost cost
        activeZones := #[.hand]
        condition? := some (.any #[
          .duringStep .declareBlockers,
          .duringStep .combatDamage,
          .duringStep .endOfCombat])
        tag? := some .ninjutsu
        effect := {
          body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put
            { tapped := true, attacking := true, sameDefenderAsCostPaid := true } } }] }
  -- CR 702.49d, 702.49c: Commander ninjutsu [cost] (hand or command-zone activated ability
  -- returning an unblocked attacking creature you control to put this card onto the battlefield
  -- tapped and attacking the same defender)
  | .commanderNinjutsu cost =>
    { activatedAbilities := #[{
        cost := CostSpec.sneakFullCost cost
        activeZones := #[.hand, .command]
        condition? := some (.any #[
          .duringStep .declareBlockers,
          .duringStep .combatDamage,
          .duringStep .endOfCombat])
        tag? := some .commanderNinjutsu
        effect := {
          body := .moveZone
            (.inZones { zones := #[.hand, .command], owner := .matching .you } (.sameAs .this))
            (.battlefield .controller) .put
            { tapped := true, attacking := true, sameDefenderAsCostPaid := true } } }] }
  -- CR 702.152a / 608.3g: Blitz [cost] (stack alternative casting cost, stack static creating
  -- the CR 608.3g next-end-step sacrifice delayed trigger on entry, and battlefield static
  -- granting haste and the dies-draw trigger as long as the blitz cost was paid)
  | .blitz cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand]
        keywordTag? := some .blitz }]
      staticAbilities := #[
        .continuous (some (.castPred (.blitzPaid .this))) StaticAbility.scopeSelf
          (.all #[.grantKeywords #[Keyword.haste], .grantTriggered #[blitzDiesDrawTrigger]])] }
  -- CR 702.109a / 608.3g: Dash [cost] (stack alternative casting cost, stack static creating
  -- the CR 608.3g next-end-step return-to-hand delayed trigger on entry, and battlefield static
  -- granting haste as long as the dash cost was paid)
  | .dash cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .dash }]
      staticAbilities := #[
        .continuous (some (.castPred (.dashPaid .this))) StaticAbility.scopeSelf
          (.grantKeywords #[Keyword.haste])] }
  -- CR 702.137a: Spectacle [cost] (stack static alternative casting cost payable if an
  -- opponent lost life this turn)
  | .spectacle cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        condition? := some (.turnHistory (.eventOccurredThisTurn .opponent (.lostLife 1)))
        keywordTag? := some .spectacle }] }
  -- CR 702.173a: Freerunning [cost] (stack static alternative casting cost payable if a player
  -- was dealt combat damage this turn by a creature that, at the time it dealt that damage, was
  -- an Assassin creature or a commander under your control)
  | .freerunning cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        condition? := some (.turnHistory (.eventOccurredThisTurn .any
          (.dealtDamage true false 1
            (some (.all #[.hasType .creature, .controlledBy .you,
              .any #[.hasSubtype (.literal .assassin), .isCommander]])))))
        keywordTag? := some .freerunning }] }
  -- CR 702.117a: Surge [cost] (stack static alternative casting cost payable if you or one of
  -- your teammates has cast another spell this turn)
  | .surge cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        condition? := some (.turnHistory (.eventOccurredThisTurn
          { relation := .yourTeam, pred := .any }
          (.castSpell (.not (.sameAs .this)))))
        keywordTag? := some .surge }] }
  -- CR 702.76a: Prowl [cost] (stack static alternative casting cost payable if a player was
  -- dealt combat damage this turn by a source that, at the time it dealt that damage, was under
  -- your control and had any of this spell's creature types)
  | .prowl cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        condition? := some (.turnHistory (.eventOccurredThisTurn .any
          (.dealtDamage true false 1
            (some (.all #[.controlledBy .you, .shares .creatureType .this])))))
        keywordTag? := some .prowl }] }
  -- CR 702.46a–b: Soulshift N (when this permanent is put into a graveyard from the battlefield,
  -- you may return target Spirit card with mana value N or less from your graveyard to your hand;
  -- cumulative per CR 702.46b)
  | .counted .soulshift maxMv =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisDies
        effect := {
          targets := TargetSpec.ofDomain (.object .yourGraveyard (.all #[
            .hasSubtype (.literal .spirit),
            .stat .manaValue .le (.const (Int.ofNat maxMv))]))
          body := .optional .you none
            (.moveZone (.target 0) (.hand .owner) .returnToHand {})
            .noop } }] }
  -- CR 702.32a: Fading N (enters with N fade counters when N > 0; at the beginning of your
  -- upkeep, remove a fade counter from this permanent. If you can't, sacrifice the permanent;
  -- cumulative per CR 113.2c). Guard sacrifice by controller ownership per CR 701.21a so a
  -- mid-stack control change can still remove a fade counter without illegally sacrificing
  -- another player's permanent.
  | .counted .fading counters =>
    { staticAbilities :=
        if counters > 0 then #[StaticAbility.entersWithCounters .fade (.const (Int.ofNat counters))]
        else #[]
      triggeredAbilities := #[{
        word := .at
        pattern := .stepBegins .upkeep (.player .you)
        effect := {
          body := .bind ⟨0⟩
            (.permanent (.modifyCounters (.remove (some .fade) (.exact (.const 1))) .this))
            (.ifCond (.not (.stepSucceeded ⟨0⟩))
              (.ifCond (.thisMatches (.controlledBy .you)) (Instruction.sacrifice .this) .noop)
              .noop) } }] }
  -- CR 702.105a–b: Dethrone (whenever this creature attacks the player with the most life or
  -- tied for most life, put a +1/+1 counter on this creature; cumulative per CR 702.105b)
  | .simple (.mechanic .dethrone) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife })
        effect := {
          body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) } }] }
  -- CR 702.25a–b: Flanking (whenever this creature becomes blocked by a creature without
  -- flanking, the blocking creature gets -1/-1 until end of turn; cumulative per CR 702.25b)
  | .simple (.mechanic .flanking) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .becomesBlockedBy (.sameAs .this)
          (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))])
        effect := {
          body := Instruction.pumpFixed .triggerSubject (-1) (-1) } }] }
  -- CR 702.39a–b: Provoke (whenever this creature attacks, you may choose to have target creature
  -- defending player controls block this creature this combat if able; if you do, untap that
  -- creature; cumulative per CR 702.39b)
  | .simple (.mechanic .provoke) =>
    { triggeredAbilities := #[provokeTrigger] }
  -- CR 702.123a–b / 118.12: Fabricate N (when this permanent enters, you may put N +1/+1 counters
  -- on it; if you don't, create N 1/1 colorless Servo artifact creature tokens; putting the
  -- counters is a CR 118.12 resolution cost, and instances are cumulative per CR 702.123b)
  | .counted .fabricate count =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := {
          body := .optional .you
            (some (CostSpec.ofItem (.putCounters (.const (Int.ofNat count)) .plusOnePlusOne .self)))
            .noop
            (.create (.tokens .you (.const (Int.ofNat count)) TokenSpec.fabricateServo {})) } }] }
  -- CR 702.149a–c: Training (whenever this creature and at least one other creature with power
  -- greater than this creature's power attack, put a +1/+1 counter on this creature; cumulative
  -- per CR 702.149b; `.train` emits `PermanentEvent.trained` if one or more +1/+1 counters are
  -- actually put on it per CR 702.149c)
  | .simple (.mechanic .training) =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacksWithGreaterPower (.sameAs .this)
        effect := {
          body := .permanent (.train .this) } }] }
  -- CR 702.161a: Living metal ("During your turn, this permanent is an artifact creature in
  -- addition to its other types."; Layer 4 battlefield static ability, redundant per CR 113.2c)
  | .simple (.mechanic .livingMetal) =>
    { staticAbilities := #[
        .continuous (some .isYourTurn) StaticAbility.scopeSelf
          (.modifyTypes livingMetalTypeMod)] }
  -- CR 702.64a–c: Absorb N ("If a source would deal damage to this creature, prevent N of that
  -- damage."; static prevention ability; each instance applies separately per CR 702.64c)
  | .counted .absorb amount =>
    { staticAbilities := #[
        .replacement none (.preventDamage .self (some (.const (Int.ofNat amount))))] }
  -- CR 702.112a–c: Renown N ("When this creature deals combat damage to a player, if it isn't
  -- renowned, put N +1/+1 counters on it and it becomes renowned."; each instance triggers
  -- separately per CR 702.112c, and subsequent triggers do nothing once renowned per CR 603.4)
  | .counted .renown count =>
    { triggeredAbilities := #[{
        word := .when
        pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
        grouping := .perPlayerInBatch
        interveningIf? := some (.not (Condition.thisMatches (.hasDesignation .renowned)))
        effect := {
          body := .seq #[
            .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat count))) .this),
            .permanent (.setDesignation .this .renowned true)
          ] } }] }
  -- CR 702.98a: Unleash represents two static abilities:
  -- "You may have this permanent enter with an additional +1/+1 counter on it"
  -- (evaluated as an optional CR 614.1c / 616.1e ETB replacement in `EtbReplacements.lean`)
  -- and "This permanent can't block as long as it has a +1/+1 counter on it."
  | .simple (.mechanic .unleash) =>
    { staticAbilities := #[
        .ruleModifying
          (some (.cmp .ge (.counterCount (some .plusOnePlusOne) .this) (.const 1)))
          (.combat (.cantBlock .self none))
      ] }
  -- CR 702.156a / 107.3m / 113.2c: Ravenous represents both a replacement effect
  -- ("This permanent enters with X +1/+1 counters on it", evaluated in `EtbReplacements.lean`
  -- across cumulative instances using CR 107.3m spell X) and a triggered ability
  -- ("When this permanent enters, if X is 5 or more, draw a card."; cumulative per CR 113.2c).
  -- Using `ValueExpr.spellChosenX .this` pins the intervening-if strictly to CR 107.3m spell X
  -- (never shadowed by CR 701.37c `monstrosityX` and preserved on LKI snapshots per CR 113.7a).
  | .simple (.mechanic .ravenous) =>
    { staticAbilities := #[StaticAbility.entersWithCounters .plusOnePlusOne .chosenX]
      triggeredAbilities := #[{
        word := .when
        pattern := .thisEnters
        interveningIf? := some (.cmp .ge (.spellChosenX .this) (.const 5))
        effect := { body := .player (.drawCards .you (.const 1)) } }] }
  -- CR 702.180a: Harmonize [cost] (graveyard alternative cost + leave-stack exile replacement;
  -- optional single-creature tap generic-cost reduction is applied during CR 601.2f/h casting)
  | .harmonize cost =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.graveyard]
        keywordTag? := some .harmonize }]
      staticAbilities := #[
        .replacement (some (.castPred (.harmonizePaid .this))) .exileOnLeaveStack] }
  -- CR 702.181a: Mobilize N (whenever this creature attacks, create N tapped and attacking
  -- 1/1 red Warrior creature tokens; sacrifice them at the beginning of the next end step;
  -- multiple instances trigger separately per CR 113.2c)
  | .counted .mobilize count =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .bind ⟨0⟩
            (.create (.tokens .you (.const (Int.ofNat count)) TokenSpec.mobilizeWarrior
              { tapped := true, attacking := true }))
            (.ifCond (.exists (.stepObjects ⟨0⟩))
              (.installEffect (.createDelayedTrigger {
                pattern := .stepBegins .end (.player .any)
                duration := .indefinite
                oneShot := true
                effect := { body := Instruction.sacrifice (.stepObjects ⟨0⟩) } }))
              .noop) } }] }
  -- CR 702.181a: Mobilize X, where X is `amount` (e.g. Avenger of the Fallen; multiple
  -- instances trigger separately per CR 113.2c)
  | .mobilizeX amount =>
    { triggeredAbilities := #[{
        word := .whenever
        pattern := .attacks (.sameAs .this)
        effect := {
          body := .bind ⟨0⟩
            (.create (.tokens .you amount TokenSpec.mobilizeWarrior
              { tapped := true, attacking := true }))
            (.ifCond (.exists (.stepObjects ⟨0⟩))
              (.installEffect (.createDelayedTrigger {
                pattern := .stepBegins .end (.player .any)
                duration := .indefinite
                oneShot := true
                effect := { body := Instruction.sacrifice (.stepObjects ⟨0⟩) } }))
              .noop) } }] }
  -- CR 702.110a–b: Exploit (when this creature enters, you may sacrifice a creature;
  -- each instance functions independently per CR 113.2c)
  | .simple (.mechanic .exploit) =>
    { triggeredAbilities := #[{
        word := .when
        pattern := TriggerPattern.thisEnters
        effect := { body := .permanent .exploit } }] }
  -- CR 702.95a: Soulbond (two intervening-if ETB triggers pairing unpaired creatures you control;
  -- each instance functions independently per CR 113.2c)
  | .simple (.mechanic .soulbond) =>
    { triggeredAbilities := #[
        { word := .when
          pattern := TriggerPattern.thisEnters
          interveningIf? := some (.all #[
            .exists .this,
            .forAll .this (.all #[.hasType .creature, .not .isPaired]),
            .exists (.inZones .battlefield
              (.all #[.otherThan .this, .hasType .creature, .controlledBy .you, .not .isPaired]))])
          effect := { body := .permanent (.pairSoulbond none) } },
        { word := .whenever
          pattern := .zoneChange (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])
            (.notIn .battlefield) .battlefield
          interveningIf? := some (.all #[
            .exists .this,
            .forAll .this (.all #[.hasType .creature, .not .isPaired]),
            .exists .triggerSubject,
            .forAll .triggerSubject (.all #[.hasType .creature, .controlledBy .you, .not .isPaired])])
          effect := { body := .permanent (.pairSoulbond (some .triggerSubject)) } }
      ] }
  -- CR 702.89a / 616.1 / 614.6: Umbra armor ("If enchanted permanent would be destroyed,
  -- instead remove all damage marked on it and destroy this Aura."; Aura battlefield static
  -- replacement ability; one replacement per Aura applies under CR 616.1 so the original
  -- destruction does not also happen per CR 614.6)
  | .simple (.mechanic .umbraArmor) =>
    { staticAbilities := #[.replacement none .umbraArmor] }
  -- CR 702.119a–b: Emerge [cost] / Emerge from [quality] [cost] (alternative casting cost
  -- sacrificing a creature or [quality] permanent and reducing generic mana by its mana value)
  | .emerge cost _ =>
    { alternativeCosts := #[{
        cost
        fromZones := #[.hand, .graveyard, .exile, .library, .command]
        keywordTag? := some .emerge }] }
  -- CR 702.87a: Level up [cost] ("[Cost]: Put a level counter on this permanent. Activate only as a sorcery.")
  | .levelUp cost =>
    { activatedAbilities := #[{
        cost
        timing := .sorcery
        tag? := some .levelUp
        effect := { body := .permanent (.modifyCounters (.put .level (.const 1)) .this) } }] }
  -- CR 702.151a: Reconfigure [cost] represents two sorcery-speed activated abilities:
  -- "[Cost]: Attach this permanent to another target creature you control. Activate only as a sorcery."
  -- and "[Cost]: Unattach this permanent. Activate only if this permanent is attached to a creature and only as a sorcery."
  -- (Not an equip ability; CR 702.151b's Layer-4 noncreature effect is applied intrinsically in Layer4.)
  | .reconfigure cost =>
    let branches : Array CostSpec :=
      match cost.items.toList with
      | [.or alts] => if alts.isEmpty then #[cost] else alts
      | _ => #[cost]
    let attaches : Array ActivatedAbility := branches.map fun c =>
      { cost := c
        timing := .sorcery
        tag? := some .reconfigureAttach
        effect := {
          targets := TargetSpec.ofDomain (.object .battlefield
            (.all #[.otherThan .this, .hasType .creature, .controlledBy .you]))
          body := .permanent (.attach .this (.target 0)) } }
    let unattaches : Array ActivatedAbility := branches.map fun c =>
      { cost := c
        timing := .sorcery
        tag? := some .reconfigureUnattach
        condition? := some (.exists (.filter .attachedHost (.hasType .creature)))
        effect := { body := .permanent (.unattach .this) } }
    { activatedAbilities := attaches ++ unattaches }
  -- CR 702.59a: Recover [cost] ("When a creature is put into your graveyard from the battlefield,
  -- you may pay [cost]. If you do, return this card from your graveyard to your hand. Otherwise,
  -- exile this card." Functions only while the card is in a player's graveyard.)
  | .recover cost =>
    { triggeredAbilities := #[recoverTrigger cost] }
  -- CR 702.55a: Haunt on a permanent (battlefield → graveyard) and on an
  -- instant or sorcery spell (stack → graveyard during resolution).
  | .simple (.mechanic .haunt) =>
    { triggeredAbilities := #[hauntPermanentTrigger, hauntSpellTrigger] }
  -- CR 702.167a: Craft with [materials] [cost] ("[Cost], Exile this permanent, Exile [materials]
  -- from among permanents you control and/or cards in your graveyard: Return this card to the
  -- battlefield transformed under its owner's control. Activate only as a sorcery.")
  | .craft materials count cost graveyardOnly =>
    let craftZones : ZoneSetSpec :=
      if graveyardOnly then .yourGraveyard
      else { zones := #[.battlefield, .graveyard], owner := .any }
    let matPred : ObjectPred :=
      if graveyardOnly then materials
      else ObjectPred.andAll #[
        .otherThan .this,
        .any #[
          .all #[.inZone .battlefield, .controlledBy .you],
          .all #[.inZone .graveyard, .ownedBy .you]
        ],
        materials
      ]
    { activatedAbilities := #[{
        cost := cost.append (CostSpec.ofItems #[
          .exile (.exact 1) .battlefield .self,
          .exile count craftZones (.filter matPred)
        ])
        timing := .sorcery
        tag? := some .craft
        effect := {
          body := .moveZone .this (.battlefield .owner) .put
            { enterTransformed := true, craftReturn := true } } }] }
  -- MB2 playtest keyword expansions
  | .simple (.playtest pk) => expandSimplePlaytest pk
  | .playtest pk => expandPlaytestKeyword pk
  -- Evergreen combat / evasion / targeting / cast-timing / mana-assist / sunburst / rebound
  -- / assist / start your engines! / partner / partner—[label] / delve / dredge / paradigm
  -- / skulk / intimidate / horsemanship / backup / fuse / riot / amplify / bloodthirst / madness
  -- / disturb / splice keywords are evaluated directly from `CardDef.keywords` / `effectiveKeywords`.
  | _ => {}

/-- Pure CR 702.1 expansion of an entire keyword array, preserving multiplicity. -/
def expandAll (ks : Array KeywordAbility) : ExpandedKeyword :=
  ExpandedKeyword.mergeAll (ks.map expand)

end KeywordAbility

-- Compile-time CR 702.1 expansion guards.

end Mtg.Engine
