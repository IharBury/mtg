import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Heal (CR 701.69)

End-to-end runtime gameplay, Oracle parser, canonical `ToOracle` round-trip,
active/passive controller attribution, partial & full damage removal, fizzled
targeted spells (CR 608.2b), noncreature marked damage (CR 120.6), phasing
(CR 702.26b), `-1 / -1` counter preservation, CR 704.5g lethal damage vs.
CR 704.5h deathtouch SBA separation, *Wolverine, Fierce Fighter* sequential vs.
simultaneous combat damage / prevention / infect / Layer 6, non-`.self` / emblem
static `healOtherDamageWhenDealt`, *Dr. McCoy, Surly Surgeon*, Layer-3
`HasTextChange`, 3-player FFA & Two-Headed Giant, and `Game.replayEvents`
determinism tests covering **CR 701.69a**:

> **701.69a** To heal damage already dealt to a permanent, remove that marked damage
> from that permanent. If an effect states that damage already dealt to a permanent
> "is healed," that permanent's controller removes all marked damage from that
> permanent.
-/

namespace Mtg.Engine.Tests.Heal

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def hlMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def hlPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:40] do
    if cur.over || cur.pending != .none || cur.stack.isEmpty then break
    match cur.actor with
    | none => break
    | some p =>
      match cur.apply p .pass with
      | .ok g' => cur := g'
      | .error _ => break
  return cur

private def hlCastTargeted (g : Game) (p : PlayerId) (id : ObjectId) (t : Target) : Game :=
  hlPassAll (mustApply (proposeTargeted g p id t) p .pay)

private def hlCastUntargeted (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  hlPassAll (mustApply (mustApply g p (.cast id)) p .pay)

private def hlCastXTargeted (g : Game) (p : PlayerId) (id : ObjectId) (x : Nat) (t : Target) : Game :=
  hlPassAll (mustApply (mustApply (mustApply (mustApply g p (.cast id)) p (.chooseX x)) p (.target t)) p .pay)

private def hlReplayOk (g : Game) : Bool :=
  Game.replayEvents g.events == g

private def hlRoundTripOk (lines : List String) : Bool :=
  let srcText := String.intercalate "\n" lines
  match parseOracleCard srcText with
  | .error _ => false
  | .ok card =>
    match parseOracleCard (renderFullOracle card) with
    | .error _ => false
    | .ok reparsed => card == reparsed

/-! ### 1. Oracle Parser, AST, Canonical `ToOracle` Round-Trip & Layer-3 `HasTextChange` -/

private def hlPassiveAllCard : CardDef :=
  fromOracle [
    "Passive Full Heal Test",
    "{W}",
    "Instant",
    "All damage already dealt to target creature is healed."
  ]

private def hlActiveAllCard : CardDef :=
  fromOracle [
    "Active Full Heal Test",
    "{W}",
    "Instant",
    "Heal all damage already dealt to target creature."
  ]

private def hlActiveMarkedCard : CardDef :=
  fromOracle [
    "Active Marked Heal Test",
    "{W}",
    "Instant",
    "Heal all damage marked on target creature."
  ]

private def hlRemoveAllDamageCard : CardDef :=
  fromOracle [
    "Remove All Damage Test",
    "{W}",
    "Instant",
    "Remove all damage from target creature."
  ]

private def hlActivePartialCard : CardDef :=
  fromOracle [
    "Active Partial Heal Test",
    "{W}",
    "Instant",
    "Heal 2 damage already dealt to target creature."
  ]

private def hlPassivePartialCard : CardDef :=
  fromOracle [
    "Passive Partial Heal Test",
    "{W}",
    "Instant",
    "2 damage already dealt to target creature is healed."
  ]

private def hlPartialXCard : CardDef :=
  fromOracle [
    "Variable Heal Test",
    "{X}{W}",
    "Instant",
    "Heal X damage already dealt to target creature."
  ]

private def hlMassHealCard : CardDef :=
  fromOracle [
    "Mass Heal Test",
    "{1}{W}",
    "Instant",
    "All damage already dealt to each creature you control is healed."
  ]

private def hlDamageThenHealCard : CardDef :=
  fromOracle [
    "Damage Then Heal Test",
    "{R}{W}",
    "Instant",
    "This spell deals 3 damage to target creature. Then heal 2 damage already dealt to that creature."
  ]

private def hlPermHealCard : CardDef :=
  fromOracle [
    "Permanent Heal Test",
    "{W}",
    "Instant",
    "All damage already dealt to target permanent is healed."
  ]

private def hlAuraHealOtherCard : CardDef :=
  fromOracle [
    "Team Regeneration Field",
    "{2}{G}",
    "Enchantment",
    "If damage would be dealt to a creature you control, instead that damage is dealt, but all other damage already dealt to it is healed."
  ]

private def hlCondHealOtherCard : CardDef :=
  fromOracle [
    "Turn Healing Factor",
    "{2}{G}",
    "Creature — Mutant",
    "3/4",
    "As long as it's your turn, if damage would be dealt to this creature, instead that damage is dealt, but all other damage already dealt to it is healed."
  ]

private def hlPreventFieldCard : CardDef :=
  fromOracle [
    "Prevent All Field",
    "{1}{W}",
    "Enchantment",
    "Prevent all damage that would be dealt to creatures you control."
  ]

#guard hlPassiveAllCard.modellingError?.isNone
#guard hlActiveAllCard.modellingError?.isNone
#guard hlActiveMarkedCard.modellingError?.isNone
#guard hlRemoveAllDamageCard.modellingError?.isNone
#guard hlActivePartialCard.modellingError?.isNone
#guard hlPassivePartialCard.modellingError?.isNone
#guard hlPartialXCard.modellingError?.isNone
#guard hlMassHealCard.modellingError?.isNone
#guard hlDamageThenHealCard.modellingError?.isNone
#guard hlPermHealCard.modellingError?.isNone
#guard hlAuraHealOtherCard.modellingError?.isNone
#guard hlCondHealOtherCard.modellingError?.isNone
#guard hlPreventFieldCard.modellingError?.isNone

#guard hlRoundTripOk [
  "Passive Full Heal Test", "{W}", "Instant",
  "All damage already dealt to target creature is healed."
]
#guard hlRoundTripOk [
  "Active Full Heal Test", "{W}", "Instant",
  "Heal all damage already dealt to target creature."
]
#guard hlRoundTripOk [
  "Active Partial Heal Test", "{W}", "Instant",
  "Heal 2 damage already dealt to target creature."
]
#guard hlRoundTripOk [
  "Passive Partial Heal Test", "{W}", "Instant",
  "2 damage already dealt to target creature is healed."
]
#guard hlRoundTripOk [
  "Variable Heal Test", "{X}{W}", "Instant",
  "Heal X damage already dealt to target creature."
]
#guard hlRoundTripOk [
  "Mass Heal Test", "{1}{W}", "Instant",
  "All damage already dealt to each creature you control is healed."
]
#guard hlRoundTripOk [
  "Team Regeneration Field", "{2}{G}", "Enchantment",
  "If damage would be dealt to a creature you control, instead that damage is dealt, but all other damage already dealt to it is healed."
]
#guard hlRoundTripOk [
  "Turn Healing Factor", "{2}{G}", "Creature — Mutant", "3/4",
  "As long as it's your turn, if damage would be dealt to this creature, instead that damage is dealt, but all other damage already dealt to it is healed."
]
#guard hlRoundTripOk [
  "Wolverine, Fierce Fighter", "{2}{R}{G}", "Legendary Creature — Mutant Berserker Hero", "3/5",
  "Haste",
  "When Wolverine enters, he fights up to one other target creature.",
  "If damage would be dealt to Wolverine, instead that damage is dealt, but all other damage already dealt to him is healed."
]

-- AST structure verification (active vs passive, full vs partial, non-self static subject + condition).
#guard
  match hlPassiveAllCard.spellEffect, hlActiveAllCard.spellEffect,
      hlActivePartialCard.spellEffect, hlPassivePartialCard.spellEffect with
  | some ep, some ea, some eap, some epp =>
    ep.body == .permanent (.healDamage (.target 0) none true) &&
    ea.body == .permanent (.healDamage (.target 0) none false) &&
    eap.body == .permanent (.healDamage (.target 0) (some (.const 2)) false) &&
    epp.body == .permanent (.healDamage (.target 0) (some (.const 2)) true)
  | _, _, _, _ => false

#guard
  match hlAuraHealOtherCard.staticAbilities[0]?, hlCondHealOtherCard.staticAbilities[0]? with
  | some (StaticAbility.replacement none (.healOtherDamageWhenDealt (.matching _))),
    some (StaticAbility.replacement (some .isYourTurn) (.healOtherDamageWhenDealt .self)) => true
  | _, _ => false

-- Layer-3 HasTextChange functoriality on PermanentOp.healDamage & healOtherDamageWhenDealt.
#guard
  let tc : Array TextChange := #[.replaceCreatureType .goblin .elf]
  let op : PermanentOp := .healDamage (.inZones .battlefield (.hasSubtype (.literal .goblin))) none true
  HasTextChange.applyTextChanges tc op ==
    .healDamage (.inZones .battlefield (.hasSubtype (.literal .elf))) none true

#guard
  let tc : Array TextChange := #[.replaceCreatureType .goblin .elf]
  let sp : StaticReplacementSpec :=
    .healOtherDamageWhenDealt (.matching { zones := .battlefield, pred := .hasSubtype (.literal .goblin) })
  HasTextChange.applyTextChanges tc sp ==
    .healOtherDamageWhenDealt (.matching { zones := .battlefield, pred := .hasSubtype (.literal .elf) })

/-! ### 2. One-Shot Active & Passive Healing, Controller Attribution, Fizzling & Partial Clamping -/

-- Passive `"All damage already dealt to target creature is healed."` on opponent's damaged creature:
-- clears all marked damage and attributes removal to the creature's controller (CR 701.69a).
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 4
  let g0 := addPermanent hlMain giant ⟨1⟩ ⟨1⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := setMarkedDamage g0 bId 3
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlPassiveAllCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Passive Full Heal Test"
  let evBefore := g0.events.size
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent bId)
  let healedEvs := (g1.events.extract evBefore g1.events.size).filter fun ev =>
    match ev with | .rules _ (.damage (.markedCleared ids)) _ _ => ids.contains bId | _ => false
  let ctrlIsBob := healedEvs.any fun ev =>
    match ev with | .rules _ _ (.oneShotEffect _ _ (some c)) _ => c == ⟨1⟩ | _ => false
  (namedPermanent g1 "Hill Giant").status.damage == 0 &&
    healedEvs.size == 1 && ctrlIsBob && hlReplayOk g1

-- Active `"Remove all damage from target creature."` removes all marked damage and attributes
-- removal to the spell's controller.
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 4
  let g0 := addPermanent hlMain giant ⟨1⟩ ⟨1⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := setMarkedDamage g0 bId 3
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlRemoveAllDamageCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Remove All Damage Test"
  let evBefore := g0.events.size
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent bId)
  let ctrlIsAlice := (g1.events.extract evBefore g1.events.size).any fun ev =>
    match ev with
    | .rules _ (.damage (.markedCleared ids)) (.oneShotEffect _ _ (some c)) _ =>
      ids.contains bId && c == ⟨0⟩
    | _ => false
  (namedPermanent g1 "Hill Giant").status.damage == 0 && ctrlIsAlice && hlReplayOk g1

-- Active partial heal (`"Heal 2 damage already dealt to target creature."`) reduces 3 → 1 and
-- attributes removal to spell's controller; a second cast reduces 1 → 0 (clamping at 0).
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 4
  let g0 := addPermanent hlMain giant ⟨1⟩ ⟨1⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := setMarkedDamage g0 bId 3
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 4) hlActivePartialCard ⟨0⟩
  let sp1 := handCardNamed g0 ⟨0⟩ "Active Partial Heal Test"
  let ev1 := g0.events.size
  let g1 := hlCastTargeted g0 ⟨0⟩ sp1.id (.permanent bId)
  let dmg1 := (namedPermanent g1 "Hill Giant").status.damage
  let remEv1 := (g1.events.extract ev1 g1.events.size).any fun ev =>
    match ev with
    | .rules _ (.damage (.markedRemoved oid 2)) (.oneShotEffect _ _ (some c)) _ => oid == bId && c == ⟨0⟩
    | _ => false
  let g1 := addToHand g1 hlActivePartialCard ⟨0⟩
  let sp2 := handCardNamed g1 ⟨0⟩ "Active Partial Heal Test"
  let ev2 := g1.events.size
  let g2 := hlCastTargeted g1 ⟨0⟩ sp2.id (.permanent bId)
  let dmg2 := (namedPermanent g2 "Hill Giant").status.damage
  let remEv2 := (g2.events.extract ev2 g2.events.size).any fun ev =>
    match ev with | .rules _ (.damage (.markedRemoved oid 1)) _ _ => oid == bId | _ => false
  dmg1 == 1 && remEv1 && dmg2 == 0 && remEv2 && hlReplayOk g2

-- Healing an undamaged creature emits ZERO markedCleared / markedRemoved events.
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 4
  let g0 := addPermanent hlMain giant ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlActiveAllCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Active Full Heal Test"
  let ev0 := g0.events.size
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent bId)
  let noHealEv := (g1.events.extract ev0 g1.events.size).all fun ev =>
    match ev.change with
    | .rules (.damage (.markedCleared _)) | .rules (.damage (.markedRemoved _ _)) => false
    | _ => true
  noHealEv && (namedPermanent g1 "Hill Giant").status.damage == 0 && hlReplayOk g1

-- Variable `{X}` heal with `X = 0` is a clean no-op; `X = 2` heals 2 damage.
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 5
  let g0 := addPermanent hlMain giant ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := setMarkedDamage g0 bId 4
  let g0a := addToHand (withWhiteMana g0 ⟨0⟩ 5) hlPartialXCard ⟨0⟩
  let spA := handCardNamed g0a ⟨0⟩ "Variable Heal Test"
  let gX0 := hlCastXTargeted g0a ⟨0⟩ spA.id 0 (.permanent bId)
  let g0b := addToHand (withWhiteMana g0 ⟨0⟩ 5) hlPartialXCard ⟨0⟩
  let spB := handCardNamed g0b ⟨0⟩ "Variable Heal Test"
  let gX2 := hlCastXTargeted g0b ⟨0⟩ spB.id 2 (.permanent bId)
  (namedPermanent gX0 "Hill Giant").status.damage == 4 &&
    (namedPermanent gX2 "Hill Giant").status.damage == 2 &&
    hlReplayOk gX0 && hlReplayOk gX2

-- CR 608.2b: Targeted Heal spell fizzles cleanly when its sole target leaves the battlefield
-- before resolution (zero heal events emitted, spell goes to graveyard).
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 4
  let g0 := addPermanent hlMain giant ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := setMarkedDamage g0 bId 3
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlPassiveAllCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Passive Full Heal Test"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sp.id (.permanent bId)) ⟨0⟩ .pay
  let g2 := g1.moveToOwnerGraveyard (namedPermanent g1 "Hill Giant") "sacrificed"
  let ev0 := g2.events.size
  let g3 := hlPassAll g2
  let noHealEv := (g3.events.extract ev0 g3.events.size).all fun ev =>
    match ev.change with
    | .rules (.damage (.markedCleared _)) | .rules (.damage (.markedRemoved _ _)) => false
    | _ => true
  noHealEv && g3.stack.isEmpty && !onBattlefield g3 "Hill Giant" && hlReplayOk g3

-- Mass heal (`"All damage already dealt to each creature you control is healed."`):
-- heals all damaged controlled creatures while leaving opponent's damaged creature untouched.
#guard
  let bearA := creature "Bear A" (ManaCost.ofGeneric 2) #[] 3 3
  let bearB := creature "Bear B" (ManaCost.ofGeneric 2) #[] 3 4
  let oppBear := creature "Opp Bear" (ManaCost.ofGeneric 2) #[] 3 4
  let g0 := addPermanent (addPermanent (addPermanent hlMain bearA ⟨0⟩ ⟨0⟩) bearB ⟨0⟩ ⟨0⟩) oppBear ⟨1⟩ ⟨1⟩
  let g0 := setMarkedDamage g0 (namedPermanent g0 "Bear A").id 2
  let g0 := setMarkedDamage g0 (namedPermanent g0 "Bear B").id 3
  let g0 := setMarkedDamage g0 (namedPermanent g0 "Opp Bear").id 2
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 3) hlMassHealCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Mass Heal Test"
  let g1 := hlCastUntargeted g0 ⟨0⟩ sp.id
  (namedPermanent g1 "Bear A").status.damage == 0 &&
    (namedPermanent g1 "Bear B").status.damage == 0 &&
    (namedPermanent g1 "Opp Bear").status.damage == 2 &&
    hlReplayOk g1

/-! ### 3. Mid-Resolution Lethal Damage Survival, Noncreature Marked Damage, Phasing, Counters & Deathtouch -/

-- Mid-resolution heal (CR 704.3 / 704.5g): dealing 3 damage to a 3/3 and then healing 2 damage
-- within the same spell resolution leaves 1 marked damage when SBAs run, so the 3/3 survives!
#guard
  let bear := creature "Centaur Courser" (ManaCost.ofGeneric 3) #[] 3 3
  let g0 := addPermanent hlMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Centaur Courser").id
  let g0 := withRedMana (withWhiteMana g0 ⟨0⟩ 2) ⟨0⟩ 2
  let g0 := addToHand g0 hlDamageThenHealCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Damage Then Heal Test"
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent bId)
  onBattlefield g1 "Centaur Courser" &&
    (namedPermanent g1 "Centaur Courser").status.damage == 1 &&
    hlReplayOk g1

-- CR 120.6: A noncreature permanent (e.g. a Vehicle that took damage while animated and is no
-- longer a creature) still has its marked damage healed by `"All damage already dealt to target
-- permanent is healed."`.
#guard
  let veh : CardDef :=
    { name := "Sky Skiff", types := #[.artifact], subtypes := #[.vehicle],
      power := some (.fixed 2), toughness := some (.fixed 3) }
  let g0 := addPermanent hlMain veh ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent g0 "Sky Skiff").id
  let g0 := setMarkedDamage g0 vId 2
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlPermHealCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Permanent Heal Test"
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent vId)
  !g1.isCreature (namedPermanent g1 "Sky Skiff") &&
    (namedPermanent g1 "Sky Skiff").status.damage == 0 &&
    hlReplayOk g1

-- CR 702.26b: A phased-out permanent is unaffected by mass healing.
#guard
  let bear := creature "Phased Bear" (ManaCost.ofGeneric 2) #[] 3 4
  let g0 := addPermanent hlMain bear ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Phased Bear").id
  let g0 := setMarkedDamage g0 bId 2
  let g0 := g0.record (GameEvent.phasedOut g0.turnNumber (g0.snapshot (namedPermanent g0 "Phased Bear"))
    (cause := .gameRule .staticAbility))
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 3) hlMassHealCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Mass Heal Test"
  let g1 := hlCastUntargeted g0 ⟨0⟩ sp.id
  (g1.findObject? bId).map (·.status.damage) == some 2 && hlReplayOk g1

-- CR 120.3d / 701.69a: Healing removes marked damage ONLY — `-1 / -1` counters from Infect/Wither
-- remain untouched.
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 4 5
  let g0 := addPermanent hlMain giant ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := g0.recordPutCounters bId .minusOneMinusOne 2 (byPlayer := some ⟨1⟩)
  let g0 := setMarkedDamage g0 bId 2
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlPassiveAllCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Passive Full Heal Test"
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent bId)
  let cur := namedPermanent g1 "Hill Giant"
  cur.status.damage == 0 && cur.status.counterCount .minusOneMinusOne == 2 && hlReplayOk g1

-- CR 704.5h vs CR 701.69a: Healing marked damage after deathtouch damage within the same SBA
-- window clears marked damage to 0, yet CR 704.5h STILL destroys the creature because it was
-- dealt damage by a source with deathtouch since the last SBA check.
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 5
  let viper := creature "Deadly Viper" (ManaCost.ofGeneric 1) #[] 1 1 (keywords := #[Keyword.deathtouch])
  let g0 := addPermanent (addPermanent hlMain giant ⟨0⟩ ⟨0⟩) viper ⟨1⟩ ⟨1⟩
  let gId := (namedPermanent g0 "Hill Giant").id
  let vObj := namedPermanent g0 "Deadly Viper"
  let vSnap := g0.snapshot vObj
  let g1 := g0.applyMarkedDamage (namedPermanent g0 "Hill Giant") vSnap 1 false
    (.oneShotEffect none (some vObj.id) (some ⟨1⟩)) "" (deathtouch := true)
  let (g2, rem) := g1.healPermanentDamage (namedPermanent g1 "Hill Giant") none
    (.oneShotEffect none none (some ⟨0⟩)) true
  let dmgCleared := (namedPermanent g2 "Hill Giant").status.damage == 0
  let dtStillTrue := g2.deathtouchDealtSinceLastSba gId
  let g3 := g2.checkSBA
  rem == 1 && dmgCleared && dtStillTrue && !onBattlefield g3 "Hill Giant" && hlReplayOk g3

/-! ### 4. *Wolverine, Fierce Fighter* — Sequential vs. Simultaneous Damage, Prevention, Infect & Layer 6 -/

-- Sequential noncombat damage: 3 damage followed by 2 damage heals the 3 and leaves 2 (survives!).
#guard
  let g0 := addPermanent hlMain wolverineFierceFighter ⟨0⟩ ⟨0⟩
  let g1 := g0.dealDamageToPermanent (namedPermanent g0 "Wolverine, Fierce Fighter") 3
  let g2 := g1.dealDamageToPermanent (namedPermanent g1 "Wolverine, Fierce Fighter") 2
  let g3 := g2.checkSBA
  onBattlefield g3 "Wolverine, Fierce Fighter" &&
    (namedPermanent g3 "Wolverine, Fierce Fighter").status.damage == 2 &&
    hlReplayOk g3

-- Simultaneous combat damage (CR 510.2 / CR 701.69a): 3/5 Wolverine blocked by TWO 3/3 blockers
-- takes 3 + 3 = 6 simultaneous damage in the SAME combat damage batch and DIES!
#guard
  let blockerA := creature "Centaur A" (ManaCost.ofGeneric 3) #[] 3 3
  let blockerB := creature "Centaur B" (ManaCost.ofGeneric 3) #[] 3 3
  let g0 := addPermanent (addPermanent (addPermanent hlMain wolverineFierceFighter ⟨0⟩ ⟨0⟩)
    blockerA ⟨1⟩ ⟨1⟩) blockerB ⟨1⟩ ⟨1⟩
  let wId := (namedPermanent g0 "Wolverine, Fierce Fighter").id
  let aId := (namedPermanent g0 "Centaur A").id
  let bId := (namedPermanent g0 "Centaur B").id
  let g0 := setMarkedDamage g0 wId 2
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[wId])
  let g3 := skipToPending g2 .declareBlockers 80
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(aId, wId), (bId, wId)])
  let g5 := skipTo g4 .postcombatMain 80
  !onBattlefield g5 "Wolverine, Fierce Fighter" && hlReplayOk g5

-- First strike + regular combat damage (CR 510.4): 3/5 Wolverine blocked by a 3/3 First strike
-- blocker and a 3/3 normal blocker takes 3 in first-strike step, then heals that 3 when taking 3
-- in the regular combat damage step — SURVIVES with 3 marked damage!
#guard
  let fsBlocker := creature "Knight A" (ManaCost.ofGeneric 3) #[] 3 3 (keywords := #[Keyword.firstStrike])
  let regBlocker := creature "Centaur B" (ManaCost.ofGeneric 3) #[] 3 3
  let g0 := addPermanent (addPermanent (addPermanent hlMain wolverineFierceFighter ⟨0⟩ ⟨0⟩)
    fsBlocker ⟨1⟩ ⟨1⟩) regBlocker ⟨1⟩ ⟨1⟩
  let wId := (namedPermanent g0 "Wolverine, Fierce Fighter").id
  let aId := (namedPermanent g0 "Knight A").id
  let bId := (namedPermanent g0 "Centaur B").id
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[wId])
  let g3 := skipToPending g2 .declareBlockers 80
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(aId, wId), (bId, wId)])
  let g5 := skipTo g4 .postcombatMain 80
  onBattlefield g5 "Wolverine, Fierce Fighter" &&
    (namedPermanent g5 "Wolverine, Fierce Fighter").status.damage == 3 &&
    hlReplayOk g5

-- Prevented damage (CR 120.8 / 615) through `replaceDamage`: when an active prevention effect
-- prevents all incoming damage to Wolverine, prior marked damage is NOT healed!
#guard
  let g0 := addPermanent (addPermanent hlMain wolverineFierceFighter ⟨0⟩ ⟨0⟩)
    hlPreventFieldCard ⟨0⟩ ⟨0⟩
  let wId := (namedPermanent g0 "Wolverine, Fierce Fighter").id
  let g0 := setMarkedDamage g0 wId 3
  let g1 := g0.dealDamageToPermanent (namedPermanent g0 "Wolverine, Fierce Fighter") 2
  (namedPermanent g1 "Wolverine, Fierce Fighter").status.damage == 3 && hlReplayOk g1

-- Infect/Wither damage dealt to damaged Wolverine heals his prior marked damage AND places `-1 / -1`
-- counters (CR 120.3d / 701.69a).
#guard
  let g0 := addPermanent hlMain wolverineFierceFighter ⟨0⟩ ⟨0⟩
  let wObj := namedPermanent g0 "Wolverine, Fierce Fighter"
  let g0 := setMarkedDamage g0 wObj.id 3
  let g1 := g0.applyMarkedDamage (namedPermanent g0 "Wolverine, Fierce Fighter")
    { name := "Blight Mamba", owner := ⟨1⟩, controller := some ⟨1⟩ } 1 false
    (.oneShotEffect none none (some ⟨1⟩)) "" (infect := true)
  let w1 := namedPermanent g1 "Wolverine, Fierce Fighter"
  w1.status.damage == 0 && w1.status.counterCount .minusOneMinusOne == 1 && hlReplayOk g1

-- Layer 6 ability removal disables Wolverine's `healOtherDamageWhenDealt` (sequential damage
-- accumulates to lethal 3 + 3 = 6 and kills Wolverine).
#guard
  let g0 := addPermanent hlMain wolverineFierceFighter ⟨0⟩ ⟨0⟩
  let wId := (namedPermanent g0 "Wolverine, Fierce Fighter").id
  let g0 := g0.createEffect (.layered (.objects #[wId]) (.abilities {} .all) .untilEndOfTurn)
  let g1 := g0.dealDamageToPermanent (namedPermanent g0 "Wolverine, Fierce Fighter") 3
  let g2 := g1.dealDamageToPermanent (namedPermanent g1 "Wolverine, Fierce Fighter") 3
  let g3 := g2.checkSBA
  !onBattlefield g3 "Wolverine, Fierce Fighter" && hlReplayOk g3

/-! ### 5. Non-`.self` Subjects, Command-Zone Emblems (CR 114.4) & *Dr. McCoy, Surly Surgeon* -/

-- Non-`.self` enchantment (`Team Regeneration Field`) heals prior marked damage on controlled
-- creatures when new sequential damage is dealt, without affecting opponent's creatures.
#guard
  let bearA := creature "Own Giant" (ManaCost.ofGeneric 3) #[] 3 5
  let bearB := creature "Opp Giant" (ManaCost.ofGeneric 3) #[] 3 5
  let g0 := addPermanent (addPermanent (addPermanent hlMain hlAuraHealOtherCard ⟨0⟩ ⟨0⟩)
    bearA ⟨0⟩ ⟨0⟩) bearB ⟨1⟩ ⟨1⟩
  let g1 := g0.dealDamageToPermanent (namedPermanent g0 "Own Giant") 3
  let g1 := g1.dealDamageToPermanent (namedPermanent g1 "Own Giant") 2
  let g2 := g1.dealDamageToPermanent (namedPermanent g1 "Opp Giant") 3
  let g2 := g2.dealDamageToPermanent (namedPermanent g2 "Opp Giant") 2
  (namedPermanent g2 "Own Giant").status.damage == 2 &&
    (namedPermanent g2 "Opp Giant").status.damage == 5 &&
    hlReplayOk g2

-- Command-zone emblem (CR 114.4) with `healOtherDamageWhenDealt (.matching ...)` works identically.
#guard
  let embCard : CardDef := {
    name := "Healing Emblem"
    types := #[]
    staticAbilities := hlAuraHealOtherCard.staticAbilities
  }
  let bear := creature "Emblem Giant" (ManaCost.ofGeneric 3) #[] 3 5
  let g0 := addPermanent hlMain bear ⟨0⟩ ⟨0⟩
  let g0 := g0.createCommandObject ⟨0⟩ embCard
  let g1 := g0.dealDamageToPermanent (namedPermanent g0 "Emblem Giant") 3
  let g2 := g1.dealDamageToPermanent (namedPermanent g1 "Emblem Giant") 2
  (namedPermanent g2 "Emblem Giant").status.damage == 2 && hlReplayOk g2

-- Conditional static `Turn Healing Factor`: heals on controller's turn, accumulates on opponent's turn.
#guard
  let g0 := addPermanent hlMain hlCondHealOtherCard ⟨0⟩ ⟨0⟩
  let g1 := g0.dealDamageToPermanent (namedPermanent g0 "Turn Healing Factor") 2
  let g2 := g1.dealDamageToPermanent (namedPermanent g1 "Turn Healing Factor") 2
  let onOwnTurnOk := (namedPermanent g2 "Turn Healing Factor").status.damage == 2
  let gOpp0 := readyControlledForTurn g0 ⟨1⟩
  let gOpp1 := gOpp0.dealDamageToPermanent (namedPermanent gOpp0 "Turn Healing Factor") 2
  let gOpp2 := gOpp1.dealDamageToPermanent (namedPermanent gOpp1 "Turn Healing Factor") 2
  let onOppTurnOk := (namedPermanent gOpp2 "Turn Healing Factor").status.damage == 4
  onOwnTurnOk && onOppTurnOk && hlReplayOk g2 && hlReplayOk gOpp2

-- *Dr. McCoy, Surly Surgeon*: saving a DAMAGED creature with a `+1 / +1` counter removes all
-- `+1 / +1` counters, heals all marked damage, and attributes removal to the creature's controller.
#guard
  let ogre := creature "Gray Ogre" (ManaCost.ofGeneric 3) #[] 2 2
  let g0 := addPermanent (addPermanent hlMain drMcCoySurlySurgeon ⟨0⟩ ⟨0⟩) ogre ⟨0⟩ ⟨0⟩
  let oId := (namedPermanent g0 "Gray Ogre").id
  let g0 := g0.addPlusOnePlusOneTo (namedPermanent g0 "Gray Ogre") 2
  let g0 := setMarkedDamage g0 oId 2
  let ev0 := g0.events.size
  let g1 := g0.destroyPermanent (namedPermanent g0 "Gray Ogre")
    (cause := some (.oneShotEffect none none (some ⟨1⟩)))
  let healedEvs := (g1.events.extract ev0 g1.events.size).filter fun ev =>
    match ev with | .rules _ (.damage (.markedCleared ids)) _ _ => ids.contains oId | _ => false
  let ctrlIsAlice := healedEvs.any fun ev =>
    match ev with
    | .rules _ _ (.replaced _ (.oneShotEffect _ _ (some c))) _
    | .rules _ _ (.oneShotEffect _ _ (some c)) _ => c == ⟨0⟩
    | _ => false
  onBattlefield g1 "Gray Ogre" &&
    (namedPermanent g1 "Gray Ogre").status.plusOnePlusOne == 0 &&
    (namedPermanent g1 "Gray Ogre").status.damage == 0 &&
    healedEvs.size == 1 && ctrlIsAlice && hlReplayOk g1

-- *Dr. McCoy, Surly Surgeon*: saving an UNDAMAGED creature from a destroy effect removes `+1 / +1`
-- counters and emits ZERO spurious `damageMarkedCleared` events.
#guard
  let ogre := creature "Gray Ogre" (ManaCost.ofGeneric 3) #[] 2 2
  let g0 := addPermanent (addPermanent hlMain drMcCoySurlySurgeon ⟨0⟩ ⟨0⟩) ogre ⟨0⟩ ⟨0⟩
  let ogreObj := namedPermanent g0 "Gray Ogre"
  let g0 := g0.addPlusOnePlusOneTo ogreObj 1
  let ev0 := g0.events.size
  let g1 := g0.destroyPermanent (namedPermanent g0 "Gray Ogre")
  let noSpuriousClear := (g1.events.extract ev0 g1.events.size).all fun ev =>
    match ev.change with | .rules (.damage (.markedCleared _)) => false | _ => true
  onBattlefield g1 "Gray Ogre" &&
    (namedPermanent g1 "Gray Ogre").status.plusOnePlusOne == 0 &&
    noSpuriousClear && hlReplayOk g1

/-! ### 6. Multiplayer (3-Player FFA, Two-Headed Giant CR 810.5) & `Agent.choose` -/

-- 3-player FFA: Alice casts passive heal targeting Charlie's damaged creature; damage is cleared,
-- attributed to Charlie (`⟨2⟩`), while Bob's damaged creature stays untouched.
#guard
  let g0 := emptyHand (emptyHand (emptyHand miniThreePlayer ⟨0⟩) ⟨1⟩) ⟨2⟩
  let bobBear := creature "Bob Bear" (ManaCost.ofGeneric 2) #[] 3 4
  let charlieBear := creature "Charlie Bear" (ManaCost.ofGeneric 2) #[] 3 4
  let g0 := addPermanent (addPermanent g0 bobBear ⟨1⟩ ⟨1⟩) charlieBear ⟨2⟩ ⟨2⟩
  let cId := (namedPermanent g0 "Charlie Bear").id
  let g0 := setMarkedDamage g0 (namedPermanent g0 "Bob Bear").id 2
  let g0 := setMarkedDamage g0 cId 3
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlPassiveAllCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Passive Full Heal Test"
  let ev0 := g0.events.size
  let g1 := hlCastTargeted g0 ⟨0⟩ sp.id (.permanent cId)
  let ctrlIsCharlie := (g1.events.extract ev0 g1.events.size).any fun ev =>
    match ev with
    | .rules _ (.damage (.markedCleared ids)) (.oneShotEffect _ _ (some c)) _ =>
      ids.contains cId && c == ⟨2⟩
    | _ => false
  (namedPermanent g1 "Charlie Bear").status.damage == 0 &&
    (namedPermanent g1 "Bob Bear").status.damage == 2 &&
    ctrlIsCharlie && hlReplayOk g1

-- In Two-Headed Giant, `"All damage already dealt to each creature you control is healed."`
-- heals only the caster's creatures, not their teammate's creatures (CR 810.5).
#guard
  let g0 := emptyHand (emptyHand miniTwoHeadedGiant ⟨0⟩) ⟨1⟩
  let bear0 := creature "P0 Bear" (ManaCost.ofGeneric 2) #[] 3 4
  let bear1 := creature "P1 Teammate Bear" (ManaCost.ofGeneric 2) #[] 3 4
  let g0 := addPermanent (addPermanent g0 bear0 ⟨0⟩ ⟨0⟩) bear1 ⟨1⟩ ⟨1⟩
  let g0 := setMarkedDamage g0 (namedPermanent g0 "P0 Bear").id 2
  let g0 := setMarkedDamage g0 (namedPermanent g0 "P1 Teammate Bear").id 2
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 3) hlMassHealCard ⟨0⟩
  let sp := handCardNamed g0 ⟨0⟩ "Mass Heal Test"
  let g1 := hlCastUntargeted g0 ⟨0⟩ sp.id
  (namedPermanent g1 "P0 Bear").status.damage == 0 &&
    (namedPermanent g1 "P1 Teammate Bear").status.damage == 2 &&
    hlReplayOk g1

-- `Agent.choose` handles a game state containing a Heal spell in hand without error.
#guard
  let giant := creature "Hill Giant" (ManaCost.ofGeneric 3) #[] 3 4
  let g0 := addPermanent hlMain giant ⟨0⟩ ⟨0⟩
  let bId := (namedPermanent g0 "Hill Giant").id
  let g0 := setMarkedDamage g0 bId 2
  let g0 := addToHand (withWhiteMana g0 ⟨0⟩ 2) hlPassiveAllCard ⟨0⟩
  match Agent.choose g0 ⟨0⟩ with
  | .some act => (g0.apply ⟨0⟩ act).isOk
  | .none => false

end Mtg.Engine.Tests.Heal
