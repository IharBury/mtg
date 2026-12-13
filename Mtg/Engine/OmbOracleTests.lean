import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from OmbOracleTests.lean
/-!
# Omenpaths Bonus Sheet (OMB) Oracle rulings table invariants

Every official Gatherer judge ruling for *Omenpaths Bonus Sheet* (OMB) is
recorded in `uniqueOracleRulings`. All 118 unique Gatherer OMB rulings (across
31 unique ruled OMB cards; the remaining 9 OMB cards have no official Gatherer
rulings) are shared with *Source Material Cards* / *Marvel Universe* (MAR) and
earlier sets, adding no new ruling ids. Full OMB catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks for OMB Oracle rulings live in `Mtg.Engine.OmbOracleTests2`
(alongside shared MAR/earlier-set checks in `Mtg.Engine.MarOracleTests2` and
`Mtg.Engine.MarOracleTests3`), and OMB card smoke checks live in
`Mtg.Engine.Tests.OmenpathsBonusSheet`.
-/

namespace Mtg.Engine.OmbRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueOmbOracleRulingCount == 118
#guard uniqueOmbOracleRulings.all (fun r => (ombRuling r.id).id == r.id)
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "omb"))
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard (uniqueOmbOracleRulings.filter (fun r => r.sets.all (· == "omb"))).size == 0

end Mtg.Engine.OmbRulingTests.Part1

-- Merged from OmbOracleTests2.lean
/-
# Engine behavior for Omenpaths Bonus Sheet (OMB) judge rulings (part 2)

Live `Game` checks for official Gatherer OMB Oracle rulings across OMB cards
(complementing shared MAR checks in `Mtg.Engine.MarOracleTests2` and
`Mtg.Engine.MarOracleTests3`):
- **`Alibou, Ancient Witness`** (`2912`, `2913`, `2914`): leaving the
  battlefield removes granted haste (preventing a summoning-sick artifact
  creature from attacking, while leaving an already-attacking artifact creature
  in combat), resolving with 0 tapped artifacts deals 0 damage and skips scry,
  and an illegal target fizzles the trigger without scrying.
- **`Clever Impersonator`** (`2923`, `2924`, `2927`, `2931`, `2932`): choosing
  not to copy enters as a 0/0 and dies to SBA (`2931`), non-targeting copy of
  an opponent's hexproof permanent (`2932`), copied permanent's ETB trigger
  fires (`2923`), tapped status and counters are not copied (`2924`), and `{X}`
  in a copied permanent's mana cost is 0 (`2927`).
- **`Hex`** (`2981`): requires six distinct creature targets to cast; if one
  becomes illegal before resolution, the remaining five are still destroyed.
- **`Leyline Binding`** (`162`, `2984`, `2985`, `2986`, `2988`, `2989`,
  `2990`): Domain counts distinct basic land types (duplicates and nonbasic
  subtypes such as Desert don't count; mana value stays 6), leaving before ETB
  resolves exiles nothing, and exiling a permanent detaches Equipment, removes
  counters, returns nontokens immediately on leaving, and leaves exiled tokens
  gone.
- **`Mindbreak Trap`** (`3011`, `3012`, `3013`, `3014`, `3015`, `3016`):
  alternative `{0}` cost checks whether a single opponent cast three or more
  spells this turn (regardless of resolution), leaves mana value at 4 (`3011`),
  applies cost increasers to the chosen cost (`3012`), exiles uncounterable
  spells from the stack (`3014`), and still allows paying normal `{2}{U}{U}`
  when the condition is met (`3016`).
- **`Parallel Lives`** (`3055`, `3056`): doubled tokens inherit effect
  modifiers (such as tapped and attacking), and two copies quadruple tokens.
- **`Rest in Peace`** (`3074`, `3075`, `3076`): a spell that destroys Rest in
  Peace exiles Rest in Peace and then enters its owner's graveyard (`3074`),
  discard triggers still fire when discarded cards go to exile (`3075`), and
  dies triggers do not fire while Rest in Peace is on the battlefield (`3076`).
- **`Rite of Replication`** (`46`, `62`, `1286`, `3078`, `3079`, `3082`):
  paying kicker `{5}` creates five token copies with unchanged mana value 4,
  triggers copied creatures' ETB abilities, ignores counters and tapped status,
  and treats `{X}` in mana cost as 0.
- **`Silkguard`** (`2606`, `2607`, `2608`): opponent-controlled Auras don't
  modify a creature (`2606`), any counter modifies a creature (`2607`), and
  attached Equipment modifies a creature regardless of controller (`2608`).
- **`Relentless Assault`** (`3071`, `3073`): resolves during a main phase to
  untap combat creatures and grant an extra combat and main phase where attack
  triggers fire again, while resolving outside a main phase adds no extra
  phases.
- **`Wedding Ring`** (`3136`): second and third abilities trigger for an
  opponent controlling any artifact named Wedding Ring, not only the token copy
  created by its ETB trigger.
- **`Path to Exile`** (`971`, `972`), **`Beast Within`** (`1362`),
  **`Heroic Intervention`** (`1527`, `1528`), **`Thrill of Possibility`**
  (`1654`), **`Reprieve`** (`154`), **`Arasta of the Endless Web`** (`995`),
  and **`Feed the Swarm`** (`2385`, `2386`, `2387`): live gameplay checks.
-/

namespace Mtg.Engine.OmbRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ombMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def passUntilPendingOmb (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOmb (mustApply g g.priority .pass) n

private def isErrOmb {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesOmb (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 2912–2914 — `Alibou, Ancient Witness` -/

#guard (ombRuling 2912).comment.contains "If Alibou leaves the battlefield, artifact creatures you control lose haste"
#guard (ombRuling 2913).comment.contains "If you control no tapped artifacts when the triggered ability resolves"
#guard (ombRuling 2914).comment.contains "If that target isn't legal as the triggered ability tries to resolve, it doesn't resolve and you don't scry"

#guard
  let artBot : CardDef := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let vigBot : CardDef := fromOracle ["Vig Bot", "{2}", "Artifact Creature — Construct", "2/2", "Vigilance"]
  -- 2912a: summoning-sick artifact creature loses haste if Alibou leaves before declare attackers
  let g0 := addPermanent ombMain alibouAncientWitness ⟨0⟩ ⟨0⟩
  let (g0, botObj) := g0.allocObject artBot ⟨0⟩ (.outside ⟨0⟩) none
  let (g0, botId) := g0.putOntoBattlefield botObj.id ⟨0⟩ (summoningSick := true)
  let hasHasteWithAlibou := g0.hasKeyword (g0.object! botId) (· == Keyword.haste)
  let g0 := withBlackMana (withRedMana (addToHand g0 terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let alib := namedPermanent g0 "Alibou, Ancient Witness"
  let term := handCardNamed g0 ⟨0⟩ "Terminate"
  let gNoAlib := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ term.id (.permanent alib.id)) ⟨0⟩ .pay) 40
  let gAtkNoAlib := skipToPending gNoAlib .declareAttackers 40
  let blockedAfterLeaving := !gNoAlib.hasKeyword (gNoAlib.object! botId) (· == Keyword.haste) &&
    isErrOmb (gAtkNoAlib.apply ⟨0⟩ (.declareAttackers #[botId]))
  -- 2912b & 2914: already-attacking artifact creature stays in combat if Alibou leaves;
  -- illegal target on Alibou's trigger fizzles without scrying!
  let gB0 := addPermanent (addPermanent (addPermanent ombMain alibouAncientWitness ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨0⟩ ⟨0⟩
  let (gB0, botB) := gB0.allocObject artBot ⟨0⟩ (.outside ⟨0⟩) none
  let (gB0, botBId) := gB0.putOntoBattlefield botB.id ⟨0⟩ (summoningSick := true)
  let gB0 := addToHand (addToHand gB0 terminate ⟨0⟩) terminate ⟨0⟩
  let gB1 := skipToPending gB0 .declareAttackers 40
  let gB2 := mustApply gB1 ⟨0⟩ (.declareAttackers #[botBId])
  let bearB := namedPermanent gB2 "Grizzly Bears"
  let gB3 := withBlackMana (withRedMana (mustApply gB2 ⟨0⟩ (.target (.permanent bearB.id))) ⟨0⟩ 4) ⟨0⟩ 4
  -- Destroy Alibou AND Bear in response: botB stays attacking (2912b), Alibou trigger fizzles with no scry (2914)
  let alibB := namedPermanent gB3 "Alibou, Ancient Witness"
  let term1 := handCardNamed gB3 ⟨0⟩ "Terminate"
  let gB4 := mustApply (proposeTargeted gB3 ⟨0⟩ term1.id (.permanent alibB.id)) ⟨0⟩ .pay
  let gB5 := passBoth gB4 -- resolves first Terminate (destroys Alibou)
  let stillAttacking := (gB5.object! botBId).status.attackingTarget.isSome
  let term2 := handCardNamed gB5 ⟨0⟩ "Terminate"
  let gB6 := mustApply (proposeTargeted gB5 ⟨0⟩ term2.id (.permanent bearB.id)) ⟨0⟩ .pay
  let gB7 := passUntilPendingOmb gB6 40
  let fizzledNoScry := gB7.pending == .none && gB7.stack.isEmpty && !onBattlefield gB7 "Grizzly Bears"
  -- 2913: attacking with a vigilance artifact creature and 0 tapped artifacts -> 0 damage and no scry
  let gV0 := readyCreaturesOmb (addPermanent (addPermanent ombMain alibouAncientWitness ⟨0⟩ ⟨0⟩)
    vigBot ⟨0⟩ ⟨0⟩)
  let vb := namedPermanent gV0 "Vig Bot"
  let gV1 := skipToPending gV0 .declareAttackers 40
  let gV2 := mustApply gV1 ⟨0⟩ (.declareAttackers #[vb.id])
  let gV3 := mustApply gV2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gV4 := passUntilPendingOmb gV3 40
  let zeroTappedNoScry := gV4.pending == .none && (gV4.player ⟨1⟩).life == 20
  hasHasteWithAlibou && blockedAfterLeaving && stillAttacking && fizzledNoScry && zeroTappedNoScry

/-! ## 2923, 2924, 2927, 2931, 2932 — `Clever Impersonator` -/

#guard (ombRuling 2923).comment.contains "Any enters-the-battlefield abilities of the chosen permanent will trigger"
#guard (ombRuling 2924).comment.contains "copies exactly what is printed on the chosen permanent"
#guard (ombRuling 2927).comment.contains "If the chosen permanent has {X} in its mana cost, X is considered to be 0"
#guard (ombRuling 2931).comment.contains "You can choose not to copy anything"
#guard (ombRuling 2932).comment.contains "This doesn't target that nonland permanent"

#guard
  -- 2931: choose not to copy anything -> enters as 0/0 and dies immediately to SBA
  let g0 := addPermanent (withBlueMana (addToHand ombMain cleverImpersonator ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨1⟩ ⟨1⟩
  let ci0 := handCardNamed g0 ⟨0⟩ "Clever Impersonator"
  let g1 := passUntilPendingOmb (mustApply (mustApply g0 ⟨0⟩ (.cast ci0.id)) ⟨0⟩ .pay) 40
  let g2 := match g1.pending with
    | .chooseReplacement p _ => Idle.settle (mustApply g1 p .decline) 40
    | _ => g1
  let noCopyDies := !onBattlefield g2 "Clever Impersonator" && inGraveyard g2 ⟨0⟩ "Clever Impersonator"
  -- 2923, 2924, 2927, 2932: copy opponent's tapped, +1/+1-countered, hexproof {X}{G} creature with ETB life gain
  let hexEtbX : CardDef := fromOracle [
    "Hex Hydra", "{X}{G}", "Creature — Hydra", "2/2",
    "Hexproof",
    "When this creature enters, you gain 3 life."
  ]
  let gC0 := addPermanent (withBlueMana (addToHand ombMain cleverImpersonator ⟨0⟩) ⟨0⟩ 4) hexEtbX ⟨1⟩ ⟨1⟩
  let hydra := namedPermanent gC0 "Hex Hydra"
  let gC0 := gC0.addCounters hydra .plusOnePlusOne 3
  let gC0 := { gC0 with objects := gC0.objects.map fun o =>
    if o.id == hydra.id then { o with status := { o.status with tapped := true } } else o }
  let ciC := handCardNamed gC0 ⟨0⟩ "Clever Impersonator"
  let gC1 := passUntilPendingOmb (mustApply (mustApply gC0 ⟨0⟩ (.cast ciC.id)) ⟨0⟩ .pay) 40
  let gC2 := match gC1.pending with
    | .chooseReplacement p _ => Idle.settle (mustApply gC1 p (.choosePermanents #[hydra.id])) 40
    | _ => gC1
  let myHydras := (gC2.permanentsOf ⟨0⟩).filter (·.name == "Hex Hydra")
  let copyOk := match myHydras[0]? with
    | some cp =>
      (gC2.player ⟨0⟩).life == 23 && -- 2923: ETB triggered
      !cp.status.tapped && cp.status.plusOnePlusOne == 0 && -- 2924: not tapped, no counters
      gC2.objectManaValue cp == 1 -- 2927: {X}{G} has X = 0 -> MV 1
    | none => false
  noCopyDies && copyOk

/-! ## 2981 — `Hex` (six distinct targets; partial illegal still resolves) -/

#guard (ombRuling 2981).comment.contains "You must target six different creatures"

#guard
  -- Fewer than 6 creatures -> cannot cast Hex at all (CR 601.2c / Ruling 2981)
  let g5 := (List.range 5).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨1⟩ ⟨1⟩)
    (withBlackMana (addToHand ombMain hex ⟨0⟩) ⟨0⟩ 6)
  let h5 := handCardNamed g5 ⟨0⟩ "Hex"
  let cantCastWith5 := isErrOmb (g5.apply ⟨0⟩ (.cast h5.id))
  -- 6 distinct creatures: duplicate target rejected; destroy 1 in response -> Hex still destroys the other 5!
  let g6 := (List.range 6).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨1⟩ ⟨1⟩)
    (withBlackMana (withRedMana (addToHand (addToHand ombMain hex ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 8)
  let h6 := handCardNamed g6 ⟨0⟩ "Hex"
  let bears6 := g6.permanentsOf ⟨1⟩
  let g6Cast0 := mustApply g6 ⟨0⟩ (.cast h6.id)
  let dupRejected := isErrOmb (g6Cast0.apply ⟨0⟩ (.targets ((bears6.extract 0 5).push bears6[0]! |>.map (fun o => .permanent o.id))))
  let g6Prop := mustApply g6Cast0 ⟨0⟩ (.targets (bears6.map (fun o => .permanent o.id)))
  let g6Cast := mustApply g6Prop ⟨0⟩ .pay
  let term := handCardNamed g6Cast ⟨0⟩ "Terminate"
  let g6Resp := mustApply (proposeTargeted g6Cast ⟨0⟩ term.id (.permanent bears6[0]!.id)) ⟨0⟩ .pay
  let g6Res := Idle.settle g6Resp 40
  cantCastWith5 && dupRejected && (g6Res.permanentsOf ⟨1⟩).isEmpty

/-! ## 162, 2984–2986, 2988–2990 — `Leyline Binding` -/

#guard (ombRuling 162).comment.contains "If a token is exiled, it ceases to exist"
#guard (ombRuling 2984).comment.contains "Equipment attached to an exiled creature will become unattached"
#guard (ombRuling 2985).comment.contains "Domain abilities count the number of basic land types"
#guard (ombRuling 2986).comment.contains "If Leyline Binding leaves the battlefield before its enters-the-battlefield ability resolves"
#guard (ombRuling 2988).comment.contains "doesn't change its mana value, which is always 6"
#guard (ombRuling 2989).comment.contains "returns the exiled card to the battlefield immediately after Leyline Binding leaves"
#guard (ombRuling 2990).comment.contains "Land types other than basic land types (such as Desert) don't contribute"

#guard
  let desertLand : CardDef := fromOracle ["Test Desert", "Land — Desert", "{T}: Add {C}."]
  let equipCard : CardDef := fromOracle ["Test Blade", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  -- 2985, 2988, 2990: two Plains + Island + Desert = 2 distinct basic land types -> costs {3}{W}, MV stays 6
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (addToHand ombMain leylineBinding ⟨0⟩) plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) desertLand ⟨0⟩ ⟨0⟩
  let lb0 := handCardNamed g0 ⟨0⟩ "Leyline Binding"
  let domainCostOk := (g0.playManaCost lb0 leylineBinding).manaValue == 4 &&
    leylineBinding.manaCost.manaValue == 6
  -- 2986: Leyline Binding leaves before ETB trigger resolves -> target is NOT exiled
  let gL0 := addPermanent (withWhiteMana (withGreenMana
    (addToHand (addToHand ombMain leylineBinding ⟨0⟩) beastWithin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let lbL := handCardNamed gL0 ⟨0⟩ "Leyline Binding"
  let gL1 := passUntilPendingOmb (mustApply (mustApply gL0 ⟨0⟩ (.cast lbL.id)) ⟨0⟩ .pay) 40
  let bearL := namedPermanent gL1 "Grizzly Bears"
  let gL2 := mustApply gL1 ⟨0⟩ (.target (.permanent bearL.id))
  let lbPerm := namedPermanent gL2 "Leyline Binding"
  let bw := handCardNamed gL2 ⟨0⟩ "Beast Within"
  let gL3 := Idle.settle (mustApply (proposeTargeted gL2 ⟨0⟩ bw.id (.permanent lbPerm.id)) ⟨0⟩ .pay) 40
  let leftBeforeEtbNotExiled := onBattlefield gL3 "Grizzly Bears" && (exiledCopies gL3 "Grizzly Bears").isEmpty
  -- 2984 & 2989: exiling equipped creature with +1/+1 counter detaches Equipment & clears counter;
  -- removing Leyline Binding returns creature immediately without counters
  let gE0 := addPermanent (addPermanent (withWhiteMana (withGreenMana
    (addToHand (addToHand ombMain leylineBinding ⟨0⟩) beastWithin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩) equipCard ⟨1⟩ ⟨1⟩
  let bearE := namedPermanent gE0 "Grizzly Bears"
  let eqE := namedPermanent gE0 "Test Blade"
  let gE0 := gE0.addCounters bearE .plusOnePlusOne 2
  let gE0 := { gE0 with objects := gE0.objects.map fun o =>
    if o.id == eqE.id then { o with attachedTo := some bearE.id } else o }
  let lbE := handCardNamed gE0 ⟨0⟩ "Leyline Binding"
  let gE1 := passUntilPendingOmb (mustApply (mustApply gE0 ⟨0⟩ (.cast lbE.id)) ⟨0⟩ .pay) 40
  let gE2 := Idle.settle (mustApply gE1 ⟨0⟩ (.target (.permanent bearE.id))) 40
  let eqDetached := !onBattlefield gE2 "Grizzly Bears" &&
    onBattlefield gE2 "Test Blade" && (namedPermanent gE2 "Test Blade").attachedTo.isNone
  let lbPermE := namedPermanent gE2 "Leyline Binding"
  let bwE := handCardNamed gE2 ⟨0⟩ "Beast Within"
  let gE3 := Idle.settle (mustApply (proposeTargeted gE2 ⟨0⟩ bwE.id (.permanent lbPermE.id)) ⟨0⟩ .pay) 40
  let returnedClean := onBattlefield gE3 "Grizzly Bears" &&
    (namedPermanent gE3 "Grizzly Bears").status.plusOnePlusOne == 0
  -- 162: exiling a token makes it cease to exist and not return when Leyline Binding leaves
  let gobTok : CardDef := { creature "Goblin" ManaCost.empty #[.goblin] 1 1 with isToken := true }
  let gT0 := addPermanent (withWhiteMana (withGreenMana
    (addToHand (addToHand ombMain leylineBinding ⟨0⟩) beastWithin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6) gobTok ⟨1⟩ ⟨1⟩
  let tok := namedPermanent gT0 "Goblin"
  let lbT := handCardNamed gT0 ⟨0⟩ "Leyline Binding"
  let gT1 := passUntilPendingOmb (mustApply (mustApply gT0 ⟨0⟩ (.cast lbT.id)) ⟨0⟩ .pay) 40
  let gT2 := Idle.settle (mustApply gT1 ⟨0⟩ (.target (.permanent tok.id))) 40
  let lbPermT := namedPermanent gT2 "Leyline Binding"
  let bwT := handCardNamed gT2 ⟨0⟩ "Beast Within"
  let gT3 := Idle.settle (mustApply (proposeTargeted gT2 ⟨0⟩ bwT.id (.permanent lbPermT.id)) ⟨0⟩ .pay) 40
  let tokenGone := !onBattlefield gT3 "Goblin"
  domainCostOk && leftBeforeEtbNotExiled && eqDetached && returnedClean && tokenGone

/-! ## 3011–3016 — `Mindbreak Trap` -/

#guard (ombRuling 3011).comment.contains "doesn't change its mana cost or mana value"
#guard (ombRuling 3012).comment.contains "Effects that increase or reduce the cost to cast a Trap will apply"
#guard (ombRuling 3013).comment.contains "a single opponent must cast three or more spells"
#guard (ombRuling 3014).comment.contains "This works on spells that can't be countered"
#guard (ombRuling 3015).comment.contains "not whether those spells have resolved"
#guard (ombRuling 3016).comment.contains "You may ignore a Trap's alternative cost condition"

#guard
  let uncounterable : CardDef := fromOracle [
    "Sure Bolt", "{R}", "Instant",
    "This spell can't be countered.",
    "This spell deals 3 damage to any target."
  ]
  let taxPerm : CardDef := fromOracle [
    "Spell Tax", "{2}", "Artifact",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  -- 3013: opponent casts only 2 spells -> Trap alt cost not available
  let g2 := withRedMana (addToHand (addToHand (addToHand ombMain shock ⟨0⟩) shock ⟨0⟩) mindbreakTrap ⟨1⟩) ⟨0⟩ 2
  let s1 := handCardNamed g2 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ s1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g2 ⟨0⟩ "Shock"
  let g2 := mustApply (mustApply (proposeTargeted g2 ⟨0⟩ s2.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let mt2 := handCardNamed g2 ⟨1⟩ "Mindbreak Trap"
  let notOfferedAt2 := isErrOmb ((mustApply g2 ⟨1⟩ (.cast mt2.id)).apply ⟨1⟩ (.announceAlternativeCast true))
  -- 3011, 3014, 3015: opponent casts 3rd spell (uncounterable, still on stack!) -> Trap for {0} exiles it, MV = 4
  let g3 := withRedMana (addToHand (addToHand (addToHand (addToHand ombMain shock ⟨0⟩) shock ⟨0⟩) uncounterable ⟨0⟩)
    mindbreakTrap ⟨1⟩) ⟨0⟩ 3
  let a1 := handCardNamed g3 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ a1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let a2 := handCardNamed g3 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ a2.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let u3 := handCardNamed g3 ⟨0⟩ "Sure Bolt"
  let g3 := mustApply (proposeTargeted g3 ⟨0⟩ u3.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let u3StackId := g3.stack.back!.objectId
  let g3 := mustApply g3 ⟨0⟩ .pass
  let lifeBeforeTrap := (g3.player ⟨1⟩).life
  let mt3 := handCardNamed g3 ⟨1⟩ "Mindbreak Trap"
  let g3Cast := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast mt3.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.targets #[.card u3StackId])
  let g3Cast := if g3Cast.proposedSpell.isSome then mustApply g3Cast ⟨1⟩ .pay else g3Cast
  let mtStackId := g3Cast.stack.back!.objectId
  let mvIs4OnStack := g3Cast.objectManaValue (g3Cast.object! mtStackId) == 4
  let g3Res := Idle.settle g3Cast 40
  let exiledUncounterable := (exiledCopies g3Res "Sure Bolt").size == 1 && (g3Res.player ⟨1⟩).life == lifeBeforeTrap
  -- 3012: with Spell Tax (+{1}), Trap alt cost {0} still requires {1} (0 mana reverses to hand per CR 734.1)
  let gTax := addPermanent g3 taxPerm ⟨0⟩ ⟨0⟩
  let mtTax := handCardNamed gTax ⟨1⟩ "Mindbreak Trap"
  let gTaxProp := mustApply (mustApply (mustApply gTax ⟨1⟩ (.cast mtTax.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.targets #[.card u3StackId])
  let gTaxZeroFail := mustApply gTaxProp ⟨1⟩ .pay
  let taxBlocksZero := gTaxProp.proposedSpell.isSome && inHand gTaxZeroFail ⟨1⟩ "Mindbreak Trap"
  let gTaxPaid := Idle.settle (mustApply (withBlueMana gTaxProp ⟨1⟩ 1) ⟨1⟩ .pay) 40
  let taxPaidWorks := (exiledCopies gTaxPaid "Sure Bolt").size == 1 && (gTaxPaid.player ⟨1⟩).manaPool.blue == 0
  -- 3016: condition met, still allowed to pay normal {2}{U}{U}
  let gNorm := withBlueMana g3 ⟨1⟩ 4
  let mtNorm := handCardNamed gNorm ⟨1⟩ "Mindbreak Trap"
  let gNormCast := mustApply (mustApply (mustApply gNorm ⟨1⟩ (.cast mtNorm.id))
    ⟨1⟩ (.announceAlternativeCast false)) ⟨1⟩ (.targets #[.card u3StackId])
  let gNormRes := Idle.settle (if gNormCast.proposedSpell.isSome then mustApply gNormCast ⟨1⟩ .pay else gNormCast) 40
  let normalCostStillWorks := (exiledCopies gNormRes "Sure Bolt").size == 1 &&
    (gNormRes.player ⟨1⟩).manaPool.blue == 0
  notOfferedAt2 && mvIs4OnStack && exiledUncounterable && taxBlocksZero && taxPaidWorks && normalCostStillWorks

/-! ## 3055–3056 — `Parallel Lives` -/

#guard (ombRuling 3055).comment.contains "Everything that is specified by the effect creating the original token"
#guard (ombRuling 3056).comment.contains "If you control two Parallel Lives, then the number of tokens created is four times"

#guard
  -- 3055 & 3056: two Parallel Lives + Najeela attacking -> 4 Warrior tokens, ALL tapped and attacking!
  let g0 := readyCreaturesOmb (addPermanent (addPermanent (addPermanent ombMain
    najeelaTheBladeBlossom ⟨0⟩ ⟨0⟩) parallelLives ⟨0⟩ ⟨0⟩) parallelLives ⟨0⟩ ⟨0⟩)
  let naj := namedPermanent g0 "Najeela, the Blade-Blossom"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[naj.id])
  let g3 := passUntilPendingOmb g2 40
  let g4 := match g3.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g3 p .accept) 40
    | _ => g3
  let warriors := (g4.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g4.hasSubtype o .warrior)
  warriors.size == 4 && warriors.all (fun w => w.status.tapped && w.status.attackingTarget.isSome)

/-! ## 3074–3076 — `Rest in Peace` -/

#guard (ombRuling 3074).comment.contains "Rest in Peace will be exiled and then the spell will be put into its owner's graveyard"
#guard (ombRuling 3075).comment.contains "abilities that function when a card is discarded"
#guard (ombRuling 3076).comment.contains "abilities that trigger whenever a creature dies won't trigger"

#guard
  let diesWatcher : CardDef := fromOracle [
    "Dying Imp", "{B}", "Creature — Imp", "1/1",
    "When this creature dies, you gain 5 life."
  ]
  let discardWatcher : CardDef := fromOracle [
    "Discard Watcher", "{1}{B}", "Enchantment",
    "Whenever you discard a card, you gain 2 life."
  ]
  -- 3076: creature destroyed under Rest in Peace is exiled and does NOT fire dies trigger
  let g0 := addPermanent (addPermanent (withBlackMana (withRedMana
    (addToHand ombMain terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) restInPeace ⟨0⟩ ⟨0⟩) diesWatcher ⟨0⟩ ⟨0⟩
  let imp := namedPermanent g0 "Dying Imp"
  let term := handCardNamed g0 ⟨0⟩ "Terminate"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ term.id (.permanent imp.id)) ⟨0⟩ .pay) 40
  let noDiesTrigger := (g1.player ⟨0⟩).life == 20 && (exiledCopies g1 "Dying Imp").size == 1
  -- 3075: discarding a card under Rest in Peace exiles it AND fires discard trigger
  let gD0 := addPermanent (addPermanent (withRedMana
    (addToHand (addToHand ombMain thrillOfPossibility ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 2)
    restInPeace ⟨0⟩ ⟨0⟩) discardWatcher ⟨0⟩ ⟨0⟩
  let thrill := handCardNamed gD0 ⟨0⟩ "Thrill of Possibility"
  let mtn := handCardNamed gD0 ⟨0⟩ "Mountain"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast thrill.id)) ⟨0⟩ .pay
  let gD1 := Idle.settle (match gD1.pending with
    | .resolutionChoice p _ => mustApply gD1 p (.discard mtn.id)
    | _ => gD1) 40
  let discardWorked := (gD1.player ⟨0⟩).life == 22 && (exiledCopies gD1 "Mountain").size == 1
  -- 3074: Beast Within destroys Rest in Peace -> Rest in Peace is exiled, Beast Within goes to graveyard!
  let gB0 := addPermanent (withGreenMana (addToHand ombMain beastWithin ⟨0⟩) ⟨0⟩ 3) restInPeace ⟨0⟩ ⟨0⟩
  let rip := namedPermanent gB0 "Rest in Peace"
  let bw := handCardNamed gB0 ⟨0⟩ "Beast Within"
  let gB1 := Idle.settle (mustApply (proposeTargeted gB0 ⟨0⟩ bw.id (.permanent rip.id)) ⟨0⟩ .pay) 40
  let destroySpellToGy := (exiledCopies gB1 "Rest in Peace").size == 1 &&
    inGraveyard gB1 ⟨0⟩ "Beast Within"
  noDiesTrigger && discardWorked && destroySpellToGy

/-! ## 46, 62, 1286, 3078–3079, 3082 — `Rite of Replication` -/

#guard (ombRuling 46).comment.contains "If a spell's kicker cost was paid, the spell is \"kicked.\""
#guard (ombRuling 62).comment.contains "The spell's mana value remains unchanged"
#guard (ombRuling 1286).comment.contains "If the copied creature has {X} in its mana cost, X is 0"
#guard (ombRuling 3078).comment.contains "\"Kicker [cost]\" means"
#guard (ombRuling 3079).comment.contains "Any enters-the-battlefield abilities of the copied creature will trigger"
#guard (ombRuling 3082).comment.contains "The tokens copy exactly what was printed on the original creature"

#guard
  let etbXCreature : CardDef := fromOracle [
    "X Healer", "{X}{W}", "Creature — Cleric", "1/1",
    "When this creature enters, you gain 1 life."
  ]
  -- Kicked Rite of Replication on tapped +1/+1-countered X Healer -> 5 untapped 0-counter tokens,
  -- 5 ETB triggers (+5 life), MV of kicked Rite stays 4, copied tokens have MV = 1 (X = 0)!
  let g0 := addPermanent (withBlueMana (addToHand ombMain riteOfReplication ⟨0⟩) ⟨0⟩ 9) etbXCreature ⟨1⟩ ⟨1⟩
  let orig := namedPermanent g0 "X Healer"
  let g0 := g0.addCounters orig .plusOnePlusOne 3
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == orig.id then { o with status := { o.status with tapped := true } } else o }
  let rite := handCardNamed g0 ⟨0⟩ "Rite of Replication"
  let gCast := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rite.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.permanent orig.id))) ⟨0⟩ .pay
  let riteStackId := gCast.stack.back!.objectId
  let kickedMvIs4 := gCast.objectManaValue (gCast.object! riteStackId) == 4
  let gRes := Idle.settle gCast 60
  let toks := (gRes.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && o.name == "X Healer")
  let kickedOk := kickedMvIs4 && toks.size == 5 && (gRes.player ⟨0⟩).life == 25 &&
    toks.all (fun t => !t.status.tapped && t.status.plusOnePlusOne == 0 && gRes.objectManaValue t == 1)
  -- Unkicked creates 1 token
  let gU := addPermanent (withBlueMana (addToHand ombMain riteOfReplication ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨1⟩ ⟨1⟩
  let bU := namedPermanent gU "Grizzly Bears"
  let rU := handCardNamed gU ⟨0⟩ "Rite of Replication"
  let gURes := Idle.settle (mustApply (mustApply (mustApply (mustApply gU ⟨0⟩ (.cast rU.id))
    ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.target (.permanent bU.id))) ⟨0⟩ .pay) 40
  let unkickedOk := ((gURes.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && o.name == "Grizzly Bears")).size == 1
  kickedOk && unkickedOk

/-! ## 2606–2608 — `Silkguard` (modified criteria) -/

#guard (ombRuling 2606).comment.contains "An Aura controlled by an opponent does not cause a creature you control to be modified"
#guard (ombRuling 2607).comment.contains "A creature with a counter on it is considered modified no matter what kind of counter"
#guard (ombRuling 2608).comment.contains "A creature that is equipped is considered modified no matter who controls the Equipment"

#guard
  let oppAura : CardDef := fromOracle ["Opp Mark", "{W}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +0/+1."]
  let oppEquip : CardDef := fromOracle ["Opp Blade", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let cAura : CardDef := fromOracle ["Bear Aura", "{1}{G}", "Creature — Bear", "2/2"]
  let cCtr : CardDef := fromOracle ["Bear Counter", "{1}{G}", "Creature — Bear", "2/2"]
  let cEq : CardDef := fromOracle ["Bear Equip", "{1}{G}", "Creature — Bear", "2/2"]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand ombMain silkguard ⟨0⟩) ⟨0⟩ 1)
    cAura ⟨0⟩ ⟨0⟩) cCtr ⟨0⟩ ⟨0⟩) cEq ⟨0⟩ ⟨0⟩) oppEquip ⟨1⟩ ⟨1⟩
  let bAura := namedPermanent g0 "Bear Aura"
  let bCtr := namedPermanent g0 "Bear Counter"
  let bEq := namedPermanent g0 "Bear Equip"
  let eqObj := namedPermanent g0 "Opp Blade"
  let g0 := addAttachedAura g0 oppAura bAura ⟨1⟩ ⟨1⟩
  let g0 := g0.addCounters bCtr .stun 1
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == eqObj.id then { o with attachedTo := some bEq.id } else o }
  -- Cast Silkguard with X = 0 (0 targets): only modified creatures gain hexproof!
  let sg := handCardNamed g0 ⟨0⟩ "Silkguard"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id))
    ⟨0⟩ (.chooseX 0)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  !g1.hasKeyword (namedPermanent g1 "Bear Aura") (· == Keyword.hexproof) && -- 2606
    g1.hasKeyword (namedPermanent g1 "Bear Counter") (· == Keyword.hexproof) && -- 2607
    g1.hasKeyword (namedPermanent g1 "Bear Equip") (· == Keyword.hexproof) -- 2608

/-! ## 3071, 3073 — `Relentless Assault` -/

#guard (ombRuling 3071).comment.contains "Abilities that trigger when a creature attacks, blocks, or is blocked will trigger during each combat"
#guard (ombRuling 3073).comment.contains "creates an additional combat and main phase only if it resolves during a main phase"

#guard
  let atkLife : CardDef := fromOracle [
    "Attack Healer", "{1}{R}", "Creature — Warrior", "2/2",
    "Whenever this creature attacks, you gain 1 life."
  ]
  -- 3071 & 3073a: Attack in combat 1 (+1 life), cast Relentless Assault in postcombat main ->
  -- untaps Attack Healer, enters extra combat 2 (+1 life again!) and extra main!
  let g0 := readyCreaturesOmb (addPermanent (addToHand ombMain relentlessAssault ⟨0⟩)
    atkLife ⟨0⟩ ⟨0⟩)
  let h0 := namedPermanent g0 "Attack Healer"
  let gC1 := skipToPending g0 .declareAttackers 40
  let gA1 := Idle.settle (mustApply gC1 ⟨0⟩ (.declareAttackers #[h0.id])) 40
  let lifeAfterC1 := (gA1.player ⟨0⟩).life
  let gM2 := withRedMana (skipTo gA1 .postcombatMain 40) ⟨0⟩ 4
  let ra := handCardNamed gM2 ⟨0⟩ "Relentless Assault"
  let gRA := Idle.settle (mustApply (mustApply gM2 ⟨0⟩ (.cast ra.id)) ⟨0⟩ .pay) 40
  let untappedAfterRa := !(namedPermanent gRA "Attack Healer").status.tapped
  let gC2 := skipToPending gRA .declareAttackers 40
  let sameTurnExtraCombat := gC2.turnNumber == gRA.turnNumber && gC2.activePlayer == ⟨0⟩
  let gA2 := Idle.settle (mustApply gC2 ⟨0⟩ (.declareAttackers #[h0.id])) 40
  -- 3073b: instant-speed copy resolved during combat does NOT add an extra combat phase
  let flashRa : CardDef := { relentlessAssault with keywords := #[Keyword.flash] }
  let gF0 := readyCreaturesOmb (addPermanent (addToHand ombMain flashRa ⟨0⟩)
    atkLife ⟨0⟩ ⟨0⟩)
  let gFComb := withRedMana (skipTo gF0 .beginningOfCombat 40) ⟨0⟩ 4
  let raF := handCardNamed gFComb ⟨0⟩ "Relentless Assault"
  let gFAfter := Idle.settle (mustApply (mustApply gFComb ⟨0⟩ (.cast raF.id)) ⟨0⟩ .pay) 40
  let noExtraOutsideMain := gFAfter.pendingAfterCurrentMainCombats.isEmpty &&
    gFAfter.scheduledPostMainCombats.isEmpty && gFAfter.pendingExtraMainAfterCombat == 0
  lifeAfterC1 == 21 && untappedAfterRa && sameTurnExtraCombat &&
    (gA2.player ⟨0⟩).life == 22 && noExtraOutsideMain

/-! ## 3136 — `Wedding Ring` (nontoken opponent Wedding Ring still triggers) -/

#guard (ombRuling 3136).comment.contains "not just the token copy created by its first ability"

#guard
  -- Both players control nontoken Wedding Rings placed directly on the battlefield (not via ETB token):
  -- opponent's draw step draw on opponent's turn still triggers player 0's draw!
  let g0 := addPermanent (addPermanent (addToLibraryTop ombMain mountain ⟨0⟩)
    weddingRing ⟨0⟩ ⟨0⟩) weddingRing ⟨1⟩ ⟨1⟩
  let myHand0 := (g0.player ⟨0⟩).hand.size
  let gOpp := skipTo (passBoth g0) .precombatMain 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 120 else gOpp
  let gOpp := Idle.settle gOpp 40
  (gOpp.player ⟨0⟩).hand.size == myHand0 + 1

/-! ## 154, 971–972, 995, 1362, 1527–1528, 1654, 2385–2387 — Additional OMB rulings -/

#guard (ombRuling 154).comment.contains "This works against a spell that can't be countered"
#guard (ombRuling 971).comment.contains "isn't required to search their library"
#guard (ombRuling 972).comment.contains "won't resolve and none of its effects will happen"
#guard (ombRuling 995).comment.contains "resolves before the spell that caused it to trigger"
#guard (ombRuling 1362).comment.contains "If the target is legal but not destroyed"
#guard (ombRuling 1527).comment.contains "set of permanents affected by Heroic Intervention is determined as the spell resolves"
#guard (ombRuling 1528).comment.contains "A planeswalker with indestructible still loses loyalty counters"
#guard (ombRuling 1654).comment.contains "You must discard exactly one card to cast Thrill of Possibility"
#guard (ombRuling 2385).comment.contains "If the target is legal but not destroyed"
#guard (ombRuling 2386).comment.contains "mana value as it last existed on the battlefield"
#guard (ombRuling 2387).comment.contains "If a permanent on the battlefield has {X} in its mana cost, X is 0"

#guard
  -- 154: Reprieve bounces an uncounterable spell back to hand and draws a card
  let unc : CardDef := fromOracle ["Can't Counter Bolt", "{R}", "Instant", "This spell can't be countered.", "This spell deals 3 damage to any target."]
  let g0 := withRedMana (withWhiteMana (addToLibraryTop (addToHand (addToHand ombMain unc ⟨0⟩) reprieve ⟨1⟩) mountain ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 1
  let u0 := handCardNamed g0 ⟨0⟩ "Can't Counter Bolt"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ u0.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let u0StackId := g1.stack.back!.objectId
  let g1 := mustApply g1 ⟨0⟩ .pass
  let rep := handCardNamed g1 ⟨1⟩ "Reprieve"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ rep.id (.card u0StackId)) ⟨1⟩ .pay) 40
  let reprieveOk := inHand g2 ⟨0⟩ "Can't Counter Bolt" && (g2.player ⟨1⟩).life == 20 && (g2.player ⟨1⟩).hand.size == 1
  -- 995: Arasta of the Endless Web creates a Spider token even when opponent's instant is countered
  let gA0 := addPermanent (withRedMana (withBlueMana
    (addToHand (addToHand ombMain shock ⟨1⟩) counterspell ⟨0⟩) ⟨0⟩ 2) ⟨1⟩ 1) arastaOfTheEndlessWeb ⟨0⟩ ⟨0⟩
  let gA1 := mustApply gA0 ⟨0⟩ .pass
  let shA := handCardNamed gA1 ⟨1⟩ "Shock"
  let gA2 := mustApply (proposeTargeted gA1 ⟨1⟩ shA.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let shAStackId := (gA2.stack.find? (fun s => (gA2.object! s.objectId).name == "Shock")).get!.objectId
  let gA2 := mustApply gA2 ⟨1⟩ .pass
  let csA := handCardNamed gA2 ⟨0⟩ "Counterspell"
  let gA3 := Idle.settle (mustApply (proposeTargeted gA2 ⟨0⟩ csA.id (.card shAStackId)) ⟨0⟩ .pay) 40
  let arastaOk := (gA3.player ⟨0⟩).life == 20 &&
    ((gA3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gA3.hasSubtype o .spider)).size == 1
  -- 971 & 972: Path to Exile optional search (declining leaves library intact); illegal target fizzles
  let gP0 := addPermanent (withWhiteMana (addToLibraryTop (addToHand ombMain pathToExile ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 1)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bP := namedPermanent gP0 "Grizzly Bears"
  let pte := handCardNamed gP0 ⟨0⟩ "Path to Exile"
  let gP1 := passUntilPendingOmb (mustApply (proposeTargeted gP0 ⟨0⟩ pte.id (.permanent bP.id)) ⟨0⟩ .pay) 40
  let gP2 := match gP1.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply gP1 p .decline) 40
    | _ => gP1
  let pathDeclineOk := (exiledCopies gP2 "Grizzly Bears").size == 1 && (gP2.permanentsOf ⟨1⟩).isEmpty
  let gPF0 := addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand ombMain pathToExile ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) grizzlyBears ⟨1⟩ ⟨1⟩
  let bPF := namedPermanent gPF0 "Grizzly Bears"
  let pteF := handCardNamed gPF0 ⟨0⟩ "Path to Exile"
  let gPF1 := mustApply (proposeTargeted gPF0 ⟨0⟩ pteF.id (.permanent bPF.id)) ⟨0⟩ .pay
  let boltF := handCardNamed gPF1 ⟨0⟩ "Lightning Bolt"
  let gPF2 := passUntilPendingOmb (mustApply (proposeTargeted gPF1 ⟨0⟩ boltF.id (.permanent bPF.id)) ⟨0⟩ .pay) 40
  let pathFizzleOk := gPF2.pending == .none && (exiledCopies gPF2 "Grizzly Bears").isEmpty
  -- 1362: Beast Within on an indestructible creature doesn't destroy it, STILL creates a 3/3 Beast;
  -- illegal target fizzles and creates NO Beast token
  let indCre : CardDef := fromOracle ["Iron Wall", "{2}", "Creature — Construct", "2/2", "Indestructible"]
  let gBW0 := addPermanent (withGreenMana (addToHand ombMain beastWithin ⟨0⟩) ⟨0⟩ 3) indCre ⟨1⟩ ⟨1⟩
  let iw := namedPermanent gBW0 "Iron Wall"
  let bw0 := handCardNamed gBW0 ⟨0⟩ "Beast Within"
  let gBW1 := Idle.settle (mustApply (proposeTargeted gBW0 ⟨0⟩ bw0.id (.permanent iw.id)) ⟨0⟩ .pay) 40
  let gBWF0 := addPermanent (withGreenMana
    (addToHand (addToHand ombMain beastWithin ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) grizzlyBears ⟨1⟩ ⟨1⟩
  let bBWF := namedPermanent gBWF0 "Grizzly Bears"
  let bwF := handCardNamed gBWF0 ⟨0⟩ "Beast Within"
  let gBWF1 := withRedMana (mustApply (proposeTargeted gBWF0 ⟨0⟩ bwF.id (.permanent bBWF.id)) ⟨0⟩ .pay) ⟨0⟩ 1
  let boltBW := handCardNamed gBWF1 ⟨0⟩ "Lightning Bolt"
  let gBWF2 := Idle.settle (mustApply (proposeTargeted gBWF1 ⟨0⟩ boltBW.id (.permanent bBWF.id)) ⟨0⟩ .pay) 40
  let beastWithinIndOk := onBattlefield gBW1 "Iron Wall" &&
    ((gBW1.permanentsOf ⟨1⟩).filter (fun o => o.printed.isToken && o.name == "Beast")).size == 1 &&
    (gBWF2.permanentsOf ⟨1⟩).isEmpty
  -- 1527 & 1528: Heroic Intervention only affects permanents on battlefield at resolution,
  -- and an indestructible planeswalker still loses loyalty counters to damage
  let testPw : CardDef := fromOracle ["Test Walker", "{3}", "Legendary Planeswalker — Jace", "Loyalty: 4", "+1: You gain 1 life."]
  let gH0 := addPermanent (addPermanent (withGreenMana
    (addToHand (addToHand (addToHand ombMain heroicIntervention ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4)
    testPw ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gH0 := gH0.addCounters (namedPermanent gH0 "Test Walker") .loyalty 4
  let hi := handCardNamed gH0 ⟨0⟩ "Heroic Intervention"
  let gH1 := Idle.settle (mustApply (mustApply gH0 ⟨0⟩ (.cast hi.id)) ⟨0⟩ .pay) 40
  let bearLate := handCardNamed gH1 ⟨0⟩ "Grizzly Bears"
  let gH2 := Idle.settle (mustApply (mustApply gH1 ⟨0⟩ (.cast bearLate.id)) ⟨0⟩ .pay) 40
  let snapshotOk := gH2.hasKeyword (namedPermanent gH2 "Hill Giant") (· == Keyword.indestructible) &&
    !gH2.hasKeyword (namedPermanent gH2 "Grizzly Bears") (· == Keyword.indestructible)
  let gH3 := withRedMana gH2 ⟨0⟩ 1
  let pwObj := namedPermanent gH3 "Test Walker"
  let boltPw := handCardNamed gH3 ⟨0⟩ "Lightning Bolt"
  let gH4 := Idle.settle (mustApply (proposeTargeted gH3 ⟨0⟩ boltPw.id (.permanent pwObj.id)) ⟨0⟩ .pay) 40
  let pwLostLoyalty := (namedPermanent gH4 "Test Walker").status.counterCount .loyalty == 1
  -- 1654: Thrill of Possibility cannot be cast with 0 other cards in hand; with 2 other cards, discards exactly 1
  let gTh0 := withRedMana (addToHand ombMain thrillOfPossibility ⟨0⟩) ⟨0⟩ 2
  let th0 := handCardNamed gTh0 ⟨0⟩ "Thrill of Possibility"
  let gTh2 := (List.range 3).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withRedMana (addToHand (addToHand (addToHand ombMain thrillOfPossibility ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩) ⟨0⟩ 2)
  let th2 := handCardNamed gTh2 ⟨0⟩ "Thrill of Possibility"
  let f2 := handCardNamed gTh2 ⟨0⟩ "Forest"
  let gTh2p := mustApply (mustApply gTh2 ⟨0⟩ (.cast th2.id)) ⟨0⟩ .pay
  let gTh2Res := Idle.settle (match gTh2p.pending with
    | .resolutionChoice p _ => mustApply gTh2p p (.discard f2.id)
    | _ => gTh2p) 40
  let thrillNeedsDiscard := isErrOmb (gTh0.apply ⟨0⟩ (.cast th0.id)) &&
    inGraveyard gTh2Res ⟨0⟩ "Forest" && inHand gTh2Res ⟨0⟩ "Plains" && (gTh2Res.player ⟨0⟩).hand.size == 3
  -- 2385, 2386, 2387: Feed the Swarm on indestructible {X}{W}{W} creature -> survives, loses 2 life (X = 0);
  -- on destroyed Hill Giant (MV 4) -> loses 4 life from battlefield LKI MV; illegal target -> 0 life lost
  let indX : CardDef := fromOracle ["X Guardian", "{X}{W}{W}", "Creature — Angel", "2/2", "Indestructible"]
  let gFS0 := addPermanent (withBlackMana (addToHand ombMain feedTheSwarm ⟨0⟩) ⟨0⟩ 2) indX ⟨1⟩ ⟨1⟩
  let xg := namedPermanent gFS0 "X Guardian"
  let fs0 := handCardNamed gFS0 ⟨0⟩ "Feed the Swarm"
  let gFS1 := Idle.settle (mustApply (proposeTargeted gFS0 ⟨0⟩ fs0.id (.permanent xg.id)) ⟨0⟩ .pay) 40
  let gFSG0 := addPermanent (withBlackMana (addToHand ombMain feedTheSwarm ⟨0⟩) ⟨0⟩ 2) hillGiant ⟨1⟩ ⟨1⟩
  let hgFS := namedPermanent gFSG0 "Hill Giant"
  let fsG := handCardNamed gFSG0 ⟨0⟩ "Feed the Swarm"
  let gFSG1 := Idle.settle (mustApply (proposeTargeted gFSG0 ⟨0⟩ fsG.id (.permanent hgFS.id)) ⟨0⟩ .pay) 40
  let feedIndXOk := onBattlefield gFS1 "X Guardian" && (gFS1.player ⟨0⟩).life == 18 &&
    !onBattlefield gFSG1 "Hill Giant" && (gFSG1.player ⟨0⟩).life == 16
  let gFSF0 := addPermanent (withBlackMana (withRedMana
    (addToHand (addToHand ombMain feedTheSwarm ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let bFS := namedPermanent gFSF0 "Grizzly Bears"
  let fsF := handCardNamed gFSF0 ⟨0⟩ "Feed the Swarm"
  let gFSF1 := mustApply (proposeTargeted gFSF0 ⟨0⟩ fsF.id (.permanent bFS.id)) ⟨0⟩ .pay
  let boltFS := handCardNamed gFSF1 ⟨0⟩ "Lightning Bolt"
  let gFSF2 := Idle.settle (mustApply (proposeTargeted gFSF1 ⟨0⟩ boltFS.id (.permanent bFS.id)) ⟨0⟩ .pay) 40
  let feedFizzleOk := (gFSF2.player ⟨0⟩).life == 20
  reprieveOk && arastaOk && pathDeclineOk && pathFizzleOk && beastWithinIndOk &&
    snapshotOk && pwLostLoyalty && thrillNeedsDiscard && feedIndXOk && feedFizzleOk

end Mtg.Engine.OmbRulingTests.Part2
