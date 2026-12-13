import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

-- Merged from MbcOracleTests.lean
/-!
# Mystery Booster Commander Edition (MBC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Mystery Booster Commander Edition*
(MBC) is recorded in `uniqueOracleRulings`. Full MBC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MBC rulings live in `Mtg.Engine.MbcOracleTests2`,
`Mtg.Engine.MbcOracleTests3`, `Mtg.Engine.MbcOracleTests4`, and
`Mtg.Engine.Tests.MysteryBoosterCommander`.
-/

namespace Mtg.Engine.MbcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueMbcOracleRulingCount == 199
#guard uniqueMbcOracleRulings.all (fun r => (mbcRuling r.id).id == r.id)
#guard uniqueMbcOracleRulings.all (fun r => r.sets.any (· == "mbc"))
#guard (uniqueMbcOracleRulings.filter (fun r => r.id ≥ 1778)).size == 146

end Mtg.Engine.MbcRulingTests.Part1

-- Merged from MbcOracleTests2.lean
/-
# Engine behavior for Mystery Booster Commander Edition (MBC) judge rulings (part 1)

Live `Game` checks for official Gatherer Oracle rulings `1778–1828` on MBC cards
(`Ekthi, Contaminator Priest` through `Thomil, the Destroyer`), tagged with
their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbcMain : Game :=
  skipTo started .precombatMain 40

private def mbcNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

private def passAll3 (g : Game) : Game :=
  applyIdle (applyIdle (applyIdle g))

/-!
## 1778–1782 — Ekthi, Contaminator Priest
-/

#guard (mbcRuling 1778).comment.contains "Phyrexian creature type"
#guard (mbcRuling 1779).comment.contains "0/0 creature and the Equipment becomes attached to it before state-based actions"
#guard (mbcRuling 1780).comment.contains "two instances of living weapon"
#guard (mbcRuling 1781).comment.contains "two Phyrexian Germs to be created"
#guard (mbcRuling 1782).comment.contains "Phyrexian creature type was introduced in 2021"

/- Rulings 1778, 1779, 1781, 1782: Ekthi buffs other Phyrexian creatures you
control (+1/+1) and not non-Phyrexian creatures with Phyrexian mana in their cost.
Equipment you control entering triggers living weapon: a 0/0 Phyrexian Germ
enters and gets equipped before SBAs run (and gets +1/+1 from Ekthi, surviving
as a 1/1 even with a +0/+0 Equipment, or +2/+2 with a +1/+1 Equipment). If a
token doubler creates two Germs from one living weapon trigger, you choose which
Germ gets equipped (the other survives too while Ekthi gives +1/+1, or dies if
Ekthi leaves). -/
#guard
  let phyrAlly := fromOracle ["Phyrexian Watcher", "{1}{W}", "Creature — Phyrexian", "2/2"]
  let nonPhyrWithCost := fromOracle ["Non-Phyr Beast", "{1}{W/P}", "Creature — Beast", "2/2"]
  let simpleEquip := fromOracle ["Test Blade", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.", "Equip {1}"]
  let g0 := addPermanent mbcMain ekthiContaminatorPriest ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 phyrAlly ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 nonPhyrWithCost ⟨0⟩ ⟨0⟩
  let buffOk :=
    g0.power (namedPermanent g0 "Phyrexian Watcher") == 3 &&
    g0.power (namedPermanent g0 "Non-Phyr Beast") == 2 &&
    g0.power (namedPermanent g0 "Ekthi, Contaminator Priest") == 3
  -- Ruling 1779: cast Equipment; living weapon creates 0/0 Phyrexian Germ & attaches before SBAs
  let g1 := addToHand (withWhiteMana g0 ⟨0⟩ 2) simpleEquip ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Test Blade").id)
  let g1 := passBoth (mustApply g1 ⟨0⟩ .pay) -- Equipment enters, living weapon triggers
  let g1 := passBoth g1 -- living weapon resolves
  let germs1 := (g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .germ && g1.hasSubtype o .phyrexian)
  let blade1 := namedPermanent g1 "Test Blade"
  let lwSingleOk := germs1.size == 1 && blade1.attachedTo == some germs1[0]!.id &&
    g1.power germs1[0]! == 2 && g1.toughness germs1[0]! == 2
  -- Ruling 1781: with a token doubler, living weapon creates 2 Germs and prompts which one to equip!
  let doubler := fromOracle ["Token Doubler", "{3}{G}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."]
  let g2 := addPermanent g0 doubler ⟨0⟩ ⟨0⟩
  let g2 := addToHand (withWhiteMana g2 ⟨0⟩ 2) simpleEquip ⟨0⟩
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Test Blade").id)
  let g2 := passBoth (mustApply g2 ⟨0⟩ .pay)
  let g2 := passBoth g2
  let germs2 := (g2.permanentsOf ⟨0⟩).filter (fun o => g2.hasSubtype o .germ)
  let promptedHost := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => germs2.size == 2
    | _ => false
  let chosenGerm := germs2[1]!
  let g2 := mustApply g2 ⟨0⟩ (.choosePermanents #[chosenGerm.id])
  let lwDoubleOk := promptedHost &&
    (namedPermanent g2 "Test Blade").attachedTo == some chosenGerm.id
  buffOk && lwSingleOk && lwDoubleOk

/-!
## 1783 — Grakk the Pacifist
-/

#guard (mbcRuling 1783).comment.contains "resolves before the spell that caused it to trigger"

/- Ruling 1783: Grakk's cast trigger resolves before the Aura spell targeting an
opponent's creature, and still draws a card even if that Aura is countered. -/
#guard
  let auraCard := fromOracle ["Pacify Test", "{W}", "Enchantment — Aura",
    "Enchant creature", "Enchanted creature can't attack or block."]
  let g := addPermanent mbcMain grakkThePacifist ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToHand (withWhiteMana g ⟨0⟩ 2) auraCard ⟨0⟩
  let handBefore := handSize g ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Pacify Test").id)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  let g := mustApply g ⟨0⟩ .pay
  -- Stack has Pacify Test below Grakk's trigger; counter Pacify Test first!
  let auraId := (g.stack.find? (fun e => (g.object! e.objectId).name == "Pacify Test")).get!.objectId
  let g := g.counterStackSpell auraId
  let g := passBoth g -- Grakk's trigger still resolves and draws 1 card
  handSize g ⟨0⟩ == handBefore && !onBattlefield g "Pacify Test"

/-!
## 1784 — Nivea, Beloved Battlemage
-/

#guard (mbcRuling 1784).comment.contains "Akroma, Angel of Wrath"

/- Ruling 1784: Nivea's first ability untaps and removes a blocked attacker from
combat; her activated ability sacrifices her to create an Akroma, Angel of Wrath
token (6/6 legendary Angel with flying, first strike, vigilance, trample, haste,
protection from black and red). -/
#guard
  -- Blocked attacker removed from combat & untapped
  let g := addPermanent mbcMain niveaBelovedBattlemage ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hg := namedPermanent g "Hill Giant"
  let bear := namedPermanent g "Grizzly Bears"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[hg.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(bear.id, hg.id)])
  let g := passBoth g -- Nivea becomes-blocked trigger resolves
  let g := mustApply g ⟨0⟩ .accept -- untap and remove Hill Giant from combat
  let hgAfter := namedPermanent g "Hill Giant"
  let removedOk := !hgAfter.status.tapped && !hgAfter.status.attacking
  -- Activated ability creates Akroma, Angel of Wrath token
  let gA := addPermanent mbcMain niveaBelovedBattlemage ⟨0⟩ ⟨0⟩
  let gA := withWhiteMana gA ⟨0⟩ 8
  let gA := mustApply gA ⟨0⟩ (.activate (namedPermanent gA "Nivea, Beloved Battlemage").id 0)
  let gA := passBoth (mustApply gA ⟨0⟩ .pay)
  let akroma := namedPermanent gA "Akroma, Angel of Wrath"
  let akromaOk := !onBattlefield gA "Nivea, Beloved Battlemage" &&
    akroma.printed.isToken && gA.treatedAsLegendary akroma &&
    gA.power akroma == 6 && gA.toughness akroma == 6 &&
    gA.hasFlying akroma && gA.hasFirstStrike akroma &&
    gA.hasVigilance akroma && gA.hasTrample akroma && gA.hasHaste akroma
  removedOk && akromaOk

/-!
## 1785–1786 — Rulebreaker deckbuilding rules
-/

#guard (mbcRuling 1785).comment.contains "designated as your deck's commander"
#guard (mbcRuling 1786).comment.contains "singleton" || (mbcRuling 1786).comment.contains "only one of any card"

/- Rulings 1785–1786: Rulebreaker only applies when designated as commander,
and preserves singleton / 100-card Commander restrictions. -/
#guard
  let fallenAngel := fromOracle ["Fallen Angel", "{3}{B}{B}", "Creature — Angel", "3/3", "Flying"]
  let asCommander := (validateCommanderDeck #[selumaLightOfAysen] (#[fallenAngel] ++ Array.replicate 98 plains)).isOk
  let inThe99 := !(validateCommanderDeck #[blorTheImpervious] (#[selumaLightOfAysen, fallenAngel] ++ Array.replicate 97 forest)).isOk
  let dupRejected := match validateCommanderDeck #[selumaLightOfAysen] (#[fallenAngel, fallenAngel] ++ Array.replicate 97 plains) with
    | .error (.duplicateCard "Fallen Angel" 2) => true | _ => false
  asCommander && inThe99 && dupRejected

/-!
## 1787 — Worzel, the Protector
-/

#guard (mbcRuling 1787).comment.contains "Scryb Sprites"

/- Ruling 1787: Worzel's -8 creates ten Scryb Sprites tokens ({G} 1/1 Faerie with flying). -/
#guard
  let g := enterPermanent mbcMain worzelTheProtector ⟨0⟩
  let wz := namedPermanent g "Worzel, the Protector"
  let g := g.recordPutCounters wz.id .loyalty 4 (byPlayer := some ⟨0⟩)
  let g := passBoth (mustApply g ⟨0⟩ (.activate wz.id 2))
  let sprites := (g.permanentsOf ⟨0⟩).filter (fun o => o.name == "Scryb Sprites" && o.printed.isToken)
  sprites.size == 10 && sprites.all (fun s =>
    g.power s == 1 && g.toughness s == 1 && g.hasSubtype s .faerie && g.hasFlying s &&
    (g.colors s).contains .green)

/-!
## 1788–1790 — Yume, Chronicler of Valor (Assist, CR 702.132)
-/

#guard (mbcRuling 1788).comment.contains "Targets are chosen for that spell before you choose another player"
#guard (mbcRuling 1789).comment.contains "Only the generic mana portion"
#guard (mbcRuling 1790).comment.contains "mana of any type may be spent to cast"

/- Rulings 1788–1790 & CR 702.132a: Yume grants assist to the first spell you
cast on your turn. Targets are chosen BEFORE choosing an assisting player; then
the chosen helper gets a mana-ability window (caster cannot activate yet), then
the caster gets their CR 601.2g mana-ability window (helper cannot activate
anymore — even on an all-generic spell where the helper will pay all generic
mana!), and only after both windows finish does the helper pay generic mana
before the caster pays the remaining total cost. Under an `anyMana` permission,
colored symbols still don't become generic (Ruling 1790); when another player
pays generic mana, both players draw a card; if the caster can't pay the
remaining cost, CR 734.1 reversal restores the helper's mana too. -/
#guard
  let targetedSpell := fromOracle ["Guided Strike Test", "{2}{W}", "Sorcery",
    "Target creature gets +2/+2 until end of turn."]
  let g0 := addPermanent mbcMain yumeChroniclerOfValor ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 plains ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 forest ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana g0 ⟨1⟩ 1
  let g0 := addToHand g0 targetedSpell ⟨0⟩
  let h0Before := handSize g0 ⟨0⟩
  let h1Before := handSize g0 ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Guided Strike Test").id)
  -- Ruling 1788: target prompt opens BEFORE assist player prompt!
  let targetsFirst := g1.pending == .chooseTargets ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent (namedPermanent g1 "Grizzly Bears").id))
  -- Now assistPlayer opens for player 0
  let assistPlayerOpen := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.assistPlayer _)) => true
    | _ => false
  let g1 := mustApply g1 ⟨0⟩ (.chooseMode 0) -- choose player 1 to assist
  -- CR 702.132a step 1: helper's mana-ability window opens BEFORE caster's window!
  let helperWindowOpen := match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption .assistManaWindow) => true
    | _ => false
  let helperCanTapInOwnWindow := g1.canActivateManaAbility ⟨1⟩ && !g1.canActivateManaAbility ⟨0⟩
  let g1 := mustApply g1 ⟨1⟩ (.tapForMana (namedPermanent g1 "Forest").id (.colored .green))
  let g1 := mustApply g1 ⟨1⟩ .pay -- helper finishes mana abilities
  -- CR 702.132a step 2: caster's CR 601.2g mana-ability window opens BEFORE helper pays!
  let casterWindowOpen := g1.pending == .activateManaAbilities ⟨0⟩ &&
    g1.canActivateManaAbility ⟨0⟩ && !g1.canActivateManaAbility ⟨1⟩
  let g1 := mustApply g1 ⟨0⟩ (.tapForMana (namedPermanent g1 "Plains").id (.colored .white))
  let g1 := mustApply g1 ⟨0⟩ .pay -- caster finishes mana abilities -> helper payment opens!
  -- CR 702.132a step 3: helper pays generic mana (both mana-ability windows are now closed!)
  let assistCapIs2 := match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.assistPay 2)) => true
    | _ => false
  let noManaInPayStep := !g1.canActivateManaAbility ⟨1⟩ && !g1.canActivateManaAbility ⟨0⟩
  let rejects3 := !(g1.apply ⟨1⟩ (.chooseX 3)).isOk
  let g1 := mustApply g1 ⟨1⟩ (.chooseX 2) -- player 1 pays {2}; caster immediately pays {W}; Yume triggers!
  let g1 := passBoth g1 -- Yume trigger resolves: both players draw a card!
  let bothDrew := handSize g1 ⟨0⟩ == h0Before && handSize g1 ⟨1⟩ == h1Before + 1
  -- Purely generic spell ({2}): caster STILL gets CR 601.2g window even when helper pays all {2}!
  let genSpell := fromOracle ["Free Relic Test", "{2}", "Artifact"]
  let gGen := addPermanent mbcMain yumeChroniclerOfValor ⟨0⟩ ⟨0⟩
  let gGen := addPermanent gGen plains ⟨0⟩ ⟨0⟩
  let gGen := withGreenMana gGen ⟨1⟩ 2
  let gGen := addToHand gGen genSpell ⟨0⟩
  let gGen := mustApply gGen ⟨0⟩ (.cast (handCardNamed gGen ⟨0⟩ "Free Relic Test").id)
  let gGen := mustApply gGen ⟨0⟩ (.chooseMode 0) -- choose player 1
  let gGen := mustApply gGen ⟨1⟩ .decline -- helper finishes mana window
  let genCasterWindow := gGen.pending == .activateManaAbilities ⟨0⟩
  let gGen := mustApply gGen ⟨0⟩ (.tapForMana (namedPermanent gGen "Plains").id (.colored .white))
  let gGen := mustApply gGen ⟨0⟩ .pay
  let gGen := mustApply gGen ⟨1⟩ (.chooseX 2) -- helper pays all {2}; spell completes & caster kept {W}!
  let genOk := genCasterWindow && (gGen.player ⟨0⟩).manaPool.get (.colored .white) == 1 &&
    gGen.stack.any (fun e => (gGen.findObject? e.objectId).any (·.name == "Free Relic Test"))
  -- Ruling 1790: under `anyMana` permission on a {2}{W} spell from exile, assist cap is STILL 2 (not 3)!
  let gAny := addPermanent mbcMain yumeChroniclerOfValor ⟨0⟩ ⟨0⟩
  let gAny := addPermanent gAny grizzlyBears ⟨0⟩ ⟨0⟩
  let (gAny, exSpell) := gAny.allocObject targetedSpell ⟨0⟩ .exile none
  let gAny := gAny.createEffect (.playPermission exSpell.id
    { player := ⟨0⟩, anyMana := true })
  let gAny := mustApply gAny ⟨0⟩ (.cast exSpell.id)
  let gAny := mustApply gAny ⟨0⟩ (.target (.permanent (namedPermanent gAny "Grizzly Bears").id))
  let gAny := mustApply gAny ⟨0⟩ (.chooseMode 0)
  let gAny := mustApply gAny ⟨1⟩ .decline -- helper finishes mana window
  let gAny := mustApply gAny ⟨0⟩ .pay -- caster finishes mana window -> assistPay opens
  let anyManaCapIs2 := match gAny.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.assistPay 2)) => true
    | _ => false
  targetsFirst && assistPlayerOpen && helperWindowOpen && helperCanTapInOwnWindow &&
    casterWindowOpen && assistCapIs2 && noManaInPayStep && rejects3 && bothDrew &&
    genOk && anyManaCapIs2

/- CR 702.132a / 800.4: when the assisting player leaves the game during
`assistManaWindow` (before CR 601.2g), the caster still gets their CR 601.2g
mana-ability window; when the assisting player leaves during `assistPay`
(after CR 601.2g already closed), the cast proceeds straight into CR 601.2h
caster payment without reopening `.activateManaAbilities` (completing if caster
already has the mana, or reversing under CR 734.1 even if caster still has
untapped lands). -/
#guard
  let genSpell := fromOracle ["Solo Relic Test", "{2}", "Artifact"]
  let gBase := skipTo threeStarted .precombatMain 40
  let gBase := addPermanent gBase yumeChroniclerOfValor ⟨0⟩ ⟨0⟩
  let gBase := addPermanent gBase mountain ⟨0⟩ ⟨0⟩
  let gBase := addPermanent gBase mountain ⟨0⟩ ⟨0⟩
  let gBase := addToHand gBase genSpell ⟨0⟩
  -- Case 1: helper concedes during assistManaWindow -> caster still gets CR 601.2g window!
  let gMW := mustApply gBase ⟨0⟩ (.cast (handCardNamed gBase ⟨0⟩ "Solo Relic Test").id)
  let gMW := mustApply gMW ⟨0⟩ (.chooseMode 0) -- choose player 1
  let gMW := mustApply gMW ⟨1⟩ .concede
  let mwOpensCasterWindow := gMW.pending == .activateManaAbilities ⟨0⟩
  -- Case 2a: helper concedes during assistPay after caster floated {2} -> casts immediately without reopening 601.2g!
  let gPaid := withWhiteMana gBase ⟨0⟩ 2
  let gPaid := mustApply gPaid ⟨0⟩ (.cast (handCardNamed gPaid ⟨0⟩ "Solo Relic Test").id)
  let gPaid := mustApply gPaid ⟨0⟩ (.chooseMode 0)
  let gPaid := mustApply gPaid ⟨1⟩ .decline
  let gPaid := mustApply gPaid ⟨0⟩ .pay -- caster finishes 601.2g -> assistPay opens for player 1
  let gPaid := mustApply gPaid ⟨1⟩ .concede
  let payLeaveCastOk := gPaid.pending == .none && gPaid.proposedSpell.isNone &&
    gPaid.stack.any (fun e => (gPaid.findObject? e.objectId).any (·.name == "Solo Relic Test"))
  -- Case 2b: helper concedes during assistPay when caster floated 0 mana (even with 2 untapped Mountains)
  -- -> reverses under CR 734.1 instead of reopening CR 601.2g!
  let gRev := mustApply gBase ⟨0⟩ (.cast (handCardNamed gBase ⟨0⟩ "Solo Relic Test").id)
  let gRev := mustApply gRev ⟨0⟩ (.chooseMode 0)
  let gRev := mustApply gRev ⟨1⟩ .decline
  let gRev := mustApply gRev ⟨0⟩ .pay
  let gRev := mustApply gRev ⟨1⟩ .concede
  let payLeaveReverseOk := gRev.pending == .none && gRev.proposedSpell.isNone &&
    gRev.stack.isEmpty && ((gRev.player ⟨0⟩).hand.any fun id => (gRev.findObject? id).any (·.name == "Solo Relic Test"))
  mwOpensCasterWindow && payLeaveCastOk && payLeaveReverseOk

/-!
## 1791–1792 — Flitwing, Lyev Detective
-/

#guard (mbcRuling 1791).comment.contains "Clue artifact tokens"
#guard (mbcRuling 1792).comment.contains "noncreature permanent onto the battlefield attacking"

/- Rulings 1791–1792: Flitwing optionally replaces token creation with Clue tokens.
If a creature token that would enter tapped and attacking is replaced by a Clue
(a noncreature artifact), the Clue enters tapped but NOT attacking! -/
#guard
  let atkTokenMaker := fromOracle ["Raid Maker", "{1}{R}", "Creature — Human", "2/2",
    "Whenever Raid Maker attacks, create a 1/1 red Goblin creature token that's tapped and attacking."]
  let g := addPermanent mbcMain flitwingLyevDetective ⟨0⟩ ⟨0⟩
  let g := addPermanent g atkTokenMaker ⟨0⟩ ⟨0⟩
  let rm := namedPermanent g "Raid Maker"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[rm.id] (some ⟨1⟩))
  let g := passBoth g -- Raid Maker trigger resolves -> Flitwing optional replacement opens!
  let replOpened := match g.pending with | .chooseReplacement ⟨0⟩ _ => true | _ => false
  -- Decline creates the attacking Goblin; Accept creates a Clue that is NOT attacking.
  let gDecl := Idle.settle (mustApply g ⟨0⟩ .decline) 10
  let declGoblin := (gDecl.permanentsOf ⟨0⟩).any (fun o => gDecl.hasSubtype o .goblin && o.status.attacking)
  let gAcc := Idle.settle (mustApply g ⟨0⟩ .accept) 10
  let clues := (gAcc.permanentsOf ⟨0⟩).filter (fun o => gAcc.hasSubtype o .clue)
  let accClueNotAttacking := clues.size == 1 && !gAcc.isCreature clues[0]! && !clues[0]!.status.attacking
  replOpened && declGoblin && accClueNotAttacking

/-!
## 1793 — Grandmother Goby
-/

#guard (mbcRuling 1793).comment.contains "Merfolk tokens are created even if the spell isn't countered"

/- Ruling 1793: Grandmother Goby creates Merfolk tokens equal to mana spent
even when the noncreature spell can't be countered! -/
#guard
  let uncounterable := fromOracle ["Unstoppable Draw", "{2}{U}", "Sorcery",
    "This spell can't be countered.", "Draw a card."]
  let g := addPermanent mbcMain grandmotherGoby ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana g ⟨0⟩ 3) uncounterable ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Unstoppable Draw").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g -- Grandmother Goby trigger resolves
  let merfolk := (g.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g.hasSubtype o .merfolk)
  let stillOnStack := g.stack.any (fun e => (g.object! e.objectId).name == "Unstoppable Draw")
  merfolk.size == 3 && stillOnStack

/-!
## 1794–1795 — Gustha Ebbasdotter
-/

#guard (mbcRuling 1794).comment.contains "resolves before the spell that causes it to trigger"
#guard (mbcRuling 1795).comment.contains "from the three you just drew or ones that were already in your hand"

/- Rulings 1794–1795: Casting your first spell on an opponent's turn triggers
Gustha before the spell resolves (even if countered), drawing 3 and letting you
put any 2 cards from your hand (existing or newly drawn) on top of your library. -/
#guard
  let g := addPermanent mbcMain gusthaEbbasdotter ⟨0⟩ ⟨0⟩
  -- Advance to opponent's precombat main phase and pass priority to player 0
  let g := mbcNextUpkeep g
  let g := skipTo g .precombatMain 20
  let g := addToHand g grizzlyBears ⟨0⟩
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop g plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g := addToHand (withRedMana g ⟨0⟩ 2) lightningBolt ⟨0⟩
  let g := mustApply g ⟨1⟩ .pass -- now player 0 has priority on opponent's turn!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Lightning Bolt").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  -- Gustha triggered on top of Lightning Bolt! Counter Lightning Bolt; trigger still resolves!
  let boltId := (g.stack.find? (fun e => (g.object! e.objectId).name == "Lightning Bolt")).get!.objectId
  let g := g.counterStackSpell boltId
  let g := passBoth g -- Gustha resolves: drew 3 cards, now pick 2 cards from hand for top of library
  let bearId := (handCardNamed g ⟨0⟩ "Grizzly Bears").id
  let swampId := (handCardNamed g ⟨0⟩ "Swamp").id
  let g := mustApply g ⟨0⟩ (.choosePermanents #[bearId, swampId])
  let g := Idle.settle g 10
  let topName := (g.player ⟨0⟩).library.back?.map (fun id => (g.object! id).name)
  !inHand g ⟨0⟩ "Grizzly Bears" && !inHand g ⟨0⟩ "Swamp" &&
    (topName == some "Swamp" || topName == some "Grizzly Bears")

/-!
## 1796–1807 — Sash and Waistcoat, Unmen (Manifest & anyPlayerCanActivate)
-/

#guard (mbcRuling 1796).comment.contains "still resolve even if the creature it refers to is no longer face down"
#guard (mbcRuling 1797).comment.contains "player who activated the ability"
#guard (mbcRuling 1798).comment.contains "2/2 face-down creature card with no name"
#guard (mbcRuling 1799).comment.contains "special action"
#guard (mbcRuling 1800).comment.contains "morph cost or disguise cost"
#guard (mbcRuling 1801).comment.contains "after it loses its abilities"
#guard (mbcRuling 1802).comment.contains "doesn't cause any enters abilities to trigger"
#guard (mbcRuling 1803).comment.contains "can't have the same name as any other creature"
#guard (mbcRuling 1804).comment.contains "otherwise the same permanent"
#guard (mbcRuling 1805).comment.contains "face-down permanent leaves the battlefield"
#guard (mbcRuling 1806).comment.contains "easily differentiated from each other"
#guard (mbcRuling 1807).comment.contains "instant or sorcery card on the battlefield face up"

/- Rulings 1796–1807: Opponent can activate Sash and Waistcoat's `{3}: Manifest`
as a sorcery on their turn, manifesting the top card of THEIR OWN library as a
nameless colorless 2/2 creature; turning a manifested creature face up is a
special action that doesn't re-trigger ETB and preserves the same permanent
(including Sash and Waistcoat's unblockable trigger); an instant/sorcery card
manifested face down cannot be turned face up for its mana cost. -/
#guard
  let etbCreature := fromOracle ["ETB Healer", "{1}{W}", "Creature — Human", "2/2",
    "When ETB Healer enters, you gain 3 life."]
  let g0 := addPermanent mbcMain sashAndWaistcoatUnmen ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 lightningBolt ⟨0⟩
  -- Player 0 activates to manifest Lightning Bolt (an instant: can't be turned face up)
  let g0 := withBlueMana g0 ⟨0⟩ 3
  let sash := namedPermanent g0 "Sash and Waistcoat, Unmen"
  let g0 := mustApply g0 ⟨0⟩ (.activate sash.id 0)
  let g0 := passBoth (mustApply g0 ⟨0⟩ .pay)
  let p0FaceDown := ((g0.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let fdStatsOk := g0.name p0FaceDown == "" && g0.power p0FaceDown == 2 &&
    g0.toughness p0FaceDown == 2 && g0.objectManaValue p0FaceDown == 0
  let instantCantTurnUp := (g0.activatedAbilitiesOf p0FaceDown).all (!·.isTurnFaceUp)
  -- Ruling 1797: Advance to Player 1's main phase (after draw step); Player 1 activates Player 0's Sash and Waistcoat!
  let g1 := skipTo (mbcNextUpkeep g0) .precombatMain 20
  let g1 := addToLibraryTop g1 etbCreature ⟨1⟩
  let g1 := withWhiteMana g1 ⟨1⟩ 5
  let sash1 := namedPermanent g1 "Sash and Waistcoat, Unmen"
  let g1 := mustApply g1 ⟨1⟩ (.activate sash1.id 0)
  let g1 := passBoth (mustApply g1 ⟨1⟩ .pay)
  let p1FaceDown := ((g1.permanentsOf ⟨1⟩).find? (·.status.faceDown)).get!
  -- Ruling 1799, 1802, 1804: Player 1 turns their manifested ETB Healer face up (special action, no ETB life gain!)
  let lifeBefore := (g1.player ⟨1⟩).life
  let turnUpIdx := ((g1.activatedAbilitiesOf p1FaceDown).findIdx? (·.isTurnFaceUp)).get!
  let g1 := mustApply g1 ⟨1⟩ (.activate p1FaceDown.id turnUpIdx)
  let g1 := mustApply g1 ⟨1⟩ .pay
  let turnedUp := (g1.findObject? p1FaceDown.id).get!
  let turnUpOk := !turnedUp.status.faceDown && turnedUp.name == "ETB Healer" &&
    (g1.player ⟨1⟩).life == lifeBefore
  fdStatsOk && instantCantTurnUp && turnUpOk

/-!
## 1808–1811 — Tolabow, Loch Rascal
-/

#guard (mbcRuling 1808).comment.contains "expands the color identity"
#guard (mbcRuling 1809).comment.contains "Giant Growth"
#guard (mbcRuling 1810).comment.contains "resolves before the spell that caused it to trigger"
#guard (mbcRuling 1811).comment.contains "prowess ability of the Otter token"

/- Rulings 1810–1811: Tolabow's cast trigger creates the 1/1 prowess Otter token
before the triggering instant resolves (even if countered), and that triggering
spell does NOT trigger the newly created Otter's prowess. -/
#guard
  let g := addPermanent mbcMain tolabowLochRascal ⟨0⟩ ⟨0⟩
  let g := addToHand (withRedMana g ⟨0⟩ 2) lightningBolt ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Lightning Bolt").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let boltId := (g.stack.find? (fun e => (g.object! e.objectId).name == "Lightning Bolt")).get!.objectId
  let g := g.counterStackSpell boltId
  let g := Idle.settle g 10
  let otters := (g.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken &&
    (g.subtypes o).any (fun s => CardSubtype.ofOracle? "Otter" == some s))
  otters.size == 1 && g.power otters[0]! == 1 && g.toughness otters[0]! == 1

/-!
## 1812 — Istvan, Butcher of Eln
-/

#guard (mbcRuling 1812).comment.contains "Istvan can't attack for any reason"

/- Ruling 1812: Istvan prevents all damage dealt to him by creatures (but NOT
noncreature spells like Lightning Bolt), and if tapped he doesn't have to attack. -/
#guard
  let g := addPermanent mbcMain istvanButcherOfEln ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let ist := namedPermanent g "Istvan, Butcher of Eln"
  let hg := namedPermanent g "Hill Giant"
  -- Damage from a creature is prevented; damage from Lightning Bolt kills him (1/3 vs 3 damage)!
  let gCr := g.dealDamageToPermanent ist 3 (source := some (g.snapshot hg))
  let preventedFromCreature := (namedPermanent gCr "Istvan, Butcher of Eln").status.damage == 0
  let gBolt := addToHand (withRedMana g ⟨1⟩ 2) lightningBolt ⟨1⟩
  let gBolt := mustApply gBolt ⟨0⟩ .pass
  let gBolt := mustApply gBolt ⟨1⟩ (.cast (handCardNamed gBolt ⟨1⟩ "Lightning Bolt").id)
  let gBolt := mustApply gBolt ⟨1⟩ (.target (.permanent ist.id))
  let gBolt := Idle.settle (mustApply gBolt ⟨1⟩ .pay) 10
  let killedBySpell := !onBattlefield gBolt "Istvan, Butcher of Eln"
  -- When tapped, player 0 can legally declare 0 attackers
  let gTap := g.becomeTapped ist
  let gTap := skipToPending gTap .declareAttackers 40
  let tappedCanSkip := (gTap.apply ⟨0⟩ (.declareAttackers #[] none)).isOk
  preventedFromCreature && killedBySpell && tappedCanSkip

/-!
## 1813–1815 — Kuroki, Thief of Talents
-/

#guard (mbcRuling 1813).comment.contains "three or fewer cards in their library"
#guard (mbcRuling 1814).comment.contains "while Kuroki's ability is resolving"
#guard (mbcRuling 1815).comment.contains "only put counters on Kuroki if the opponent declines"

/- Rulings 1813–1815: If opponent declines to draw 4, Kuroki gets two +1/+1
counters. If opponent accepts and draws 4, and you decline to cast a spell from
their hand, Kuroki does NOT get +1/+1 counters. -/
#guard
  let g0 := addPermanent mbcMain kurokiThiefOfTalents ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 grizzlyBears ⟨1⟩
  let g0 := skipToPending g0 (.chooseTargets ⟨0⟩) 40
  let g0 := mustApply g0 ⟨0⟩ (.target (.player ⟨1⟩)) -- target opponent
  let g0 := passBoth g0 -- trigger resolves -> opponent chooses whether to draw 4
  -- Branch A: opponent declines -> Kuroki gets two +1/+1 counters
  let gDecl := Idle.settle (mustApply g0 ⟨1⟩ .decline) 10
  let declCounters := (namedPermanent gDecl "Kuroki, Thief of Talents").status.plusOnePlusOne == 2
  -- Branch B: opponent accepts -> draws 4, player 0 declines to cast -> Kuroki gets ZERO counters!
  let gAcc := mustApply g0 ⟨1⟩ .accept
  let gAcc := Idle.settle (mustApply gAcc ⟨0⟩ .decline) 10
  let accNoCounters := (namedPermanent gAcc "Kuroki, Thief of Talents").status.plusOnePlusOne == 0
  declCounters && accNoCounters

/-!
## 1816–1820 — Miss Highwater
-/

#guard (mbcRuling 1816).comment.contains "copy exactly what was printed on the original permanent"
#guard (mbcRuling 1817).comment.contains "permanent" || (mbcRuling 1817).comment.contains "permanents being copied is a token"
#guard (mbcRuling 1818).comment.contains "copying something else"
#guard (mbcRuling 1819).comment.contains "Any enters abilities of the copied permanent will trigger"
#guard (mbcRuling 1820).comment.contains "doesn't matter what happens to Miss Highwater after that"

/- Rulings 1816–1820: Miss Highwater deals combat damage to player 1; player 1
accepts discarding hand, draws 7, and gets a contract counter. Even after Miss
Highwater leaves the battlefield, when player 1 loses the game (in a 3-player
game), player 0 creates token copies of every artifact and creature player 1
controlled (using LKI printed values, not counters/tapped state), and ETB
triggers on copied permanents fire! -/
#guard
  let etbArt := fromOracle ["Healing Relic", "{2}", "Artifact", "When Healing Relic enters, you gain 2 life."]
  let g0 := skipTo threeStarted .precombatMain 40
  let g0 := addPermanent g0 missHighwater ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 etbArt ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let mh := namedPermanent g0 "Miss Highwater"
  let g0 := skipToPending g0 .declareAttackers 40
  let g0 := mustApply g0 ⟨0⟩ (.declareAttackers #[mh.id] (some ⟨1⟩))
  let g0 := passAll3 g0
  let g0 := mustApply g0 ⟨1⟩ (.declareBlockers #[])
  let g0 := passAll3 g0 -- combat damage -> Miss Highwater triggers!
  let g0 := passAll3 g0 -- trigger resolves -> player 1 chooses whether to discard hand
  let g0 := mustApply g0 ⟨1⟩ .accept
  let g0 := Idle.settle g0 10
  let hasContract := (g0.player ⟨1⟩).counterCount .contract == 1
  -- Ruling 1820: remove Miss Highwater before player 1 loses!
  let g0 := g0.moveToOwnerGraveyard (namedPermanent g0 "Miss Highwater") "removed"
  let lifeBefore := (g0.player ⟨0⟩).life
  -- Player 1 loses via lethal life loss -> delayed trigger fires with LKI snapshot!
  let g0 := g0.loseLife ⟨1⟩ 30
  let g0 := g0.checkSBA
  let g0 := Idle.settle g0 30
  let hasCopiedBear := (g0.permanentsOf ⟨0⟩).any (fun o => o.name == "Grizzly Bears" && o.printed.isToken)
  let hasCopiedRelic := (g0.permanentsOf ⟨0⟩).any (fun o => o.name == "Healing Relic" && o.printed.isToken)
  -- Ruling 1819: Healing Relic copy's ETB gained 2 life for player 0!
  let etbFired := (g0.player ⟨0⟩).life == lifeBefore + 2
  hasContract && hasCopiedBear && hasCopiedRelic && etbFired

/-!
## 1821–1825 — Olinda the Oblivious
-/

#guard (mbcRuling 1821).comment.contains "not on whether Olinda is on the battlefield"
#guard (mbcRuling 1822).comment.contains "creature's controller's upkeep"
#guard (mbcRuling 1823).comment.contains "moved to another creature"
#guard (mbcRuling 1824).comment.contains "duration of the effect applying the granted ability ends"
#guard (mbcRuling 1825).comment.contains "more than one odor counter on it"

/- Rulings 1821–1825: Olinda puts an odor counter on opponent's creature and
grants "At the beginning of your upkeep, you lose 2 life" while it has an odor
counter — even after Olinda leaves, and only once even with 2 odor counters.
Once all odor counters are removed, the duration ends permanently even if
another odor counter is later put on it! -/
#guard
  let g := addPermanent mbcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToHand (withBlackMana g ⟨0⟩ 4) olindaTheOblivious ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Olinda the Oblivious").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g -- Olinda enters, ETB triggers targeting opponent's Grizzly Bears
  let bear := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := passBoth g -- odor counter placed + ability granted
  -- Remove Olinda (Ruling 1821) and add a 2nd odor counter (Ruling 1825)
  let g := g.moveToOwnerGraveyard (namedPermanent g "Olinda the Oblivious") "removed"
  let g := g.recordPutCounters bear.id .odor 1 (byPlayer := some ⟨0⟩)
  -- Advance to Player 1's upkeep (Ruling 1822): Player 1 loses exactly 2 life (not 4)!
  let g := Idle.settle (mbcNextUpkeep g) 20
  let lostTwoOnly := (g.player ⟨1⟩).life == 18 && (g.player ⟨0⟩).life == 20
  -- Ruling 1824: remove all odor counters, then put a new odor counter on it -> ability does NOT come back!
  let g2 := g.recordRemoveCounters bear.id .odor 2 (byPlayer := some ⟨1⟩)
  let g2 := g2.recordPutCounters bear.id .odor 1 (byPlayer := some ⟨1⟩)
  let g2 := Idle.settle (mbcNextUpkeep (mbcNextUpkeep g2)) 20
  let expiredPermanently := (g2.player ⟨1⟩).life == 18
  lostTwoOnly && expiredPermanently

/-!
## 1826 — Sahir, Visitor in Darkness
-/

#guard (mbcRuling 1826).comment.contains "trigger only once, even though you also lose exactly 1 life"

/- Ruling 1826: Sahir's Eminence upkeep deals 1 damage to you; Sahir's second
ability triggers ONLY ONCE (not twice for damage + resulting life loss), putting
one +1/+1 counter on Sahir. A second separate 1-life-loss effect triggers it a
second time and draws a card! -/
#guard
  let loseOne := fromOracle ["Pain Pin", "{B}", "Sorcery", "You lose 1 life."]
  let g := addPermanent mbcMain sahirVisitorInDarkness ⟨0⟩ ⟨0⟩
  -- Advance to Player 0's next upkeep
  let g := mbcNextUpkeep (mbcNextUpkeep g)
  let g := Idle.settle g 20
  let afterUpkeep := (namedPermanent g "Sahir, Visitor in Darkness").status.plusOnePlusOne == 1
  let g := skipTo g .precombatMain 20
  let hBefore := handSize g ⟨0⟩
  let g := addToHand (withBlackMana g ⟨0⟩ 2) loseOne ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Pain Pin").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let afterSecond := (namedPermanent g "Sahir, Visitor in Darkness").status.plusOnePlusOne == 2 &&
    handSize g ⟨0⟩ == hBefore + 1
  afterUpkeep && afterSecond

/-!
## 1827–1828 — Thomil, the Destroyer
-/

#guard (mbcRuling 1827).comment.contains "second ability isn't a mana ability"
#guard (mbcRuling 1828).comment.contains "Lord of the Pit"

/- Rulings 1827–1828: Thomil's `0` loyalty ability uses the stack (not a mana
ability, CR 605.1a); his `-5` creates a Lord of the Pit token (7/7 flying trample
Demon with upkeep sacrifice/7-damage trigger — deals 7 damage if you can't
sacrifice another creature, including when an effect stops you from sacrificing
creatures). -/
#guard
  let cantSacEnch := fromOracle ["No Sacrifice Test", "{1}{W}", "Enchantment",
    "You can't sacrifice creatures."]
  let g := enterPermanent mbcMain thomilTheDestroyer ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let th := namedPermanent g "Thomil, the Destroyer"
  -- Activate 0 ability: it goes on the stack!
  let g0 := mustApply g ⟨0⟩ (.activate th.id 1)
  let usesStack := g0.stack.size == 1
  -- Activate -5 ability: creates Lord of the Pit token
  let g5 := g.recordPutCounters th.id .loyalty 1 (byPlayer := some ⟨0⟩)
  let g5 := passBoth (mustApply g5 ⟨0⟩ (.activate th.id 2))
  let lotp := namedPermanent g5 "Lord of the Pit"
  let lotpOk := lotp.printed.isToken && g5.power lotp == 7 && g5.toughness lotp == 7 &&
    g5.hasFlying lotp && g5.hasTrample lotp && g5.hasSubtype lotp .demon
  -- Normal upkeep: sacrifices Grizzly Bears, takes 0 damage
  let lifeBeforeSac := (g5.player ⟨0⟩).life
  let gSac := Idle.settle (mbcNextUpkeep (mbcNextUpkeep g5)) 20
  let sacOk := !(gSac.permanentsOf ⟨0⟩).any (·.name == "Grizzly Bears") &&
    (gSac.player ⟨0⟩).life == lifeBeforeSac
  -- Upkeep when another creature exists but can't be sacrificed: Bears stays and Lord deals 7!
  let gCant := addPermanent g5 cantSacEnch ⟨0⟩ ⟨0⟩
  let lifeBeforeCant := (gCant.player ⟨0⟩).life
  let gCant := Idle.settle (mbcNextUpkeep (mbcNextUpkeep gCant)) 20
  let cantSacDeals7 := (gCant.permanentsOf ⟨0⟩).any (·.name == "Grizzly Bears") &&
    (gCant.player ⟨0⟩).life == lifeBeforeCant - 7
  usesStack && lotpOk && sacOk && cantSacDeals7

end Mtg.Engine.MbcRulingTests.Part2

-- Merged from MbcOracleTests3.lean
/-
# Engine behavior for Mystery Booster Commander Edition (MBC) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings `1829–1875` on MBC cards
(`Balefang the Unslayable` through `Homer, the Hermit`), tagged with their ids
in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbcRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbcMain : Game :=
  skipTo started .precombatMain 40

private def mbcNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1829–1830 — Balefang the Unslayable
-/

#guard (mbcRuling 1829).comment.contains "Baneslayer Angel"
#guard (mbcRuling 1830).comment.contains "must attack a player other than the controller"

/- Rulings 1829–1830: Balefang's ETB gives target opponent a tapped Baneslayer
Angel token (5/5 flying first strike lifelink protection from Demons & Dragons)
that is goaded indefinitely; Balefang also prevents players from gaining life. -/
#guard
  let g := addToHand (withRedMana mbcMain ⟨0⟩ 5) balefangTheUnslayable ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Balefang the Unslayable").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- ETB targets opponent
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  let angel := namedPermanent g "Baneslayer Angel"
  let angelOk := angel.printed.isToken && angel.status.tapped &&
    g.controllerOf angel == some ⟨1⟩ &&
    g.power angel == 5 && g.toughness angel == 5 &&
    g.hasFlying angel && g.hasFirstStrike angel && g.hasLifelink angel &&
    angel.status.goaded
  let noLifeGain := ((g.gainLife ⟨1⟩ 5).player ⟨1⟩).life == 20
  angelOk && noLifeGain

/-!
## 1831 — Chira, All In
-/

#guard (mbcRuling 1831).comment.contains "only when an effect instructs you to flip one or more coins"

/- Ruling 1831: Discarding at random triggers Chira (+1/+1 counter + tapped
Treasure token), while a normal non-random discard does NOT trigger Chira. -/
#guard
  let randDisc := fromOracle ["Random Discard Test", "{R}", "Sorcery", "Discard a card at random."]
  let normDisc := fromOracle ["Normal Discard Test", "{R}", "Sorcery", "Discard a card."]
  let g0 := addPermanent mbcMain chiraAllIn ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (withRedMana g0 ⟨0⟩ 2) mountain ⟨0⟩) forest ⟨0⟩
  -- Random discard triggers Chira
  let gR := addToHand g0 randDisc ⟨0⟩
  let gR := mustApply gR ⟨0⟩ (.cast (handCardNamed gR ⟨0⟩ "Random Discard Test").id)
  let gR := Idle.settle (mustApply gR ⟨0⟩ .pay) 20
  let randOk := (namedPermanent gR "Chira, All In").status.plusOnePlusOne == 1 &&
    (gR.permanentsOf ⟨0⟩).any (fun o => gR.hasSubtype o .treasure && o.status.tapped)
  -- Normal discard does NOT trigger Chira
  let gN := addToHand g0 normDisc ⟨0⟩
  let gN := mustApply gN ⟨0⟩ (.cast (handCardNamed gN ⟨0⟩ "Normal Discard Test").id)
  let gN := mustApply gN ⟨0⟩ .pay
  let gN := passBoth gN
  let gN := Idle.settle (mustApply gN ⟨0⟩ (.discard (handCardNamed gN ⟨0⟩ "Mountain").id)) 10
  let normOk := (namedPermanent gN "Chira, All In").status.plusOnePlusOne == 0 &&
    !(gN.permanentsOf ⟨0⟩).any (fun o => gN.hasSubtype o .treasure)
  randOk && normOk

/-!
## 1832–1833 — Dragon's Smile
-/

#guard (mbcRuling 1832).comment.contains "alternative cost of {0}"
#guard (mbcRuling 1833).comment.contains "follow all timing rules and pay all costs"

/- Rulings 1832–1833: Once during each of your turns, Dragon's Smile lets you
pay `{0}` instead of the mana cost for a spell you cast from exile; mandatory
additional costs must still be paid, a second exiled spell the same turn does
not get `{0}`, and lands played from exile follow normal timing rules. -/
#guard
  let costlySac := fromOracle ["Sac Draw Test", "{3}{R}", "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.", "Draw a card."]
  let g0 := addPermanent mbcMain dragonsSmile ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let (g0, ex1) := g0.allocObject costlySac ⟨0⟩ .exile none
  let (g0, ex2) := g0.allocObject hillGiant ⟨0⟩ .exile none
  let g0 := g0.createEffect (.playPermission ex1.id { player := ⟨0⟩ })
  let g0 := g0.createEffect (.playPermission ex2.id { player := ⟨0⟩ })
  let hBefore := handSize g0 ⟨0⟩
  -- Cast ex1 from exile with Dragon's Smile's {0} alt cost; must still sacrifice Grizzly Bears!
  let g1 := mustApply g0 ⟨0⟩ (.cast ex1.id)
  let altPromptOpen := g1.pending == .chooseAlternativeCast ⟨0⟩ .costSpec
  let g1 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g1 := mustApply g1 ⟨0⟩ .pay
  -- Mandatory sacrifice cost prompt opens (no mana needed!)
  let bear := namedPermanent g1 "Grizzly Bears"
  let g1 := mustApply g1 ⟨0⟩ (.sacrifice bear.id)
  let g1 := passBoth g1
  let firstFreeWithSac := altPromptOpen && !onBattlefield g1 "Grizzly Bears" && handSize g1 ⟨0⟩ == hBefore + 1
  -- Second spell from exile this turn does NOT offer Dragon's Smile's {0} alt cost!
  let g2 := mustApply g1 ⟨0⟩ (.cast ex2.id)
  let secondNotFree := g2.pending == .activateManaAbilities ⟨0⟩
  firstFreeWithSac && secondNotFree

/-!
## 1834–1837 — Jabs, Mistress of Mockery
-/

#guard (mbcRuling 1834).comment.contains "Triggered abilities use the word"
#guard (mbcRuling 1835).comment.contains "also unaffected by Jabs's"
#guard (mbcRuling 1836).comment.contains "causes the ability to trigger an additional time"
#guard (mbcRuling 1837).comment.contains "linked abilities"

/- Rulings 1834–1837: A triggered ability of a permanent you control but don't
own triggers an additional time under Jabs, whereas a permanent you both own
and control triggers only once. -/
#guard
  let atkDraw := fromOracle ["Borrowed Scout", "{1}{U}", "Creature — Human", "2/2",
    "Whenever Borrowed Scout attacks, draw a card."]
  let g := addPermanent mbcMain jabsMistressOfMockery ⟨0⟩ ⟨0⟩
  -- Owned by player 1, controlled by player 0!
  let g := addPermanent g atkDraw ⟨1⟩ ⟨0⟩
  let scout := namedPermanent g "Borrowed Scout"
  let hBefore := handSize g ⟨0⟩
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[scout.id] (some ⟨1⟩))
  let twoTriggers := g.waitingTriggers.size == 2 || g.stack.size == 2
  let g := Idle.settle g 20
  twoTriggers && handSize g ⟨0⟩ == hBefore + 2

/-!
## 1838 — Joven and Chandler
-/

#guard (mbcRuling 1838).comment.contains "mana value of the artifact as it last existed on the battlefield"

/- Ruling 1838: When an artifact goes to a graveyard from the battlefield,
Joven and Chandler gets +1/+1 counters equal to its mana value. -/
#guard
  let bigRelic := fromOracle ["Gilded Relic", "{4}", "Artifact"]
  let g := addPermanent mbcMain jovenAndChandler ⟨0⟩ ⟨0⟩
  let g := addPermanent g bigRelic ⟨1⟩ ⟨1⟩
  let g := g.destroyPermanent (namedPermanent g "Gilded Relic")
  let g := Idle.settle g 20
  (namedPermanent g "Joven and Chandler").status.plusOnePlusOne == 4

/-!
## 1839–1840 — Matoc, Lavamancer
-/

#guard (mbcRuling 1839).comment.contains "follow all timing rules and pay all costs"
#guard (mbcRuling 1840).comment.contains "exactly 2 damage to multiple permanents"

/- Rulings 1839–1840: Matoc's activated ability deals 2 damage -> triggers Matoc
once, exiling the top card of your library and letting you play it until the end
of your next turn; dealing 2 damage simultaneously to multiple recipients still
triggers Matoc only once! -/
#guard
  let sweep2 := fromOracle ["Sweep Two", "{1}{R}", "Sorcery", "Sweep Two deals 2 damage to each creature."]
  let g := addPermanent mbcMain matocLavamancer ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := addToLibraryTop (addToLibraryTop g mountain ⟨0⟩) forest ⟨0⟩
  let g := addToHand (withRedMana g ⟨0⟩ 2) sweep2 ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Sweep Two").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  -- Exactly 1 card exiled (Forest), not 3!
  let exiledByMatoc := g.objects.filter (fun o => o.zone == .exile && o.name == "Forest")
  let mountainStillInLib := !inExile g "Mountain"
  exiledByMatoc.size == 1 && mountainStillInLib && g.mayPlay ⟨0⟩ exiledByMatoc[0]!

/-!
## 1841 — The Unluckiest Planeswalker
-/

#guard (mbcRuling 1841).comment.contains "doesn't target the player the Aura will enchant"

/- Ruling 1841: The Unluckiest Planeswalker's +1 adds mana whose rider creates
a 1/1 red Gremlin when spent to cast an Aura; its -3 moves an Aura attached to
you onto an opponent with hexproof (doesn't target!), while refusing an opponent
with protection from black (can't legally enchant). -/
#guard
  let curseAura := fromOracle ["Test Curse", "{1}{B}", "Enchantment — Aura Curse",
    "Enchant player", "If enchanted player would lose life, they lose twice that much life instead."]
  let oppHex := fromOracle ["Player Hexproof", "{W}", "Enchantment", "You have hexproof."]
  let g0 := enterPermanent mbcMain theUnluckiestPlaneswalker ⟨0⟩
  let g0 := addPermanent g0 oppHex ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 curseAura ⟨1⟩ ⟨1⟩
  let curse := namedPermanent g0 "Test Curse"
  let g0 := g0.attachAuraToPlayer curse ⟨0⟩
  let upw := namedPermanent g0 "The Unluckiest Planeswalker"
  -- -3 moves Test Curse from player 0 onto hexproof player 1!
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate upw.id 1))
  let movedOntoHexproof := (namedPermanent g1 "Test Curse").attachedToPlayer == some ⟨1⟩
  -- +1 adds mana of any color; spending it to cast an Aura creates a 1/1 red Gremlin!
  let whiteAura := fromOracle ["Simple Aura", "{W}", "Enchantment — Aura",
    "Enchant creature", "Enchanted creature gets +1/+1."]
  let g2 := enterPermanent mbcMain theUnluckiestPlaneswalker ⟨0⟩
  let g2 := addPermanent g2 grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 whiteAura ⟨0⟩
  let g2 := passBoth (mustApply g2 ⟨0⟩ (.activate (namedPermanent g2 "The Unluckiest Planeswalker").id 0))
  let g2 := mustApply g2 ⟨0⟩ (.chooseMode 0) -- choose white mana
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Simple Aura").id)
  let g2 := mustApply g2 ⟨0⟩ (.target (.permanent (namedPermanent g2 "Grizzly Bears").id))
  let g2 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  let gremlinCreated := (g2.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken &&
    (g2.subtypes o).any (fun s => CardSubtype.ofOracle? "Gremlin" == some s))
  movedOntoHexproof && gremlinCreated

/-!
## 1842–1843 — Autumn Willow, Harmony
-/

#guard (mbcRuling 1842).comment.contains "land creature including {T} in its cost"
#guard (mbcRuling 1843).comment.contains "triggered mana ability"

/- Rulings 1842–1843: Autumn Willow creates a 1/1 green Forest Dryad land
creature token (affected by summoning sickness on the turn it enters!); next
turn, tapping that land creature for mana adds an extra `{G}` immediately
without using the stack (triggered mana ability), while tapping an ordinary
noncreature Forest adds only 1 `{G}`. -/
#guard
  let g := addToHand (withGreenMana mbcMain ⟨0⟩ 5) autumnWillowHarmony ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Autumn Willow, Harmony").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let dryad0 := ((g.permanentsOf ⟨0⟩).find? (fun o => g.hasSubtype o .dryad && g.isLand o && g.isCreature o)).get!
  let sickTurn1 := !(g.apply ⟨0⟩ (.tapForMana dryad0.id (.colored .green))).isOk
  -- Advance to Player 0's next main phase so Dryad is no longer summoning sick
  let g := skipTo (mbcNextUpkeep (mbcNextUpkeep g)) .precombatMain 20
  let dryad := ((g.permanentsOf ⟨0⟩).find? (fun o => g.hasSubtype o .dryad && g.isLand o && g.isCreature o)).get!
  let g := addPermanent g forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g "Forest"
  -- Tap Forest Dryad: adds {G}{G} directly, stack stays empty!
  let g1 := mustApply g ⟨0⟩ (.tapForMana dryad.id (.colored .green))
  let dryadOk := g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.get (.colored .green) == 2
  -- Tap regular Forest: adds only {G}
  let g2 := mustApply g ⟨0⟩ (.tapForMana f.id (.colored .green))
  let forestOk := (g2.player ⟨0⟩).manaPool.get (.colored .green) == 1
  sickTurn1 && dryadOk && forestOk

/-!
## 1844–1852 — Glava, Five-Advents Mage
-/

#guard (mbcRuling 1844).comment.contains "Endless One"
#guard (mbcRuling 1845).comment.contains "additional costs that include {X}"
#guard (mbcRuling 1846).comment.contains "not the mana symbol {X}"
#guard (mbcRuling 1847).comment.contains "Activated abilities contain a colon"
#guard (mbcRuling 1848).comment.contains "doesn't change the amount of mana you have to pay"
#guard (mbcRuling 1849).comment.contains "order in which you choose to put the triggered abilities on the stack"
#guard (mbcRuling 1850).comment.contains "won't affect the number of targets"
#guard (mbcRuling 1851).comment.contains "division of that damage is declared during the casting"
#guard (mbcRuling 1852).comment.contains "X is 0 for the purpose of determining the mana value of a permanent"

/- Rulings 1844–1852: Casting a permanent spell with `{X}` in its mana cost
(paying X=0, costing 0 mana!) triggers Glava -> accepting sets X=5 so it enters
with five +1/+1 counters (while its battlefield mana value is still 0!).
Activating a non-mana ability with `{X}` in its cost (paying X=0) also triggers
Glava -> accepting sets X=5! Once-each-turn cap prevents doing it twice in one turn. -/
#guard
  let endlessOne := fromOracle ["Endless One Test", "{X}", "Creature — Eldrazi", "0/0",
    "Endless One Test enters with X +1/+1 counters on it."]
  let xActiv := fromOracle ["X Cannon", "{2}", "Artifact",
    "{X}, {T}: X Cannon deals X damage to any target."]
  let g0 := addPermanent mbcMain glavaFiveAdventsMage ⟨0⟩ ⟨0⟩
  -- 1. Permanent spell with {X} in mana cost: cast for X=0, Glava sets X=5!
  let g1 := addToHand g0 endlessOne ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Endless One Test").id)
  let g1 := mustApply g1 ⟨0⟩ (.chooseX 0)
  let g1 := passBoth g1 -- Glava trigger resolves -> choose accept to set X = 5!
  let g1 := mustApply g1 ⟨0⟩ .accept
  let g1 := passBoth g1 -- Endless One resolves with X = 5!
  let eo := namedPermanent g1 "Endless One Test"
  let spellXOk := eo.status.plusOnePlusOne == 5 && g1.objectManaValue eo == 0
  -- 2. Activated non-mana ability with {X}: activate for X=0, Glava sets X=5 -> deals 5 damage!
  let g2 := addPermanent g0 xActiv ⟨0⟩ ⟨0⟩
  let cannon := namedPermanent g2 "X Cannon"
  let g2 := mustApply g2 ⟨0⟩ (.activate cannon.id 0)
  let g2 := mustApply g2 ⟨0⟩ (.chooseX 0)
  let g2 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := passBoth g2 -- Glava trigger resolves
  let g2 := mustApply g2 ⟨0⟩ .accept -- X becomes 5!
  let g2 := passBoth g2 -- X Cannon ability resolves dealing 5 damage!
  let activXOk := (g2.player ⟨1⟩).life == 15
  spellXOk && activXOk

/-!
## 1853 — Greensleeves
-/

#guard (mbcRuling 1853).comment.contains "Giant Badger"

/- Ruling 1853: Greensleeves's +2 creates a Giant Badger token (2/2 Badger that
gets +2/+2 until end of turn whenever it blocks). -/
#guard
  let g := enterPermanent mbcMain greensleeves ⟨0⟩
  let g := passBoth (mustApply g ⟨0⟩ (.activate (namedPermanent g "Greensleeves").id 0))
  let badger := namedPermanent g "Giant Badger"
  badger.printed.isToken && g.power badger == 2 && g.toughness badger == 2 &&
    (g.subtypes badger).any (fun s => CardSubtype.ofOracle? "Badger" == some s) &&
    !badger.printed.triggeredAbilities.isEmpty

/-!
## 1854–1855 — Maular, the Next Evolution
-/

#guard (mbcRuling 1854).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (mbcRuling 1855).comment.contains "gets +X/+Y"

/- Rulings 1854–1855: Maular (10/10, MV 7) attacking triggers its ability,
doubling its power and toughness to 20/20 (+10/+10); a creature with `{X}` in
its mana cost on the battlefield has X = 0 for mana value. -/
#guard
  let g := addPermanent mbcMain maularTheNextEvolution ⟨0⟩ ⟨0⟩
  let m := namedPermanent g "Maular, the Next Evolution"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[m.id] (some ⟨1⟩))
  let g := passBoth g -- Maular attack trigger resolves
  g.power (namedPermanent g "Maular, the Next Evolution") == 20 &&
    g.toughness (namedPermanent g "Maular, the Next Evolution") == 20

/-!
## 1856 — Meatsqueak, Hoard Lord
-/

#guard (mbcRuling 1856).comment.contains "between zero and six Foods"

/- Ruling 1856: Meatsqueak gives Squirrels +0/+0 at 6 Foods, +3/+3 at 7 Foods,
and +6/+6 at 14 Foods. -/
#guard
  let g0 := addPermanent mbcMain meatsqueakHoardLord ⟨0⟩ ⟨0⟩
  let g6 := (List.range 6).foldl (fun g _ => (g.createOneToken ⟨0⟩ foodToken).1) g0
  let g7 := (g6.createOneToken ⟨0⟩ foodToken).1
  let g14 := (List.range 7).foldl (fun g _ => (g.createOneToken ⟨0⟩ foodToken).1) g7
  g6.power (namedPermanent g6 "Meatsqueak, Hoard Lord") == 2 &&
    g7.power (namedPermanent g7 "Meatsqueak, Hoard Lord") == 5 &&
    g7.toughness (namedPermanent g7 "Meatsqueak, Hoard Lord") == 6 &&
    g14.power (namedPermanent g14 "Meatsqueak, Hoard Lord") == 8

/-!
## 1857 — Arzakon
-/

#guard (mbcRuling 1857).comment.contains "Black Lotus"

/- Ruling 1857: Arzakon's -3 creates a Black Lotus token ({0} artifact with
"{T}, Sacrifice this token: Add three mana of any one color."). -/
#guard
  let g := enterPermanent mbcMain arzakon ⟨0⟩
  let g := passBoth (mustApply g ⟨0⟩ (.activate (namedPermanent g "Arzakon").id 1))
  let lotus := namedPermanent g "Black Lotus"
  let g := mustApply g ⟨0⟩ (.activateManaAbility lotus.id 0 #[.colored .blue, .colored .blue, .colored .blue] #[])
  lotus.printed.isToken && !onBattlefield g "Black Lotus" &&
    (g.player ⟨0⟩).manaPool.get (.colored .blue) == 3

/-!
## 1858–1862 — Ashaya's Enduring Bond (Legendary Sorcery, CR 205.4e)
-/

#guard (mbcRuling 1858).comment.contains "normal rules for a commander"
#guard (mbcRuling 1859).comment.contains "unless you control a legendary creature or a legendary planeswalker"
#guard (mbcRuling 1860).comment.contains "carries no additional rules"
#guard (mbcRuling 1861).comment.contains "combined mana cost of its two halves"
#guard (mbcRuling 1862).comment.contains "Galvanic Giant"

/- Rulings 1858–1862: Ashaya's Enduring Bond is a legendary sorcery that can be
your commander: cannot be cast without controlling a legendary creature or
planeswalker; once cast with one (3 mana spent -> discover 3), losing the
legendary creature before resolution does NOT stop it from resolving and
discovering a MV <= 3 nonland card! -/
#guard
  let g0 := addToHand (withRedMana (withGreenMana mbcMain ⟨0⟩ 3) ⟨0⟩ 3) ashayasEnduringBond ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨0⟩
  let bondId := (handCardNamed g0 ⟨0⟩ "Ashaya's Enduring Bond").id
  -- Cannot cast without a legendary creature or planeswalker
  let blockedWithoutLegend := !(g0.apply ⟨0⟩ (.cast bondId)).isOk
  -- With a legendary creature, casting succeeds; even if that legend dies before resolution, discover still resolves!
  let g1 := addPermanent g0 blorTheImpervious ⟨0⟩ ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.cast bondId)
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := g1.moveToOwnerGraveyard (namedPermanent g1 "Blor the Impervious") "removed"
  let g1 := passBoth g1 -- discover 3 hits Grizzly Bears (MV 2)
  let g1 := mustApply g1 ⟨0⟩ (.cast (g1.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!.id)
  let g1 := Idle.settle g1 20
  blockedWithoutLegend && onBattlefield g1 "Grizzly Bears"

/-!
## 1863–1866 — Chief Magistrate of Mercadia
-/

#guard (mbcRuling 1863).comment.contains "game starts with no monarch"
#guard (mbcRuling 1864).comment.contains "original characteristics of the token"
#guard (mbcRuling 1865).comment.contains "token enters as whatever that creature token copied"
#guard (mbcRuling 1866).comment.contains "enters-the-battlefield abilities of the copied token"

/- Rulings 1863–1866: The game starts with no monarch; Chief Magistrate entering
makes you the monarch, and on your upkeep creates a 2/1 haste Goblin token and
then copies each creature token you control (yielding 2 Goblins!). -/
#guard
  let startsNoMonarch := mbcMain.players.all (!·.isMonarch)
  let g := addToHand (withWhiteMana (withRedMana mbcMain ⟨0⟩ 3) ⟨0⟩ 3) chiefMagistrateOfMercadia ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Chief Magistrate of Mercadia").id)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let becameMonarch := (g.player ⟨0⟩).isMonarch
  -- Advance past Turn 1's monarch end-step trigger and Turn 2 into Player 0's Turn 3 upkeep!
  let g := Idle.settle (mbcNextUpkeep (mbcNextUpkeep (Idle.settle (skipTo g .end 20) 20))) 30
  let goblins := (g.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g.hasSubtype o .goblin)
  startsNoMonarch && becameMonarch && goblins.size == 2

/-!
## 1867–1871 — Elda, Conjurer of Spectacle (Demonstrate, CR 702.144)
-/

#guard (mbcRuling 1867).comment.contains "choose whether to make a copy as the demonstrate ability resolves"
#guard (mbcRuling 1868).comment.contains "that copy goes on top of the stack"
#guard (mbcRuling 1869).comment.contains "opponent will know the targets of your original spell and your copy"
#guard (mbcRuling 1870).comment.contains "opponent's copy will resolve first, then your copy will resolve"
#guard (mbcRuling 1871).comment.contains "choose not to copy it, no opponent will get to copy it"

/- Rulings 1867–1871: Elda grants demonstrate to your first nonlegendary creature
spell each turn. Accepting creates your copy then opponent's copy ON TOP of the
stack (opponent's copy resolves first, then yours, then the original spell!);
declining creates NO copy for either player; a legendary creature does NOT get
demonstrate. -/
#guard
  let g0 := addPermanent mbcMain eldaConjurerOfSpectacle ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withGreenMana g0 ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let gCast := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Grizzly Bears").id)
  let gCast := mustApply gCast ⟨0⟩ .pay
  let gTrig := passBoth gCast -- demonstrate trigger resolves -> BoolChoiceKind.demonstrateCopy
  -- Ruling 1871: declining gives neither player a copy
  let gDecl := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 20
  let declOk := ((gDecl.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).size == 1 &&
    ((gDecl.permanentsOf ⟨1⟩).filter (·.name == "Grizzly Bears")).size == 0
  -- Rulings 1867–1870: accepting puts caster's copy above original and opponent's copy on top!
  let gAcc := mustApply gTrig ⟨0⟩ .accept
  let topIsOppCopy := match gAcc.stack.back? with
    | some e => e.controller == ⟨1⟩ && (gAcc.object! e.objectId).isCopy
    | none => false
  let stackOrderOk := gAcc.stack.size == 3 && topIsOppCopy &&
    gAcc.stack[1]!.controller == ⟨0⟩ && (gAcc.object! gAcc.stack[1]!.objectId).isCopy &&
    gAcc.stack[0]!.controller == ⟨0⟩ && !(gAcc.object! gAcc.stack[0]!.objectId).isCopy
  let gEnd := Idle.settle gAcc 20
  let resolvedTokensOk :=
    ((gEnd.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).size == 2 &&
    ((gEnd.permanentsOf ⟨1⟩).filter (fun o => o.name == "Grizzly Bears" && o.printed.isToken)).size == 1
  declOk && stackOrderOk && resolvedTokensOk

/-!
## 1872–1873 — Feroz, Ulgrotha's Warden
-/

#guard (mbcRuling 1872).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (mbcRuling 1873).comment.contains "Feroz's Ban"

/- Rulings 1872–1873: Feroz's 0 ability lets you put a permanent card with `{X}`
and MV <= 4 from hand onto the battlefield (X = 0); Feroz's -7 creates a Feroz's
Ban token that makes creature spells cost `{2}` more to cast. -/
#guard
  let g := enterPermanent mbcMain ferozUlgrothasWarden ⟨0⟩
  let fz := namedPermanent g "Feroz, Ulgrotha's Warden"
  let g := g.recordPutCounters fz.id .loyalty 2 (byPlayer := some ⟨0⟩)
  let g := passBoth (mustApply g ⟨0⟩ (.activate fz.id 2))
  let ban := namedPermanent g "Feroz's Ban"
  let g := addToHand g grizzlyBears ⟨0⟩
  let bearCard := handCardNamed g ⟨0⟩ "Grizzly Bears"
  let increasedCost := g.playManaCost bearCard bearCard.printed
  ban.printed.isToken && increasedCost.genericCount == 3

/-!
## 1874–1875 — Homer, the Hermit
-/

#guard (mbcRuling 1874).comment.contains "calculated only once, as Homer's ability resolves"
#guard (mbcRuling 1875).comment.contains "each landfall ability of the permanents you control will trigger"

/- Rulings 1874–1875: Homer's landfall mills target player twice the number of
Crabs/Lobsters/etc. you control at resolution (Homer alone = 1 Crab -> mills 2). -/
#guard
  let g := addPermanent mbcMain homerTheHermit ⟨0⟩ ⟨0⟩
  let g := addToHand g island ⟨0⟩
  let libBefore := (g.player ⟨1⟩).library.size
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Island").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  (g.player ⟨1⟩).library.size == libBefore - 2

end Mtg.Engine.MbcRulingTests.Part3

-- Merged from MbcOracleTests4.lean
/-
# Engine behavior for Mystery Booster Commander Edition (MBC) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings `1876–1923` on MBC cards
(`Itazura, Lingering Wick` through `Jeweled Amulet`), tagged with their ids in
`uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbcRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbcMain : Game :=
  skipTo started .precombatMain 40

private def mbcNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

private def passAll3 (g : Game) : Game :=
  applyIdle (applyIdle (applyIdle g))

/-!
## 1876–1880 — Itazura, Lingering Wick
-/

#guard (mbcRuling 1876).comment.contains "exiled face up by default"
#guard (mbcRuling 1877).comment.contains "keeps their number secret until all players simultaneously reveal"
#guard (mbcRuling 1878).comment.contains "while Itazura's ability is resolving"
#guard (mbcRuling 1879).comment.contains "must choose 0 as the value of X"
#guard (mbcRuling 1880).comment.contains "can't choose to cast it for any alternative costs"

/- Rulings 1876–1880: At upkeep, Itazura exiles top 3 cards, opponents secretly
bid numbers (in 3-player game, tie lets controller choose among tied winners),
Itazura deals that much damage to the chosen winner, winner may cast one exiled
spell without paying its mana cost during resolution, and controller puts an
uncast exiled card into hand! -/
#guard
  let g0 := skipTo threeStarted .precombatMain 40
  let g0 := addPermanent g0 itazuraLingeringWick ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) mountain ⟨0⟩
  -- Advance to Player 0's next upkeep (3 players -> 3 turns around)
  let g := skipTo g0 .end 40
  let g := passAll3 g
  let g := skipTo g .end 40
  let g := passAll3 g
  let g := skipTo g .end 40
  let g := passAll3 g
  let g := passAll3 g -- Itazura upkeep trigger resolves!
  -- Player 1 bids 3, Player 2 bids 3 (tie!) -> Player 0 chooses Player 2 (mode 1)
  let g := mustApply g ⟨1⟩ (.chooseX 3)
  let g := mustApply g ⟨2⟩ (.chooseX 3)
  let tieOpen := match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.secretBidWinner _ 3)) => true
    | _ => false
  let g := mustApply g ⟨0⟩ (.chooseMode 1) -- choose Player 2
  -- Player 2 took 3 damage and may cast one of the exiled cards for free (casts Grizzly Bears)
  let bear := (g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let g := mustApply g ⟨2⟩ (.cast bear.id)
  -- Player 0 puts Hill Giant into hand
  let hg := (g.objects.find? (fun o => o.zone == .exile && o.name == "Hill Giant")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[hg.id])
  let g := Idle.settle g 30
  tieOpen && (g.player ⟨2⟩).life == 17 && (g.player ⟨1⟩).life == 20 &&
    onBattlefield g "Grizzly Bears" && g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨2⟩ &&
    inHand g ⟨0⟩ "Hill Giant"

/-!
## 1881–1885 — Jandor, Fortuned Traveler (Saddle, CR 702.171)
-/

#guard (mbcRuling 1881).comment.contains "\"Saddled\" isn't an ability"
#guard (mbcRuling 1882).comment.contains "can attack or block as normal even if they aren't saddled"
#guard (mbcRuling 1883).comment.contains "copy won't be saddled"
#guard (mbcRuling 1884).comment.contains "even if that permanent is already saddled"
#guard (mbcRuling 1885).comment.contains "still draw a card and create a Food token"

/- Rulings 1881–1885: Jandor makes a Beast a Mount with saddle 2; tapping
another creature with power >= 2 saddles it (even if already saddled!); losing
abilities doesn't stop it from being saddled; attacking while saddled gives
+2/+2, draws a card, and creates a Food (even if the creature leaves before the
trigger resolves); cleanup clears saddled. -/
#guard
  let testBeast := fromOracle ["Test Beast", "{2}{G}", "Creature — Beast", "3/3"]
  let g := addPermanent mbcMain jandorFortunedTraveler ⟨0⟩ ⟨0⟩
  let g := addPermanent g testBeast ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let beast := namedPermanent g "Test Beast"
  let bear := namedPermanent g "Grizzly Bears"
  let hg := namedPermanent g "Hill Giant"
  let isMount := (g.subtypes beast).any (fun s => CardSubtype.ofOracle? "Mount" == some s)
  -- Saddle Test Beast using Grizzly Bears (power 2)
  let g := mustApply g ⟨0⟩ (.activate beast.id 0)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[bear.id])
  let g := passBoth g
  let saddledOnce := (namedPermanent g "Test Beast").status.saddled
  -- Ruling 1884: can saddle again even when already saddled!
  let g := mustApply g ⟨0⟩ (.activate beast.id 0)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[hg.id])
  let g := passBoth g
  let saddledTwice := (namedPermanent g "Test Beast").status.saddled
  -- Ruling 1885: attack with saddled Test Beast, remove it before trigger resolves -> still draw + Food!
  let hBefore := handSize g ⟨0⟩
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[beast.id] (some ⟨1⟩))
  let g := g.moveToOwnerGraveyard (namedPermanent g "Test Beast") "removed"
  let g := passBoth g
  let resolvedWithoutCreature := handSize g ⟨0⟩ == hBefore + 1 &&
    (g.permanentsOf ⟨0⟩).any (fun o => g.hasSubtype o .food)
  -- Ruling 1881: cleanup clears saddled designation!
  let gClean := addPermanent mbcMain jandorFortunedTraveler ⟨0⟩ ⟨0⟩
  let gClean := addPermanent gClean testBeast ⟨0⟩ ⟨0⟩
  let gClean := addPermanent gClean grizzlyBears ⟨0⟩ ⟨0⟩
  let bC := namedPermanent gClean "Test Beast"
  let gClean := passBoth (mustApply (mustApply gClean ⟨0⟩ (.activate bC.id 0)) ⟨0⟩ (.choosePermanents #[(namedPermanent gClean "Grizzly Bears").id]))
  let saddledPreCleanup := (namedPermanent gClean "Test Beast").status.saddled
  let gClean := mbcNextUpkeep gClean
  let clearedAtCleanup := !(namedPermanent gClean "Test Beast").status.saddled
  isMount && saddledOnce && saddledTwice && resolvedWithoutCreature && saddledPreCleanup && clearedAtCleanup

/-!
## 1886 — Lyna, Veil of Vengeance
-/

#guard (mbcRuling 1886).comment.contains "multiple evasion abilities, such as shadow and flying"

/- Ruling 1886: Lyna puts a shadow counter on another creature; a creature with
both shadow and flying can only be blocked by a creature with BOTH shadow and
flying (or reach). -/
#guard
  let flyingCr := fromOracle ["Wind Bird", "{1}{U}", "Creature — Bird", "2/2", "Flying"]
  let shadowOnly := fromOracle ["Shadow Walker", "{1}{B}", "Creature — Spirit", "2/2", "Shadow"]
  let shadowFlyer := fromOracle ["Shadow Drake", "{2}{U}", "Creature — Drake", "2/2", "Flying, shadow"]
  let g := addPermanent mbcMain lynaVeilOfVengeance ⟨0⟩ ⟨0⟩
  let g := addPermanent g flyingCr ⟨0⟩ ⟨0⟩
  let g := addPermanent g shadowOnly ⟨1⟩ ⟨1⟩
  let g := addPermanent g shadowFlyer ⟨1⟩ ⟨1⟩
  let lyna := namedPermanent g "Lyna, Veil of Vengeance"
  let bird := namedPermanent g "Wind Bird"
  let g := withBlueMana g ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.activate lyna.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bird.id))
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[bird.id] (some ⟨1⟩))
  let g := passBoth g
  let sOnly := namedPermanent g "Shadow Walker"
  let sFly := namedPermanent g "Shadow Drake"
  let blockedByShadowOnly := (g.apply ⟨1⟩ (.declareBlockers #[(sOnly.id, bird.id)])).isOk
  let blockedByShadowFlyer := (g.apply ⟨1⟩ (.declareBlockers #[(sFly.id, bird.id)])).isOk
  !blockedByShadowOnly && blockedByShadowFlyer

/-!
## 1887 — The Madcap Jester
-/

#guard (mbcRuling 1887).comment.contains "follow all timing rules and pay all costs"

/- Ruling 1887: In a 3-player game, The Madcap Jester attacking makes BOTH
opponents exile the top card of their libraries simultaneously, and its second
ability grants play permission (with mana of any type) for BOTH exiled cards! -/
#guard
  let g := skipTo threeStarted .precombatMain 40
  let g := addPermanent g theMadcapJester ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g grizzlyBears ⟨1⟩
  let g := addToLibraryTop g hillGiant ⟨2⟩
  let jester := namedPermanent g "The Madcap Jester"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[jester.id] (some ⟨1⟩))
  let g := Idle.settle g 20
  let exBear := (g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let exGiant := (g.objects.find? (fun o => o.zone == .exile && o.name == "Hill Giant")).get!
  g.mayPlay ⟨0⟩ exBear && g.mayPlay ⟨0⟩ exGiant

/-!
## 1888–1889 — Massimo, the Magician
-/

#guard (mbcRuling 1888).comment.contains "only while the granted ability is resolving"
#guard (mbcRuling 1889).comment.contains "ceases to exist the next time state-based actions are performed"

/- Rulings 1888–1889: Massimo exiles a MV 1 instant (`Lightning Bolt`) from
your graveyard when a creature enters and binds that specific exiled card to
the granted combat-damage trigger (`boundStepEnv`). When that creature deals
combat damage, copying and casting the exiled Bolt for free deals 3 damage, or
declining causes the copy to cease to exist! -/
#guard
  let g := addToGraveyard mbcMain lightningBolt ⟨0⟩
  let g := addToHand (withWhiteMana (withBlueMana (withRedMana g ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2) massimoTheMagician ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Massimo, the Magician").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g -- Massimo enters, ETB targets Lightning Bolt in graveyard!
  let boltGy := namedGraveyardCard g ⟨0⟩ "Lightning Bolt"
  let g := mustApply g ⟨0⟩ (.target (.card boltGy.id))
  let g := passBoth g -- Lightning Bolt exiled & Massimo gains combat-damage trigger
  -- Advance to Player 0's next turn so Massimo loses summoning sickness while retaining the granted ability!
  let g := skipTo (mbcNextUpkeep (mbcNextUpkeep g)) .precombatMain 20
  let mass := namedPermanent g "Massimo, the Magician"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[mass.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- 3 combat damage -> player 1 at 17; granted trigger fires!
  let g := passBoth g -- granted trigger resolves -> copy Lightning Bolt offered!
  -- Branch A: decline -> copy ceases to exist (Ruling 1889)
  let gDecl := Idle.settle (mustApply g ⟨0⟩ .decline) 10
  let declNoCopies := !gDecl.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt")
  -- Branch B: cast copy targeting player 1 -> player 1 drops to 14!
  let copyObj := (g.objects.find? (fun o => o.isCopy && o.name == "Lightning Bolt")).get!
  let gCast := mustApply g ⟨0⟩ (.cast copyObj.id)
  let gCast := mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))
  let gCast := Idle.settle gCast 20
  declNoCopies && (gCast.player ⟨1⟩).life == 14

/-!
## 1890 — The Muckslinger Gang
-/

#guard (mbcRuling 1890).comment.contains "until the end of combat step ends"

/- Ruling 1890: Another creature you control gets +3/+3 while not attacking or
blocking, and loses that +3/+3 as soon as it becomes an attacking creature. -/
#guard
  let g := addPermanent mbcMain theMuckslingerGang ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let buffedAtRest := g.power bear == 5 && g.toughness bear == 5
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  let unbuffedAttacking := g.power (namedPermanent g "Grizzly Bears") == 2
  buffedAtRest && unbuffedAttacking

/-!
## 1891 — Olag and Miau, New Friends
-/

#guard (mbcRuling 1891).comment.contains "both a Cat and a Zombie counts only once"

/- Ruling 1891: Olag and Miau is BOTH a Zombie and a Cat; when tapped at your
end step, it counts only ONCE (opponent loses 1 life, not 2). -/
#guard
  let g := addPermanent mbcMain olagAndMiauNewFriends ⟨0⟩ ⟨0⟩
  let om := namedPermanent g "Olag and Miau, New Friends"
  let g := g.becomeTapped om
  let g := Idle.settle (skipTo g .end 20) 20
  (g.player ⟨1⟩).life == 19

/-!
## 1892–1893 — Rikala, Homarid King
-/

#guard (mbcRuling 1892).comment.contains "check to see if the tide is high"
#guard (mbcRuling 1893).comment.contains "Rikala's last ability is a mana ability"

/- Rulings 1892–1893: Adding a 4th tide counter outside upkeep does NOT remove
counters; at 3+ tide counters, tapping an Island for mana adds an additional
`{U}` immediately without using the stack; on upkeep when 4+ tide counters are
present, all tide counters are removed. -/
#guard
  let g := addPermanent mbcMain rikalaHomaridKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨0⟩ ⟨0⟩
  let rik := namedPermanent g "Rikala, Homarid King"
  let isl := namedPermanent g "Island"
  -- Put 4 tide counters outside upkeep -> they stay!
  let g := g.recordPutCounters rik.id .tide 4 (byPlayer := some ⟨0⟩)
  let stayedAt4 := (namedPermanent g "Rikala, Homarid King").status.counterCount .tide == 4
  -- Tap Island at 4 tide counters -> adds {U}{U} with empty stack (mana ability, Ruling 1893)
  let gTap := mustApply g ⟨0⟩ (.tapForMana isl.id (.colored .blue))
  let manaAbilityOk := gTap.stack.isEmpty && (gTap.player ⟨0⟩).manaPool.get (.colored .blue) == 2
  -- Next upkeep adds 5th counter -> removes ALL tide counters (0 left)!
  let gUp := Idle.settle (mbcNextUpkeep (mbcNextUpkeep g)) 20
  let clearedAtUpkeep := (namedPermanent gUp "Rikala, Homarid King").status.counterCount .tide == 0
  stayedAt4 && manaAbilityOk && clearedAtUpkeep

/-!
## 1894–1896 — Selenia, the Cursed Heart
-/

#guard (mbcRuling 1894).comment.contains "two Selenias, life you gain is multiplied by four"
#guard (mbcRuling 1895).comment.contains "life total will actually become 17"
#guard (mbcRuling 1896).comment.contains "still gain only 1 life since only 1 damage was dealt"

/- Rulings 1894–1896: Selenia doubles life gain (and setting life from 3 to 10
doubles the 7 life gained to 14 -> life total becomes 17!). When Selenia dies,
she creates Selenia's Curse attached to target opponent: a 1/1 lifelink creature
dealing 1 damage makes the cursed opponent lose 2 life while the attacker's
controller gains only 1 life (damage dealt is unchanged)! -/
#guard
  -- Ruling 1895: life 3 -> setLife 10 gains 7*2 = 14 -> 17!
  let gSet := addPermanent mbcMain seleniaTheCursedHeart ⟨0⟩ ⟨0⟩
  let gSet := gSet.setLife ⟨0⟩ 3 "set to 3"
  let gSet := gSet.setLife ⟨0⟩ 10 "set to 10"
  let setLifeDoubledOk := (gSet.player ⟨0⟩).life == 17
  -- Ruling 1896: Selenia dies -> Selenia's Curse attaches to Player 1 -> 1/1 lifelink deals 1 damage!
  let llCr := fromOracle ["Tiny Healer", "{W}", "Creature — Cleric", "1/1", "Lifelink"]
  let g := addPermanent mbcMain seleniaTheCursedHeart ⟨0⟩ ⟨0⟩
  let g := addPermanent g llCr ⟨0⟩ ⟨0⟩
  let g := FraCardTests2.stackTriggers (g.destroyPermanent (namedPermanent g "Selenia, the Cursed Heart"))
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g -- Selenia's Curse created attached to player 1!
  let curse := namedPermanent g "Selenia's Curse"
  let curseAttached := curse.attachedToPlayer == some ⟨1⟩
  let healer := namedPermanent g "Tiny Healer"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[healer.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- 1 combat damage dealt: player 1 loses 2 life (18), player 0 gains 1 life (21)!
  setLifeDoubledOk && curseAttached &&
    (g.player ⟨1⟩).life == 18 && (g.player ⟨0⟩).life == 21

/-!
## 1897 — Sifa Grent
-/

#guard (mbcRuling 1897).comment.contains "follow all timing rules for cards played"

/- Ruling 1897: Sifa Grent's -6 exiles top 2 of each opponent's library and lets
you play them without paying their mana costs until end of turn (following land
timing rules). -/
#guard
  let g := enterPermanent mbcMain sifaGrent ⟨0⟩
  let sifa := namedPermanent g "Sifa Grent"
  let g := g.recordPutCounters sifa.id .loyalty 2 (byPlayer := some ⟨0⟩)
  let g := addToLibraryTop (addToLibraryTop g grizzlyBears ⟨1⟩) mountain ⟨1⟩
  let g := passBoth (mustApply g ⟨0⟩ (.activate sifa.id 1))
  let exBear := (g.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let exMtn := (g.objects.find? (fun o => o.zone == .exile && o.name == "Mountain")).get!
  let g := mustApply g ⟨0⟩ (.playLand exMtn.id)
  let g := passBoth (mustApply g ⟨0⟩ (.cast exBear.id))
  onBattlefield g "Mountain" && onBattlefield g "Grizzly Bears"

/-!
## 1898 — Tresserhorn's Lord, Returned
-/

#guard (mbcRuling 1898).comment.contains "trigger for each of those creatures, including himself"

/- Ruling 1898: When Tresserhorn's Lord enters, if you pay by sacrificing 3
creatures (including Tresserhorn's Lord himself!), paying 3 life, and having
target opponent draw 3 cards, his "Whenever you sacrifice a creature, draw a
card" ability triggers for ALL 3 simultaneously sacrificed creatures including
himself (drawing 3 cards)! -/
#guard
  let g := addPermanent mbcMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana (withBlackMana (withRedMana g ⟨0⟩ 3) ⟨0⟩ 3) ⟨0⟩ 3) tresserhornsLordReturned ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Tresserhorn's Lord, Returned").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- ETB trigger targets opponent
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let h0Before := handSize g ⟨0⟩
  let h1Before := handSize g ⟨1⟩
  let g := passBoth g -- unlessPays prompt opens
  let g := mustApply g ⟨0⟩ .accept -- pays 3 life & target opponent draws 3, then chooses 3 creatures to sac!
  let lord := namedPermanent g "Tresserhorn's Lord, Returned"
  let bear := namedPermanent g "Grizzly Bears"
  let hg := namedPermanent g "Hill Giant"
  let g := mustApply g ⟨0⟩ (.choosePermanents #[lord.id, bear.id, hg.id])
  let g := Idle.settle g 30
  !onBattlefield g "Tresserhorn's Lord, Returned" &&
    (g.player ⟨0⟩).life == 17 &&
    handSize g ⟨1⟩ == h1Before + 3 &&
    handSize g ⟨0⟩ == h0Before + 3

/-!
## 1899–1905 — Tsagan, Raider Warlord (Start your engines! / Max speed, CR 702.179)
-/

#guard (mbcRuling 1899).comment.contains "Alchemy card"
#guard (mbcRuling 1900).comment.contains "state-based action as soon as you control a permanent with the ability"
#guard (mbcRuling 1901).comment.contains "losing control of permanents with start your engines! doesn't affect your speed"
#guard (mbcRuling 1902).comment.contains "tracks their speed (or lack thereof) separately"
#guard (mbcRuling 1903).comment.contains "their speed is considered 0"
#guard (mbcRuling 1904).comment.contains "if their speed is 4"
#guard (mbcRuling 1905).comment.contains "As long as you have max speed, this object has"

/- Rulings 1899–1905: Start your engines! sets speed to 1 as a state-based
action (not a trigger) only for its controller; losing Tsagan keeps your speed;
when an opponent loses life during your turn, the inherent trigger increases
your speed by 1 (once per turn); at speed 4 (max speed), Tsagan has deathtouch
and other creatures you control have first strike! -/
#guard
  let startsNoSpeed := (mbcMain.player ⟨0⟩).speed == none && (mbcMain.player ⟨1⟩).speed == none
  let g := addPermanent mbcMain tsaganRaiderWarlord ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.checkSBA
  let sbaSet1 := (g.player ⟨0⟩).speed == some 1 && (g.player ⟨1⟩).speed == none &&
    !g.hasDeathtouch (namedPermanent g "Tsagan, Raider Warlord") &&
    !g.hasFirstStrike (namedPermanent g "Grizzly Bears")
  -- Opponent loses life during player 0's turn -> inherent trigger increases speed to 2 (only once this turn!)
  let g := Idle.settle (g.loseLife ⟨1⟩ 1) 10
  let speed2 := (g.player ⟨0⟩).speed == some 2
  let g := Idle.settle (g.loseLife ⟨1⟩ 1) 10
  let stillSpeed2SameTurn := (g.player ⟨0⟩).speed == some 2
  -- Reach speed 4 (max speed): Tsagan has deathtouch and Grizzly Bears has first strike!
  let g4 := g.record (GameEvent.speedSet g.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedGrants := g4.hasDeathtouch (namedPermanent g4 "Tsagan, Raider Warlord") &&
    g4.hasFirstStrike (namedPermanent g4 "Grizzly Bears")
  -- Ruling 1901: removing Tsagan doesn't change player 0's speed!
  let gGone := (g4.moveToOwnerGraveyard (namedPermanent g4 "Tsagan, Raider Warlord") "removed").checkSBA
  let speedKept := (gGone.player ⟨0⟩).speed == some 4
  startsNoSpeed && sbaSet1 && speed2 && stillSpeed2SameTurn && maxSpeedGrants && speedKept

/-!
## 1906–1908 — Uugguu, the Omniplasm
-/

#guard (mbcRuling 1906).comment.contains "copy exactly what was printed on the original creature"
#guard (mbcRuling 1907).comment.contains "whatever that permanent copied"
#guard (mbcRuling 1908).comment.contains "Any \"When this creature enters\" abilities"

/- Rulings 1906–1908: When another nontoken Ooze dies, Uugguu creates two
nonlegendary 2/2 token copies of it, triggering their ETB abilities! -/
#guard
  let legOoze := fromOracle ["Slime King", "{3}{G}", "Legendary Creature — Ooze", "5/5",
    "When Slime King enters, you gain 2 life."]
  let g := addPermanent mbcMain uugguuTheOmniplasm ⟨0⟩ ⟨0⟩
  let g := addPermanent g legOoze ⟨0⟩ ⟨0⟩
  let lifeBefore := (g.player ⟨0⟩).life
  let g := Idle.settle (g.destroyPermanent (namedPermanent g "Slime King")) 30
  let copies := (g.permanentsOf ⟨0⟩).filter (fun o => o.name == "Slime King" && o.printed.isToken)
  copies.size == 2 &&
    copies.all (fun c => g.power c == 2 && g.toughness c == 2 && !g.treatedAsLegendary c) &&
    (g.player ⟨0⟩).life == lifeBefore + 4

/-!
## 1909–1911 — Venser, Visionary Traveler
-/

#guard (mbcRuling 1909).comment.contains "cast from zones other than your hand"
#guard (mbcRuling 1910).comment.contains "even if Venser is no longer on the battlefield"
#guard (mbcRuling 1911).comment.contains "abilities won't trigger that turn"

/- Rulings 1909–1911: Venser's +1 exiles a creature and returns it at end step
(even if Venser leaves the battlefield!); returning without being cast from hand
gets two +1/+1 counters if Venser is still around, and an end-step trigger on
the returned permanent won't trigger that same end step! -/
#guard
  let endStepBear := fromOracle ["Dusk Bear", "{1}{G}", "Creature — Bear", "2/2",
    "At the beginning of your end step, you gain 5 life."]
  let g := enterPermanent mbcMain venserVisionaryTraveler ⟨0⟩
  let g := addPermanent g endStepBear ⟨0⟩ ⟨0⟩
  let venser := namedPermanent g "Venser, Visionary Traveler"
  let bear := namedPermanent g "Dusk Bear"
  let g := mustApply g ⟨0⟩ (.activate venser.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent bear.id))
  let g := passBoth g -- Dusk Bear exiled until next end step
  -- Leave Venser on battlefield -> Dusk Bear returns with +2/+2 counters, and Dusk Bear's own end-step trigger does NOT fire!
  let gWithVenser := Idle.settle (skipTo g .end 20) 20
  let returnedWithCounters := onBattlefield gWithVenser "Dusk Bear" &&
    (namedPermanent gWithVenser "Dusk Bear").status.plusOnePlusOne == 2 &&
    (gWithVenser.player ⟨0⟩).life == 20
  -- Ruling 1910: even if Venser leaves before end step, Dusk Bear still returns!
  let gNoVenser := g.moveToOwnerGraveyard (namedPermanent g "Venser, Visionary Traveler") "removed"
  let gNoVenser := Idle.settle (skipTo gNoVenser .end 20) 20
  let returnedWithoutVenser := onBattlefield gNoVenser "Dusk Bear"
  returnedWithCounters && returnedWithoutVenser

/-!
## 1912 — Whtz, the Bibliophile
-/

#guard (mbcRuling 1912).comment.contains "don't have a maximum deck size"

/- Ruling 1912: Whtz's activated ability draws a card and gains 1 life (costing
{3} normally when starting deck < 200 cards). -/
#guard
  let g := addPermanent mbcMain whtzTheBibliophile ⟨0⟩ ⟨0⟩
  let g := withBlueMana g ⟨0⟩ 3
  let hBefore := handSize g ⟨0⟩
  let whtz := namedPermanent g "Whtz, the Bibliophile"
  let g := passBoth (mustApply (mustApply g ⟨0⟩ (.activate whtz.id 0)) ⟨0⟩ .pay)
  handSize g ⟨0⟩ == hBefore + 1 && (g.player ⟨0⟩).life == 21

/-!
## 1913–1915 — The Everforger
-/

#guard (mbcRuling 1913).comment.contains "resolve before the spell that caused it to trigger"
#guard (mbcRuling 1914).comment.contains "can't choose to pay any additional costs for a copied spell"
#guard (mbcRuling 1915).comment.contains "token isn't \"created\""

/- Rulings 1913–1915: The Everforger's trigger copies an Equipment spell before
the original resolves (even if the original is countered), and the copy resolves
as a token! -/
#guard
  let g := addPermanent mbcMain theEverforger ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana g ⟨0⟩ 2) swiftfootBoots ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Swiftfoot Boots").id)
  let g := mustApply g ⟨0⟩ .pay
  let origId := (g.stack.find? (fun e => (g.object! e.objectId).name == "Swiftfoot Boots")).get!.objectId
  let g := passBoth g -- Everforger trigger resolves -> accept copy
  let g := mustApply g ⟨0⟩ .accept
  let g := g.counterStackSpell origId -- counter original; copy still resolves as a token!
  let g := Idle.settle g 20
  let boots := (g.permanentsOf ⟨0⟩).filter (·.name == "Swiftfoot Boots")
  boots.size == 1 && boots[0]!.printed.isToken

/-!
## 1916 — Valko Indorian
-/

#guard (mbcRuling 1916).comment.contains "Phyrexian creature type"

/- Ruling 1916: Valko grants menace and lifelink to Phyrexian creatures you
control (and not non-Phyrexians). -/
#guard
  let phyr := fromOracle ["Phyrexian Knight", "{1}{B}", "Creature — Phyrexian Knight", "2/2"]
  let g := addPermanent mbcMain valkoIndorian ⟨0⟩ ⟨0⟩
  let g := addPermanent g phyr ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let pk := namedPermanent g "Phyrexian Knight"
  let bear := namedPermanent g "Grizzly Bears"
  g.hasMenace pk && g.hasLifelink pk && !g.hasMenace bear && !g.hasLifelink bear

/-!
## 1917 — Dust to Dust
-/

#guard (mbcRuling 1917).comment.contains "other target is still affected"

/- Ruling 1917: Dust to Dust exiles two target artifacts; if one becomes illegal
before resolution, the other target is still exiled! -/
#guard
  let g := addPermanent mbcMain mindStone ⟨1⟩ ⟨1⟩
  let g := addPermanent g thoughtVessel ⟨1⟩ ⟨1⟩
  let g := addToHand (withWhiteMana g ⟨0⟩ 3) dustToDust ⟨0⟩
  let ms := namedPermanent g "Mind Stone"
  let tv := namedPermanent g "Thought Vessel"
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Dust to Dust").id)
  let g := mustApply g ⟨0⟩ (.targets #[.permanent ms.id, .permanent tv.id])
  let g := mustApply g ⟨0⟩ .pay
  -- Remove Mind Stone before resolution; Thought Vessel is still exiled!
  let g := g.moveToOwnerGraveyard (namedPermanent g "Mind Stone") "removed"
  let g := passBoth g
  !onBattlefield g "Thought Vessel" && inExile g "Thought Vessel"

/-!
## 1918–1922 — Chaos Warp
-/

#guard (mbcRuling 1918).comment.contains "owner of a token"
#guard (mbcRuling 1919).comment.contains "won't resolve and none of its effects will occur"
#guard (mbcRuling 1920).comment.contains "artifact, creature, enchantment, land, or planeswalker"
#guard (mbcRuling 1921).comment.contains "Aura with nothing to enchant"
#guard (mbcRuling 1922).comment.contains "remains on top of that library"

/- Rulings 1918–1922: Chaos Warp shuffles target permanent into owner's library
and reveals top card: permanent card enters battlefield, nonpermanent card
(`Lightning Bolt`) stays on top of library, illegal target prevents shuffle and
reveal, and shuffling a token still reveals the top card! -/
#guard
  -- 1. Illegal target: library untouched (Ruling 1919)
  let gIll := addPermanent mbcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gIll := addToHand (withRedMana gIll ⟨0⟩ 3) chaosWarp ⟨0⟩
  let gIll := mustApply gIll ⟨0⟩ (.cast (handCardNamed gIll ⟨0⟩ "Chaos Warp").id)
  let gIll := mustApply gIll ⟨0⟩ (.target (.permanent (namedPermanent gIll "Grizzly Bears").id))
  let gIll := mustApply gIll ⟨0⟩ .pay
  let libBefore := (gIll.player ⟨1⟩).library
  let gIll := gIll.moveToOwnerGraveyard (namedPermanent gIll "Grizzly Bears") "removed"
  let gIll := passBoth gIll
  let illOk := (gIll.player ⟨1⟩).library == libBefore
  -- 2. Nonpermanent (only Lightning Bolt in library): stays on top (Ruling 1922)
  let gNonPerm := addPermanent mbcMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gNonPerm := { gNonPerm with players := gNonPerm.players.set! 1 { gNonPerm.player ⟨1⟩ with library := #[] } }
  let gNonPerm := addToLibraryTop gNonPerm lightningBolt ⟨1⟩
  -- Target a token (ceases to exist in library, leaving ONLY Lightning Bolt on top!) (Rulings 1918 & 1922)
  let (gNonPerm, tok) := gNonPerm.createOneToken ⟨1⟩ foodToken
  let gNonPerm := addToHand (withRedMana gNonPerm ⟨0⟩ 3) chaosWarp ⟨0⟩
  let gNonPerm := mustApply gNonPerm ⟨0⟩ (.cast (handCardNamed gNonPerm ⟨0⟩ "Chaos Warp").id)
  let gNonPerm := mustApply gNonPerm ⟨0⟩ (.target (.permanent tok.id))
  let gNonPerm := passBoth (mustApply gNonPerm ⟨0⟩ .pay)
  let nonPermStaysOnTop := (gNonPerm.player ⟨1⟩).library.back?.any (fun id => (gNonPerm.object! id).name == "Lightning Bolt")
  -- 3. Permanent card (only Hill Giant in library): put onto battlefield! (Ruling 1920)
  let gPerm := { mbcMain with players := mbcMain.players.set! 1 { mbcMain.player ⟨1⟩ with library := #[] } }
  let gPerm := addToLibraryTop gPerm hillGiant ⟨1⟩
  let (gPerm, tok2) := gPerm.createOneToken ⟨1⟩ foodToken
  let gPerm := addToHand (withRedMana gPerm ⟨0⟩ 3) chaosWarp ⟨0⟩
  let gPerm := mustApply gPerm ⟨0⟩ (.cast (handCardNamed gPerm ⟨0⟩ "Chaos Warp").id)
  let gPerm := mustApply gPerm ⟨0⟩ (.target (.permanent tok2.id))
  let gPerm := passBoth (mustApply gPerm ⟨0⟩ .pay)
  let permEntered := onBattlefield gPerm "Hill Giant"
  illOk && nonPermStaysOnTop && permEntered

/-!
## 1923 — Jeweled Amulet
-/

#guard (mbcRuling 1923).comment.contains "second ability will produce no mana"

/- Ruling 1923: Jeweled Amulet's first ability puts a charge counter and notes
the type of mana spent (e.g. `{R}`); its second ability taps, removes a charge
counter, and adds `{R}`. If a charge counter is placed on Jeweled Amulet without
ever activating its first ability, its second ability can still be activated
(removing the charge counter and tapping) and produces 0 mana! -/
#guard
  -- Normal cycle: pay {R} -> notes {R} -> second ability adds {R}
  let g := addPermanent mbcMain jeweledAmulet ⟨0⟩ ⟨0⟩
  let am := namedPermanent g "Jeweled Amulet"
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate am.id 0)
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  let notedRed := (namedPermanent g "Jeweled Amulet").status.charge == 1 &&
    (namedPermanent g "Jeweled Amulet").status.notedManaType == some (.colored .red)
  let g := g.untapPermanent (namedPermanent g "Jeweled Amulet")
  let g := mustApply g ⟨0⟩ (.tapForMana am.id (.colored .red))
  let addedRed := (namedPermanent g "Jeweled Amulet").status.charge == 0 &&
    (g.player ⟨0⟩).manaPool.get (.colored .red) == 1
  -- Ruling 1923: external charge counter with NO noted mana type -> activates cleanly, adds 0 mana!
  let g0 := addPermanent mbcMain jeweledAmulet ⟨0⟩ ⟨0⟩
  let am0 := namedPermanent g0 "Jeweled Amulet"
  let g0 := g0.recordPutCounters am0.id .charge 1 (byPlayer := some ⟨0⟩)
  let g0 := mustApply g0 ⟨0⟩ (.activateManaAbility am0.id 0 #[] #[])
  let zeroManaOk := (namedPermanent g0 "Jeweled Amulet").status.charge == 0 &&
    (namedPermanent g0 "Jeweled Amulet").status.tapped &&
    (g0.player ⟨0⟩).manaPool.total == 0
  notedRed && addedRed && zeroManaOk

end Mtg.Engine.MbcRulingTests.Part4
