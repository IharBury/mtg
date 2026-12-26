import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-! ## Consolidated from `MbcOracleTests.lean` -/

section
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

#guard uniqueOracleRulingCount == 15115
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

#guard (mbcRuling 1817).comment.contains "permanent" || (mbcRuling 1817).comment.contains "permanents being copied is a token"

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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (1778, "Phyrexian creature type"),
  (1779, "0/0 creature and the Equipment becomes attached to it before state-based actions"),
  (1780, "two instances of living weapon"),
  (1781, "two Phyrexian Germs to be created"),
  (1782, "Phyrexian creature type was introduced in 2021"),
  (1783, "resolves before the spell that caused it to trigger"),
  (1784, "Akroma, Angel of Wrath"),
  (1785, "designated as your deck's commander"),
  (1787, "Scryb Sprites"),
  (1788, "Targets are chosen for that spell before you choose another player"),
  (1789, "Only the generic mana portion"),
  (1790, "mana of any type may be spent to cast"),
  (1791, "Clue artifact tokens"),
  (1792, "noncreature permanent onto the battlefield attacking"),
  (1793, "Merfolk tokens are created even if the spell isn't countered"),
  (1794, "resolves before the spell that causes it to trigger"),
  (1795, "from the three you just drew or ones that were already in your hand"),
  (1796, "still resolve even if the creature it refers to is no longer face down"),
  (1797, "player who activated the ability"),
  (1798, "2/2 face-down creature card with no name"),
  (1799, "special action"),
  (1800, "morph cost or disguise cost"),
  (1801, "after it loses its abilities"),
  (1802, "doesn't cause any enters abilities to trigger"),
  (1803, "can't have the same name as any other creature"),
  (1804, "otherwise the same permanent"),
  (1805, "face-down permanent leaves the battlefield"),
  (1806, "easily differentiated from each other"),
  (1807, "instant or sorcery card on the battlefield face up"),
  (1808, "expands the color identity"),
  (1809, "Giant Growth"),
  (1810, "resolves before the spell that caused it to trigger"),
  (1811, "prowess ability of the Otter token"),
  (1812, "Istvan can't attack for any reason"),
  (1813, "three or fewer cards in their library"),
  (1814, "while Kuroki's ability is resolving"),
  (1815, "only put counters on Kuroki if the opponent declines"),
  (1816, "copy exactly what was printed on the original permanent"),
  (1818, "copying something else"),
  (1819, "Any enters abilities of the copied permanent will trigger"),
  (1820, "doesn't matter what happens to Miss Highwater after that"),
  (1821, "not on whether Olinda is on the battlefield"),
  (1822, "creature's controller's upkeep"),
  (1823, "moved to another creature"),
  (1824, "duration of the effect applying the granted ability ends"),
  (1825, "more than one odor counter on it"),
  (1826, "trigger only once, even though you also lose exactly 1 life"),
  (1827, "second ability isn't a mana ability"),
  (1828, "Lord of the Pit"),
  (1829, "Baneslayer Angel"),
  (1830, "must attack a player other than the controller"),
  (1831, "only when an effect instructs you to flip one or more coins"),
  (1832, "alternative cost of {0}"),
  (1833, "follow all timing rules and pay all costs"),
  (1834, "Triggered abilities use the word"),
  (1835, "also unaffected by Jabs's"),
  (1836, "causes the ability to trigger an additional time"),
  (1837, "linked abilities"),
  (1838, "mana value of the artifact as it last existed on the battlefield"),
  (1839, "follow all timing rules and pay all costs"),
  (1840, "exactly 2 damage to multiple permanents"),
  (1841, "doesn't target the player the Aura will enchant"),
  (1842, "land creature including {T} in its cost"),
  (1843, "triggered mana ability"),
  (1844, "Endless One"),
  (1845, "additional costs that include {X}"),
  (1846, "not the mana symbol {X}"),
  (1847, "Activated abilities contain a colon"),
  (1848, "doesn't change the amount of mana you have to pay"),
  (1849, "order in which you choose to put the triggered abilities on the stack"),
  (1850, "won't affect the number of targets"),
  (1851, "division of that damage is declared during the casting"),
  (1852, "X is 0 for the purpose of determining the mana value of a permanent"),
  (1853, "Giant Badger"),
  (1854, "X is 0 for the purpose of determining its mana value"),
  (1855, "gets +X/+Y"),
  (1856, "between zero and six Foods"),
  (1857, "Black Lotus"),
  (1858, "normal rules for a commander"),
  (1859, "unless you control a legendary creature or a legendary planeswalker"),
  (1860, "carries no additional rules"),
  (1861, "combined mana cost of its two halves"),
  (1862, "Galvanic Giant"),
  (1863, "game starts with no monarch"),
  (1864, "original characteristics of the token"),
  (1865, "token enters as whatever that creature token copied"),
  (1866, "enters-the-battlefield abilities of the copied token"),
  (1867, "choose whether to make a copy as the demonstrate ability resolves"),
  (1868, "that copy goes on top of the stack"),
  (1869, "opponent will know the targets of your original spell and your copy"),
  (1870, "opponent's copy will resolve first, then your copy will resolve"),
  (1871, "choose not to copy it, no opponent will get to copy it"),
  (1872, "X is 0 for the purpose of determining its mana value"),
  (1873, "Feroz's Ban"),
  (1874, "calculated only once, as Homer's ability resolves"),
  (1875, "each landfall ability of the permanents you control will trigger"),
  (1876, "exiled face up by default"),
  (1877, "keeps their number secret until all players simultaneously reveal"),
  (1878, "while Itazura's ability is resolving"),
  (1879, "must choose 0 as the value of X"),
  (1880, "can't choose to cast it for any alternative costs"),
  (1881, "\"Saddled\" isn't an ability"),
  (1882, "can attack or block as normal even if they aren't saddled"),
  (1883, "copy won't be saddled"),
  (1884, "even if that permanent is already saddled"),
  (1885, "still draw a card and create a Food token"),
  (1886, "multiple evasion abilities, such as shadow and flying"),
  (1887, "follow all timing rules and pay all costs"),
  (1888, "only while the granted ability is resolving"),
  (1889, "ceases to exist the next time state-based actions are performed"),
  (1890, "until the end of combat step ends"),
  (1891, "both a Cat and a Zombie counts only once"),
  (1892, "check to see if the tide is high"),
  (1893, "Rikala's last ability is a mana ability"),
  (1894, "two Selenias, life you gain is multiplied by four"),
  (1895, "life total will actually become 17"),
  (1896, "still gain only 1 life since only 1 damage was dealt"),
  (1897, "follow all timing rules for cards played"),
  (1898, "trigger for each of those creatures, including himself"),
  (1899, "Alchemy card"),
  (1900, "state-based action as soon as you control a permanent with the ability"),
  (1901, "losing control of permanents with start your engines! doesn't affect your speed"),
  (1902, "tracks their speed (or lack thereof) separately"),
  (1903, "their speed is considered 0"),
  (1904, "if their speed is 4"),
  (1905, "As long as you have max speed, this object has"),
  (1906, "copy exactly what was printed on the original creature"),
  (1907, "whatever that permanent copied"),
  (1908, "Any \"When this creature enters\" abilities"),
  (1909, "cast from zones other than your hand"),
  (1910, "even if Venser is no longer on the battlefield"),
  (1911, "abilities won't trigger that turn"),
  (1912, "don't have a maximum deck size"),
  (1913, "resolve before the spell that caused it to trigger"),
  (1914, "can't choose to pay any additional costs for a copied spell"),
  (1915, "token isn't \"created\""),
  (1916, "Phyrexian creature type"),
  (1917, "other target is still affected"),
  (1918, "owner of a token"),
  (1919, "won't resolve and none of its effects will occur"),
  (1920, "artifact, creature, enchantment, land, or planeswalker"),
  (1921, "Aura with nothing to enchant"),
  (1922, "remains on top of that library"),
  (1923, "second ability will produce no mana")
] == none

end Mtg.Engine.MbcRulingTests.Part4
end

/-! ## Consolidated from `TdcOracleTests.lean` -/

section
/-! ## Consolidated from `TdcOracleTests.lean` -/

/-!
# Tarkir: Dragonstorm Commander (TDC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Tarkir: Dragonstorm Commander* (TDC)
is recorded in `uniqueOracleRulings`. Full TDC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TDC rulings and mechanics live in
`Mtg.Engine.TdcOracleTests2`, `Mtg.Engine.TdcOracleTests3`,
`Mtg.Engine.TdcOracleTests4`, and `Mtg.Engine.Tests.TarkirDragonstormCommander`.
-/

namespace Mtg.Engine.TdcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueTdcOracleRulingCount == 675
#guard uniqueTdcOracleRulings.all (fun r => (tdcRuling r.id).id == r.id)
#guard uniqueTdcOracleRulings.all (fun r => r.sets.any (· == "tdc"))
#guard (uniqueTdcOracleRulings.filter (fun r => r.id ≥ 6358)).size == 297

end Mtg.Engine.TdcRulingTests.Part1

/-! ## Consolidated from `TdcOracleTests2.lean` -/

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for TDC's face/backup commanders
and signature cycles:
- `Felothar the Steadfast` (`6440`): toughness-based combat damage without
  changing power, attacking despite defender, and toughness-draw / power-discard
  sacrifice activation.
- `Betor, Ancestor's Voice` (`145`): end-step life-gained `+1/+1` counters and
  life-lost graveyard reanimation (with `{X}` = 0 in graveyard).
- `Shiko and Narset, Unified` (`413`, `646`, `1402`, `6216`, `6557–6559`):
  Flurry mandatory spell copy on targeting second spells (including Auras),
  resolving before the original without being cast, and draw fallback on
  non-targeting second spells.
- `Elsha, Threefold Master`: prowess pump into Monk token creation on combat
  damage.
- `Teval, the Balanced Scale` (`6600`): attack mill + tapped land return, and
  once-per-batch graveyard-leave Zombie Druid creation.
- `Kotis, Sibsig Champion`: once-per-turn graveyard creature casting with
  exile-3 additional cost and graveyard-entry `+1/+1` counters.
- `Zurgo Stormrender` (`6203`, `6205`, `6654`): Mobilize 1 attacking token
  draw vs. non-attacking life loss, plus simultaneous LTB look-back trigger.
- `Neriv, Crackling Vanguard` (`6516`, `6517`): differently named token count
  on attack exile.
- `Will of the Jeskai` (`1404`, `1406`, `6643`, `6644`): commander-gated dual
  mode choice (including stolen commander) and empty-hand wheel legality.
- `Frontier Siege` (`6442–6446`): `Khans` main-phase mana vs. `Dragons`
  flying-ETB optional fight anchor gating.
-/

namespace Mtg.Engine.TdcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdc2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc2 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc2 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc2 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc2 (applyIdle g) pred n

private def resolveUntilTdc2 (g : Game) (pred : Game → Bool) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || pred g then g
    else resolveUntilTdc2 (applyIdle g) pred n

/-! ## `Felothar the Steadfast` (`6440`) -/

#guard
  -- 6440: Felothar (0/5) + Wall of Roots (0/5 Defender) keep power 0, can both attack
  -- despite defender, and assign combat damage equal to toughness (5 + 5 = 10)!
  -- Also sacrificing Wall of Roots to Felothar draws 5 (toughness) and discards 0 (power).
  let g0 := readyBfTdc2 (addPermanent (addPermanent tdcMain2 felotharTheSteadfast ⟨0⟩ ⟨0⟩) wallOfRoots ⟨0⟩ ⟨0⟩)
  let fel0 := namedPermanent g0 "Felothar the Steadfast"
  let wall0 := namedPermanent g0 "Wall of Roots"
  let powerUnchanged := g0.power fel0 == 0 && g0.toughness fel0 == 5 && g0.power wall0 == 0 && g0.toughness wall0 == 5
  let gAtk := skipToPending g0 .declareAttackers 40
  let fel := namedPermanent gAtk "Felothar the Steadfast"
  let wall := namedPermanent gAtk "Wall of Roots"
  let gAfterAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[fel.id, wall.id])
  let gPost := skipTo gAfterAtk .postcombatMain 60
  let dealtTen := (gPost.player ⟨1⟩).life == 10
  -- Untap Felothar and activate {3}, {T}, Sacrifice Wall of Roots -> draw 5, discard 0
  let gUntap := everyColorTdc2 ({ gPost with objects := gPost.objects.map fun o =>
    if o.printed.name == "Felothar the Steadfast" then { o with status := { o.status with tapped := false } } else o }) ⟨0⟩ 4
  let gUntap := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gUntap plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let felPost := namedPermanent gUntap "Felothar the Steadfast"
  let wallPost := namedPermanent gUntap "Wall of Roots"
  let gAct0 := mustApply gUntap ⟨0⟩ (.activate felPost.id 0)
  let gAct1 := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct2 :=
    match gAct1.pending with
    | .resolutionChoice _ _ => mustApply gAct1 ⟨0⟩ (.choosePermanents #[wallPost.id])
    | _ => gAct1
  let gActDone := Idle.settle gAct2 60
  powerUnchanged && dealtTen && !onBattlefield gActDone "Wall of Roots" &&
    (gActDone.player ⟨0⟩).hand.size == 5

/-! ## `Betor, Ancestor's Voice` (`145`) -/

#guard
  -- 145: Betor end-step trigger puts +1/+1 counters equal to life gained (3) on Grizzly Bears
  -- and returns a graveyard {X}{G} creature card (MV = 1 <= 1 life lost) to the battlefield,
  -- while rejecting a 4-MV creature card (Hill Giant).
  let hydraCard := fromOracle [
    "Test X Creature",
    "{X}{G}",
    "Creature — Hydra",
    "1/1"
  ]
  let g0 := readyBfTdc2 (addPermanent (addPermanent tdcMain2 betorAncestorsVoice ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard (addToGraveyard g0 hydraCard ⟨0⟩) hillGiant ⟨0⟩
  -- Gain 3 life via Betor's lifelink in combat, and lose 2 life via Shock targeting self!
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending g0 .declareAttackers 40
  let betor := namedPermanent gAtk "Betor, Ancestor's Voice"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[betor.id])) .postcombatMain 60
  let gEnd := skipUntilPendingTdc2 gPost (fun | .chooseTargets .. => true | _ => false) 60
  let bears := namedPermanent gEnd "Grizzly Bears"
  let hydraGy := graveyardCard gEnd ⟨0⟩ "Test X Creature"
  let giantGy := graveyardCard gEnd ⟨0⟩ "Hill Giant"
  -- Slot 0: Grizzly Bears; Slot 1: Hill Giant (MV 4 > 2) rejected, Test X Creature (MV 1 <= 2) accepted!
  let gSlot1 := mustApply gEnd ⟨0⟩ (.target (.permanent bears.id))
  let giantRejected := isErrTdc2 (gSlot1.apply ⟨0⟩ (.target (.card giantGy.id)))
  let gDone := Idle.settle (mustApply gSlot1 ⟨0⟩ (.target (.card hydraGy.id))) 60
  giantRejected &&
    (namedPermanent gDone "Grizzly Bears").status.counters.count .plusOnePlusOne == 3 &&
    onBattlefield gDone "Test X Creature"

/-! ## `Shiko and Narset, Unified` (`413`, `646`, `1402`, `6216`, `6557–6559`) -/

#guard
  -- 6557, 6558, 413: Shiko and Narset, Unified:
  -- 1st spell: Grizzly Bears; 2nd spell: Lightning Bolt targeting P1.
  -- Flurry triggers, copies Lightning Bolt (mandatory, no draw), copy resolves before original
  -- -> P1 takes 3 + 3 = 6 damage (20 -> 14) and P0 draws 0 cards!
  let g0 := everyColorTdc2 (addPermanent tdcMain2 shikoAndNarsetUnified ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToHand (addToHand g0 grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) plains ⟨0⟩
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let bolt := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let gCast2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Flurry trigger is on stack above Lightning Bolt!
  let gRet := skipUntilPendingTdc2 gCast2 (fun | .resolutionChoice _ (.retargetStackObjects ..) => true | _ => false) 30
  let gKept := mustApply gRet ⟨0⟩ .decline
  let gAfterCopy := passBoth gKept
  let copyResolvedFirst := (gAfterCopy.player ⟨1⟩).life == 17 && !gAfterCopy.stack.isEmpty
  let gDone := Idle.settle gAfterCopy 40
  let bothResolved := (gDone.player ⟨1⟩).life == 14 && (gDone.player ⟨0⟩).hand.isEmpty
  -- Non-targeting 2nd spell (two Grizzly Bears): draws a card instead!
  let gB0 := everyColorTdc2 (addPermanent tdcMain2 shikoAndNarsetUnified ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let gB0 := addToLibraryTop (addToHand (addToHand gB0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) plains ⟨0⟩
  let b1 := handCardNamed gB0 ⟨0⟩ "Grizzly Bears"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 40
  let b2 := handCardNamed gB1 ⟨0⟩ "Hill Giant"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast b2.id)) ⟨0⟩ .pay) 40
  copyResolvedFirst && bothResolved && (gB2.player ⟨0⟩).hand.size == 1

/-! ## `Elsha, Threefold Master` -/

#guard
  -- Elsha (1/1 Trample Prowess): cast Shock (noncreature -> Prowess makes Elsha 2/2),
  -- deal 2 combat damage to P1 -> creates two 1/1 white Monk tokens with prowess!
  let g0 := withRedMana (addToHand (readyBfTdc2 (addPermanent tdcMain2 elshaThreefoldMaster ⟨0⟩ ⟨0⟩)) shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let elshaPumped := g1.power (namedPermanent g1 "Elsha, Threefold Master") == 2
  let gAtk := skipToPending g1 .declareAttackers 40
  let elsha := namedPermanent gAtk "Elsha, Threefold Master"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[elsha.id])) .postcombatMain 60
  let monks := (gPost.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .monk
  elshaPumped && monks.size == 2 && monks.all (fun m => gPost.hasSimpleKeyword m .prowess)

/-! ## `Teval, the Balanced Scale` (`6600`) -/

#guard
  -- 6600: Exiling TWO land cards from graveyard simultaneously (via Steward of the Harvest)
  -- triggers Teval's last ability ONLY ONCE -> creates exactly 1 Zombie Druid token!
  let g0 := everyColorTdc2 (addPermanent (addToHand tdcMain2 stewardOfTheHarvest ⟨0⟩) tevalTheBalancedScale ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToGraveyard (addToGraveyard g0 mountain ⟨0⟩) forest ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Steward of the Harvest"
  let gCast0 := mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc2 gCast0 (fun | .chooseTargets .. => true | _ => false) 40
  let mtn := graveyardCard gTgt ⟨0⟩ "Mountain"
  let fst := graveyardCard gTgt ⟨0⟩ "Forest"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.targets #[.card mtn.id, .card fst.id])) 60
  let zombies := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .zombie
  zombies.size == 1 && zombies.all (fun z => gDone.power z == 2 && gDone.toughness z == 2)

/-! ## `Kotis, Sibsig Champion` -/

#guard
  -- Kotis, Sibsig Champion: cast Grizzly Bears from graveyard by exiling 3 other graveyard cards
  -- -> Grizzly Bears enters from graveyard -> Kotis gets two +1/+1 counters (becomes 5/5)!
  let g0 := everyColorTdc2 (addPermanent tdcMain2 kotisSibsigChampion ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gb := graveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let p1 := graveyardCard g0 ⟨0⟩ "Plains"
  let p2 := graveyardCard g0 ⟨0⟩ "Island"
  let p3 := graveyardCard g0 ⟨0⟩ "Swamp"
  let gProp0 := mustApply g0 ⟨0⟩ (.cast gb.id)
  let gProp1 := if gProp0.pending == .activateManaAbilities ⟨0⟩ then mustApply gProp0 ⟨0⟩ .pay else gProp0
  let gProp2 :=
    match gProp1.pending with
    | .resolutionChoice _ _ => mustApply gProp1 ⟨0⟩ (.choosePermanents #[p1.id, p2.id, p3.id])
    | _ => gProp1
  let gDone := Idle.settle gProp2 60
  onBattlefield gDone "Grizzly Bears" &&
    (namedPermanent gDone "Kotis, Sibsig Champion").status.counters.count .plusOnePlusOne == 2 &&
    gDone.power (namedPermanent gDone "Kotis, Sibsig Champion") == 5

/-! ## `Zurgo Stormrender` (`6203`, `6205`, `6654`) -/

#guard
  -- 6203, 6654: Zurgo Stormrender:
  -- 1) Attacking Mobilize 1 Warrior token killed in combat -> P0 draws a card!
  -- 2) Simultaneous destruction of Zurgo + a non-attacking creature token -> P1 loses 1 life!
  let g0 := withRedMana (addToHand (readyBfTdc2 (addPermanent tdcMain2 zurgoStormrender ⟨0⟩ ⟨0⟩)) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let zurgo := namedPermanent gAtk "Zurgo Stormrender"
  let gAfterMob := resolveUntilTdc2 (mustApply gAtk ⟨0⟩ (.declareAttackers #[zurgo.id]))
    (fun g => g.pending == .none && g.priority == ⟨0⟩ && g.stack.isEmpty && (g.permanentsOf ⟨0⟩).any (·.printed.isToken)) 40
  let tok := ((gAfterMob.permanentsOf ⟨0⟩).find? (·.printed.isToken)).getD zurgo
  let bolt := handCardNamed gAfterMob ⟨0⟩ "Lightning Bolt"
  let gKillAtk := Idle.settle (mustApply (mustApply (mustApply gAfterMob ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent tok.id))) ⟨0⟩ .pay) 40
  let drewOnAttackingToken := (gKillAtk.player ⟨0⟩).hand.size == 1
  -- Simultaneous destruction (6654): Zurgo + non-attacking creature token destroyed by Necromantic Selection!
  let gS0 := withBlackMana (addToHand (addPermanent tdcMain2 zurgoStormrender ⟨0⟩ ⟨0⟩) necromanticSelection ⟨0⟩) ⟨0⟩ 8
  let tokCard := fromOracle ["Warrior Token", "Creature — Warrior", "1/1", "Token"]
  let (gS1, _) := gS0.createOneToken ⟨0⟩ tokCard
  let ns := handCardNamed gS1 ⟨0⟩ "Necromantic Selection"
  let gS4 := Idle.settle (mustApply (mustApply gS1 ⟨0⟩ (.cast ns.id)) ⟨0⟩ .pay) 60
  drewOnAttackingToken && (gS4.player ⟨1⟩).life == 19

/-! ## `Neriv, Crackling Vanguard` (`6516`, `6517`) -/

#guard
  -- 6516, 6517: Two "Goblin Token"s + one "Elf Token" = 2 differently named tokens -> exiles 2 cards!
  let g0 := readyBfTdc2 (addPermanent tdcMain2 nerivCracklingVanguard ⟨0⟩ ⟨0⟩)
  let gobCard := fromOracle ["Goblin Token", "Creature — Goblin", "1/1", "Token"]
  let elfCard := fromOracle ["Elf Token", "Creature — Elf", "1/1", "Token"]
  let (g0, _) := g0.createOneToken ⟨0⟩ gobCard
  let (g0, _) := g0.createOneToken ⟨0⟩ gobCard
  let (g0, _) := g0.createOneToken ⟨0⟩ elfCard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let neriv := namedPermanent gAtk "Neriv, Crackling Vanguard"
  let gAfter := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[neriv.id])) .postcombatMain 60
  let exiledCnt := (gAfter.objects.filter fun o => o.zone == .exile).size
  exiledCnt == 2

/-! ## `Will of the Jeskai` (`1404`, `1406`, `6643`, `6644`) -/

#guard
  -- 6644, 1404: Will of the Jeskai:
  -- 1) Without commander: choosing both modes is rejected; mode 0 with an EMPTY hand still
  --    lets P0 discard their 0-card hand and draw 5 cards!
  -- 2) Controlling an opponent's commander (1404): choosing BOTH modes #[0, 1] succeeds,
  --    drawing 5 cards AND giving Shock in graveyard flashback until end of turn!
  let gNoCmd := withRedMana (addToHand tdcMain2 willOfTheJeskai ⟨0⟩) ⟨0⟩ 6
  let gNoCmd := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gNoCmd plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wj0 := handCardNamed gNoCmd ⟨0⟩ "Will of the Jeskai"
  let gProp0 := mustApply (mustApply gNoCmd ⟨0⟩ (.cast wj0.id)) ⟨0⟩ (.chooseMode 0)
  let singleModeOnly := gProp0.pending != .chooseMode ⟨0⟩
  let gMode0 := mustApply gProp0 ⟨0⟩ .pay
  let gWheelChoice := skipUntilPendingTdc2 gMode0 (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 30
  let gWheel1 := mustApply gWheelChoice ⟨0⟩ .accept
  let gWheel2 :=
    match gWheel1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool ..) => mustApply gWheel1 ⟨1⟩ .decline
    | _ => gWheel1
  let gWheelDone := Idle.settle gWheel2 40
  let emptyHandDrew5 := (gWheelDone.player ⟨0⟩).hand.size == 5
  -- With an opponent-owned commander controlled by P0 (1404):
  let (gCmd0, _) := tdcMain2.allocObject shikoAndNarsetUnified ⟨1⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let gCmd0 := withRedMana (addToGraveyard (addToHand gCmd0 willOfTheJeskai ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let gCmd0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gCmd0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wj1 := handCardNamed gCmd0 ⟨0⟩ "Will of the Jeskai"
  let gBoth0 := mustApply (mustApply (mustApply (mustApply gCmd0 ⟨0⟩ (.cast wj1.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let gBothC := skipUntilPendingTdc2 gBoth0 (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 30
  let gBoth1 := mustApply gBothC ⟨0⟩ .accept
  let gBoth2 :=
    match gBoth1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool ..) => mustApply gBoth1 ⟨1⟩ .decline
    | _ => gBoth1
  let gBothDone := Idle.settle gBoth2 40
  let shGy := graveyardCard gBothDone ⟨0⟩ "Shock"
  let canFlashbackShock := (gBothDone.apply ⟨0⟩ (.cast shGy.id)).isOk
  singleModeOnly && emptyHandDrew5 && (gBothDone.player ⟨0⟩).hand.size == 5 && canFlashbackShock

/-! ## `Frontier Siege` (`6442–6446`) -/

#guard
  -- 6442–6445: Frontier Siege:
  -- 1) Khans chosen: adds {G}{G} at beginning of postcombat main phase, and flying creature ETB does NOT trigger fight!
  -- 2) Dragons chosen: flying creature ETB triggers optional fight, and postcombat main phase does NOT add {G}{G}!
  let gK0 := everyColorTdc2 (addPermanent (addToHand (addToHand tdcMain2 frontierSiege ⟨0⟩) leylineTyrant ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let fsK := handCardNamed gK0 ⟨0⟩ "Frontier Siege"
  let gK1 := mustApply (mustApply gK0 ⟨0⟩ (.cast fsK.id)) ⟨0⟩ .pay
  let gKChoice := skipUntilPendingTdc2 gK1 (fun | .chooseReplacement .. => true | _ => false) 30
  let gKhans := Idle.settle (mustApply gKChoice ⟨0⟩ (.chooseMode 0)) 30
  -- Cast Leyline Tyrant (4/4 flying) under Khans: should NOT trigger fight!
  let sdK := handCardNamed gKhans ⟨0⟩ "Leyline Tyrant"
  let gKAfterFly := Idle.settle (mustApply (mustApply gKhans ⟨0⟩ (.cast sdK.id)) ⟨0⟩ .pay) 40
  let bearsAliveUnderKhans := onBattlefield gKAfterFly "Grizzly Bears"
  -- Advance to postcombat main phase -> Khans adds {G}{G}!
  let gKPost := skipTo gKAfterFly .postcombatMain 60
  let gKPostSettled := Idle.settle gKPost 30
  let khansAddedGG := (gKPostSettled.player ⟨0⟩).manaPool.green ≥ 2
  -- Now choose Dragons (option 1):
  let gD0 := everyColorTdc2 (addPermanent (addToHand (addToHand tdcMain2 frontierSiege ⟨0⟩) leylineTyrant ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let fsD := handCardNamed gD0 ⟨0⟩ "Frontier Siege"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast fsD.id)) ⟨0⟩ .pay
  let gDChoice := skipUntilPendingTdc2 gD1 (fun | .chooseReplacement .. => true | _ => false) 30
  let gDragons := Idle.settle (mustApply gDChoice ⟨0⟩ (.chooseMode 1)) 30
  let sdD := handCardNamed gDragons ⟨0⟩ "Leyline Tyrant"
  let gDCast := mustApply (mustApply gDragons ⟨0⟩ (.cast sdD.id)) ⟨0⟩ .pay
  let gDTgt := skipUntilPendingTdc2 gDCast (fun | .chooseTargets .. => true | _ => false) 40
  let bearsD := namedPermanent gDTgt "Grizzly Bears"
  let gDOpt := skipUntilPendingTdc2 (mustApply gDTgt ⟨0⟩ (.target (.permanent bearsD.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gDAfterFight := Idle.settle (mustApply gDOpt ⟨0⟩ .accept) 40
  let bearsKilledByDragons := !onBattlefield gDAfterFight "Grizzly Bears"
  -- Advance to postcombat main phase -> Dragons does NOT add {G}{G}!
  let gDPost := Idle.settle (skipTo gDAfterFight .postcombatMain 60) 30
  let dragonsNoGG := (gDPost.player ⟨0⟩).manaPool.green == 0
  bearsAliveUnderKhans && khansAddedGG && bearsKilledByDragons && dragonsNoGG


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6440, "Felothar's first ability doesn't actually change any creature's power"),
  (145, "If a card in a graveyard has {X} in its mana cost, X is 0 for the purpose of determining its mana value"),
  (413, "The copy is created on the stack, so it's not \"cast.\""),
  (646, "The copy will have the same targets unless you choose new ones"),
  (1402, "A resolving copy of a permanent spell becomes a token. That token isn't \"created\""),
  (6216, "Spells that were cast before a permanent with flurry count"),
  (6557, "you must copy that spell"),
  (6558, "resolve before the spell it's copying"),
  (6559, "An Aura spell requires a target, as defined by its enchant ability"),
  (6600, "If multiple cards leave your graveyard at the same time, Teval's last ability will trigger only once"),
  (6203, "Although the Warrior tokens enter as attacking creatures, they were never declared as attacking creatures"),
  (6205, "You choose the player, planeswalker, or battle each Warrior token is attacking"),
  (6654, "If Zurgo Stormrender leaves the battlefield at the same time as one or more creature tokens you control, its last ability will trigger once for each"),
  (6516, "All other tokens have a name that matches the subtypes of the token that was created plus the word \"Token.\""),
  (6517, "To determine the number of differently named tokens you control, count each token you control once"),
  (1404, "The commander you control doesn't have to be your commander"),
  (1406, "Whether or not you control a commander is determined only once, as you choose the modes for this spell"),
  (6643, "opponents can't try to remove your commander to change how many modes you may choose"),
  (6644, "A player may discard their hand even if their hand contains zero cards"),
  (6442, "triggers at the beginning of both your precombat main phase and your postcombat main phase"),
  (6443, "you decide whether the creature with flying will fight"),
  (6444, "Each Siege will have one of the two listed abilities, depending on your choice"),
  (6445, "The words \"Khans\" and \"Dragons\" are anchor words"),
  (6446, "Each of the last two abilities is linked to the first ability")
] == none

end Mtg.Engine.TdcRulingTests.Part2

/-! ## Consolidated from `TdcOracleTests3.lean` -/

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for new TDC mechanics and rules:
- `Steward of the Harvest` (`6577–6580`): copying intrinsic basic-land mana
  abilities from exiled land cards onto controlled creatures while excluding
  non-activated abilities.
- `Reunion of the House` (`6529–6531`): total-power-10 targeting constraint
  (with unlimited 0-power targets) and resolution-time CDA power growth making
  the entire target selection illegal.
- `Leyline Tyrant` (`6488–6491`): unspent red mana retention across steps and
  phases, emptying after departure, and death-triggered `payAnyMana` CR 603.12
  reflexive damage trigger.
- `Myr Battlesphere` (`6511–6513`): tapping summoning-sick Myr on attack,
  and tapping Myr via LKI even after `Myr Battlesphere` leaves the battlefield.
- `Tempt with Vengeance` (`6588–6589`): 3-player turn-order tempting offer
  with simultaneous accepting-opponent tokens and controller bonus tokens.
- `Timeless Witness` (`6608–6611`): Eternalize (CR 702.129) graveyard sorcery
  activation exiling as cost and creating a `4/4` black Zombie Human Shaman
  token with mana value 0 and its ETB trigger.
- `Transcendent Dragon` (`153`, `6218`, `6617`): Flash counter-exile with
  immediate resolution-time free casting ignoring sorcery timing.
- `Thundermane Dragon` (`386`, `6604`, `6605`): casting power 4+ creature
  spells from the top of the library with until-end-of-turn haste.
-/

namespace Mtg.Engine.TdcRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def tdcThreeMain3 : Game :=
  emptyHand (emptyHand (emptyHand (skipTo threeStarted .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErrTdc3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc3 (applyIdle g) pred n

/-! ## `Steward of the Harvest` (`6577–6580`) -/

#guard
  -- 6580: Exiling a basic Mountain with Steward of the Harvest grants `{T}: Add {R}`
  -- to Grizzly Bears, which can tap to add {R}!
  let g0 := withGreenMana (addToGraveyard (addPermanent (addToHand tdcMain3 stewardOfTheHarvest ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4
  let g0 := readyBfTdc3 g0
  let stw := handCardNamed g0 ⟨0⟩ "Steward of the Harvest"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast stw.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc3 gCast (fun | .chooseTargets .. => true | _ => false) 40
  let mtnGy := graveyardCard gTgt ⟨0⟩ "Mountain"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.targets #[.card mtnGy.id])) 40
  let bears := namedPermanent gDone "Grizzly Bears"
  let gTapped := mustApply gDone ⟨0⟩ (.activateManaAbility bears.id 0 #[.colored .red] #[])
  inExile gDone "Mountain" && (gTapped.player ⟨0⟩).manaPool.red == 1 &&
    (namedPermanent gTapped "Grizzly Bears").status.tapped

/-! ## `Reunion of the House` (`6529–6531`) -/

#guard
  -- 6529, 6530, 6531:
  -- 1) Total power 8 (Wall of Roots 0 + Hill Giant 3 + Broodcaller Scourge 5) <= 10 succeeds and exiles Reunion!
  -- 2) Total power 12 (Broodcaller Scourge 5 + Broodcaller Scourge 5 + Grizzly Bears 2 = 12 > 10) is rejected!
  -- 3) Resolution-time CDA growth (`Consuming Aberration` grows from 3/3 to 7/7 while on stack,
  --    raising total power from 8 to 12 > 10): entire selection becomes illegal, spell fizzles to graveyard!
  let g0 := withWhiteMana (addToHand tdcMain3 reunionOfTheHouse ⟨0⟩) ⟨0⟩ 8
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 wallOfRoots ⟨0⟩) hillGiant ⟨0⟩) broodcallerScourge ⟨0⟩
  let g0 := addToGraveyard g0 consumingAberration ⟨0⟩
  let rh := handCardNamed g0 ⟨0⟩ "Reunion of the House"
  let wGy := graveyardCard g0 ⟨0⟩ "Wall of Roots"
  let hgGy := graveyardCard g0 ⟨0⟩ "Hill Giant"
  let sdGy := graveyardCard g0 ⟨0⟩ "Broodcaller Scourge"
  let caGy := graveyardCard g0 ⟨0⟩ "Consuming Aberration"
  -- Case 1: 0 + 3 + 5 + 0 = 8 <= 10 -> all 4 return, Reunion exiled!
  let gOk := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rh.id)) ⟨0⟩
    (.targets #[.card wGy.id, .card hgGy.id, .card sdGy.id, .card caGy.id])) ⟨0⟩ .pay) 40
  let returnedAll4 := onBattlefield gOk "Wall of Roots" && onBattlefield gOk "Hill Giant" &&
    onBattlefield gOk "Broodcaller Scourge" && inExile gOk "Reunion of the House"
  -- Case 2: two Broodcaller Scourges (5+5) + Grizzly Bears (2) = 12 > 10 -> rejected!
  let gOver := addToGraveyard (addToGraveyard g0 broodcallerScourge ⟨0⟩) grizzlyBears ⟨0⟩
  let rhOver := handCardNamed gOver ⟨0⟩ "Reunion of the House"
  let sds := gOver.objects.filter fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Broodcaller Scourge"
  let gbOver := graveyardCard gOver ⟨0⟩ "Grizzly Bears"
  let gOverProp := mustApply gOver ⟨0⟩ (.cast rhOver.id)
  let overRejected := isErrTdc3 (gOverProp.apply ⟨0⟩ (.targets #[
    .card (sds[0]?.map (·.id) |>.getD ⟨0⟩),
    .card (sds[1]?.map (·.id) |>.getD ⟨0⟩),
    .card gbOver.id]))
  -- Case 3 (6531): Cast targeting Broodcaller Scourge (5) + Consuming Aberration (3 -> total 8 <= 10),
  -- then put 4 more cards in P1's graveyard so Consuming Aberration is 7/7 (total 12 > 10) -> fizzles!
  let gFz0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩
  let rhFz := handCardNamed gFz0 ⟨0⟩ "Reunion of the House"
  let sdFz := graveyardCard gFz0 ⟨0⟩ "Broodcaller Scourge"
  let caFz := graveyardCard gFz0 ⟨0⟩ "Consuming Aberration"
  let gFzCast := mustApply (mustApply (mustApply gFz0 ⟨0⟩ (.cast rhFz.id)) ⟨0⟩
    (.targets #[.card sdFz.id, .card caFz.id])) ⟨0⟩ .pay
  let gFzGrown := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gFzCast forest ⟨1⟩) mountain ⟨1⟩) plains ⟨1⟩) island ⟨1⟩
  let gFzDone := Idle.settle gFzGrown 40
  let fizzledCleanly := !onBattlefield gFzDone "Broodcaller Scourge" && !onBattlefield gFzDone "Consuming Aberration" &&
    inGraveyard gFzDone ⟨0⟩ "Reunion of the House" && !inExile gFzDone "Reunion of the House"
  returnedAll4 && overRejected && fizzledCleanly

/-! ## `Leyline Tyrant` (`6488–6491`) -/

#guard
  -- 6488, 6490, 6491:
  -- 1) Unspent {R} persists into declare attackers while {G} empties at end of precombat main (6488).
  -- 2) Killing Leyline Tyrant triggers `payAnyMana .red`; paying 3 {R} fires the CR 603.12 reflexive
  --    damage trigger targeting P1 -> deals 3 damage (20 -> 17) (6491).
  -- 3) Remaining 1 {R} empties once we leave the phase after Leyline Tyrant died (6490).
  let g0 := addPermanent tdcMain3 leylineTyrant ⟨0⟩ ⟨0⟩
  let g0 := (g0.addMana ⟨0⟩ (.colored .red) 4).addMana ⟨0⟩ (.colored .green) 2
  let gCombat := skipToPending g0 .declareAttackers 40
  let redKeptGreenLost := (gCombat.player ⟨0⟩).manaPool.red == 4 &&
    (gCombat.player ⟨0⟩).manaPool.green == 0
  -- In postcombat main, destroy Leyline Tyrant with two Lightning Bolts (or a 4-damage instant)
  let kill4 := fromOracle [
    "Test Kill",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]
  let gKill0 := withBlackMana (addToHand (skipTo gCombat .postcombatMain 60) kill4 ⟨0⟩) ⟨0⟩ 1
  let kCard := handCardNamed gKill0 ⟨0⟩ "Test Kill"
  let lt := namedPermanent gKill0 "Leyline Tyrant"
  let gKillCast := mustApply (mustApply (mustApply gKill0 ⟨0⟩ (.cast kCard.id)) ⟨0⟩ (.target (.permanent lt.id))) ⟨0⟩ .pay
  let gPayPrompt := skipUntilPendingTdc3 gKillCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.payManaX ..)) => true | _ => false) 40
  let gPaid3 := mustApply gPayPrompt ⟨0⟩ (.chooseX 3)
  let gRefTgt := skipUntilPendingTdc3 gPaid3 (fun | .chooseTargets .. => true | _ => false) 30
  let gAfterRef := Idle.settle (mustApply gRefTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let dealt3 := (gAfterRef.player ⟨1⟩).life == 17 && (gAfterRef.player ⟨0⟩).manaPool.red == 1
  -- Advancing past postcombat main empties the remaining 1 {R} now that Leyline Tyrant is gone (6490)!
  let gEnd := skipTo gAfterRef .end 40
  let emptiedAfterGone := (gEnd.player ⟨0⟩).manaPool.red == 0
  redKeptGreenLost && dealt3 && emptiedAfterGone

/-! ## `Myr Battlesphere` (`6511–6513`) -/

#guard
  -- 6511, 6512, 6513:
  -- 1) Attacking with Myr Battlesphere lets P0 tap 3 summoning-sick Myr tokens (6512) ->
  --    Myr Battlesphere gets +3/+0 (power 7) and deals 3 damage to P1!
  -- 2) Destroying Myr Battlesphere while its attack trigger is on the stack still lets P0 tap 2 Myr
  --    and deal 2 damage to P1 via LKI (6513)!
  let g0 := readyBfTdc3 (addPermanent tdcMain3 myrBattlesphere ⟨0⟩ ⟨0⟩)
  let myrCard := fromOracle ["Myr Token", "Artifact Creature — Myr", "1/1", "Token"]
  let (g0, m1) := g0.createOneToken ⟨0⟩ myrCard
  let (g0, m2) := g0.createOneToken ⟨0⟩ myrCard
  let (g0, m3) := g0.createOneToken ⟨0⟩ myrCard
  -- Keep the 3 Myr summoning-sick (created this turn)!
  let gAtk := skipToPending g0 .declareAttackers 40
  let bs := namedPermanent gAtk "Myr Battlesphere"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[bs.id])
  let gTapPrompt := skipUntilPendingTdc3 gDecl (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let gTapped3 := Idle.settle (mustApply gTapPrompt ⟨0⟩ (.choosePermanents #[m1.id, m2.id, m3.id])) 20
  let pumpedAndPinged := gTapped3.power (namedPermanent gTapped3 "Myr Battlesphere") == 7 &&
    (gTapped3.player ⟨1⟩).life == 17
  -- Case 2 (6513): Kill Myr Battlesphere in response to its attack trigger!
  let killSpell := fromOracle ["Test Doom", "{B}", "Instant", "Destroy target creature."]
  let gK0 := withBlackMana (addToHand gDecl killSpell ⟨0⟩) ⟨0⟩ 1
  let kd := handCardNamed gK0 ⟨0⟩ "Test Doom"
  let bsK := namedPermanent gK0 "Myr Battlesphere"
  let gKillCast := mustApply (mustApply (mustApply gK0 ⟨0⟩ (.cast kd.id)) ⟨0⟩ (.target (.permanent bsK.id))) ⟨0⟩ .pay
  let gTapLki := skipUntilPendingTdc3 gKillCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let bsAlreadyGone := !onBattlefield gTapLki "Myr Battlesphere"
  let gLkiDone := Idle.settle (mustApply gTapLki ⟨0⟩ (.choosePermanents #[m1.id, m2.id])) 20
  let lkiDealt2 := (gLkiDone.player ⟨1⟩).life == 18
  pumpedAndPinged && bsAlreadyGone && lkiDealt2

/-! ## `Tempt with Vengeance` (`6588–6589`) -/

#guard
  -- 6588, 6589: 3-player game, P0 casts Tempt with Vengeance with X = 2:
  -- P0 creates 2 Elemental tokens with haste; P1 accepts (asked first), P2 declines (asked second) ->
  -- P1 gets 2 tokens, P2 gets 0, and P0 gets 2 + 2 = 4 total Elemental tokens with haste!
  let g0 := withRedMana (addToHand tdcThreeMain3 temptWithVengeance ⟨0⟩) ⟨0⟩ 4
  let tv := handCardNamed g0 ⟨0⟩ "Tempt with Vengeance"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tv.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gP1Choice := skipUntilPendingTdc3 gCast (fun | .resolutionChoice ⟨1⟩ (.chooseBool ..) => true | _ => false) 40
  let gP2Choice := mustApply gP1Choice ⟨1⟩ .accept
  let p2AskedNext := match gP2Choice.pending with | .resolutionChoice ⟨2⟩ (.chooseBool ..) => true | _ => false
  let gDone := Idle.settle (mustApply gP2Choice ⟨2⟩ .decline) 40
  let p0Elems := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p1Elems := (gDone.permanentsOf ⟨1⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p2Elems := (gDone.permanentsOf ⟨2⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  p2AskedNext && p0Elems.size == 4 && p1Elems.size == 2 && p2Elems.isEmpty &&
    p0Elems.all (fun e => gDone.hasSimpleKeyword e .haste)

#guard
  -- 6589 (two accepting opponents): Tempt with Vengeance with X = 2 repeats the controller's
  -- "create X tokens" once PER accepting opponent (2 separate creation events, NOT one creation
  -- of 2 * 2 = 4). With Tippy-Toe (+1 Food per creation event) and a batch token-ETB watcher
  -- ("Whenever one or more tokens you control enter, you gain 1 life"):
  --   initial create 2 (+1 Food, +1 life) + 2 separate bonus create-2 events (+2 Food, +2 life)
  -- -> 6 Elementals, 3 Foods (NOT 2), and 23 life (NOT 22)!
  let batchWatcher := fromOracle [
    "Test Token Watcher",
    "{1}{W}",
    "Enchantment",
    "Whenever one or more tokens you control enter, you gain 1 life."
  ]
  let g0 := withRedMana (addToHand (addPermanent (addPermanent tdcThreeMain3
    tippyToeTerrificPartner ⟨0⟩ ⟨0⟩) batchWatcher ⟨0⟩ ⟨0⟩) temptWithVengeance ⟨0⟩) ⟨0⟩ 4
  let tv := handCardNamed g0 ⟨0⟩ "Tempt with Vengeance"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tv.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gP1 := skipUntilPendingTdc3 gCast (fun | .resolutionChoice ⟨1⟩ (.chooseBool ..) => true | _ => false) 40
  let gP2 := mustApply gP1 ⟨1⟩ .accept
  let gDone := Idle.settle (mustApply gP2 ⟨2⟩ .accept) 60
  let p0Elems := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p0Foods := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .food
  let p1Elems := (gDone.permanentsOf ⟨1⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  let p2Elems := (gDone.permanentsOf ⟨2⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .elemental
  p0Elems.size == 6 && p0Foods.size == 3 && (gDone.player ⟨0⟩).life == 23 &&
    p1Elems.size == 2 && p2Elems.size == 2

/-! ## `Timeless Witness` — Eternalize (`CR 702.129`, `6608–6611`) -/

#guard
  -- 6609, 6611: Activate Timeless Witness's Eternalize {5}{G}{G} from graveyard:
  -- 1) Timeless Witness is immediately exiled as a cost before the ability resolves (6609).
  -- 2) Resolving creates a 4/4 black Zombie Human Shaman token copy with mana value 0 (6611),
  --    whose ETB trigger returns Lightning Bolt from graveyard to hand!
  let g0 := withGreenMana (addToGraveyard (addToGraveyard tdcMain3 timelessWitness ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 7
  let tw := graveyardCard g0 ⟨0⟩ "Timeless Witness"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tw.id 0)) ⟨0⟩ .pay
  let exiledImmediately := inExile gAct "Timeless Witness" && !inGraveyard gAct ⟨0⟩ "Timeless Witness"
  let gTgt := skipUntilPendingTdc3 gAct (fun | .chooseTargets .. => true | _ => false) 40
  let boltGy := graveyardCard gTgt ⟨0⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card boltGy.id))) 40
  let tok := namedPermanent gDone "Timeless Witness"
  let tokOk := tok.printed.isToken && gDone.power tok == 4 && gDone.toughness tok == 4 &&
    gDone.colors tok == ColorSet.singleton .black &&
    gDone.hasSubtype tok .zombie && gDone.hasSubtype tok .human && gDone.hasSubtype tok .shaman &&
    gDone.objectManaValue tok == 0
  exiledImmediately && tokOk && inHand gDone ⟨0⟩ "Lightning Bolt"

/-! ## `Transcendent Dragon` (`153`, `6218`, `6617`) -/

#guard
  -- 6617: P0 casts Hill Giant (sorcery speed), P1 flashes in Transcendent Dragon in response:
  -- Transcendent Dragon's ETB counters and exiles Hill Giant and lets P1 immediately cast it
  -- without paying its mana cost during P0's turn (ignoring sorcery timing)!
  let g0 := withRedMana (withBlueMana (addToHand (addToHand tdcMain3 hillGiant ⟨0⟩) transcendentDragon ⟨1⟩) ⟨1⟩ 6) ⟨0⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gP0Cast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let td := handCardNamed gP0Cast ⟨1⟩ "Transcendent Dragon"
  let gP1Flash := mustApply (mustApply gP0Cast ⟨1⟩ (.cast td.id)) ⟨1⟩ .pay
  let gTgt := skipUntilPendingTdc3 gP1Flash (fun | .chooseTargets .. => true | _ => false) 40
  let hgStackId := (gTgt.stack.find? fun s => (gTgt.findObject? s.objectId).any (·.printed.name == "Hill Giant")).map (·.objectId) |>.getD ⟨0⟩
  let gCastFree := skipUntilPendingTdc3 (mustApply gTgt ⟨1⟩ (.target (.card hgStackId)))
    (fun | .resolutionChoice ⟨1⟩ (.castDuringResolution ..) => true | _ => false) 40
  let hgExId := (gCastFree.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gCastFree ⟨1⟩ (.cast hgExId)) 60
  onBattlefield gDone "Transcendent Dragon" && onBattlefield gDone "Hill Giant" &&
    (namedPermanent gDone "Hill Giant").controller == some ⟨1⟩

/-! ## `Thundermane Dragon` (`386`, `6604`, `6605`) -/

#guard
  -- 6605: Thundermane Dragon:
  -- 1) Top card Grizzly Bears (power 2 < 4) CANNOT be cast from top of library.
  -- 2) Top card Leyline Tyrant (power 4 >= 4) CAN be cast from top of library AND gains haste
  --    until end of turn so it can attack immediately!
  let gLow := everyColorTdc3 (addToLibraryTop (addPermanent tdcMain3 thundermaneDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let topLow := (gLow.player ⟨0⟩).library.back?.getD ⟨0⟩
  let lowRejected := isErrTdc3 (gLow.apply ⟨0⟩ (.cast topLow))
  let gHigh := everyColorTdc3 (addToLibraryTop (addPermanent tdcMain3 thundermaneDragon ⟨0⟩ ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 8
  let topHigh := (gHigh.player ⟨0⟩).library.back?.getD ⟨0⟩
  let gRes := Idle.settle (mustApply (mustApply gHigh ⟨0⟩ (.cast topHigh)) ⟨0⟩ .pay) 40
  let sd := namedPermanent gRes "Leyline Tyrant"
  let hasHaste := gRes.hasSimpleKeyword sd .haste
  let gAtk := skipToPending gRes .declareAttackers 40
  let sdAtk := namedPermanent gAtk "Leyline Tyrant"
  let canAttackNow := (gAtk.apply ⟨0⟩ (.declareAttackers #[sdAtk.id])).isOk
  lowRejected && hasHaste && canAttackNow


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6577, "Creatures you control gain only activated abilities of the exiled land cards"),
  (6578, "Activated abilities contain a colon"),
  (6579, "treat the version of that ability on each creature you control as though it referenced the creature that has it by name instead"),
  (6580, "Land cards with one or more basic land types have the intrinsic activated ability"),
  (6529, "can return any combination of creature cards whose powers total 10 or less"),
  (6530, "Use the power of the creature cards as they exist in your graveyard"),
  (6531, "the total power of the creature cards may become greater than 10. If this happens, the entire selection of targets is illegal"),
  (6488, "You can keep unspent red mana indefinitely while Leyline Tyrant is on the battlefield"),
  (6489, "restrictions or riders associated with it"),
  (6490, "Once Leyline Tyrant leaves the battlefield, you have until the end of the current step or phase"),
  (6491, "While that ability is resolving, you may pay any amount of red mana"),
  (6511, "You choose the value for X as the last ability resolves"),
  (6512, "This includes Myr that haven't been under your control since your most recent turn began"),
  (6513, "you can tap untapped Myr you control even if Myr Battlesphere is no longer on the battlefield"),
  (6588, "Your opponents decide in turn order whether or not they accept the offer"),
  (6589, "Then, the effect happens again for you a number of times equal to the number of opponents who accepted"),
  (6608, "If a creature card with eternalize is put into your graveyard during your main phase"),
  (6609, "Once you've activated an eternalize ability, the card is immediately exiled"),
  (6610, "The token copies exactly what was printed on the original card and nothing else, except the characteristics specifically modified by eternalize"),
  (6611, "Its base power and toughness are 4/4. It has no mana cost, and thus its mana value is 0"),
  (153, "you must choose 0 as the value of X when casting it without paying its mana cost"),
  (6218, "you can't choose to cast it for any alternative costs"),
  (6617, "you do so as part of the resolution of Transcendent Dragon's last ability"),
  (386, "If the top card of your library changes while you're casting a spell"),
  (6604, "Thundermane Dragon lets you look at the top card of your library whenever you want"),
  (6605, "allows you to cast the top card of your library if the resulting spell is a creature spell with power 4 or greater")
] == none

end Mtg.Engine.TdcRulingTests.Part3

/-! ## Consolidated from `TdcOracleTests4.lean` -/

/-!
# Engine behavior for Tarkir: Dragonstorm Commander (TDC) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for additional TDC cards and edge
cases:
- `Territorial Hellkite` (`6593–6597`): last-combat opponent exclusion and tap
  fallback when no unattacked opponent exists.
- `Thalisse, Reverent Medium` (`6601–6602`): created-token count (including
  noncreature Treasure tokens) while excluding resolving permanent spell copies.
- `Curse of Opulence` (`6409–6413`): tap-free Gold token creation (CR 111.10c),
  once-per-combat batching, and planeswalker-only attack exclusion.
- `Lier, Disciple of the Drowned` (`32`, `6492`): uncounterable spells and
  graveyard flashback including casting an Omen card (`Dirgur Island Dragon //
  Skimming Strike`) as an Omen with flashback exile precedence.
- `Voracious Bibliophile` (`6559`): drawing cards equal to target count
  (including Auras) while ignoring non-targeting spells.
- `Necromantic Selection` (`6514–6515`): mass destroy + returning a creature as
  an additional black Zombie (making a colorless creature purely black).
- `Wall of Roots` (`6640`): `-0 / -1` counter toughness reduction and once-per-turn
  green mana ability.
- `Weathered Sentinels`: conditional defender override allowing attacks only
  against opponents who attacked you during their last turn.
- `Temple of the Dragon Queen` (`6587`): enters untapped when controlling a
  Dragon or revealing a Dragon from hand, tapped otherwise.
- `Expel the Interlopers` (`6439`): number-range `0..10` choice destroying
  creatures with power ≥ chosen number.
- `Hellkite Courser` (`6465–6466`): putting commander from command zone onto
  battlefield with haste without commander tax and returning to command zone at
  next end step.
- `Legion Warboss` (`6484–6487`): beginning-of-combat hasty Goblin token that
  must attack this combat if able.
- `Colossal Grave-Reaver` (`6401`): batch library-to-graveyard creature trigger
  firing only once when multiple creatures are milled simultaneously.
- `Consuming Aberration` (`6405–6407`): all-zones star/star CDA and reveal-until-
  land milling ALL revealed cards (including whole library if no lands).
- `Welcome the Dead`: counting cards put into graveyard from hand or library
  this turn for tapped Zombie Druid tokens.
-/

namespace Mtg.Engine.TdcRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests3

private def tdcMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdc4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyBfTdc4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc4 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc4 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc4 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc4 (applyIdle g) pred n

/-! ## `Territorial Hellkite` (`6593–6597`) -/

#guard
  -- 6593: In a 2-player game, Territorial Hellkite attacks P1 on combat 1; on P0's next turn's
  -- beginning of combat, no opponent wasn't attacked during P0's last combat -> taps Territorial Hellkite!
  let g0 := addPermanent tdcMain4 territorialHellkite ⟨0⟩ ⟨0⟩
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let th1 := namedPermanent gAtk1 "Territorial Hellkite"
  let gAfter1 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[th1.id])
  -- Advance through P1's turn to P0's next turn's declareAttackers (past beginning of combat trigger!)
  let gP1Turn := skipTo gAfter1 .precombatMain 80
  let gP0Turn2 := skipTo gP1Turn .precombatMain 80
  let gAtk2 := skipToPending gP0Turn2 .declareAttackers 40
  (namedPermanent gAtk2 "Territorial Hellkite").status.tapped

#guard
  -- CR 508.1d / 511.2 (extra combat same turn): Territorial Hellkite's attack requirement lasts
  -- only "this combat" (.untilEndOfCombat), NOT until end of turn. In a 3-player game:
  -- 1) Combat 1 chooses one opponent (chosen1) -> must attack chosen1 (attacking otherOpp rejected).
  -- 2) After combat 1 ends, the mustAttackPlayer effect has expired.
  -- 3) Casting Relentless Assault grants an extra combat this same turn -> combat 2 excludes chosen1,
  --    chooses otherOpp, and Territorial Hellkite attacks otherOpp without any stale combat-1 requirement!
  let gThreeMain := emptyHand (emptyHand (emptyHand (skipTo threeStarted .precombatMain 40) ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g0 := withRedMana (addToHand (addPermanent gThreeMain territorialHellkite ⟨0⟩ ⟨0⟩) relentlessAssault ⟨0⟩) ⟨0⟩ 4
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let th1 := namedPermanent gAtk1 "Territorial Hellkite"
  let chosen1 := (gAtk1.activeEffects.findSome? fun (_, e) =>
    match e with | .gameRule (.mustAttackPlayer _ p) _ => some p | _ => none).getD ⟨1⟩
  let otherOpp : PlayerId := if chosen1 == ⟨1⟩ then ⟨2⟩ else ⟨1⟩
  let wrongDefRejected1 := isErrTdc4 (gAtk1.apply ⟨0⟩ (.declareAttackers #[th1.id] (some otherOpp)))
  let gPost1 := skipTo (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[th1.id] (some chosen1))) .postcombatMain 60
  let expiredAfterCombat1 := !gPost1.activeEffects.any fun (_, e) =>
    match e with | .gameRule (.mustAttackPlayer ..) _ => true | _ => false
  -- Cast Relentless Assault in postcombat main for an additional combat phase this same turn!
  let gPost1Mana := withRedMana gPost1 ⟨0⟩ 4
  let ra := handCardNamed gPost1Mana ⟨0⟩ "Relentless Assault"
  let gAfterRa := Idle.settle (mustApply (mustApply gPost1Mana ⟨0⟩ (.cast ra.id)) ⟨0⟩ .pay) 40
  let gAtk2 := skipToPending gAfterRa .declareAttackers 60
  let th2 := namedPermanent gAtk2 "Territorial Hellkite"
  let chosen1Rejected2 := isErrTdc4 (gAtk2.apply ⟨0⟩ (.declareAttackers #[th2.id] (some chosen1)))
  let otherAccepted2 := (gAtk2.apply ⟨0⟩ (.declareAttackers #[th2.id] (some otherOpp))).isOk
  wrongDefRejected1 && expiredAfterCombat1 && chosen1Rejected2 && otherAccepted2

/-! ## `Thalisse, Reverent Medium` (`6601–6602`) -/

#guard
  -- 6601, 6602: Create 2 Treasure tokens (noncreature!) AND resolve a copied Aura spell via
  -- Shiko and Narset, Unified (becomes a token on battlefield, NOT "created" per 6602) ->
  -- Thalisse creates exactly 2 Spirit tokens at end step (NOT 3)!
  let testAura := fromOracle [
    "Test Boon",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]
  let g0 := everyColorTdc4 (addPermanent (addPermanent (addPermanent tdcMain4 thalisseReverentMedium ⟨0⟩ ⟨0⟩)
    shikoAndNarsetUnified ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let (g0, _) := g0.createOneToken ⟨0⟩ treasureToken
  let (g0, _) := g0.createOneToken ⟨0⟩ treasureToken
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) testAura ⟨0⟩
  -- 1st spell: Shock targeting P1; 2nd spell: Test Boon (Aura) targeting Grizzly Bears -> Shiko copies Test Boon!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let auraCard := handCardNamed g1 ⟨0⟩ "Test Boon"
  let bears := namedPermanent g1 "Grizzly Bears"
  let gCastAura := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast auraCard.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let gRet := skipUntilPendingTdc4 gCastAura (fun | .resolutionChoice _ (.retargetStackObjects ..) => true | _ => false) 30
  let gResolved := Idle.settle (mustApply gRet ⟨0⟩ .decline) 60
  -- Confirm the Aura copy token is on the battlefield (2 Auras attached: original + copy token)
  let auraCopyTokens := (gResolved.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.name == "Test Boon"
  let gEnd := Idle.settle (skipTo gResolved .end 60) 40
  let spirits := (gEnd.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .spirit
  auraCopyTokens.size == 1 && spirits.size == 2

/-! ## `Curse of Opulence` — Gold token (`CR 111.10c`, `6409–6413`) -/

#guard
  -- 6410 & CR 111.10c: Enchanting P1 with Curse of Opulence and attacking P1 with TWO creatures
  -- creates exactly ONE Gold token (which can be sacrificed WITHOUT tapping to add any color)!
  let g0 := readyBfTdc4 (addPermanent (addPermanent tdcMain4 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 curseOfOpulence ⟨0⟩) ⟨0⟩ 2
  let co := handCardNamed g0 ⟨0⟩ "Curse of Opulence"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast co.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending g1 .declareAttackers 40
  let b := namedPermanent gAtk "Grizzly Bears"
  let h := namedPermanent gAtk "Hill Giant"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[b.id, h.id])) .postcombatMain 60
  let golds := (gPost.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.name == "Gold"
  -- Tap the Gold first, then sacrifice it for mana anyway (no {T} in Gold's cost per CR 111.10c!)
  let goldId := (golds[0]?.map (·.id)).getD ⟨0⟩
  let gGoldTapped := { gPost with objects := gPost.objects.map fun o =>
    if o.id == goldId then { o with status := { o.status with tapped := true } } else o }
  let gSacGold := mustApply gGoldTapped ⟨0⟩ (.activateManaAbility goldId 0 #[.colored .blue] #[])
  golds.size == 1 && !onBattlefield gSacGold "Gold" &&
    (gSacGold.player ⟨0⟩).manaPool.blue == 1

/-! ## `Lier, Disciple of the Drowned` (`32`, `6492`) -/

#guard
  -- 6492, 32: With Lier on battlefield and Dirgur Island Dragon // Skimming Strike in graveyard:
  -- 1) Cannot cast Dirgur Island Dragon normally from graveyard (creature, not instant/sorcery).
  -- 2) CAN cast its Omen (`Skimming Strike`, {1}{U}) from graveyard via Lier's flashback!
  -- 3) On resolution, taps target creature, draws a card, and EXILES the card (flashback exile
  --    replaces Omen's shuffle, ruling 32)!
  let g0 := withBlueMana (addPermanent (addPermanent (addToGraveyard tdcMain4 dirgurIslandDragon ⟨0⟩)
    lierDiscipleOfTheDrowned ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let did := graveyardCard g0 ⟨0⟩ "Dirgur Island Dragon"
  let bears := namedPermanent g0 "Grizzly Bears"
  let normalRejected := isErrTdc4 (g0.apply ⟨0⟩ (.cast did.id))
  let gOmen := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castOmen did.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  normalRejected && (namedPermanent gOmen "Grizzly Bears").status.tapped &&
    (gOmen.player ⟨0⟩).hand.size == 1 && inExile gOmen "Dirgur Island Dragon"

/-! ## `Voracious Bibliophile` (`6559`) -/

#guard
  -- 6559: Voracious Bibliophile:
  -- 1) Casting Grizzly Bears (0 targets) -> draws 0 cards.
  -- 2) Casting an Aura (1 target) -> draws 1 card!
  -- 3) Casting a 2-target spell -> draws 2 cards!
  let testAura := fromOracle ["Test Aura", "{W}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +1/+1."]
  let twoTarget := fromOracle ["Test Twin Ping", "{R}", "Instant", "Test Twin Ping deals 1 damage to each of two target creatures."]
  let g0 := everyColorTdc4 (addPermanent (addPermanent tdcMain4 voraciousBibliophile ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 hillGiant ⟨0⟩) testAura ⟨0⟩) twoTarget ⟨0⟩
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 40
  let noDrawOn0 := (g1.player ⟨0⟩).hand.size == 2
  let au := handCardNamed g1 ⟨0⟩ "Test Aura"
  let vb := namedPermanent g1 "Voracious Bibliophile"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast au.id)) ⟨0⟩ (.target (.permanent vb.id))) ⟨0⟩ .pay) 40
  let drew1OnAura := (g2.player ⟨0⟩).hand.size == 2 -- spent Test Aura (-1), drew 1 (+1) -> 2
  let tp := handCardNamed g2 ⟨0⟩ "Test Twin Ping"
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let vb2 := namedPermanent g2 "Voracious Bibliophile"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast tp.id)) ⟨0⟩
    (.targets #[.permanent bears2.id, .permanent vb2.id])) ⟨0⟩ .pay) 40
  let drew2OnTwin := (g3.player ⟨0⟩).hand.size == 3 -- spent Test Twin Ping (-1), drew 2 (+2) -> 3
  noDrawOn0 && drew1OnAura && drew2OnTwin

/-! ## `Necromantic Selection` (`6514–6515`) -/

#guard
  -- 6514, 6515: Necromantic Selection destroys Grizzly Bears (green Bear) and Weathered Sentinels
  -- (colorless Artifact Creature Wall); returning Weathered Sentinels makes it a black Artifact
  -- Creature — Wall Zombie (purely black, not colorless), and exiles Necromantic Selection!
  let g0 := withBlackMana (addPermanent (addPermanent (addToHand tdcMain4 necromanticSelection ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) weatheredSentinels ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let ns := handCardNamed g0 ⟨0⟩ "Necromantic Selection"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ns.id)) ⟨0⟩ .pay
  let gPick := skipUntilPendingTdc4 g1 (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let wsGy := graveyardCard gPick ⟨1⟩ "Weathered Sentinels"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[wsGy.id])) 40
  let ws := namedPermanent gDone "Weathered Sentinels"
  !onBattlefield gDone "Grizzly Bears" && ws.controller == some ⟨0⟩ &&
    gDone.colors ws == ColorSet.singleton .black &&
    gDone.hasType ws .artifact && gDone.hasSubtype ws .wall && gDone.hasSubtype ws .zombie &&
    inExile gDone "Necromantic Selection"

/-! ## `Wall of Roots` — `-0 / -1` counter (`CR 122.1a`, `6640`) -/

#guard
  -- 6640: Activating Wall of Roots's mana ability puts a -0/-1 counter on it (0/5 -> 0/4),
  -- adds {G}, and cannot be activated a second time in the same turn!
  let g0 := addPermanent tdcMain4 wallOfRoots ⟨0⟩ ⟨0⟩
  let wr := namedPermanent g0 "Wall of Roots"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility wr.id 0 #[.colored .green] #[])
  let wr1 := namedPermanent g1 "Wall of Roots"
  let secondRejected := isErrTdc4 (g1.apply ⟨0⟩ (.activateManaAbility wr1.id 0 #[.colored .green] #[]))
  (g1.player ⟨0⟩).manaPool.green == 1 &&
    wr1.status.counters.count .minusZeroMinusOne == 1 &&
    g1.power wr1 == 0 && g1.toughness wr1 == 4 && secondRejected

/-! ## `Weathered Sentinels` -/

#guard
  -- Weathered Sentinels (2/5 Defender):
  -- 1) Cannot attack P1 when P1 did NOT attack P0 during P1's last turn.
  -- 2) After P1 attacks P0 during P1's turn, on P0's next turn Weathered Sentinels CAN attack P1
  --    (getting +3/+3 -> 5/8 and indestructible)!
  let g0 := readyBfTdc4 (addPermanent (addPermanent tdcMain4 weatheredSentinels ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gAtk0 := skipToPending g0 .declareAttackers 40
  let ws0 := namedPermanent gAtk0 "Weathered Sentinels"
  let cantAttackUnprovoked := isErrTdc4 (gAtk0.apply ⟨0⟩ (.declareAttackers #[ws0.id]))
  -- Advance to P1's declareAttackers and have P1 attack P0 with Grizzly Bears!
  let gP1Atk := skipToPending (mustApply gAtk0 ⟨0⟩ (.declareAttackers #[])) .declareAttackers 80
  let p1Bear := namedPermanent gP1Atk "Grizzly Bears"
  let gP1Attacked := mustApply gP1Atk ⟨1⟩ (.declareAttackers #[p1Bear.id])
  -- Advance to P0's next declareAttackers -> now Weathered Sentinels CAN attack P1!
  let gP0Atk2 := skipToPending gP1Attacked .declareAttackers 80
  let ws2 := namedPermanent gP0Atk2 "Weathered Sentinels"
  let gWsAttacked := Idle.settle (mustApply gP0Atk2 ⟨0⟩ (.declareAttackers #[ws2.id])) 20
  let wsAfter := namedPermanent gWsAttacked "Weathered Sentinels"
  cantAttackUnprovoked && gWsAttacked.power wsAfter == 5 && gWsAttacked.toughness wsAfter == 8 &&
    gWsAttacked.hasSimpleKeyword wsAfter .indestructible

/-! ## `Temple of the Dragon Queen` (`6587`) -/

#guard
  -- 6587:
  -- 1) Playing Temple of the Dragon Queen with NO Dragon in hand or on battlefield: enters TAPPED.
  -- 2) Playing it while controlling a Dragon (Leyline Tyrant): enters UNTAPPED without reveal prompt!
  let gNoDrg := addToHand tdcMain4 templeOfTheDragonQueen ⟨0⟩
  let tdq1 := handCardNamed gNoDrg ⟨0⟩ "Temple of the Dragon Queen"
  let gTap0 := mustApply gNoDrg ⟨0⟩ (.playLand tdq1.id)
  let gTap1 := match gTap0.pending with
    | .chooseReplacement .. => mustApply gTap0 ⟨0⟩ (.chooseMode 0)
    | _ => gTap0
  let enteredTapped := (namedPermanent gTap1 "Temple of the Dragon Queen").status.tapped
  let gWithDrg := addToHand (addPermanent tdcMain4 leylineTyrant ⟨0⟩ ⟨0⟩) templeOfTheDragonQueen ⟨0⟩
  let tdq2 := handCardNamed gWithDrg ⟨0⟩ "Temple of the Dragon Queen"
  let gUntap0 := mustApply gWithDrg ⟨0⟩ (.playLand tdq2.id)
  let gUntap1 := match gUntap0.pending with
    | .chooseReplacement .. => mustApply gUntap0 ⟨0⟩ (.chooseMode 0)
    | _ => gUntap0
  let enteredUntapped := !(namedPermanent gUntap1 "Temple of the Dragon Queen").status.tapped
  enteredTapped && enteredUntapped

/-! ## `Expel the Interlopers` (`6439`) -/

#guard
  -- 6439: Choosing 3 destroys Hill Giant (power 3) and Broodcaller Scourge (power 5) while sparing
  -- Grizzly Bears (power 2), and choosing 11 is rejected!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent (addPermanent tdcMain4
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) broodcallerScourge ⟨1⟩ ⟨1⟩) expelTheInterlopers ⟨0⟩) ⟨0⟩ 6
  let exp := handCardNamed g0 ⟨0⟩ "Expel the Interlopers"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ .pay
  let gNum := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.numberRange 0 10 _)) => true | _ => false) 30
  let elevenRejected := isErrTdc4 (gNum.apply ⟨0⟩ (.chooseMode 11))
  let gDone := Idle.settle (mustApply gNum ⟨0⟩ (.chooseMode 3)) 40
  elevenRejected && onBattlefield gDone "Grizzly Bears" &&
    !onBattlefield gDone "Hill Giant" && !onBattlefield gDone "Broodcaller Scourge"

/-! ## `Hellkite Courser` (`6465–6466`) -/

#guard
  -- 6465, 6466: Hellkite Courser puts P0's commander from the command zone onto the battlefield
  -- with haste (without increasing commander tax) and returns it to the command zone at end step!
  let (g0, cmdObj) := tdcMain4.allocObject shikoAndNarsetUnified ⟨0⟩ .command none (isCommander := true)
  let g0 := withRedMana (addToHand g0 hellkiteCourser ⟨0⟩) ⟨0⟩ 6
  let hc := handCardNamed g0 ⟨0⟩ "Hellkite Courser"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast hc.id)) ⟨0⟩ .pay
  let gOpt := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ _ => true | _ => false) 40
  let gAfter :=
    match gOpt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      let gA := mustApply gOpt ⟨0⟩ .accept
      match gA.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => Idle.settle (mustApply gA ⟨0⟩ (.choosePermanents #[cmdObj.id])) 40
      | _ => Idle.settle gA 40
    | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => Idle.settle (mustApply gOpt ⟨0⟩ (.choosePermanents #[cmdObj.id])) 40
    | _ => Idle.settle gOpt 40
  let onBfWithHaste := onBattlefield gAfter "Shiko and Narset, Unified" &&
    gAfter.hasSimpleKeyword (namedPermanent gAfter "Shiko and Narset, Unified") .haste
  let gEnd := Idle.settle (skipTo gAfter .end 60) 40
  let backInCommand := !onBattlefield gEnd "Shiko and Narset, Unified" &&
    gEnd.objects.any (fun o => o.zone == .command && o.printed.name == "Shiko and Narset, Unified")
  onBfWithHaste && backInCommand

/-! ## `Legion Warboss` (`6484–6487`) -/

#guard
  -- 6484: Legion Warboss creates a 1/1 red Goblin token with haste at beginning of combat
  -- that MUST attack this combat if able -> declaring 0 attackers is rejected, declaring the Goblin succeeds!
  let g0 := addPermanent tdcMain4 legionWarboss ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let gob := ((gAtk.permanentsOf ⟨0⟩).find? fun o => o.printed.isToken && o.printed.hasSubtype .goblin).getD (namedPermanent gAtk "Legion Warboss")
  let skipRejected := isErrTdc4 (gAtk.apply ⟨0⟩ (.declareAttackers #[]))
  let atkOk := (gAtk.apply ⟨0⟩ (.declareAttackers #[gob.id])).isOk
  gob.printed.isToken && gAtk.hasSimpleKeyword gob .haste && skipRejected && atkOk

/-! ## `Colossal Grave-Reaver` (`6401`) -/

#guard
  -- 6401: Colossal Grave-Reaver enters, mills 3 cards (Grizzly Bears, Hill Giant, Plains) at once ->
  -- second ability triggers ONLY ONCE and puts exactly ONE of the two milled creatures onto the battlefield!
  let g0 := everyColorTdc4 (addToHand tdcMain4 colossalGraveReaver ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) hillGiant ⟨0⟩) grizzlyBears ⟨0⟩
  let cgr := handCardNamed g0 ⟨0⟩ "Colossal Grave-Reaver"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cgr.id)) ⟨0⟩ .pay
  let gPick := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 60
  let hgGy := graveyardCard gPick ⟨0⟩ "Hill Giant"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[hgGy.id])) 40
  onBattlefield gDone "Hill Giant" && !onBattlefield gDone "Grizzly Bears" &&
    inGraveyard gDone ⟨0⟩ "Grizzly Bears"

/-! ## `Consuming Aberration` (`6405–6407`) -/

#guard
  -- 6405, 6407:
  -- 1) In P0's hand with 3 cards in P1's graveyard, Consuming Aberration's power/toughness is 3/3 (6405).
  -- 2) Casting Shock with Consuming Aberration on battlefield makes P1 reveal Shock, Grizzly Bears,
  --    then Mountain -> ALL THREE revealed cards (both nonlands AND the land!) go to P1's graveyard!
  let g0 := addToHand (addToGraveyard (addToGraveyard (addToGraveyard tdcMain4 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩) consumingAberration ⟨0⟩
  let caHand := handCardNamed g0 ⟨0⟩ "Consuming Aberration"
  let cdaInHand := g0.power caHand == 3 && g0.toughness caHand == 3
  let g1 := withRedMana (addToHand (addPermanent (addToGraveyard tdcMain4 forest ⟨1⟩) consumingAberration ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let g1 := addToLibraryTop (addToLibraryTop (addToLibraryTop g1 mountain ⟨1⟩) grizzlyBears ⟨1⟩) shock ⟨1⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let all3Milled := inGraveyard gDone ⟨1⟩ "Shock" && inGraveyard gDone ⟨1⟩ "Grizzly Bears" && inGraveyard gDone ⟨1⟩ "Mountain"
  cdaInHand && all3Milled && gDone.power (namedPermanent gDone "Consuming Aberration") == 4

/-! ## `Welcome the Dead` -/

#guard
  -- Welcome the Dead: mill 2 earlier this turn, then cast Welcome the Dead (draw 2, discard 1,
  -- lose 2 life) -> 3 cards put into graveyard from hand/library this turn -> creates 3 tapped 2/2 Zombie Druids!
  let g0 := withBlackMana (addToHand tdcMain4 welcomeTheDead ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let g0 := g0.mill ⟨0⟩ 2
  let wd := handCardNamed g0 ⟨0⟩ "Welcome the Dead"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast wd.id)) ⟨0⟩ .pay
  let gDisc := skipUntilPendingTdc4 gCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let handCard := (gDisc.handObjects ⟨0⟩)[0]?.map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gDisc ⟨0⟩ (.discard handCard)) 40
  let zombies := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .zombie
  (gDone.player ⟨0⟩).life == 18 && zombies.size == 3 && zombies.all (·.status.tapped)


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6593, "If Territorial Hellkite didn't attack during your last combat"),
  (6595, "Territorial Hellkite must attack the chosen player if able, not a planeswalker"),
  (6596, "after a player is chosen at random for Territorial Hellkite but before it attacks"),
  (6601, "counts all tokens you created that turn prior to the ability resolving, including both noncreature tokens and creature tokens"),
  (6602, "that token has not been \"created.\" It won't count for Thalisse's ability"),
  (6409, "Curse of Opulence's triggered ability resolves after attackers have been declared"),
  (6410, "Each Curse's ability triggers only once, no matter how many creatures are attacking"),
  (6411, "A player is attacking another player if they control a creature that's attacking that player"),
  (6412, "won't trigger if only a planeswalker controlled by the enchanted player is attacked"),
  (6413, "If you enchant yourself with one of these Curses"),
  (32, "A spell cast using flashback will always be exiled afterward"),
  (6492, "allows you to cast adventurer cards in your graveyard as Adventures and omen cards in your graveyard as Omens using the flashback it grants"),
  (6559, "An Aura spell requires a target, as defined by its enchant ability"),
  (6514, "Necromantic Selection doesn't overwrite any of the creature's colors or types"),
  (6515, "If the creature is normally colorless, it will simply become black"),
  (6640, "you may put a -0/-1 counter on Wall of Roots to make its toughness 0"),
  (6587, "A Dragon card is a card with the creature type Dragon in its type line"),
  (6439, "The numbers you may choose include 0 and 10"),
  (6465, "Putting your commander onto the battlefield this way isn't the same as casting that commander"),
  (6466, "You'll return the commander to the command zone only if it's still on the battlefield"),
  (6484, "If the token can't attack for any reason"),
  (6485, "Mentor compares the power of the creature with mentor with that of the target creature"),
  (6401, "All three of the milled cards are put into your graveyard at the same time. If there is more than one creature card among those cards, the last ability triggers only once"),
  (6405, "The ability that defines Consuming Aberration's power and toughness works in all zones"),
  (6406, "resolves before the spell that caused it to trigger"),
  (6407, "If an opponent has no land cards in their library, all the cards from that library will be revealed and put into their graveyard")
] == none

end Mtg.Engine.TdcRulingTests.Part4
end

/-! ## Consolidated from `SlzOracleTests.lean` -/

section
-- Merged from SlzOracleTests.lean
/-!
# Secret Lair Drop: The Zeta Set (SLZ) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secret Lair Drop: The Zeta Set* (SLZ)
is recorded in `uniqueOracleRulings`. Full SLZ catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SLZ rulings live in `Mtg.Engine.SlzOracleTests2`,
`Mtg.Engine.SlzOracleTests3`, `Mtg.Engine.SlzOracleTests4`, and
`Mtg.Engine.Tests.TheZetaSet`.
-/

namespace Mtg.Engine.SlzRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueSlzOracleRulingCount == 261
#guard uniqueSlzOracleRulings.all (fun r => (slzRuling r.id).id == r.id)
#guard uniqueSlzOracleRulings.all (fun r => r.sets.any (· == "slz"))
#guard (uniqueSlzOracleRulings.filter (fun r => r.id ≥ 2322)).size == 196

end Mtg.Engine.SlzRulingTests.Part1

-- Merged from SlzOracleTests2.lean
/-
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on White, Blue, and Black SLZ cards:
- `All That Glitters` (`2322–2324`), `Eerie Interlude` (`2325–2326`), `Generous Gift` (`2327`),
  `Land Tax` (`2328–2330`), `White Sun's Zenith` (`2331`)
- `Clone` (`2332–2338`), `Dig Through Time` / `Delve` (`2339–2341`), `Ghostly Flicker` (`2342`),
  `High Tide` (`2343–2344`), `Imprisoned in the Moon` (`2345–2349`), `Laboratory Maniac` (`2350–2351`),
  `Mental Misstep` (`2352–2353`), `Mulldrifter` (`2354`), `Narcomoeba` (`2355–2356`),
  `An Offer You Can't Refuse` (`2357–2358`), `Power Sink` (`2359–2361`),
  `Quicksilver Elemental` (`2362–2369`), `Thought Scour` (`2370–2371`)
- `Animate Dead` (`2372–2376`), `Cauldron Familiar` (`2377–2379`), `Cruel Reality` (`2380–2381`),
  `Cut Down` (`2382`), `Doomsday` (`2383–2384`), `Feed the Swarm` (`2385–2387`),
  `Go for the Throat` (`2388`), `Gray Merchant of Asphodel` (`2389–2391`),
  `Hypnotic Specter` (`2392`), `Imp's Mischief` (`2393–2402`), `Mortuary` (`2403`),
  `Sengir Vampire` (`2404–2406`), `Unearth` (`2407`), `Vito, Thorn of the Dusk Rose` (`2408–2411`)
-/

namespace Mtg.Engine.SlzRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2322–2331 — White SLZ cards (`All That Glitters`, `Generous Gift`, `Land Tax`, `White Sun's Zenith`) -/

/- Rulings 2322–2324: All That Glitters counts itself (+1/+1) and counts an artifact
enchantment only once; enchanting an opponent's creature still counts controller's
artifacts/enchantments. -/
#guard
  let artEnch := fromOracle ["Test ArtEnch", "{1}", "Artifact Enchantment"]
  let g0 := addPermanent (addPermanent slzMain grizzlyBears ⟨0⟩ ⟨0⟩) artEnch ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 allThatGlitters bear ⟨0⟩ ⟨0⟩
  let b1 := namedPermanent g1 "Grizzly Bears"
  -- All That Glitters (enchantment) + Test ArtEnch (counted once) = +2/+2 -> 4/4
  g1.power b1 == 4 && g1.toughness b1 == 4

/- Ruling 2327: Generous Gift destroying an indestructible target still gives its controller a 3/3 Elephant. -/
#guard
  let indCre := fromOracle ["Indestructo", "{1}", "Creature — Bear", "2/2", "Indestructible"]
  let g0 := addPermanent (addToHand (withWhiteMana slzMain ⟨0⟩ 3) generousGift ⟨0⟩) indCre ⟨1⟩ ⟨1⟩
  let ind := namedPermanent g0 "Indestructo"
  let gg := handCardNamed g0 ⟨0⟩ "Generous Gift"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ gg.id (.permanent ind.id)) ⟨0⟩ .pay) 20
  onBattlefield g1 "Indestructo" &&
    (g1.permanentsOf ⟨1⟩).any (fun o => g1.hasSubtype o .elephant && o.printed.isToken && g1.power o == 3)

/- Rulings 2328–2330: Land Tax intervening-if does not trigger when P0 has ≥ opponent's lands;
triggers on upkeep when opponent controls more lands, letting P0 search up to 3 basic lands. -/
#guard
  let advanceToP0Upkeep (g : Game) : Game :=
    let g1 := skipTo g .upkeep 60
    skipTo (skipTo g1 .precombatMain 60) .upkeep 60
  let gNoTrig := addPermanent (addPermanent (addPermanent slzMain landTax ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩
  let gUp0 := advanceToP0Upkeep gNoTrig
  let noTrigOk := gUp0.activePlayer == ⟨0⟩ && gUp0.stack.isEmpty
  -- Opponent controls 2 lands vs P0's 0 lands: Land Tax triggers at P0's upkeep
  let gTrig := addToLibraryTop (addToLibraryTop
    (addPermanent (addPermanent (addPermanent slzMain landTax ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩)
    plains ⟨0⟩) plains ⟨0⟩
  let gUp1 := advanceToP0Upkeep gTrig
  let trigOk := gUp1.activePlayer == ⟨0⟩ &&
    gUp1.stack.any (fun se => (gUp1.findObject? se.objectId).any (·.name == "Land Tax's ability"))
  noTrigOk && trigOk

/-! ## 2332–2371 — Blue SLZ cards (`Dig Through Time`, `High Tide`, `Imprisoned in the Moon`, `Laboratory Maniac`, `Mental Misstep`, `Mulldrifter`, `Narcomoeba`, `Power Sink`, `Quicksilver Elemental`) -/

/- Rulings 2339–2341 (Delve — `Dig Through Time`):
Exiling cards from graveyard pays generic mana {1} each, cannot exile more than
the generic mana cost (6), and does not change the spell's mana value (8). -/
#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addToGraveyard (addToGraveyard (addToHand (withBlueMana slzMain ⟨0⟩ 2)
      digThroughTime ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩)
      mountain ⟨0⟩) mountain ⟨0⟩
  let dtt := handCardNamed g0 ⟨0⟩ "Dig Through Time"
  let gyIds := (g0.player ⟨0⟩).graveyard
  let g1 := mustApply g0 ⟨0⟩ (.cast dtt.id)
  -- Delve prompt asks to choose up to 6 cards from graveyard to exile
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents gyIds)
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvStill8 := g2.objectManaValue stackSpell == 8
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  mvStill8 && handSize g3 ⟨0⟩ == 2 && (g3.zoneObjects .exile).size == 6

/- Rulings 2343–2344 (`High Tide`):
CR 605.1b triggered mana ability adds extra {U} whenever ANY player taps any Island
(including an Island that enters after High Tide resolved), without using the stack! -/
#guard
  let g0 := addToHand (addToHand (withBlueMana slzMain ⟨0⟩ 1) highTide ⟨0⟩) island ⟨0⟩
  let ht := handCardNamed g0 ⟨0⟩ "High Tide"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ht.id)) ⟨0⟩ .pay) 20
  let isl := handCardNamed g1 ⟨0⟩ "Island"
  let g2 := mustApply g1 ⟨0⟩ (.playLand isl.id)
  let islPerm := namedPermanent g2 "Island"
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana islPerm.id (.colored .blue))
  -- Tapping Island added {U} + {U} = 2 blue mana immediately, stack stayed empty
  (g3.player ⟨0⟩).manaPool.get (.colored .blue) == 2 && g3.stack.isEmpty

/- Rulings 2345–2347 (`Imprisoned in the Moon`):
Enchanted permanent becomes a colorless land with "{T}: Add {C}" and loses all other
card types and abilities while retaining its supertypes (legendary) and land subtypes. -/
#guard
  let g0 := addPermanent (addPermanent slzMain garthOneEye ⟨0⟩ ⟨0⟩) plains ⟨1⟩ ⟨1⟩
  let garth := namedPermanent g0 "Garth One-Eye"
  let pl := namedPermanent g0 "Plains"
  let g1 := addAttachedAura (addAttachedAura g0 imprisonedInTheMoon garth ⟨0⟩ ⟨0⟩)
    imprisonedInTheMoon pl ⟨0⟩ ⟨0⟩
  let garth' := namedPermanent g1 "Garth One-Eye"
  let pl' := namedPermanent g1 "Plains"
  -- Garth is a legendary colorless land (not a creature) with only {T}: Add {C}
  let garthOk := g1.isLand garth' && !g1.isCreature garth' &&
    g1.hasSupertype garth' .legendary && (g1.colors garth').isColorless
  -- Plains retains subtype Plains, loses {T}: Add {W}, and can tap for {C}
  let plOk := g1.hasSubtype pl' .plains &&
    (g1.manaAbilityDefs pl').any (fun d => d.output == .fixed #[.colorless]) &&
    !(g1.manaAbilityDefs pl').any (fun d => d.output == .fixed #[.colored .white])
  garthOk && plOk

/- Rulings 2350–2351 (`Laboratory Maniac`):
Drawing from an empty library with Laboratory Maniac wins the game instead of losing;
if you can't win the game, the draw is still replaced so you don't lose either. -/
#guard
  let gEmpty := emptyLibrary (addPermanent slzMain laboratoryManiac ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gWin := gEmpty.draw ⟨0⟩ 1
  let wonOk := gWin.over && gWin.result == some (.won ⟨0⟩)
  -- With a "can't win the game" static active, draw is still replaced and player does not lose!
  let noWinEnch := fromOracle ["Platinum Angel Test", "{7}", "Artifact Creature — Angel", "4/4",
    "You can't lose the game and your opponents can't win the game."]
  let gCantWin := addPermanent gEmpty noWinEnch ⟨1⟩ ⟨1⟩
  let gAfter := Idle.settle (gCantWin.draw ⟨0⟩ 1) 10
  let noLoseOk := !gAfter.over && gAfter.stillInGame ⟨0⟩
  wonOk && noLoseOk

/- Rulings 2352–2353 (`Mental Misstep`):
Phyrexian {U/P} can be paid with 2 life; Mental Misstep has mana value 1 regardless. -/
#guard
  mentalMisstep.manaValue == 1 &&
    let g0 := addToHand (addToHand (withRedMana slzMain ⟨0⟩ 1) shock ⟨0⟩) mentalMisstep ⟨1⟩
    let sh := handCardNamed g0 ⟨0⟩ "Shock"
    let mm := handCardNamed g0 ⟨1⟩ "Mental Misstep"
    let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
    let shStack := g1.stack.back!.objectId
    let g2 := mustApply (proposeTargeted g1 ⟨1⟩ mm.id (.card shStack)) ⟨1⟩ .accept
    let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
    (g3.player ⟨1⟩).life == 18 && inGraveyard g3 ⟨0⟩ "Shock"

/- Rulings 2355–2356 (`Narcomoeba`):
Milling Narcomoeba from library to graveyard triggers its optional return to battlefield. -/
#guard
  let g0 := addToLibraryTop slzMain narcomoeba ⟨0⟩
  let g1 := passBoth ((g0.mill ⟨0⟩ 1).receivePriority ⟨0⟩)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  onBattlefield g2 "Narcomoeba"

/- Rulings 2364–2367 (`Quicksilver Elemental`):
Copies activated abilities of any creature (including opponent's), treats self-name as
Quicksilver Elemental, and lets controller spend {U} as any color to activate its abilities. -/
#guard
  let redPumper := fromOracle ["Red Pumper", "{R}", "Creature — Goblin", "1/1", "{R}: Red Pumper gets +2/+0 until end of turn."]
  let g0 := addPermanent (addPermanent (withBlueMana slzMain ⟨0⟩ 3) quicksilverElemental ⟨0⟩ ⟨0⟩) redPumper ⟨1⟩ ⟨1⟩
  let qe := namedPermanent g0 "Quicksilver Elemental"
  let rp := namedPermanent g0 "Red Pumper"
  -- Activate Quicksilver Elemental's {U}: gain all activated abilities of target creature
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate qe.id 0)) ⟨0⟩ (.target (.permanent rp.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let qe2 := namedPermanent g2 "Quicksilver Elemental"
  -- Now Quicksilver Elemental has the copied {R}: gets +2/+0 ability and can pay {R} with {U}!
  let hasCopied := (g2.activatedAbilitiesOf qe2).size == 2
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate qe2.id 1)) ⟨0⟩ .pay) 20
  let qe3 := namedPermanent g3 "Quicksilver Elemental"
  hasCopied && g3.power qe3 == 5 && g3.toughness qe3 == 4

/- CR 609.4b / 107.4c / 107.4e (`Quicksilver Elemental`):
Blue mana may pay copied `{R/G}` hybrid and `{2/R}` twobrid (for 1 `{U}`) costs both from
the mana pool and via untapped Islands (`ManaSolver`), while `{W}` alone cannot pay `{2/R}`
(though `{W}{W}` can) and `{U}` still cannot pay `{C}`. -/
#guard
  let hybridDonor := fromOracle [
    "Hybrid Twobrid Donor", "{2}", "Creature — Horror", "2/2",
    "{5}{R/G}{R/G}: Hybrid Twobrid Donor gets +3/+0 until end of turn.",
    "{2/R}: Hybrid Twobrid Donor gets +1/+0 until end of turn.",
    "{C}: Hybrid Twobrid Donor gets +0/+1 until end of turn."
  ]
  let g0 := addPermanent (addPermanent (withBlueMana slzMain ⟨0⟩ 1) quicksilverElemental ⟨0⟩ ⟨0⟩)
    hybridDonor ⟨1⟩ ⟨1⟩
  let qe := namedPermanent g0 "Quicksilver Elemental"
  let donor := namedPermanent g0 "Hybrid Twobrid Donor"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate qe.id 0)) ⟨0⟩ (.target (.permanent donor.id))
  let gCopied := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let qeC := namedPermanent gCopied "Quicksilver Elemental"
  let abs := gCopied.activatedAbilitiesOf qeC
  let abHybrid := abs[1]!
  let abTwobrid := abs[2]!
  let abColorless := abs[3]!
  -- 1. Pay {5}{R/G}{R/G} using 7 {U} from pool, AND verify ManaSolver sees 7 untapped Islands as payable!
  let g7U := withBlueMana gCopied ⟨0⟩ 7
  let gHybPaid := Idle.settle (mustApply (mustApply g7U ⟨0⟩ (.activate qeC.id 1)) ⟨0⟩ .pay) 20
  let hybridPoolOk := gHybPaid.power (namedPermanent gHybPaid "Quicksilver Elemental") == 6
  let g7Isl := (List.range 7).foldl (fun acc _ => addPermanent acc island ⟨0⟩ ⟨0⟩) gCopied
  let hybridSolverOk := g7Isl.canPayAbilityCostFromSources ⟨0⟩ qeC abHybrid abHybrid.cost.mana
  -- 2. Pay {2/R} using a SINGLE {U} (pool + 1 Island solver); 1 {W} fails, {W}{W} succeeds!
  let g1U := withBlueMana gCopied ⟨0⟩ 1
  let gTbU := Idle.settle (mustApply (mustApply g1U ⟨0⟩ (.activate qeC.id 2)) ⟨0⟩ .pay) 20
  let twobridBlueOk := gTbU.power (namedPermanent gTbU "Quicksilver Elemental") == 4
  let g1Isl := addPermanent gCopied island ⟨0⟩ ⟨0⟩
  let twobridSolverBlueOk := g1Isl.canPayAbilityCostFromSources ⟨0⟩ qeC abTwobrid abTwobrid.cost.mana
  let g1W := withWhiteMana gCopied ⟨0⟩ 1
  let gTb1W := Idle.settle (mustApply (mustApply g1W ⟨0⟩ (.activate qeC.id 2)) ⟨0⟩ .pay) 10
  let twobrid1WReverses := gTb1W.power (namedPermanent gTb1W "Quicksilver Elemental") == 3
  let g2W := withWhiteMana gCopied ⟨0⟩ 2
  let gTb2W := Idle.settle (mustApply (mustApply g2W ⟨0⟩ (.activate qeC.id 2)) ⟨0⟩ .pay) 20
  let twobrid2WOk := gTb2W.power (namedPermanent gTb2W "Quicksilver Elemental") == 4
  -- 3. {U} CANNOT pay {C} (CR 107.4c) — neither from pool nor via Islands!
  let gCReverses := Idle.settle (mustApply (mustApply g1U ⟨0⟩ (.activate qeC.id 3)) ⟨0⟩ .pay) 10
  let colorlessRejected :=
    gCReverses.toughness (namedPermanent gCReverses "Quicksilver Elemental") == 4 &&
    !g1Isl.canPayAbilityCostFromSources ⟨0⟩ qeC abColorless abColorless.cost.mana
  hybridPoolOk && hybridSolverOk && twobridBlueOk && twobridSolverBlueOk &&
    twobrid1WReverses && twobrid2WOk && colorlessRejected

/-! ## 2372–2411 — Black SLZ cards (`Animate Dead`, `Cruel Reality`, `Cut Down`, `Doomsday`, `Imp's Mischief`, `Sengir Vampire`, `Vito`) -/

/- Rulings 2372 & 2376 (`Animate Dead`):
Targets creature card in graveyard, returns it to battlefield under your control,
attaches to it giving −1/−0, and when Animate Dead leaves the battlefield the
creature's controller sacrifices it! -/
#guard
  let g0 := addToGraveyard (addToHand (withBlackMana slzMain ⟨0⟩ 2) animateDead ⟨0⟩) hillGiant ⟨1⟩
  let ad := handCardNamed g0 ⟨0⟩ "Animate Dead"
  let hgGy := namedGraveyardCard g0 ⟨1⟩ "Hill Giant"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ ad.id (.card hgGy.id)) ⟨0⟩ .pay) 30
  let hgBf := namedPermanent g1 "Hill Giant"
  let adBf := namedPermanent g1 "Animate Dead"
  let animatedOk := g1.controlledBy hgBf ⟨0⟩ && adBf.attachedTo == some hgBf.id &&
    g1.power hgBf == 2 && g1.toughness hgBf == 3
  -- Destroy Animate Dead -> delayed trigger makes Hill Giant's controller sacrifice it!
  let g2 := addToHand (withGreenMana g1 ⟨0⟩ 2) naturesClaim ⟨0⟩
  let nc := handCardNamed g2 ⟨0⟩ "Nature's Claim"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ nc.id (.permanent adBf.id)) ⟨0⟩ .pay) 30
  animatedOk && !onBattlefield g3 "Animate Dead" && !onBattlefield g3 "Hill Giant"

/- Rulings 2380–2381 (`Cruel Reality`):
Enchant player; on enchanted player's upkeep they must sacrifice a creature or
planeswalker if able, otherwise lose 5 life. -/
#guard
  let g0 := addToHand (withBlackMana slzMain ⟨0⟩ 7) cruelReality ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Cruel Reality"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ cr.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let crBf := namedPermanent g1 "Cruel Reality"
  let attachedOk := crBf.attachedToPlayer == some ⟨1⟩
  -- Advance to P1's upkeep with no creatures/planeswalkers -> P1 loses 5 life (20 -> 15)
  let g2 := Idle.settle (skipTo g1 .upkeep 60) 30
  attachedOk && (g2.player ⟨1⟩).life == 15

/- Rulings 2383–2384 (`Doomsday`):
Search library and graveyard for five cards, exile the rest, put chosen cards on top
of library in any order, lose half life rounded up (20 -> 10). -/
#guard
  let g0 := emptyLibrary (addToHand (withBlackMana slzMain ⟨0⟩ 3) doomsday ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    mountain ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) forest ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard g0 plains ⟨0⟩) shock ⟨0⟩
  let dd := handCardNamed g0 ⟨0⟩ "Doomsday"
  let lib4 := (g0.player ⟨0⟩).library
  let plGy := namedGraveyardCard g0 ⟨0⟩ "Plains"
  let pick5 := lib4.push plGy.id
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay)
  -- Choose 5 cards from combined library (4) + graveyard (2); Shock is exiled!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents pick5)
  -- Order the 5 chosen cards on top of library
  let live5 := (g2.player ⟨0⟩).library
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents live5)) 20
  (g3.player ⟨0⟩).life == 10 &&
    (g3.player ⟨0⟩).library.size == 5 &&
    (g3.player ⟨0⟩).graveyard.size == 1 &&
    inGraveyard g3 ⟨0⟩ "Doomsday" &&
    (g3.zoneObjects .exile).any (·.name == "Shock")

/- Rulings 2393–2402 (`Imp's Mischief`):
Must change target of target spell with a single target if another legal target exists;
cannot decline when another legal target exists; controller loses life equal to spell's MV. -/
#guard
  let g0 := addToHand (addToHand (withRedMana (withBlackMana slzMain ⟨1⟩ 2) ⟨0⟩ 1)
    lightningBolt ⟨0⟩) impsMischief ⟨1⟩
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let im := handCardNamed g0 ⟨1⟩ "Imp's Mischief"
  let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ lb.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let lbStack := g1.stack.back!.objectId
  let g2 := passBoth (mustApply (proposeTargeted g1 ⟨1⟩ im.id (.card lbStack)) ⟨1⟩ .pay)
  -- Must change target: declining or keeping P1 (mode 1) is rejected; choosing P0 (mode 0) succeeds!
  let rejectsDecline := !(g2.apply ⟨1⟩ .decline).isOk
  let rejectsSame := !(g2.apply ⟨1⟩ (.chooseMode 1)).isOk
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 0)) 20
  rejectsDecline && rejectsSame &&
    (g3.player ⟨0⟩).life == 17 && (g3.player ⟨1⟩).life == 19

/- Rulings 2404–2405 (`Sengir Vampire`):
Nonlethal damage dealt by Sengir Vampire followed by another kill effect later that
turn still triggers Sengir Vampire's +1/+1 counter trigger. -/
#guard
  let g0 := addPermanent (addPermanent (addToHand (withBlackMana slzMain ⟨0⟩ 2)
    goForTheThroat ⟨0⟩) sengirVampire ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let sv := namedPermanent g0 "Sengir Vampire"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.dealDamageFrom "Sengir Vampire" cw 1 (source := some sv)
  let gftt := handCardNamed g1 ⟨0⟩ "Go for the Throat"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ gftt.id (.permanent cw.id)) ⟨0⟩ .pay) 20
  let sv2 := namedPermanent g2 "Sengir Vampire"
  !onBattlefield g2 "Craw Wurm" && sv2.status.plusOnePlusOne == 1 && g2.power sv2 == 5

/- Rulings 2382 & 2408 (`Cut Down`, `Vito, Thorn of the Dusk Rose`):
Cut Down checks total P+T ≤ 5 (destroys 3/2, rejects 3/3); Vito causes target opponent
to lose life equal to life gained without causing damage. -/
#guard
  let g0 := addPermanent (addPermanent (addToHand (withBlackMana slzMain ⟨0⟩ 2)
    cutDown ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let cd := handCardNamed g0 ⟨0⟩ "Cut Down"
  let hg := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gProp := mustApply g0 ⟨0⟩ (.cast cd.id)
  let rejectsGiant := !(gProp.apply ⟨0⟩ (.target (.permanent hg.id))).isOk
  let g1 := Idle.settle (mustApply (mustApply gProp ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 20
  let cutOk := rejectsGiant && !onBattlefield g1 "Grizzly Bears"
  -- Vito triggers on life gain, making target opponent lose that much life
  let gV0 := addPermanent slzMain vitoThornOfTheDuskRose ⟨0⟩ ⟨0⟩
  let gV1 := (gV0.gainLife ⟨0⟩ 4).receivePriority ⟨0⟩
  let gV2 := Idle.settle (mustApply gV1 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  cutOk && (gV2.player ⟨0⟩).life == 24 && (gV2.player ⟨1⟩).life == 16

end Mtg.Engine.SlzRulingTests.Part2

-- Merged from SlzOracleTests3.lean
/-
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings on Red, Green, and Multicolor SLZ cards:
- `Anger` (`2412`), `Cathartic Reunion` (`2413`), `Disintegrate` (`2414–2415`),
  `Fireball` (`2416–2419`), `Glimpse the Impossible` (`2420–2421`), `Imperial Recruiter` (`2422`),
  `Kazuul, Tyrant of the Cliffs` (`2423–2428`), `Mana Echoes` (`2429–2431`),
  `Pyroblast` (`2432–2433`), `Pyrokinesis` (`2434–2436`), `Simian Spirit Guide` (`2437`),
  `Vandalblast` (`2438–2441`), `Wheel of Misfortune` (`2442`)
- `Chatterstorm` (`2443–2447`), `Giant Spider` (`2448`), `Invigorate` (`2449–2450`),
  `Life from the Loam` / `Dredge` (`2451–2456`), `Nature's Claim` (`2457`),
  `Ruxa, Patient Professor` (`2458–2461`), `Scythecat Cub` (`2462`),
  `Wild Growth` (`2463`), `Wild Nacatl` (`2464`)
- `Dueling Grounds` (`2465`), `Garth One-Eye` (`2466–2471`),
  `The Jolly Balloon Man` (`2472–2474`), `Obeka, Brute Chronologist` (`2475–2478`),
  `Raffine, Scheming Seer` (`2479–2480`)
-/

namespace Mtg.Engine.SlzRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2412–2442 — Red SLZ cards (`Anger`, `Disintegrate`, `Fireball`, `Glimpse the Impossible`, `Pyroblast`, `Vandalblast`, `Wheel of Misfortune`) -/

/- Ruling 2412 (`Anger`):
Creatures you control have haste while Anger is in your graveyard and you control a Mountain. -/
#guard
  let gNoMtn := addToGraveyard (addPermanent slzMain3 grizzlyBears ⟨0⟩ ⟨0⟩) anger ⟨0⟩
  let gWithMtn := addPermanent gNoMtn mountain ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent gNoMtn "Grizzly Bears"
  let b1 := namedPermanent gWithMtn "Grizzly Bears"
  !(gNoMtn.currentKeywords b0).any (· == Keyword.haste) &&
    (gWithMtn.currentKeywords b1).any (· == Keyword.haste)

/- Rulings 2414–2415 (`Disintegrate`):
Marks target creature as can't be regenerated and exiles it instead of dying this turn,
so death triggers do not fire. -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain3 ⟨0⟩ 4) disintegrate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let dis := handCardNamed g0 ⟨0⟩ "Disintegrate"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  !onBattlefield g2 "Grizzly Bears" && !inGraveyard g2 ⟨1⟩ "Grizzly Bears" &&
    (g2.zoneObjects .exile).any (·.name == "Grizzly Bears")

/- Rulings 2416–2419 (`Fireball`):
- X=5 with 3 targets costs {5}{R} + {2} = {7}{R} total, has MV 6, deals floor(5/3) = 1 to each!
- Casting with 0 targets is legal and deals no damage. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (addToHand (withRedMana slzMain3 ⟨0⟩ 8) fireball ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let fb := handCardNamed g0 ⟨0⟩ "Fireball"
  let hg := namedPermanent g0 "Hill Giant"
  let cw := namedPermanent g0 "Craw Wurm"
  let gb := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast fb.id)) ⟨0⟩ (.chooseX 5)
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent hg.id, .permanent cw.id, .permanent gb.id])
  let totalCost := g2.proposedSpell.get!.cost
  let costIs7R := totalCost.genericCount == 7 && totalCost.manaValue == 8
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvIs6 := g2.objectManaValue stackSpell == 6
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  let dealt1Each :=
    (namedPermanent g3 "Hill Giant").status.damage == 1 &&
    (namedPermanent g3 "Craw Wurm").status.damage == 1 &&
    (namedPermanent g3 "Grizzly Bears").status.damage == 1
  -- Zero targets legal (decline when choosing optional/any-number targets)
  let gZero0 := addToHand (withRedMana slzMain3 ⟨0⟩ 3) fireball ⟨0⟩
  let fb0 := handCardNamed gZero0 ⟨0⟩ "Fireball"
  let gZero1 := mustApply (mustApply (mustApply gZero0 ⟨0⟩ (.cast fb0.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .decline
  let gZero2 := Idle.settle (mustApply gZero1 ⟨0⟩ .pay) 20
  costIs7R && mvIs6 && dealt1Each && (gZero2.player ⟨1⟩).life == 20

/- Rulings 2420–2421 (`Glimpse the Impossible`):
Exiles top 3 cards; playing one leaves only the remaining 2 in exile so at the next end
step only 2 cards go to graveyard and only 2 Eldrazi Spawn tokens are created! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (withRedMana slzMain3 ⟨0⟩ 4) glimpseTheImpossible ⟨0⟩)
    mountain ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let gti := handCardNamed g0 ⟨0⟩ "Glimpse the Impossible"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gti.id)) ⟨0⟩ .pay) 20
  let exiled3 := (g1.zoneObjects .exile).size == 3
  -- Play the exiled Mountain during main phase
  let exMtn := (g1.zoneObjects .exile).find? (·.name == "Mountain") |>.get!
  let g2 := mustApply g1 ⟨0⟩ (.playLand exMtn.id)
  -- Advance through end step -> delayed trigger puts the 2 remaining exiled cards into GY and makes 2 Spawns!
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let spawns := (g3.permanentsOf ⟨0⟩).filter fun o =>
    g3.hasSubtype o .eldrazi && g3.hasSubtype o .spawn
  exiled3 && onBattlefield g3 "Mountain" && spawns.size == 2 &&
    inGraveyard g3 ⟨0⟩ "Grizzly Bears" && inGraveyard g3 ⟨0⟩ "Hill Giant"

/- Rulings 2438–2441 (`Vandalblast` Overload):
Paying overload {4}{R} replaces "target" with "each", requires no targets, destroys an
opponent's hexproof artifact, and preserves Vandalblast's mana value (1). -/
#guard
  let hexArt := fromOracle ["Hex Idol", "{2}", "Artifact", "Hexproof"]
  let g0 := addPermanent (addPermanent (addToHand (withRedMana slzMain3 ⟨0⟩ 5)
    vandalblast ⟨0⟩) hexArt ⟨1⟩ ⟨1⟩) solRing ⟨0⟩ ⟨0⟩
  let vb := handCardNamed g0 ⟨0⟩ "Vandalblast"
  let g1 := mustApply g0 ⟨0⟩ (.cast vb.id)
  -- Choose Overload alternative cost ({4}{R}); no target prompt opens!
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvStill1 := g2.objectManaValue stackSpell == 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  mvStill1 && !onBattlefield g3 "Hex Idol" && onBattlefield g3 "Sol Ring"

/- Ruling 2442 (`Wheel of Misfortune`):
All players secretly choose a number; highest bidder(s) take that much damage;
every player who did NOT choose the lowest number wheels (discards hand, draws 7).
If all players choose the same number, all take damage and nobody wheels! -/
#guard
  let g0 := emptyHand slzMain3 ⟨1⟩
  let g0 := addToHand (addToHand (addToHand (withRedMana g0 ⟨0⟩ 3)
    wheelOfMisfortune ⟨0⟩) mountain ⟨0⟩) forest ⟨1⟩
  let wm := handCardNamed g0 ⟨0⟩ "Wheel of Misfortune"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wm.id)) ⟨0⟩ .pay)
  -- P0 bids 5, P1 bids 2 -> P0 takes 5 damage and wheels (draws 7); P1 chose lowest (2) so keeps hand!
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 5)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseX 2)) 40
  let diffBidOk := (g3.player ⟨0⟩).life == 15 && (g3.player ⟨1⟩).life == 20 &&
    handSize g3 ⟨0⟩ == 7 && handSize g3 ⟨1⟩ == 1
  -- Equal bids (4 and 4): both take 4 damage and NEITHER wheels!
  let gEq2 := mustApply g1 ⟨0⟩ (.chooseX 4)
  let gEq3 := Idle.settle (mustApply gEq2 ⟨1⟩ (.chooseX 4)) 40
  let tieBidOk := (gEq3.player ⟨0⟩).life == 16 && (gEq3.player ⟨1⟩).life == 16 &&
    handSize gEq3 ⟨0⟩ == 1 && handSize gEq3 ⟨1⟩ == 1
  diffBidOk && tieBidOk

/-! ## 2443–2464 — Green SLZ cards (`Chatterstorm`, `Invigorate`, `Dredge`, `Ruxa`, `Wild Growth`, `Wild Nacatl`) -/

/- Rulings 2443–2447 (`Chatterstorm` Storm):
Casting 1 spell beforehand makes Chatterstorm's storm trigger create 1 copy -> 2 total Squirrels. -/
#guard
  let g0 := addToHand (addToHand (withRedMana (withGreenMana slzMain3 ⟨0⟩ 3) ⟨0⟩ 1)
    shock ⟨0⟩) chatterstorm ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let cs := handCardNamed g1 ⟨0⟩ "Chatterstorm"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast cs.id)) ⟨0⟩ .pay) 30
  let squirrels := (g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .squirrel && o.printed.isToken
  squirrels.size == 2

/- Rulings 2449–2450 (`Invigorate`):
With a Forest in play and 0 mana, you can pay the alternative cost (opponent gains 3 life);
if the opponent can't gain life, the alternative cost cannot be chosen! -/
#guard
  let g0 := addPermanent (addPermanent (addToHand slzMain3 invigorate ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let inv := handCardNamed g0 ⟨0⟩ "Invigorate"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle g1 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let altOk := (g2.player ⟨1⟩).life == 23 && g2.power bear2 == 6 && g2.toughness bear2 == 6
  -- When opponent can't gain life, Invigorate cannot choose its alternative cost (goes straight
  -- to normal {2}{G} cast targeting, and reverses back to hand on .pay with 0 mana)!
  let noLifeGain := fromOracle ["No Life Gain Test", "{1}", "Enchantment", "Players can't gain life."]
  let gNoGain := addPermanent g0 noLifeGain ⟨1⟩ ⟨1⟩
  let inv2 := handCardNamed gNoGain ⟨0⟩ "Invigorate"
  let bearNoGain := namedPermanent gNoGain "Grizzly Bears"
  let gNoCast := mustApply gNoGain ⟨0⟩ (.cast inv2.id)
  let noAltOffered := !(gNoCast.apply ⟨0⟩ (.announceAlternativeCast true)).isOk
  let gNoTgt := mustApply gNoCast ⟨0⟩ (.target (.permanent bearNoGain.id))
  let gNoPay := Idle.settle (mustApply gNoTgt ⟨0⟩ .pay) 10
  let reversedToHand := (gNoPay.handObjects ⟨0⟩).any (·.name == "Invigorate") && (gNoPay.player ⟨1⟩).life == 20
  altOk && noAltOffered && reversedToHand

/- Rulings 2451–2456 (`Life from the Loam` Dredge):
Dredging replaces a draw by milling N cards and returning the dredge card to hand;
cannot dredge when library has fewer than N cards. -/
#guard
  let g0 := addToGraveyard slzMain3 lifeFromTheLoam ⟨0⟩
  let libBefore := (g0.player ⟨0⟩).library.size
  let lftl := namedGraveyardCard g0 ⟨0⟩ "Life from the Loam"
  let g1 := g0.draw ⟨0⟩ 1
  -- Pending chooseReplacement offers dredgeDraw for Life from the Loam and declineDredgeDraw
  let dredgeId : ReplacementId := { kind := .dredgeDraw lftl.id 3, object := some lftl.id }
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement dredgeId)) 20
  let dredgeOk := (g2.handObjects ⟨0⟩).any (·.name == "Life from the Loam") &&
    (g2.player ⟨0⟩).library.size == libBefore - 3 &&
    (g2.player ⟨0⟩).graveyard.size == 3
  -- With only 2 cards in library, Dredge 3 is NOT offered and normal draw occurs!
  let gSmall := addToLibraryTop (addToLibraryTop (emptyLibrary g0 ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let gSmall1 := gSmall.draw ⟨0⟩ 1
  let tooSmallOk := gSmall1.pending == .none && (gSmall1.player ⟨0⟩).library.size == 1 &&
    inGraveyard gSmall1 ⟨0⟩ "Life from the Loam"
  dredgeOk && tooSmallOk

/- Rulings 2458–2461 (`Ruxa, Patient Professor`):
Vanilla creatures (Grizzly Bears) get +1/+1 while creatures with abilities (Llanowar Elves)
do not; blocked vanilla creature may assign its full combat damage to defending player. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent slzMain3
    ruxaPatientProfessor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let elf := namedPermanent g0 "Llanowar Elves"
  let giant := namedPermanent g0 "Hill Giant"
  let buffOk := g0.power bear == 3 && g0.toughness bear == 3 &&
    g0.power elf == 1 && g0.toughness elf == 1
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(giant.id, bear.id)])
  let gDmg := skipToPending gBlk (.assignCombatDamage ⟨0⟩ true) 40
  -- Ruxa lets blocked vanilla Grizzly Bears assign all 3 damage to defending player!
  let gDone := skipTo (mustApply gDmg ⟨0⟩ (.assignCombatDamage #[{ source := bear.id, toPlayer := 3 }])) .postcombatMain 40
  buffOk && (gDone.player ⟨1⟩).life == 17

/- Ruling 2463 (`Wild Growth`):
Triggered mana ability adds {G} to the enchanted land's controller (even if enchanted
opponent's land) without using the stack. -/
#guard
  let g0 := addPermanent slzMain3 island ⟨1⟩ ⟨1⟩
  let isl := namedPermanent g0 "Island"
  let g1 := addAttachedAura g0 wildGrowth isl ⟨0⟩ ⟨0⟩
  let isl1 := namedPermanent g1 "Island"
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ (.tapForMana isl1.id (.colored .blue))
  (g2.player ⟨1⟩).manaPool.get (.colored .blue) == 1 &&
    (g2.player ⟨1⟩).manaPool.get (.colored .green) == 1 &&
    (g2.player ⟨0⟩).manaPool.get (.colored .green) == 0 &&
    g2.stack.isEmpty

/-! ## 2465–2480 — Multicolor SLZ cards (`Dueling Grounds`, `Garth One-Eye`, `Obeka`, `Raffine`) -/

/- Ruling 2465 (`Dueling Grounds`):
No more than one creature can attack each combat and no more than one can block. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent slzMain3
    duelingGrounds ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b := namedPermanent g0 "Grizzly Bears"
  let hg := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  !(gAtk.apply ⟨0⟩ (.declareAttackers #[b.id, hg.id] (some ⟨1⟩))).isOk &&
    (gAtk.apply ⟨0⟩ (.declareAttackers #[b.id] (some ⟨1⟩))).isOk

/- Rulings 2467–2470 (`Garth One-Eye`):
Choosing Black Lotus creates a copy and casts it as a permanent spell copy that becomes a
Black Lotus token on the battlefield; Black Lotus cannot be chosen a second time by the same Garth! -/
#guard
  let g0 := addPermanent slzMain3 garthOneEye ⟨0⟩ ⟨0⟩
  let garth := namedPermanent g0 "Garth One-Eye"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate garth.id 0))
  -- Choose Black Lotus (index 5 in NamedCopyCard.all)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 5)
  -- Cast the Black Lotus copy for {0}
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 30
  let lotusOk := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Black Lotus" && o.printed.isToken)
  -- Untap Garth and activate again: Black Lotus is no longer offered (only 5 options remain)!
  let g3u := g3.record (GameEvent.untapped g3.turnNumber (g3.snapshot (g3.object! garth.id)) (cause := .turnBased .untapAll))
  let g4 := passBoth (mustApply g3u ⟨0⟩ (.activate garth.id 0))
  let noLotusAgain :=
    match g4.pending with
    | .resolutionChoice _ (.chooseOption (.chooseNamedCopyCard _ opts)) =>
      opts.size == 5 && !opts.contains .blackLotus
    | _ => false
  lotusOk && noLotusAgain

/- Rulings 2475–2476 (`Obeka, Brute Chronologist`):
Ending the turn exiles all spells and abilities from the stack (even uncounterable spells
like Hullbreaker Horror) and skips straight to cleanup, advancing to opponent's turn! -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana slzMain3 ⟨0⟩ 7) hullbreakerHorror ⟨0⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩
  let hh := handCardNamed g0 ⟨0⟩ "Hullbreaker Horror"
  let obeka := namedPermanent g0 "Obeka, Brute Chronologist"
  let turn0 := g0.turnNumber
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast hh.id)) ⟨0⟩ .pay
  -- With uncounterable Hullbreaker Horror on stack, activate Obeka and accept ending the turn!
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.activate obeka.id 0))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.zoneObjects .exile).any (·.name == "Hullbreaker Horror") &&
    !onBattlefield g3 "Hullbreaker Horror" &&
    g3.turnNumber == turn0 + 1 && g3.activePlayer == ⟨1⟩

/- CR 725.1b–d (`Obeka, Brute Chronologist`):
Ending the turn checks state-based actions (725.1c) BEFORE removing creatures from combat
and expiring "until end of combat" effects (725.1d). An attacking 2/2 with 2 marked damage
kept at 2/3 by either an attacking-only static bonus or an "until end of combat" boost
survives 725.1c and has its damage cleared during the skipped-to cleanup step! -/
#guard
  -- Case 1: static "+0/+1" while attacking
  let atkBuff := fromOracle ["Attacking Shield", "{1}", "Enchantment",
    "Attacking creatures you control get +0/+1."]
  let g0 := addPermanent (addPermanent (addPermanent (addToHand slzMain3 shock ⟨1⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) atkBuff ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let obeka := namedPermanent g0 "Obeka, Brute Chronologist"
  let gAtk := withRedMana
    (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))) ⟨1⟩ 1
  -- Pass priority to opponent, opponent Shocks attacking 2/3 Bears for 2 damage, Shock resolves!
  let gP1 := mustApply gAtk ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let gShocked := passBoth (mustApply (proposeTargeted gP1 ⟨1⟩ sh.id (.permanent bear.id)) ⟨1⟩ .pay)
  let bearsAttackingAndDamaged :=
    gShocked.toughness (namedPermanent gShocked "Grizzly Bears") == 3 &&
    (namedPermanent gShocked "Grizzly Bears").status.damage == 2
  -- P0 activates Obeka and ends the turn during declare attackers
  let gEnd1 := Idle.settle (mustApply (passBoth (mustApply gShocked ⟨0⟩ (.activate obeka.id 0))) ⟨0⟩ .accept) 40
  let case1Survived := onBattlefield gEnd1 "Grizzly Bears" && gEnd1.activePlayer == ⟨1⟩
  -- Case 2: "until end of combat" +0/+1 boost
  let combatGuard := fromOracle ["Combat Guard", "{W}", "Instant",
    "Target creature gets +0/+1 until end of combat."]
  let g20 := addPermanent (addPermanent
    (addToHand (addToHand slzMain3 combatGuard ⟨0⟩) shock ⟨1⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear2 := namedPermanent g20 "Grizzly Bears"
  let obeka2 := namedPermanent g20 "Obeka, Brute Chronologist"
  let g2Atk := withRedMana (withWhiteMana
    (mustApply (skipToPending g20 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear2.id] (some ⟨1⟩)))
    ⟨0⟩ 1) ⟨1⟩ 1
  let cg := handCardNamed g2Atk ⟨0⟩ "Combat Guard"
  let g2Buffed := passBoth (mustApply (proposeTargeted g2Atk ⟨0⟩ cg.id (.permanent bear2.id)) ⟨0⟩ .pay)
  let g2P1 := mustApply g2Buffed ⟨0⟩ .pass
  let sh2 := handCardNamed g2P1 ⟨1⟩ "Shock"
  let g2Shocked := passBoth (mustApply (proposeTargeted g2P1 ⟨1⟩ sh2.id (.permanent bear2.id)) ⟨1⟩ .pay)
  let gEnd2 := Idle.settle (mustApply (passBoth (mustApply g2Shocked ⟨0⟩ (.activate obeka2.id 0))) ⟨0⟩ .accept) 40
  let case2Survived := onBattlefield gEnd2 "Grizzly Bears" && gEnd2.activePlayer == ⟨1⟩
  bearsAttackingAndDamaged && case1Survived && case2Survived

/- Ruling 2479 (`Raffine, Scheming Seer` — Connive X):
Attacking with 2 creatures triggers Raffine: target attacking creature connives 2
(draw 2, discard 2, +1/+1 counter for each nonland card discarded). -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent (addPermanent slzMain3
    raffineSchemingSeer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let raf := namedPermanent g0 "Raffine, Scheming Seer"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[raf.id, bear.id] (some ⟨1⟩))
  -- Target Grizzly Bears with Raffine's trigger (X = 2 attacking creatures)
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.target (.permanent bear.id)))
  -- Discard the 2 drawn cards (Mountain + Shock -> 1 nonland -> 1 +1/+1 counter!)
  let c1 := (g1.handObjects ⟨0⟩)[0]!
  let g2 := mustApply g1 ⟨0⟩ (.discard c1.id)
  let c2 := (g2.handObjects ⟨0⟩)[0]!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.discard c2.id)) 20
  let bear3 := namedPermanent g3 "Grizzly Bears"
  bear3.status.plusOnePlusOne == 1 && g3.power bear3 == 3

end Mtg.Engine.SlzRulingTests.Part3

-- Merged from SlzOracleTests4.lean
/-
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 4)

Live `Game` checks for official Gatherer Oracle rulings on Colorless, Artifact,
and Land SLZ cards (`2481–2517`), plus shared SLZ rulings:
- `Chromatic Orrery` (`2481`), `Cloud Key` (`2482–2483`), `Clown Car` (`2484–2491`),
  `Darksteel Monolith` (`2492–2493`), `Eternity Vessel` (`2494–2496`),
  `Foundry Inspector` (`2497–2498`), `Jester's Cap` (`2499`), `Manifold Key` (`2500`),
  `Mycosynth Golem` (`2501–2503`), `Panoptic Mirror` (`2504–2510`),
  `Sensei's Divining Top` (`2511–2512`), `Ward of Bones` (`2513`),
  `Urborg, Tomb of Yawgmoth` (`2514–2517`), and `Mox Tantalite` (Suspend).
-/

namespace Mtg.Engine.SlzRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain4 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2481–2517 — Colorless, Artifact, and Land SLZ cards -/

/- Ruling 2481 & CR 107.4c / 609.4b (`Chromatic Orrery`):
Chromatic Orrery lets you spend colorless mana as colored mana (e.g., cast Grizzly Bears
with {C}{C}), STILL requires actual {C} for {C} costs, and its {5},{T} ability draws a
card for each color among permanents you control (max 5; colorless artifacts don't add a color). -/
#guard
  let g0 := addPermanent (addToHand (slzMain4.addMana ⟨0⟩ .colorless 2) grizzlyBears ⟨0⟩)
    chromaticOrrery ⟨0⟩ ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 20
  let castWithColorless := onBattlefield g1 "Grizzly Bears"
  -- Activate {5},{T}: draw for each color among permanents you control (only Green from Bears -> 1 card!)
  let g2 := g1.addMana ⟨0⟩ .colorless 5
  let orr := namedPermanent g2 "Chromatic Orrery"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate orr.id 1)) ⟨0⟩ .pay) 20
  let drew1Color := handSize g3 ⟨0⟩ == 1
  -- Must still pay actual {C} for a {C} cost (cannot pay {C} using only {G} even with Chromatic Orrery!)
  let colorlessCostSpell := fromOracle ["Colorless Test", "{C}", "Instant", "Draw a card."]
  let gC := addPermanent (addToHand (withGreenMana slzMain4 ⟨0⟩ 2) colorlessCostSpell ⟨0⟩)
    chromaticOrrery ⟨0⟩ ⟨0⟩
  let cSpell := handCardNamed gC ⟨0⟩ "Colorless Test"
  let gC1 := mustApply gC ⟨0⟩ (.cast cSpell.id)
  let gC2 := Idle.settle (mustApply gC1 ⟨0⟩ .pay) 10
  let cannotPayCWithG := (gC2.handObjects ⟨0⟩).any (·.name == "Colorless Test") && handSize gC2 ⟨0⟩ == 1
  castWithColorless && drew1Color && cannotPayCWithG

/- CR 107.4f & 609.4b (`Chromatic Orrery` + Phyrexian Suspend & colored Ward):
With Chromatic Orrery in play, a `Suspend 2—{U/P}` card can STILL be suspended by paying
2 life with 0 mana (CR 107.4f), OR by paying `{C}` as `{U}` when at 1 life (CR 609.4b);
and a colored `Ward {U}` cost can be paid with `{C}`. -/
#guard
  let phyrSusp := fromOracle ["Phyrexian Suspend Test", "{3}{U}", "Sorcery", "Suspend 2—{U/P}", "Draw a card."]
  let gBase := addPermanent (addToHand slzMain4 phyrSusp ⟨0⟩) chromaticOrrery ⟨0⟩ ⟨0⟩
  let ps := handCardNamed gBase ⟨0⟩ "Phyrexian Suspend Test"
  -- 1. 0 mana + 20 life: suspends via CR 107.4f (pays 2 life -> 18)
  let gPayLife := mustApply gBase ⟨0⟩ (.suspend ps.id)
  let payLifeOk :=
    gBase.hasGameStatePriorityAction ⟨0⟩ &&
    (gPayLife.player ⟨0⟩).life == 18 &&
    (gPayLife.zoneObjects .exile).any (fun o => o.name == "Phyrexian Suspend Test" && o.status.time == 2)
  -- 2. At 1 life (cannot pay 2 life) + {C} in pool: suspends via CR 609.4b ({C} as {U}, life stays 1)
  let g1Life := (gBase.loseLife ⟨0⟩ 19).addMana ⟨0⟩ .colorless 1
  let gPayC := mustApply g1Life ⟨0⟩ (.suspend ps.id)
  let payCOk :=
    g1Life.hasGameStatePriorityAction ⟨0⟩ &&
    (gPayC.player ⟨0⟩).life == 1 &&
    (gPayC.zoneObjects .exile).any (fun o => o.name == "Phyrexian Suspend Test" && o.status.time == 2)
  -- 3. At 1 life with 0 mana and no untapped mana sources (tap Orrery): cannot suspend
  let orrB := namedPermanent gBase "Chromatic Orrery"
  let gBroke := (gBase.loseLife ⟨0⟩ 19).becomeTapped orrB
  let brokeRejected := !gBroke.hasGameStatePriorityAction ⟨0⟩ && !(gBroke.apply ⟨0⟩ (.suspend ps.id)).isOk
  -- 4. Paying colored Ward {U} using {C} with Chromatic Orrery in play
  let wardCre := fromOracle ["Ward Blue Bear", "{1}{U}", "Creature — Bear", "2/2", "Ward {U}"]
  let gW0 := addPermanent (addPermanent (addToHand ((withRedMana slzMain4 ⟨0⟩ 1).addMana ⟨0⟩ .colorless 1)
    shock ⟨0⟩) chromaticOrrery ⟨0⟩ ⟨0⟩) wardCre ⟨1⟩ ⟨1⟩
  let sh := handCardNamed gW0 ⟨0⟩ "Shock"
  let wb := namedPermanent gW0 "Ward Blue Bear"
  let gW1 := passBoth (mustApply (proposeTargeted gW0 ⟨0⟩ sh.id (.permanent wb.id)) ⟨0⟩ .pay)
  let gW2 := Idle.settle (mustApply gW1 ⟨0⟩ .payGeneric) 20
  let wardWithCOk := !onBattlefield gW2 "Ward Blue Bear"
  payLifeOk && payCOk && brokeRejected && wardWithCOk

/- Rulings 2482–2483 (`Cloud Key`):
Choose card type (artifact/creature/enchantment/instant/sorcery) as it enters; spells of
that type cost {1} less (generic only) while mana value is unchanged. -/
#guard
  let g0 := addToHand (addToHand (withGreenMana slzMain4 ⟨0⟩ 4) cloudKey ⟨0⟩) grizzlyBears ⟨0⟩
  let ck := handCardNamed g0 ⟨0⟩ "Cloud Key"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ck.id)) ⟨0⟩ .pay)
  -- Choose Creature (index 1 in #[.artifact, .creature, .enchantment, .instant, .sorcery])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 20
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  -- Grizzly Bears ({1}{G}) now costs only {G}!
  let g3 := mustApply g2 ⟨0⟩ (.cast bear.id)
  let reducedToG := g3.proposedSpell.get!.cost == ManaCost.ofColor .green
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 20
  reducedToG && onBattlefield g4 "Grizzly Bears"

/- Rulings 2484–2491 (`Clown Car`):
Cast for X=3 rolls 3 six-sided dice; every odd roll creates a 1/1 Clown Robot token and
every even roll puts a +1/+1 counter on Clown Car (so tokens + counters == 3!). -/
#guard
  let g0 := addToHand (withRedMana slzMain4 ⟨0⟩ 3) clownCar ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Clown Car"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let ccBf := namedPermanent g1 "Clown Car"
  let robots := (g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .clown && o.printed.isToken
  robots.size + ccBf.status.plusOnePlusOne == 3

/- Rulings 2492–2493 (`Darksteel Monolith`):
Once each turn you may pay {0} rather than the mana cost for a colorless spell you cast
from your hand; second colorless spell in the same turn cannot use {0}! -/
#guard
  let g0 := addPermanent (addToHand (addToHand slzMain4 solRing ⟨0⟩) eternityVessel ⟨0⟩)
    darksteelMonolith ⟨0⟩ ⟨0⟩
  let ev := handCardNamed g0 ⟨0⟩ "Eternity Vessel"
  -- Cast Eternity Vessel ({6}) for {0} via Darksteel Monolith!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ev.id)) ⟨0⟩ (.announceAlternativeCast true)) 20
  let firstFreeOk := onBattlefield g1 "Eternity Vessel"
  -- Second colorless spell (Sol Ring, {1}) cannot use Darksteel Monolith's {0} alt cost;
  -- it proposes with cost {1} (no alt-cost prompt) and reverses back to hand on .pay with 0 mana!
  let sr := handCardNamed g1 ⟨0⟩ "Sol Ring"
  let g2 := mustApply g1 ⟨0⟩ (.cast sr.id)
  let secondCosts1 := g2.proposedSpell.get!.cost == ManaCost.ofGeneric 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 10
  let secondReversed := !onBattlefield g3 "Sol Ring" && (g3.handObjects ⟨0⟩).any (·.name == "Sol Ring")
  firstFreeOk && secondCosts1 && secondReversed

/- Rulings 2494–2495 (`Eternity Vessel`):
Enters with charge counters equal to your life total (20); after losing 7 life (to 13),
playing a land triggers Landfall, making your life total become 20 (gaining 7 life). -/
#guard
  let g0 := addToHand (addToHand (withRedMana slzMain4 ⟨0⟩ 6) eternityVessel ⟨0⟩) mountain ⟨0⟩
  let ev := handCardNamed g0 ⟨0⟩ "Eternity Vessel"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ev.id)) ⟨0⟩ .pay) 20
  let evBf := namedPermanent g1 "Eternity Vessel"
  let counters20 := evBf.status.charge == 20
  let g2 := g1.loseLife ⟨0⟩ 7
  let mtn := handCardNamed g2 ⟨0⟩ "Mountain"
  -- Play Mountain -> Landfall trigger asks whether to set life to charge counters (accept)
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.playLand mtn.id))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
  counters20 && (g4.player ⟨0⟩).life == 20

/- Ruling 2497 (`Foundry Inspector`) & Rulings 2501–2503 (`Mycosynth Golem`):
Foundry Inspector reduces X-cost artifact spell after X is chosen; Mycosynth Golem grants
affinity for artifacts to artifact creature spells on the stack. -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain4 ⟨0⟩ 3) clownCar ⟨0⟩)
    foundryInspector ⟨0⟩ ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Clown Car"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseX 4)
  -- X=4 reduced by {1} -> {3}
  let fiOk := g1.proposedSpell.get!.cost.genericCount == 3
  -- Mycosynth Golem: with 3 artifacts on board (Mycosynth Golem + Sol Ring + Ornithopter),
  -- Foundry Inspector ({3}) costs {0}!
  let gMg := addPermanent (addPermanent (addPermanent (addToHand slzMain4 foundryInspector ⟨0⟩)
    mycosynthGolem ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ornithopter ⟨0⟩ ⟨0⟩
  let fiCard := handCardNamed gMg ⟨0⟩ "Foundry Inspector"
  let gMg1 := Idle.settle (mustApply gMg ⟨0⟩ (.cast fiCard.id)) 20
  fiOk && onBattlefield gMg1 "Foundry Inspector"

/- Rulings 2504–2509 (`Panoptic Mirror`):
Imprint exiles an instant/sorcery with MV X from hand; at beginning of your upkeep,
you may copy a card exiled with Panoptic Mirror and cast the copy without paying its mana cost! -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain4 ⟨0⟩ 2) lightningBolt ⟨0⟩)
    panopticMirror ⟨0⟩ ⟨0⟩
  let pm := namedPermanent g0 "Panoptic Mirror"
  -- Activate {X}, {T} with X=1 to imprint Lightning Bolt (MV 1; unique matching card in hand)
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pm.id 0)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  let imprintedOk := (g3.zoneObjects .exile).any (·.name == "Lightning Bolt")
  -- Advance to P0's next upkeep -> Panoptic Mirror triggers!
  let gUp := passBoth (skipTo (skipTo (skipTo g3 .upkeep 60) .precombatMain 60) .upkeep 60)
  -- Accept copying the imprinted Lightning Bolt, then accept casting the copy targeting P1
  let gCopy := mustApply gUp ⟨0⟩ .accept
  let gCast := mustApply gCopy ⟨0⟩ .accept
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 30
  imprintedOk && (gDone.player ⟨1⟩).life == 17 &&
    (gDone.zoneObjects .exile).any (·.name == "Lightning Bolt")

/- Ruling 2513 (`Ward of Bones`):
Each opponent who controls more lands/creatures than you can't play land/creature cards. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent slzMain4 wardOfBones ⟨0⟩ ⟨0⟩)
    mountain ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .precombatMain 60
  let g1 := addToHand (addToHand (withGreenMana g1 ⟨1⟩ 3) forest ⟨1⟩) grizzlyBears ⟨1⟩
  let fr := handCardNamed g1 ⟨1⟩ "Forest"
  let bear := handCardNamed g1 ⟨1⟩ "Grizzly Bears"
  -- P1 controls 1 land & 1 creature vs P0's 0 -> P1 cannot play lands OR cast creatures!
  !(g1.apply ⟨1⟩ (.playLand fr.id)).isOk && !(g1.apply ⟨1⟩ (.cast bear.id)).isOk

/- Rulings 2514–2517 (`Urborg, Tomb of Yawgmoth`):
Urborg makes every land on the battlefield a Swamp in addition to its other types
(gaining {T}: Add {B}); when Blood Moon / Magus of the Moon removes Urborg's abilities
(CR 613.8 dependency), Urborg does NOT turn lands into Swamps regardless of timestamps! -/
#guard
  let g0 := addPermanent (addPermanent slzMain4 urborgTombOfYawgmoth ⟨0⟩ ⟨0⟩) plains ⟨1⟩ ⟨1⟩
  let pl := namedPermanent g0 "Plains"
  let urbOk := g0.hasSubtype pl .swamp && g0.hasSubtype pl .plains &&
    (g0.manaAbilityDefs pl).any (fun d => d.output == .fixed #[.colored .black]) &&
    (g0.manaAbilityDefs pl).any (fun d => d.output == .fixed #[.colored .white])
  -- Add Blood Moon (nonbasic lands are Mountains, losing abilities) -> CR 613.8 dependency:
  -- Blood Moon applies before Urborg, stripping Urborg's static ability, so Plains is NOT a Swamp!
  let bloodMoon := fromOracle ["Blood Moon", "{2}{R}", "Enchantment", "Nonbasic lands are Mountains."]
  let gBm := addPermanent g0 bloodMoon ⟨0⟩ ⟨0⟩
  let plBm := namedPermanent gBm "Plains"
  let urbBm := namedPermanent gBm "Urborg, Tomb of Yawgmoth"
  let depOk := !gBm.hasSubtype plBm .swamp && gBm.hasSubtype urbBm .mountain &&
    !gBm.hasSubtype urbBm .swamp
  urbOk && depOk

/- Shared Suspend ruling (`Mox Tantalite`):
Cannot be cast from hand (no mana cost), can be suspended for {0} with 3 time counters! -/
#guard
  let g0 := addToHand slzMain4 moxTantalite ⟨0⟩
  let mt := handCardNamed g0 ⟨0⟩ "Mox Tantalite"
  let cantCast := !(g0.apply ⟨0⟩ (.cast mt.id)).isOk
  let g1 := mustApply g0 ⟨0⟩ (.suspend mt.id)
  let suspended := (g1.zoneObjects .exile).any fun o =>
    o.name == "Mox Tantalite" && o.status.time == 3
  cantCast && suspended


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2322, "at least +1/+1"),
  (2323, "counted only once"),
  (2324, "still control Auras"),
  (2325, "put into their owners' graveyards"),
  (2326, "front face up"),
  (2327, "indestructible"),
  (2328, "supertype basic"),
  (2329, "intervening 'if' clause"),
  (2330, "shuffle your library"),
  (2331, "go to the graveyard rather than"),
  (2332, "doesn't target"),
  (2333, "printed on the original creature"),
  (2334, "token"),
  (2335, "copying something else"),
  (2336, "enters abilities"),
  (2337, "already on the battlefield"),
  (2338, "0/0 Shapeshifter"),
  (2339, "mana value is 8"),
  (2340, "generic mana"),
  (2341, "flashback"),
  (2342, "different card types"),
  (2343, "land type Island"),
  (2344, "entered the battlefield after High Tide"),
  (2345, "lose all abilities"),
  (2346, "continue to be legendary"),
  (2347, "only for {C}"),
  (2348, "loyalty ability"),
  (2349, "illegally attached"),
  (2350, "won't lose"),
  (2351, "immediately over"),
  (2352, "value chosen for it"),
  (2353, "mana value is 1"),
  (2354, "evoke triggered ability"),
  (2355, "put into your graveyard"),
  (2356, "removed from your graveyard"),
  (2357, "no Treasure tokens"),
  (2358, "still create two Treasure tokens"),
  (2359, "separate expenditure"),
  (2360, "not \"tapped for mana\""),
  (2361, "mana abilities"),
  (2362, "Morph"),
  (2363, "once a turn"),
  (2364, "multiple creatures"),
  (2365, "only activated abilities"),
  (2366, "don't control"),
  (2367, "this permanent"),
  (2368, "unattach"),
  (2369, "colon"),
  (2370, "won't draw a card"),
  (2371, "top two cards"),
  (2372, "target a creature card in a graveyard"),
  (2373, "isn't on the battlefield"),
  (2374, "shroud"),
  (2375, "protection from black"),
  (2376, "can't be attached to anything other than it"),
  (2377, "in your graveyard"),
  (2378, "Two-Headed Giant"),
  (2379, "any Food artifact"),
  (2380, "creatures and planeswalkers"),
  (2381, "can't choose to lose 5 life"),
  (2382, "adding its power and toughness"),
  (2383, "must choose five cards"),
  (2384, "fewer than five cards"),
  (2385, "indestructible"),
  (2386, "last existed on the battlefield"),
  (2387, "X is 0"),
  (2388, "also an artifact"),
  (2389, "don't count toward your devotion"),
  (2390, "still control the Aura"),
  (2391, "total amount of life lost"),
  (2392, "redirected"),
  (2393, "targeted by the deflected spell"),
  (2394, "only targets the spell"),
  (2395, "any other spell on the stack"),
  (2396, "target itself"),
  (2397, "target this spell"),
  (2398, "does not change the target"),
  (2399, "single target"),
  (2400, "on resolution"),
  (2401, "must change the target if possible"),
  (2402, "targets multiple things"),
  (2403, "not an optional ability"),
  (2404, "nonlethal damage"),
  (2405, "dealt any damage"),
  (2406, "same time"),
  (2407, "X is considered to be 0"),
  (2408, "doesn't deal damage"),
  (2409, "loop"),
  (2410, "separate life-gaining event"),
  (2411, "one event"),
  (2412, "timestamp"),
  (2413, "additional cost"),
  (2414, "can't regenerate"),
  (2415, "do not go to the graveyard"),
  (2416, "total cost of {7}{R}"),
  (2417, "zero targets"),
  (2418, "as Fireball resolves"),
  (2419, "greater than X"),
  (2420, "normal timing rules"),
  (2421, "remain in exile"),
  (2422, "all zones"),
  (2423, "once for each creature that attacks"),
  (2424, "option to pay {3}"),
  (2425, "declare attackers step"),
  (2426, "put on the stack first"),
  (2427, "multiplayer game"),
  (2428, "defending player"),
  (2429, "isn't a mana ability"),
  (2430, "shares a creature type with itself"),
  (2431, "five {C}"),
  (2432, "mode can't be changed"),
  (2433, "only on resolution"),
  (2434, "at least 1 damage"),
  (2435, "divide the damage as you cast"),
  (2436, "additional cost"),
  (2437, "before you begin paying costs"),
  (2438, "won't have any targets"),
  (2439, "hexproof"),
  (2440, "mana value of the spell remains unchanged"),
  (2441, "without paying its mana cost"),
  (2442, "4, 7, 7, and 7"),
  (2443, "aren't cast"),
  (2444, "countered"),
  (2445, "individually"),
  (2446, "countered by anything that can counter a triggered ability"),
  (2447, "new targets"),
  (2448, "Reach"),
  (2449, "alternative cost of Invigorate"),
  (2450, "can't gain life"),
  (2451, "any card draw"),
  (2452, "not drawing a card"),
  (2453, "multiple dredge abilities"),
  (2454, "enough cards in your library"),
  (2455, "can't take any actions"),
  (2456, "one at a time"),
  (2457, "indestructible"),
  (2458, "no rules text at all"),
  (2459, "give any creatures an ability"),
  (2460, "Auras and Equipment"),
  (2461, "split damage assignment"),
  (2462, "equal to the number it already has"),
  (2463, "not an ability of the land"),
  (2464, "subtypes Mountain and Plains"),
  (2465, "all players"),
  (2466, "Gatherer"),
  (2467, "become tokens"),
  (2468, "choose that card name again"),
  (2469, "keeps track of card names chosen for itself"),
  (2470, "pay the costs"),
  (2471, "won't do anything"),
  (2472, "printed on the original creature"),
  (2473, "token"),
  (2474, "copying something else"),
  (2475, "exiled"),
  (2476, "cleanup step"),
  (2477, "next turn at the beginning of the end step"),
  (2478, "won't trigger again next turn"),
  (2479, "Connive X"),
  (2480, "Leader, Super-Genius"),
  (2481, "at most five cards"),
  (2482, "generic mana"),
  (2483, "Cloud Key"),
  (2484, "large number"),
  (2485, "Clown Robot"),
  (2486, "six-sided die"),
  (2487, "whenever you roll a die"),
  (2488, "tell you to roll a die"),
  (2489, "modify the result"),
  (2490, "rerolled"),
  (2491, "0 or 7"),
  (2492, "timing rules"),
  (2493, "alternative cost of {0}"),
  (2494, "charge counters"),
  (2495, "gain or lose the necessary amount of life"),
  (2496, "Two-Headed Giant"),
  (2497, "choose the value for X first"),
  (2498, "locked in"),
  (2499, "must find three cards"),
  (2500, "become unblocked"),
  (2501, "put onto the stack"),
  (2502, "locked in"),
  (2503, "cumulative"),
  (2504, "Exile zone"),
  (2505, "X is 0"),
  (2506, "only once each upkeep"),
  (2507, "in response to the upkeep-triggered ability"),
  (2508, "mana value equal to X"),
  (2509, "both optional"),
  (2510, "split card"),
  (2511, "in response to its first ability"),
  (2512, "leaves the battlefield"),
  (2513, "can't play land cards"),
  (2514, "not on the battlefield"),
  (2515, "Land cards not on the battlefield"),
  (2516, "{T}: Add {B}"),
  (2517, "Magus of the Moon")
] == none

end Mtg.Engine.SlzRulingTests.Part4
end
