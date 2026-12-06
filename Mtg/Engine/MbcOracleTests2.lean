import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Mystery Booster Commander Edition (MBC) judge rulings (part 1)

Live `Game` checks for official Gatherer Oracle rulings `1778–1828` on MBC cards
(`Ekthi, Contaminator Priest` through `Thomil, the Destroyer`), tagged with
their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbcRulingTests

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

end Mtg.Engine.MbcRulingTests
