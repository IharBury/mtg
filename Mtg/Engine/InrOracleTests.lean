import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Innistrad Remastered (INR) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Innistrad Remastered* (INR) is
recorded in `uniqueOracleRulings`. Full INR catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover INR's core mechanics and
official rulings:
- **Madness (`CR 702.35a`)** (`6871`, `6880`, `6912`, `6928`, `6945`, `7017`, `7029`, `7030`):
  - Discarding a card with madness exiles it (counts as discarded, not in graveyard); madness trigger casts it ignoring sorcery timing (`Alchemist's Greeting`, `Fiery Temper`) or puts it into graveyard on decline.
  - `Falkenrath Gorger`: grants madness equal to mana cost to other Vampire cards (not itself when discarded), and cast permission persists if Gorger leaves before the trigger resolves.
- **Emerge (`CR 702.119a`)** (`6876`, `6916`, `6925`, `7014`):
  - `Abundant Maw` & `Elder Deep-Fiend`: sacrifices a creature to reduce generic mana of emerge cost by its mana value while preserving colored mana requirements.
- **Disturb (`CR 702.146a`)** (`6865`, `6881`, `6920`):
  - `Lunarch Veteran // Luminous Phantom`: cast transformed from graveyard for disturb cost, enters back-face up, and exiles instead of going to graveyard from anywhere (battlefield or countered on stack).
- **Soulbond (`CR 702.95`)** (`7011`):
  - `Deadeye Navigator`: pairs on ETB, grants flicker ability, breaks pairing immediately on exile, and re-triggers soulbond on return.
- **Exploit (`CR 702.110`)**:
  - `Overcharged Amalgam`: may sacrifice itself or another creature on ETB to counter a target spell or ability.
- **Splice onto Arcane (`CR 702.47a`)** (`6870`):
  - `Through the Breach`: cannot splice onto itself, can splice a second copy in hand onto the spell on the stack while keeping the spliced card in hand.
- **Escalate discard (`CR 702.120a`)** (`7029`):
  - `Collective Brutality`: discarding a madness card for escalate resolves the madness trigger before `Collective Brutality` resolves.
- **Siege Battles (`CR 310.12`)** (`6866`–`6869`, `6897`, `6902`, `6919`, `6963`):
  - `Invasion of Innistrad // Deluge of the Dead`: enters with 5 defense counters and opponent protector, takes damage from spells and combat, exiles and casts transformed on defeat, cannot attack/block, and 0-defense SBA without trigger sends to graveyard.
- **Meld (`CR 701.42 / 713`)**:
  - `Bruna, the Fading Light` + `Gisela, the Broken Blade` → `Brisela, Voice of Nightmares`;
  - `Graf Rats` + `Midnight Scavengers` → `Chittering Host`;
  - `Hanweir Battlements` + `Hanweir Garrison` → `Hanweir, the Writhing Township`.
- **Emrakul, the Promised End** (`7005`), **Liliana of the Veil** (`6878`), **Garruk Relentless** (`6934`),
  **Sigarda, Host of Herons** + **Killing Wave** (`6879`, `6898`, `7012`), **Vexing Devil** (`6896`),
  **Triskaidekaphobia** (`7016`), **Summary Dismissal**, **Soul Separator** (`6884`, `6889`),
  **Delver of Secrets**, **Wedding Announcement**, **Werewolves** (`Huntmaster of the Fells`, `Mayor of Avabruck` `6872`),
  **Cultivator Colossus**, **Tamiyo, Field Researcher** (`6955`), **Hermit Druid** (`7037`), and **Edgar Markov** (`6923`).
-/

namespace Mtg.Engine.InrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8707
#guard uniqueInrOracleRulingCount == 495
#guard uniqueInrOracleRulings.all (fun r => (inrRuling r.id).id == r.id)
#guard uniqueInrOracleRulings.all (fun r => r.sets.any (· == "inr"))
#guard (uniqueInrOracleRulings.filter (fun r => r.id ≥ 6865)).size == 364

end Mtg.Engine.InrRulingTests.Part1

namespace Mtg.Engine.InrRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def inrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def addLoyalty (g : Game) (name : String) (n : Nat) : Game :=
  g.addCounters (namedPermanent g name) .loyalty n

/-! ## Madness (`CR 702.35a`): `Fiery Temper`, `Alchemist's Greeting`, `Falkenrath Gorger` (`6871`, `6880`, `6912`, `6928`, `6945`, `7017`, `7029`, `7030`) -/

#guard
  -- 6871, 6880, 7017, 7030: Discarding Fiery Temper via Liliana of the Veil +1 exiles it into madness.
  -- Accepting madness casts Fiery Temper for {R} targeting P1 (20 -> 17) and puts it into GY on resolution!
  -- Declining madness puts Fiery Temper from exile into owner's graveyard.
  let g0 := addLoyalty (addPermanent inrMain lilianaOfTheVeil ⟨0⟩ ⟨0⟩) "Liliana of the Veil" 3
  let g0 := withRedMana (addToHand g0 fieryTemper ⟨0⟩) ⟨0⟩ 1
  let lili := namedPermanent g0 "Liliana of the Veil"
  let ft := handCardNamed g0 ⟨0⟩ "Fiery Temper"
  let gDisc := skipUntilPending (mustApply g0 ⟨0⟩ (.activate lili.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gEx := mustApply gDisc ⟨0⟩ (.choosePermanents #[ft.id])
  -- Immediately exiled (not in GY!) while Liliana's ability finishes
  let exiledBeforeTrigger := inExile gEx "Fiery Temper" && !inGraveyard gEx ⟨0⟩ "Fiery Temper"
  -- Madness trigger resolves -> cast choice
  let gMad := skipUntilPending gEx (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  -- Branch A: cast Fiery Temper for {R} targeting P1!
  let gCast := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let castOk := (gRes.player ⟨1⟩).life == 17 && inGraveyard gRes ⟨0⟩ "Fiery Temper"
  -- Branch B: decline madness -> moves from exile to P0's graveyard!
  let gDec := Idle.settle (mustApply gMad ⟨0⟩ .decline) 40
  let decOk := (gDec.player ⟨1⟩).life == 20 && inGraveyard gDec ⟨0⟩ "Fiery Temper" && !inExile gDec "Fiery Temper"
  exiledBeforeTrigger && castOk && decOk

#guard
  -- 6912: Casting a sorcery (`Alchemist's Greeting`) with madness ignores sorcery timing (works during P1's turn!).
  let gP1 := emptyHand (emptyHand (skipToNextTurnMain inrMain ⟨1⟩ 140) ⟨0⟩) ⟨1⟩
  let g0 := addPermanent (addPermanent (addToHand gP1 alchemistsGreeting ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    (Catalog.card "Blood" #[.artifact] ManaCost.empty #[.blood]
      "{1}, {T}, Discard a card, Sacrifice this token: Draw a card." (isToken := true)) ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToLibraryTop g0 plains ⟨0⟩) ⟨0⟩ 3
  let blood := namedPermanent g0 "Blood"
  let ag := handCardNamed g0 ⟨0⟩ "Alchemist's Greeting"
  let giant := namedPermanent g0 "Hill Giant"
  -- Activate Blood token during P1's turn (after P1 passes priority), discarding sorcery Alchemist's Greeting
  let gAct := mustApply (mustApply g0 ⟨1⟩ .pass) ⟨0⟩ (.activate blood.id 0)
  let gPaid := mustApply gAct ⟨0⟩ .pay
  let gDisc := mustApply gPaid ⟨0⟩ (.discard ag.id)
  -- Madness trigger resolves during P1's turn and casts sorcery Alchemist's Greeting for {1}{R}, killing 3/3 Hill Giant!
  let gMad := skipUntilPending gDisc (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let gCast := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply (mustApply gCast ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  !onBattlefield gRes "Hill Giant" && inGraveyard gRes ⟨0⟩ "Alchemist's Greeting"

#guard
  -- 6928, 6945: Falkenrath Gorger gives Vampire creature cards in hand madness equal to mana cost,
  -- does NOT give itself madness when discarded, and persists even if Gorger dies before the madness trigger resolves!
  let g0 := addLoyalty (addPermanent inrMain lilianaOfTheVeil ⟨0⟩ ⟨0⟩) "Liliana of the Veil" 3
  let g0 := addPermanent (addToHand g0 bloodtitheHarvester ⟨0⟩) falkenrathGorger ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 2) ⟨0⟩ 2
  let lili := namedPermanent g0 "Liliana of the Veil"
  let bth := handCardNamed g0 ⟨0⟩ "Bloodtithe Harvester"
  let gDisc := skipUntilPending (mustApply g0 ⟨0⟩ (.activate lili.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gEx := mustApply gDisc ⟨0⟩ (.choosePermanents #[bth.id])
  -- Remove Falkenrath Gorger from battlefield BEFORE madness trigger resolves!
  let fg := namedPermanent gEx "Falkenrath Gorger"
  let (gNoFg, _) := gEx.move fg.id (.graveyard ⟨0⟩) none
  let gMad := skipUntilPending gNoFg (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let gCast := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply gCast ⟨0⟩ .pay) 40
  let persistedOk := onBattlefield gRes "Bloodtithe Harvester"
  -- 6928: Discarding Falkenrath Gorger itself (when none on battlefield) does NOT exile it for madness.
  let gSelf := addLoyalty (addPermanent (addToHand inrMain falkenrathGorger ⟨0⟩) lilianaOfTheVeil ⟨0⟩ ⟨0⟩) "Liliana of the Veil" 3
  let lili2 := namedPermanent gSelf "Liliana of the Veil"
  let fgHand := handCardNamed gSelf ⟨0⟩ "Falkenrath Gorger"
  let gSelfDisc := skipUntilPending (mustApply gSelf ⟨0⟩ (.activate lili2.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gSelfRes := Idle.settle (mustApply gSelfDisc ⟨0⟩ (.choosePermanents #[fgHand.id])) 40
  persistedOk && inGraveyard gSelfRes ⟨0⟩ "Falkenrath Gorger" && !inExile gSelfRes "Falkenrath Gorger"

/-! ## Emerge (`CR 702.119a`): `Abundant Maw`, `Elder Deep-Fiend` (`6876`, `6916`, `6925`, `7014`) -/

#guard
  -- 6876, 6916, 6925: Abundant Maw ({8}, Emerge {6}{B}) sacrificing Hill Giant (MV 4) reduces {6}{B} to {2}{B},
  -- cannot reduce colored {B}, sacrifices Hill Giant on payment, and cast trigger drains P1 for 3!
  let g0 := addPermanent (addToHand inrMain abundantMaw ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 3 -- exact {2}{B} (can't pay {8} normally!)
  let maw := handCardNamed g0 ⟨0⟩ "Abundant Maw"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply g0 ⟨0⟩ (.cast maw.id)
  let gAlt := mustApply gCast ⟨0⟩ (.announceAlternativeCast true)
  let gSac := mustApply gAlt ⟨0⟩ (.choosePermanents #[giant.id])
  let gPaid := mustApply gSac ⟨0⟩ .pay
  -- Cast trigger ("When you cast this spell, target opponent loses 3 life and you gain 3 life") targets P1
  let gTgt := skipUntilPending gPaid (fun | .chooseTargets .. => true | _ => false) 20
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- Also verify colored {B} cannot be reduced (6916): 10 colorless mana with Hill Giant (MV 4) still needs {B}
  -- so paying reverses the cast back to hand (CR 734.1)!
  let gNoB := (addPermanent (addToHand inrMain abundantMaw ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 10
  let maw2 := handCardNamed gNoB ⟨0⟩ "Abundant Maw"
  let giant2 := namedPermanent gNoB "Hill Giant"
  let gNoBCast := mustApply (mustApply (mustApply gNoB ⟨0⟩ (.cast maw2.id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.choosePermanents #[giant2.id])
  let gNoBReversed := mustApply gNoBCast ⟨0⟩ .pay
  let cantPayWithoutB := inHand gNoBReversed ⟨0⟩ "Abundant Maw" && onBattlefield gNoBReversed "Hill Giant" &&
    !onBattlefield gNoBReversed "Abundant Maw"
  onBattlefield gRes "Abundant Maw" && !onBattlefield gRes "Hill Giant" &&
    (gRes.player ⟨1⟩).life == 17 && (gRes.player ⟨0⟩).life == 23 && cantPayWithoutB

/-! ## Disturb (`CR 702.146a`): `Lunarch Veteran // Luminous Phantom` (`6865`, `6881`, `6920`) -/

#guard
  -- 6865, 6881, 6920: Lunarch Veteran cast from graveyard via Disturb {1}{W} enters transformed
  -- as Luminous Phantom (1/1 flying Spirit Cleric). If Luminous Phantom would die, it is exiled instead!
  -- And if a disturbed spell is countered on the stack, it is also exiled instead of going to graveyard!
  let g0 := withWhiteMana (addToGraveyard inrMain lunarchVeteran ⟨0⟩) ⟨0⟩ 2
  let lv := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lunarch Veteran")).get!
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast lv.id)) ⟨0⟩ .pay) 40
  let lp := namedPermanent gEtb "Luminous Phantom"
  let isBack := lp.status.transformed && gEtb.hasFlying lp && gEtb.power lp == 1 && gEtb.toughness lp == 1
  -- Kill Luminous Phantom with Shock -> exiled instead of graveyard!
  let gKill := mustApply (withRedMana (addToHand gEtb shock ⟨1⟩) ⟨1⟩ 1) ⟨0⟩ .pass
  let sh := handCardNamed gKill ⟨1⟩ "Shock"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gKill ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent lp.id))) ⟨1⟩ .pay) 40
  let bfExileOk := !onBattlefield gDead "Luminous Phantom" && inExile gDead "Lunarch Veteran" && !inGraveyard gDead ⟨0⟩ "Lunarch Veteran"
  -- Countering a disturbed spell on the stack ALSO exiles it!
  let gC0 := withBlueMana (withWhiteMana (addToHand (addToGraveyard inrMain lunarchVeteran ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ 2
  let lv2 := (gC0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lunarch Veteran")).get!
  let gOnStack := mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast lv2.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let cs := handCardNamed gOnStack ⟨1⟩ "Counterspell"
  let stackSpellId := (gOnStack.stack.back?).get!.objectId
  let gCountered := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card stackSpellId))) ⟨1⟩ .pay) 40
  isBack && bfExileOk && inExile gCountered "Lunarch Veteran" && !inGraveyard gCountered ⟨0⟩ "Lunarch Veteran"

/-! ## Soulbond (`CR 702.95`): `Deadeye Navigator` (`7011`) -/

#guard
  -- 7011: Deadeye Navigator enters and pairs with Grizzly Bears; both gain "{1}{U}: Exile this creature,
  -- then return it to the battlefield under your control." Flickering Bears breaks the pair immediately
  -- and returning Bears triggers Deadeye Navigator's soulbond so they can re-pair!
  let g0 := withBlueMana (addPermanent (addToHand inrMain deadeyeNavigator ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let dnCard := handCardNamed g0 ⟨0⟩ "Deadeye Navigator"
  let gEtb := mustApply (mustApply g0 ⟨0⟩ (.cast dnCard.id)) ⟨0⟩ .pay
  let gPairPrompt := skipUntilPending gEtb (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gPaired := Idle.settle (mustApply gPairPrompt ⟨0⟩ .accept) 40
  let bears := namedPermanent gPaired "Grizzly Bears"
  let dn := namedPermanent gPaired "Deadeye Navigator"
  let paired1 := bears.status.pairedWith == some dn.id && dn.status.pairedWith == some bears.id
  -- Activate granted flicker ability (index 0 on Grizzly Bears!) for {1}{U}
  let gFlicker := mustApply (mustApply gPaired ⟨0⟩ (.activate bears.id 0)) ⟨0⟩ .pay
  -- Bears returns -> Deadeye Navigator's soulbond triggers again -> accept re-pairing!
  let gRePair := skipUntilPending gFlicker (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gPaired2 := Idle.settle (mustApply gRePair ⟨0⟩ .accept) 40
  let bears2 := namedPermanent gPaired2 "Grizzly Bears"
  let dn2 := namedPermanent gPaired2 "Deadeye Navigator"
  -- Also verify CR 702.95a / 702.95e: simultaneous opponent control change of BOTH paired creatures
  -- immediately terminates `.isPaired` (even before SBA) and unpairs them on SBA!
  let gStolenPreSba :=
    let g1 := gPaired.changeControl (namedPermanent gPaired "Deadeye Navigator") ⟨1⟩
    g1.changeControl (namedPermanent g1 "Grizzly Bears") ⟨1⟩
  let preSbaNotPaired :=
    (gStolenPreSba.activatedAbilitiesOf (namedPermanent gStolenPreSba "Grizzly Bears")).isEmpty
  let gStolen := gStolenPreSba.receivePriority ⟨0⟩
  let bothUnpairedOnSteal :=
    preSbaNotPaired &&
    (namedPermanent gStolen "Deadeye Navigator").status.pairedWith.isNone &&
    (namedPermanent gStolen "Grizzly Bears").status.pairedWith.isNone &&
    (namedPermanent gStolen "Deadeye Navigator").status.pairedController.isNone &&
    (namedPermanent gStolen "Grizzly Bears").status.pairedController.isNone
  paired1 && bears2.id != bears.id &&
    bears2.status.pairedWith == some dn2.id && dn2.status.pairedWith == some bears2.id &&
    bothUnpairedOnSteal

/-! ## Exploit (`CR 702.110a–b`): `Overcharged Amalgam` -/

#guard
  -- CR 113.2c / 702.110a–b / 702.95a: Neither Exploit nor Soulbond has a redundancy clause, so
  -- multiple instances function independently (cumulative).
  MechanicKeyword.exploit.isCumulative && MechanicKeyword.soulbond.isCumulative &&
    KeywordAbility.add #[Keyword.exploit] Keyword.exploit == #[Keyword.exploit, Keyword.exploit] &&
    KeywordAbility.add #[Keyword.soulbond] Keyword.soulbond == #[Keyword.soulbond, Keyword.soulbond]

#guard
  -- Overcharged Amalgam: flash in response to Hill Giant, exploit itself (sacrifice on ETB)
  -- -> "When this creature exploits a creature" triggers and counters Hill Giant!
  let g0 := withBlueMana (withRedMana (addToHand (addToHand inrMain hillGiant ⟨0⟩) overchargedAmalgam ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let oa := handCardNamed gStack ⟨1⟩ "Overcharged Amalgam"
  let gOaCast := mustApply (mustApply gStack ⟨1⟩ (.cast oa.id)) ⟨1⟩ .pay
  -- Overcharged Amalgam resolves -> ETB exploit prompts to choose a creature to sacrifice (self!)
  let gExpPrompt := skipUntilPending gOaCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let oaBf := namedPermanent gExpPrompt "Overcharged Amalgam"
  let gSac := mustApply gExpPrompt ⟨1⟩ (.choosePermanents #[oaBf.id])
  -- "When this creature exploits a creature" triggers -> target Hill Giant on stack!
  let gTgt := skipUntilPending gSac (fun | .chooseTargets .. => true | _ => false) 30
  let hgStackId := (gTgt.stack.find? (fun s => (gTgt.findObject? s.objectId).any (·.printed.name == "Hill Giant"))).get!.objectId
  let gRes := Idle.settle (mustApply gTgt ⟨1⟩ (.target (.card hgStackId))) 40
  !onBattlefield gRes "Hill Giant" && inGraveyard gRes ⟨0⟩ "Hill Giant" &&
    inGraveyard gRes ⟨1⟩ "Overcharged Amalgam"

/-! ## Splice onto Arcane (`CR 702.47a`): `Through the Breach` (`6870`) -/

#guard
  -- 6870: A single Through the Breach cannot splice onto itself (no splice prompt).
  -- With TWO Through the Breaches in hand, casting the first lets you splice the second ({2}{R}{R}),
  -- keeping the spliced card in hand and executing both put-creature-from-hand effects!
  let g1 := withRedMana (addToHand inrMain throughTheBreach ⟨0⟩) ⟨0⟩ 10
  let ttb1 := handCardNamed g1 ⟨0⟩ "Through the Breach"
  let gCast1 := mustApply g1 ⟨0⟩ (.cast ttb1.id)
  let noSelfSplice := gCast1.pending == .activateManaAbilities ⟨0⟩
  -- Two copies + two creatures in hand -> splice copy 2 onto copy 1!
  let g2 := withRedMana (addToHand (addToHand (addToHand (addToHand inrMain throughTheBreach ⟨0⟩) throughTheBreach ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 9
  let ttbs := (g2.handObjects ⟨0⟩).filter (·.printed.name == "Through the Breach")
  let gCast2 := mustApply g2 ⟨0⟩ (.cast ttbs[0]!.id)
  -- Prompted to splice ttbs[1]! (mode 0 = splice candidate 0)
  let gSpliced := mustApply gCast2 ⟨0⟩ (.chooseMode 0)
  let gPaid := mustApply gSpliced ⟨0⟩ .pay
  -- First put-creature choice: Grizzly Bears; second (spliced) put-creature choice: Hill Giant!
  let gPut1 := skipUntilPending gPaid (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let bId := (handCardNamed gPut1 ⟨0⟩ "Grizzly Bears").id
  let gPut2 := skipUntilPending (mustApply gPut1 ⟨0⟩ (.choosePermanents #[bId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let hId := (handCardNamed gPut2 ⟨0⟩ "Hill Giant").id
  let gRes := Idle.settle (mustApply gPut2 ⟨0⟩ (.choosePermanents #[hId])) 40
  noSelfSplice && onBattlefield gRes "Grizzly Bears" && onBattlefield gRes "Hill Giant" &&
    inHand gRes ⟨0⟩ "Through the Breach" && inGraveyard gRes ⟨0⟩ "Through the Breach"

/-! ## Escalate Discard (`CR 702.120a`) + Madness (`7029`): `Collective Brutality` -/

#guard
  -- 7029: Casting Collective Brutality with 2 modes (mode 1: -2/-2 to Hill Giant, mode 2: drain 2)
  -- requires discarding 1 card for Escalate. Discarding Fiery Temper triggers Madness and resolves
  -- BEFORE Collective Brutality resolves (3 + 2 = 5 life lost by P1)!
  let g0 := withRedMana (withBlackMana (addPermanent (addToHand (addToHand inrMain collectiveBrutality ⟨0⟩) fieryTemper ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let cb := handCardNamed g0 ⟨0⟩ "Collective Brutality"
  let ft := handCardNamed g0 ⟨0⟩ "Fiery Temper"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply g0 ⟨0⟩ (.cast cb.id)
  -- Choose mode 1 (-2/-2), then mode 2 (drain 2), then done
  let gM1 := mustApply gCast ⟨0⟩ (.chooseMode 1)
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseMode 2)
  let gMDone := mustApply gM2 ⟨0⟩ .decline
  -- Choose Fiery Temper to discard for escalate
  let gDisc := mustApply gMDone ⟨0⟩ (.choosePermanents #[ft.id])
  -- Choose targets: mode 1 -> Grizzly Bears, mode 2 -> P1
  let gT1 := mustApply gDisc ⟨0⟩ (.target (.permanent bears.id))
  let gT2 := mustApply gT1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gPaid := mustApply gT2 ⟨0⟩ .pay
  -- Madness trigger resolves FIRST (while Collective Brutality is still on the stack!)
  let gMad := skipUntilPending gPaid (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 30
  let cbStillOnStack := gMad.stack.any (fun s => (gMad.findObject? s.objectId).any (·.printed.name == "Collective Brutality"))
  let gCastFt := mustApply gMad ⟨0⟩ .accept
  let gRes := Idle.settle (mustApply (mustApply gCastFt ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
  cbStillOnStack && !onBattlefield gRes "Grizzly Bears" &&
    (gRes.player ⟨1⟩).life == 15 && (gRes.player ⟨0⟩).life == 22

/-! ## Siege Battle (`CR 310.12`): `Invasion of Innistrad // Deluge of the Dead` (`6866`–`6869`, `6897`, `6902`, `6919`, `6963`) -/

#guard
  -- 6867, 6868, 6869, 6897, 6902, 6919, 6963:
  -- 1. Casting Invasion of Innistrad enters with 5 defense counters, P1 as protector, and gives opponent's creature -13/-13.
  -- 2. Dealing 5 damage (Lightning Bolt + Shock) removes all 5 defense counters -> defeated trigger exiles it
  --    and casts transformed Deluge of the Dead creating two 2/2 black Zombie tokens!
  -- 3. A battle with 0 defense counters and NO defeated trigger on the stack goes to graveyard via SBA (6963).
  let g0 := withRedMana (withBlackMana (addPermanent (addToHand (addToHand (addToHand inrMain invasionOfInnistrad ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) ⟨0⟩ 2
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent giant.id))) 40
  let battle := namedPermanent gEtb "Invasion of Innistrad"
  let etbOk := battle.status.counterCount .defense == 5 && battle.status.protector == some ⟨1⟩ &&
    !onBattlefield gEtb "Hill Giant" && !gEtb.canAttack battle && !gEtb.canBlock battle battle
  -- Cast Lightning Bolt (3 dmg -> 2 defense) then Shock (2 dmg -> 0 defense -> defeated -> cast Deluge of the Dead!)
  let bolt := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gAfterBolt := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent battle.id))) ⟨0⟩ .pay) 40
  let def2 := (namedPermanent gAfterBolt "Invasion of Innistrad").status.counterCount .defense == 2
  let sh := handCardNamed gAfterBolt ⟨0⟩ "Shock"
  let gAfterShock := mustApply (mustApply (mustApply gAfterBolt ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent battle.id))) ⟨0⟩ .pay
  let gCastBack := skipUntilPending gAfterShock (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let gDeluge := Idle.settle (mustApply gCastBack ⟨0⟩ .accept) 50
  let zombies := gDeluge.battlefield.filter fun o => o.printed.isToken && gDeluge.hasSubtype o .zombie
  let flipOk := onBattlefield gDeluge "Deluge of the Dead" && zombies.size == 2
  -- 6963: Battle placed directly on battlefield with 0 defense counters (no trigger) goes to graveyard via SBA!
  let gZero := addPermanent inrMain invasionOfInnistrad ⟨0⟩ ⟨0⟩
  let gZeroSba := Idle.settle (gZero.receivePriority ⟨0⟩) 20
  let sbaOk := !onBattlefield gZeroSba "Invasion of Innistrad" && inGraveyard gZeroSba ⟨0⟩ "Invasion of Innistrad"
  etbOk && def2 && flipOk && sbaOk

#guard
  -- CR 704.5v vs CR 704.5w & CR 310.9a:
  -- 1. Siege at 0 defense while ANY triggered ability of that Siege (e.g. ETB -13/-13, not just defeated)
  --    is on the stack stays on the battlefield (CR 704.5v), then moves to graveyard once the trigger leaves.
  -- 2. Non-Siege battle enters with its controller as protector (CR 310.9a) and at 0 defense goes to
  --    graveyard immediately even while its ETB triggered ability is still on the stack (CR 704.5w).
  let g0 := withBlackMana (addPermanent (addToHand inrMain invasionOfInnistrad ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gOnStack := mustApply gTgt ⟨0⟩ (.target (.permanent giant.id))
  -- Zero defense counters without queuing a defeated trigger (simulating defeated trigger already countered)
  -- while the ETB -13/-13 triggered ability is still on the stack!
  let bat := namedPermanent gOnStack "Invasion of Innistrad"
  let zeroDef (g : Game) (oid : ObjectId) : Game :=
    { g with objects := g.objects.map fun o =>
        if o.id == oid then { o with status := { o.status with counters := #[] } } else o }
  let gZeroWithEtb := (zeroDef gOnStack bat.id).receivePriority ⟨0⟩
  let siegeStaysWhileEtbOnStack :=
    onBattlefield gZeroWithEtb "Invasion of Innistrad" && !gZeroWithEtb.stack.isEmpty
  let gAfterEtb := Idle.settle gZeroWithEtb 40
  let siegeDiesAfterEtb :=
    !onBattlefield gAfterEtb "Invasion of Innistrad" && inGraveyard gAfterEtb ⟨0⟩ "Invasion of Innistrad"
  -- Non-Siege battle: ETB protector = controller (310.9a), 0 defense dies immediately even with ETB on stack (704.5w)!
  let plainBattle : CardDef :=
    fromOracle [
      "Plain Battle",
      "{2}",
      "Battle",
      "When Plain Battle enters, you gain 1 life.",
      "Defense: 3"
    ]
  let gNonSiege0 := withWhiteMana (addToHand inrMain plainBattle ⟨0⟩) ⟨0⟩ 2
  let pbCard := handCardNamed gNonSiege0 ⟨0⟩ "Plain Battle"
  let gPbStack := mustApply (mustApply gNonSiege0 ⟨0⟩ (.cast pbCard.id)) ⟨0⟩ .pay
  -- After Plain Battle resolves, its ETB gain-1-life trigger is on the stack!
  let gPbEntered := mustApply (mustApply gPbStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let pb := namedPermanent gPbEntered "Plain Battle"
  let nonSiegeProtOk := pb.status.protector == some ⟨0⟩ && !gPbEntered.stack.isEmpty
  let gPbZero := (zeroDef gPbEntered pb.id).receivePriority ⟨0⟩
  let nonSiegeDiesWithEtbOnStack :=
    !onBattlefield gPbZero "Plain Battle" && inGraveyard gPbZero ⟨0⟩ "Plain Battle" && !gPbZero.stack.isEmpty
  siegeStaysWhileEtbOnStack && siegeDiesAfterEtb && nonSiegeProtOk && nonSiegeDiesWithEtbOnStack

#guard
  -- CR 704.5x vs CR 704.5y:
  -- 1. Siege with missing/departed protector (`none`) while a creature is attacking it does NOT reassign
  --    protector during SBA (CR 704.5x waits while attacked); once not attacked, SBA assigns P1.
  -- 2. Siege with an illegal living protector (`some ⟨0⟩`, its own controller) while being attacked IS
  --    immediately reassigned to P1 (CR 704.5y has no "not being attacked" exception).
  let gBase := addPermanent (addPermanent inrMain invasionOfInnistrad ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bat0 := namedPermanent gBase "Invasion of Innistrad"
  let bear0 := namedPermanent gBase "Grizzly Bears"
  let gWithDef := gBase.addCounters bat0 .defense 5
  -- Mark Grizzly Bears as attacking `bat0`
  let setAtk (g : Game) (atk : Bool) : Game :=
    { g with objects := g.objects.map fun o =>
        if o.id == bear0.id then
          { o with status := { o.status with attackingTarget := if atk then some (.battle bat0.id) else none } }
        else o }
  let setProt (g : Game) (p? : Option PlayerId) : Game :=
    { g with objects := g.objects.map fun o =>
        if o.id == bat0.id then { o with status := { o.status with protector := p? } } else o }
  -- Case 1 (704.5x): protector = none + being attacked -> waits (still none)!
  let gXAttacked := (setProt (setAtk gWithDef true) none).receivePriority ⟨0⟩
  let xWaits := (namedPermanent gXAttacked "Invasion of Innistrad").status.protector == none
  -- Once not attacked -> assigns living opponent P1!
  let gXIdle := (setAtk gXAttacked false).receivePriority ⟨0⟩
  let xAssigns := (namedPermanent gXIdle "Invasion of Innistrad").status.protector == some ⟨1⟩
  -- Case 2 (704.5y): illegal living protector (P0 = controller) + being attacked -> immediately reassigned to P1!
  let gYAttacked := (setProt (setAtk gWithDef true) (some ⟨0⟩)).receivePriority ⟨0⟩
  let yReassignsImmediately := (namedPermanent gYAttacked "Invasion of Innistrad").status.protector == some ⟨1⟩
  xWaits && xAssigns && yReassignsImmediately

#guard
  -- CR 310.9b–d / 508.5 / 509.1a: Attacking your own Siege (controller P0, protector P1) makes P1
  -- (its protector, NOT controller P0) the defending player so P1 is queued to declare blockers
  -- and can block with P1's creatures; unblocked combat damage removes defense counters; and
  -- LKI `defendingPlayerOfStatus` retains protector P1 if the Siege leaves the battlefield mid-combat.
  let g0 := withBlackMana (readyBf (addPermanent (addPermanent (addToHand inrMain invasionOfInnistrad ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)) ⟨0⟩ 4
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let bears0 := namedPermanent g0 "Grizzly Bears"
  -- Put a second dummy creature on P1's side for Invasion ETB -13/-13 so Grizzly Bears survives to block!
  let g0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let victim := (g0.permanentsOf ⟨1⟩).find? (fun o => o.id != bears0.id) |>.get!
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent victim.id))) 40
  let bat := namedPermanent gEtb "Invasion of Innistrad"
  let giant := namedPermanent gEtb "Hill Giant"
  let gAtk := skipToPending gEtb .declareAttackers 40
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] none #[] #[some bat.id] #[])
  let defPlayerOk :=
    gDecl.defendingPlayerOf (namedPermanent gDecl "Hill Giant") == ⟨1⟩ &&
    gDecl.defendingPlayers == #[⟨1⟩]
  -- LKI check: removing the Siege from the battlefield still resolves `defendingPlayerOfStatus` to P1 via `EventObject.protector`!
  let (gLki, _) := gDecl.move bat.id (.graveyard ⟨0⟩) none
  let lkiDefOk := gLki.defendingPlayerOfStatus (namedPermanent gLki "Hill Giant").status == some ⟨1⟩
  -- Advance to Declare Blockers: protector P1 MUST be queued (NOT skipped)!
  let gBlk := skipToPending gDecl .declareBlockers 40
  let blkQueueOk := gBlk.blockersQueue == #[⟨1⟩]
  let blocker := namedPermanent gBlk "Grizzly Bears"
  -- Branch A: P1 blocks Hill Giant with Grizzly Bears -> Battle keeps all 5 defense counters!
  let gBlocked := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(blocker.id, giant.id)])) .postcombatMain 60
  let blockedOk :=
    (namedPermanent gBlocked "Invasion of Innistrad").status.counterCount .defense == 5 &&
    !onBattlefield gBlocked "Grizzly Bears"
  -- Branch B: P1 declines to block -> Hill Giant (3/3) deals 3 combat damage to Battle (5 -> 2 defense)!
  let gUnblocked := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[])) .postcombatMain 60
  let unblockedOk :=
    (namedPermanent gUnblocked "Invasion of Innistrad").status.counterCount .defense == 2
  defPlayerOk && lkiDefOk && blkQueueOk && blockedOk && unblockedOk

#guard
  -- CR 310.9d / 506.4c (second sentence) / 508.5 / 608.2h:
  -- `PlayerExpr.defendingPlayer` (`departedAttackTargetDefending`) preserves the Siege's protector P1
  -- (NOT controller P0!) when an attacking creature leaves combat while the Siege is still live,
  -- including if the Siege leaves the battlefield afterward (via LKI `EventObject.protector`),
  -- yields no defending player if the Siege left combat BEFORE the attacker departed, keeps
  -- the active player if they later become protector (no `isLivingOpponentOf` filter), and falls
  -- back to controller (live and LKI) when a battle's `protector` is `none`.
  let afflictCreature : CardDef :=
    fromOracle [
      "Afflict Siege Tester",
      "{1}{B}",
      "Creature — Zombie",
      "2/2",
      "Afflict 2"
    ]
  let g0 := withBlackMana (readyBf (addPermanent (addPermanent (addPermanent (addToHand (addToHand inrMain invasionOfInnistrad ⟨0⟩) shock ⟨0⟩) afflictCreature ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)) ⟨0⟩ 4
  let inv := handCardNamed g0 ⟨0⟩ "Invasion of Innistrad"
  let bears := (g0.permanentsOf ⟨1⟩).filter (·.name == "Grizzly Bears")
  let blockerId := bears[0]!.id
  let victimId := bears[1]!.id
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent victimId))) 40
  let bat := namedPermanent gEtb "Invasion of Innistrad"
  let atk := namedPermanent gEtb "Afflict Siege Tester"
  let shockCard := handCardNamed gEtb ⟨0⟩ "Shock"
  let gAtk := skipToPending gEtb .declareAttackers 40
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[atk.id] none #[] #[some bat.id] #[])
  let gBlk := skipToPending gDecl .declareBlockers 40
  let gAfflictOnStack := withRedMana (mustApply gBlk ⟨1⟩ (.declareBlockers #[(blockerId, atk.id)])) ⟨0⟩ 2
  -- 1. Live attacker + live Siege -> Afflict 2 makes protector P1 lose 2 life (not controller P0).
  let gLive := Idle.settle gAfflictOnStack 40
  let liveOk :=
    (gLive.player ⟨1⟩).life == 18 && (gLive.player ⟨0⟩).life == 20
  -- 2. Attacker dies to Shock while Siege stays on battlefield -> departedAttackTargetDefending
  --    reads Siege's live `status.protector` (P1, not controller P0) -> P1 loses 2 life.
  let gShockCast := mustApply (mustApply (mustApply gAfflictOnStack ⟨0⟩ (.cast shockCard.id)) ⟨0⟩ (.target (.permanent atk.id))) ⟨0⟩ .pay
  let gShockDone := mustApply (mustApply gShockCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gAtkDiedLiveSiege := Idle.settle gShockDone 40
  let atkLeftLiveSiegeOk :=
    !onBattlefield gAtkDiedLiveSiege "Afflict Siege Tester" &&
    onBattlefield gAtkDiedLiveSiege "Invasion of Innistrad" &&
    (gAtkDiedLiveSiege.player ⟨1⟩).life == 18 &&
    (gAtkDiedLiveSiege.player ⟨0⟩).life == 20
  -- 3. Attacker dies FIRST while Siege is live, THEN Siege leaves before Afflict 2 resolves ->
  --    departedAttackTargetDefending reads LKI `EventObject.protector` (P1, not controller P0) -> P1 loses 2 life.
  let (gThenSiegeLeft, _) := gShockDone.move bat.id (.graveyard ⟨0⟩) none
  let gBothLeft := Idle.settle gThenSiegeLeft 40
  let atkThenSiegeLeftOk :=
    !onBattlefield gBothLeft "Afflict Siege Tester" &&
    !onBattlefield gBothLeft "Invasion of Innistrad" &&
    (gBothLeft.player ⟨1⟩).life == 18 &&
    (gBothLeft.player ⟨0⟩).life == 20
  -- 4. Siege leaves FIRST (earlier batch), THEN attacker dies -> CR 506.4c already ended the attack
  --    before attacker departure -> no defending player -> both P0 and P1 stay at 20 life.
  let (gSiegeFirst, _) := gAfflictOnStack.move bat.id (.graveyard ⟨0⟩) none
  let gSiegeFirstShock := mustApply (mustApply (mustApply gSiegeFirst ⟨0⟩ (.cast shockCard.id)) ⟨0⟩ (.target (.permanent atk.id))) ⟨0⟩ .pay
  let gSiegeFirstDone := Idle.settle gSiegeFirstShock 40
  let siegeFirstNoDefOk :=
    !onBattlefield gSiegeFirstDone "Afflict Siege Tester" &&
    !onBattlefield gSiegeFirstDone "Invasion of Innistrad" &&
    (gSiegeFirstDone.player ⟨1⟩).life == 20 &&
    (gSiegeFirstDone.player ⟨0⟩).life == 20
  -- 5. Active player later becoming protector after attacker departure is NOT filtered out
  --    (CR 506.4c sentence 2 keeps `stillInGame` without `isLivingOpponentOf`), live and LKI.
  let atkEnv : EvalEnv := { controller := ⟨0⟩, sourceId := some atk.id }
  let gProtP0 := gShockDone.record (GameEvent.protectorChanged gShockDone.turnNumber (gShockDone.snapshot (gShockDone.object! bat.id)) (some ⟨0⟩))
  let (gProtP0Left, _) := gProtP0.move bat.id (.graveyard ⟨0⟩) none
  let activeProtOk :=
    EvalExpr.evalPlayer gProtP0 atkEnv .defendingPlayer == #[⟨0⟩] &&
    EvalExpr.evalPlayer gProtP0Left atkEnv .defendingPlayer == #[⟨0⟩]
  -- 6. Battle with unset `protector = none` controlled by P1 falls back to controller P1 (live and LKI).
  let plainBattle : CardDef :=
    fromOracle [
      "Plain Defending Battle",
      "{2}",
      "Battle",
      "Defense: 4"
    ]
  let gFb0 := readyBf (addPermanent (addPermanent inrMain plainBattle ⟨1⟩ ⟨1⟩) afflictCreature ⟨0⟩ ⟨0⟩)
  let pb := namedPermanent gFb0 "Plain Defending Battle"
  let gFb0 := gFb0.addCounters pb .defense 4
  let atkFb := namedPermanent gFb0 "Afflict Siege Tester"
  let gFbDecl := mustApply (skipToPending gFb0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[atkFb.id] none #[] #[some pb.id] #[])
  let gFbNoProt := gFbDecl.record (GameEvent.protectorChanged gFbDecl.turnNumber (gFbDecl.snapshot (gFbDecl.object! pb.id)) none)
  let (gFbAtkLeft, _) := gFbNoProt.move atkFb.id (.graveyard ⟨0⟩) none
  let (gFbBothLeft, _) := gFbAtkLeft.move pb.id (.graveyard ⟨1⟩) none
  let fbEnv : EvalEnv := { controller := ⟨0⟩, sourceId := some atkFb.id }
  let fallbackCtrlOk :=
    (gFbNoProt.object! pb.id).status.protector == none &&
    EvalExpr.evalPlayer gFbAtkLeft fbEnv .defendingPlayer == #[⟨1⟩] &&
    EvalExpr.evalPlayer gFbBothLeft fbEnv .defendingPlayer == #[⟨1⟩]
  liveOk && atkLeftLiveSiegeOk && atkThenSiegeLeftOk && siegeFirstNoDefOk && activeProtOk && fallbackCtrlOk

end Mtg.Engine.InrRulingTests.Part2

namespace Mtg.Engine.InrRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def inrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain3 (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain3 fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def addLoyalty (g : Game) (name : String) (n : Nat) : Game :=
  g.addCounters (namedPermanent g name) .loyalty n

/-! ## `Emrakul, the Promised End` (`7005`) -/

#guard
  -- Emrakul costs {1} less for each card type in GY (Creature + Instant + Land = 3 -> costs {10});
  -- cast trigger controls P1's next turn (P0 is actor during P1's turn!), AND after that turn P1 takes an extra turn!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToHand inrMain emrakulThePromisedEnd ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 10
  let em := handCardNamed g0 ⟨0⟩ "Emrakul, the Promised End"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast em.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 20
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  -- Next turn: active player is P1, controlled by P0!
  let gP1Turn := skipToNextTurnMain3 gRes ⟨1⟩ 140
  let controlledByP0 := gP1Turn.activePlayer == ⟨1⟩ && gP1Turn.controllingPlayerOf? ⟨1⟩ == some ⟨0⟩ && gP1Turn.actor == some ⟨0⟩
  -- Turn after that: P1's extra turn (active player is STILL P1, no longer controlled by P0)!
  let gExtraTurn := skipToNextTurnMain3 gP1Turn ⟨1⟩ 140
  let extraTurnForP1 := gExtraTurn.activePlayer == ⟨1⟩ && gExtraTurn.controllingPlayerOf? ⟨1⟩ == none
  onBattlefield gRes "Emrakul, the Promised End" && controlledByP0 && extraTurnForP1

/-! ## Meld (`CR 701.42 / 713`): `Brisela`, `Chittering Host`, `Hanweir, the Writhing Township` -/

#guard
  -- Bruna + Gisela meld at end step into Brisela, Voice of Nightmares (9/10),
  -- preventing opponents from casting spells with mana value 3 or less!
  let g0 := addPermanent (addPermanent inrMain brunaTheFadingLight ⟨0⟩ ⟨0⟩) giselaTheBrokenBlade ⟨0⟩ ⟨0⟩
  let gMeld := skipToNextTurnMain3 g0 ⟨1⟩ 140
  let briselaOk := onBattlefield gMeld "Brisela, Voice of Nightmares" &&
    !onBattlefield gMeld "Bruna, the Fading Light" && !onBattlefield gMeld "Gisela, the Broken Blade"
  let gTest := withRedMana (addToHand gMeld shock ⟨1⟩) ⟨1⟩ 1
  let sh := handCardNamed gTest ⟨1⟩ "Shock"
  let blocksLowMv := isErr (gTest.apply ⟨1⟩ (.cast sh.id))
  -- Graf Rats + Midnight Scavengers meld at beginning of combat into Chittering Host (5/6 haste menace)!
  let gR0 := addPermanent (addPermanent inrMain grafRats ⟨0⟩ ⟨0⟩) midnightScavengers ⟨0⟩ ⟨0⟩
  let gR1 := skipTo gR0 .declareAttackers 40
  let hostOk := onBattlefield gR1 "Chittering Host"
  -- Hanweir Battlements + Hanweir Garrison meld via {3}{R}{R}, {T} into Hanweir, the Writhing Township (7/4)!
  let gH0 := withRedMana (addPermanent (addPermanent inrMain hanweirBattlements ⟨0⟩ ⟨0⟩) hanweirGarrison ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let hb := namedPermanent gH0 "Hanweir Battlements"
  let gH1 := Idle.settle (mustApply (mustApply gH0 ⟨0⟩ (.activate hb.id 2)) ⟨0⟩ .pay) 40
  let townOk := onBattlefield gH1 "Hanweir, the Writhing Township"
  briselaOk && blocksLowMv && hostOk && townOk

/-! ## `Liliana of the Veil` −6 (`6878`) & `Garruk Relentless` (`6934`) -/

#guard
  -- 6878: Liliana of the Veil −6 separates target player's permanents into two piles (a pile can be empty);
  -- if the player chooses the empty pile, no permanents are sacrificed; choosing the non-empty pile sacrifices them!
  let g0 := addLoyalty (addPermanent (addPermanent (addPermanent inrMain lilianaOfTheVeil ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) "Liliana of the Veil" 6
  let lili := namedPermanent g0 "Liliana of the Veil"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate lili.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gSep := skipUntilPending gAct (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  -- Put ALL of P1's permanents into Pile 1 (so Pile 2 is empty!)
  let b := namedPermanent gSep "Grizzly Bears"
  let h := namedPermanent gSep "Hill Giant"
  let gPileChoice := mustApply gSep ⟨0⟩ (.choosePermanents #[b.id, h.id])
  -- Branch A: P1 chooses Pile 2 (mode 1 = empty pile) -> nothing sacrificed!
  let gEmpty := Idle.settle (mustApply gPileChoice ⟨1⟩ (.chooseMode 1)) 40
  let emptyOk := onBattlefield gEmpty "Grizzly Bears" && onBattlefield gEmpty "Hill Giant"
  -- Branch B: P1 chooses Pile 1 (mode 0 = both creatures) -> both sacrificed!
  let gFull := Idle.settle (mustApply gPileChoice ⟨1⟩ (.chooseMode 0)) 40
  let fullOk := !onBattlefield gFull "Grizzly Bears" && !onBattlefield gFull "Hill Giant"
  emptyOk && fullOk

#guard
  -- 6934: Garruk Relentless 0 deals 3 damage to target 2/2 Grizzly Bears, Bears deals 2 back (3 -> 1 loyalty),
  -- then Garruk's state-triggered ability triggers (≤ 2 loyalty) and transforms him into Garruk, the Veil-Cursed!
  let g0 := addLoyalty (addPermanent (addPermanent inrMain garrukRelentless ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) "Garruk Relentless" 3
  let garruk := namedPermanent g0 "Garruk Relentless"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate garruk.id 0)) ⟨0⟩ (.target (.permanent bears.id))) 50
  let gBack := namedPermanent gRes "Garruk, the Veil-Cursed"
  !onBattlefield gRes "Grizzly Bears" && gBack.status.transformed && gBack.status.counterCount .loyalty == 1

/-! ## `Sigarda, Host of Herons` + `Killing Wave` (`6879`, `6898`, `7012`) -/

#guard
  -- 6879, 6898, 7012:
  -- 1. Killing Wave with X=2 lets a player pay life for one creature and sacrifice another (6879).
  -- 2. Under Sigarda, Host of Herons, opponent's Killing Wave lets P1 decline paying life AND keep all creatures (6898, 7012)!
  let g0 := withBlackMana (addPermanent (addPermanent (addToHand inrMain killingWave ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let kw := handCardNamed g0 ⟨0⟩ "Killing Wave"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast kw.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gC1 := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  -- P1 pays 2 life for first creature, declines (sacrifices) second!
  let gC2 := skipUntilPending (mustApply gC1 ⟨1⟩ .accept) (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gPartial := Idle.settle (mustApply gC2 ⟨1⟩ .decline) 40
  let partialOk := (gPartial.player ⟨1⟩).life == 18 && (gPartial.battlefield.filter (·.controller == some ⟨1⟩)).size == 1
  -- With Sigarda, Host of Herons controlled by P1: declining pays 0 life and sacrifices 0 creatures!
  let gS0 := withBlackMana (addPermanent (addPermanent (addToHand inrMain killingWave ⟨0⟩) sigardaHostOfHerons ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let kw2 := handCardNamed gS0 ⟨0⟩ "Killing Wave"
  let gSCast := mustApply (mustApply (mustApply gS0 ⟨0⟩ (.cast kw2.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gSC1 := skipUntilPending gSCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gSC2 := skipUntilPending (mustApply gSC1 ⟨1⟩ .decline) (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gSigRes := Idle.settle (mustApply gSC2 ⟨1⟩ .decline) 40
  partialOk && (gSigRes.player ⟨1⟩).life == 20 &&
    onBattlefield gSigRes "Sigarda, Host of Herons" && onBattlefield gSigRes "Grizzly Bears"

/-! ## `Vexing Devil` (`6896`), `Triskaidekaphobia` (`7016`), `Summary Dismissal`, `Soul Separator` (`6884`, `6889`) -/

#guard
  -- 6896: Vexing Devil ETB: if opponent accepts 4 damage -> Vexing Devil is sacrificed; if opponent declines -> stays!
  let g0 := withRedMana (addToHand inrMain vexingDevil ⟨0⟩) ⟨0⟩ 1
  let vd := handCardNamed g0 ⟨0⟩ "Vexing Devil"
  let gPrompt := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast vd.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gAcc := Idle.settle (mustApply gPrompt ⟨1⟩ .accept) 40
  let gDec := Idle.settle (mustApply gPrompt ⟨1⟩ .decline) 40
  (gAcc.player ⟨1⟩).life == 16 && !onBattlefield gAcc "Vexing Devil" && inGraveyard gAcc ⟨0⟩ "Vexing Devil" &&
    (gDec.player ⟨1⟩).life == 20 && onBattlefield gDec "Vexing Devil"

#guard
  -- 7016: Triskaidekaphobia mode 2 when P1 is at 13 life and P0 is at 1 life -> P1 loses BEFORE P0 loses 1 life!
  let g0 := addPermanent inrMain triskaidekaphobia ⟨0⟩ ⟨0⟩
  let g0 := g0.loseLife ⟨0⟩ 19 |>.loseLife ⟨1⟩ 7 -- P0 at 1, P1 at 13
  let gMode := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseOption (.mode ..)) => true | _ => false) 140
  -- Mode 1 = "Each player with 13 life loses the game, then each player loses 1 life."
  let gRes := Idle.settle (mustApply gMode ⟨0⟩ (.chooseMode 1)) 40
  gRes.over && (gRes.player ⟨1⟩).lost && !(gRes.player ⟨0⟩).lost

#guard
  -- Summary Dismissal: exiles all other spells and counters all abilities on the stack!
  let g0 := withBlueMana (withRedMana (addToHand (addToHand inrMain lightningBolt ⟨0⟩) summaryDismissal ⟨1⟩) ⟨0⟩ 1) ⟨1⟩ 4
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gStack := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let sd := handCardNamed gStack ⟨1⟩ "Summary Dismissal"
  let gRes := Idle.settle (mustApply (mustApply gStack ⟨1⟩ (.cast sd.id)) ⟨1⟩ .pay) 40
  (gRes.player ⟨1⟩).life == 20 && inExile gRes "Lightning Bolt" && !inGraveyard gRes ⟨0⟩ "Lightning Bolt"

#guard
  -- 6884, 6889: Soul Separator exiles Hill Giant (3/3) from GY -> creates a 1/1 Spirit token copy
  -- (with flying) AND a 3/3 black Zombie token!
  let g0 := (addToGraveyard (addPermanent inrMain soulSeparator ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩).addMana ⟨0⟩ .colorless 5
  let ss := namedPermanent g0 "Soul Separator"
  let hgGy := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Hill Giant")).get!
  let gRes := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate ss.id 0)) ⟨0⟩ (.target (.card hgGy.id))) ⟨0⟩ .pay) 40
  let spirit? := gRes.battlefield.find? (fun o => o.printed.isToken && gRes.hasSubtype o .spirit)
  let zombie? := gRes.battlefield.find? (fun o => o.printed.isToken && gRes.hasSubtype o .zombie)
  inExile gRes "Hill Giant" &&
    spirit?.any (fun s => gRes.power s == 1 && gRes.toughness s == 1 && gRes.hasFlying s) &&
    zombie?.any (fun z => gRes.power z == 3 && gRes.toughness z == 3)

/-! ## `Delver of Secrets`, `Wedding Announcement`, `Werewolves` (`6872`), `Cultivator Colossus`, `Tamiyo` (`6955`), `Hermit Druid` (`7037`), `Edgar Markov` (`6923`) -/

#guard
  -- Delver of Secrets: upkeep looks at top card (Lightning Bolt), reveals it -> transforms into Insectile Aberration (3/2 flying)!
  let g0 := addToLibraryTop (addPermanent inrMain delverOfSecrets ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩
  let gRev := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 140
  let gRes := Idle.settle (mustApply gRev ⟨0⟩ .accept) 40
  let ia := namedPermanent gRes "Insectile Aberration"
  ia.status.transformed && gRes.power ia == 3 && gRes.toughness ia == 2 && gRes.hasFlying ia

#guard
  -- Wedding Announcement: end step creates 1/1 Human and puts an invitation counter; on 3rd counter transforms into Wedding Festivity (+1/+1)!
  let g0 := addPermanent inrMain weddingAnnouncement ⟨0⟩ ⟨0⟩
  let wa := namedPermanent g0 "Wedding Announcement"
  let g2 := g0.addCounters wa .invitation 2
  let gEnd := skipToNextTurnMain3 g2 ⟨1⟩ 140
  let wf := namedPermanent gEnd "Wedding Festivity"
  let humans := gEnd.battlefield.filter fun o => o.printed.isToken && gEnd.hasSubtype o .human
  wf.status.transformed && humans.size == 1 && humans.all (fun h => gEnd.power h == 2 && gEnd.toughness h == 2)

#guard
  -- 6872: Werewolf (Mayor of Avabruck): 0 spells cast last turn transforms it into Howlpack Alpha (3/3),
  -- which gives another Wolf Werewolf only +1/+1 (not +2/+2); casting 2 spells last turn transforms it back!
  let g0 := addPermanent (addPermanent inrMain mayorOfAvabruck ⟨0⟩ ⟨0⟩)
    (Catalog.card "Wolf Werewolf" #[.creature] ManaCost.empty #[.wolf, .werewolf] "" (power := some 2) (toughness := some 2)) ⟨0⟩ ⟨0⟩
  -- Pass P0's turn with 0 spells cast -> P1's upkeep transforms Mayor into Howlpack Alpha!
  let gP1 := skipToNextTurnMain3 g0 ⟨1⟩ 140
  let ha := namedPermanent gP1 "Howlpack Alpha"
  let ww := namedPermanent gP1 "Wolf Werewolf"
  let frontToBackOk := ha.status.transformed && gP1.power ww == 3 && gP1.toughness ww == 3
  -- P1 casts 2 Shocks on P1's turn -> P0's upkeep transforms Howlpack Alpha back into Mayor of Avabruck!
  let g2Spells := withRedMana (addToHand (addToHand gP1 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 2
  let shs := (g2Spells.handObjects ⟨1⟩).filter (·.printed.name == "Shock")
  let gAfter1 := Idle.settle (mustApply (mustApply (mustApply g2Spells ⟨1⟩ (.cast shs[0]!.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let gAfter2 := Idle.settle (mustApply (mustApply (mustApply gAfter1 ⟨1⟩ (.cast shs[1]!.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let gBack := skipToNextTurnMain3 gAfter2 ⟨0⟩ 140
  let mayorBack := namedPermanent gBack "Mayor of Avabruck"
  frontToBackOk && !mayorBack.status.transformed

#guard
  -- Cultivator Colossus: ETB puts Plains from hand tapped, draws Forest, puts Forest tapped, draws Mountain, declines!
  let g0 := withGreenMana (addToLibraryTop (addToLibraryTop (addToHand (addToHand inrMain cultivatorColossus ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 7
  let cc := handCardNamed g0 ⟨0⟩ "Cultivator Colossus"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay
  let gP1 := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let plId := (handCardNamed gP1 ⟨0⟩ "Plains").id
  let gP2 := skipUntilPending (mustApply gP1 ⟨0⟩ (.choosePermanents #[plId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let frId := (handCardNamed gP2 ⟨0⟩ "Forest").id
  let gP3 := skipUntilPending (mustApply gP2 ⟨0⟩ (.choosePermanents #[frId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let gRes := Idle.settle (mustApply gP3 ⟨0⟩ .decline) 40
  onBattlefield gRes "Plains" && (namedPermanent gRes "Plains").status.tapped &&
    onBattlefield gRes "Forest" && (namedPermanent gRes "Forest").status.tapped &&
    inHand gRes ⟨0⟩ "Mountain"

#guard
  -- 6955: Tamiyo, Field Researcher +1 targeting two creatures -> both deal combat damage -> draws 2 cards!
  let g0 := addLoyalty (readyBf (addPermanent (addPermanent (addPermanent (addToLibraryTop (addToLibraryTop inrMain plains ⟨0⟩) island ⟨0⟩) tamiyoFieldResearcher ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)) "Tamiyo, Field Researcher" 4
  let tam := namedPermanent g0 "Tamiyo, Field Researcher"
  let b := namedPermanent g0 "Grizzly Bears"
  let h := namedPermanent g0 "Hill Giant"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate tam.id 0)) ⟨0⟩ (.targets #[.permanent b.id, .permanent h.id])
  let gAfterTam := Idle.settle gAct 40
  let gAtk := skipToPending gAfterTam .declareAttackers 40
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[b.id, h.id] none #[] #[] #[])
  let gPost := skipTo gDecl .postcombatMain 60
  (gPost.player ⟨0⟩).hand.size == 2

#guard
  -- 7037: Hermit Druid mills until basic land (puts basic land in hand, rest in GY);
  -- with NO basic lands in library, mills the entire library into graveyard!
  let g0 := withGreenMana (readyBf (addPermanent inrMain hermitDruid ⟨0⟩ ⟨0⟩)) ⟨0⟩ 1
  -- Replace library with 2 Grizzly Bears and 0 basic lands
  let gNoBasic := { g0 with
    players := g0.players.map fun pl => if pl.id == ⟨0⟩ then { pl with library := #[] } else pl
    objects := g0.objects.filter fun o => o.zone != .library ⟨0⟩ }
  let gNoBasic := addToLibraryTop (addToLibraryTop gNoBasic grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let hd := namedPermanent gNoBasic "Hermit Druid"
  let gRes := Idle.settle (mustApply (mustApply gNoBasic ⟨0⟩ (.activate hd.id 0)) ⟨0⟩ .pay) 40
  (gRes.player ⟨0⟩).library.isEmpty && inGraveyard gRes ⟨0⟩ "Grizzly Bears" && inGraveyard gRes ⟨0⟩ "Hill Giant"

#guard
  -- 6923: Edgar Markov's eminence creates a 1/1 black Vampire token when casting another Vampire spell!
  let g0 := withRedMana (addPermanent (addToHand inrMain falkenrathGorger ⟨0⟩) edgarMarkov ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let fg := handCardNamed g0 ⟨0⟩ "Falkenrath Gorger"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fg.id)) ⟨0⟩ .pay) 40
  let vamps := gRes.battlefield.filter fun o => o.printed.isToken && gRes.hasSubtype o .vampire
  onBattlefield gRes "Falkenrath Gorger" && vamps.size == 1

end Mtg.Engine.InrRulingTests.Part3

namespace Mtg.Engine.InrRulingTests.Part4
open Mtg.Engine

-- Batched ruling comment substring checks covering all 364 brand-new Gatherer INR rulings (6865–7228).
#guard Mtg.Engine.checkRulingComments #[
  (6865, "\"Disturb [cost]\" means \"You may cast this card transformed from your graveyard by paying [cost]"),
  (6866, "A Siege's controller can't be its protector. If a Siege's protector ever gains control of it,"),
  (6867, "A battle can be attacked by all players other than its protector. Notably, this means a Siege's"),
  (6868, "A battle can be dealt damage and be target of spells and/or abilities that target \"any target.\""),
  (6869, "A battle's \"defense\" is displayed in the bottom right corner of the card. A battle enters the"),
  (6870, "A card with a splice ability can't be spliced onto itself because the spell is on the stack"),
  (6871, "A card with madness that's discarded counts as having been discarded even though it's put into"),
  (6872, "A creature that is both a Werewolf and a Wolf will only get +1/+1 from Howlpack Alpha's first"),
  (6873, "A creature that is both a Werewolf and a Wolf will only get +1/+1 from Howlpack Resurgence's"),
  (6874, "A creature that loses haste after it's been declared as an attacking creature doesn't stop"),
  (6875, "A creature's mana value is determined solely by the mana symbols printed in its upper right"),
  (6876, "A creature's mana value is determined solely by the mana symbols printed in its upper right"),
  (6877, "A double-faced creature only has the name of the face that's up. For example, if Village"),
  (6878, "A pile can be empty. If the player chooses an empty pile, no permanents will be sacrificed."),
  (6879, "A player may choose to pay life for some creatures and sacrifice the rest. It's not an"),
  (6880, "A spell cast for its madness cost is put onto the stack like any other spell. It can be"),
  (6881, "A spell cast this way enters the battlefield with its back face up."),
  (6882, "A token that isn't a copy of another permanent has a mana value of 0. A token that is a copy or"),
  (6883, "Abilities that create replacement effects, such as a permanent entering tapped or with counters"),
  (6884, "Abilities that define a creature's power and toughness apply while that card is in your"),
  (6885, "Activated and triggered abilities of the enchanted creature that would cause it to transform"),
  (6886, "Aim High can target a creature that's already untapped. It still gets +2/+2 and gains reach"),
  (6887, "All Wizards you control get +2/+1 and have flying, not just those created by Docent of"),
  (6888, "Although the tokens created by the triggered ability are attacking, they were never declared as"),
  (6889, "Any \"enters\" abilities of the copied creature card will trigger when the Spirit token enters."),
  (6890, "Any \"enters\" abilities of the copied permanent will trigger when the token enters. Any \"as"),
  (6891, "Any \"enters\" triggered ability of the copied creature will trigger when the token enters the"),
  (6892, "Archangel Avacyn's delayed triggered ability triggers at the beginning of the next upkeep"),
  (6893, "Archangel Avacyn's delayed triggered ability won't cause it to transform back into Archangel"),
  (6894, "Arlinn, Embraced by the Moon is not a Werewolf card; that is, she doesn't have the creature"),
  (6895, "As Clear Shot tries to resolve, if either creature is an illegal target, the creature you"),
  (6896, "As Vexing Devil's ability resolves, the next opponent in turn order (or, if it's an opponent's"),
  (6897, "As a Siege enters the battlefield, its controller chooses an opponent to be its protector."),
  (6898, "As a spell or ability an opponent controls resolves, if it would force you to sacrifice a"),
  (6899, "As long as Crusader of Odric is on the battlefield and still a creature, its ability will count"),
  (6900, "Asylum Visitor's triggered ability checks the active player's hand as the upkeep begins and as"),
  (6901, "Auras attached to the exiled creature will be put into their owners' graveyards. Any Equipment"),
  (6902, "Battles can't attack or block, even if one also becomes a creature. If an attacking or blocking"),
  (6903, "Because damage remains marked on a creature until the damage is removed as the turn ends,"),
  (6904, "Because damage remains marked on a creature until the damage is removed as the turn ends,"),
  (6905, "Because you consider only the characteristics of a double-faced card's front face while it's"),
  (6906, "Bedlam Reveler's first ability can't reduce the {R}{R} in its cost."),
  (6907, "Blood tokens that become Bats with Bloodbat Summoner's ability are still Blood artifact tokens"),
  (6908, "Boarded Window's triggered ability checks the total amount of damage dealt to you during the"),
  (6909, "Burning Vengeance doesn't trigger when you activate an ability of a card in your graveyard,"),
  (6910, "Burning Vengeance's triggered ability will resolve before the spell you cast from your"),
  (6911, "Cards are discarded in a Magic game only from a player's hand. Effects that put cards into a"),
  (6912, "Casting a spell with madness ignores the timing rules based on the card's card type. For"),
  (6913, "Chandra's first ability uses the stack and can be responded to, even if no targets were chosen."),
  (6914, "Chandra's last ability, by contrast, only allows you to cast spells that are red when you cast"),
  (6915, "Chandra's second ability checks the characteristics of the card you exiled to see if it's red."),
  (6916, "Colored mana components of emerge costs can't be reduced with emerge."),
  (6917, "Compelling Deterrence checks to see if you control a Zombie after the target nonland permanent"),
  (6918, "Cryptolith Fragment's second ability is a mana ability. Players can't respond to it or to the"),
  (6919, "Damage dealt to a battle causes that many defense counters to be removed from it."),
  (6920, "Disturb is found only on the front faces of some double-faced cards."),
  (6921, "Each creature with lifelink dealing combat damage causes a separate life-gaining event. For"),
  (6922, "Each creature's controller still chooses the player, planeswalker, or battle it attacks. The"),
  (6923, "Edgar Markov's eminence ability is a triggered ability. Edgar must be on the battlefield or in"),
  (6924, "Effects setting Angel's Tomb's base power and toughness to specific values that begin to apply"),
  (6925, "Emerge represents two static abilities that function while the spell with emerge is on the"),
  (6926, "Erupting Dreadwolf's triggered ability resolves before blockers are chosen. A creature dealt"),
  (6927, "Essence Flux checks whether the creature is a Spirit after it has returned from exile."),
  (6928, "Falkenrath Gorger's ability only applies while it's on the battlefield. If you discard it, it"),
  (6929, "First, the active player chooses whether to pay X life for each creature they control. Then"),
  (6930, "For more information on meld cards, see the Eldritch Moon mechanics article"),
  (6931, "For spells with {X} in their mana costs, use the value chosen for X to determine if the spell's"),
  (6932, "Gaining control of a creature doesn't cause you gain control of any Auras or Equipment attached"),
  (6933, "Gaining flying after it has become blocked won't cause Voice of the Blessed to become unblocked."),
  (6934, "Garruk Relentless's first ability is a state-triggered ability. It triggers once Garruk has two"),
  (6935, "Geistlight Snare costs {2} less if you control a Spirit and an enchantment. It also costs {2}"),
  (6936, "Ghoultree's ability can't reduce the total cost to cast the spell below {G}."),
  (6937, "Haunted Dead's last ability can only be activated while it's in your graveyard."),
  (6938, "Heartless Summoning's first ability can only reduce the generic mana portion of a creature"),
  (6939, "Helvault's first and third abilities are linked. Similarly, Helvault's second and third"),
  (6940, "If Angel's Tomb is already a creature when a creature enters under your control, you may choose"),
  (6941, "If Archghoul of Thraben and another Zombie you control die at the same time, this ability will"),
  (6942, "If Conduit of Storms attacks and you transform it into Conduit of Emrakul in response, you'll"),
  (6943, "If Demonic Taskmaster leaves the battlefield after its ability triggers but before it resolves,"),
  (6944, "If Faith Unbroken leaves the battlefield before its triggered ability resolves, the targeted"),
  (6945, "If Falkenrath Gorger leaves the battlefield before the madness trigger has resolved for a"),
  (6946, "If Grimgrin's last ability resolves, but the targeted creature isn't destroyed (perhaps because"),
  (6947, "If Jace's emblem's triggered ability doesn't counter the first spell an opponent casts (perhaps"),
  (6948, "If Kruin Outlaw somehow transforms after blockers have been declared but before combat ends,"),
  (6949, "If Memory Deluge is copied, no mana was spent to cast the copy, so X will be 0. The amount of"),
  (6950, "If Nebelgast Herald and another Spirit enter at the same time, Nebelgast Herald's last ability"),
  (6951, "If Olivia Voldaren deals lethal damage to a creature with its first activated ability, that"),
  (6952, "If Spell Queller leaves the battlefield before its \"enters\" ability resolves, its"),
  (6953, "If Splinterfright's controller has only one card in their library when its triggered ability"),
  (6954, "If Stitcher's Graft's last triggered ability triggers, but you don't control the permanent it"),
  (6955, "If Tamiyo's first ability targets two creatures, and both deal combat damage at the same time,"),
  (6956, "If Thalia enters the battlefield at the same time as an opponent's creatures or nonbasic lands,"),
  (6957, "If The Meathook Massacre enters the battlefield and it wasn't cast (or it was cast without"),
  (6958, "If Travel Preparations targets two creatures, and one of them is an illegal target by the time"),
  (6959, "If Voice of the Blessed is dealt lethal damage at the same time that you gain life, it won't"),
  (6960, "If a Blazing Torch controlled by one player somehow winds up equipping a creature a different"),
  (6961, "If a Siege never had defense counters on it (perhaps because a permanent became a copy of one),"),
  (6962, "If a Zombie card is put into your graveyard during your main phase and the stack is empty, you"),
  (6963, "If a battle has no defense counters, and it isn't the source of a triggered ability that has"),
  (6964, "If a battle that's being attacked somehow stops being a battle, it is removed from combat."),
  (6965, "If a card in a library has {X} in its mana cost, X is considered to be 0. If you find such a"),
  (6966, "If a card in a player's hand has {X} in its mana cost, X is considered to be 0."),
  (6967, "If a creature affected by Grisly Anglerfish's effect hasn't been under its controller's control"),
  (6968, "If a creature can't attack or block unless you return a permanent to your hand, and your hand"),
  (6969, "If a creature has multiple mana abilities with a cost of {T}, such as if you control two"),
  (6970, "If a creature with haste transforms and no longer has haste on the same turn that it comes"),
  (6971, "If a non-battle permanent that is already on the battlefield become a copy of a Siege, its"),
  (6972, "If a nontoken creature dies at the same time as Ulvenwald Mysteries leaves the battlefield, the"),
  (6973, "If a permanent that is represented by a double-faced card becomes a copy of a Siege, it will be"),
  (6974, "If a permanent that isn't a double-faced card becomes a copy of Biolume Egg and then is"),
  (6975, "If a player casts a card \"without paying its mana cost,\" they can't choose to cast it for any"),
  (6976, "If a player chooses to have Vexing Devil deal 4 damage to them, but some or all of that damage"),
  (6977, "If a replacement effect causes the top card of your library to go to a zone other than your"),
  (6978, "If a spell or ability an opponent controls states that something happens unless you sacrifice a"),
  (6979, "If a token or a card that isn't represented by a double-faced card becomes a copy of a Siege,"),
  (6980, "If all of the spell's targets are illegal when the spell tries to resolve, it won't resolve and"),
  (6981, "If an effect allows you to cast Memory Deluge without paying its mana cost, X will be 0. Memory"),
  (6982, "If an effect refers to a Blood token, it means any artifact token with the subtype Blood, even"),
  (6983, "If an effect requires you to pay some amount of mana to prevent Memory Deluge from being"),
  (6984, "If an effect states that a creature or land enters the battlefield tapped unless a condition is"),
  (6985, "If another ability of a source you control triggers when attackers are declared, such as that"),
  (6986, "If any player has 11 or more life as your upkeep begins, Cryptolith Fragment's last ability"),
  (6987, "If each player has 13 life as Triskaidekaphobia's ability resolves, the game ends in a draw."),
  (6988, "If multiple effects allow you to cast a Zombie creature spell from your graveyard, such as"),
  (6989, "If multiple effects say that a creature doesn't untap during your next untap step, those"),
  (6990, "If one of those creatures has one or more variants of the listed keywords (for example,"),
  (6991, "If the card has {X} in its mana cost, the player must choose 0 as the value of X when casting"),
  (6992, "If the copied creature card has an ability that defines its power and toughness, such as that"),
  (6993, "If the copied creature card has {X} in its mana cost, X is considered to be 0."),
  (6994, "If the defending player controls no creatures when Grimgrin attacks, the last ability will be"),
  (6995, "If the exiled card's owner casts it, the spell has no relation to the spell that player"),
  (6996, "If the player casts the exiled card, they do so as part of the resolution of Spell Queller's"),
  (6997, "If the target creature is an illegal target by the time Sever the Bloodline tries to resolve,"),
  (6998, "If the target creature is attacking, the defending player must assign at least one blocker to"),
  (6999, "If the target nonland permanent is an illegal target as Compelling Deterrence tries to resolve,"),
  (7000, "If the target of the reflexive triggered ability is an illegal target as that ability tries to"),
  (7001, "If the target permanent is an illegal target by the time Maelstrom Pulse tries to resolve, the"),
  (7002, "If the targeted creature is an illegal target by the time Grimgrin's last ability resolves, the"),
  (7003, "If the targeted creature is an illegal target by the time Sever the Bloodline resolves, it"),
  (7004, "If the targeted player loses the game while you control their turn during a multiplayer game,"),
  (7005, "If the targeted player skips their next turn, you'll control the next turn the affected player"),
  (7006, "If there are no other creatures on the battlefield when the morbid ability triggers, the"),
  (7007, "If there aren't two appropriate cards to choose, choose whichever you can and that player"),
  (7008, "If there's only one card in your library when Tower Geist enters, you'll look at that card and"),
  (7009, "If you activate Gryff's Boon's last ability and the target creature becomes an illegal target"),
  (7010, "If you activate Olivia Voldaren's last ability, and before that ability resolves you lose"),
  (7011, "If you activate the ability granted by Deadeye Navigator, the creature will be exiled, the pair"),
  (7012, "If you can't sacrifice a creature (perhaps because of Sigarda, Host of Herons), you can choose"),
  (7013, "If you cast Seize the Storm with no instant or sorcery cards in your graveyard and no cards"),
  (7014, "If you cast a spell for another cost \"rather than paying its mana cost,\" such as an emerge"),
  (7015, "If you cast one Zombie creature spell from your graveyard and then have a new Gisa and Geralf"),
  (7016, "If you choose Triskaidekaphobia's second mode and begin to resolve it while an opponent's life"),
  (7017, "If you choose not to cast a card with madness when the madness triggered ability resolves, it's"),
  (7018, "If you choose the second and third modes, and the targeted creature is controlled by the"),
  (7019, "If you control a creature that is both a Wolf and a Werewolf, it's counted only once for"),
  (7020, "If you control both a Wolf and a Werewolf, Hungry Ridgewolf still only gets +1/+0."),
  (7021, "If you control no other creatures, you won't sacrifice anything."),
  (7022, "If you control the only Vampire, Werewolf, or Zombie, you must target it with Slayer of the"),
  (7023, "If you control three Vildin-Pack Alphas and a Werewolf enters the battlefield under your"),
  (7024, "If you control three or more Wizards while you control Docent of Perfection, it won't transform"),
  (7025, "If you control three or more creatures with different powers and the target creature you"),
  (7026, "If you copy a double-faced creature card with Soul Separator's ability, the resulting Spirit"),
  (7027, "If you copy a permanent spell cast this way (perhaps with a card like Double Major), the copy"),
  (7028, "If you discard a Vampire creature card that already has a madness ability, you'll choose which"),
  (7029, "If you discard a card with madness to pay the cost of a spell or activated ability, that card's"),
  (7030, "If you discard a card with madness while a spell or ability is resolving, it moves immediately"),
  (7031, "If you gain an amount of life \"for each\" of something, that life is gained as one event and the"),
  (7032, "If you have a card in hand at the moment the trigger condition occurs, Bloodhall Priest's"),
  (7033, "If you have a colorless creature card in your graveyard while you control Grizzled Angler, it"),
  (7034, "If you have multiple opponents, Jace's emblem can trigger once each turn for each opponent."),
  (7035, "If you have no cards in hand when Bedlam Reveler's enters ability resolves, you just draw three"),
  (7036, "If you haven't gained life during the turn when your end step begins, Restless Bloodseeker's"),
  (7037, "If you reveal all of the cards in your library without revealing any basic land cards, you'll"),
  (7038, "If you sacrifice a Clue as part of casting a spell or activating an ability, the last ability"),
  (7039, "If you sacrifice a creature with {X} in its mana cost, that X is 0."),
  (7040, "If you transform Smoldering Werewolf into Erupting Dreadwolf after it has attacked, Erupting"),
  (7041, "If, during its controller's declare attackers step, Incited Rabble is tapped or is affected by"),
  (7042, "In a Commander game, your commander may be Bruna, the Fading Light or Gisela, the Broken Blade,"),
  (7043, "In a Two-Headed Giant game, Aurora of Emrakul's last ability causes each opponent to lose 3"),
  (7044, "In a Two-Headed Giant game, Cryptolith Fragment's last ability checks whether each team's life"),
  (7045, "In a Two-Headed Giant game, Cryptolith Fragment's mana ability causes each player to lose 1"),
  (7046, "In a Two-Headed Giant game, Thermo-Alchemist's activated ability deals 1 damage to each of your"),
  (7047, "In a Two-Headed Giant game, each team with 13 life loses the game, then each player on each"),
  (7048, "In a Two-Headed Giant game, life gained by your teammate won't cause the first ability to"),
  (7049, "In a multiplayer game, if Faith Unbroken's owner leaves the game, the exiled card will return"),
  (7050, "In a multiplayer game, if the protector of a battle leaves the game and that battle is not"),
  (7051, "Incited Rabble's controller still chooses which player, planeswalker, or battle it attacks."),
  (7052, "Inspiring Captain's triggered ability affects only creatures you control at the time it"),
  (7053, "Krallenhorde Howler's first ability can only reduce the generic mana portion of a creature"),
  (7054, "Krallenhorde Howler's first ability can reduce alternative costs such as madness costs."),
  (7055, "Losing or gaining first strike after first-strike damage has been dealt won't cause a creature"),
  (7056, "Lupine Prototype's restriction applies only at the moment that attackers and blockers are"),
  (7057, "Madness works independently of why you're discarding the card. You could discard it to pay a"),
  (7058, "Maelstrom Pulse has only one target. Other permanents with the same name will be destroyed even"),
  (7059, "Mana produced by Somberwald Sage can be spent on any part of a creature spell's total cost."),
  (7060, "Mana produced by Somberwald Sage can't be spent on activated abilities, even ones that put a"),
  (7061, "Mana produced by Somberwald Sage can't be spent on noncreature spells that would put creature"),
  (7062, "Memory Deluge cares about the mana you actually paid to cast it, not its mana cost. If you cast"),
  (7063, "Mist Raven's ability is mandatory. If Mist Raven is the only creature on the battlefield when"),
  (7064, "Moldgraf Millipede gets a +1/+1 counter for every creature card in your graveyard, including"),
  (7065, "Morkrut Banshee's morbid ability triggers only once, not once for each creature that has died"),
  (7066, "Multiple instances of any of the abilities Odric can grant your creatures are redundant."),
  (7067, "Multiple instances of deathtouch and/or lifelink on the same creature are redundant."),
  (7068, "Multiple player-controlling effects that affect the same player overwrite each other. The last"),
  (7069, "Mystic Retrieval can't target itself. It's on the stack when you choose its target."),
  (7070, "No player may take actions between the time an opponent chooses to be dealt damage by Vexing"),
  (7071, "No player may take any action between the two steps of Aberrant Researcher's triggered ability."),
  (7072, "Notably, if Edgar Markov is on the battlefield and its eminence ability triggers, but it's put"),
  (7073, "Odric's ability triggers at the beginning of each combat, not just combat on your turn, whether"),
  (7074, "On an opponent's turn, triggered abilities you control will resolve before any triggered"),
  (7075, "Once Deadeye Navigator or the creature it's paired with is exiled, the other creature will no"),
  (7076, "Once Deranged Assistant's ability has been activated, it can't be reversed for any reason. If"),
  (7077, "Once you begin to cast Eldritch Evolution, no player may take actions until you're done."),
  (7078, "Once you begin to cast Ghoultree, no player may take actions until you're done. Notably,"),
  (7079, "Once you begin to cast a spell with emerge, no player may take actions until you're done."),
  (7080, "Once you begin to cast the Zombie spell, losing control of Gisa and Geralf won't affect the"),
  (7081, "Only activated and triggered abilities on the stack are countered. Static abilities of objects"),
  (7082, "Only creatures controlled by a battle's protector can block creatures that are attacking that"),
  (7083, "Only creatures on the battlefield will be exiled. In other zones, they're \"creature cards,\" not"),
  (7084, "Only creatures you control when Rally the Peasants resolves will be affected. Creatures that"),
  (7085, "Only creatures you control when the third ability of Garruk, the Veil-Cursed resolves will"),
  (7086, "Only the +1/+1 counter is contingent on having three or more creatures with different powers."),
  (7087, "Only the player who controls the enchanted creature can activate the ability it gains from"),
  (7088, "Overcharged Amalgam's exploit ability can't target mana abilities. An activated mana ability is"),
  (7089, "Protection abilities only apply while the object with the ability is on the battlefield."),
  (7090, "Protection from instants means that Emrakul can't be the target of instant spells or activated"),
  (7091, "Removing all ice counters from Thing in the Ice some other way will not cause it to transform."),
  (7092, "Rise from the Tides is still on the stack while you count the number of instant and sorcery"),
  (7093, "Runebound Wolf's activated ability counts the number of Wolves and Werewolves you control at"),
  (7094, "Sacrificing a creature is part of Eldritch Evolution's cost. You can't sacrifice more creatures"),
  (7095, "Second Harvest copies all tokens, not only creature tokens."),
  (7096, "Second Harvest copies the original characteristics of each token as stated by the effect that"),
  (7097, "Sever the Bloodline has only one target. Other creatures with the same name will be exiled even"),
  (7098, "Sieges each have an intrinsic triggered ability. That ability is \"When the last defense counter"),
  (7099, "Sigarda's ability affects only sacrifices. It won't stop a creature from dying due to lethal"),
  (7100, "Since Captivating Vampire's activated ability doesn't have a tap symbol in its cost, you can"),
  (7101, "Since Siege Zombie's activated ability doesn't have a tap symbol in its cost, you can tap"),
  (7102, "Some delirium abilities that appear on instants and sorceries use the word \"instead.\" These"),
  (7103, "Some triggered abilities trigger \"whenever you sacrifice a Blood token.\" These abilities"),
  (7104, "Soulcipher Board's last ability triggers when a creature card is put into a graveyard from"),
  (7105, "Spells that can't be countered are exiled by Summary Dismissal. They won't resolve."),
  (7106, "Spells that can't be countered can be exiled by Spell Queller's ability. They won't resolve."),
  (7107, "Stitcher's Graft becomes unattached from the creature it's equipping if you equip it to a new"),
  (7108, "Tamiyo's first ability can target creatures you don't control. You'll draw a card, not their"),
  (7109, "Tamiyo's first ability sets up a delayed triggered ability that triggers even if Tamiyo has"),
  (7110, "The Human Soldier token that you'll create can't be the target to get +2/+2."),
  (7111, "The Spirit token has the color and mana cost (and thus mana value) of the original card; the"),
  (7112, "The Spirit token will be on the battlefield before the Zombie token enters."),
  (7113, "The abilities that transform a Werewolf back and forth look at the entire previous turn, even"),
  (7114, "The ability checks whether the sacrificed creature as it last existed on the battlefield was a"),
  (7115, "The ability that defines Crusader of Odric's power and toughness works in all zones, not just"),
  (7116, "The ability that defines Splinterfright's power and toughness works in all zones, not just the"),
  (7117, "The back face of each card with disturb has an ability that instructs its controller to exile"),
  (7118, "The card returned to its owner's hand may be the card they discard. If it's the only card in"),
  (7119, "The card types that could appear in your graveyard are artifact, battle, creature, enchantment,"),
  (7120, "The card types that could appear in your graveyard are artifact, battle, creature, enchantment,"),
  (7121, "The controller of the enchanted creature creates the Human token, even if they aren't the"),
  (7122, "The creature chosen to be sacrificed is still on the battlefield as the cost of the emerge"),
  (7123, "The creature that entered and caused the ability to trigger will also get a +1/+1 counter,"),
  (7124, "The damage dealt by Balefire Dragon's triggered ability isn't combat damage."),
  (7125, "The delirium ability of Traverse the Ulvenwald allows you to find a nonbasic land card."),
  (7126, "The effect of Captivating Vampire's activated ability has no duration. You retain control of"),
  (7127, "The emblem grants the activated ability to your creatures. Use the power of the creature as the"),
  (7128, "The emblem's triggered ability counters the first spell an opponent casts on each turn, not"),
  (7129, "The emblem's triggered ability looks for the actual amount of mana spent to cast the spell. If"),
  (7130, "The exiled card returns to the battlefield immediately after Faith Unbroken leaves the"),
  (7131, "The first ability of Voice of the Blessed triggers just once for each life-gaining event, no"),
  (7132, "The first ability of both Restless Bloodseeker and Bloodsoaked Reveler will trigger if you"),
  (7133, "The land card you return to your hand can be one you just milled or it can be one that was"),
  (7134, "The last ability is a triggered ability, not an activated ability. It doesn't allow you to"),
  (7135, "The mana cost and mana value of the spell are unchanged. Rooftop Storm only changes what you"),
  (7136, "The mana value of Lightning Axe is 1, no matter which additional cost you paid."),
  (7137, "The mana value of a creature spell with emerge isn't affected by whether its emerge cost is"),
  (7138, "The mana value of a permanent that's a double-faced card with its back face up is the mana"),
  (7139, "The mana value of the back face of a double-faced card is the mana value of its front face. The"),
  (7140, "The number of card types matters, not the number of cards. For example, Epitaph Golem (an"),
  (7141, "The number of creature cards in your graveyard is counted when Spider Spawning resolves."),
  (7142, "The number of creature cards in your graveyard is counted when the third ability of Garruk, the"),
  (7143, "The power and toughness of the Elemental token will change as the number of instant and sorcery"),
  (7144, "The power and toughness of the Zombie token are set as it's created based on the card as it"),
  (7145, "The power of the blocking creature and that of Howling Chorus are compared only at the moment"),
  (7146, "The power of the blocking creature and that of Shrill Howler are compared only at the moment"),
  (7147, "The process is repeated until you decline to put a land card onto the battlefield."),
  (7148, "The second ability of Garruk, the Veil-Cursed doesn't target a creature. However, when that"),
  (7149, "The set of creatures affected by Chittering Host's triggered ability is determined as the"),
  (7150, "The set of creatures affected by Inspiring Captain's ability is determined as the ability"),
  (7151, "The set of creatures affected by Odric's ability and how they are affected is determined as the"),
  (7152, "The set of creatures affected by the first ability of Arlinn, Embraced by the Moon is"),
  (7153, "The set of creatures affected by the triggered ability is determined as the ability resolves."),
  (7154, "The source of the damage is Blazing Torch, not the equipped creature. However, the equipped"),
  (7155, "The target creature with flying is chosen when the ability triggers and goes on the stack. You"),
  (7156, "The token copies exactly what was printed on the original permanent and nothing else (unless"),
  (7157, "The triggered ability can target any permanent, including one that's untapped or one that you"),
  (7158, "The triggered ability resolves before Decimator of the Provinces enters the battlefield, so it"),
  (7159, "The upkeep step is before the draw step, after the untap step. Asylum Visitor's first ability"),
  (7160, "The value of X is determined only once, as Bloodtithe Harvester's last ability resolves."),
  (7161, "The value of X will constantly update as the number of cards in your graveyard changes."),
  (7162, "Thermo-Alchemist's triggered ability resolves before the spell that caused it to trigger. It"),
  (7163, "To determine the total cost of a spell, start with the mana cost or alternative cost (such as a"),
  (7164, "To determine the total cost of a spell, start with the mana cost or alternative cost (such as a"),
  (7165, "To determine the total cost of a spell, start with the mana cost or alternative cost you're"),
  (7166, "To trigger the Werewolf's back face's transform ability, a single player must have cast two or"),
  (7167, "Token creatures dying never cause Soulcipher Board's last ability to trigger."),
  (7168, "Transforming is part of the triggered ability that puts invitation counters on Wedding"),
  (7169, "Unless a token is a copy of another permanent or was explicitly given a name by the effect that"),
  (7170, "Unlike Skirsdag High Priest itself, the two other creatures you tap to activate its ability"),
  (7171, "Untapping an attacking creature doesn't cause it to be removed from combat."),
  (7172, "Voldaren Ambusher's ability cares whether an opponent lost life this turn, not how their life"),
  (7173, "Voldaren Ambusher's ability counts the number of Vampires you control as it resolves. If"),
  (7174, "Voldaren Bloodcaster's last ability checks how many Blood tokens you have both as it triggers"),
  (7175, "Wedding Announcement keeps its invitation counters as it transforms into Wedding Festivity."),
  (7176, "Wedding Announcement's ability looks back in time to the combat phase of this turn, even if it"),
  (7177, "When Docent of Perfection transforms into Final Iteration, the instant or sorcery spell that's"),
  (7178, "When Liliana's first ability resolves, first the player whose turn it is chooses a card in hand"),
  (7179, "When Liliana's third ability resolves, you put each permanent the player controls into one of"),
  (7180, "When Neglected Heirloom transforms, it remains attached to the creature it's attached to. If"),
  (7181, "When Thing in the Ice's triggered ability transforms it, Awoken Horror's ability will trigger"),
  (7182, "When an effect returns the exiled card \"under your control,\" you control it indefinitely after"),
  (7183, "When determining how much damage a creature with trample may assign to the player or"),
  (7184, "When the ability that transforms Arlinn Kord into Arlinn, Embraced by the Moon (or vice versa)"),
  (7185, "When you cast a spell using a card's disturb ability, the card is put onto the stack with its"),
  (7186, "While a spell is on the stack, it is neither in your graveyard nor in exile, so it won't"),
  (7187, "While resolving Furyblade Vampire's triggered ability, you can't discard multiple cards to"),
  (7188, "You can activate Duskwatch Recruiter's first ability in response to its triggered ability."),
  (7189, "You can activate Liliana's first ability even if some or all players will be unable to discard"),
  (7190, "You can activate the ability Lunarch Mantle grants to your enchanted creature by sacrificing"),
  (7191, "You can activate the ability of Olivia's Dragoon more than once in a turn, even if it already"),
  (7192, "You can control two of this permanent, one front-face up and the other back-face up, at the"),
  (7193, "You can sacrifice Falkenrath Torturer itself to activate its ability."),
  (7194, "You can sacrifice Indulgent Aristocrat to pay the cost of its own activated ability."),
  (7195, "You can sacrifice the creature Demonmail Hauberk is equipping in order to equip it to another"),
  (7196, "You can tap any untapped creature you control, including one you haven't controlled"),
  (7197, "You can't activate Griselbrand's ability if you have 6 or less life."),
  (7198, "You can't activate a loyalty ability of Arlinn Kord and later that turn after she transforms"),
  (7199, "You can't activate a loyalty ability of Garruk Relentless and later that turn after he"),
  (7200, "You can't cast Clear Shot unless you choose a creature you control and a creature you don't"),
  (7201, "You can't discard Edgar's Awakening just because you want to. In order to discard it, a rule or"),
  (7202, "You can't pay more life than you have."),
  (7203, "You can't sacrifice Biolume Egg unless another effect allows you to."),
  (7204, "You can't sacrifice a Blood token to pay multiple costs."),
  (7205, "You can't target the same creature twice to put two +1/+1 counters on it."),
  (7206, "You check your life total to see if Chalice of Life transforms only when its ability resolves."),
  (7207, "You choose all targets for the spell after revealing cards you want to splice, including any"),
  (7208, "You choose one of the modes even if no player will lose the game. Players will still gain or"),
  (7209, "You choose which player, planeswalker, or battle each token is attacking as you create the"),
  (7210, "You control Bound by Moonsilver even while it enchants an opponent's creature. Only you can"),
  (7211, "You don't add or remove loyalty counters from Garruk Relentless when he transforms into Garruk,"),
  (7212, "You don't choose a target for Sorin's second ability at the time you activate it. Rather, a"),
  (7213, "You may reveal the card even if it's not an instant or sorcery. Whether or not you reveal it,"),
  (7214, "You may sacrifice a creature with a mana value of 0, such as a token creature that's not a copy"),
  (7215, "You may sacrifice a creature with mana value greater than or equal to the emerge cost. If you"),
  (7216, "You may sacrifice any two lands with the subtype Island to activate Biolume Serpent's ability,"),
  (7217, "You must choose two appropriate cards if able."),
  (7218, "You must follow the normal timing permissions and restrictions of the Zombie spell you cast"),
  (7219, "You must pay all costs for spells cast via Chandra's last two abilities. For the middle"),
  (7220, "You must pay the costs to cast that Zombie spell. If it has an alternative cost, you may cast"),
  (7221, "You must sacrifice exactly one creature to cast this spell; you can't cast it without"),
  (7222, "You must still pay any mandatory additional costs, such as exiling a creature card from your"),
  (7223, "You repeat the process as part of Cultivator Colossus's triggered ability's resolution. If the"),
  (7224, "You reveal all cards you intend to splice at the same time. Each individual card can be spliced"),
  (7225, "You'll add mana at the beginning of the next main phase whether or not Conduit of Storms (or"),
  (7226, "You'll create a Human Soldier token if you control any Equipment, not just one attached to the"),
  (7227, "You'll create only one token, no matter how many Equipment you control beyond the first."),
  (7228, "Your starting life total is the life total you began the game with. For most two-player")
] == none

end Mtg.Engine.InrRulingTests.Part4
