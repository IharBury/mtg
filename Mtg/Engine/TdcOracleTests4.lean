import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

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

namespace Mtg.Engine.TdcRulingTests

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

#guard (tdcRuling 6593).comment.contains "If Territorial Hellkite didn't attack during your last combat"
#guard (tdcRuling 6595).comment.contains "Territorial Hellkite must attack the chosen player if able, not a planeswalker"
#guard (tdcRuling 6596).comment.contains "after a player is chosen at random for Territorial Hellkite but before it attacks"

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

#guard (tdcRuling 6601).comment.contains "counts all tokens you created that turn prior to the ability resolving, including both noncreature tokens and creature tokens"
#guard (tdcRuling 6602).comment.contains "that token has not been \"created.\" It won't count for Thalisse's ability"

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

#guard (tdcRuling 6409).comment.contains "Curse of Opulence's triggered ability resolves after attackers have been declared"
#guard (tdcRuling 6410).comment.contains "Each Curse's ability triggers only once, no matter how many creatures are attacking"
#guard (tdcRuling 6411).comment.contains "A player is attacking another player if they control a creature that's attacking that player"
#guard (tdcRuling 6412).comment.contains "won't trigger if only a planeswalker controlled by the enchanted player is attacked"
#guard (tdcRuling 6413).comment.contains "If you enchant yourself with one of these Curses"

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

#guard (tdcRuling 32).comment.contains "A spell cast using flashback will always be exiled afterward"
#guard (tdcRuling 6492).comment.contains "allows you to cast adventurer cards in your graveyard as Adventures and omen cards in your graveyard as Omens using the flashback it grants"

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

#guard (tdcRuling 6559).comment.contains "An Aura spell requires a target, as defined by its enchant ability"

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

#guard (tdcRuling 6514).comment.contains "Necromantic Selection doesn't overwrite any of the creature's colors or types"
#guard (tdcRuling 6515).comment.contains "If the creature is normally colorless, it will simply become black"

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

#guard (tdcRuling 6640).comment.contains "you may put a -0/-1 counter on Wall of Roots to make its toughness 0"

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

#guard (tdcRuling 6587).comment.contains "A Dragon card is a card with the creature type Dragon in its type line"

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

#guard (tdcRuling 6439).comment.contains "The numbers you may choose include 0 and 10"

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

#guard (tdcRuling 6465).comment.contains "Putting your commander onto the battlefield this way isn't the same as casting that commander"
#guard (tdcRuling 6466).comment.contains "You'll return the commander to the command zone only if it's still on the battlefield"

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

#guard (tdcRuling 6484).comment.contains "If the token can't attack for any reason"
#guard (tdcRuling 6485).comment.contains "Mentor compares the power of the creature with mentor with that of the target creature"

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

#guard (tdcRuling 6401).comment.contains "All three of the milled cards are put into your graveyard at the same time. If there is more than one creature card among those cards, the last ability triggers only once"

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

#guard (tdcRuling 6405).comment.contains "The ability that defines Consuming Aberration's power and toughness works in all zones"
#guard (tdcRuling 6406).comment.contains "resolves before the spell that caused it to trigger"
#guard (tdcRuling 6407).comment.contains "If an opponent has no land cards in their library, all the cards from that library will be revealed and put into their graveyard"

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

end Mtg.Engine.TdcRulingTests
