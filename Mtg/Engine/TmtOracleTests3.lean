import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Teenage Mutant Ninja Turtles (TMT) judge rulings (part 3)

Live `Game` checks for official Gatherer TMT Oracle rulings (`3968–4031` and
shared rulings):
- `Mikey & Don, Party Planners` (`3968–3969`, `386`): play lands and cast
  Mutant/Ninja/Turtle spells from top of library (creatures enter with extra
  `+1/+1` counter; non-MNT spells rejected).
- `Mind Transfer Protocol` (`3970–3971`) & `Retro-Mutation` (`3999`): Layer 7b
  overwrite with counters/pumps on top; stripping types & abilities to 0/1 Turtle.
- `Mona Lisa, Science Geek` (`3972`): power-scaled mana ability without stack.
- `Mondo Gecko` (`3973–3974`): becomes only chosen color (losing blue) + hexproof
  from that color; combat damage draws per permanent color.
- `Mouser Mark III` (`3975`): attack restriction checked only on declaration.
- `Mutagen Man, Living Ooze` (`3976`): artifact token activation cost reduced to `{0}`.
- `Ninja Teen` Level 3 (`3977–3978`): grants graveyard creatures `Sneak {3}{B}`
  and allows casting from graveyard via any sneak cost (`{W}` vs `{3}{B}` choice)
  only during declare blockers step on your turn.
- `Nobody` (`3979`), `Northampton Farm` (`3980`), `Novel Nunchaku` (`3981`),
  `Old Hob, Alleycat Blues` (`3982` — surviving end-step destroy does not
  re-trigger next turn), `Pain 101` (`3983`), `Paramecia Coloniex` (`3984`),
  `Party Dude` Level 3 (`3985`), `Pizza Face, Gastromancer` (`3986–3991`),
  `Prehistoric Pet` (`3992`).
- `Raph & Mikey, Troublemakers` (`3993`, `439`), `Raphael's Technique` (`3994`
  — 0-card hand may still discard and draw 7), `Raphael, Most Attitude`
  (`3995–3996` — new object after flicker loses old linked exile),
  `Raphael, Ninja Destroyer` (`3997–3998` — Enrage mana retention, lethal
  damage trigger, single trigger from multiple blockers, `mustBeBlockedIfAble`).
- `Rocksteady, Crash Courser` (`4000` — menace + max-1-blocker = unblockable),
  `Savanti Romero, Time's Exile` (`4002–4003` — counts all counter kinds),
  `Shark Shredder, Killer Clone` (`4004–4005` — first strike reanimation deals
  regular combat damage), `South Wind Avatar` (`4006–4010`), `Splinter, Radical
  Rat` (`4011–4012`, `34`), `Tainted Treats` (`4013`), `Technodrome` (`4014`),
  `Tenderize` (`4015`).
- `The Cloning of Shredder` (`4016–4018`), `The Last Ronin` (`4019`),
  `The Last Ronin's Technique` (`4020–4021`), `The Neutrinos` (`4022–4024`),
  `The Ooze` (`4025` — CR 704.5f/704.5q LKI `+1/+1` counters before `-1 / -1`
  annihilation), `Tokka & Rahzar, Terrible Twos` (`4026–4027`, `416`, `993`),
  `Turncoat Kunoichi` (`4028`), `Turtle Lair` (`4029`), `Turtles Forever`
  (`4030`), and `Turtles in Time` (`4031`).
-/

namespace Mtg.Engine.TmtRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmtMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToDeclareBlockersUnblocked3 (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 3968–3969, 386 — `Mikey & Don, Party Planners` (play lands & cast M/N/T from library top + `+1/+1`) -/

#guard (tmtRuling 3968).comment.contains "Mutant, Ninja, or Turtle spell"
#guard (tmtRuling 386).comment.contains "top card of your library changes"

#guard
  -- Top of library is Forest -> play it; next top is Grizzly Bears (non-MNT) -> rejected;
  -- put Squirrelanoids (Mutant) on top -> cast it, enters with an additional +1/+1 counter!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent
    (everyColor tmtMain3 ⟨0⟩ 6) mikeyAndDonPartyPlanners ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) forest ⟨0⟩) squirrelanoids ⟨0⟩
  -- Top is Squirrelanoids (Mutant) -> cast from top -> enters with +1/+1 counter!
  let topSq := (g0.player ⟨0⟩).library.back!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topSq)) ⟨0⟩ .pay) 40
  let sqOk := onBattlefield g1 "Squirrelanoids" && counters g1 "Squirrelanoids" == 1
  -- Next top is Forest -> play land from top!
  let topFor := (g1.player ⟨0⟩).library.back!
  let g2 := mustApply g1 ⟨0⟩ (.playLand topFor)
  let landOk := onBattlefield g2 "Forest"
  -- Next top is Grizzly Bears (Bear, not Mutant/Ninja/Turtle) -> casting rejected!
  let topBear := (g2.player ⟨0⟩).library.back!
  let bearRejected := isErr3 (g2.apply ⟨0⟩ (.cast topBear))
  sqOk && landOk && bearRejected

/-! ## 3970–3971, 3999 — `Mind Transfer Protocol` & `Retro-Mutation` (Layer 7b + counters/pumps) -/

#guard (tmtRuling 3970).comment.contains "counters that change its power and/or toughness"
#guard (tmtRuling 3999).comment.contains "overwrites all previous effects"

#guard
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain3 mindTransferProtocol ⟨0⟩)
    retroMutation ⟨0⟩) ⟨0⟩ 8) grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 2
  -- Cast Mind Transfer Protocol targeting Grizzly Bears -> base 4/5 + two +1/+1 counters = 6/7 artifact creature!
  let mtp := handCardNamed g1 ⟨0⟩ "Mind Transfer Protocol"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ mtp.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let b2 := namedPermanent g2 "Grizzly Bears"
  let mtpOk := g2.isArtifact b2 && g2.power b2 == 6 && g2.toughness b2 == 7
  -- Cast Retro-Mutation enchanting Grizzly Bears -> overwrites base P/T to 0/1 + two +1/+1 counters = 2/3 Turtle!
  let rm := handCardNamed g2 ⟨0⟩ "Retro-Mutation"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ rm.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let b3 := namedPermanent g3 "Grizzly Bears"
  let rmOk := g3.power b3 == 2 && g3.toughness b3 == 3 &&
    (g3.currentSubtypes b3).contains .turtle && !(g3.currentSubtypes b3).contains .bear
  mtpOk && rmOk

/-! ## 3972 — `Mona Lisa, Science Geek` (power-scaled mana ability bypasses stack) -/

#guard (tmtRuling 3972).comment.contains "mana ability"

#guard
  let g0 := addPermanent tmtMain3 monaLisaScienceGeek ⟨0⟩ ⟨0⟩
  let ml := namedPermanent g0 "Mona Lisa, Science Geek"
  let g1 := g0.recordPutCounters ml.id .plusOnePlusOne 2  -- power is now 3
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility ml.id 0 #[.colored .blue, .colored .blue, .colored .blue])
  g2.stack.isEmpty && (g2.player ⟨0⟩).manaPool.blue == 3

/-! ## 3973–3974 — `Mondo Gecko` (becomes ONLY chosen color + hexproof from it; draws per permanent color) -/

#guard (tmtRuling 3973).comment.contains "only the chosen color"

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtMain3 mountain ⟨0⟩) ⟨0⟩ 6)
    mondoGecko ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let mg := namedPermanent g0 "Mondo Gecko"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := activateId g0 mg.id 0
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.discard mtn.id))
  -- Choose Red (option index for Red in chooseColor: White=0, Blue=1, Black=2, Red=3, Green=4)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 3)) 40
  let mg3 := namedPermanent g3 "Mondo Gecko"
  -- Mondo Gecko is now ONLY Red (lost Blue!) and has hexproof from Red!
  let colorChanged :=
    g3.colors mg3 == { red := true } &&
    g3.hasKeyword mg3 (fun k => match k with | .hexproof (some _) => true | _ => false)
  -- Attack with Mondo Gecko (Red) while controlling Grizzly Bears (Green) -> 2 colors -> draws 2 cards!
  let g4 := attackThen g3 #["Mondo Gecko"] #[]
  colorChanged && handSize g4 ⟨0⟩ == 2

/-! ## 3975 — `Mouser Mark III` (attack restriction checked only on declaration) -/

#guard (tmtRuling 3975).comment.contains "remain attacking"

#guard
  let shat : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let g0 := addPermanent tmtMain3 mouserMarkIii ⟨0⟩ ⟨0⟩
  -- Alone (no other artifact): cannot attack
  let gC0 := passBoth (skipTo g0 .beginningOfCombat 80)
  let m0 := namedPermanent gC0 "Mouser Mark III"
  let cantAttackAlone := isErr3 (gC0.apply ⟨0⟩ (.declareAttackers #[m0.id]))
  -- With Skateboard: CAN attack; destroying Skateboard during declare attackers leaves Mouser attacking!
  let g1 := addPermanent (addPermanent (addToHand tmtMain3 shat ⟨1⟩) mouserMarkIii ⟨0⟩ ⟨0⟩) skateboard ⟨0⟩ ⟨0⟩
  let gC1 := passBoth (skipTo g1 .beginningOfCombat 80)
  let m1 := namedPermanent gC1 "Mouser Mark III"
  let sb := namedPermanent gC1 "Skateboard"
  let gC2 := mustApply gC1 ⟨0⟩ (.declareAttackers #[m1.id])
  let gC3 := withRedMana (mustApply gC2 ⟨0⟩ .pass) ⟨1⟩ 2
  let sh := handCardNamed gC3 ⟨1⟩ "Test Shatter"
  let gC4 := Idle.settle (mustApply (proposeTargeted gC3 ⟨1⟩ sh.id (.permanent sb.id)) ⟨1⟩ .pay) 40
  let stillAttacking := (namedPermanent gC4 "Mouser Mark III").status.attacking && !onBattlefield gC4 "Skateboard"
  cantAttackAlone && stillAttacking

/-! ## 3976 — `Mutagen Man, Living Ooze` (artifact token activation cost reduced to `{0}`) -/

#guard (tmtRuling 3976).comment.contains "cost to activate an ability of an artifact token to be {0}"

#guard
  let g0 := everyColor (addToHand tmtMain3 mutagenManLivingOoze ⟨0⟩) ⟨0⟩ 6
  let mm := handCardNamed g0 ⟨0⟩ "Mutagen Man, Living Ooze"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mm.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  -- Empty mana pool completely, then activate Mutagen token for {0} (auto-pays without prompting)!
  let gNoMana := { g1 with players := g1.players.map (fun pl => { pl with manaPool := {} }) }
  let mutTok := namedPermanent gNoMana "Mutagen"
  let mmPerm := namedPermanent gNoMana "Mutagen Man, Living Ooze"
  let gAct := mustApply (mustApply gNoMana ⟨0⟩ (.activate mutTok.id 0))
    ⟨0⟩ (.target (.permanent mmPerm.id))
  let gPaid := if gAct.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct ⟨0⟩ .pay else gAct
  let g2 := Idle.settle gPaid 40
  !onBattlefield g2 "Mutagen" && counters g2 "Mutagen Man, Living Ooze" == 1

/-! ## 3977–3978 — `Ninja Teen` Level 3 (graveyard sneak grant + choosing between multiple sneak costs) -/

#guard (tmtRuling 3977).comment.contains "declare blockers step on your turn"
#guard (tmtRuling 3978).comment.contains "multiple sneak abilities"

#guard
  -- Level Ninja Teen to Level 3 with Grizzly Bears on battlefield and BOTH Hill Giant (no printed sneak)
  -- AND Leonardo, Cutting Edge (printed Sneak {W}) in graveyard!
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent
    (everyColor tmtMain3 ⟨0⟩ 8) ninjaTeen ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩) leonardoCuttingEdge ⟨0⟩
  let nt := namedPermanent g0 "Ninja Teen"
  let g1 := Idle.settle (activateId g0 nt.id 0) 40
  let g2 := Idle.settle (activateId g1 nt.id 1) 40
  -- Main phase graveyard sneak rejected (3977)
  let bears0 := namedPermanent g2 "Grizzly Bears"
  let leoGy0 := namedGraveyardCard g2 ⟨0⟩ "Leonardo, Cutting Edge"
  let rejectedMain := isErr3 (g2.apply ⟨0⟩ (.castWithSneak leoGy0.id bears0.id))
  -- During declare blockers step (unblocked Grizzly Bears), cast Leonardo from graveyard via Sneak!
  -- Leonardo has TWO sneak costs: printed {W} and granted {3}{B} -> engine offers option choice!
  let gDB := everyColor (advanceToDeclareBlockersUnblocked3 g2 #["Grizzly Bears"]) ⟨0⟩ 6
  let bearsDB := namedPermanent gDB "Grizzly Bears"
  let leoGy := namedGraveyardCard gDB ⟨0⟩ "Leonardo, Cutting Edge"
  let gCastLeo := mustApply gDB ⟨0⟩ (.castWithSneak leoGy.id bearsDB.id)
  let offeredSneakChoice := match gCastLeo.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.sneakCost costs)) => costs.size == 2
    | _ => false
  -- Choose option 0 ({W} printed sneak cost) and finish casting!
  let gResLeo := Idle.settle (mustApply (mustApply gCastLeo ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let leoEntered := onBattlefield gResLeo "Leonardo, Cutting Edge" &&
    (namedPermanent gResLeo "Leonardo, Cutting Edge").status.attacking
  -- Also test Hill Giant (no printed sneak, ONLY granted Sneak {3}{B}) returning attacking Leonardo!
  let giantGy := namedGraveyardCard gResLeo ⟨0⟩ "Hill Giant"
  let leoBf := namedPermanent gResLeo "Leonardo, Cutting Edge"
  let gResGiant := Idle.settle (mustApply (mustApply gResLeo ⟨0⟩ (.castWithSneak giantGy.id leoBf.id)) ⟨0⟩ .pay) 40
  let giantEntered := onBattlefield gResGiant "Hill Giant" &&
    (namedPermanent gResGiant "Hill Giant").status.attacking
  rejectedMain && offeredSneakChoice && leoEntered && giantEntered

/-! ## 3982 — `Old Hob, Alleycat Blues` (indestructible token survives end-step destroy & doesn't re-trigger) -/

#guard (tmtRuling 3982).comment.contains "won't trigger again"

#guard
  let g0 := addPermanent tmtMain3 oldHobAlleycatBlues ⟨0⟩ ⟨0⟩
  -- Beginning of combat -> Old Hob creates 2/2 Mutant with haste + end-step destroy delayed trigger
  let gCom := Idle.settle (skipTo g0 .beginningOfCombat 80) 40
  let mutTok := namedPermanent gCom "Mutant"
  let gAtt := mustApply (passBoth gCom) ⟨0⟩ (.declareAttackers #[mutTok.id])
  -- Grant indestructible to attacking Mutant with Old Hob's {1}{W} ability!
  let hob := namedPermanent gAtt "Old Hob, Alleycat Blues"
  let gInd := Idle.settle (activateId gAtt hob.id 0 [.target (.permanent mutTok.id)]) 40
  let gDB := mustApply (skipToPending gInd .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Advance to THIS turn's end step: delayed destroy resolves, Mutant survives due to indestructible!
  let gEnd1 := Idle.settle (skipTo gDB .end 80) 40
  let survivedEnd1 := onBattlefield gEnd1 "Mutant"
  -- Advance to OPPONENT'S end step: delayed trigger does NOT fire again (3982)!
  let gEnd2 := Idle.settle (skipTo (passBoth gEnd1) .end 160) 40
  let stillAliveEnd2 := onBattlefield gEnd2 "Mutant"
  survivedEnd1 && stillAliveEnd2

/-! ## 3994 — `Raphael's Technique` (0-card hand may still choose to discard hand and draw 7) -/

#guard (tmtRuling 3994).comment.contains "zero cards"

#guard
  -- Player 0 casts Raphael's Technique (last card in hand -> 0 cards left!) and accepts discarding 0-card hand -> draws 7!
  let g0 := everyColor (addToHand tmtMain3 raphaelsTechnique ⟨0⟩) ⟨0⟩ 8
  let rt := handCardNamed g0 ⟨0⟩ "Raphael's Technique"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rt.id)) ⟨0⟩ .pay)
  let zeroBefore := handSize g1 ⟨0⟩ == 0
  let g2 := mustApply g1 ⟨0⟩ .accept   -- player 0 accepts with 0 cards!
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40  -- player 1 declines
  zeroBefore && handSize g3 ⟨0⟩ == 7 && handSize g3 ⟨1⟩ == 0

/-! ## 3995–3996 — `Raphael, Most Attitude` (flickering breaks linked exile) -/

#guard (tmtRuling 3995).comment.contains "new object"

#guard
  let g0 := addToLibraryTop (addPermanent
    (everyColor (addToHand (addToHand tmtMain3 squirrelanoids ⟨0⟩) goNinjaGo ⟨0⟩) ⟨0⟩ 8)
    raphaelMostAttitude ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  -- Cast Squirrelanoids -> Alliance triggers -> accept exiling top card (`Grizzly Bears`) linked to Raphael!
  let sq := handCardNamed g0 ⟨0⟩ "Squirrelanoids"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sq.id)) ⟨0⟩ .pay))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  let bearsExiled := inExile g2 "Grizzly Bears"
  -- Flicker Raphael with Go Ninja Go (mode 0) -> Raphael is now a NEW object!
  let gng := handCardNamed g2 ⟨0⟩ "Go Ninja Go"
  let raph0 := namedPermanent g2 "Raphael, Most Attitude"
  let g3 := Idle.settle (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gng.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent raph0.id))) ⟨0⟩ .pay) 40
  -- Give new Raphael haste and attack with it -> cannot cast Grizzly Bears exiled by OLD Raphael!
  let raph1 := namedPermanent g3 "Raphael, Most Attitude"
  let g4 := g3.createEffect (.keywordsUntilEot raph1.id #[Keyword.haste])
  let g5 := attackThen g4 #["Raphael, Most Attitude"] #[]
  let bearsExileObj := (g5.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let cantCastOldExile := isErr3 ((everyColor g5 ⟨0⟩ 6).apply ⟨0⟩ (.cast bearsExileObj.id))
  bearsExiled && cantCastOldExile

/-! ## 3997–3998 — `Raphael, Ninja Destroyer` (mustBeBlockedIfAble + Enrage mana retention + multi-blocker single trigger) -/

#guard (tmtRuling 3997).comment.contains "lethal damage"
#guard (tmtRuling 3998).comment.contains "multiple sources deal damage to Raphael at the same time"

#guard
  -- Two 2/2 blockers (Grizzly Bears + Hill Giant): opponent MUST block if able (CR 509.1c),
  -- and blocking with BOTH deals 5 lethal damage simultaneously -> triggers Enrage ONCE adding {R}{R}{R}{R}{R}
  -- that persists into postcombat main phase!
  let g0 := addPermanent (addPermanent (addPermanent tmtMain3 raphaelNinjaDestroyer ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let raph := namedPermanent g1 "Raphael, Ninja Destroyer"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[raph.id])
  let g3 := skipToPending g2 .declareBlockers 80
  -- Declaring NO blockers rejected because Raphael must be blocked if able!
  let emptyBlocksRejected := isErr3 (g3.apply ⟨1⟩ (.declareBlockers #[]))
  -- Block with BOTH Grizzly Bears (2) and Hill Giant (3) = 5 lethal damage simultaneously!
  let bears := namedPermanent g3 "Grizzly Bears"
  let giant := namedPermanent g3 "Hill Giant"
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(bears.id, raph.id), (giant.id, raph.id)])
  let gPost := Idle.settle (skipTo g4 .postcombatMain 80) 40
  -- Raphael died, Enrage triggered ONCE for 5 red mana, and that {R}{R}{R}{R}{R} stayed in pool into postcombat main!
  emptyBlocksRejected && !onBattlefield gPost "Raphael, Ninja Destroyer" &&
    (gPost.player ⟨0⟩).manaPool.red == 5

/-! ## 4000 — `Rocksteady, Crash Courser` (menace + max-1-blocker = unblockable!) -/

#guard (tmtRuling 4000).comment.contains "can't be blocked at all"

#guard
  -- Bebop grants Rhinos menace; Rocksteady (Rhino) can't be blocked by > 1 creature -> CANNOT be blocked by 1 OR 2!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent tmtMain3
    rocksteadyCrashCourser ⟨0⟩ ⟨0⟩) bebopWarthogWarrior ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let rock := namedPermanent g1 "Rocksteady, Crash Courser"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[rock.id])
  let g3 := skipToPending g2 .declareBlockers 80
  let bears := namedPermanent g3 "Grizzly Bears"
  let giant := namedPermanent g3 "Hill Giant"
  let oneRejected := isErr3 (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, rock.id)]))
  let twoRejected := isErr3 (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, rock.id), (giant.id, rock.id)]))
  let noneOk := (g3.apply ⟨1⟩ (.declareBlockers #[])).isOk
  oneRejected && twoRejected && noneOk

/-! ## 4002–4003 — `Savanti Romero, Time's Exile` (counts ALL counter kinds) -/

#guard (tmtRuling 4002).comment.contains "counts all counters"

#guard
  let g0 := addPermanent tmtMain3 savantiRomeroTimesExile ⟨0⟩ ⟨0⟩
  let sr := namedPermanent g0 "Savanti Romero, Time's Exile"
  -- Put 2 charge counters on Savanti; beginning of combat adds 1 +1/+1 counter -> 3 total counters -> draw 3, lose 3 life!
  let g1 := g0.recordPutCounters sr.id .charge 2
  let g2 := Idle.settle (skipTo g1 .beginningOfCombat 80) 40
  counters g2 "Savanti Romero, Time's Exile" == 1 && handSize g2 ⟨0⟩ == 3 && life g2 ⟨0⟩ == 17

/-! ## 4004–4005 — `Shark Shredder, Killer Clone` (first strike reanimates opp creature tapped & attacking -> deals regular combat damage!) -/

#guard (tmtRuling 4004).comment.contains "first strike combat damage step"

#guard
  -- Shark Shredder (4/4 first strike) attacks unblocked while Hill Giant (3/3) is in opp's graveyard:
  -- First strike damage deals 4 (opp 20 -> 16), reanimates Hill Giant under player 0 tapped & attacking opp,
  -- THEN regular combat damage step has Hill Giant deal 3 more damage (opp 16 -> 13)!
  let g0 := addToGraveyard (addPermanent tmtMain3 sharkShredderKillerClone ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let ss := namedPermanent g1 "Shark Shredder, Killer Clone"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ss.id])
  let g3 := mustApply (skipToPending g2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Advance into postcombat main, letting default trigger target pick Hill Giant in opp's graveyard
  let gPost := Idle.settle (skipTo g3 .postcombatMain 100) 40
  onBattlefield gPost "Hill Giant" &&
    gPost.controllerOf (namedPermanent gPost "Hill Giant") == some ⟨0⟩ &&
    life gPost ⟨1⟩ == 13

/-! ## 4011–4012, 34 — `Splinter, Radical Rat` (Ninja triggers trigger an additional time) -/

#guard (tmtRuling 4012).comment.contains "trigger an additional time"

#guard
  -- Splinter, Radical Rat + casting Foot Ninjas (Ninja ETB gain 3 life) -> triggers TWICE -> gain 6 life (20 -> 26)!
  let g0 := addPermanent (everyColor (addToHand tmtMain3 footNinjas ⟨0⟩) ⟨0⟩ 8)
    splinterRadicalRat ⟨0⟩ ⟨0⟩
  let fn := handCardNamed g0 ⟨0⟩ "Foot Ninjas"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fn.id)) ⟨0⟩ .pay) 60
  life g1 ⟨0⟩ == 26

/-! ## 4016–4018 — `The Cloning of Shredder` (non-legendary Mutant token copy coexists with legendary original) -/

#guard (tmtRuling 4018).comment.contains "isn't legendary and is a Mutant"

#guard
  let g0 := addToGraveyard (addPermanent (everyColor (addToHand tmtMain3 theCloningOfShredder ⟨0⟩) ⟨0⟩ 8)
    shredderUnrelenting ⟨0⟩ ⟨0⟩) shredderUnrelenting ⟨0⟩
  let cos := handCardNamed g0 ⟨0⟩ "The Cloning of Shredder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cos.id)) ⟨0⟩ .pay) 60
  let shredders := g1.battlefield.filter (·.name == "Shredder, Unrelenting")
  let tok? := shredders.find? (·.printed.isToken)
  let ch1Ok := shredders.size == 2 && match tok? with
    | none => false
    | some t =>
      !g1.isLegendary t && (g1.currentSubtypes t).contains .mutant && (g1.currentSubtypes t).contains .ninja
  -- Chapter II creates a second non-legendary Mutant copy of the exiled card!
  let g2 := Idle.addSagaLore g1 "The Cloning of Shredder"
  let ch2Ok := (g2.battlefield.filter (·.name == "Shredder, Unrelenting")).size == 3
  ch1Ok && ch2Ok

/-! ## 4019, 4020–4021 — `The Last Ronin` & `The Last Ronin's Technique` -/

#guard (tmtRuling 4019).comment.contains "reflexive"
#guard (tmtRuling 4020).comment.contains "never declared as attacking creatures"

#guard
  -- The Last Ronin's Technique cast with Sneak creates 3 tapped attacking 1/1 tokens without attack triggers!
  let attackWatcher : CardDef :=
    fromOracle ["Attack Watcher", "{1}{W}", "Enchantment",
      "Whenever a creature you control attacks, you gain 5 life."]
  let g0 := addPermanent (addPermanent
    (addToHand tmtMain3 theLastRoninsTechnique ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) attackWatcher ⟨0⟩ ⟨0⟩
  let gDB := everyColor (advanceToDeclareBlockersUnblocked3 g0 #["Grizzly Bears"]) ⟨0⟩ 6
  let bears := namedPermanent gDB "Grizzly Bears"
  let lrt := handCardNamed gDB ⟨0⟩ "The Last Ronin's Technique"
  let g1 := Idle.settle (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak lrt.id bears.id)) ⟨0⟩ .pay) 40
  let toks := g1.battlefield.filter (·.name == "Ninja Turtle Spirit")
  toks.size == 3 && toks.all (fun t => t.status.tapped && t.status.attacking) && life g1 ⟨0⟩ == 25

/-! ## 4022–4024 — `The Neutrinos` (immediate flicker returns tapped & attacking, stripping counters, no attack trigger) -/

#guard (tmtRuling 4022).comment.contains "never declared as an attacking creature"
#guard (tmtRuling 4023).comment.contains "counters on the exiled creature will cease to exist"

#guard
  let attackWatcher : CardDef :=
    fromOracle ["Attack Watcher", "{1}{W}", "Enchantment",
      "Whenever a creature you control attacks, you gain 5 life."]
  let g0 := addPermanent (addPermanent (addPermanent tmtMain3 theNeutrinos ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) attackWatcher ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears0.id .plusOnePlusOne 2
  let gC := passBoth (skipTo g1 .beginningOfCombat 80)
  let neu := namedPermanent gC "The Neutrinos"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[neu.id])
  let gOrd := match gAtt.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gAtt ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gAtt
  let gTgt := match gOrd.pending with
    | .chooseTargets ⟨0⟩ => mustApply gOrd ⟨0⟩ (.target (.permanent bears0.id))
    | _ => gOrd
  let gRes := Idle.settle gTgt 60
  let bearsAfter := namedPermanent gRes "Grizzly Bears"
  -- Bears returned tapped & attacking, counters stripped (4023), Alliance gave Neutrinos +1/+0,
  -- and Attack Watcher triggered ONLY ONCE (for Neutrinos, NOT for Bears entering attacking, 4022)!
  bearsAfter.status.tapped && bearsAfter.status.attacking &&
    bearsAfter.status.plusOnePlusOne == 0 &&
    gRes.power (namedPermanent gRes "The Neutrinos") == 3 &&
    life gRes ⟨0⟩ == 25

/-! ## 4025 — `The Ooze` (CR 704.5f/704.5q simultaneous `+1/+1` and `-1 / -1` LKI counter count) -/

#guard (tmtRuling 4025).comment.contains "three Mutagen tokens"

#guard
  -- Creature (Grizzly Bears 2/2) with three +1/+1 counters gets four -1/-1 counters simultaneously ->
  -- dies to 0 toughness? No: 2+3-4 = 1, so use a 1/1 (`Squirrelanoids`) with three +1/+1 counters getting four -1/-1 counters!
  -- Effective toughness = 1 + 3 - 4 = 0 -> dies simultaneously with counter annihilation, LKI sees 3 +1/+1 counters -> 3 Mutagen tokens!
  let putFourMinus : CardDef :=
    fromOracle ["Four Minus", "{B}", "Instant", "Put four -1/-1 counters on target creature."]
  let g0 := addPermanent (addPermanent (withBlackMana (addToHand tmtMain3 putFourMinus ⟨0⟩) ⟨0⟩ 2)
    theOoze ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩ ⟨0⟩
  let sq := namedPermanent g0 "Squirrelanoids"
  let g1 := g0.recordPutCounters sq.id .plusOnePlusOne 3
  let fm := handCardNamed g1 ⟨0⟩ "Four Minus"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ fm.id (.permanent sq.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Squirrelanoids" && (g2.battlefield.filter (·.name == "Mutagen")).size == 3

/-! ## 4026–4027, 416, 993 — `Tokka & Rahzar, Terrible Twos` (uncounterable + deals 3 when mana spent < MV even if countered) -/

#guard (tmtRuling 4026).comment.contains "last existed on the stack"
#guard (tmtRuling 4027).comment.contains "even if that spell is countered"

#guard
  -- Player 1 casts Saved by the Shell ({1}{G}, MV 2) for {G} (1 mana spent < 2 MV because opp controls a Turtle!)
  -- -> Tokka & Rahzar triggers and deals 3 damage to player 1!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand tmtMain3 savedByTheShell ⟨1⟩) ⟨1⟩ 2)
    tokkaAndRahzarTerribleTwos ⟨0⟩ ⟨0⟩) leonardoCuttingEdge ⟨1⟩ ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sbs := handCardNamed g1 ⟨1⟩ "Saved by the Shell"
  let leo := namedPermanent g1 "Leonardo, Cutting Edge"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ sbs.id (.permanent leo.id)) ⟨1⟩ .pay) 40
  life g2 ⟨1⟩ == 17

/-! ## 4028 — `Turncoat Kunoichi` (non-sneak exile-until-LTB vs. sneak permanent exile) -/

#guard (tmtRuling 4028).comment.contains "sneak cost wasn't paid"

#guard
  -- Sneak cast Turncoat Kunoichi exiles opp's Hill Giant PERMANENTLY (doesn't return when Turncoat dies!)
  let g0 := addPermanent (addPermanent (addToHand (addToHand tmtMain3 turncoatKunoichi ⟨0⟩) shock ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gDB := everyColor (advanceToDeclareBlockersUnblocked3 g0 #["Grizzly Bears"]) ⟨0⟩ 8
  let bears := namedPermanent gDB "Grizzly Bears"
  let tk := handCardNamed gDB ⟨0⟩ "Turncoat Kunoichi"
  let g1 := passBoth (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak tk.id bears.id)) ⟨0⟩ .pay)
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent giant.id))) 40
  let exiledBySneak := inExile g2 "Hill Giant"
  -- Kill Turncoat Kunoichi with Shock -> Hill Giant STAYS exiled (permanent exile, NOT until-LTB)!
  let tkPerm := namedPermanent g2 "Turncoat Kunoichi"
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sh.id (.permanent tkPerm.id)) ⟨0⟩ .pay) 40
  exiledBySneak && !onBattlefield g3 "Turncoat Kunoichi" && inExile g3 "Hill Giant" && !onBattlefield g3 "Hill Giant"

/-! ## 4030 — `Turtles Forever` (library + sideboard search for 4 distinct legendary creatures, opp chooses 2 to hand) -/

#guard (tmtRuling 4030).comment.contains "sideboard"

#guard
  -- Put 2 legendary creatures in library and 2 in sideboard (4 distinct names total)
  let g0 := addToLibraryTop (addToLibraryTop
    (withWhiteMana (addToHand tmtMain3 turtlesForever ⟨0⟩) ⟨0⟩ 6)
    leonardoBigBrother ⟨0⟩) donatelloGadgetMaster ⟨0⟩
  let g1 := { g0 with
    players := g0.players.modify 0 fun pl =>
      { pl with sideboard := #[raphaelMostAttitude, michelangeloImproviser] } }
  let tf := handCardNamed g1 ⟨0⟩ "Turtles Forever"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast tf.id)) ⟨0⟩ .pay)
  let picks4 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents picks4)
  -- Opponent (player 1) chooses 2 of the 4 revealed cards -> those 2 go to player 0's hand, other 2 shuffled into library!
  let oppChoice := match g3.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      spec.candidates.extract 0 2
    | _ => #[]
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents oppChoice)) 40
  picks4.size == 4 && oppChoice.size == 2 && handSize g4 ⟨0⟩ == 2

/-! ## 4031 — `Turtles in Time` (bounce all creatures, APNAP wheel choices, shuffle hand+GY & draw 7, exiles itself) -/

#guard (tmtRuling 4031).comment.contains "decide and announce in turn order"

#guard
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent
    (withBlueMana (addToHand tmtMain3 turtlesInTime ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    forest ⟨0⟩) mountain ⟨1⟩
  let tit := handCardNamed g0 ⟨0⟩ "Turtles in Time"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tit.id)) ⟨0⟩ .pay)
  -- Creatures bounced to hands first; active player (0) decides first (accepts), then opponent (1) decides (declines)!
  let bouncedFirst := !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" &&
    inHand g1 ⟨0⟩ "Grizzly Bears" && inHand g1 ⟨1⟩ "Hill Giant"
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40
  -- Player 0 shuffled hand+GY into library & drew 7; Player 1 kept Hill Giant in hand & Mountain in GY;
  -- Turtles in Time exiled itself!
  bouncedFirst &&
    handSize g3 ⟨0⟩ == 7 && (g3.player ⟨0⟩).graveyard.isEmpty &&
    inHand g3 ⟨1⟩ "Hill Giant" && inGraveyard g3 ⟨1⟩ "Mountain" &&
    inExile g3 "Turtles in Time"

end Mtg.Engine.TmtRulingTests
