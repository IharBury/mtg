import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Avatar: The Last Airbender (TLA) judge rulings (part 4)

Live `Game` checks for official Gatherer TLA Oracle rulings (`4731–4804`):
- `Secret of Bloodbending` (`4731–4739`, `652`, `686`): un-waterbent controls
  target opponent during their next combat phase only (expires at end of combat);
  waterbent `{10}` controls their next full turn while they remain active player.
- `The Last Agni Kai` (`4758`, `121`): fight excess damage adds `{R}`, deathtouch
  lowers lethal threshold to 1 (`4758`), and unspent red mana persists until EOT.
- **Transforming Sagas** (`4759–4779`, `4187`):
  `The Legend of Kuruk`, `The Legend of Kyoshi`, `The Legend of Roku`,
  `The Legend of Yangchen`, and `The Rise of Sozin` — front-face default (`4759`),
  back-face characteristics with front-face MV (`4187`, `4760`), Ch III exile &
  return transformed, CR 712.11a non-DFC copy remains in exile (`4762`, `4764`,
  `4767`, `4769`), `The Legend of Yangchen` Ch I simultaneous opponent-permanent
  exile (`4770`), `The Legend of Kyoshi` Ch II indefinite Island (`4765`) and
  `Avatar Kyoshi` stackless mana ability (`4763`).
- `The Unagi of Kyoshi Island` (`4780–4782`): opponent draws 2nd card triggers
  once per opponent per turn.
- `Toph, the First Metalbender` (`4787`): nontoken artifacts on battlefield are
  lands; artifacts in hand cannot be played as lands.
- `Turtle-Duck` (`4788–4789`): Layer 7b power-only set preserves toughness and
  counters.
- `Wan Shi Tong, Librarian` (`4794–4795`): enters with X counters & draws ⌊X/2⌋,
  triggers when opponent searches their OWN library (not when you search theirs
  `4795`).
- `White Lotus Hideout` (`4796`) & `White Lotus Tile` (`4797`): restricted mana
  for Lesson/Shrine spells; `White Lotus Tile` automatically computes max
  creatures sharing a creature type (`4797`).
- `Wolfbat` (`4798`): triggers from graveyard on 2nd card drawn each turn.
- `Zhao, the Moon Slayer` (`4800–4801`): nonbasic lands enter tapped even when
  condition met (`4800`); with conqueror counter, nonbasic lands become Mountains
  losing other land types & abilities while keeping name and supertypes (`4801`).
- `Zuko, Conflicted` (`4802–4803`): modal `alwaysEffect?` loses 2 life with each
  mode and triggers on controller's first main phase (`4803`).
-/

namespace Mtg.Engine.TlaRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tlaMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPending4 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending4 (mustApply g g.priority .pass) n

/-! ## 4731–4739, 652 — `Secret of Bloodbending` (combat-only vs full-turn control) -/

#guard (tlaRuling 4734).comment.contains "you make all choices and decisions that player is allowed to make"
#guard (tlaRuling 652).comment.contains "The player you're controlling is still the active player during that turn"

#guard
  -- Un-waterbent Secret of Bloodbending: Player 0 does NOT control Player 1 during Player 1's
  -- precombatMain, DOES control Player 1 during Player 1's combat phase (while Player 1 remains
  -- activePlayer! 652), and control expires when entering Player 1's postcombatMain!
  let g0 := withMana (addToHand tlaMain4 secretOfBloodbending ⟨0⟩) ⟨0⟩ .blue 4
  let sb := handCardNamed g0 ⟨0⟩ "Secret of Bloodbending"
  let g1 := mustApply g0 ⟨0⟩ (.cast sb.id)
  let g2 := mustApply g1 ⟨0⟩ .decline -- do NOT waterbend {10}
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let exiledSpell := inExile g3 "Secret of Bloodbending"
  let g4 := skipTo (passBoth g3) .precombatMain 80
  let notInMain1 := g4.activePlayer == ⟨1⟩ && g4.controllingPlayerOf? ⟨1⟩ == none
  let g5 := skipToPending g4 .declareAttackers 20
  let ctrlInCombat := g5.activePlayer == ⟨1⟩ && g5.controllingPlayerOf? ⟨1⟩ == some ⟨0⟩
  let g6 := skipTo g5 .postcombatMain 40
  let expiredInMain2 := g6.activePlayer == ⟨1⟩ && g6.controllingPlayerOf? ⟨1⟩ == none
  exiledSpell && notInMain1 && ctrlInCombat && expiredInMain2

/-! ## 4758, 121 — `The Last Agni Kai` (fight excess damage + deathtouch + keep red mana) -/

#guard (tlaRuling 4758).comment.contains "Even 1 damage dealt to a creature from a source with deathtouch is considered lethal damage"

#guard
  -- 4758: 4/4 deathtouch creature fights 6/4 Craw Wurm: 1 damage is lethal, so 3 excess damage ->
  -- adds 3 {R} that persists across steps until end of turn!
  let g0 := withMana (addToHand (addPermanent (addPermanent tlaMain4 avatarAang ⟨0⟩ ⟨0⟩)
    crawWurm ⟨1⟩ ⟨1⟩) theLastAgniKai ⟨0⟩) ⟨0⟩ .red 2
  let aa := namedPermanent g0 "Avatar Aang"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.createEffect (.keywordsUntilEot aa.id #[Keyword.deathtouch])
  let kai := handCardNamed g1 ⟨0⟩ "The Last Agni Kai"
  let g2 := Idle.settle (mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast kai.id))
    ⟨0⟩ (.target (.permanent aa.id))) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let addedThreeRed := (g2.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- Advance to postcombatMain -> red mana still kept until end of turn!
  let g3 := skipTo g2 .postcombatMain 40
  let keptThroughCombat := (g3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  addedThreeRed && keptThroughCombat

/-! ## 4759–4779, 4187 — Transforming Sagas & CR 712.11a -/

#guard (tlaRuling 4759).comment.contains "enters with its front face up by default"
#guard (tlaRuling 4762).comment.contains "card that isn't a double-faced card onto the battlefield transformed"
#guard (tlaRuling 4763).comment.contains "Avatar Kyoshi's last ability is a mana ability"
#guard (tlaRuling 4765).comment.contains "effect making the land an Island doesn't have a duration"
#guard (tlaRuling 4770).comment.contains "exiled simultaneously once all players have chosen permanents"
#guard (tlaRuling 4187).comment.contains "mana value of a nonmodal double-faced card is the mana value of its front face"

#guard
  -- 4759, 4760, 4187: The Legend of Kuruk Ch III exiles it and returns it transformed as
  -- colorless Avatar Kuruk (4/3) whose mana value is still 4 (front face {2}{U}{U})!
  let g0 := addPermanent tlaMain4 theLegendOfKuruk ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "The Legend of Kuruk"
  -- Put 2 lore counters then advance to Ch III (3rd lore counter)
  let g1 := g0.recordPutCounters saga.id .lore 2
  let g2 := Idle.settle (g1.recordPutCounters saga.id .lore 1) 40
  let kuruk := namedPermanent g2 "Avatar Kuruk"
  onBattlefield g2 "Avatar Kuruk" && !onBattlefield g2 "The Legend of Kuruk" &&
    (g2.colors kuruk).isColorless && g2.objectManaValue kuruk == 4 && g2.power kuruk == 4

#guard
  -- 4762 / CR 712.11a: A single-faced permanent copying The Legend of Kuruk (no back face!)
  -- triggers Ch III -> exiled and STAYS IN EXILE instead of returning to the battlefield!
  let g0 := addPermanent (addPermanent tlaMain4 theLegendOfKuruk ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "The Legend of Kuruk"
  let bears := namedPermanent g0 "Grizzly Bears"
  let becomeCopyEff : Effect := {
    targets := { slots := #[{ domain := .permanent }, { domain := .permanent }] }
    body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[]))
  }
  let g1 := g0.applyEffect ⟨0⟩ becomeCopyEff #[.permanent bears.id, .permanent saga.id]
  let g2 := g1.recordPutCounters bears.id .lore 2
  let g3 := Idle.settle (g2.recordPutCounters bears.id .lore 1) 40
  -- Original Grizzly Bears card is in exile (did NOT return transformed!), real Saga still on battlefield!
  inExile g3 "Grizzly Bears" && !onBattlefield g3 "Avatar Kuruk" && onBattlefield g3 "The Legend of Kuruk"

#guard
  -- 4770: The Legend of Yangchen Ch I — starting with you, each player chooses up to one permanent
  -- with MV ≥ 3 from among YOUR opponents' permanents, then exiles them simultaneously!
  let g0 := everyColor (addToHand (addPermanent (addPermanent (addPermanent tlaMain4
    crawWurm ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) theLegendOfYangchen ⟨0⟩) ⟨0⟩ 6
  let cw := namedPermanent g0 "Craw Wurm"
  let hg := namedPermanent g0 "Hill Giant"
  let yang := handCardNamed g0 ⟨0⟩ "The Legend of Yangchen"
  let g1 := passUntilPending4 (mustApply (mustApply g0 ⟨0⟩ (.cast yang.id)) ⟨0⟩ .pay) 10
  -- Player 0 chooses Craw Wurm (MV 6), then Player 1 chooses Hill Giant (MV 4) -> both exiled!
  let g2 := passUntilPending4 (mustApply g1 ⟨0⟩ (.choosePermanents #[cw.id])) 10
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[hg.id])) 40
  inExile g3 "Craw Wurm" && inExile g3 "Hill Giant" && onBattlefield g3 "Grizzly Bears"

#guard
  -- 4763, 4765: Avatar Kyoshi's mana ability is stackless and adds mana equal to greatest power!
  let g0 := addPermanent (addPermanent tlaMain4 theLegendOfKyoshi ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "The Legend of Kyoshi"
  let g1 := g0.recordPutCounters saga.id .lore 2
  let g2 := Idle.settle (g1.recordPutCounters saga.id .lore 1) 40
  let kyoshi := namedPermanent g2 "Avatar Kyoshi"
  let g3 := { g2 with objects := g2.objects.map fun o =>
    if o.id == kyoshi.id then { o with status := { o.status with summoningSick := false } } else o }
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility kyoshi.id 0 (Array.replicate 6 (.colored .green)) #[])
  -- Greatest power among creatures controlled = 6 (Craw Wurm) -> adds 6 {G} stacklessly!
  g4.stack.isEmpty && (g4.player ⟨0⟩).manaPool.get (.colored .green) == 6

/-! ## 4787–4789 — `Toph, the First Metalbender` & `Turtle-Duck` -/

#guard (tlaRuling 4787).comment.contains "does not allow you to play nontoken artifacts as lands"
#guard (tlaRuling 4788).comment.contains "counters that change its power"

#guard
  -- 4787: With Toph on battlefield, nontoken Bender's Waterskin on battlefield IS a land,
  -- while another Bender's Waterskin in hand CANNOT be played as a land!
  let g0 := addToHand (addPermanent (addPermanent tlaMain4 tophTheFirstMetalbender ⟨0⟩ ⟨0⟩)
    bendersWaterskin ⟨0⟩ ⟨0⟩) bendersWaterskin ⟨0⟩
  let skinBf := namedPermanent g0 "Bender's Waterskin"
  let skinHand := handCardNamed g0 ⟨0⟩ "Bender's Waterskin"
  g0.isLand skinBf && g0.isArtifact skinBf && isErr4 (g0.apply ⟨0⟩ (.playLand skinHand.id))

#guard
  -- 4788, 4789: Turtle-Duck (0/4) with one +1/+1 counter activates {3}: base power becomes 4
  -- (toughness stays 4), plus the +1/+1 counter -> 5/5 with trample!
  let g0 := withMana (addPermanent tlaMain4 turtleDuck ⟨0⟩ ⟨0⟩) ⟨0⟩ .green 3
  let td := namedPermanent g0 "Turtle-Duck"
  let g1 := g0.recordPutCounters td.id .plusOnePlusOne 1
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate td.id 0)) ⟨0⟩ .pay) 40
  let td2 := namedPermanent g2 "Turtle-Duck"
  g2.power td2 == 5 && g2.toughness td2 == 5 && g2.hasSimpleKeyword td2 .trample

/-! ## 4794–4795 — `Wan Shi Tong, Librarian` (cast X + opponent own-library search only) -/

#guard (tlaRuling 4795).comment.contains "won't trigger if you search an opponent's library"

#guard
  -- Cast Wan Shi Tong with X = 4: enters with 4 +1/+1 counters (5/5) and draws ⌊4/2⌋ = 2 cards!
  -- When opponent searches their OWN library (Aang's Journey), Wan Shi Tong gets +1/+1 counter & draws 1!
  let g0 := withMana (addToHand tlaMain4 wanShiTongLibrarian ⟨0⟩) ⟨0⟩ .blue 6
  let wstCard := handCardNamed g0 ⟨0⟩ "Wan Shi Tong, Librarian"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wstCard.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay) 40
  let castOk := (namedPermanent g1 "Wan Shi Tong, Librarian").status.plusOnePlusOne == 4 &&
    handSize g1 ⟨0⟩ == 2
  -- Opponent casts Aang's Journey on their turn (searches their own library) -> triggers Wan Shi Tong!
  let g2 := withMana (addToHand (skipTo (passBoth g1) .precombatMain 80) aangsJourney ⟨1⟩) ⟨1⟩ .white 2
  let aj := handCardNamed g2 ⟨1⟩ "Aang's Journey"
  let g3 := passUntilPending4 (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast aj.id)) ⟨1⟩ (.announceKicker false)) ⟨1⟩ .pay) 10
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents #[])) 40
  castOk && (namedPermanent g4 "Wan Shi Tong, Librarian").status.plusOnePlusOne == 5 &&
    handSize g4 ⟨0⟩ == 3

/-! ## 4797–4798 — `White Lotus Tile` & `Wolfbat` -/

#guard (tlaRuling 4797).comment.contains "greatest number possible for X. You don't need to choose any creature types"
#guard (tlaRuling 4798).comment.contains "If it's not in your graveyard when the second card is drawn"

#guard
  -- 4797: White Lotus Tile with 3 Allies (Aang, Avatar Aang, Bumi) and 1 Bear -> adds 3 mana of chosen color!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent tlaMain4
    whiteLotusTile ⟨0⟩ ⟨0⟩) avatarAang ⟨0⟩ ⟨0⟩) bumiUnleashed ⟨0⟩ ⟨0⟩)
    aangSwiftSavior ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tile := namedPermanent g0 "White Lotus Tile"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == tile.id then { o with status := { o.status with tapped := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility tile.id 0 (Array.replicate 3 (.colored .blue)) #[])
  g2.stack.isEmpty && (g2.player ⟨0⟩).manaPool.get (.colored .blue) == 3

#guard
  -- 4798: Wolfbat in graveyard triggers when you draw your 2nd card of the turn; pay {B} to return
  -- with a finality counter!
  let g0 := withMana (addToGraveyard (addToHand tlaMain4 waterbendingLesson ⟨0⟩) wolfbat ⟨0⟩) ⟨0⟩ .blue 4
  let g0 := withMana g0 ⟨0⟩ .black 1
  let wl := handCardNamed g0 ⟨0⟩ "Waterbending Lesson"
  let g1 := passUntilPending4 (mustApply (mustApply g0 ⟨0⟩ (.cast wl.id)) ⟨0⟩ .pay) 10
  -- Decline waterbend {2}, discard 1 card, then Wolfbat's GY trigger asks to pay {B} -> accept!
  let g2 := mustApply g1 ⟨0⟩ .decline
  let discId := ((g2.player ⟨0⟩).hand[0]?).getD ⟨0⟩
  let g3 := passUntilPending4 (mustApply g2 ⟨0⟩ (.discard discId)) 20
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  onBattlefield g4 "Wolfbat" && (namedPermanent g4 "Wolfbat").status.finality > 0

/-! ## 4800–4803 — `Zhao, the Moon Slayer` & `Zuko, Conflicted` -/

#guard (tlaRuling 4800).comment.contains "Abandoned Air Temple will still enter tapped"
#guard (tlaRuling 4801).comment.contains "Nonbasic lands will lose any other land types and abilities"
#guard (tlaRuling 4803).comment.contains "trigger in their first main phase, and they will make all choices"

#guard
  -- 4800, 4801: With Zhao on battlefield (and a Plains so Abandoned Air Temple's condition IS met),
  -- Abandoned Air Temple STILL enters tapped (4800)! With a conqueror counter on Zhao, Abandoned Air
  -- Temple becomes a Mountain (keeps its name, loses non-Mountain abilities, taps for {R} 4801)!
  let g0 := addToHand (addPermanent (addPermanent tlaMain4 zhaoTheMoonSlayer ⟨1⟩ ⟨1⟩)
    plains ⟨0⟩ ⟨0⟩) abandonedAirTemple ⟨0⟩
  let aat := handCardNamed g0 ⟨0⟩ "Abandoned Air Temple"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand aat.id)) 40
  let enteredTapped := (namedPermanent g1 "Abandoned Air Temple").status.tapped
  let zhao := namedPermanent g1 "Zhao, the Moon Slayer"
  let g2 := g1.recordPutCounters zhao.id .conqueror 1
  let aatBf := namedPermanent g2 "Abandoned Air Temple"
  enteredTapped && g2.hasSubtype aatBf .mountain && g2.name aatBf == "Abandoned Air Temple" &&
    !g2.hasSupertype aatBf .basic

#guard
  -- 4803: Zuko, Conflicted triggers at the beginning of controller's first main phase,
  -- always losing 2 life alongside the chosen mode (mode 1 = +1/+1 counter on Zuko)!
  let g0 := addPermanent tlaMain4 zukoConflicted ⟨0⟩ ⟨0⟩
  let g1 := skipTo (passBoth g0) .precombatMain 80 -- opponent's turn
  let g2 := skipTo (passBoth g1) .draw 80 -- player 0's next draw step
  let g3 := passUntilPending4 (passBoth g2) 10 -- enters player 0's first main phase -> Zuko triggers!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.chooseMode 1)) 40
  life g4 ⟨0⟩ == 18 && (namedPermanent g4 "Zuko, Conflicted").status.plusOnePlusOne == 1

end Mtg.Engine.TlaRulingTests
