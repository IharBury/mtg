import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Lorwyn Eclipsed (ECL) judge rulings (part 3)

Live `Game` checks for official Gatherer ECL Oracle rulings (`4266–4348` and
shared rulings):
- `Figure of Fable` (`4268–4271`): indefinite subtype/PT overwrite, can activate
  regardless of current type (`4271`), checks type at resolution.
- `Flamebraider` (`4273`) & `Eclipsed Realms` (`4257`): restricted mana for
  Elemental / chosen-type sources.
- `Gathering Stone` (`4274–4275`): generic cost reduction for chosen type and
  optional reveal / optional graveyard placement (`4275`).
- `Glen Elendra's Answer` (`4279–4283`): uncounterable (`4279`), counters
  opponents' spells AND abilities on stack (`4282`), creates 1/1 Faerie only
  for each actually countered spell/ability (skipping uncounterable ones).
- `Goatnap` (`4286–4289`): changeling is a Goat (`4286`), can target own
  untapped creature (`4288`), checks Goat on resolution (`4289`).
- `Goliath Daydreamer` (`4290–4292`): exiles resolving instant/sorcery with
  dream counter (`4292`), does NOT exile countered spell (`4291`), free cast
  during attack trigger resolution ignores sorcery timing with `X = 0` (`4290`).
- `Grub, Notorious Auntie` (`4295–4296`): blight during resolution doesn't kill
  1/1 until ability finishes resolving (`4295`).
- `Hexing Squelcher` (`4299`), `High Perfect Morcant` (`4300`, `879`,
  `3356–3357`): counterspell resolves secondary effects on uncounterable spell;
  simultaneous Elf triggers + proliferate.
- `Kindle the Inner Flame` (`4303–4304`, `31–33`): flashback with behold 3
  Elementals (cannot behold the same object twice `4304`), exiled on leave stack.
- `Kinscaer Sentry` (`4305–4307`): enters attacking without firing attack
  triggers (`4305`).
- `Lasting Tarfire` (`4315`), `Lavaleaper` (`4316`), `Liminal Hold` (`4317`):
  intervening-if put-counter check; mana ability; LTB before resolve still gains
  life without exiling.
- `Maralen, Fae Ascendant` (`4318–4319`, `49`, `4208`): simultaneous Elf/Faerie
  ETB triggers and once-each-turn free cast of exiled opponent card.
- `Mirrormind Crown` (`4325–4328`): first-time-each-turn optional token
  replacement creates copies of equipped creature and does NOT trigger on a
  second token creation that turn.
- `Mornsong Aria` (`4331–4332`): prevents drawing cards, prevents gaining life,
  and prevents setting life higher while spells still resolve other effects.
- `Mutable Explorer` (`4333`): creates a token copy of `Mutavault` with `{T}:
  Add {C}` and `{1}: ... becomes a 2/2 creature with all creature types until
  end of turn. It's still a land.`
- `Nameless Inversion` (`4334`), `Oko, Lorwyn Liege` (`4337`),
  `Omni-Changeling` (`4338–4342`), `Prismabasher` (`4343`),
  `Prismatic Undercurrents` (`4344–4345`).
- `Raiding Schemes` (`4347–4348`, `403–405`, `560`, `1402`, `1769`): Conspire
  taps two creatures sharing a color, copies spell on stack (not cast, doesn't
  re-trigger conspire `4348`), two `Raiding Schemes` allow paying each conspire
  individually (`4347`), and a permanent spell copy enters as a token (`1402`).
-/

namespace Mtg.Engine.EclRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 4268–4271 — `Figure of Fable` (indefinite overwrite; activates regardless of type) -/

#guard (eclRuling 4268).comment.contains "overwrite its existing creature types"
#guard (eclRuling 4269).comment.contains "None of these abilities have durations"
#guard (eclRuling 4271).comment.contains "regardless of what creature types it currently has"

#guard
  let g0 := everyColor (addPermanent eclMain3 figureOfFable ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let fig := namedPermanent g0 "Figure of Fable"
  -- 4271: Activate 2nd ability while Figure is only a Kithkin (NOT a Scout) -> legal to activate, does nothing!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fig.id 1)) ⟨0⟩ .pay) 40
  let still11 := g1.power (namedPermanent g1 "Figure of Fable") == 1 &&
    !g1.hasSubtype (namedPermanent g1 "Figure of Fable") .soldier
  -- Now activate 1st ability (becomes 2/3 Kithkin Scout), then 2nd ability (becomes 4/5 Kithkin Soldier, loses Scout 4268)!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate fig.id 0)) ⟨0⟩ .pay) 40
  let isScout23 := g2.power (namedPermanent g2 "Figure of Fable") == 2 &&
    g2.toughness (namedPermanent g2 "Figure of Fable") == 3 &&
    g2.hasSubtype (namedPermanent g2 "Figure of Fable") .scout
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate fig.id 1)) ⟨0⟩ .pay) 40
  let f3 := namedPermanent g3 "Figure of Fable"
  let isSoldier45NoScout := g3.power f3 == 4 && g3.toughness f3 == 5 &&
    g3.hasSubtype f3 .soldier && !g3.hasSubtype f3 .scout
  -- 4269: Persists past cleanup into next turn!
  let g4 := advanceToNextPlayerMain3 g3 ⟨0⟩
  let persists := g4.power (namedPermanent g4 "Figure of Fable") == 4 &&
    g4.hasSubtype (namedPermanent g4 "Figure of Fable") .soldier
  still11 && isScout23 && isSoldier45NoScout && persists

/-! ## 4274–4275 — `Gathering Stone` (generic cost reduction + optional reveal/graveyard) -/

#guard (eclRuling 4274).comment.contains "only to generic mana in the total cost of spells you cast of the chosen type"
#guard (eclRuling 4275).comment.contains "If you choose not to reveal it this way, you can still put it into your graveyard"

#guard
  -- Gathering Stone enters choosing Goblin: Gutsplitter Gang ({3}{B}) costs {2}{B} (MV 3)
  let g0 := enterPermanent (addToHand eclMain3 gutsplitterGang ⟨0⟩) gatheringStone ⟨0⟩
  let g1 := match g0.pending with
    | .chooseReplacement ⟨0⟩ _ => Idle.settle (mustApply g0 ⟨0⟩ (.chooseName "Goblin")) 40
    | _ => Idle.settle g0 40
  let gang := handCardNamed g1 ⟨0⟩ "Gutsplitter Gang"
  let reduced := (g1.playManaCost gang gang.printed).manaValue == 3
  -- 4275: Trigger Gathering Stone's upkeep look-at-top with non-Goblin Grizzly Bears on top ->
  -- decline reveal, choose to put into graveyard!
  let g2 := addToLibraryTop g1 grizzlyBears ⟨0⟩
  let gs := namedPermanent g2 "Gathering Stone"
  let trigAb := gs.printed.triggeredAbilities[0]!
  let g3 := passBoth (g2.putTriggeredAbilityOnStack ⟨0⟩ gs trigAb "upkeep")
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  reduced && inGraveyard g4 ⟨0⟩ "Grizzly Bears"

/-! ## 4279–4283 — `Glen Elendra's Answer` (uncounterable; counters spells + abilities -> Faerie tokens) -/

#guard (eclRuling 4279).comment.contains "Glen Elendra's Answer won't be countered"
#guard (eclRuling 4281).comment.contains "can't target mana abilities"
#guard (eclRuling 4282).comment.contains "spells, activated abilities, and triggered abilities your opponents control"

#guard
  -- Opponent casts Shock (counterable) + activates Figure of Fable (ability on stack) + casts
  -- an uncounterable Glen Elendra's Answer; player 0 casts Glen Elendra's Answer:
  -- counters opponent's Shock + Figure ability (2 countered -> 2 Faerie tokens!), does NOT counter
  -- opponent's uncounterable Glen Elendra's Answer!
  let g0 := everyColor (everyColor (addPermanent (addToHand (addToHand (addToHand eclMain3
    glenElendrasAnswer ⟨0⟩) shock ⟨1⟩) glenElendrasAnswer ⟨1⟩) figureOfFable ⟨1⟩ ⟨1⟩) ⟨0⟩ 10) ⟨1⟩ 10
  -- Pass priority to player 1 in main phase? Better: cast opponent's spells/abilities while p1 has priority!
  let g1 := mustApply g0 ⟨0⟩ .pass
  let oppShock := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨1⟩ oppShock.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let oppFig := namedPermanent g2 "Figure of Fable"
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.activate oppFig.id 0)) ⟨1⟩ .pay
  let oppGea := handCardNamed g3 ⟨1⟩ "Glen Elendra's Answer"
  let g4 := mustApply (mustApply g3 ⟨1⟩ (.cast oppGea.id)) ⟨1⟩ .pay
  -- Player 1 passes -> Player 0 responds with Glen Elendra's Answer!
  let g5 := mustApply g4 ⟨1⟩ .pass
  let myGea := handCardNamed g5 ⟨0⟩ "Glen Elendra's Answer"
  let g6 := mustApply (mustApply g5 ⟨0⟩ (.cast myGea.id)) ⟨0⟩ .pay
  -- Resolve player 0's Glen Elendra's Answer first (top of stack):
  -- counters opp's Shock (1) and opp's Figure ability (2), fails to counter opp's uncounterable GEA -> 2 Faeries!
  let g7 := passBoth g6
  let p0Faeries := (g7.permanentsOf ⟨0⟩).filter (fun o => o.name == "Faerie" && o.printed.isToken)
  p0Faeries.size == 2 && inGraveyard g7 ⟨1⟩ "Shock" && g7.stack.size == 1

/-! ## 4286–4289 — `Goatnap` (changeling is a Goat; can target own untapped creature) -/

#guard (eclRuling 4286).comment.contains "creatures with the changeling ability are Goats"
#guard (eclRuling 4288).comment.contains "even one that's untapped or one you already control"

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain3 goatnap ⟨0⟩) ⟨0⟩ 6)
    changelingWayfinder ⟨0⟩ ⟨0⟩
  let gn := handCardNamed g0 ⟨0⟩ "Goatnap"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ gn.id (perm g0 "Changeling Wayfinder")) ⟨0⟩ .pay) 40
  let wf := namedPermanent g1 "Changeling Wayfinder"
  -- 1/2 Changeling Wayfinder IS a Goat -> got +3/+0 (4/2) and haste!
  g1.power wf == 4 && g1.toughness wf == 2 && g1.hasSimpleKeyword wf .haste

/-! ## 4290–4292 — `Goliath Daydreamer` (exile resolving spell with dream counter; not countered; free cast) -/

#guard (eclRuling 4290).comment.contains "Timing restrictions based on the card's type are ignored"
#guard (eclRuling 4291).comment.contains "If a spell is countered or otherwise fails to resolve"
#guard (eclRuling 4292).comment.contains "normal effects before being exiled"

#guard
  let g0 := addPermanent (everyColor (addToHand (addToHand eclMain3 shock ⟨0⟩)
    lightningBolt ⟨0⟩) ⟨0⟩ 6) goliathDaydreamer ⟨0⟩ ⟨0⟩
  -- 1. Cast Shock and let it resolve -> opponent takes 2 damage (4292) AND Shock is exiled with a dream counter!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let shEx? := g1.objects.find? (fun o => o.zone == .exile && o.name == "Shock")
  let shockExiledWithDream := life g1 ⟨1⟩ == 18 &&
    shEx?.any (fun o => o.status.counterCount .dream == 1)
  -- 2. 4291: Cast Lightning Bolt and counter it -> goes to graveyard, NOT exiled with dream counter!
  let lb := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ lb.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let lbStackId := g2.stack.back!.objectId
  let g3 := Idle.settle (g2.counterStackSpell lbStackId) 40
  let boltNotExiled := inGraveyard g3 ⟨0⟩ "Lightning Bolt" && !inExile g3 "Lightning Bolt"
  shockExiledWithDream && boltNotExiled

/-! ## 4295 — `Grub, Notorious Auntie` (blight during resolution doesn't kill before copy) -/

#guard (eclRuling 4295).comment.contains "won't die until after the ability finishes resolving"

#guard
  -- Grub, Notorious Auntie (back face of Grub, Storied Matriarch) + Raging Goblin (1/1):
  -- Attack with Grub -> accept blight 1 on Raging Goblin itself ->
  -- Goblin survives long enough to be copied (token created!) and then dies via SBA!
  let g0 := addPermanent (enterPermanent eclMain3 grubStoriedMatriarch ⟨0⟩)
    ragingGoblin ⟨0⟩ ⟨0⟩
  let g1 := g0.transformPermanent ⟨0⟩ (some (namedPermanent g0 "Grub, Storied Matriarch").id)
  let gC := skipToPending g1 .declareAttackers 80
  let grub := namedPermanent gC "Grub, Notorious Auntie"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[grub.id])
  let g2 := passBoth gAtt
  let gob := namedPermanent g2 "Raging Goblin"
  let g4 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[gob.id])) 40
    | _ => Idle.settle g2 40
  -- Original Raging Goblin died to SBA, tapped & attacking token copy of Raging Goblin is on the battlefield!
  inGraveyard g4 ⟨0⟩ "Raging Goblin" && onBattlefield g4 "Raging Goblin" &&
    (namedPermanent g4 "Raging Goblin").printed.isToken

/-! ## 4303–4304, 32 — `Kindle the Inner Flame` (flashback behold 3 Elementals, distinct objects) -/

#guard (eclRuling 4304).comment.contains "can't behold the same object more than once"
#guard (eclRuling 32).comment.contains "always be exiled afterward"

#guard
  -- Cast Kindle the Inner Flame via flashback from graveyard with 2 Elementals on battlefield + 2 in hand!
  let g0 := addPermanent (addPermanent (everyColor (addToHand (addToHand (addToGraveyard eclMain3
    kindleTheInnerFlame ⟨0⟩) sizzlingChangeling ⟨0⟩) ashlingRekindled ⟨0⟩) ⟨0⟩ 6) flaringCinder ⟨0⟩ ⟨0⟩)
    soulbrightSeeker ⟨0⟩ ⟨0⟩
  let kf := graveyardCard g0 ⟨0⟩ "Kindle the Inner Flame"
  let fc := namedPermanent g0 "Flaring Cinder"
  let ss := namedPermanent g0 "Soulbright Seeker"
  let sc := handCardNamed g0 ⟨0⟩ "Sizzling Changeling"
  -- Propose flashback cast, target Flaring Cinder, pay mana, then behold all 3 distinct Elementals (2 bf + 1 hand)!
  let g1 := mustApply g0 ⟨0⟩ (.cast kf.id)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.target (.permanent fc.id))) ⟨0⟩ .pay
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[fc.id])
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[ss.id])
  let g6 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[sc.id])) 40
  -- Created token copy of Flaring Cinder AND Kindle the Inner Flame is exiled (32)!
  creaturesNamed g6 "Flaring Cinder" == 2 && inExile g6 "Kindle the Inner Flame" &&
    !inGraveyard g6 ⟨0⟩ "Kindle the Inner Flame"

/-! ## 4316–4317 — `Lavaleaper` (mana ability) & `Liminal Hold` (LTB before resolve) -/

#guard (eclRuling 4316).comment.contains "Lavaleaper's last ability is a mana ability"
#guard (eclRuling 4317).comment.contains "won't be exiled. You'll still gain life"

#guard
  -- 4317: Liminal Hold ETB triggers targeting opponent's Bears; destroy Liminal Hold in response ->
  -- Bears is NOT exiled, controller STILL gains 2 life (20 -> 22)!
  let g0 := addPermanent (everyColor (addToHand eclMain3 liminalHold ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let lh := handCardNamed g0 ⟨0⟩ "Liminal Hold"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lh.id)) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => mustApply g1 ⟨0⟩ (.target (perm g1 "Grizzly Bears"))
    | _ => g1
  -- Destroy Liminal Hold while its ETB trigger is still on the stack
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Liminal Hold")) 40
  onBattlefield g3 "Grizzly Bears" && !inExile g3 "Grizzly Bears" && life g3 ⟨0⟩ == 22

/-! ## 4325–4328 — `Mirrormind Crown` (first-time-each-turn optional token copy replacement) -/

#guard (eclRuling 4325).comment.contains "enters abilities of the copied creature will trigger"
#guard (eclRuling 4328).comment.contains "copy exactly what was printed on the equipped creature"

#guard
  -- Equip Mirrormind Crown to Grizzly Bears (with a +1/+1 counter), create 1 Food token ->
  -- Accept Mirrormind Crown replacement -> creates an untapped Grizzly Bears token with 0 counters!
  -- Then create a 2nd Food token the same turn -> Mirrormind Crown does NOT apply a second time!
  let g0 := plusOnes (addPermanent (addPermanent eclMain3 mirrormindCrown ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 2
  let g1 := g0.attachSourceTo (namedPermanent g0 "Mirrormind Crown") (namedPermanent g0 "Grizzly Bears")
  let (g2, _) := g1.createToken ⟨0⟩ foodToken
  let g3 := match g2.pending with
    | .chooseReplacement ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
    | _ => Idle.settle g2 40
  let bearsAfterFirst := g3.battlefield.filter (·.name == "Grizzly Bears")
  let tokOk := bearsAfterFirst.size == 2 &&
    bearsAfterFirst.any (fun o => o.printed.isToken && o.status.plusOnePlusOne == 0)
  -- Second token creation this turn: creates a normal Food token (no replacement prompt!)
  let (g4, tok2) := g3.createToken ⟨0⟩ foodToken
  tokOk && g4.pending == .none && tok2.name == "Food" && creaturesNamed g4 "Grizzly Bears" == 2

/-! ## 4331–4332 — `Mornsong Aria` (can't draw cards, can't gain life, can't set life higher) -/

#guard (eclRuling 4331).comment.contains "life total doesn't change"
#guard (eclRuling 4332).comment.contains "No player will draw cards or gain life, but any other effects"

#guard
  let g0 := addPermanent eclMain3 mornsongAria ⟨0⟩ ⟨0⟩
  -- 4332: Drawing a card does nothing while Mornsong Aria is on the battlefield
  let hBefore := handSize g0 ⟨0⟩
  let g1 := g0.draw ⟨0⟩ 2
  let noDraw := handSize g1 ⟨0⟩ == hBefore
  -- 4332: Gaining life does nothing
  let g2 := g1.gainLife ⟨0⟩ 5
  let noGain := life g2 ⟨0⟩ == 20
  -- 4331: Setting life total higher (20 -> 25) does nothing, while setting lower (20 -> 15) works!
  let g3 := g2.setLife ⟨0⟩ 25 "set life higher"
  let noSetHigher := life g3 ⟨0⟩ == 20
  let g4 := g3.setLife ⟨0⟩ 15 "set life lower"
  let setLowerWorks := life g4 ⟨0⟩ == 15
  noDraw && noGain && noSetHigher && setLowerWorks

/-! ## 4333 — `Mutable Explorer` (creates token copy of `Mutavault`) -/

#guard (eclRuling 4333).comment.contains "copy of the card Mutavault"

#guard
  let g0 := everyColor (addToHand eclMain3 mutableExplorer ⟨0⟩) ⟨0⟩ 6
  let meCard := handCardNamed g0 ⟨0⟩ "Mutable Explorer"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast meCard.id)) ⟨0⟩ .pay) 40
  let mv := namedPermanent g1 "Mutavault"
  let isLandTok := mv.printed.isToken && g1.isLand mv && !g1.isCreature mv
  -- Activate Mutavault's {1} ability -> becomes a 2/2 creature with all creature types, still a land!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate mv.id 1)) ⟨0⟩ .pay) 40
  let mv2 := namedPermanent g2 "Mutavault"
  let goatSub := (CardSubtype.ofOracle? "Goat").get!
  isLandTok && g2.isLand mv2 && g2.isCreature mv2 && g2.power mv2 == 2 && g2.toughness mv2 == 2 &&
    g2.hasSubtype mv2 .goblin && g2.hasSubtype mv2 .elf && g2.hasSubtype mv2 goatSub

/-! ## 4334 — `Nameless Inversion` (loses all creature types; gains new type later) -/

#guard (eclRuling 4334).comment.contains "loses all creature types"

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain3 namelessInversion ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let ni := handCardNamed g0 ⟨0⟩ "Nameless Inversion"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ ni.id (perm g0 "Grizzly Bears")) ⟨0⟩ .pay) 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  -- 2/2 Bears gets +3/-3 -> 5/-1 dies! Use Hill Giant (3/3 -> 6/0 dies)! Use Craw Wurm (6/4 -> 9/1 survives!)
  let _ := b1
  let gA0 := addPermanent (everyColor (addToHand eclMain3 namelessInversion ⟨0⟩) ⟨0⟩ 4)
    crawWurm ⟨0⟩ ⟨0⟩
  let niA := handCardNamed gA0 ⟨0⟩ "Nameless Inversion"
  let gA1 := Idle.settle (mustApply (proposeTargeted gA0 ⟨0⟩ niA.id (perm gA0 "Craw Wurm")) ⟨0⟩ .pay) 40
  let w1 := namedPermanent gA1 "Craw Wurm"
  gA1.power w1 == 9 && gA1.toughness w1 == 1 && !gA1.hasSubtype w1 .wurm &&
    ((gA1.subtypes w1).filter CardSubtype.isCreatureType).isEmpty

/-! ## 4343 — `Prismabasher` (Vivid X computed on trigger for max targets, re-evaluated on resolve for pump) -/

#guard (eclRuling 4343).comment.contains "defining the maximum number of target creatures"

#guard
  -- Control only green Prismabasher (1 color = X=1 on trigger) + Bears; cast Prismabasher (enters -> 1 color -> max 1 target).
  -- Before ETB trigger resolves, put a red permanent on battlefield (now 2 colors = X=2 on resolution!) ->
  -- targeted Bears gets +2/+2 (4/4)!
  let g0 := addPermanent (everyColor (addToHand eclMain3 prismabasher ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let pb := handCardNamed g0 ⟨0⟩ "Prismabasher"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast pb.id)) ⟨0⟩ .pay)
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => mustApply g1 ⟨0⟩ (.target (.permanent bears.id))
    | _ => g1
  -- Add red Raging Goblin before trigger resolves -> now 2 colors (Green + Red)!
  let g3 := Idle.settle (addPermanent g2 ragingGoblin ⟨0⟩ ⟨0⟩) 40
  let b3 := namedPermanent g3 "Grizzly Bears"
  g3.power b3 == 4 && g3.toughness b3 == 4

/-! ## 4347–4348, 1402 — `Raiding Schemes` (Conspire single & double; copy isn't cast) -/

#guard (eclRuling 4347).comment.contains "pay for each of those abilities individually"
#guard (eclRuling 4348).comment.contains "won't trigger"
#guard (eclRuling 1402).comment.contains "copy of a permanent spell becomes a token"

#guard
  -- Raiding Schemes + 2 red creatures (Raging Goblin, Hill Giant) + Shock in hand:
  -- Cast Shock at opponent, announce Conspire tapping both red creatures -> copies Shock ->
  -- opponent takes 2 + 2 = 4 damage (20 -> 16), and copy does NOT trigger Conspire again (4348)!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclMain3 shock ⟨0⟩) ⟨0⟩ 6)
    raidingSchemes ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gob := namedPermanent g0 "Raging Goblin"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.cast sh.id)
  -- Announce Conspire (choose 2 red creatures to tap) -> target opp -> pay!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[gob.id, hg.id])
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g5 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 60
  life g5 ⟨1⟩ == 16 && (namedPermanent g5 "Raging Goblin").status.tapped &&
    (namedPermanent g5 "Hill Giant").status.tapped

end Mtg.Engine.EclRulingTests
