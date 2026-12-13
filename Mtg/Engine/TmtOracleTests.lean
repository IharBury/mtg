import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from TmtOracleTests.lean
/-!
# Teenage Mutant Ninja Turtles (TMT) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles* (TMT) is recorded in `uniqueOracleRulings`. Full TMT
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TMT rulings live in `Mtg.Engine.TmtOracleTests2`,
`Mtg.Engine.TmtOracleTests3`, and `Mtg.Engine.Tests.TeenageMutantNinjaTurtles`.
-/

namespace Mtg.Engine.TmtRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueTmtOracleRulingCount == 167
#guard uniqueTmtOracleRulings.all (fun r => (tmtRuling r.id).id == r.id)
#guard uniqueTmtOracleRulings.all (fun r => r.sets.any (· == "tmt"))
#guard (uniqueTmtOracleRulings.filter (fun r => r.id ≥ 3899)).size == 133

end Mtg.Engine.TmtRulingTests.Part1

-- Merged from TmtOracleTests2.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles (TMT) judge rulings (part 2)

Live `Game` checks for official Gatherer TMT Oracle rulings (`3899–3967` and
shared rulings):
- `Action News Crew` (`3899`): Channel discards as activation cost.
- `April O'Neil, Hacktivist` (`3900`): counts distinct card types among spells
  cast this turn (artifact creature = 2; supertypes/subtypes don't add types).
- `April O'Neil, Kunoichi Trainee` (`3901`): power ≥ 3 blocking restriction;
  pumping a blocker after blocks doesn't unblock.
- `Bot Bashing Time` (`3902`): replacement exiles the creature if it dies this
  turn for any reason.
- `Brilliance Unleashed` (`3903`): second mode animates noncreature artifact as
  a 3/3 Robot artifact creature with flying without removing its abilities.
- `Chrome Dome` (`3904–3908`): token copy triggers ETB abilities, ignores tapped
  status / counters, and sacrifices at next end step.
- **Class cards** (`3909–3914`, `3919–3924`, `3950`): `Cool but Rude`,
  `Does Machines`, `Leader's Talent` — stack-using level advancement, retaining
  lower-level abilities, level-up triggers (`becomes level N`), no re-leveling,
  independent per-permanent levels, and animating noncreature artifacts /
  Vehicles / Equipment.
- **Mutagen tokens** (`3915–3916`): `Crustacean Commando`, `Ooze Spill` —
  predefined colorless Mutagen artifact token with sorcery-only `{1}, {T},
  Sacrifice` ability; fizzling targeted spell creates no Mutagen.
- **Sneak** (`3917`, `438`, `510`): `Leonardo, Big Brother`, `Donatello's Technique` —
  declare-blockers-only timing, returning unblocked attacker, entering tapped &
  attacking without firing attack triggers, and instant/sorcery sneak.
- `Dimensional Exile` (`3918`, `392`, `159`) & `Henchbots` (`3938`): LTB before
  ETB resolution exiles nothing; token exiled ceases to exist.
- `Don & Raph, Hard Science` (`3926–3927`) & `Krang, Master Mind` (`3949`):
  cumulative affinity across multiple attacks in one turn, MV unchanged,
  intervening-if hand check.
- `Donatello, Turtle Techie` (`3929`) & **Disappear** (`3932`, `Foot Mystic`,
  `Putrid Pals`): intervening-if checks.
- `Escape Tunnel` (`3930–3931`): power check at resolution vs. after resolution,
  and post-block activation.
- `Fugitive Droid` (`3933–3934`): countering multi-target spell targeting your
  artifact/creature; fizzling if that permanent leaves the battlefield.
- `General Traag, Heart of Stone` (`3935`) & `Leatherhead, Swamp Stalker`
  (`3951`): reflexive triggers using the stack after paying cost.
- `Groundchuck & Dirtbag` (`3936`): triggered mana ability bypasses the stack.
- `Improvised Arsenal` (`3939–3942`): LKI copy after leaving battlefield; token
  copy retains copy ability.
- `Kitsune, Dragon's Daughter` (`3943–3944`): control exchange preserves Aura
  control and fizzles if either target is illegal.
- `Koya, Death from Above` (`3945–3946`): delayed end-step trigger fires even
  after Koya leaves; you may pay `{3}{B}` to keep exiled or decline to return.
- `Krang & Shredder` (`3947–3948`, `153`): linked exile across triggers, free
  cast during resolution with X = 0.
- `Leonardo, Cutting Edge` (`3952–3956`): separate life-gain events per lifelink
  creature; lethal combat damage kills before counter saves him.
- `Leonardo, Sewer Samurai` (`3957`, `383–387`): casting power/toughness ≤ 1
  creature from graveyard with finality counter (exiles on death even without
  abilities; bounce to hand unaffected).
- `Lessons from Life` (`3958`) & `Michelangelo, Improviser` (`3965`): putting
  lands onto battlefield ignores land-drop limit; simultaneous creature + land
  put onto battlefield.
- `Lita, Little Orphan Amphibian` (`3959–3961`, `580`): distinct modes across
  simultaneous entries, 4th trigger removed with no effect, independent tracking
  per Lita.
- `Madame Null, Power Broker` (`3962`), `Manhole Missile` (`3963`), and
  `Michelangelo, Weirdness to 11` (`3967`, `3682`).
-/

namespace Mtg.Engine.TmtRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmtMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToDeclareBlockersUnblocked (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 3899 — `Action News Crew` (Channel discards as cost) -/

#guard (tmtRuling 3899).comment.contains "Discarding the card is part of the cost"

#guard
  let g0 := addPermanent (withWhiteMana (addToHand tmtMain actionNewsCrew ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let crew := handCardNamed g0 ⟨0⟩ "Action News Crew"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate crew.id 0)) ⟨0⟩ .pay
  -- Discarded to graveyard immediately as cost, while Channel ability is still on the stack
  let inGyBeforeResolve := inGraveyard g1 ⟨0⟩ "Action News Crew" && g1.stack.size == 1
  let g2 := Idle.settle g1 40
  inGyBeforeResolve && counters g2 "Grizzly Bears" == 1 && handSize g2 ⟨0⟩ == 1

/-! ## 3900 — `April O'Neil, Hacktivist` (card types among spells cast this turn) -/

#guard (tmtRuling 3900).comment.contains "supertypes, not card types"

#guard
  -- Cast an Artifact Creature (`Buzz Bots` = Artifact + Creature = 2 card types)
  -- plus a Sorcery (`Cowabunga!`) -> 3 card types total, even though
  -- subtypes/supertypes don't add extra types!
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain buzzBots ⟨0⟩)
    cowabunga ⟨0⟩) ⟨0⟩ 6) aprilOneilHacktivist ⟨0⟩ ⟨0⟩
  let bb := handCardNamed g0 ⟨0⟩ "Buzz Bots"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ .pay) 40
  let cow := handCardNamed g1 ⟨0⟩ "Cowabunga!"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast cow.id)) ⟨0⟩ .pay)
  -- Decline picking from top 4 of Cowabunga so hand size starts at 0 before end step
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[])) 40
  let handBeforeEnd := handSize g3 ⟨0⟩
  let gEnd := Idle.settle (skipTo g3 .end 80) 40
  handBeforeEnd == 0 && handSize gEnd ⟨0⟩ == 3

/-! ## 3901 — `April O'Neil, Kunoichi Trainee` (power ≥ 3 block restriction) -/

#guard (tmtRuling 3901).comment.contains "won't cause April to become unblocked"

#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand tmtMain giantGrowth ⟨1⟩) ⟨1⟩ 2)
    aprilOneilKunoichiTrainee ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let april := namedPermanent g1 "April O'Neil, Kunoichi Trainee"
  let giant := namedPermanent g1 "Hill Giant"
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[april.id])
  let g3 := skipToPending g2 .declareBlockers 80
  -- Hill Giant (power 3) CANNOT block April
  let giantRejected := isErr (g3.apply ⟨1⟩ (.declareBlockers #[(giant.id, april.id)]))
  -- Grizzly Bears (power 2) CAN block April
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(bears.id, april.id)])
  -- Pumping Grizzly Bears to 5/5 with Giant Growth AFTER blocks doesn't make April unblocked
  let g5 := withGreenMana (mustApply g4 ⟨0⟩ .pass) ⟨1⟩ 2
  let gg := handCardNamed g5 ⟨1⟩ "Giant Growth"
  let g6 := Idle.settle (mustApply (proposeTargeted g5 ⟨1⟩ gg.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  let stillBlocked := !(g6.blockersOf april.id).isEmpty && g6.power (namedPermanent g6 "Grizzly Bears") == 5
  -- Combat damage kills April (blocked by 5/5 Bears), player 1 takes 0 damage
  let g7 := Idle.settle (skipTo g6 .postcombatMain 60) 40
  giantRejected && stillBlocked && life g7 ⟨1⟩ == 20 && !onBattlefield g7 "April O'Neil, Kunoichi Trainee"

/-! ## 3902 — `Bot Bashing Time` (exile-instead replacement on any death this turn) -/

#guard (tmtRuling 3902).comment.contains "not just due to lethal damage"

#guard
  -- Target an 8/8 (`Groundchuck & Dirtbag`) with Bot Bashing Time (6 damage -> survives),
  -- then destroy it with Murder -> still exiled instead of graveyard!
  let murder : CardDef := fromOracle ["Murder", "{1}{B}{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain botBashingTime ⟨0⟩)
    murder ⟨0⟩) ⟨0⟩ 6) groundchuckAndDirtbag ⟨1⟩ ⟨1⟩
  let gd := namedPermanent g0 "Groundchuck & Dirtbag"
  let bbt := handCardNamed g0 ⟨0⟩ "Bot Bashing Time"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bbt.id (.permanent gd.id)) ⟨0⟩ .pay) 40
  let survived := onBattlefield g1 "Groundchuck & Dirtbag"
  let mCard := handCardNamed g1 ⟨0⟩ "Murder"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ mCard.id (.permanent gd.id)) ⟨0⟩ .pay) 40
  survived && !onBattlefield g2 "Groundchuck & Dirtbag" &&
    inExile g2 "Groundchuck & Dirtbag" && !inGraveyard g2 ⟨1⟩ "Groundchuck & Dirtbag"

/-! ## 3903 — `Brilliance Unleashed` (noncreature artifact returns as 3/3 Robot flying keeping abilities) -/

#guard (tmtRuling 3903).comment.contains "doesn't remove any abilities"

#guard
  let g0 := addToGraveyard (everyColor (addToHand tmtMain brillianceUnleashed ⟨0⟩) ⟨0⟩ 6)
    omniCheesePizza ⟨0⟩
  let pizzaGy := namedGraveyardCard g0 ⟨0⟩ "Omni-Cheese Pizza"
  let bu := handCardNamed g0 ⟨0⟩ "Brilliance Unleashed"
  -- Choose mode 1 (only legal mode when no creatures on battlefield -> advances to target)
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bu.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.card pizzaGy.id))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let pizza := namedPermanent g2 "Omni-Cheese Pizza"
  onBattlefield g2 "Omni-Cheese Pizza" &&
    g2.isCreature pizza && g2.isArtifact pizza &&
    g2.power pizza == 3 && g2.toughness pizza == 3 &&
    g2.hasKeyword pizza (· == Keyword.flying) &&
    (g2.currentSubtypes pizza).contains .robot &&
    -- Kept its printed activated abilities (mana + Food life gain) AND triggered ETB draw!
    (g2.activatedAbilitiesOf pizza).size == 2 &&
    handSize g2 ⟨0⟩ == 1

/-! ## 3904–3908 — `Chrome Dome` (artifact token copy triggers ETB, ignores tapped/counters, sacs at end) -/

#guard (tmtRuling 3904).comment.contains "when [this artifact] enters"
#guard (tmtRuling 3908).comment.contains "doesn't copy whether that artifact is tapped"

#guard
  let g0 := addPermanent (addPermanent (everyColor tmtMain ⟨0⟩ 6)
    chromeDome ⟨0⟩ ⟨0⟩) omniCheesePizza ⟨0⟩ ⟨0⟩
  let pizza0 := namedPermanent g0 "Omni-Cheese Pizza"
  let g1 := setTapped (g0.recordPutCounters pizza0.id .charge 2) pizza0.id true
  let cd := namedPermanent g1 "Chrome Dome"
  let g2 := Idle.settle (activateId g1 cd.id 0 [.target (.permanent pizza0.id)]) 40
  let pizzas := g2.battlefield.filter (·.name == "Omni-Cheese Pizza")
  let tok? := pizzas.find? (·.printed.isToken)
  let copyOk := match tok? with
    | none => false
    | some t =>
      !t.status.tapped && t.status.counterCount .charge == 0 &&
        g2.hasHaste t && handSize g2 ⟨0⟩ == 1  -- ETB draw triggered!
  let gEnd := Idle.settle (skipTo g2 .end 60) 40
  let sacAtEnd := (gEnd.battlefield.filter (fun o => o.name == "Omni-Cheese Pizza" && o.printed.isToken)).isEmpty
  pizzas.size == 2 && copyOk && sacAtEnd

/-! ## 3909–3914, 3919–3924, 3950 — Class cards (`Cool but Rude`, `Does Machines`, `Leader's Talent`) -/

#guard (tmtRuling 3909).comment.contains "uses the stack and can be responded to"
#guard (tmtRuling 3911).comment.contains "Each Class starts at level 1"
#guard (tmtRuling 3912).comment.contains "Gaining a level won't remove abilities"
#guard (tmtRuling 3913).comment.contains "tracks its own level separately"
#guard (tmtRuling 3914).comment.contains "already that level or higher"
#guard (tmtRuling 3919).comment.contains "doesn't remove any abilities"
#guard (tmtRuling 3922).comment.contains "becomes unattached"
#guard (tmtRuling 3950).comment.contains "resolves before the spell"

/- Class invariants + `Cool but Rude` Level 2 & Level 3 triggers:
1. Two copies track levels independently (3913); starts at Level 1 (3911).
2. Advancing to Level 2 uses the stack (3909) and cannot be re-activated once Level 2 (3914).
3. Advancing to Level 3 fires `"When this Class becomes level 3"` -> searches library,
   puts into hand, discards 1 at random (which triggers Level 2 for 2 damage!). -/
#guard
  let g0 := addToLibraryTop (addToHand (addPermanent (addPermanent (addPermanent
    (everyColor tmtMain ⟨0⟩ 8) coolButRude ⟨0⟩ ⟨0⟩) coolButRude ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let classes := g0.battlefield.filter (·.name == "Cool but Rude")
  let c1 := classes[0]!
  let c2 := classes[1]!
  let startsAt1 := c1.status.classLevel == 1 && c2.status.classLevel == 1
  -- Advance c1 to Level 2: uses the stack!
  let gLvl2Stack := activateId g0 c1.id 0
  let usesStack := gLvl2Stack.stack.size == 1 && (gLvl2Stack.object! c1.id).status.classLevel == 1
  let gLvl2 := Idle.settle gLvl2Stack 40
  let independentLevels :=
    (gLvl2.object! c1.id).status.classLevel == 2 && (gLvl2.object! c2.id).status.classLevel == 1
  -- Cannot re-activate Level 2 on c1 once already Level 2 (3914)
  let cantRelevel2 := isErr (gLvl2.apply ⟨0⟩ (.activate c1.id 0))
  -- Advance c1 to Level 3: triggers "When this Class becomes level 3" -> search library + random discard -> triggers Level 2 (2 damage!)
  let gLvl3 := Idle.settle (activateId gLvl2 c1.id 1) 60
  let isLvl3 := (gLvl3.object! c1.id).status.classLevel == 3
  let lvl3Dealt2 := life gLvl3 ⟨1⟩ == 18
  startsAt1 && usesStack && independentLevels && cantRelevel2 && isLvl3 && lvl3Dealt2

/- `Does Machines` (3919–3924) & `Donatello, Mutant Mechanic` (3928):
Animating an attached Equipment (`Skateboard`) with `Donatello, Mutant Mechanic`
puts 3 +1/+1 counters on it, makes it a 0/0 Robot artifact creature (so 3/3 with counters),
retains its abilities (3928), unattaches it from its host (3922), and animating a
Vehicle (`Turtle Blimp`) sets its base P/T to 0/0 (3921). -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (everyColor tmtMain ⟨0⟩ 6) donatelloMutantMechanic ⟨0⟩ ⟨0⟩)
    skateboard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) turtleBlimp ⟨0⟩ ⟨0⟩
  let g1 := equip g0 "Skateboard" "Grizzly Bears"
  let sb := namedPermanent g1 "Skateboard"
  let attachedBefore := sb.attachedTo.isSome
  let don := namedPermanent g1 "Donatello, Mutant Mechanic"
  let g2 := Idle.settle (activateId g1 don.id 0 [.target (.permanent sb.id)]) 40
  let sb2 := namedPermanent g2 "Skateboard"
  let animatedOk :=
    g2.isCreature sb2 && g2.isArtifact sb2 &&
    (g2.currentSubtypes sb2).contains .robot &&
    (g2.currentSubtypes sb2).contains .equipment &&
    sb2.status.plusOnePlusOne == 3 &&
    g2.power sb2 == 3 && g2.toughness sb2 == 3 &&
    sb2.attachedTo.isNone &&
    !(g2.activatedAbilitiesOf sb2).isEmpty
  -- Untap Donatello and animate Turtle Blimp (Vehicle 3/4 -> becomes 0/0 with 3 +1/+1 counters = 3/3)
  let g3 := setTapped g2 don.id false
  let blimp := namedPermanent g3 "Turtle Blimp"
  let g4 := Idle.settle (activateId g3 don.id 0 [.target (.permanent blimp.id)]) 40
  let blimp2 := namedPermanent g4 "Turtle Blimp"
  let vehicleAnimOk :=
    g4.isCreature blimp2 && g4.power blimp2 == 3 && g4.toughness blimp2 == 3 &&
    g4.hasKeyword blimp2 (· == Keyword.flying)  -- retained flying!
  attachedBefore && animatedOk && vehicleAnimOk

/- `Leader's Talent` Level 3 (3950): cast trigger resolves BEFORE the spell and even if countered! -/
#guard
  let cs : CardDef := fromOracle ["Test Counter", "{U}", "Instant", "Counter target spell."]
  let g0 := addPermanent (addPermanent
    (everyColor (everyColor (addToHand (addToHand tmtMain grizzlyBears ⟨0⟩) cs ⟨1⟩) ⟨0⟩ 8) ⟨1⟩ 4)
    leadersTalent ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩ ⟨0⟩
  let lt := namedPermanent g0 "Leader's Talent"
  let g1 := Idle.settle (activateId g0 lt.id 0) 40
  let g2 := Idle.settle (activateId g1 lt.id 1) 40
  let bearC := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast bearC.id)) ⟨0⟩ .pay
  -- Stack has [Grizzly Bears (bottom), Leader's Talent L3 trigger (top)]
  let bearStackId := g3.stack[0]!.objectId
  -- Opponent counters Grizzly Bears while L3 trigger is still on the stack
  let g4 := mustApply g3 ⟨0⟩ .pass
  let csCard := handCardNamed g4 ⟨1⟩ "Test Counter"
  let g5 := mustApply (proposeTargeted g4 ⟨1⟩ csCard.id (.card bearStackId)) ⟨1⟩ .pay
  let g6 := Idle.settle g5 40
  -- Grizzly Bears was countered, yet Squirrelanoids STILL got its +1/+1 counter from Leader's Talent L3!
  !onBattlefield g6 "Grizzly Bears" && counters g6 "Squirrelanoids" == 1

/-! ## 3915–3916 — Mutagen tokens (`Crustacean Commando`, `Ooze Spill`) -/

#guard (tmtRuling 3915).comment.contains "predefined token"
#guard (tmtRuling 3916).comment.contains "The Mutagen token won't be created"

#guard
  let g0 := everyColor (addToHand tmtMain crustaceanCommando ⟨0⟩) ⟨0⟩ 6
  let cc := handCardNamed g0 ⟨0⟩ "Crustacean Commando"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay) 40
  let mut? := g1.battlefield.find? (·.name == "Mutagen")
  let mutagenOk := match mut? with
    | none => false
    | some m =>
      g1.isArtifact m && !g1.isCreature m &&
      (g1.currentSubtypes m).contains .mutagen &&
      g1.colors m == {} &&
      (let ccPerm := namedPermanent g1 "Crustacean Commando"
       let g2 := Idle.settle (activateId g1 m.id 0 [.target (.permanent ccPerm.id)]) 40
       !onBattlefield g2 "Mutagen" && counters g2 "Crustacean Commando" == 1)
  -- Ruling 3916: Ooze Spill fizzling creates NO Mutagen token
  let gS0 := everyColor (addToHand (addToHand (addToHand tmtMain shock ⟨0⟩)
    oozeSpill ⟨0⟩) (fromOracle ["Test Counter", "{U}", "Instant", "Counter target spell."]) ⟨0⟩) ⟨0⟩ 8
  let sh := handCardNamed gS0 ⟨0⟩ "Shock"
  let gS1 := mustApply (proposeTargeted gS0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStack := gS1.stack.back!.objectId
  let os := handCardNamed gS1 ⟨0⟩ "Ooze Spill"
  let gS2 := mustApply (proposeTargeted gS1 ⟨0⟩ os.id (.card shStack)) ⟨0⟩ .pay
  let tc := handCardNamed gS2 ⟨0⟩ "Test Counter"
  let gS3 := mustApply (proposeTargeted gS2 ⟨0⟩ tc.id (.card shStack)) ⟨0⟩ .pay
  let gS4 := Idle.settle gS3 40
  mutagenOk && !onBattlefield gS4 "Mutagen"

/-! ## 3917, 438, 510 — Sneak timing, entering attacking without attack triggers, sorcery Sneak -/

#guard (tmtRuling 3917).comment.contains "declare blockers step on your turn"
#guard (tmtRuling 438).comment.contains "never declared as an attacking creature"
#guard (tmtRuling 510).comment.contains "enters tapped and attacking"

#guard
  let attackWatcher : CardDef :=
    fromOracle ["Attack Watcher", "{1}{W}", "Enchantment",
      "Whenever a creature you control attacks, you gain 5 life."]
  let g0 := addPermanent (addPermanent
    (everyColor (addToHand (addToHand tmtMain leonardoBigBrother ⟨0⟩)
      donatellosTechnique ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) attackWatcher ⟨0⟩ ⟨0⟩
  -- Rejected during main phase (3917)
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let leo0 := handCardNamed g0 ⟨0⟩ "Leonardo, Big Brother"
  let rejectedMain := isErr (g0.apply ⟨0⟩ (.castWithSneak leo0.id bears0.id))
  -- Attack with Grizzly Bears (triggers Attack Watcher once: life 20 -> 25), unblocked -> declare blockers step
  let gDB := everyColor (advanceToDeclareBlockersUnblocked g0 #["Grizzly Bears"]) ⟨0⟩ 6
  let lifeAfterAttack := life gDB ⟨0⟩
  let bearsDB := namedPermanent gDB "Grizzly Bears"
  let leoDB := handCardNamed gDB ⟨0⟩ "Leonardo, Big Brother"
  let gSnk := Idle.settle (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak leoDB.id bearsDB.id)) ⟨0⟩ .pay) 40
  let leoBf := namedPermanent gSnk "Leonardo, Big Brother"
  let leoEnteredAttacking :=
    leoBf.status.tapped && leoBf.status.attacking &&
    inHand gSnk ⟨0⟩ "Grizzly Bears" &&
    -- Ruling 438: Attack Watcher did NOT trigger a second time!
    life gSnk ⟨0⟩ == 25
  -- Also test Sneak on Sorcery (`Donatello's Technique`, returning Leonardo during declare blockers!)
  let dt := handCardNamed gSnk ⟨0⟩ "Donatello's Technique"
  let gDt := Idle.settle (mustApply (mustApply gSnk ⟨0⟩ (.castWithSneak dt.id leoBf.id)) ⟨0⟩ .pay) 40
  let sorcerySneakOk := inHand gDt ⟨0⟩ "Leonardo, Big Brother" && handSize gDt ⟨0⟩ == 4  -- Bears + Leo + 2 drawn
  rejectedMain && lifeAfterAttack == 25 && leoEnteredAttacking && sorcerySneakOk

/-! ## 3918, 3938, 159 — `Dimensional Exile` & `Henchbots` (LTB before ETB resolves) -/

#guard (tmtRuling 3918).comment.contains "the target creature won't be exiled"
#guard (tmtRuling 3938).comment.contains "the target creature won't be exiled"

#guard
  let nat : CardDef := fromOracle ["Shatter Test", "{R}", "Instant", "Destroy target artifact."]
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain henchbots ⟨0⟩) nat ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := tapped g0 "Grizzly Bears"
  let hb := handCardNamed g1 ⟨0⟩ "Henchbots"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast hb.id)) ⟨0⟩ .pay
  -- Resolve Henchbots -> ETB trigger goes on stack targeting tapped Grizzly Bears
  let g3 := passBoth g2
  let bears := namedPermanent g3 "Grizzly Bears"
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  -- Destroy Henchbots BEFORE its ETB trigger resolves!
  let hbPerm := namedPermanent g4 "Henchbots"
  let shat := handCardNamed g4 ⟨0⟩ "Shatter Test"
  let g5 := mustApply (proposeTargeted g4 ⟨0⟩ shat.id (.permanent hbPerm.id)) ⟨0⟩ .pay
  let g6 := Idle.settle g5 40
  -- Grizzly Bears was NEVER exiled because Henchbots left before resolution (3938)!
  !onBattlefield g6 "Henchbots" && onBattlefield g6 "Grizzly Bears" && !inExile g6 "Grizzly Bears"

/-! ## 3926–3927, 3949 — `Don & Raph, Hard Science` & `Krang, Master Mind` -/

#guard (tmtRuling 3926).comment.contains "multiple instances of affinity for artifacts"
#guard (tmtRuling 3949).comment.contains "four or more cards in hand"

#guard
  -- Attack twice in the same turn with Don & Raph + Raph & Leo (extra combat!),
  -- holding 2 artifacts -> next noncreature spell costs {4} less (2 x 2 artifacts)!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withBlueMana (addToHand tmtMain (fromOracle ["Test 5U", "{5}{U}", "Sorcery", "Draw a card."]) ⟨0⟩) ⟨0⟩ 2)
    donAndRaphHardScience ⟨0⟩ ⟨0⟩) raphAndLeoSiblingRivals ⟨0⟩ ⟨0⟩)
    skateboard ⟨0⟩ ⟨0⟩) omniCheesePizza ⟨0⟩ ⟨0⟩
  -- Combat 1: attack with Don & Raph + Raph & Leo, untap both with Raph & Leo!
  let gC1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let dr := namedPermanent gC1 "Don & Raph, Hard Science"
  let rl := namedPermanent gC1 "Raph & Leo, Sibling Rivals"
  let gC1a := mustApply gC1 ⟨0⟩ (.declareAttackers #[dr.id, rl.id])
  -- Order triggers if needed, then target both dr and rl with Raph & Leo's trigger
  let gC1Ord := match gC1a.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gC1a ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gC1a
  let gC1Tgt := match gC1Ord.pending with
    | .chooseTargets ⟨0⟩ => mustApply gC1Ord ⟨0⟩ (.targets #[.permanent dr.id, .permanent rl.id])
    | _ => gC1Ord
  let gC1Res := Idle.settle gC1Tgt 40
  let gC1DB := mustApply (skipToPending gC1Res .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Advance to SECOND combat phase (extra combat from Raph & Leo!)
  let gC2 := passBoth (skipTo gC1DB .beginningOfCombat 80)
  let gC2a := mustApply gC2 ⟨0⟩ (.declareAttackers #[dr.id])
  let gC2DB := mustApply (skipToPending (Idle.settle gC2a 40) .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gC2DB .postcombatMain 80) 40
  -- Cast {5}{U} sorcery with only {U}{U} in pool (2 artifacts x 2 affinity = {4} reduction -> total cost {1}{U}!)
  let spell := handCardNamed gPost ⟨0⟩ "Test 5U"
  let gCast := Idle.settle (mustApply (mustApply gPost ⟨0⟩ (.cast spell.id)) ⟨0⟩ .pay) 40
  -- Krang, Master Mind intervening-if (3949): 4 cards in hand -> does NOT trigger; 2 cards -> draws 2!
  let gK4 := addToHand (addToHand (addToHand (addToHand (addToHand
    (everyColor tmtMain ⟨0⟩ 10) krangMasterMind ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let kr4 := handCardNamed gK4 ⟨0⟩ "Krang, Master Mind"
  let gK4Res := Idle.settle (mustApply (mustApply gK4 ⟨0⟩ (.cast kr4.id)) ⟨0⟩ .pay) 40
  let gK2 := addToHand (addToHand (addToHand
    (everyColor tmtMain ⟨0⟩ 10) krangMasterMind ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let kr2 := handCardNamed gK2 ⟨0⟩ "Krang, Master Mind"
  let gK2Res := Idle.settle (mustApply (mustApply gK2 ⟨0⟩ (.cast kr2.id)) ⟨0⟩ .pay) 40
  handSize gCast ⟨0⟩ == 1 && handSize gK4Res ⟨0⟩ == 4 && handSize gK2Res ⟨0⟩ == 4

/-! ## 3929, 3932 — Intervening-if (`Donatello, Turtle Techie`, Disappear: `Foot Mystic`, `Putrid Pals`) -/

#guard (tmtRuling 3929).comment.contains "won't trigger at all"
#guard (tmtRuling 3932).comment.contains "intervening if clauses"

#guard
  -- Donatello, Turtle Techie without artifact: no draw
  let gNoArt := everyColor (addToHand tmtMain donatelloTurtleTechie ⟨0⟩) ⟨0⟩ 6
  let d0 := handCardNamed gNoArt ⟨0⟩ "Donatello, Turtle Techie"
  let gNoArtRes := Idle.settle (mustApply (mustApply gNoArt ⟨0⟩ (.cast d0.id)) ⟨0⟩ .pay) 40
  -- Donatello, Turtle Techie with artifact: draws 1
  let gWithArt := addPermanent (everyColor (addToHand tmtMain donatelloTurtleTechie ⟨0⟩) ⟨0⟩ 6)
    skateboard ⟨0⟩ ⟨0⟩
  let d1 := handCardNamed gWithArt ⟨0⟩ "Donatello, Turtle Techie"
  let gWithArtRes := Idle.settle (mustApply (mustApply gWithArt ⟨0⟩ (.cast d1.id)) ⟨0⟩ .pay) 40
  -- Disappear (`Foot Mystic` + `Putrid Pals`): nothing left -> no Ninja token, 0 counters;
  -- after a permanent leaves -> creates 1/1 Ninja token and Putrid Pals enters with 2 +1/+1 counters!
  let gDis0 := everyColor (addToHand tmtMain footMystic ⟨0⟩) ⟨0⟩ 6
  let fm0 := handCardNamed gDis0 ⟨0⟩ "Foot Mystic"
  let gDis0Res := Idle.settle (mustApply (mustApply gDis0 ⟨0⟩ (.cast fm0.id)) ⟨0⟩ .pay) 40
  let gDis1 := addPermanent (everyColor (addToHand (addToHand (addToHand tmtMain shock ⟨0⟩)
    footMystic ⟨0⟩) putridPals ⟨0⟩) ⟨0⟩ 10) squirrelanoids ⟨0⟩ ⟨0⟩
  let sq := namedPermanent gDis1 "Squirrelanoids"
  let sh := handCardNamed gDis1 ⟨0⟩ "Shock"
  let gDis1a := Idle.settle (mustApply (proposeTargeted gDis1 ⟨0⟩ sh.id (.permanent sq.id)) ⟨0⟩ .pay) 40
  let fm1 := handCardNamed gDis1a ⟨0⟩ "Foot Mystic"
  let gDis1b := Idle.settle (mustApply (mustApply gDis1a ⟨0⟩ (.cast fm1.id)) ⟨0⟩ .pay) 40
  let pp1 := handCardNamed gDis1b ⟨0⟩ "Putrid Pals"
  let gDis1c := Idle.settle (mustApply (mustApply gDis1b ⟨0⟩ (.cast pp1.id)) ⟨0⟩ .pay) 40
  handSize gNoArtRes ⟨0⟩ == 0 && handSize gWithArtRes ⟨0⟩ == 1 &&
    !onBattlefield gDis0Res "Ninja" &&
    onBattlefield gDis1c "Ninja" && counters gDis1c "Putrid Pals" == 2

/-! ## 3930–3931 — `Escape Tunnel` (power checked on resolution vs. after resolution) -/

#guard (tmtRuling 3930).comment.contains "still can't be blocked that turn"

#guard
  let g0 := addPermanent (addPermanent
    (withGreenMana (addToHand tmtMain giantGrowth ⟨0⟩) ⟨0⟩ 4)
    escapeTunnel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let et := namedPermanent g0 "Escape Tunnel"
  -- Activate Escape Tunnel targeting Grizzly Bears (2/2), let resolve, THEN Giant Growth to 5/5 -> still unblockable!
  let g1 := Idle.settle (activateId g0 et.id 1 [.target (.permanent bears.id)]) 40
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ gg.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let g3 := addPermanent g2 hillGiant ⟨1⟩ ⟨1⟩
  let g4 := passBoth (skipTo g3 .beginningOfCombat 80)
  let g5 := mustApply g4 ⟨0⟩ (.declareAttackers #[bears.id])
  let g6 := skipToPending g5 .declareBlockers 80
  let giant := namedPermanent g6 "Hill Giant"
  g2.power (namedPermanent g2 "Grizzly Bears") == 5 &&
    isErr (g6.apply ⟨1⟩ (.declareBlockers #[(giant.id, bears.id)]))

/-! ## 3933–3934 — `Fugitive Droid` (countering multi-target spell targeting your permanent) -/

#guard (tmtRuling 3933).comment.contains "multiple targets"
#guard (tmtRuling 3934).comment.contains "leaves the battlefield"

#guard
  let dualPing : CardDef :=
    fromOracle ["Dual Ping", "{1}{R}", "Instant",
      "Dual Ping deals 1 damage to each of two target creatures."]
  let g0 := addPermanent (addPermanent (addPermanent
    (everyColor (everyColor (addToHand tmtMain dualPing ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4)
    fugitiveDroid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let dp := handCardNamed g1 ⟨1⟩ "Dual Ping"
  let bears := namedPermanent g1 "Grizzly Bears"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast dp.id))
    ⟨1⟩ (.targets #[.permanent bears.id, .permanent giant.id])) ⟨1⟩ .pay
  let dpStack := g2.stack.back!.objectId
  let g3 := mustApply g2 ⟨1⟩ .pass
  let droid := namedPermanent g3 "Fugitive Droid"
  let g4 := Idle.settle (activateId g3 droid.id 0 [.target (.card dpStack)]) 40
  -- Dual Ping was countered!
  !onBattlefield g4 "Fugitive Droid" &&
    (namedPermanent g4 "Grizzly Bears").status.damage == 0 &&
    (namedPermanent g4 "Hill Giant").status.damage == 0

/-! ## 3935, 3951 — Reflexive triggers (`General Traag, Heart of Stone`, `Leatherhead, Swamp Stalker`) -/

#guard (tmtRuling 3935).comment.contains "reflexive"
#guard (tmtRuling 3951).comment.contains "reflexive"

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtMain generalTraagHeartOfStone ⟨0⟩) ⟨0⟩ 8)
    skateboard ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let traag := handCardNamed g0 ⟨0⟩ "General Traag, Heart of Stone"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast traag.id)) ⟨0⟩ .pay
  -- Resolve Traag -> ETB trigger goes on stack WITHOUT choosing a target yet!
  let g2 := passBoth g1
  let noTargetAtTrigger := g2.pending == .none && g2.stack.size == 1
  -- Resolve ETB trigger -> choose to sacrifice Skateboard -> reflexive trigger asks for target!
  let g3 := passBoth g2
  let sb := namedPermanent g3 "Skateboard"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[sb.id])
  let giant := namedPermanent g4 "Hill Giant"
  let askedForReflexiveTarget := g4.pending == .chooseTargets ⟨0⟩
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.target (.permanent giant.id))) 40
  noTargetAtTrigger && askedForReflexiveTarget &&
    !onBattlefield g5 "Skateboard" && !onBattlefield g5 "Hill Giant"

/-! ## 3936 — `Groundchuck & Dirtbag` (triggered mana ability doesn't use the stack) -/

#guard (tmtRuling 3936).comment.contains "doesn't use the stack"

#guard
  let g0 := addPermanent (addPermanent tmtMain groundchuckAndDirtbag ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g0 "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana f.id (.colored .green))
  -- Stack stays empty AND player immediately has 2 green mana!
  g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.green == 2

/-! ## 3939–3942 — `Improvised Arsenal` (LKI copy after leaving battlefield) -/

#guard (tmtRuling 3939).comment.contains "last on the battlefield"
#guard (tmtRuling 3941).comment.contains "create copies of itself"

#guard
  let shat : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let g0 := addPermanent (everyColor (addToHand tmtMain shat ⟨0⟩) ⟨0⟩ 8) improvisedArsenal ⟨0⟩ ⟨0⟩
  let ia := namedPermanent g0 "Improvised Arsenal"
  let g1 := activateId g0 ia.id 0  -- {4}{R}: create token copy
  -- Destroy Improvised Arsenal BEFORE copy ability resolves
  let sh := handCardNamed g1 ⟨0⟩ "Test Shatter"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent ia.id)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  -- Token copy STILL created using LKI (3939), AND can create a copy of itself (3941)!
  let tok? := g3.battlefield.find? (fun o => o.name == "Improvised Arsenal" && o.printed.isToken)
  match tok? with
  | none => false
  | some t =>
    let g4 := Idle.settle (activateId g3 t.id 0) 40
    (g4.battlefield.filter (·.name == "Improvised Arsenal")).size == 2

/-! ## 3943–3944 — `Kitsune, Dragon's Daughter` (exchange control preserves Aura control & fizzles) -/

#guard (tmtRuling 3943).comment.contains "doesn't cause you to gain control of any Auras"
#guard (tmtRuling 3944).comment.contains "the exchange won't happen"

#guard
  let aura : CardDef := fromOracle ["Test Blessing", "{W}", "Enchantment — Aura",
    "Enchant creature", "Enchanted creature gets +1/+1."]
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtMain kitsuneDragonsDaughter ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := addAttachedAura g0 aura (namedPermanent g0 "Hill Giant") ⟨1⟩ ⟨1⟩
  let kit := handCardNamed g1 ⟨0⟩ "Kitsune, Dragon's Daughter"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast kit.id)) ⟨0⟩ .pay)
  let bears := namedPermanent g2 "Grizzly Bears"
  let giant := namedPermanent g2 "Hill Giant"
  let gT := mustApply g2 ⟨0⟩ (.targets #[.permanent bears.id, .permanent giant.id])
  let gR := passBoth gT
  let g3Opt := match gR.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => Idle.settle (mustApply gR ⟨0⟩ .accept) 40
    | _ => Idle.settle gR 40
  let bearsAfter := namedPermanent g3Opt "Grizzly Bears"
  let giantAfter := namedPermanent g3Opt "Hill Giant"
  let auraAfter := namedPermanent g3Opt "Test Blessing"
  -- Bears moved to opp, Giant moved to me, but Test Blessing STILL controlled by opp (3943)!
  g3Opt.controllerOf bearsAfter == some ⟨1⟩ &&
    g3Opt.controllerOf giantAfter == some ⟨0⟩ &&
    g3Opt.controllerOf auraAfter == some ⟨1⟩

/-! ## 3945–3946 — `Koya, Death from Above` (delayed end-step trigger persists after Koya leaves; you may pay `{3}{B}`) -/

#guard (tmtRuling 3945).comment.contains "new object"
#guard (tmtRuling 3946).comment.contains "leaves the battlefield before the delayed triggered ability"

#guard
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain koyaDeathFromAbove ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears0.id .plusOnePlusOne 2
  let koya := handCardNamed g1 ⟨0⟩ "Koya, Death from Above"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast koya.id)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears0.id))) 40
  let exiledOk := inExile g3 "Grizzly Bears" && !onBattlefield g3 "Grizzly Bears"
  -- Kill Koya with Shock BEFORE the end step (3946)!
  let koyaPerm := namedPermanent g3 "Koya, Death from Above"
  let sh := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ sh.id (.permanent koyaPerm.id)) ⟨0⟩ .pay) 40
  let koyaDead := !onBattlefield g4 "Koya, Death from Above"
  -- Advance to end step: delayed trigger STILL fires!
  let gEnd := passBoth (skipTo g4 .end 80)
  -- Branch A: Koya's controller declines paying {3}{B} -> Grizzly Bears returns with 0 counters (3945)!
  let gDecline := Idle.settle (mustApply gEnd ⟨0⟩ .decline) 40
  let returnedClean :=
    onBattlefield gDecline "Grizzly Bears" &&
    (namedPermanent gDecline "Grizzly Bears").controller == some ⟨1⟩ &&
    counters gDecline "Grizzly Bears" == 0
  -- Branch B: Koya's controller pays {3}{B} -> Grizzly Bears stays exiled permanently!
  let gPay := Idle.settle (mustApply (everyColor gEnd ⟨0⟩ 6) ⟨0⟩ .payGeneric) 40
  let stayedExiled := !onBattlefield gPay "Grizzly Bears" && inExile gPay "Grizzly Bears"
  exiledOk && koyaDead && returnedClean && stayedExiled

/-! ## 3947–3948, 153 — `Krang & Shredder` (linked exile + free Disappear cast with X = 0) -/

#guard (tmtRuling 3947).comment.contains "without paying its mana cost"
#guard (tmtRuling 3948).comment.contains "while Krang & Shredder's last ability is resolving"
#guard (tmtRuling 153).comment.contains "choose 0 as the value of X"

#guard
  -- Put a land on top of opp's library above a creature card (`Grizzly Bears`), cast Krang & Shredder
  -- (exiles Mountain then Grizzly Bears, linking both), kill our Squirrelanoids so Disappear triggers at end step,
  -- cast Grizzly Bears from exile for free during resolution!
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent
    (everyColor (addToHand (addToHand tmtMain krangAndShredder ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 8)
    squirrelanoids ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩) mountain ⟨1⟩
  let ks := handCardNamed g0 ⟨0⟩ "Krang & Shredder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ks.id)) ⟨0⟩ .pay) 40
  let exiledBoth := inExile g1 "Mountain" && inExile g1 "Grizzly Bears"
  let sq := namedPermanent g1 "Squirrelanoids"
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent sq.id)) ⟨0⟩ .pay) 40
  let gEnd := passBoth (skipTo g2 .end 80)
  let castFreeOk := match gEnd.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      match spec.eligible.find? (fun id => (gEnd.findObject? id).any (·.name == "Grizzly Bears")) with
      | none => false
      | some bid =>
        let gCast := Idle.settle (mustApply gEnd ⟨0⟩ (.cast bid)) 40
        onBattlefield gCast "Grizzly Bears" && (namedPermanent gCast "Grizzly Bears").controller == some ⟨0⟩
    | _ => false
  exiledBoth && castFreeOk

/-! ## 3952–3956 — `Leonardo, Cutting Edge` (separate lifelink triggers; lethal damage before counter) -/

#guard (tmtRuling 3952).comment.contains "separate life-gaining event"
#guard (tmtRuling 3953).comment.contains "won't receive a counter from his last ability in time"

#guard
  -- Two lifelink creatures (`Leonardo, Cutting Edge` + `Foot Mystic`) dealing combat damage -> 2 triggers -> 2 +1/+1 counters
  let g0 := addPermanent (addPermanent tmtMain leonardoCuttingEdge ⟨0⟩ ⟨0⟩) footMystic ⟨0⟩ ⟨0⟩
  let g1 := attackThen g0 #["Leonardo, Cutting Edge", "Foot Mystic"] #[]
  let twoTriggers := counters g1 "Leonardo, Cutting Edge" == 2 && life g1 ⟨0⟩ == 23
  -- Blocked by Grizzly Bears (2/2): Leonardo (1/1 lifelink) deals 1 damage & takes 2 lethal damage simultaneously -> dies before counter!
  let g2 := addPermanent (addPermanent tmtMain leonardoCuttingEdge ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g3 := attackThen g2 #["Leonardo, Cutting Edge"] #[("Grizzly Bears", "Leonardo, Cutting Edge")]
  let diedDespiteLifelink := !onBattlefield g3 "Leonardo, Cutting Edge" && life g3 ⟨0⟩ == 21
  twoTriggers && diedDespiteLifelink

/-! ## 3957, 383–387 — `Leonardo, Sewer Samurai` (graveyard cast P/T ≤ 1 + finality counter) -/

#guard (tmtRuling 3957).comment.contains "pay all costs and follow all timing rules"
#guard (tmtRuling 383).comment.contains "Finality counters aren't keyword counters"
#guard (tmtRuling 384).comment.contains "put into its owner's hand"

#guard
  let unsummon : CardDef := fromOracle ["Test Bounce", "{U}", "Instant", "Return target creature to its owner's hand."]
  let g0 := addToGraveyard (addToGraveyard (addPermanent
    (everyColor (addToHand (addToHand tmtMain shock ⟨0⟩) unsummon ⟨0⟩) ⟨0⟩ 8)
    leonardoSewerSamurai ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩) grizzlyBears ⟨0⟩
  -- Grizzly Bears (2/2) cannot be cast via Leonardo; Squirrelanoids (1/1, power/toughness ≤ 1) CAN!
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let sqGy := namedGraveyardCard g0 ⟨0⟩ "Squirrelanoids"
  let bearsRejected := isErr (g0.apply ⟨0⟩ (.cast bearGy.id))
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sqGy.id)) ⟨0⟩ .pay) 40
  let sqBf := namedPermanent g1 "Squirrelanoids"
  let hasFinality := sqBf.status.counterCount .finality == 1
  -- Branch A: Shock kills Squirrelanoids -> exiled instead of graveyard (finality counter)!
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let gDead := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent sqBf.id)) ⟨0⟩ .pay) 40
  let exiledOnDeath := inExile gDead "Squirrelanoids" && !inGraveyard gDead ⟨0⟩ "Squirrelanoids"
  -- Branch B: Bounce Squirrelanoids to hand -> goes to hand normally (384)!
  let ub := handCardNamed g1 ⟨0⟩ "Test Bounce"
  let gBounced := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ ub.id (.permanent sqBf.id)) ⟨0⟩ .pay) 40
  let bouncedToHand := inHand gBounced ⟨0⟩ "Squirrelanoids" && !inExile gBounced "Squirrelanoids"
  bearsRejected && hasFinality && exiledOnDeath && bouncedToHand

/-! ## 3958, 3965 — `Lessons from Life` & `Michelangelo, Improviser` (land put ignores land limit; simultaneous creature+land) -/

#guard (tmtRuling 3958).comment.contains "doesn't count as playing a land"
#guard (tmtRuling 3965).comment.contains "even if you've already played a land"

#guard
  -- Already played a land this turn; Michelangelo deals combat damage -> puts BOTH Grizzly Bears AND Forest onto battlefield!
  let g0 := (addPermanent (addToHand (addToHand tmtMain grizzlyBears ⟨0⟩) forest ⟨0⟩)
    michelangeloImproviser ⟨0⟩ ⟨0⟩).recordLandPlayed ⟨0⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[(namedPermanent g1 "Michelangelo, Improviser").id])
  let g3 := mustApply (skipToPending g2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Pass through combat damage so Michelangelo's trigger goes on stack and resolves
  let g4 := passBoth (passBoth g3)
  let picks := match g4.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents picks)) 40
  picks.size == 2 && onBattlefield g5 "Grizzly Bears" && onBattlefield g5 "Forest"

/-! ## 3959–3961, 580 — `Lita, Little Orphan Amphibian` (distinct modes; 4th trigger no effect; 2 Litas independent) -/

#guard (tmtRuling 3959).comment.contains "enters at the same time"
#guard (tmtRuling 580).comment.contains "removed from the stack with no effect"

#guard
  -- Cast a spell that creates 4 creature tokens simultaneously while Lita is on battlefield:
  -- 4 waiting triggers -> order them, choose modes 0, 1, 2; the 4th trigger has no legal mode and is removed!
  let makeFour : CardDef := fromOracle ["Four Tokens", "{1}{W}", "Sorcery",
    "Create four 1/1 white Soldier creature tokens."]
  let g0 := addPermanent (withWhiteMana (addToHand tmtMain makeFour ⟨0⟩) ⟨0⟩ 4)
    litaLittleOrphanAmphibian ⟨0⟩ ⟨0⟩
  let mf := handCardNamed g0 ⟨0⟩ "Four Tokens"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mf.id)) ⟨0⟩ .pay)
  let gOrd := match g1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply g1 ⟨0⟩ (.stackTriggers #[0, 1, 2, 3])
    | _ => g1
  let g2 := mustApply gOrd ⟨0⟩ (.chooseMode 0)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 2)
  let g5 := Idle.settle g4 40
  counters g5 "Lita, Little Orphan Amphibian" == 1 && onBattlefield g5 "Food"

/-! ## 3962, 3963, 3967, 3682 — `Madame Null`, `Manhole Missile`, `Michelangelo, Weirdness to 11` -/

#guard (tmtRuling 3962).comment.contains "determine how much life you may pay"
#guard (tmtRuling 3963).comment.contains "won't get to put a card"
#guard (tmtRuling 3967).comment.contains "increase the number of +1/+1 counters"

#guard
  -- Madame Null: cast Hill Giant (power 3) -> pay 3 life (20 -> 17) -> gets three +1/+1 counters (6/6)!
  let g0 := addPermanent (everyColor (addToHand tmtMain hillGiant ⟨0⟩) ⟨0⟩ 6)
    madameNullPowerBroker ⟨0⟩ ⟨0⟩
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  let madameOk := life g2 ⟨0⟩ == 17 && counters g2 "Hill Giant" == 3
  -- Manhole Missile (3963): illegal target fizzles -> no tuck, no draw
  let gM0 := addPermanent (everyColor (addToHand (addToHand (addToHand tmtMain manholeMissile ⟨0⟩)
    shock ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6) squirrelanoids ⟨1⟩ ⟨1⟩
  let sq := namedPermanent gM0 "Squirrelanoids"
  let mm := handCardNamed gM0 ⟨0⟩ "Manhole Missile"
  let gM1 := mustApply (proposeTargeted gM0 ⟨0⟩ mm.id (.permanent sq.id)) ⟨0⟩ .pay
  let sh := handCardNamed gM1 ⟨0⟩ "Shock"
  let gM2 := mustApply (proposeTargeted gM1 ⟨0⟩ sh.id (.permanent sq.id)) ⟨0⟩ .pay
  let gM3 := Idle.settle gM2 40
  let missileFizzled := inHand gM3 ⟨0⟩ "Mountain" && handSize gM3 ⟨0⟩ == 1
  -- Michelangelo, Weirdness to 11 (3967, 3682): Putrid Pals enters with 2 +1/+1 counters -> becomes 3 +1/+1 counters!
  let gW0 := addPermanent (addPermanent (everyColor (addToHand (addToHand tmtMain shock ⟨0⟩)
    putridPals ⟨0⟩) ⟨0⟩ 8) michelangeloWeirdnessTo11 ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩ ⟨0⟩
  let sqW := namedPermanent gW0 "Squirrelanoids"
  let shW := handCardNamed gW0 ⟨0⟩ "Shock"
  let gW1 := Idle.settle (mustApply (proposeTargeted gW0 ⟨0⟩ shW.id (.permanent sqW.id)) ⟨0⟩ .pay) 40
  let ppW := handCardNamed gW1 ⟨0⟩ "Putrid Pals"
  let gW2 := Idle.settle (mustApply (mustApply gW1 ⟨0⟩ (.cast ppW.id)) ⟨0⟩ .pay) 40
  madameOk && missileFizzled && counters gW2 "Putrid Pals" == 3

end Mtg.Engine.TmtRulingTests.Part2

-- Merged from TmtOracleTests3.lean
/-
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

namespace Mtg.Engine.TmtRulingTests.Part3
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

end Mtg.Engine.TmtRulingTests.Part3
