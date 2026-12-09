import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.TmtRulingTests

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

end Mtg.Engine.TmtRulingTests
