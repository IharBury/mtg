import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.ShadowsOfThePast
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Shadows of the Past (SIS) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Shadows of the Past* (SIS) is recorded in
`uniqueOracleRulings` (112 unique comments across 54 ruled cards / 224 card-ruling
pairs: 44 new SIS rulings `15116–15159` plus 68 shared with earlier sets). Full SIS
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official SIS rulings across:
- **Angel of Flight Alabaster** (`15144`): Upkeep Spirit return and no-target behavior.
- **Bonds of Faith** (`15141`): Human +2/+2 vs non-Human attack/block restriction, and
  losing Human mid-combat without leaving combat.
- **Divine Reckoning** (`15143`): 3-player APNAP choice order, simultaneous destruction,
  and flashback.
- **Elder Cathar & Requiem Angel**: Human vs non-Human counters; non-Spirit dies trigger.
- **Feeling of Dread** (`15130`): Partial legal-target resolution and flashback.
- **Séance** (`15149`, `15151`, `15152`): Optional upkeep exile copy token, copiable
  Spirit subtype, summoning sickness, and copy immunity to the delayed end-step exile.
- **Havengul Runebinder** (`15119`, `15145`): Exile as cost payment before priority;
  newly created Zombie token also gets a +1/+1 counter.
- **Stitcher's Apprentice** (`15121`, `15148`, `15159`): Atomic create-then-sacrifice
  resolution, sacrificing the new Homunculus or Apprentice itself, and ETB ordering.
- **Barter in Blood** (`15123`, `15133`, `15146`): Casting with <2 creatures, 1-creature
  forced sacrifice, and 3-player APNAP simultaneous sacrifice.
- **Bloodflow Connoisseur** (`15156`) & **Falkenrath Aristocrat** (`15125`, `15134`, `15157`):
  Self-sacrifice cost payment, battlefield LKI Human check, indestructible + counter.
- **Ghoulraiser & Haunted Fengraf** (`15118`, `15124`, `15147`): Non-targeting random
  graveyard return including cards put into the graveyard in response.
- **Increasing Ambition, Brimstone Volley, Hollowhenge Scavenger, Devil's Play, Forge
  Devil** (`15126`), **Traitorous Blood** (`15154`), & **Vessel of Endless Rest**.
- **Past in Flames** (`15142`): Grants flashback only to instant/sorcery cards already
  in your graveyard at resolution.
- **Gutter Grime** (`15131`, `15135`, `15150`): Dynamic Ooze P/T scaling, isolation across
  multiple Gutter Grimes, and 0/0 SBA death when its creating Gutter Grime leaves play.
- **Moonmist** (`15139`, `15140`, `15155`): Transforms any DFC Human (including
  non-Werewolves) and prevents combat damage checked dynamically at combat damage time.
- **Geist of Saint Traft** (`15120`, `15122`, `15136`, `15158`): Attacking Angel defender
  choice, bypassing attack triggers and attack taxes, end-of-combat exile, and copy safety.
- **Havengul Lich** (`15127`, `15128`, `15129`, `15137`): Graveyard cast timing rules,
  delayed trigger resolving on top of the creature spell (even if countered), and no
  abilities gained if the targeted card isn't cast.
- **Immerwolf** (`15116`, `15117`, `15138`): Intimidate, Wolf+Werewolf single bonus,
  never buffing itself, and blocking non-Human Werewolf transformations only.
- **Stromkirk Captain** (`15132`): Losing first strike after first-strike combat damage
  does not grant a second combat damage step.
- **Avacyn's Collar** (`15153`): Battlefield LKI Human check when equipped creature dies.
-/

namespace Mtg.Engine.SisRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16309
#guard uniqueSisOracleRulingCount == 112
#guard uniqueSisOracleRulings.all (fun r => (sisRuling r.id).id == r.id)
#guard uniqueSisOracleRulings.all (fun r => r.sets.any (· == "sis"))
#guard (uniqueSisOracleRulings.filter (fun r => r.id ≥ 15116)).size == 44

/-! ### Complete verbatim check for all 44 new SIS rulings (15116–15159) -/

#guard (checkRulingCommentsExact #[
  (15116, "A \"non-Human Werewolf\" is a creature that is a Werewolf but is not a Human."),
  (15117, "A creature that's both a Wolf and a Werewolf gets the bonus only once."),
  (15118, "All players get to see which card you return to your hand."),
  (15119, "Although players may respond to the activated ability, they can't respond to the paying of its costs. The creature card will already be exiled by the time any player could respond."),
  (15120, "Although the Angel is an attacking creature, it was never declared as an attacking creature. This means that abilities that trigger whenever a creature attacks won't trigger when it enters the battlefield attacking."),
  (15121, "Any abilities that trigger on the Homunculus token entering the battlefield will resolve after you've sacrificed a creature."),
  (15122, "Any effects that say that the Angel can't attack (such as that of Propaganda) affect only the declaration of attackers. They won't stop the Angel token from entering the battlefield attacking."),
  (15123, "Barter in Blood doesn't target any creatures and may be cast even if a player controls fewer than two creatures."),
  (15124, "Because Haunted Fengraf's ability doesn't target any creature card, any creature card put into the graveyard in response to that ability may be returned to your hand."),
  (15125, "Falkenrath Aristocrat's activated ability checks whether the sacrificed creature was a Human as it last existed on the battlefield. It doesn't matter what its creature types are in the graveyard."),
  (15126, "Forge Devil's ability is mandatory. If it's the only creature on the battlefield, you'll have to choose it as the target and have it deal 1 damage to itself and 1 damage to you."),
  (15127, "Havengul Lich gains the activated abilities of the card as it existed in the graveyard while that card is still a spell on the stack."),
  (15128, "Havengul Lich's ability changes the zone you are permitted to cast the card from, not the times you are permitted to cast it. You can cast a creature card that has been targeted by Havengul Lich from the graveyard, but unless it has flash, you can only do so if it's your main phase, the stack is empty, and you have priority."),
  (15129, "Havengul Lich's activated ability creates a delayed triggered ability that triggers when you cast the creature card. This triggered ability will go on the stack on top of the creature spell and will resolve before the creature spell will."),
  (15130, "If Feeling of Dread targets two creatures, and one of them is an illegal target by the time Feeling of Dread resolves, the other creature will still be tapped."),
  (15131, "If Gutter Grime leaves the battlefield, the power and toughness of each Ooze token it created will become 0. Unless another effect is raising its toughness above 0, each of these Ooze tokens will be put into its owner's graveyard the next time state-based actions are checked."),
  (15132, "If a creature with first strike deals damage in the first combat damage step, but then loses first strike before regular combat damage, it won't deal combat damage a second time (unless it also has double strike)."),
  (15133, "If a player controls only one creature, that creature is sacrificed."),
  (15134, "If the sacrificed creature was a Human, Falkenrath Aristocrat gains indestructible and also gets a +1/+1 counter."),
  (15135, "If you control more than one Gutter Grime, each Ooze token remembers which one created it. The power and toughness of that Ooze will be equal to the number of slime counters on that Gutter Grime only."),
  (15136, "If you create more than one Angel token (most likely due to Doubling Season), both are exiled at end of combat. On the other hand, if something else becomes a copy of the Angel token, the copy isn't exiled."),
  (15137, "If you don't cast the creature card that turn, Havengul Lich won't gain any of its abilities."),
  (15138, "Immerwolf's bonus never applies to itself, even if it somehow becomes a Werewolf creature."),
  (15139, "Moonmist causes any double-faced Human to transform, not just Werewolves."),
  (15140, "Moonmist will prevent combat damage dealt by a creature that isn't a Werewolf or a Wolf even if that creature wasn't on the battlefield (or was a Werewolf or a Wolf) when Moonmist resolved."),
  (15141, "Once the enchanted creature has been declared as an attacking or blocking creature, causing it to stop being a Human won't remove it from combat. It will lose the +2/+2 bonus, however."),
  (15142, "Past in Flames affects only cards in your graveyard at the time it resolves. Instant and sorcery cards put into your graveyard later in the turn won't gain flashback."),
  (15143, "Starting with the player whose turn it is, each player chooses a creature in turn order. Players will know the choice of each player who chose before them."),
  (15144, "The Spirit card must already be in your graveyard when the ability triggers at the beginning of your upkeep. If there is no Spirit card in your graveyard when your upkeep begins, the ability will be removed from the stack with no effect."),
  (15145, "The Zombie creature token you put onto the battlefield will also get a +1/+1 counter."),
  (15146, "The active player chooses which creatures will be sacrificed first, then each other player in turn order does the same. Then all creatures are sacrificed simultaneously."),
  (15147, "The creature card returned to your hand is chosen at random as the ability resolves. If any player responds to the ability, that player won't yet know what card will be returned."),
  (15148, "The creature you sacrifice for the ability of Stitcher's Apprentice could be the Homunculus you've just created. It could also be Stitcher's Apprentice itself."),
  (15149, "The delayed triggered ability that exiles the token isn't a characteristic of the token. If an effect such as populate copies the token, the new copy won't be exiled."),
  (15150, "The power and toughness of the Ooze tokens will constantly update as Gutter Grime accumulates slime counters."),
  (15151, "The token doesn't have haste (unless the card it's copying has haste) and usually won't be able to attack."),
  (15152, "The token is a Spirit in addition to its other types. This is a copiable value of the token that other effects may copy."),
  (15153, "The triggered ability checks whether the equipped creature as it last existed on the battlefield was a Human. (It doesn't matter what its creature types are in the graveyard.)"),
  (15154, "Traitorous Blood can target any creature, even one that's tapped or one you already control."),
  (15155, "Whether or not a creature is a Werewolf or a Wolf is checked only as combat damage is dealt. If the creature isn't a Werewolf or a Wolf at that time, its combat damage will be prevented."),
  (15156, "You can sacrifice Bloodflow Connoisseur to pay the cost for its own ability. In this case, nothing happens as the ability resolves."),
  (15157, "You can sacrifice Falkenrath Aristocrat to pay the cost of its own ability. It won't receive a counter or gain indestructible, but it will enable abilities that check when or if a creature dies."),
  (15158, "You choose which player or planeswalker the Angel token is attacking. It doesn't have to be attacking the same player or planeswalker that Geist of Saint Traft is attacking."),
  (15159, "You create a token and sacrifice a creature all while the activated ability is resolving. Nothing can happen between the two, and no player may choose to take actions.")
]).isNone

end Mtg.Engine.SisRulingTests.Part1

namespace Mtg.Engine.SisRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def sisMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) me) opp

private def sis3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErrSis {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def isOkSis {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

private def stepToChoice (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ => g
    | _ => stepToChoice (applyIdle g) n

private def stepToReplacementSis (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .chooseReplacement .. => g
    | .none =>
      if g.stack.isEmpty then g
      else stepToReplacementSis (mustApply g g.priority .pass) n
    | _ => stepToReplacementSis (applyIdle g) n

private def pickCopyReplacementSis (g : Game) (p : PlayerId) (targetId : ObjectId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => c.kind == .entersAsCopy && c.grantor == some targetId) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def payWithChoice (g : Game) (p : PlayerId) (objId : ObjectId) : Game :=
  let g1 := match g.apply p .pay with | .ok x => x | .error _ => g
  match g1.pending with
  | .resolutionChoice _ _ =>
    match g1.apply p (.choosePermanents #[objId]) with
    | .ok x => match x.apply p .pay with | .ok y => y | .error _ => x
    | .error _ => mustApply g1 p (.sacrifice objId)
  | _ =>
    match g1.apply p (.sacrifice objId) with
    | .ok x => x
    | .error _ => g1

private def passAll3Sis (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def testHumanSis : CardDef :=
  fromOracle [
    "Town Guard SIS",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2"
  ]

private def testSpiritSis : CardDef :=
  fromOracle [
    "Drift Spirit SIS",
    "{1}{W}",
    "Creature — Spirit",
    "1/1",
    "Flying"
  ]

private def testZombieSis : CardDef :=
  fromOracle [
    "Grim Corpse SIS",
    "{1}{B}",
    "Creature — Zombie",
    "2/2"
  ]

private def testWolfWerewolfSis : CardDef :=
  fromOracle [
    "Hybrid Lupine SIS",
    "{2}{G}",
    "Creature — Wolf Werewolf",
    "2/2"
  ]

private def testArtifactCreatureSis : CardDef :=
  fromOracle [
    "Iron Golem SIS",
    "{2}",
    "Artifact Creature — Construct",
    "2/2"
  ]

private def testBlueCreatureSis : CardDef :=
  fromOracle [
    "Blue Drake SIS",
    "{1}{U}",
    "Creature — Drake",
    "2/2"
  ]

private def testRedCreatureSis : CardDef :=
  fromOracle [
    "Red Hound SIS",
    "{1}{R}",
    "Creature — Dog",
    "2/2"
  ]

private def testVampireSis : CardDef :=
  fromOracle [
    "Night Vampire SIS",
    "{1}{B}",
    "Creature — Vampire",
    "2/2"
  ]

private def testTurnIntoBearSis : CardDef :=
  fromOracle [
    "Bearform SIS",
    "{U}",
    "Instant",
    "Target creature becomes a Bear with base power and toughness 2/2 until end of turn."
  ]

private def testTurnIntoWerewolfSis : CardDef :=
  fromOracle [
    "Wolfshift SIS",
    "{G}",
    "Instant",
    "Target creature becomes a Werewolf in addition to its other types until end of turn."
  ]

private def testTurnIntoHumanSis : CardDef :=
  fromOracle [
    "Humanshaper SIS",
    "{W}",
    "Instant",
    "Target creature becomes a Human in addition to its other types until end of turn."
  ]

private def testMurderSis : CardDef :=
  fromOracle [
    "Murder SIS",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testNaturalizeSis : CardDef :=
  fromOracle [
    "Naturalize SIS",
    "{1}{G}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def testCancelSis : CardDef :=
  fromOracle [
    "Cancel SIS",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testAttackTaxSis : CardDef :=
  fromOracle [
    "Propaganda SIS",
    "{2}{U}",
    "Enchantment",
    "Creatures can't attack you unless their controller pays {2} for each creature they control that's attacking you."
  ]

private def testAttackWatcherSis : CardDef :=
  fromOracle [
    "Attack Watcher SIS",
    "{1}{W}",
    "Creature — Soldier",
    "2/2",
    "Whenever a creature you control attacks, you gain 3 life."
  ]

private def testEtbWatcherSis : CardDef :=
  fromOracle [
    "Etb Watcher SIS",
    "{1}{W}",
    "Creature — Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def testDiesWatcherSis : CardDef :=
  fromOracle [
    "Dies Watcher SIS",
    "{1}{B}",
    "Creature — Cleric",
    "1/1",
    "Whenever a creature dies, you gain 2 life."
  ]

private def testPingerSis : CardDef :=
  fromOracle [
    "Grave Pinger SIS",
    "{1}{R}",
    "Creature — Goblin",
    "1/1",
    "{R}: This creature deals 2 damage to target opponent."
  ]

private def testEtbLifeSis : CardDef :=
  fromOracle [
    "Healer Elf SIS",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "When this creature enters, you gain 4 life."
  ]

private def testMillSelfSis : CardDef :=
  fromOracle [
    "Self Mill SIS",
    "{U}",
    "Instant",
    "Mill a card."
  ]

private def testYixlidJailerSis : CardDef :=
  fromOracle [
    "Yixlid Jailer SIS",
    "{1}{B}",
    "Creature — Zombie Wizard",
    "2/1",
    "Cards in graveyards lose all abilities."
  ]

private def testFlashJailerSis : CardDef :=
  fromOracle [
    "Flash Jailer SIS",
    "{1}{B}",
    "Creature — Zombie Wizard",
    "2/1",
    "Flash",
    "Cards in graveyards lose all abilities."
  ]

private def testGyGrantPingerSis : CardDef :=
  fromOracle [
    "Graveyard Pinger Enabler SIS",
    "{1}{R}",
    "Enchantment",
    "Creature cards in your graveyard have \"{R}: This creature deals 2 damage to target opponent.\""
  ]

private def testShapeshifterCopySis : CardDef :=
  fromOracle [
    "Mimic Shapeshifter SIS",
    "{2}{U}",
    "Creature — Shapeshifter",
    "2/2",
    "{U}: This creature becomes a copy of another target creature until end of turn."
  ]

/-! ### 1. Angel of Flight Alabaster (15144) -/

#guard
  -- Upkeep returns target Spirit card from graveyard to hand.
  let g := addToGraveyard (addPermanent sisMain angelOfFlightAlabaster me me) testSpiritSis me
  let g := skipTo (skipTo (skipTo (skipTo g .end 40) .upkeep 60) .end 60) .upkeep 60
  let g := settle g
  inHand g me "Drift Spirit SIS" && !inGraveyard g me "Drift Spirit SIS"

#guard
  -- No Spirit card in graveyard at upkeep -> trigger does not go on stack.
  let g := addToGraveyard (addPermanent sisMain angelOfFlightAlabaster me me) grizzlyBears me
  let g := skipTo (skipTo (skipTo (skipTo g .end 40) .upkeep 60) .end 60) .upkeep 60
  g.stack.isEmpty && inGraveyard g me "Grizzly Bears"

/-! ### 2. Bonds of Faith (15141) -/

#guard
  -- Enchanting a Human gives +2/+2 and allows attacking; enchanting a non-Human denies attacking/blocking without +2/+2.
  let gH := addPermanent sisMain testHumanSis me me
  let gH := addAttachedAura gH bondsOfFaith (namedPermanent gH "Town Guard SIS") me me
  let humanBuffed := power gH "Town Guard SIS" == 4 && toughness gH "Town Guard SIS" == 4
  let gB := addPermanent sisMain grizzlyBears me me
  let gB := addAttachedAura gB bondsOfFaith (namedPermanent gB "Grizzly Bears") me me
  let bearUnbuffed := power gB "Grizzly Bears" == 2 && toughness gB "Grizzly Bears" == 2
  let gBAtk := passBoth (skipTo gB .beginningOfCombat 80)
  let bearCantAtk := isErrSis (gBAtk.apply me (.declareAttackers #[(namedPermanent gBAtk "Grizzly Bears").id]))
  humanBuffed && bearUnbuffed && bearCantAtk

#guard
  -- Ruling 15141: Losing Human mid-combat removes +2/+2 but does NOT remove the attacker from combat.
  let g := addPermanent sisMain testHumanSis me me
  let g := addAttachedAura g bondsOfFaith (namedPermanent g "Town Guard SIS") me me
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let guardId := (namedPermanent g "Town Guard SIS").id
  let g := mustApply g me (.declareAttackers #[guardId])
  -- In declare attackers priority window, turn Town Guard SIS into a non-Human Bear 2/2.
  let g := settle (castFra g testTurnIntoBearSis [tgt g "Town Guard SIS"])
  let stillAttacking := (namedPermanent g "Town Guard SIS").status.attacking
  let lostBuff := power g "Town Guard SIS" == 2 && toughness g "Town Guard SIS" == 2
  let g := settle (skipTo g .postcombatMain 80)
  stillAttacking && lostBuff && life g opp == 18

/-! ### 3. Divine Reckoning (15143) -/

#guard
  -- Ruling 15143: 3-player APNAP choice order, player with 0 creatures skipped, unchosen creatures destroyed, flashback works.
  let g := addPermanent (addPermanent sis3p grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g := addPermanent (addPermanent g testHumanSis ⟨2⟩ ⟨2⟩) testZombieSis ⟨2⟩ ⟨2⟩
  -- P1 controls 0 creatures; P0 and P2 each control 2 creatures.
  let g := everyColor (addToHand g divineReckoning ⟨0⟩) ⟨0⟩
  let dr := handCardNamed g ⟨0⟩ "Divine Reckoning"
  let g := mustApply (mustApply g ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay
  let g := passAll3Sis g
  -- First prompt must be active player P0!
  let p0First := g.pending.promptPlayer? == some ⟨0⟩
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Hill Giant").id])
  -- P1 has no creatures, so next prompt must be P2!
  let p2Next := g.pending.promptPlayer? == some ⟨2⟩
  let g := mustApply g ⟨2⟩ (.choosePermanents #[(namedPermanent g "Grim Corpse SIS").id])
  let g := Idle.settle g 30
  let keptRight := onBattlefield g "Hill Giant" && !onBattlefield g "Grizzly Bears" &&
    onBattlefield g "Grim Corpse SIS" && !onBattlefield g "Town Guard SIS" &&
    inGraveyard g ⟨0⟩ "Divine Reckoning"
  -- Cast Divine Reckoning again via Flashback {5}{W}{W} and verify it exiles on resolution.
  let g := withWhiteMana g ⟨0⟩ 7
  let drGy := namedGraveyardCard g ⟨0⟩ "Divine Reckoning"
  let g := mustApply (mustApply g ⟨0⟩ (.cast drGy.id)) ⟨0⟩ .pay
  let g := Idle.settle (passAll3Sis g) 30
  p0First && p2Next && keptRight && inExile g "Divine Reckoning"

/-! ### 4. Elder Cathar & Requiem Angel -/

#guard
  -- Elder Cathar puts 2 +1/+1 counters on a Human, vs 1 +1/+1 counter on a non-Human.
  let gH := addPermanent (addPermanent sisMain elderCathar me me) testHumanSis me me
  let gH := settle (castFra gH testMurderSis [tgt gH "Elder Cathar"])
  let gB := addPermanent (addPermanent sisMain elderCathar me me) grizzlyBears me me
  let gB := settle (castFra gB testMurderSis [tgt gB "Elder Cathar"])
  counters gH "Town Guard SIS" == 2 && counters gB "Grizzly Bears" == 1

#guard
  -- Requiem Angel triggers for another non-Spirit creature dying, NOT for a Spirit dying.
  let g := addPermanent (addPermanent (addPermanent sisMain requiemAngel me me) grizzlyBears me me) testSpiritSis me me
  let g := settle (castFra g testMurderSis [tgt g "Drift Spirit SIS"])
  let noTokenForSpirit := (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .spirit)).size == 0
  let g := settle (castFra g testMurderSis [tgt g "Grizzly Bears"])
  let oneTokenForBear := (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .spirit)).size == 1
  noTokenForSpirit && oneTokenForBear

/-! ### 5. Feeling of Dread (15130) -/

#guard
  -- Ruling 15130: If 1 of 2 targets becomes illegal before resolution, the other creature is still tapped.
  let g := addPermanent (addPermanent sisMain grizzlyBears opp opp) hillGiant opp opp
  let g := everyColor (addToHand (addToHand g feelingOfDread me) testMurderSis me) me
  let fod := handCardNamed g me "Feeling of Dread"
  let g := mustApply g me (.cast fod.id)
  let g := mustApply g me (.targets #[perm g "Grizzly Bears", perm g "Hill Giant"])
  let g := mustApply g me .pay
  -- In response, destroy Grizzly Bears so it's an illegal target when Feeling of Dread resolves.
  let mur := handCardNamed g me "Murder SIS"
  let g := mustApply (mustApply (mustApply g me (.cast mur.id)) me (tgt g "Grizzly Bears")) me .pay
  let g := settle g
  !onBattlefield g "Grizzly Bears" && (namedPermanent g "Hill Giant").status.tapped

/-! ### 6. Séance (15149, 15151, 15152) -/

#guard
  -- Rulings 15149, 15151, 15152: Upkeep optional exile creates copy token that is also a Spirit
  -- (copiable value), has summoning sickness (no haste), triggers ETB, and is exiled at end step
  -- while a Cackling Counterpart copy of that token is NOT exiled.
  let g := addToGraveyard (addPermanent sisMain seance me me) testEtbLifeSis me
  let g := skipTo (skipTo (skipTo (skipTo g .end 40) .upkeep 60) .end 60) .upkeep 60
  -- Choose target Healer Elf SIS for Séance trigger and accept the optional exile.
  let g := stepToChoice g 30
  let g := mustApply g me .accept
  let g := Idle.settle g 30
  let tok := namedPermanent g "Healer Elf SIS"
  let tokIsSpirit := g.hasSubtype tok .spirit && g.hasSubtype tok .elf && tok.printed.isToken
  let tokSick := tok.status.summoningSick && !g.hasSimpleKeyword tok .haste
  let etbFired := life g me == 24 && inExile g "Healer Elf SIS"
  -- Copy the Séance token with Cackling Counterpart during main phase (ruling 15152 & 15149).
  let g := skipTo g .precombatMain 30
  let g := settle (castFra g cacklingCounterpart [tgt g "Healer Elf SIS"])
  let twoCopies := (g.battlefield.filter (·.name == "Healer Elf SIS")).size == 2
  -- Advance to end step: original Séance token is exiled, Cackling Counterpart copy survives AND is still a Spirit!
  let g := settle (skipTo g .end 80)
  let survivors := g.battlefield.filter (·.name == "Healer Elf SIS")
  let copySurvivedAndIsSpirit :=
    survivors.size == 1 &&
      survivors.all (fun s => g.hasSubtype s .spirit && g.hasSubtype s .elf)
  tokIsSpirit && tokSick && etbFired && twoCopies && copySurvivedAndIsSpirit

/-! ### 7. Havengul Runebinder (15119, 15145) -/

#guard
  -- Rulings 15119 & 15145: Exiling a creature card is part of cost payment before priority;
  -- on resolution, newly created Zombie token ALSO receives a +1/+1 counter (becoming 3/3).
  let g := addToGraveyard (addPermanent (addPermanent sisMain havengulRunebinder me me) testZombieSis me me) grizzlyBears me
  let g := everyColor g me
  let hr := namedPermanent g "Havengul Runebinder"
  let bearGy := namedGraveyardCard g me "Grizzly Bears"
  let g := mustApply g me (.activate hr.id 0)
  let g := payWithChoice g me bearGy.id
  -- Before ability resolves (while still on stack), Grizzly Bears is already exiled (ruling 15119)!
  let exiledBeforeResolve := !g.stack.isEmpty && inExile g "Grizzly Bears"
  let g := settle g
  let zToks := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .zombie)
  let newZombiePumped :=
    zToks.size == 1 && zToks.all (fun z => z.status.plusOnePlusOne == 1 && g.power z == 3 && g.toughness z == 3)
  let existingZombiePumped := counters g "Grim Corpse SIS" == 1
  exiledBeforeResolve && newZombiePumped && existingZombiePumped

/-! ### 8. Stitcher's Apprentice (15121, 15148, 15159) -/

#guard
  -- Rulings 15121, 15148, 15159: Create Homunculus then sacrifice during one resolution;
  -- can sacrifice the newly created Homunculus token, and ETB trigger resolves after the sacrifice.
  let g := addPermanent (addPermanent sisMain stitchersApprentice me me) testEtbWatcherSis me me
  let g := everyColor g me
  let sa := namedPermanent g "Stitcher's Apprentice"
  let g := mustApply (mustApply g me (.activate sa.id 0)) me .pay
  let g := passBoth g
  -- Now resolving: Homunculus token has been created and we are immediately prompted to sacrifice a creature
  -- BEFORE Etb Watcher SIS's trigger can even go on the stack (ruling 15121 & 15159)!
  let homTok? := g.battlefield.find? (fun o => o.printed.isToken && g.hasSubtype o .homunculus)
  let etbNotResolvedYet := life g me == 20 && homTok?.isSome
  let homId := (homTok?.get!).id
  let g := Idle.settle (mustApply g me (.choosePermanents #[homId])) 30
  -- Homunculus was sacrificed (ruling 15148), Apprentice survived, and ETB trigger then resolved (+1 life).
  etbNotResolvedYet && onBattlefield g "Stitcher's Apprentice" &&
    !(g.battlefield.any (fun o => o.id == homId)) && life g me == 21

#guard
  -- Ruling 15148: Can also sacrifice Stitcher's Apprentice itself, leaving the new Homunculus token.
  let g := addPermanent sisMain stitchersApprentice me me
  let g := everyColor g me
  let sa := namedPermanent g "Stitcher's Apprentice"
  let g := mustApply (mustApply g me (.activate sa.id 0)) me .pay
  let g := passBoth g
  let g := Idle.settle (mustApply g me (.choosePermanents #[sa.id])) 30
  !onBattlefield g "Stitcher's Apprentice" &&
    (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .homunculus)).size == 1

/-! ### 9. Barter in Blood (15123, 15133, 15146) -/

#guard
  -- Rulings 15123, 15133, 15146: Castable with <2 creatures; 3-player APNAP choice order
  -- (P0 chooses 2 of 3, P1 with 1 auto-sacrifices that 1, P2 chooses 2 of 3), all 5 sacrificed simultaneously.
  let g := addPermanent (addPermanent (addPermanent sis3p grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) testHumanSis ⟨0⟩ ⟨0⟩
  let g := addPermanent g testSpiritSis ⟨1⟩ ⟨1⟩
  let g := addPermanent (addPermanent (addPermanent g testZombieSis ⟨2⟩ ⟨2⟩) testVampireSis ⟨2⟩ ⟨2⟩) testRedCreatureSis ⟨2⟩ ⟨2⟩
  let g := everyColor (addToHand g barterInBlood ⟨0⟩) ⟨0⟩
  let bib := handCardNamed g ⟨0⟩ "Barter in Blood"
  let g := mustApply (mustApply g ⟨0⟩ (.cast bib.id)) ⟨0⟩ .pay
  let g := passAll3Sis g
  -- P0 prompted first to choose 2 of 3 creatures.
  let p0First := g.pending.promptPlayer? == some ⟨0⟩
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Grizzly Bears").id, (namedPermanent g "Hill Giant").id])
  -- Before P2 chooses, P0's creatures are STILL on battlefield (simultaneous sacrifice, ruling 15146)!
  let stillOnBfBeforeP2 := onBattlefield g "Grizzly Bears" && onBattlefield g "Drift Spirit SIS"
  -- P1 had only 1 creature (auto-chosen, ruling 15133), so P2 is prompted next!
  let p2Next := g.pending.promptPlayer? == some ⟨2⟩
  let g := mustApply g ⟨2⟩ (.choosePermanents #[(namedPermanent g "Grim Corpse SIS").id, (namedPermanent g "Night Vampire SIS").id])
  let g := Idle.settle g 30
  p0First && stillOnBfBeforeP2 && p2Next &&
    onBattlefield g "Town Guard SIS" && !onBattlefield g "Grizzly Bears" && !onBattlefield g "Hill Giant" &&
    !onBattlefield g "Drift Spirit SIS" &&
    onBattlefield g "Red Hound SIS" && !onBattlefield g "Grim Corpse SIS" && !onBattlefield g "Night Vampire SIS"

/-! ### 10. Bloodflow Connoisseur (15156) & Falkenrath Aristocrat (15125, 15134, 15157) -/

#guard
  -- Ruling 15156: Bloodflow Connoisseur can sacrifice itself to pay its own cost (resolves as no-op).
  let g := addPermanent sisMain bloodflowConnoisseur me me
  let bc := namedPermanent g "Bloodflow Connoisseur"
  let g := settle (payWithChoice (mustApply g me (.activate bc.id 0)) me bc.id)
  !onBattlefield g "Bloodflow Connoisseur" && inGraveyard g me "Bloodflow Connoisseur"

#guard
  -- Rulings 15125 & 15134: Falkenrath Aristocrat sacrificing a Human gains indestructible AND +1/+1 counter;
  -- non-Human gains indestructible without +1/+1 counter; checks Human on battlefield (LKI).
  let g := addPermanent (addPermanent (addPermanent sisMain falkenrathAristocrat me me) testHumanSis me me) grizzlyBears me me
  let fa := namedPermanent g "Falkenrath Aristocrat"
  let bear := namedPermanent g "Grizzly Bears"
  let g := settle (payWithChoice (mustApply g me (.activate fa.id 0)) me bear.id)
  let afterBear := g.hasSimpleKeyword (namedPermanent g "Falkenrath Aristocrat") .indestructible &&
    counters g "Falkenrath Aristocrat" == 0
  -- Sacrifice Town Guard SIS (a Human) next!
  let hum := namedPermanent g "Town Guard SIS"
  let g := settle (payWithChoice (mustApply g me (.activate fa.id 0)) me hum.id)
  let afterHuman := g.hasSimpleKeyword (namedPermanent g "Falkenrath Aristocrat") .indestructible &&
    counters g "Falkenrath Aristocrat" == 1
  -- Battlefield LKI check (ruling 15125): non-Human creature turned into a Human on battlefield before sacrifice!
  let g2 := addPermanent (addPermanent sisMain falkenrathAristocrat me me) grizzlyBears me me
  let g2 := settle (castFra g2 testTurnIntoHumanSis [tgt g2 "Grizzly Bears"])
  let fa2 := namedPermanent g2 "Falkenrath Aristocrat"
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let g2 := settle (payWithChoice (mustApply g2 me (.activate fa2.id 0)) me bear2.id)
  let lkiHumanWorked := counters g2 "Falkenrath Aristocrat" == 1
  afterBear && afterHuman && lkiHumanWorked

#guard
  -- Ruling 15157: Falkenrath Aristocrat can sacrifice itself, enabling dies triggers.
  let g := addPermanent (addPermanent sisMain falkenrathAristocrat me me) testDiesWatcherSis me me
  let fa := namedPermanent g "Falkenrath Aristocrat"
  let g := settle (payWithChoice (mustApply g me (.activate fa.id 0)) me fa.id)
  !onBattlefield g "Falkenrath Aristocrat" && life g me == 22

/-! ### 11. Haunted Fengraf (15118, 15124, 15147) & Ghoulraiser -/

#guard
  -- Rulings 15124 & 15147: Haunted Fengraf doesn't target; a creature card milled into the graveyard
  -- in response to Haunted Fengraf's ability can be returned to hand on resolution!
  let g := addToLibraryTop (addPermanent sisMain hauntedFengraf me me) grizzlyBears me
  let g := everyColor (addToHand g testMillSelfSis me) me
  let hf := namedPermanent g "Haunted Fengraf"
  -- Activate Haunted Fengraf's 2nd ability ({3}, {T}, Sacrifice: return random creature) with empty graveyard!
  let g := mustApply (mustApply g me (.activate hf.id 1)) me .pay
  -- In response, mill Grizzly Bears into your graveyard!
  let ms := handCardNamed g me "Self Mill SIS"
  let g := mustApply (mustApply g me (.cast ms.id)) me .pay
  let g := settle g
  inHand g me "Grizzly Bears" && !inGraveyard g me "Grizzly Bears"

#guard
  -- Ghoulraiser returns a Zombie card at random from your graveyard on ETB.
  let g := addToGraveyard sisMain testZombieSis me
  let g := settle (enterPermanent g ghoulraiser me)
  inHand g me "Grim Corpse SIS" && !inGraveyard g me "Grim Corpse SIS"

/-! ### 12. Increasing Ambition, Brimstone Volley, Hollowhenge Scavenger, Devil's Play, Forge Devil (15126), Traitorous Blood (15154), Vessel of Endless Rest -/

#guard
  -- Increasing Ambition: 1 card when cast from hand, 2 cards when cast via flashback from graveyard!
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop sisMain grizzlyBears me) hillGiant me) shock me
  let g := everyColor (addToHand g increasingAmbition me) me
  let ia := handCardNamed g me "Increasing Ambition"
  let g := Idle.settle (mustApply (mustApply g me (.cast ia.id)) me .pay) 30
  let afterHand := handSize g me == 1 && inGraveyard g me "Increasing Ambition"
  let g := withBlackMana g me 8
  let iaGy := namedGraveyardCard g me "Increasing Ambition"
  let g := Idle.settle (mustApply (mustApply g me (.cast iaGy.id)) me .pay) 30
  afterHand && handSize g me == 3 && inExile g "Increasing Ambition"

#guard
  -- Brimstone Volley & Hollowhenge Scavenger: Morbid false vs true.
  let g0 := settle (castFra sisMain brimstoneVolley [.target (.player opp)])
  let noMorbidDmg := life g0 opp == 17
  let g1 := addPermanent sisMain grizzlyBears opp opp
  let g1 := settle (castFra g1 testMurderSis [tgt g1 "Grizzly Bears"])
  let g1 := settle (castFra g1 brimstoneVolley [.target (.player opp)])
  let g1 := settle (enterPermanent g1 hollowhengeScavenger me)
  noMorbidDmg && life g1 opp == 15 && life g1 me == 25

#guard
  -- Devil's Play deals X damage from hand and via flashback {X}{R}{R}{R}.
  let g := everyColor (addToHand sisMain devilsPlay me) me
  let dp := handCardNamed g me "Devil's Play"
  let g := settle (mustApply (mustApply (mustApply (mustApply g me (.cast dp.id)) me (.chooseX 3)) me (.target (.player opp))) me .pay)
  let afterHand := life g opp == 17 && inGraveyard g me "Devil's Play"
  let g := withRedMana g me 6
  let dpGy := namedGraveyardCard g me "Devil's Play"
  let g := settle (mustApply (mustApply (mustApply (mustApply g me (.cast dpGy.id)) me (.chooseX 2)) me (.target (.player opp))) me .pay)
  afterHand && life g opp == 15 && inExile g "Devil's Play"

#guard
  -- Ruling 15126: Forge Devil's ETB trigger is mandatory; if it's the only creature, it must target itself.
  let g := settle (enterPermanent sisMain forgeDevil me)
  !onBattlefield g "Forge Devil" && inGraveyard g me "Forge Devil" && life g me == 19

#guard
  -- Ruling 15154: Traitorous Blood can target a tapped creature or a creature you already control.
  let g := addPermanent (addPermanent sisMain grizzlyBears opp opp) hillGiant me me
  let g := tapped g "Grizzly Bears"
  let g := settle (castFra g traitorousBlood [tgt g "Grizzly Bears"])
  let stoleTapped := g.controlledBy (namedPermanent g "Grizzly Bears") me &&
    !(namedPermanent g "Grizzly Bears").status.tapped &&
    g.hasSimpleKeyword (namedPermanent g "Grizzly Bears") .haste &&
    g.hasSimpleKeyword (namedPermanent g "Grizzly Bears") .trample
  let g := settle (castFra g traitorousBlood [tgt g "Hill Giant"])
  let targetedOwn := g.hasSimpleKeyword (namedPermanent g "Hill Giant") .haste &&
    g.hasSimpleKeyword (namedPermanent g "Hill Giant") .trample
  stoleTapped && targetedOwn

#guard
  -- Vessel of Endless Rest puts target graveyard card on bottom of owner's library and taps for any color.
  let g := addToLibraryTop (addToGraveyard sisMain grizzlyBears opp) shock opp
  let g := settle (enterPermanent g vesselOfEndlessRest me)
  let putOnBottom := !inGraveyard g opp "Grizzly Bears" &&
    ((g.player opp).library[0]?.map (fun id => (g.object! id).name)) == some "Grizzly Bears"
  let ver := namedPermanent g "Vessel of Endless Rest"
  let g := mustApply g me (.tapForMana ver.id (.colored .blue))
  putOnBottom && (g.player me).manaPool.blue == 1

/-! ### 13. Past in Flames (15142) -/

#guard
  -- Ruling 15142: Grants flashback to instant/sorcery cards in your graveyard at resolution,
  -- NOT to cards put into your graveyard later in the turn.
  let g := addToGraveyard (addToHand sisMain shock me) lightningBolt me
  let g := settle (castFra g pastInFlames)
  -- Put Shock into graveyard AFTER Past in Flames resolved by casting it.
  let g := settle (castFra g shock [.target (.player opp)])
  -- Lightning Bolt (was in GY when Past in Flames resolved) CAN be cast with flashback!
  let boltGy := namedGraveyardCard g me "Lightning Bolt"
  let shockGy := namedGraveyardCard g me "Shock"
  let g := withRedMana g me 4
  let boltFlashbackOk := isOkSis (g.apply me (.cast boltGy.id))
  let shockNoFlashback := isErrSis (g.apply me (.cast shockGy.id))
  let g := settle (mustApply (mustApply (mustApply g me (.cast boltGy.id)) me (.target (.player opp))) me .pay)
  boltFlashbackOk && shockNoFlashback && life g opp == 15 && inExile g "Lightning Bolt"

/-! ### 14. Gutter Grime (15131, 15135, 15150 & CR 201.5a) -/

#guard
  -- Rulings 15131, 15135, 15150: Dynamic Ooze P/T updates with slime counters; nontoken-only;
  -- two Gutter Grimes keep their Ooze tokens isolated; leaving play makes its Ooze tokens 0/0 -> SBA graveyard!
  let g := addPermanent (addPermanent (addPermanent sisMain gutterGrime me me) grizzlyBears me me) hillGiant me me
  let gg1Id := (namedPermanent g "Gutter Grime").id
  -- 1st nontoken creature dies -> GG1 gets 1st slime counter & creates Ooze #1 (1/1).
  let g := settle (castFra g testMurderSis [tgt g "Grizzly Bears"])
  let oozes1 := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze)
  let step1Ok := oozes1.size == 1 &&
    oozes1.all (fun z => g.power z == 1 && g.toughness z == 1)
  -- Add a 2nd Gutter Grime (GG2) BEFORE killing Hill Giant (ruling 15135)!
  let g := addPermanent g gutterGrime me me
  let gg2Id := (g.battlefield.find? (fun o => o.name == "Gutter Grime" && o.id != gg1Id)).get!.id
  -- 2nd nontoken creature dies -> BOTH GG1 (now 2 counters) and GG2 (now 1 counter) trigger!
  let g := settle (castFra g testMurderSis [tgt g "Hill Giant"])
  let gg1Oozes := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze && g.power o == 2 && g.toughness o == 2)
  let gg2Oozes := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze && g.power o == 1 && g.toughness o == 1)
  -- GG1's two Oozes are BOTH 2/2 (ruling 15150); GG2's one Ooze is 1/1 (ruling 15135)!
  let step2Ok := gg1Oozes.size == 2 && gg2Oozes.size == 1
  -- Killing a TOKEN creature does NOT trigger Gutter Grime!
  let tokId := (gg2Oozes[0]!).id
  let g := settle (castFra g testMurderSis [.target (.permanent tokId)])
  let tokenDidntTrigger := (g.findObject? gg1Id).any (fun o => o.status.counterCount .slime == 2) &&
    (g.findObject? gg2Id).any (fun o => o.status.counterCount .slime == 1)
  -- Put a fresh creature and kill it so GG1 has 3 counters (3 Oozes at 3/3) and GG2 has 2 counters (1 Ooze at 2/2).
  let g := addPermanent g testHumanSis me me
  let g := settle (castFra g testMurderSis [tgt g "Town Guard SIS"])
  let gg2SurvId := (g.battlefield.find? (fun o => o.printed.isToken && g.hasSubtype o .ooze && g.power o == 2 && g.toughness o == 2)).get!.id
  -- Destroy GG1 (ruling 15131)!
  let g := settle (castFra g testNaturalizeSis [.target (.permanent gg1Id)])
  -- All 3 of GG1's Oozes became 0/0 and died to SBA, while GG2's Ooze survived as 2/2!
  let remainingOozes := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze)
  let gg2Survived := remainingOozes.size == 1 &&
    remainingOozes.all (fun z => z.id == gg2SurvId && g.power z == 2 && g.toughness z == 2)
  step1Ok && step2Ok && tokenDidntTrigger && gg2Survived

#guard
  -- CR 201.5a (Gutter Grime + Cackling Counterpart): With 2 slime counters on Gutter Grime,
  -- casting Cackling Counterpart on its 2/2 Ooze preserves the bound reference to Gutter Grime
  -- (not Cackling Counterpart): the copy enters as 2/2, both Oozes grow to 3/3 on the 3rd
  -- slime counter, and all Oozes become 0/0 and die to SBA when Gutter Grime leaves play.
  let g := addPermanent (addPermanent (addPermanent sisMain gutterGrime me me) grizzlyBears me me) hillGiant me me
  let ggId := (namedPermanent g "Gutter Grime").id
  let g := settle (castFra g testMurderSis [tgt g "Grizzly Bears"])
  let g := settle (castFra g testMurderSis [tgt g "Hill Giant"])
  let origOozes := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze)
  let origOozeId := (origOozes[0]!).id
  let preCopyOk := origOozes.size == 2 && origOozes.all (fun z => g.power z == 2 && g.toughness z == 2)
  -- Copy the 2/2 Ooze token with Cackling Counterpart!
  let g := settle (castFra g cacklingCounterpart [.target (.permanent origOozeId)])
  let oozesAfterCopy := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze)
  let copyToken? := oozesAfterCopy.find? (fun o => !origOozes.any (·.id == o.id))
  let copyEnters22 := oozesAfterCopy.size == 3 &&
    copyToken?.any (fun c => g.power c == 2 && g.toughness c == 2) &&
    oozesAfterCopy.all (fun z => g.power z == 2 && g.toughness z == 2)
  -- Kill a 3rd nontoken creature -> Gutter Grime gets 3rd slime counter -> ALL Oozes (incl. copy) grow to 3/3!
  let g := addPermanent g testHumanSis me me
  let g := settle (castFra g testMurderSis [tgt g "Town Guard SIS"])
  let oozesAt3 := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze)
  let allGrowTo33 := oozesAt3.size == 4 &&
    copyToken?.any (fun c => (g.findObject? c.id).any (fun cur => g.power cur == 3 && g.toughness cur == 3)) &&
    oozesAt3.all (fun z => g.power z == 3 && g.toughness z == 3)
  -- Destroy Gutter Grime -> all 4 Oozes (incl. Cackling Counterpart copy) become 0/0 and die to SBA!
  let g := settle (castFra g testNaturalizeSis [.target (.permanent ggId)])
  let allDieWhenGgLeaves := (g.battlefield.filter (fun o => g.hasSubtype o .ooze)).isEmpty
  preCopyOk && copyEnters22 && allGrowTo33 && allDieWhenGgLeaves

#guard
  -- CR 201.5a (non-token copies: Clone ETB copy & continuous become-copy effect, plus dual Gutter Grime isolation):
  -- Non-token copies of GG1's Ooze track GG1's slime counters (2/2 -> 3/3 -> 0/0 SBA death when GG1 leaves),
  -- while GG2's Ooze stays isolated at GG2's count.
  let g := addPermanent (addPermanent (addPermanent sisMain gutterGrime me me) grizzlyBears me me) hillGiant me me
  let gg1Id := (namedPermanent g "Gutter Grime").id
  let g := settle (castFra g testMurderSis [tgt g "Grizzly Bears"])
  let g := addPermanent g gutterGrime me me
  let gg2Id := (g.battlefield.find? (fun o => o.name == "Gutter Grime" && o.id != gg1Id)).get!.id
  let g := settle (castFra g testMurderSis [tgt g "Hill Giant"])
  -- GG1 has 2 counters (two 2/2 Oozes); GG2 has 1 counter (one 1/1 Ooze).
  let gg1OozeId := (g.battlefield.find? (fun o => o.printed.isToken && g.hasSubtype o .ooze && g.power o == 2)).get!.id
  -- 1) Cast non-token Clone entering as a copy of GG1's 2/2 Ooze!
  let g := everyColor (addToHand g clone me) me
  let cloneCard := handCardNamed g me "Clone"
  let g := mustApply (mustApply g me (.cast cloneCard.id)) me .pay
  let g := stepToReplacementSis g 30
  let g := settle (pickCopyReplacementSis g me gg1OozeId)
  let clonePerm? := g.battlefield.find? (fun o => !o.printed.isToken && g.hasSubtype o .ooze)
  let clone22 := clonePerm?.any (fun c => g.power c == 2 && g.toughness c == 2)
  -- 2) Put a non-token Shapeshifter in play and activate its continuous become-copy ability targeting GG1's Ooze!
  let g := everyColor (addPermanent g testShapeshifterCopySis me me) me
  let mimicId := (namedPermanent g "Mimic Shapeshifter SIS").id
  let g := settle (mustApply (mustApply (mustApply g me (.activate mimicId 0)) me (.target (.permanent gg1OozeId))) me .pay)
  let mimic22 := (g.findObject? mimicId).any (fun m => g.hasSubtype m .ooze && g.power m == 2 && g.toughness m == 2)
  -- 3) Kill another nontoken creature -> GG1 reaches 3 counters, GG2 reaches 2 counters.
  -- Both Clone (non-token) and Mimic Shapeshifter (continuous copy) grow to 3/3!
  let g := addPermanent g testHumanSis me me
  let g := settle (castFra g testMurderSis [tgt g "Town Guard SIS"])
  let clone33 := clonePerm?.any (fun c => (g.findObject? c.id).any (fun cur => g.power cur == 3 && g.toughness cur == 3))
  let mimic33 := (g.findObject? mimicId).any (fun m => g.power m == 3 && g.toughness m == 3)
  let gg2Oozes22 := (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .ooze && g.power o == 2 && g.toughness o == 2)).size == 2
  -- 4) Destroy GG1 -> GG1's tokens, Clone, and Mimic Shapeshifter all become 0/0 and die to SBA.
  -- Because Clone and Mimic Shapeshifter are nontoken creatures you control, their deaths trigger
  -- GG2 twice (bringing GG2 from 2 to 4 slime counters and creating 2 new Oozes -> 4 Oozes at 4/4)!
  let g := settle (castFra g testNaturalizeSis [.target (.permanent gg1Id)])
  let cloneDied := clonePerm?.any (fun c => (g.findObject? c.id).isNone)
  let mimicDied := (g.findObject? mimicId).isNone && inGraveyard g me "Mimic Shapeshifter SIS"
  let gg2CountersAt4 := (g.findObject? gg2Id).any (fun o => o.status.counterCount .slime == 4)
  let onlyGg2Left := (g.battlefield.filter (fun o => g.hasSubtype o .ooze)).size == 4 &&
    (g.battlefield.filter (fun o => g.hasSubtype o .ooze)).all (fun z => z.printed.isToken && g.power z == 4 && g.toughness z == 4)
  clone22 && mimic22 && clone33 && mimic33 && gg2Oozes22 && cloneDied && mimicDied && gg2CountersAt4 && onlyGg2Left

/-! ### 15. Moonmist (15139, 15140, 15155) & Immerwolf (15116, 15117, 15138) -/

#guard
  -- Rulings 15139 & 15116: Moonmist transforms ANY DFC Human (Delver of Secrets & Mayor of Avabruck),
  -- while Immerwolf prevents non-Human Werewolves you control from transforming.
  let g := addPermanent (addPermanent (addPermanent sisMain delverOfSecrets me me) mayorOfAvabruck me me) immerwolf me me
  let g := settle (castFra g moonmist)
  let delverXformed := (namedPermanent g "Insectile Aberration").status.transformed
  let mayorXformed := (namedPermanent g "Howlpack Alpha").status.transformed
  -- Now Howlpack Alpha is a non-Human Werewolf under Immerwolf; even casting 2 spells last turn won't transform it back!
  let g := settle (castFra g shock [.target (.player opp)])
  let g := settle (castFra g shock [.target (.player opp)])
  let g := settle (skipTo g .upkeep 60)
  let stillHowlpack := onBattlefield g "Howlpack Alpha" && !onBattlefield g "Mayor of Avabruck"
  delverXformed && mayorXformed && stillHowlpack

#guard
  -- Rulings 15140 & 15155: Moonmist prevents combat damage from non-Wolf/non-Werewolf creatures
  -- dynamically checked as combat damage is dealt (including creatures gaining/losing Werewolf after Moonmist).
  let g := addPermanent (addPermanent sisMain grizzlyBears me me) immerwolf me me
  let g := settle (castFra g moonmist)
  -- Grizzly Bears is NOT a Wolf or Werewolf -> combat damage prevented; Immerwolf IS a Wolf -> deals 2 damage!
  let g1 := attackThen g #["Grizzly Bears", "Immerwolf"]
  let onlyWolfDealt := life g1 opp == 18
  -- Now give Grizzly Bears Werewolf subtype AFTER Moonmist resolved (ruling 15155)!
  let g2 := settle (castFra g testTurnIntoWerewolfSis [tgt g "Grizzly Bears"])
  let g2 := attackThen g2 #["Grizzly Bears", "Immerwolf"]
  -- With Immerwolf (+1/+1 to other Werewolf) Grizzly Bears is 3/3 Werewolf + Immerwolf 2/2 -> 5 damage total!
  onlyWolfDealt && life g2 opp == 15

#guard
  -- Rulings 15117 & 15138: Immerwolf gives Wolf+Werewolf +1/+1 only ONCE, never buffs itself even if Werewolf,
  -- and Intimidate prevents blocking by non-artifact creatures that don't share red or green.
  let g := addPermanent (addPermanent sisMain immerwolf me me) testWolfWerewolfSis me me
  let g := settle (castFra g testTurnIntoWerewolfSis [tgt g "Immerwolf"])
  let singleBonus := power g "Hybrid Lupine SIS" == 3 && toughness g "Hybrid Lupine SIS" == 3
  let noSelfBuff := power g "Immerwolf" == 2 && toughness g "Immerwolf" == 2
  -- Intimidate blocking check: Blue Drake cannot block Immerwolf, Artifact Golem & Red Hound CAN block Immerwolf.
  let gBlk := addPermanent (addPermanent (addPermanent g testBlueCreatureSis opp opp) testArtifactCreatureSis opp opp) testRedCreatureSis opp opp
  let gBlk := passBoth (skipTo gBlk .beginningOfCombat 80)
  let iwId := (namedPermanent gBlk "Immerwolf").id
  let gBlk := passBoth (mustApply gBlk me (.declareAttackers #[iwId]))
  let blueBlocked := isErrSis (gBlk.apply opp (.declareBlockers #[((namedPermanent gBlk "Blue Drake SIS").id, iwId)]))
  let artifactOk := isOkSis (gBlk.apply opp (.declareBlockers #[((namedPermanent gBlk "Iron Golem SIS").id, iwId)]))
  let redOk := isOkSis (gBlk.apply opp (.declareBlockers #[((namedPermanent gBlk "Red Hound SIS").id, iwId)]))
  singleBonus && noSelfBuff && blueBlocked && artifactOk && redOk

/-! ### 16. Geist of Saint Traft (15120, 15122, 15136, 15158) -/

#guard
  -- Rulings 15120, 15122, 15136: Angel token enters tapped & attacking, does NOT trigger attack watcher,
  -- bypasses Propaganda attack tax, is exiled at end of combat, and a Cackling Counterpart copy is NOT exiled!
  let g := addPermanent (addPermanent sisMain geistOfSaintTraft me me) testAttackWatcherSis me me
  let g := addPermanent g testAttackTaxSis opp opp
  let g := passBoth (skipTo g .beginningOfCombat 80)
  -- Give me 2 mana ONLY right at declare attackers (enough to pay Propaganda for Geist, 0 left for Angel!).
  let g := withWhiteMana g me 2
  let geistId := (namedPermanent g "Geist of Saint Traft").id
  let g := mustApply g me (.declareAttackers #[geistId])
  let g := Idle.settle g 30
  -- Attack Watcher triggered ONCE (for Geist, NOT for the Angel: ruling 15120 -> life == 23)!
  -- And Angel token entered attacking despite Propaganda and 0 remaining mana (ruling 15122)!
  let angels := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .angel)
  let angelEnteredAttacking := angels.size == 1 && angels.all (fun a => a.status.attacking && a.status.tapped)
  let attackTriggerOnlyOnce := life g me == 23
  -- Copy the Angel token with Cackling Counterpart before end of combat (ruling 15136).
  let angelId := (angels[0]!).id
  let g := settle (castFra g cacklingCounterpart [.target (.permanent angelId)])
  let g := settle (skipTo g .postcombatMain 80)
  -- Geist (2) + Angel (4) = 6 damage dealt (opp life 14); original Angel exiled at end of combat, copy survived!
  let survivors := g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .angel)
  angelEnteredAttacking && attackTriggerOnlyOnce && life g opp == 14 &&
    survivors.size == 1 && !(survivors.any (·.id == angelId))

/-! ### 17. Havengul Lich (15127, 15128, 15129, 15137) -/

#guard
  -- Rulings 15127, 15128, 15129: Activate targeting creature in opponent's graveyard;
  -- casting it puts delayed trigger ON TOP of the creature spell; even if creature spell is countered
  -- before the trigger resolves, Havengul Lich STILL gains its activated abilities and can activate them!
  let g := addToGraveyard (addPermanent sisMain havengulLich me me) testPingerSis opp
  let g := everyColor (addToHand g testCancelSis opp) me
  let g := everyColor g opp
  let lich := namedPermanent g "Havengul Lich"
  let pingerGy := namedGraveyardCard g opp "Grave Pinger SIS"
  let g := settle (mustApply (mustApply (mustApply g me (.activate lich.id 0)) me (.target (.card pingerGy.id))) me .pay)
  -- Cast Grave Pinger SIS from opponent's graveyard during our main phase!
  let g := mustApply (mustApply g me (.cast pingerGy.id)) me .pay
  -- Delayed trigger is ON TOP of Grave Pinger SIS on the stack (ruling 15129)!
  let triggerOnTop := g.stack.size == 2 && (g.object! g.stack[0]!.objectId).name == "Grave Pinger SIS"
  -- Opponent counters Grave Pinger SIS while the delayed trigger is still on the stack!
  let pingerSpellId := g.stack[0]!.objectId
  let g := mustApply g me .pass
  let cancelCard := handCardNamed g opp "Cancel SIS"
  let g := mustApply (mustApply (mustApply g opp (.cast cancelCard.id)) opp (.target (.card pingerSpellId))) opp .pay
  let g := settle g
  -- Grave Pinger SIS was countered back to opponent's graveyard, yet Havengul Lich STILL gained `{R}: Deal 2 damage`!
  let lichAfter := namedPermanent g "Havengul Lich"
  let lichActs := (g.evalLayer6Fast lichAfter).activated
  let gainedAbility := lichActs.size == 2
  -- Activate the gained ability on Havengul Lich (index 1) targeting opp!
  let g := settle (mustApply (mustApply (mustApply g me (.activate lichAfter.id 1)) me (.target (.player opp))) me .pay)
  triggerOnTop && gainedAbility && inGraveyard g opp "Grave Pinger SIS" && life g opp == 18

#guard
  -- Ruling 15128 & 15137: Cannot cast non-flash creature on opponent's turn; if never cast, Lich gains no abilities.
  let g := addToGraveyard (addPermanent sisMain havengulLich me me) testPingerSis me
  let g := everyColor g me
  let lich := namedPermanent g "Havengul Lich"
  let pingerGy := namedGraveyardCard g me "Grave Pinger SIS"
  -- Pass to opponent's main phase, activate Havengul Lich, verify casting non-flash creature is rejected (15128).
  let g := skipTo g .end 40
  let g := skipTo g .precombatMain 60
  let g := mustApply g opp .pass -- give me priority on opp's main phase
  let g := settle (mustApply (mustApply (mustApply g me (.activate lich.id 0)) me (.target (.card pingerGy.id))) me .pay)
  let cantCastOnOppTurn := isErrSis (g.apply me (.cast pingerGy.id))
  -- Without casting it, Lich has only its own 1 activated ability (15137).
  let noAbilityGained := (g.evalLayer6Fast (namedPermanent g "Havengul Lich")).activated.size == 1
  cantCastOnOppTurn && noAbilityGained

#guard
  -- Ruling 15127 (Yixlid Jailer + Avacyn's Pilgrim): With Yixlid Jailer in play, Avacyn's Pilgrim
  -- had NO abilities immediately before leaving the graveyard, so Havengul Lich gains NO mana ability
  -- both when Pilgrim remains a spell on the stack AND when Jailer is murdered & Pilgrim is countered
  -- before the delayed trigger resolves!
  let g0 := addToGraveyard (addPermanent (addPermanent sisMain havengulLich me me) testYixlidJailerSis opp opp) avacynsPilgrim opp
  let g0 := everyColor (addToHand (addToHand g0 testMurderSis opp) testCancelSis opp) me
  let g0 := everyColor g0 opp
  let lich := namedPermanent g0 "Havengul Lich"
  let pilgGy := namedGraveyardCard g0 opp "Avacyn's Pilgrim"
  let gCast := settle (mustApply (mustApply (mustApply g0 me (.activate lich.id 0)) me (.target (.card pilgGy.id))) me .pay)
  let gCast := mustApply (mustApply gCast me (.cast pilgGy.id)) me .pay
  -- Branch A: let delayed trigger and Avacyn's Pilgrim resolve normally while Jailer is on the battlefield.
  let gA := settle gCast
  let lichNoManaA := (gA.evalLayer6Fast (namedPermanent gA "Havengul Lich")).activated.size == 1 &&
    (gA.grantedManaAbilities (namedPermanent gA "Havengul Lich")).isEmpty &&
    onBattlefield gA "Avacyn's Pilgrim" &&
    (gA.evalLayer6Fast (namedPermanent gA "Avacyn's Pilgrim")).activated.size == 1
  -- Branch B: in response to the delayed trigger, remove Yixlid Jailer AND counter Avacyn's Pilgrim!
  -- Even though Jailer is gone and Pilgrim is countered, the graveyard-exit snapshot had 0 abilities.
  let pilgSpellId := gCast.stack[0]!.objectId
  let jailerId := (namedPermanent gCast "Yixlid Jailer SIS").id
  let gB := mustApply gCast me .pass
  let murderCard := handCardNamed gB opp "Murder SIS"
  let gB := mustApply (mustApply (mustApply gB opp (.cast murderCard.id)) opp (.target (.permanent jailerId))) opp .pay
  let cancelCard := handCardNamed gB opp "Cancel SIS"
  let gB := mustApply (mustApply (mustApply gB opp (.cast cancelCard.id)) opp (.target (.card pilgSpellId))) opp .pay
  let gB := settle gB
  let lichNoManaB := (gB.evalLayer6Fast (namedPermanent gB "Havengul Lich")).activated.size == 1 &&
    (gB.grantedManaAbilities (namedPermanent gB "Havengul Lich")).isEmpty &&
    !onBattlefield gB "Yixlid Jailer SIS" && inGraveyard gB opp "Avacyn's Pilgrim"
  lichNoManaA && lichNoManaB

#guard
  -- Ruling 15127 (positive contrast): Without Yixlid Jailer in play when Avacyn's Pilgrim leaves the
  -- graveyard, Havengul Lich DOES gain `{T}: Add {W}` even if Flash Jailer enters AND Pilgrim is
  -- countered before the delayed trigger resolves, and Lich can tap to produce `{W}`!
  let g := addToGraveyard (addPermanent sisMain havengulLich me me) avacynsPilgrim opp
  let g := everyColor (addToHand (addToHand g testFlashJailerSis opp) testCancelSis opp) me
  let g := everyColor g opp
  let lich := namedPermanent g "Havengul Lich"
  let pilgGy := namedGraveyardCard g opp "Avacyn's Pilgrim"
  let g := settle (mustApply (mustApply (mustApply g me (.activate lich.id 0)) me (.target (.card pilgGy.id))) me .pay)
  let g := mustApply (mustApply g me (.cast pilgGy.id)) me .pay
  let pilgSpellId := g.stack[0]!.objectId
  -- In response to the delayed trigger, opponent flashes in Jailer and counters Avacyn's Pilgrim!
  let g := mustApply g me .pass
  let flashJailer := handCardNamed g opp "Flash Jailer SIS"
  let g := mustApply (mustApply g opp (.cast flashJailer.id)) opp .pay
  let cancelCard := handCardNamed g opp "Cancel SIS"
  let g := mustApply (mustApply (mustApply g opp (.cast cancelCard.id)) opp (.target (.card pilgSpellId))) opp .pay
  let g := settle g
  let lichAfter := namedPermanent g "Havengul Lich"
  let whiteBefore := (g.player me).manaPool.white
  let gainedMana := (g.evalLayer6Fast lichAfter).activated.size == 2 &&
    (g.grantedManaAbilities lichAfter).contains (.colored .white)
  let g := mustApply g me (.activate lichAfter.id 1)
  let tappedForWhite := (g.player me).manaPool.white == whiteBefore + 1 &&
    (namedPermanent g "Havengul Lich").status.tapped
  gainedMana && tappedForWhite && onBattlefield g "Flash Jailer SIS" && inGraveyard g opp "Avacyn's Pilgrim"

#guard
  -- Ruling 15127 (graveyard-granted ability on a vanilla creature): Grizzly Bears has no printed
  -- activated abilities, but gains `{R}: Deal 2 damage` while in our graveyard via static enchantment.
  -- Casting Grizzly Bears via Havengul Lich retains that graveyard ability even if the enabler is
  -- destroyed and Grizzly Bears is countered before the delayed trigger resolves!
  let g := addToGraveyard (addPermanent (addPermanent sisMain havengulLich me me) testGyGrantPingerSis me me) grizzlyBears me
  let g := everyColor (addToHand (addToHand g testNaturalizeSis opp) testCancelSis opp) me
  let g := everyColor g opp
  let lich := namedPermanent g "Havengul Lich"
  let bearsGy := namedGraveyardCard g me "Grizzly Bears"
  let g := settle (mustApply (mustApply (mustApply g me (.activate lich.id 0)) me (.target (.card bearsGy.id))) me .pay)
  let g := mustApply (mustApply g me (.cast bearsGy.id)) me .pay
  let bearsSpellId := g.stack[0]!.objectId
  let enablerId := (namedPermanent g "Graveyard Pinger Enabler SIS").id
  -- Opponent destroys the graveyard enabler AND counters Grizzly Bears before delayed trigger resolves!
  let g := mustApply g me .pass
  let natCard := handCardNamed g opp "Naturalize SIS"
  let g := mustApply (mustApply (mustApply g opp (.cast natCard.id)) opp (.target (.permanent enablerId))) opp .pay
  let cancelCard := handCardNamed g opp "Cancel SIS"
  let g := mustApply (mustApply (mustApply g opp (.cast cancelCard.id)) opp (.target (.card bearsSpellId))) opp .pay
  let g := settle g
  let lichAfter := namedPermanent g "Havengul Lich"
  let gainedGyPing := (g.evalLayer6Fast lichAfter).activated.size == 2
  let g := settle (mustApply (mustApply (mustApply g me (.activate lichAfter.id 1)) me (.target (.player opp))) me .pay)
  gainedGyPing && !onBattlefield g "Graveyard Pinger Enabler SIS" && inGraveyard g me "Grizzly Bears" && life g opp == 18

/-! ### 18. Stromkirk Captain (15132) -/

#guard
  -- Ruling 15132: Vampire deals first-strike combat damage; Stromkirk Captain is then destroyed
  -- before regular combat damage -> Vampire loses first strike and does NOT deal combat damage again!
  let g := addPermanent (addPermanent sisMain stromkirkCaptain me me) testVampireSis me me
  let g := addToHand g testMurderSis opp
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let vampId := (namedPermanent g "Night Vampire SIS").id
  let g := mustApply g me (.declareAttackers #[vampId])
  let g := passBoth g
  let g := mustApply g opp (.declareBlockers #[])
  let g := passBoth g
  -- Now in first-strike combat damage step: Night Vampire SIS (3/3 with first strike) dealt 3 damage!
  let afterFirstStrike := life g opp == 17
  -- Opponent destroys Stromkirk Captain before regular combat damage step.
  let g := everyColor (mustApply g me .pass) opp
  let mur := handCardNamed g opp "Murder SIS"
  let g := mustApply (mustApply (mustApply g opp (.cast mur.id)) opp (tgt g "Stromkirk Captain")) opp .pay
  let g := settle g
  let g := settle (skipTo g .postcombatMain 80)
  -- Opp must STILL be at 17 life (Vampire did NOT deal damage a second time!).
  afterFirstStrike && !onBattlefield g "Stromkirk Captain" && life g opp == 17

/-! ### 19. Avacyn's Collar (15153) -/

#guard
  -- Ruling 15153: Equipped creature dying checks Human via battlefield LKI (true -> 1/1 Spirit token; false -> none).
  let g := addPermanent (addPermanent sisMain avacynsCollar me me) grizzlyBears me me
  let g := everyColor g me
  let collar := namedPermanent g "Avacyn's Collar"
  let g := settle (mustApply (mustApply (mustApply g me (.activate collar.id 0)) me (tgt g "Grizzly Bears")) me .pay)
  -- Turn Grizzly Bears into a Human on battlefield before destroying it (ruling 15153)!
  let g := settle (castFra g testTurnIntoHumanSis [tgt g "Grizzly Bears"])
  let g := settle (castFra g testMurderSis [tgt g "Grizzly Bears"])
  let spiritCreated := (g.battlefield.filter (fun o => o.printed.isToken && g.hasSubtype o .spirit)).size == 1
  -- Contrast: non-Human dying equipped with Avacyn's Collar creates NO Spirit token.
  let g2 := addPermanent (addPermanent sisMain avacynsCollar me me) grizzlyBears me me
  let g2 := everyColor g2 me
  let collar2 := namedPermanent g2 "Avacyn's Collar"
  let g2 := settle (mustApply (mustApply (mustApply g2 me (.activate collar2.id 0)) me (tgt g2 "Grizzly Bears")) me .pay)
  let g2 := settle (castFra g2 testMurderSis [tgt g2 "Grizzly Bears"])
  let noSpiritForNonHuman := (g2.battlefield.filter (fun o => o.printed.isToken && g2.hasSubtype o .spirit)).isEmpty
  spiritCreated && noSpiritForNonHuman

end Mtg.Engine.SisRulingTests.Part2
