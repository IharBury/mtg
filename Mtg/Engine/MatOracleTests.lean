import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachineTheAftermath
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# March of the Machine: The Aftermath (MAT) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *March of the Machine: The Aftermath*
(MAT) is recorded in `uniqueOracleRulings` (156 unique comments across 42 ruled
cards / 161 card-ruling pairs: 93 new MAT rulings `14366–14458` plus 63 shared
with earlier sets). Full MAT catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official MAT rulings across:
- **Spark Rupture** (`14366`, `14367`, `14392`, `14410`, `14438`, `14449`):
  Planeswalker-to-creature conversion (losing all abilities, non-planeswalker
  damage, dynamic P/T with loyalty counters, 0-loyalty SBA death, entering with
  starting loyalty as creature, and mid-combat entry removing an attacked
  planeswalker from combat).
- **Deification** (`14368`, `14380`, `14381`): Planeswalker type choice,
  hexproof (still attackable), non-preventing fatal-damage replacement preserving
  1 loyalty and full lifelink life gain, simultaneous lethal combat damage
  destroying the last creature, and fatal damage without a creature.
- **Ob Nixilis, Captive Kingpin** (`14408`, `14416`, `14417`, `14425`, `14443`,
  `14456`): Aggregating simultaneous combat damage (three 1/1s = 3 life does not
  trigger), triggering on exactly 1 life loss (combat, ping, life payment),
  playability after Ob Nixilis leaves, and unplayed cards remaining exiled.
- **Tyvar the Bellicose** (`14390`, `14402`, `14431`): Attacking Elves gain
  deathtouch, independent per-creature once-per-turn mana-ability trigger,
  fresh cap when a new/re-entered Tyvar enters, and resolving before a spell
  whose casting activated the mana ability.
- **Tazri, Stalwart Survivor** (`14436`, `14437`): Granted `{T}` mana ability
  requiring another activated ability (including non-battlefield cycling),
  creature-color mana restriction allowing only battlefield creature activated
  abilities (blocking cycling in hand), and `{W}{U}{B}{R}{G}, {T}` mill-5
  selection of non-mana activated-ability creatures.
- **Nahiri, Forged in Fury** (`14371`, `14406`, `14408`, `14412`, `14424`,
  `14427`, `14442`, `14455`): Affinity for Equipment, single trigger per
  equipped attacker regardless of Equipment count, optional free cast (`X = 0`)
  vs. paid mana cast (`X > 0`) for exiled Equipment, mandatory mana payment for
  non-Equipment, and playability after Nahiri leaves.
- **Nahiri's Resolve**: Static `+1/+0` and haste, end-step multi-exile of
  nontoken artifacts/creatures returning simultaneously at your next upkeep.
- **Tranquil Frillback** (`14441`): ETB pay `{G}` up to three times with
  reflexive modal trigger choosing up to that many modes.
- **Narset, Enlightened Exile** (`14391`, `14396`, `14413`, `14419`) &
  **Nashi, Moon's Legacy**: Stacked prowess, power-check target illegality on
  resolution, exile-copy-cast free vs. paid, and declining leaving copy ceased.
- **Rocco, Street Chef** (`14369`, `14370`, `14389`, `14426`, `14444`):
  Per-player exile ownership, persistence after Rocco leaves, and exile-play
  counter + Food trigger resolving before the cast spell.
- **Kiora, Sovereign of the Deep** (`14440`), **Calix, Guided by Fate**
  (`14376`, `14377`, `14423`), **Arni Metalbrow** (`14399`, `14428`, `14452`),
  **Feast of the Victorious Dead** (`14397`, `14430`, `14432`), **Undercity
  Upheaval** (`14393`, `14398`, `14451`), **Blot Out** (`14375`, `14378`,
  `14448`), **Cosmic Rebirth** (`14458`), **Ayara's Oathsworn** (`14387`,
  `14388`, `14404`), **Nissa, Resurgent Animist** (`14384`, `14414`),
  **Danitha, New Benalia's Light** (`14394`, `14407`), **Niv-Mizzet, Supreme**
  (`14395`, `14457`), **Jirina, Dauntless General** (`14439`), **Jolrael,
  Voice of Zhalfir** (`14411`, `14445`), **The Kenriths' Royal Funeral**
  (`14374`, `14435`), **Rebuild the City** (`14372`, `14383`), **Campus
  Renovation** (`14454`), **Death-Rattle Oni** (`14379`, `14434`), **Animist's
  Might** (`14433`), **Coppercoat Vanguard** (`14420`), **Gold-Forged
  Thopteryx** (`14421`), **Pia Nalaar, Consul of Revival** (`14418`),
  **Sigarda, Font of Blessings** (`14429`), **Tolarian Contempt** (`14382`),
  **Urborg Scavengers** (`14403`), and **Vesuvan Drifter** (`14373`, `14415`,
  `14446`).
-/

namespace Mtg.Engine.MatRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueMatOracleRulingCount == 156
#guard uniqueMatOracleRulings.all (fun r => (matRuling r.id).id == r.id)
#guard uniqueMatOracleRulings.all (fun r => r.sets.any (· == "mat"))
#guard (uniqueMatOracleRulings.filter (fun r => r.id ≥ 14366)).size == 93

/-! ### Complete verbatim check for all 93 new MAT rulings (14366–14458) -/

#guard (checkRulingComments #[
  (14366, "A planeswalker affected by Spark Rupture loses all abilities it has, not only lo"),
  (14367, "A planeswalker that becomes a creature due to Spark Rupture is no longer a plane"),
  (14368, "A planeswalker with hexproof may still be attacked."),
  (14369, "A player may play the card they exiled with Rocco even if Rocco leaves the battl"),
  (14370, "All cards not played remain exiled."),
  (14371, "An \"equipped creature you control\" is any creature you control with one or more "),
  (14372, "Any enters-the-battlefield abilities of the copied land will trigger when the to"),
  (14373, "Any non-copy effect that began to apply to Vesuvan Drifter before it became a co"),
  (14374, "Any of the exiled cards that somehow leave exile will no longer count toward the"),
  (14375, "Blot Out targets only the opponent, not any permanent. A permanent with hexproof"),
  (14376, "Calix may be the target of its own constellation ability. This includes when Cal"),
  (14377, "Calix's last ability doesn't target any permanent. You choose which nonlegendary"),
  (14378, "Consider all creatures and planeswalkers the target opponent controls as one gro"),
  (14379, "Count any creature that died during the turn, including token creatures, when ca"),
  (14380, "Deification's last ability doesn't prevent damage. All damage is still dealt to "),
  (14381, "Deification's last ability will apply to a planeswalker dealt combat damage in t"),
  (14382, "Each affected creature's owner chooses whether to put it on the top or bottom of"),
  (14383, "Each of the tokens copy exactly what was printed on the original land and nothin"),
  (14384, "Each time the landfall ability resolves in a turn after the second time, you'll "),
  (14385, "Every player gets to know whether a card is going to the top or bottom of any li"),
  (14386, "However, if a player ends up putting multiple cards on top of their library or o"),
  (14387, "If Ayara's Oathsworn has four or more +1/+1 counters on it as it deals combat da"),
  (14388, "If Ayara's Oathsworn isn't on the battlefield as its ability tries to resolve, y"),
  (14389, "If Rocco's last ability triggers because a spell was cast, that ability will res"),
  (14390, "If Tyvar leaves the battlefield and returns to the battlefield in the same turn,"),
  (14391, "If a creature has multiple instances of prowess, each triggers separately."),
  (14392, "If a planeswalker-turned-creature has all loyalty counters removed from it, Spar"),
  (14393, "If all of Undercity Upheaval's targets are illegal at the time the spell tries t"),
  (14394, "If an Aura or Equipment card is put into your graveyard during your main phase a"),
  (14395, "If an instant or sorcery card is put into your graveyard during your turn, you'l"),
  (14396, "If another effect causes Narset's power to be less than or equal to the mana val"),
  (14397, "If no creatures have died by the time your end step begins, the ability of Feast"),
  (14398, "If some of the creatures are illegal targets as Undercity Upheaval tries to reso"),
  (14399, "If the attacking creature or creature that entered the battlefield attacking isn"),
  (14400, "If the copied land is a token, the token that's created copies the original char"),
  (14401, "If the copied land is copying something else, then the token enters the battlefi"),
  (14402, "If the mana ability that caused the granted triggered ability to trigger was act"),
  (14403, "If the target of the first ability is an illegal target at the time the ability "),
  (14404, "If the triggered ability does trigger, that ability will check Ayara's Oathsworn"),
  (14405, "If you cast a spell from your graveyard using another permission, Danitha's effe"),
  (14406, "If you cast an Equipment spell this way, you may choose to pay its mana cost if "),
  (14407, "If you cast one Aura or Equipment spell from your graveyard and then have a new "),
  (14408, "If you don't play the card, it will remain exiled."),
  (14409, "If you reveal your entire library and don't reveal an Elf or Elemental card, you"),
  (14410, "In some unusual cases, Spark Rupture may enter the battlefield during a combat i"),
  (14411, "Jolrael's last ability applies to any land creature you control that deals comba"),
  (14412, "Nahiri's last ability will trigger once for each equipped creature you control t"),
  (14413, "Narset's first ability gives it prowess while it's on the battlefield."),
  (14414, "Nissa's landfall ability isn't a mana ability, even though it causes you to add "),
  (14415, "Notably, while Vesuvan Drifter is a copy of another card, it doesn't have its ow"),
  (14416, "Ob Nixilis's last ability looks at all combat damage dealt to an opponent in tot"),
  (14417, "Ob Nixilis's last ability will trigger if an opponent is dealt exactly 1 damage,"),
  (14418, "Once a Thopter that came under your control this turn has legally attacked, caus"),
  (14419, "Once a prowess ability triggers, causing the creature to lose prowess by removin"),
  (14420, "Once a ward ability has triggered, causing that Human to lose ward by removing C"),
  (14421, "Once a ward ability has triggered, causing that legendary permanent to lose ward"),
  (14422, "Once you begin to cast the spell, losing control of Danitha won't affect the spe"),
  (14423, "Once you choose to create a token using the last ability, that ability won't tri"),
  (14424, "One reason you might want to pay its mana cost is if there's an {X} in its mana "),
  (14425, "Playing the card exiled with Ob Nixilis follows the normal rules for playing tha"),
  (14426, "Playing the card you exiled with Rocco follows the normal rules for playing that"),
  (14427, "Playing the exiled card follows the normal rules for playing that card. Unless y"),
  (14428, "Putting a creature onto the battlefield attacking as the ability resolves will c"),
  (14429, "Sigarda lets you look at the top card of your library whenever you want (with on"),
  (14430, "The ability doesn't target any creatures. You choose how the counters are distri"),
  (14431, "The ability that Tyvar grants to each creature you control functions independent"),
  (14432, "The ability will count any creature that died, including token creatures. For no"),
  (14433, "The cost-reduction ability of Animist's Might doesn't change its mana cost or ma"),
  (14434, "The cost-reduction ability of Death-Rattle Oni doesn't change its mana cost or m"),
  (14435, "The last ability doesn't change the mana cost or mana value of any legendary spe"),
  (14436, "The mana produced by the ability granted by Tazri's first ability may be spent o"),
  (14437, "The other activated ability the creature must have can be any activated ability,"),
  (14438, "The resulting creature's power and toughness will change if the number of loyalt"),
  (14439, "The set of creatures affected by Jirina's last ability is determined as the abil"),
  (14440, "The spell you cast without paying its mana cost is cast during the resolution of"),
  (14441, "Tranquil Frillback's triggered ability goes on the stack with no targets and no "),
  (14442, "Unless an effect allows you to play additional lands that turn, you can play a l"),
  (14443, "Unless an effect allows you to play additional lands that turn, you can play a l"),
  (14444, "Unless an effect allows you to play additional lands that turn, you can play a l"),
  (14445, "Use the number of cards in your hand as Jolrael's first ability resolves to dete"),
  (14446, "Vesuvan Drifter copies exactly what was printed on the original creature card an"),
  (14447, "Vesuvan Drifter lets you look at the top card of your library whenever you want "),
  (14448, "Which creature or planeswalker will be exiled is determined as Blot Out resolves"),
  (14449, "While Spark Rupture is on the battlefield, planeswalkers will enter the battlefi"),
  (14450, "You can't do anything between putting the artifact card you found in your hand a"),
  (14451, "You choose how many targets Undercity Upheaval has and how the counters will be "),
  (14452, "You decide whether to pay {1}{R} as the triggered ability resolves."),
  (14453, "You discard a card at random even if you didn't find an artifact card in your li"),
  (14454, "You don't have to choose a target artifact or enchantment card to cast Campus Re"),
  (14455, "You may play the card exiled with Nahiri's ability even if Nahiri or the equippe"),
  (14456, "You may play the card exiled with Ob Nixilis even if Ob Nixilis leaves the battl"),
  (14457, "You must still follow any timing restrictions and permissions, including those b"),
  (14458, "You put the card into your hand if you didn't put it onto the battlefield becaus")
]).isNone

end Mtg.Engine.MatRulingTests.Part1

namespace Mtg.Engine.MatRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def matMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def matMain3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErrMat {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def skipUntilPendingMat (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingMat fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingMat (applyIdle g) pred n

private def skipToNextTurnMainMat (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMainMat fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def readyBfMat (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def addPwMat (g : Game) (c : CardDef) (p : PlayerId) (loyalty : Nat) : Game :=
  insertObject g c p .battlefield (some p)
    { summoningSick := false, counters := #[(.loyalty, loyalty)] }

private def setCountersMat (g : Game) (id : ObjectId) (k : CounterKind) (n : Nat) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.id == id then
      let ctrs := o.status.counters.filter (·.1 != k)
      { o with status := { o.status with counters := if n == 0 then ctrs else ctrs.push (k, n) } }
    else o }

private def testJaceMat : CardDef :=
  fromOracle [
    "Jace, Seer MAT",
    "{2}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "Flying",
    "+1: Draw a card."
  ]

private def testChandraMat : CardDef :=
  fromOracle [
    "Chandra, Spark MAT",
    "{2}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 3",
    "+1: This planeswalker deals 1 damage to each opponent."
  ]

private def testLifelinkAttackerMat : CardDef :=
  fromOracle [
    "Vampire Knight MAT",
    "{1}{W}{B}",
    "Creature — Vampire Knight",
    "3/3",
    "Lifelink"
  ]

private def testOneOneMat : CardDef :=
  fromOracle [
    "Squire MAT",
    "{W}",
    "Creature — Human",
    "1/1"
  ]

private def testTwoManaElfMat : CardDef :=
  fromOracle [
    "Archdruid MAT",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {G}{G}."
  ]

private def testCyclingCreatureMat : CardDef :=
  fromOracle [
    "Cycling Drake MAT",
    "{2}{U}",
    "Creature — Drake",
    "2/2",
    "Cycling {2}"
  ]

private def testActivatedCreatureMat : CardDef :=
  fromOracle [
    "Pump Knight MAT",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "{1}: This creature gets +1/+1 until end of turn."
  ]

private def testEquipMat : CardDef :=
  fromOracle [
    "Short Sword MAT",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testEquipXMat : CardDef :=
  fromOracle [
    "X Blade MAT",
    "{X}{1}",
    "Artifact — Equipment",
    "This artifact enters with X charge counters on it.",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testFlashSparkMat : CardDef :=
  fromOracle [
    "Flash Rupture MAT",
    "{2}{W}",
    "Enchantment",
    "Flash",
    "Each planeswalker with one or more loyalty counters on it loses all abilities and is a creature with power and toughness each equal to the number of loyalty counters on it."
  ]

private def testShrinkMat : CardDef :=
  fromOracle [
    "Shrink Ray MAT",
    "{U}",
    "Instant",
    "Target creature gets -2/-0 until end of turn."
  ]

private def testKrakenMat : CardDef :=
  fromOracle [
    "Deep Kraken MAT",
    "{3}{U}",
    "Creature — Kraken",
    "4/4"
  ]

private def testDivinationMat : CardDef :=
  fromOracle [
    "Study MAT",
    "{1}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testPingSpellMat : CardDef :=
  fromOracle [
    "Needle MAT",
    "{R}",
    "Instant",
    "Needle MAT deals 1 damage to any target."
  ]

private def testPayOneLifeMat : CardDef :=
  fromOracle [
    "Blood Tithe MAT",
    "{B}",
    "Artifact",
    "Pay 1 life: Draw a card."
  ]

private def testBounceMat : CardDef :=
  fromOracle [
    "Unsummon MAT",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def testAuraMat : CardDef :=
  fromOracle [
    "Holy Strength MAT",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+2."
  ]

private def testTwoColorSorceryMat : CardDef :=
  fromOracle [
    "Guild Study MAT",
    "{U}{R}",
    "Sorcery",
    "Draw a card."
  ]

private def testLandCreatureMat : CardDef :=
  fromOracle [
    "Dryad Grove MAT",
    "Land Creature — Forest Dryad",
    "1/1"
  ]

private def testTappedLandMat : CardDef :=
  fromOracle [
    "Guildgate MAT",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {G}."
  ]

private def testHexproofPwMat : CardDef :=
  fromOracle [
    "Shrouded Walker MAT",
    "{4}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "Hexproof",
    "+1: Draw a card."
  ]

private def testExileGyCardMat : CardDef :=
  fromOracle [
    "Grave Purge MAT",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

/-! ### 1. Spark Rupture (rulings 14366, 14367, 14392, 14410, 14438, 14449) -/

#guard
  -- Planeswalker loses all abilities, becomes a non-planeswalker creature with P/T = loyalty,
  -- damage marks damage instead of removing loyalty, dynamic P/T updates, 0 loyalty triggers SBA death,
  -- and entering planeswalker enters with starting loyalty as a creature (14366, 14367, 14392, 14438, 14449).
  let g0 := addPwMat matMain testJaceMat ⟨0⟩ 3
  let g0 := withWhiteMana (addToHand (addToHand (addToHand g0 sparkRupture ⟨0⟩) shock ⟨0⟩) testChandraMat ⟨0⟩) ⟨0⟩ 4
  let g0 := withRedMana g0 ⟨0⟩ 6
  let sr := handCardNamed g0 ⟨0⟩ "Spark Rupture"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sr.id)) ⟨0⟩ .pay) 25
  let jace1 := namedPermanent g1 "Jace, Seer MAT"
  let drewCard := (g1.player ⟨0⟩).hand.size == 3 -- shock + chandra + 1 drawn
  let jaceIsCrea := g1.isCreature jace1 && !g1.isPlaneswalker jace1 &&
    g1.power jace1 == 3 && g1.toughness jace1 == 3 &&
    !g1.hasSimpleKeyword jace1 .flying && (g1.activatedAbilitiesOf jace1).isEmpty
  -- Shock deals 2 damage to Jace-the-creature: marks 2 damage, does NOT remove loyalty (14367)!
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent jace1.id))) ⟨0⟩ .pay) 25
  let jace2 := namedPermanent g2 "Jace, Seer MAT"
  let noLoyaltyLost := jace2.status.counterCount .loyalty == 3 && jace2.status.damage == 2
  -- Adding a loyalty counter dynamically updates P/T to 4/4 (14438)
  let g3 := setCountersMat g2 jace2.id .loyalty 4
  let jace3 := namedPermanent g3 "Jace, Seer MAT"
  let ptUpdated := g3.power jace3 == 4 && g3.toughness jace3 == 4
  -- Casting Chandra while Spark Rupture is on bf: enters with 3 loyalty as a 3/3 creature (14449)
  let ch := handCardNamed g3 ⟨0⟩ "Chandra, Spark MAT"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast ch.id)) ⟨0⟩ .pay) 25
  let chBf := namedPermanent g4 "Chandra, Spark MAT"
  let chandraEnteredAsCrea := chBf.status.counterCount .loyalty == 3 && g4.isCreature chBf &&
    !g4.isPlaneswalker chBf && g4.power chBf == 3 && g4.toughness chBf == 3
  -- Removing all loyalty counters from Jace ends Spark Rupture's effect and SBA kills it (14392)
  let g5 := Idle.settle ((setCountersMat g4 jace3.id .loyalty 0).receivePriority ⟨0⟩) 20
  let jaceDied := !onBattlefield g5 "Jace, Seer MAT"
  drewCard && jaceIsCrea && noLoyaltyLost && ptUpdated && chandraEnteredAsCrea && jaceDied

#guard
  -- Mid-combat Spark Rupture removes an attacked planeswalker from combat (14410):
  -- unblocked attacker deals no combat damage; resulting creature may block!
  let g0 := readyBfMat (addPermanent (addPwMat matMain testJaceMat ⟨1⟩ 3) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 testFlashSparkMat ⟨1⟩
  let g1 := skipToPending g0 .declareAttackers 20
  let bear := namedPermanent g1 "Grizzly Bears"
  let jace := namedPermanent g1 "Jace, Seer MAT"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bear.id] (planeswalkers := #[some jace.id]))
  let g3 := withWhiteMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 4
  let fr := handCardNamed g3 ⟨1⟩ "Flash Rupture MAT"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨1⟩ (.cast fr.id)) ⟨1⟩ .pay) 25
  -- Branch A: Jace-creature does NOT block -> unblocked bear deals NO damage to Jace or P1!
  let gUnblk := skipTo g4 .postcombatMain 30
  let jaceUnblk := namedPermanent gUnblk "Jace, Seer MAT"
  let unblockedNoDmg := jaceUnblk.status.counterCount .loyalty == 3 && jaceUnblk.status.damage == 0 &&
    (gUnblk.player ⟨1⟩).life == (g0.player ⟨1⟩).life
  -- Branch B: Jace-creature (3/3) blocks attacking 2/2 Bear -> Bear dies, Jace takes 2 damage (keeps 3 loyalty)!
  let gBlkStep := skipToPending g4 .declareBlockers 20
  let gBlk := mustApply gBlkStep ⟨1⟩ (.declareBlockers #[(jace.id, bear.id)])
  let gPostBlk := skipTo gBlk .postcombatMain 30
  let jacePostBlk := namedPermanent gPostBlk "Jace, Seer MAT"
  let blockWorked := !onBattlefield gPostBlk "Grizzly Bears" &&
    jacePostBlk.status.counterCount .loyalty == 3 && jacePostBlk.status.damage == 2
  unblockedNoDmg && blockWorked

/-! ### 2. Deification (rulings 14368, 14380, 14381) -/

#guard
  -- Deification chooses planeswalker type "Jace": Jace gains hexproof (Chandra does not),
  -- Jace can still be attacked (14368), 3/3 lifelink attacking Jace (2 loyalty) deals all 3 damage
  -- (attacker gains 3 life, 1 loyalty counter removed leaving 1, 14380), and applies even when
  -- controller's last creature dies in the same combat damage step (14381).
  let g0 := readyBfMat (addPermanent (addPwMat (addPwMat matMain testJaceMat ⟨1⟩ 2) testChandraMat ⟨1⟩ 3) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := readyBfMat (addPermanent (addPermanent g0 testLifelinkAttackerMat ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 deification ⟨1⟩
  let g0 := addToHand g0 lightningBolt ⟨0⟩
  -- Give P1 priority to cast Deification on P1's turn
  let gP1 := withWhiteMana (skipToNextTurnMainMat g0 ⟨1⟩) ⟨1⟩ 3
  let deif := handCardNamed gP1 ⟨1⟩ "Deification"
  let gPrompt := passBoth (mustApply (mustApply gP1 ⟨1⟩ (.cast deif.id)) ⟨1⟩ .pay)
  let gChosen := Idle.settle (mustApply gPrompt ⟨1⟩ (.chooseName "Jace")) 20
  let jace := namedPermanent gChosen "Jace, Seer MAT"
  let chandra := namedPermanent gChosen "Chandra, Spark MAT"
  let hexproofOk := gChosen.hasHexproof jace && !gChosen.hasHexproof chandra
  -- Opponent P0 cannot target Jace with Lightning Bolt, CAN target Chandra
  let gP0 := withRedMana (skipToNextTurnMainMat gChosen ⟨0⟩) ⟨0⟩ 3
  let bolt := handCardNamed gP0 ⟨0⟩ "Lightning Bolt"
  let cantTargetJace := isErrMat (gP0.apply ⟨0⟩ (.cast bolt.id) >>= fun s => s.apply ⟨0⟩ (.target (.permanent jace.id)))
  -- Combat: P0's 3/3 lifelink attacks hexproof Jace (14368), P0's 3/3 Hill Giant attacks P1;
  -- P1's ONLY creature (2/2 Bear) blocks Hill Giant -> Bear dies in same combat damage step as Jace takes 3!
  let gAtkStep := skipToPending gP0 .declareAttackers 20
  let vamp := namedPermanent gAtkStep "Vampire Knight MAT"
  let giant := namedPermanent gAtkStep "Hill Giant"
  let bear := namedPermanent gAtkStep "Grizzly Bears"
  let lifeBefore := (gAtkStep.player ⟨0⟩).life
  let gAtkd := mustApply gAtkStep ⟨0⟩ (.declareAttackers #[vamp.id, giant.id] (planeswalkers := #[some jace.id, none]))
  let gBlkStep := skipToPending gAtkd .declareBlockers 20
  let gBlkd := mustApply gBlkStep ⟨1⟩ (.declareBlockers #[(bear.id, giant.id)])
  let gPost := skipTo gBlkd .postcombatMain 30
  let jaceSurvived := onBattlefield gPost "Jace, Seer MAT" && (namedPermanent gPost "Jace, Seer MAT").status.counterCount .loyalty == 1
  let bearDied := !onBattlefield gPost "Grizzly Bears"
  let lifelinkFull := (gPost.player ⟨0⟩).life == lifeBefore + 3
  -- Now P1 controls NO creatures: attack Jace next turn when P1 has no creatures -> Jace dies!
  let gNoCrea := skipToNextTurnMainMat (skipToNextTurnMainMat gPost ⟨1⟩) ⟨0⟩
  let gAtk2 := skipToPending gNoCrea .declareAttackers 20
  let vamp2 := namedPermanent gAtk2 "Vampire Knight MAT"
  let jace2 := namedPermanent gAtk2 "Jace, Seer MAT"
  let gPost2 := skipTo (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[vamp2.id] (planeswalkers := #[some jace2.id]))) .postcombatMain 30
  let jaceDiedWithoutCrea := !onBattlefield gPost2 "Jace, Seer MAT"
  hexproofOk && cantTargetJace && jaceSurvived && bearDied && lifelinkFull && jaceDiedWithoutCrea

/-! ### 3. Ob Nixilis, Captive Kingpin (rulings 14408, 14416, 14417, 14425, 14443, 14456) -/

#guard
  -- Three 1/1s dealing 3 total combat damage to opponent do NOT trigger Ob Nixilis (14416).
  let g0 := readyBfMat (addPermanent (addPermanent (addPermanent (addPermanent matMain obNixilisCaptiveKingpin ⟨0⟩ ⟨0⟩)
    testOneOneMat ⟨0⟩ ⟨0⟩) testOneOneMat ⟨0⟩ ⟨0⟩) testOneOneMat ⟨0⟩ ⟨0⟩)
  let g1 := skipToPending g0 .declareAttackers 20
  let squires := g1.battlefield.filter (fun o => o.name == "Squire MAT") |>.map (·.id)
  let g2 := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers squires)) .postcombatMain 30
  let ob := namedPermanent g2 "Ob Nixilis, Captive Kingpin"
  (g2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 3 && ob.status.counterCount .plusOnePlusOne == 0 && (g2.zoneObjects .exile).isEmpty

#guard
  -- Exactly 1 damage (14417) triggers Ob Nixilis (+1/+1 counter + exile top card playable until next end step
  -- even if Ob Nixilis leaves, 14456); paying 1 life also triggers (14417).
  let g0 := addToLibraryTop (addPermanent (addPermanent matMain obNixilisCaptiveKingpin ⟨0⟩ ⟨0⟩) testPayOneLifeMat ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩
  let g0 := withRedMana (withBlueMana (withGreenMana (addToHand (addToHand g0 testPingSpellMat ⟨0⟩) testBounceMat ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) ⟨0⟩ 2
  let ping := handCardNamed g0 ⟨0⟩ "Needle MAT"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ping.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let ob1 := namedPermanent g1 "Ob Nixilis, Captive Kingpin"
  let trigOn1Dmg := ob1.status.counterCount .plusOnePlusOne == 1 && (g1.zoneObjects .exile).any (·.name == "Grizzly Bears")
  -- Bounce Ob Nixilis, then STILL cast exiled Grizzly Bears (14456)!
  let uns := handCardNamed g1 ⟨0⟩ "Unsummon MAT"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast uns.id)) ⟨0⟩ (.target (.permanent ob1.id))) ⟨0⟩ .pay) 25
  let exiledBear := ((g2.zoneObjects .exile).find? (·.name == "Grizzly Bears")).get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exiledBear.id)) ⟨0⟩ .pay) 25
  trigOn1Dmg && !onBattlefield g2 "Ob Nixilis, Captive Kingpin" && onBattlefield g3 "Grizzly Bears"

#guard
  -- 3-player game: opponent pays 1 life -> triggers Ob Nixilis once (14417).
  let g0 := addToLibraryTop (addPermanent (addPermanent matMain3p obNixilisCaptiveKingpin ⟨0⟩ ⟨0⟩) testPayOneLifeMat ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let tithe := namedPermanent g1 "Blood Tithe MAT"
  let g2 := Idle.settle (mustApply g1 ⟨1⟩ (.activate tithe.id 0)) 25
  let ob := namedPermanent g2 "Ob Nixilis, Captive Kingpin"
  ob.status.counterCount .plusOnePlusOne == 1 && (g2.zoneObjects .exile).any (·.name == "Grizzly Bears")

/-! ### 4. Tyvar the Bellicose (rulings 14390, 14402, 14431) -/

#guard
  -- Attacking with Elves grants deathtouch; independent per-creature once-per-turn mana trigger
  -- puts counters equal to mana produced (14431); re-entered Tyvar grants fresh cap (14390).
  let g0 := readyBfMat (addPermanent (addPermanent (addPermanent matMain tyvarTheBellicose ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) testTwoManaElfMat ⟨0⟩ ⟨0⟩)
  let elf1 := namedPermanent g0 "Llanowar Elves"
  let elf2 := namedPermanent g0 "Archdruid MAT"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.tapForMana elf1.id (.colored .green))) 20
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activateManaAbility elf2.id 0 #[.colored .green, .colored .green])) 20
  let elf1After := namedPermanent g2 "Llanowar Elves"
  let elf2After := namedPermanent g2 "Archdruid MAT"
  let countsOk := elf1After.status.counterCount .plusOnePlusOne == 1 && elf2After.status.counterCount .plusOnePlusOne == 2
  -- Untap Llanowar Elves and tap again same turn -> does NOT trigger a 2nd time!
  let gUntap := { g2 with objects := g2.objects.map fun o =>
    if o.id == elf1.id then { o with status := { o.status with tapped := false } } else o }
  let g3 := Idle.settle (mustApply gUntap ⟨0⟩ (.tapForMana elf1.id (.colored .green))) 20
  let cappedOk := (namedPermanent g3 "Llanowar Elves").status.counterCount .plusOnePlusOne == 1
  -- Bounce Tyvar and cast a new Tyvar in same turn -> untap Llanowar Elves -> triggers AGAIN (14390)!
  let g3b := withBlueMana (withBlackMana (withGreenMana (addToHand g3 testBounceMat ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 2) ⟨0⟩ 2
  let uns := handCardNamed g3b ⟨0⟩ "Unsummon MAT"
  let tyv := namedPermanent g3b "Tyvar the Bellicose"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3b ⟨0⟩ (.cast uns.id)) ⟨0⟩ (.target (.permanent tyv.id))) ⟨0⟩ .pay) 25
  let tyvHand := handCardNamed g4 ⟨0⟩ "Tyvar the Bellicose"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast tyvHand.id)) ⟨0⟩ .pay) 25
  let g5u := { g5 with objects := g5.objects.map fun o =>
    if o.id == elf1.id then { o with status := { o.status with tapped := false } } else o }
  let g6 := Idle.settle (mustApply g5u ⟨0⟩ (.tapForMana elf1.id (.colored .green))) 20
  let freshTyvarWorked := (namedPermanent g6 "Llanowar Elves").status.counterCount .plusOnePlusOne == 2
  -- Untap both Elves and attack -> grants deathtouch until end of turn
  let g6u := { g6 with objects := g6.objects.map fun o =>
    if o.id == elf1.id || o.id == elf2.id then { o with status := { o.status with tapped := false } } else o }
  let gAtk := skipToPending (readyBfMat g6u) .declareAttackers 20
  let gAtkd := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[elf1.id, elf2.id])) 20
  let deathtouchOk := gAtkd.hasSimpleKeyword (namedPermanent gAtkd "Llanowar Elves") .deathtouch &&
    gAtkd.hasSimpleKeyword (namedPermanent gAtkd "Archdruid MAT") .deathtouch
  -- Ruling 14402: activating mana ability while casting a spell -> Tyvar trigger goes on stack above spell and resolves BEFORE it!
  let gCast0 := withGreenMana (addToHand (readyBfMat (addPermanent (addPermanent matMain tyvarTheBellicose ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩)) grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let bearH := handCardNamed gCast0 ⟨0⟩ "Grizzly Bears"
  let elfC := namedPermanent gCast0 "Llanowar Elves"
  let gCast1 := mustApply (mustApply (mustApply gCast0 ⟨0⟩ (.cast bearH.id)) ⟨0⟩ (.tapForMana elfC.id (.colored .green))) ⟨0⟩ .pay
  let stackTwo := gCast1.stack.size == 2
  let gCastMid := passBoth gCast1
  let triggerResolvedBeforeSpell := (namedPermanent gCastMid "Llanowar Elves").status.counterCount .plusOnePlusOne == 1 &&
    !onBattlefield gCastMid "Grizzly Bears" && gCastMid.stack.size == 1
  let gCastDone := Idle.settle gCastMid 20
  countsOk && cappedOk && freshTyvarWorked && deathtouchOk && stackTwo && triggerResolvedBeforeSpell && onBattlefield gCastDone "Grizzly Bears"

/-! ### 5. Tazri, Stalwart Survivor (rulings 14436, 14437) -/

#guard
  -- Vanilla creature cannot tap for Tazri mana; cycling creature CAN tap for Tazri mana (14437);
  -- Tazri mana CAN activate battlefield creature ability and CANNOT pay for cycling in hand (14436);
  -- Tazri's {W}{U}{B}{R}{G},{T} mills 5 and puts creatures with non-mana activated abilities into hand.
  let g0 := readyBfMat (addPermanent (addPermanent (addPermanent (addPermanent matMain tazriStalwartSurvivor ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testCyclingCreatureMat ⟨0⟩ ⟨0⟩) testActivatedCreatureMat ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 testCyclingCreatureMat ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let drake := namedPermanent g0 "Cycling Drake MAT"
  let knight := namedPermanent g0 "Pump Knight MAT"
  -- Vanilla Bear has no other activated ability -> cannot tap for Tazri's granted ability
  let bearBlocked := isErrMat (g0.apply ⟨0⟩ (.tapForMana bear.id (.colored .green)))
  -- Cycling Drake (blue) has cycling (non-battlefield activated ability) -> CAN tap for {U} (14437);
  -- naming {W} (not among its colors) adds 0 mana per CR 106.7!
  let drakeWrongColor := ((mustApply g0 ⟨0⟩ (.tapForMana drake.id (.colored .white))).player ⟨0⟩).manaPool.total == 0
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana drake.id (.colored .blue))
  -- That {U} CANNOT pay for cycling a creature card in hand (add 1 generic to make 2 total;
  -- attempting to pay reverses the illegal cycling activation per CR 729.1 & ruling 14436!)
  let g1c := g1.addMana ⟨0⟩ .colorless 1
  let handDrake := handCardNamed g1c ⟨0⟩ "Cycling Drake MAT"
  let gCycRev := mustApply (mustApply g1c ⟨0⟩ (.activate handDrake.id 0)) ⟨0⟩ .pay
  let cantCycleWithTazriMana := (gCycRev.handObjects ⟨0⟩).any (·.id == handDrake.id) &&
    gCycRev.stack.isEmpty && (gCycRev.player ⟨0⟩).manaPool.total == 2
  -- That {U} CAN pay for Pump Knight's {1} battlefield creature activated ability (14436)!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate knight.id 0)) ⟨0⟩ .pay) 20
  let knightPumped := g2.power (namedPermanent g2 "Pump Knight MAT") == 3
  -- Mill 5 with Tazri: put 5 specific cards on top of library
  let gM := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g2
    grizzlyBears ⟨0⟩) llanowarElves ⟨0⟩) lightningBolt ⟨0⟩) testActivatedCreatureMat ⟨0⟩) testCyclingCreatureMat ⟨0⟩
  let gM := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana gM ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let taz := namedPermanent gM "Tazri, Stalwart Survivor"
  let handBefore := (gM.player ⟨0⟩).hand.size
  let gM1 := Idle.settle (mustApply (mustApply gM ⟨0⟩ (.activate taz.id 0)) ⟨0⟩ .pay) 25
  -- Only Pump Knight MAT and Cycling Drake MAT go to hand (not vanilla Bear, not pure mana-ability Llanowar Elves, not Bolt)!
  let millSelectionOk := (gM1.player ⟨0⟩).hand.size == handBefore + 2 &&
    (gM1.handObjects ⟨0⟩).any (·.name == "Pump Knight MAT") &&
    !(gM1.handObjects ⟨0⟩).any (·.name == "Llanowar Elves") &&
    !(gM1.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  bearBlocked && drakeWrongColor && cantCycleWithTazriMana && knightPumped && millSelectionOk

/-! ### 6. Nahiri, Forged in Fury (rulings 14371, 14406, 14412, 14424, 14427, 14455) -/

#guard
  -- Affinity for Equipment; equipped attacker with 2 Equipment triggers ONCE (14412);
  -- exiled {X}{1} Equipment can be cast FREE (X=0) OR PAID (X=2, 14406, 14424) even after Nahiri leaves (14455).
  let g0 := readyBfMat (addPermanent (addPermanent matMain grizzlyBears ⟨0⟩ ⟨0⟩) nahiriForgedInFury ⟨0⟩ ⟨0⟩)
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura (addAttachedAura g0 testEquipMat bear0 ⟨0⟩ ⟨0⟩) testEquipMat bear0 ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 testEquipXMat ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 20
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.declareAttackers #[bear.id])) 25
  -- Exiled exactly 1 card despite 2 Equipment attached (14412)
  let exiledOne := (g2.zoneObjects .exile).size == 1 && (g2.zoneObjects .exile).any (·.name == "X Blade MAT")
  let gMain2 := withWhiteMana (withBlueMana (addToHand (skipTo g2 .postcombatMain 30) testBounceMat ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 5
  -- Bounce Nahiri first -> exiled Equipment STILL castable (14455)!
  let nah := namedPermanent gMain2 "Nahiri, Forged in Fury"
  let uns := handCardNamed gMain2 ⟨0⟩ "Unsummon MAT"
  let gNoNah := Idle.settle (mustApply (mustApply (mustApply gMain2 ⟨0⟩ (.cast uns.id)) ⟨0⟩ (.target (.permanent nah.id))) ⟨0⟩ .pay) 25
  let xBlade := ((gNoNah.zoneObjects .exile).find? (·.name == "X Blade MAT")).get!
  -- Branch A: Choose FREE cast even with 0 mana in pool -> X forced to 0 (0 charge counters)!
  let gNoMana := { gNoNah with players := gNoNah.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with manaPool := ManaPool.empty } else pl }
  let gFreeStart := mustApply gNoMana ⟨0⟩ (.cast xBlade.id)
  let gFree := Idle.settle (mustApply gFreeStart ⟨0⟩ (.announceAlternativeCast true)) 25
  let freeOk := onBattlefield gFree "X Blade MAT" && (namedPermanent gFree "X Blade MAT").status.counters.isEmpty
  -- Branch B: Choose NORMAL paid cast -> announce X = 2, pay {3} -> enters with 2 charge counters (14406, 14424)!
  let gPaidStart := mustApply gNoNah ⟨0⟩ (.cast xBlade.id)
  let gPaid1 := mustApply gPaidStart ⟨0⟩ (.announceAlternativeCast false)
  let gPaid := Idle.settle (mustApply (mustApply gPaid1 ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 25
  let paidOk := onBattlefield gPaid "X Blade MAT" &&
    (namedPermanent gPaid "X Blade MAT").status.counterCount .charge == 2
  -- Ruling 14427: non-Equipment exiled with Nahiri does NOT get optional free cast (must pay mana cost)
  let gNEBase := readyBfMat (addPermanent (addPermanent matMain grizzlyBears ⟨0⟩ ⟨0⟩) nahiriForgedInFury ⟨0⟩ ⟨0⟩)
  let bearNE0 := namedPermanent gNEBase "Grizzly Bears"
  let gNonEq0 := addToLibraryTop (addAttachedAura gNEBase testEquipMat bearNE0 ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let gNonEq1 := skipToPending gNonEq0 .declareAttackers 20
  let bearNE := namedPermanent gNonEq1 "Grizzly Bears"
  let gNonEq2 := skipTo (Idle.settle (mustApply gNonEq1 ⟨0⟩ (.declareAttackers #[bearNE.id])) 25) .postcombatMain 30
  let exBear := ((gNonEq2.zoneObjects .exile).find? (·.name == "Grizzly Bears")).get!
  let nonEqMustPay := match gNonEq2.apply ⟨0⟩ (.cast exBear.id) with
    | .ok s => match s.pending with | .activateManaAbilities _ => true | _ => false
    | .error _ => true
  -- Ruling 14442: exiled land still follows normal 1-land-per-turn limit
  let gLand0 := addToHand (addToLibraryTop (addAttachedAura gNEBase testEquipMat bearNE0 ⟨0⟩ ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let mtn := handCardNamed gLand0 ⟨0⟩ "Mountain"
  let gLand1 := mustApply gLand0 ⟨0⟩ (.playLand mtn.id)
  let gLandAtk := skipToPending gLand1 .declareAttackers 20
  let bearL := namedPermanent gLandAtk "Grizzly Bears"
  let gLand2 := skipTo (Idle.settle (mustApply gLandAtk ⟨0⟩ (.declareAttackers #[bearL.id])) 25) .postcombatMain 30
  let exForest := ((gLand2.zoneObjects .exile).find? (·.name == "Forest")).get!
  let exiledLandBlocked := isErrMat (gLand2.apply ⟨0⟩ (.playLand exForest.id))
  exiledOne && freeOk && paidOk && nonEqMustPay && exiledLandBlocked

/-! ### 7. Nahiri's Resolve -/

#guard
  -- Creatures get +1/+0 and haste; end step exiles multiple nontoken artifacts/creatures
  -- and returns ALL of them simultaneously at beginning of your next upkeep.
  let g0 := addPermanent (addPermanent (addPermanent matMain nahirisResolve ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testEquipMat ⟨0⟩ ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let buffOk := g0.power bear0 == 3 && g0.toughness bear0 == 2 && g0.hasSimpleKeyword bear0 .haste
  let eq0 := namedPermanent g0 "Short Sword MAT"
  let gEnd := skipUntilPendingMat g0 (fun | .resolutionChoice .. => true | _ => false) 30
  let gEx := Idle.settle (mustApply gEnd ⟨0⟩ (.choosePermanents #[bear0.id, eq0.id])) 25
  let bothExiled := !onBattlefield gEx "Grizzly Bears" && !onBattlefield gEx "Short Sword MAT" &&
    (gEx.zoneObjects .exile).size == 2
  -- Pass through opponent's turn to P0's next upkeep -> both return simultaneously!
  let gNextP0 := skipToNextTurnMainMat (skipToNextTurnMainMat gEx ⟨1⟩) ⟨0⟩
  let bothReturned := onBattlefield gNextP0 "Grizzly Bears" && onBattlefield gNextP0 "Short Sword MAT"
  buffOk && bothExiled && bothReturned

/-! ### 8. Tranquil Frillback (ruling 14441) -/

#guard
  -- ETB trigger has no targets/modes; paying {G} twice opens reflexive trigger for up to 2 modes (14441).
  let g0 := addPermanent (withGreenMana (addToHand matMain tranquilFrillback ⟨0⟩) ⟨0⟩ 6) testEquipMat ⟨1⟩ ⟨1⟩
  let tf := handCardNamed g0 ⟨0⟩ "Tranquil Frillback"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tf.id)) ⟨0⟩ .pay)
  -- ETB resolves -> asks how many times to pay {G} (0..3) -> choose 2 via .chooseMode 2
  let g2 := mustApply (passBoth g1) ⟨0⟩ (.chooseMode 2)
  -- Reflexive trigger puts on stack -> choose mode 0 (destroy artifact) + mode 2 (gain 4 life), target Short Sword MAT
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let eq := namedPermanent g3 "Short Sword MAT"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent eq.id))) 25
  onBattlefield g4 "Tranquil Frillback" && !onBattlefield g4 "Short Sword MAT" &&
    (g4.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 4

/-! ### 9. Narset, Enlightened Exile (14391, 14396, 14413, 14419) & Nashi, Moon's Legacy -/

#guard
  -- Narset gives itself prowess (14413); shrinking Narset's power below target MV fizzles attack trigger
  -- without exiling (14396); otherwise exiles, copies, and casts free!
  let g0 := readyBfMat (addToGraveyard (addPermanent matMain narsetEnlightenedExile ⟨0⟩ ⟨0⟩) testDivinationMat ⟨1⟩)
  let g0 := addToHand g0 testShrinkMat ⟨1⟩
  let nar := namedPermanent g0 "Narset, Enlightened Exile"
  let hasProwess := g0.hasSimpleKeyword nar .prowess
  let divGy := namedGraveyardCard g0 ⟨1⟩ "Study MAT"
  let gAtk := skipToPending g0 .declareAttackers 20
  let gAtkd := mustApply gAtk ⟨0⟩ (.declareAttackers #[nar.id])
  let gTgt := mustApply gAtkd ⟨0⟩ (.target (.card divGy.id))
  -- Branch A: P1 shrinks Narset to 1/4 in response -> MV 2 >= power 1 -> fizzles, Study stays in GY (14396)!
  let gP1 := withBlueMana (mustApply gTgt ⟨0⟩ .pass) ⟨1⟩ 2
  let shr := handCardNamed gP1 ⟨1⟩ "Shrink Ray MAT"
  let gFizzle := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast shr.id)) ⟨1⟩ (.target (.permanent nar.id))) ⟨1⟩ .pay) 30
  let fizzledOk := gFizzle.objects.any (fun o => o.zone == .graveyard ⟨1⟩ && o.name == "Study MAT") &&
    (gFizzle.player ⟨0⟩).hand.size == 0
  -- Branch B: No shrink -> Narset exiles Study MAT, copies it, casts free -> draws 2 cards (and triggers prowess)!
  let gRes := passBoth gTgt
  let gCast := Idle.settle (mustApply gRes ⟨0⟩ .accept) 30
  let castFreeOk := (gCast.zoneObjects .exile).any (·.name == "Study MAT") &&
    (gCast.player ⟨0⟩).hand.size == 2 && gCast.power (namedPermanent gCast "Narset, Enlightened Exile") == 4
  hasProwess && fizzledOk && castFreeOk

#guard
  -- Nashi, Moon's Legacy: attacks, exiles legendary card from GY, copies & casts paying cost (or declines).
  let g0 := readyBfMat (addToGraveyard (addPermanent matMain nashiMoonsLegacy ⟨0⟩ ⟨0⟩) jirinaDauntlessGeneral ⟨0⟩)
  let nashi := namedPermanent g0 "Nashi, Moon's Legacy"
  let jirGy := namedGraveyardCard g0 ⟨0⟩ "Jirina, Dauntless General"
  let gAtk := skipToPending g0 .declareAttackers 20
  let gTgt := mustApply (mustApply gAtk ⟨0⟩ (.declareAttackers #[nashi.id])) ⟨0⟩ (.target (.card jirGy.id))
  let gRes := withWhiteMana (withBlackMana (passBoth gTgt) ⟨0⟩ 2) ⟨0⟩ 2
  -- Branch A: Decline -> Jirina stays exiled, no token created
  let gDec := Idle.settle (mustApply gRes ⟨0⟩ .decline) 25
  let decOk := (gDec.zoneObjects .exile).any (·.name == "Jirina, Dauntless General") &&
    !onBattlefield gDec "Jirina, Dauntless General"
  -- Branch B: Accept & pay {W}{B} -> token copy of Jirina enters (and its ETB trigger targets P1)!
  let gAccEtb := passBoth (mustApply (mustApply gRes ⟨0⟩ .accept) ⟨0⟩ .pay)
  let gAcc := Idle.settle (mustApply gAccEtb ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let accOk := onBattlefield gAcc "Jirina, Dauntless General" &&
    (namedPermanent gAcc "Jirina, Dauntless General").printed.isToken
  decOk && accOk

/-! ### 10. Rocco, Street Chef (rulings 14369, 14370, 14389, 14426, 14444) -/

#guard
  -- End step: each player exiles top card; each player can ONLY play their OWN exiled card;
  -- casting from exile triggers Rocco (+1/+1 counter + Food token) resolving before the spell (14389);
  -- still playable even if Rocco leaves (14369).
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent matMain roccoStreetChef ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) grayOgre ⟨1⟩
  let gEnd := Idle.settle (skipTo g0 .end 30) 25
  let p0Bear := ((gEnd.zoneObjects .exile).find? (·.name == "Grizzly Bears")).get!
  let p1Ogre := ((gEnd.zoneObjects .exile).find? (·.name == "Gray Ogre")).get!
  -- On P1's main phase: P1 can cast P1's Gray Ogre, CANNOT cast P0's Grizzly Bears!
  let gP1 := withRedMana (skipToNextTurnMainMat gEnd ⟨1⟩) ⟨1⟩ 4
  let p1BlockedOnP0Card := isErrMat (gP1.apply ⟨1⟩ (.cast p0Bear.id))
  let gP1Cast := mustApply (mustApply gP1 ⟨1⟩ (.cast p1Ogre.id)) ⟨1⟩ .pay
  -- Rocco's trigger targets Rocco itself and resolves BEFORE Gray Ogre enters!
  let roc := namedPermanent gP1Cast "Rocco, Street Chef"
  let gAfter := Idle.settle (mustApply gP1Cast ⟨0⟩ (.target (.permanent roc.id))) 30
  let roccoTriggered := (namedPermanent gAfter "Rocco, Street Chef").status.counterCount .plusOnePlusOne == 1 &&
    onBattlefield gAfter "Food" && onBattlefield gAfter "Gray Ogre"
  -- Back on P0's main phase, bounce Rocco -> P0 can STILL cast P0's exiled Grizzly Bears (14369)!
  let gP0 := withGreenMana (withBlueMana (addToHand (skipToNextTurnMainMat gAfter ⟨0⟩) testBounceMat ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let uns := handCardNamed gP0 ⟨0⟩ "Unsummon MAT"
  let gNoRoc := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast uns.id)) ⟨0⟩ (.target (.permanent roc.id))) ⟨0⟩ .pay) 25
  let gP0Cast := Idle.settle (mustApply (mustApply gNoRoc ⟨0⟩ (.cast p0Bear.id)) ⟨0⟩ .pay) 25
  p1BlockedOnP0Card && roccoTriggered && !onBattlefield gNoRoc "Rocco, Street Chef" &&
    onBattlefield gP0Cast "Grizzly Bears"

/-! ### 11. Kiora, Sovereign of the Deep (ruling 14440) -/

#guard
  -- Casting Kraken (MV 4) from hand looks at top 4, casts a Sorcery (MV 3 < 4) free during resolution
  -- ignoring sorcery timing, resolving BEFORE the Kraken (14440).
  let g0 := addPermanent (withBlueMana (addToHand matMain testKrakenMat ⟨0⟩) ⟨0⟩ 5) kioraSovereignOfTheDeep ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) testDivinationMat ⟨0⟩
  let kr := handCardNamed g0 ⟨0⟩ "Deep Kraken MAT"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast kr.id)) ⟨0⟩ .pay)
  -- Kiora trigger resolves: offers Study MAT to cast free while Deep Kraken MAT is still on the stack
  let studyId := ((g1.objects.find? (·.name == "Study MAT")).get!).id
  let krakenStillOnStack := g1.stack.any (fun se => (g1.findObject? se.objectId).any (·.name == "Deep Kraken MAT"))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.cast studyId)) 30
  krakenStillOnStack && onBattlefield g2 "Deep Kraken MAT" && (g2.player ⟨0⟩).hand.size == 2

/-! ### 12. Calix, Guided by Fate (rulings 14376, 14377, 14423) -/

#guard
  -- Calix targets itself on ETB constellation (14376); two enchanted creatures dealing combat damage
  -- simultaneously: accepting first trigger creates copy, second trigger on stack does nothing (14423).
  let g0 := withGreenMana (withWhiteMana (addToHand matMain calixGuidedByFate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let calHand := handCardNamed g0 ⟨0⟩ "Calix, Guided by Fate"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast calHand.id)) ⟨0⟩ .pay)
  let cal := namedPermanent g1 "Calix, Guided by Fate"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent cal.id))) 25
  let selfConstellationOk := (namedPermanent g2 "Calix, Guided by Fate").status.counterCount .plusOnePlusOne == 1
  -- Enchant both Calix and Grizzly Bears, attack with both -> 2 combat damage triggers!
  let g3 := readyBfMat (addPermanent g2 grizzlyBears ⟨0⟩ ⟨0⟩)
  let bear := namedPermanent g3 "Grizzly Bears"
  let g3 := addAttachedAura (addAttachedAura g3 testAuraMat cal ⟨0⟩ ⟨0⟩) testAuraMat bear ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g3 .declareAttackers 20
  let gAtkd := mustApply gAtk ⟨0⟩ (.declareAttackers #[cal.id, bear.id])
  let gDmg := skipUntilPendingMat gAtkd (fun | .resolutionChoice .. => true | _ => false) 40
  -- Accept the first trigger and pick one of the Holy Strength MAT auras (nonlegendary enchantment).
  -- Token Aura enters via CR 303.4f replacement (does not target); Idle.settle resolves attachment!
  let gAcc := mustApply gDmg ⟨0⟩ .accept
  let auraId := (namedPermanent gAcc "Holy Strength MAT").id
  let gFin := Idle.settle (mustApply gAcc ⟨0⟩ (.choosePermanents #[auraId])) 40
  -- Exactly ONE copy created (total 3 Holy Strength MAT, NOT 4!) despite 2 triggers (14423)
  let auraCount := (gFin.battlefield.filter (·.name == "Holy Strength MAT")).size
  selfConstellationOk && auraCount == 3

/-! ### 13. Arni Metalbrow (rulings 14399, 14428, 14452) -/

#guard
  -- Attacking with 4-MV creature triggers Arni -> pay {1}{R} puts 3-MV creature tapped & attacking ->
  -- chains Arni again (14428) -> pay {1}{R} puts 2-MV creature tapped & attacking!
  let g0 := readyBfMat (addPermanent (addPermanent matMain arniMetalbrow ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩)
  let g0 := addToHand (addToHand g0 grayOgre ⟨0⟩) grizzlyBears ⟨0⟩
  let gAtk := withRedMana (skipToPending g0 .declareAttackers 20) ⟨0⟩ 6
  let bal := namedPermanent gAtk "Rumbling Baloth"
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[bal.id]))
  -- First Arni trigger: accept to pay {1}{R}, put Gray Ogre (MV 3 < 4) tapped & attacking
  let g2 := mustApply g1 ⟨0⟩ .accept
  let ogre := handCardNamed g2 ⟨0⟩ "Gray Ogre"
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.choosePermanents #[ogre.id]))
  -- Second Arni trigger (from Gray Ogre entering attacking, 14428!): accept, put Grizzly Bears (MV 2 < 3)
  let g4 := mustApply g3 ⟨0⟩ .accept
  let bear := handCardNamed g4 ⟨0⟩ "Grizzly Bears"
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[bear.id])) 30
  onBattlefield g5 "Gray Ogre" && onBattlefield g5 "Grizzly Bears" &&
    (namedPermanent g5 "Gray Ogre").status.attacking &&
    (namedPermanent g5 "Grizzly Bears").status.attacking

/-! ### 14. Feast of the Victorious Dead (14397, 14430, 14432) & Undercity Upheaval (14393, 14398, 14451) -/

#guard
  -- Feast doesn't trigger if 0 creatures died; if 1 died and a 2nd dies in response, counts 2 (14397, 14430).
  let gNoDie := Idle.settle (skipTo (addPermanent matMain feastOfTheVictoriousDead ⟨0⟩ ⟨0⟩) .end 30) 20
  let noTrig := (gNoDie.player ⟨0⟩).life == (matMain.player ⟨0⟩).life
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent matMain feastOfTheVictoriousDead ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testOneOneMat ⟨1⟩ ⟨1⟩) testOneOneMat ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 4
  let sq1 := (g0.battlefield.filter (·.name == "Squire MAT"))[0]!
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.permanent sq1.id))) ⟨0⟩ .pay) 25
  -- Advance to end step: Feast triggers! In response, kill 2nd Squire with Shock!
  let gEnd := withRedMana (skipTo g1 .end 30) ⟨0⟩ 2
  let sq2 := namedPermanent gEnd "Squire MAT"
  let sh2 := handCardNamed gEnd ⟨0⟩ "Shock"
  let g2 := passBoth (mustApply (mustApply (mustApply gEnd ⟨0⟩ (.cast sh2.id)) ⟨0⟩ (.target (.permanent sq2.id))) ⟨0⟩ .pay)
  -- Resolve Shock (2nd squire dies), then Feast resolves: +2 life and 2 +1/+1 counters on Bear!
  let g3 := Idle.settle (applyIdle g2) 30
  let bear := namedPermanent g3 "Grizzly Bears"
  noTrig && (g3.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 2 && bear.status.counterCount .plusOnePlusOne == 2

#guard
  -- Undercity Upheaval: distributes X counters among targets; if 1 of 2 targets becomes illegal,
  -- remaining target receives only its assigned counters (14398); if all targets illegal, no vigilance (14393).
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addPermanent (addPermanent matMain grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩) hillGiant ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withGreenMana (withBlueMana (addToHand (addToHand g0 undercityUpheaval ⟨0⟩) testBounceMat ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 4
  let bear := namedPermanent g0 "Grizzly Bears"
  let ogre := namedPermanent g0 "Gray Ogre"
  let uph := handCardNamed g0 ⟨0⟩ "Undercity Upheaval"
  -- Distribute 3 counters: 2 on Bear, 1 on Ogre
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast uph.id)) ⟨0⟩ (.divideDamage #[(Target.permanent bear.id, 2), (Target.permanent ogre.id, 1)])) ⟨0⟩ .pay
  -- P1 bounces Ogre in response -> Bear gets ONLY 2 counters (not 3!) and gains vigilance (14398)
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let uns := handCardNamed gP1 ⟨1⟩ "Unsummon MAT"
  let gRes := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast uns.id)) ⟨1⟩ (.target (.permanent ogre.id))) ⟨1⟩ .pay) 30
  let partialOk := (namedPermanent gRes "Grizzly Bears").status.counterCount .plusOnePlusOne == 2 &&
    gRes.hasSimpleKeyword (namedPermanent gRes "Grizzly Bears") .vigilance
  -- If targeting ONLY Ogre (all 3 counters) and P1 bounces Ogre -> spell fizzles, Bear does NOT gain vigilance (14393)
  let gCastAll := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast uph.id)) ⟨0⟩ (.divideDamage #[(Target.permanent ogre.id, 3)])) ⟨0⟩ .pay
  let gP1b := mustApply gCastAll ⟨0⟩ .pass
  let gFizz := Idle.settle (mustApply (mustApply (mustApply gP1b ⟨1⟩ (.cast uns.id)) ⟨1⟩ (.target (.permanent ogre.id))) ⟨1⟩ .pay) 30
  let fizzleNoVig := !gFizz.hasSimpleKeyword (namedPermanent gFizz "Grizzly Bears") .vigilance
  partialOk && fizzleNoVig

/-! ### 15. Blot Out (14375, 14378, 14448), Cosmic Rebirth (14458), Ayara's Oathsworn (14387, 14404), Nissa (14384, 14414) -/

#guard
  -- Blot Out targets opponent (bypasses hexproof, 14375) and compares creatures + PWs together (14378).
  let g0 := addPermanent (addPwMat matMain testHexproofPwMat ⟨1⟩ 4) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 blotOut ⟨0⟩) ⟨0⟩ 4
  let bo := handCardNamed g0 ⟨0⟩ "Blot Out"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bo.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  -- Hexproof PW has MV 5 > Hill Giant MV 4 -> PW is exiled, Hill Giant remains!
  !onBattlefield g1 "Shrouded Walker MAT" && onBattlefield g1 "Hill Giant"

#guard
  -- Cosmic Rebirth: MV <= 3 may put onto bf (or decline -> hand); MV >= 4 goes to hand; +3 life (14458).
  let g0 := addToGraveyard (addToGraveyard matMain grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withGreenMana (withWhiteMana (addToHand g0 cosmicRebirth ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3
  let cr := handCardNamed g0 ⟨0⟩ "Cosmic Rebirth"
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- MV 2 (<= 3) accepted -> onto battlefield + 3 life
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ (.target (.card bearGy.id))) ⟨0⟩ .pay)
  let gBf := Idle.settle (mustApply g1 ⟨0⟩ .accept) 25
  -- MV 2 declined -> into hand + 3 life
  let gHand := Idle.settle (mustApply g1 ⟨0⟩ .decline) 25
  -- MV 4 (> 3) -> directly into hand + 3 life
  let gBig := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ (.target (.card giantGy.id))) ⟨0⟩ .pay) 25
  onBattlefield gBf "Grizzly Bears" && (gBf.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 3 &&
    (gHand.handObjects ⟨0⟩).any (·.name == "Grizzly Bears") &&
    (gBig.handObjects ⟨0⟩).any (·.name == "Hill Giant") && !onBattlefield gBig "Hill Giant"

#guard
  -- Ayara's Oathsworn: < 4 counters triggers (adds 4th and tutors); >= 4 counters doesn't trigger (14387).
  let g0 := readyBfMat (addPermanent matMain ayarasOathsworn ⟨0⟩ ⟨0⟩)
  let ao := namedPermanent g0 "Ayara's Oathsworn"
  -- Case A: 3 counters -> combat damage adds 4th and searches library for a card!
  let gA := addToLibraryTop (setCountersMat g0 ao.id .plusOnePlusOne 3) lightningBolt ⟨0⟩
  let gAtkA := skipToPending gA .declareAttackers 20
  let gPostA := Idle.settle (skipTo (mustApply gAtkA ⟨0⟩ (.declareAttackers #[ao.id])) .postcombatMain 30) 25
  let tutoredOk := (namedPermanent gPostA "Ayara's Oathsworn").status.counterCount .plusOnePlusOne == 4 &&
    (gPostA.player ⟨0⟩).hand.size == 1
  -- Case B: 4 counters -> does NOT trigger at all (stays at 4 counters, no tutor, 14387)!
  let gB := addToLibraryTop (setCountersMat g0 ao.id .plusOnePlusOne 4) lightningBolt ⟨0⟩
  let gAtkB := skipToPending gB .declareAttackers 20
  let gPostB := Idle.settle (skipTo (mustApply gAtkB ⟨0⟩ (.declareAttackers #[ao.id])) .postcombatMain 30) 25
  let noTrigAt4 := (namedPermanent gPostB "Ayara's Oathsworn").status.counterCount .plusOnePlusOne == 4 &&
    (gPostB.player ⟨0⟩).hand.size == 0
  tutoredOk && noTrigAt4

#guard
  -- Nissa, Resurgent Animist: landfall uses stack (14414), 2nd resolution reveals until Elf/Elemental,
  -- 3rd resolution only adds mana (14384).
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent matMain nissaResurgentAnimist ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩) forest ⟨0⟩
  let g0 := addToHand g0 forest ⟨0⟩
  let f1 := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.playLand f1.id)
  let usesStack := !g1.stack.isEmpty -- not a mana ability (14414)!
  let g1s := Idle.settle g1 25
  let noRevealOn1st := (g1s.player ⟨0⟩).hand.size == 0
  -- 2nd land enters via putOntoBattlefield (triggers landfall a 2nd time) -> reveals Llanowar Elves to hand!
  let g2 := Idle.settle (mshEnter g1s forest) 25
  let revealedOn2nd := (g2.handObjects ⟨0⟩).any (·.name == "Llanowar Elves")
  -- 3rd land enters -> only adds mana, no reveal (14384)!
  let g2b := addToLibraryTop g2 llanowarElves ⟨0⟩
  let handBefore3 := (g2b.player ⟨0⟩).hand.size
  let g3 := Idle.settle (mshEnter g2b forest) 25
  let noRevealOn3rd := (g3.player ⟨0⟩).hand.size == handBefore3
  usesStack && noRevealOn1st && revealedOn2nd && noRevealOn3rd

/-! ### 16. Remaining MAT cards: Danitha, Niv-Mizzet, Jirina, Jolrael, Royal Funeral, Rebuild the City, Campus Renovation, Death-Rattle Oni, Animist's Might, Coppercoat Vanguard, Gold-Forged Thopteryx, Pia Nalaar, Sigarda, Tolarian Contempt, Urborg Scavengers, Vesuvan Drifter -/

#guard
  -- Danitha (14394, 14407): cast 1 Equipment from GY; 2nd Equipment blocked until fresh Danitha enters.
  let g0 := addToGraveyard (addToGraveyard (addPermanent matMain danithaNewBenaliasLight ⟨0⟩ ⟨0⟩) testEquipMat ⟨0⟩) testEquipMat ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 4
  let eqs := g0.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Short Sword MAT")
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast eqs[0]!.id)) ⟨0⟩ .pay) 25
  let secondBlocked := isErrMat (g1.apply ⟨0⟩ (.cast eqs[1]!.id))
  onBattlefield g1 "Short Sword MAT" && secondBlocked

#guard
  -- Niv-Mizzet, Supreme (14395, 14457): hexproof from monocolored; 2-color sorcery in GY has jump-start.
  let g0 := addToGraveyard (addPermanent matMain nivMizzetSupreme ⟨0⟩ ⟨0⟩) testTwoColorSorceryMat ⟨0⟩
  let g0 := withRedMana (withBlueMana (addToHand (addToHand g0 forest ⟨0⟩) lightningBolt ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let g0 := withRedMana g0 ⟨1⟩ 2
  let niv := namedPermanent g0 "Niv-Mizzet, Supreme"
  let gs := namedGraveyardCard g0 ⟨0⟩ "Guild Study MAT"
  let disc := handCardNamed g0 ⟨0⟩ "Forest"
  -- Cast Guild Study MAT via jump-start (discards Forest, draws card, exiles Guild Study MAT)
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gs.id)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[disc.id])) 25
  -- Monocolored Lightning Bolt from P1 cannot target Niv-Mizzet (hexproof from monocolored)
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let bolt := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let cantTargetNiv := isErrMat (gP1.apply ⟨1⟩ (.cast bolt.id) >>= fun s => s.apply ⟨1⟩ (.target (.permanent niv.id)))
  (g1.zoneObjects .exile).any (·.name == "Guild Study MAT") && (g1.player ⟨0⟩).hand.size == 1 && cantTargetNiv

#guard
  -- Jirina (14439): ETB exiles GY; sacrifice grants hexproof & indestructible to CURRENT Humans only.
  let g0 := addToGraveyard (addPermanent matMain testOneOneMat ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩
  let g0 := withWhiteMana (withBlackMana (addToHand (addToHand g0 jirinaDauntlessGeneral ⟨0⟩) testOneOneMat ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4
  let jirHand := handCardNamed g0 ⟨0⟩ "Jirina, Dauntless General"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast jirHand.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 25
  let gyExiled := !(g2.objects.any fun o => o.zone == .graveyard ⟨1⟩)
  let jir := namedPermanent g2 "Jirina, Dauntless General"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.activate jir.id 0)) 25
  let oldHuman := namedPermanent g3 "Squire MAT"
  let sqHand := handCardNamed g3 ⟨0⟩ "Squire MAT"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast sqHand.id)) ⟨0⟩ .pay) 25
  let newHuman := (g4.battlefield.find? (fun o => o.name == "Squire MAT" && o.id != oldHuman.id)).get!
  gyExiled && g4.hasSimpleKeyword oldHuman .indestructible && g4.hasHexproof oldHuman &&
    !g4.hasSimpleKeyword newHuman .indestructible && !g4.hasHexproof newHuman

#guard
  -- Jolrael (14411, 14445): animates land with locked-in X = hand size at resolution;
  -- draws on combat damage from ANY land creature!
  let g0 := readyBfMat (addPermanent (addPermanent (addPermanent matMain jolraelVoiceOfZhalfir ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) testLandCreatureMat ⟨0⟩ ⟨0⟩)
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) mountain ⟨0⟩ -- 2 cards in hand
  let gCmb := skipUntilPendingMat g0 (fun | .chooseTargets .. => true | _ => false) 25
  let f := namedPermanent gCmb "Forest"
  let gAnim := Idle.settle (mustApply gCmb ⟨0⟩ (.target (.permanent f.id))) 25
  let fAnim := namedPermanent gAnim "Forest"
  let animated22 := gAnim.isCreature fAnim && gAnim.power fAnim == 2 && gAnim.toughness fAnim == 2 &&
    gAnim.hasSimpleKeyword fAnim .flying && gAnim.hasSimpleKeyword fAnim .haste
  -- Even after emptying hand, Forest stays 2/2 (locked-in X, 14445); Dryad Grove MAT also triggers draw (14411)!
  let gEmpty := emptyHand gAnim ⟨0⟩
  let lockedAt2 := gEmpty.power (namedPermanent gEmpty "Forest") == 2
  let gAtk := skipToPending gEmpty .declareAttackers 20
  let dryad := namedPermanent gAtk "Dryad Grove MAT"
  let gPost := Idle.settle (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[f.id, dryad.id])) .postcombatMain 30) 25
  animated22 && lockedAt2 && (gPost.player ⟨0⟩).hand.size == 2

#guard
  -- Rebuild the City (14372, 14383): creates 3 tapped 3/3 vigilance menace copies of Guildgate MAT,
  -- triggering ETB gain-1-life 3 times (+3 life)!
  let g0 := addPermanent (withBlackMana (withRedMana (withGreenMana (addToHand matMain rebuildTheCity ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 4) testTappedLandMat ⟨0⟩ ⟨0⟩
  let gate := namedPermanent g0 "Guildgate MAT"
  let rtc := handCardNamed g0 ⟨0⟩ "Rebuild the City"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rtc.id)) ⟨0⟩ (.target (.permanent gate.id))) ⟨0⟩ .pay) 35
  let toks := g1.battlefield.filter (fun o => o.name == "Guildgate MAT" && o.printed.isToken)
  toks.size == 3 && toks.all (fun t => t.status.tapped && g1.isCreature t && g1.power t == 3 &&
    g1.toughness t == 3 && g1.hasSimpleKeyword t .vigilance && g1.hasSimpleKeyword t .menace) &&
    (g1.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 3

#guard
  -- Campus Renovation (14454): 0 targets still exiles top 2; illegal chosen target fizzles entire spell!
  let g0 := addToGraveyard (withRedMana (withWhiteMana (addToHand matMain campusRenovation ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3) testEquipMat ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Campus Renovation"
  -- 0 targets -> succeeds and exiles top 2!
  let gZero := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .decline) ⟨0⟩ .pay) 25
  let zeroOk := (gZero.zoneObjects .exile).size == 2
  -- Chosen target exiled in response -> fizzles without exiling top 2 (14454)!
  let g0b := withBlackMana (addToHand g0 testExileGyCardMat ⟨1⟩) ⟨1⟩ 1
  let eqGy := namedGraveyardCard g0b ⟨0⟩ "Short Sword MAT"
  let cr2 := handCardNamed g0b ⟨0⟩ "Campus Renovation"
  let gCast := mustApply (mustApply (mustApply g0b ⟨0⟩ (.cast cr2.id)) ⟨0⟩ (.target (.card eqGy.id))) ⟨0⟩ .pay
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let purge := handCardNamed gP1 ⟨1⟩ "Grave Purge MAT"
  let gFizz := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast purge.id)) ⟨1⟩ (.target (.card eqGy.id))) ⟨1⟩ .pay) 30
  let fizzleOk := (gFizz.zoneObjects .exile).size == 1 -- only Short Sword exiled by Grave Purge MAT!
  zeroOk && fizzleOk

#guard
  -- Death-Rattle Oni (14379, 14434): costs {2} less per creature that died this turn; MV still 7;
  -- ETB destroys all other creatures dealt damage this turn.
  let g0 := addPermanent (addPermanent (addPermanent matMain testOneOneMat ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (withBlackMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) deathRattleOni ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 3
  let sq := namedPermanent g0 "Squire MAT"
  let giant := namedPermanent g0 "Hill Giant"
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.permanent sq.id))) ⟨0⟩ .pay) 25
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh2.id)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 25
  -- 1 creature died -> Oni costs {4}{B} (5 mana total; we have 5 black mana!).
  let oni := handCardNamed g2 ⟨0⟩ "Death-Rattle Oni"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast oni.id)) ⟨0⟩ .pay) 25
  onBattlefield g3 "Death-Rattle Oni" && g3.objectManaValue (namedPermanent g3 "Death-Rattle Oni") == 7 &&
    !onBattlefield g3 "Hill Giant" && onBattlefield g3 "Grizzly Bears"

#guard
  -- Animist's Might (14433): costs {2} less targeting legendary creature you control ({G} total); deals 2x power.
  let g0 := addPermanent (addPermanent matMain arniMetalbrow ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 animistsMight ⟨0⟩) ⟨0⟩ 1 -- ONLY 1 green mana!
  let arni := namedPermanent g0 "Arni Metalbrow"
  let wurm := namedPermanent g0 "Craw Wurm"
  let am := handCardNamed g0 ⟨0⟩ "Animist's Might"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast am.id)) ⟨0⟩ (.target (.permanent arni.id))) ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay) 25
  !onBattlefield g1 "Craw Wurm" && am.printed.manaCost.manaValue == 3

#guard
  -- Coppercoat Vanguard (14420) & Gold-Forged Thopteryx (14421) & Vesuvan Drifter (14373, 14415, 14446):
  -- Coppercoat grants other Humans +1/+0 and ward {1}; Thopteryx grants legendaries ward {2};
  -- Vesuvan Drifter copies revealed top creature with flying while keeping counters.
  let g0 := addPermanent (addPermanent (addPermanent matMain coppercoatVanguard ⟨0⟩ ⟨0⟩) testOneOneMat ⟨0⟩ ⟨0⟩) goldForgedThopteryx ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 arniMetalbrow ⟨0⟩ ⟨0⟩
  let sq := namedPermanent g0 "Squire MAT"
  let arni := namedPermanent g0 "Arni Metalbrow"
  let lordWardOk := g0.power sq == 2 && !(g0.wardCostsOn sq).isEmpty && !(g0.wardCostsOn arni).isEmpty
  -- Vesuvan Drifter copies Hill Giant (3/3) from top of library with flying, keeping +1/+1 counter (4/4 flying)!
  let gV := addToLibraryTop (addPermanent matMain vesuvanDrifter ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩
  let vd := namedPermanent gV "Vesuvan Drifter"
  let gV := setCountersMat gV vd.id .plusOnePlusOne 1
  let gVCmb := skipUntilPendingMat gV (fun | .resolutionChoice .. => true | _ => false) 25
  let gVRes := Idle.settle (mustApply gVCmb ⟨0⟩ .accept) 25
  let vdCopy := (gVRes.findObject? vd.id).get!
  let drifterOk := gVRes.name vdCopy == "Hill Giant" && gVRes.power vdCopy == 4 && gVRes.toughness vdCopy == 4 &&
    gVRes.hasSimpleKeyword vdCopy .flying
  lordWardOk && drifterOk

#guard
  -- The Kenriths' Royal Funeral (14374, 14435): ETB exiles up to 2 legendary creatures from GY, draws X & loses X life;
  -- legendary spells cost {1} less per card exiled with it.
  let g0 := addToGraveyard (addToGraveyard matMain arniMetalbrow ⟨0⟩) jirinaDauntlessGeneral ⟨0⟩
  let g0 := withWhiteMana (withBlackMana (withRedMana (addToHand (addToHand g0 theKenrithsRoyalFuneral ⟨0⟩) arniMetalbrow ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2) ⟨0⟩ 2
  let funCard := handCardNamed g0 ⟨0⟩ "The Kenriths' Royal Funeral"
  let arniGy := namedGraveyardCard g0 ⟨0⟩ "Arni Metalbrow"
  let jirGy := namedGraveyardCard g0 ⟨0⟩ "Jirina, Dauntless General"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast funCard.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.card arniGy.id, .card jirGy.id])) 25
  let drew3Lost3 := (g2.player ⟨0⟩).hand.size == 4 && (g2.player ⟨0⟩).life == (g0.player ⟨0⟩).life - 3
  -- Arni Metalbrow ({2}{R}) now costs only {R} because 2 cards are exiled with Royal Funeral!
  let arniHand := handCardNamed g2 ⟨0⟩ "Arni Metalbrow"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast arniHand.id)) ⟨0⟩ .pay) 25
  drew3Lost3 && onBattlefield g3 "Arni Metalbrow"

#guard
  -- Urborg Scavengers (14403): illegal target fizzles without +1/+1 counter; exiling flying creature grants flying.
  let g0 := addToGraveyard (withBlackMana (addToHand matMain urborgScavengers ⟨0⟩) ⟨0⟩ 3) goldForgedThopteryx ⟨1⟩
  let us := handCardNamed g0 ⟨0⟩ "Urborg Scavengers"
  let thopGy := namedGraveyardCard g0 ⟨1⟩ "Gold-Forged Thopteryx"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast us.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.card thopGy.id))) 25
  let usBf := namedPermanent g2 "Urborg Scavengers"
  usBf.status.counterCount .plusOnePlusOne == 1 && g2.hasSimpleKeyword usBf .flying && g2.hasSimpleKeyword usBf .lifelink

#guard
  -- Tolarian Contempt (14382): ETB puts rejection counters on opponent's creatures; end step returns to top/bottom.
  let g0 := addPermanent (withBlueMana (addToHand matMain tolarianContempt ⟨0⟩) ⟨0⟩ 5) grizzlyBears ⟨1⟩ ⟨1⟩
  let tc := handCardNamed g0 ⟨0⟩ "Tolarian Contempt"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tc.id)) ⟨0⟩ .pay) 25
  let bear := namedPermanent g1 "Grizzly Bears"
  let gotRej := bear.status.counterCount .rejection == 1
  let gEnd := skipUntilPendingMat g1 (fun | .chooseTargets .. => true | _ => false) 30
  let gTgt := passBoth (mustApply gEnd ⟨0⟩ (.target (.permanent bear.id)))
  -- Owner P1 chooses top or bottom -> Bear leaves battlefield to P1's library!
  let gDone := Idle.settle (applyIdle gTgt) 25
  gotRej && !onBattlefield gDone "Grizzly Bears"

#guard
  -- Sigarda, Font of Blessings (14429): other permanents have hexproof (not Sigarda), cast Human from top of library.
  let g0 := addToLibraryTop (addPermanent (addPermanent matMain sigardaFontOfBlessings ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testOneOneMat ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 2
  let sig := namedPermanent g0 "Sigarda, Font of Blessings"
  let bear := namedPermanent g0 "Grizzly Bears"
  let hexOk := g0.hasHexproof bear && !g0.hasHexproof sig
  let topId := ((g0.player ⟨0⟩).library.back?).get!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topId)) ⟨0⟩ .pay) 25
  hexOk && onBattlefield g1 "Squire MAT"

end Mtg.Engine.MatRulingTests.Part2
