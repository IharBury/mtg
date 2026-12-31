import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOne
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOneCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Phyrexia: All Will Be One Commander (ONC) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Phyrexia: All Will Be One Commander*
(ONC) is recorded in `uniqueOracleRulings` (257 unique comments across 100 ruled
cards / 389 card-ruling pairs: 51 new ONC rulings `15436–15486` plus 206 shared
with earlier sets). Full ONC catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official ONC rulings across:
- **Infect (`Ichor Rats`, `Blight Mamba`, `Ichorclaw Myr`, `Viridian Corrupter`)**
  (`15442`, `15447`, `15450`, `15454`, `15460`, `15467`, `15480`): simultaneous
  10-poison draw, planeswalker loyalty loss, damage prevention preventing both
  poison and -1 / -1 counters, noncombat infect damage, single trigger when
  double-blocked, and mandatory ETB artifact destruction.
- **Grafted Exoskeleton** (`15446`, `15459`): unattach sacrifice on re-equipping,
  leaving the battlefield (CR 701.3d), and skipping sacrifice when no longer
  controlling the unattached permanent.
- **Chiss-Goria, Forge Tyrant**: affinity cost reduction, exiled artifact
  granted affinity for artifacts, shared 1-cast limit, and artifact-land exclusion.
- **Call the Coppercoats** (`15439`, `15448`, `15474`): Strive extra cost across
  multiple opponents, constant mana value 3, illegalized opponent excluded at
  resolution, and mandatory Strive payment under free-cast permission.
- **Geth's Summons**: 0-corrupted-opponent cast, multi-opponent cast-time poison
  threshold lock-in across stack responses.
- **Glissa's Retriever** (`15438`, `15485`): power ≤ 2 evasion remaining blocked
  after blocker shrinks, dies-exile reflexive trigger with Corrupted target bound,
  and suppression when removed from graveyard before dies trigger resolves.
- **Goldwardens' Gambit** (`15484`): Equipment affinity, five haste Rebel tokens,
  and simultaneous distinct Equipment attachment (no single Equipment reused).
- **Synthesis Pod** (`15456`, `15458`, `15476`, `15479`): stack-only spell exile
  cost (preserving LKI stack MV including X), exiled spell remaining in exile,
  opponent library reveal/exile/shuffle, immediate free-cast ignoring sorcery
  timing, and mandatory additional cost enforcement.
- **Norn's Decree** (`15437`) & **Roar of Resistance** (`15465`): poisoning the
  attacking creature's controller (not Norn's Decree's controller), poisoned
  player attack draw in 3-player (excluding planeswalker-only attacks), and Roar
  triggering on any player's attack while pumping only creatures attacking your
  opponents / their planeswalkers.
- **Neyali, Suns' Vanguard** (`15463`, `15471`, `15472`, `15475`, `15481`) &
  **Ixhel, Scion of Atraxa** (`15462`, `15486`): face-up vs face-down exile,
  player-only token attack trigger, sorcery timing, post-combat and later-turn
  persistence after leaving/control change, and any-color mana spending.
- **Harmonious Archon** (`15441`, `15444`, `15449`) & **Prava of the Steel Legion**
  (`15445`, `15470`): base 3/3 on non-Archons and crewed Vehicles, timestamp
  overwriting, marked damage becoming lethal on entry/departure, and Prava's
  bonus persisting through cleanup.
- **Phyresis Outbreak** (`15468`), **Wurmquake** (`15473`, `15482`), **Mirage
  Mockery** (`15452`, `15457`, `15477`), **Hate Mirage** (`15443`, `15451`,
  `15453`), **Hexplate Wallbreaker** (`15455`, `15464`, `15478`), **Vishgraz, the
  Doomhive** (`15469`), **Elspeth Tirel** (`15440`), **Phantom General**
  (`15436`), **Skyhunter Strike Force** (`15461`), **Otharri, Suns' Glory**
  (`15466`), **Merciless Eviction** (`15483`), **Glimmer Lens**, and **Vulshok
  Factory**.
-/

namespace Mtg.Engine.OncRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16309
#guard uniqueOncOracleRulingCount == 257
#guard uniqueOncOracleRulings.all (fun r => (oncRuling r.id).id == r.id)
#guard uniqueOncOracleRulings.all (fun r => r.sets.any (· == "onc"))
#guard (uniqueOncOracleRulings.filter (fun r => r.id ≥ 15436)).size == 51

/-! ### Complete verbatim check for all 51 new ONC rulings (15436–15486) -/

#guard (checkRulingCommentsExact #[
  (15436, "A creature token that's a copy of a nontoken creature is still a token. It will get +1/+1, but the original nontoken creature will not."),
  (15437, "A player is poisoned if that player has one or more poison counters."),
  (15438, "After Glissa's Retriever has become blocked by a creature with power 3 or greater, reducing the blocking creature's power won't cause Glissa's Retriever to become unblocked."),
  (15439, "Any target opponents that are no longer legal targets by the time Call the Coppercoats resolves won't have their creatures counted when determining how many tokens you create."),
  (15440, "As Elspeth Tirel's last ability resolves, each permanent that isn't a token, a land, or Elspeth Tirel herself is destroyed."),
  (15441, "Because damage remains marked on a creature until the damage is removed as the turn ends, nonlethal damage dealt to creatures may become lethal if Harmonious Archon enters or leaves the battlefield during that turn."),
  (15442, "Damage from a source with infect affects planeswalkers normally."),
  (15443, "Each token copies exactly what was printed on the original creature and nothing else (unless that creature is copying something else or is a token; see below). It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, or any non-copy effects that have changed its power, toughness, types, color, or so on."),
  (15444, "Harmonious Archon overwrites all previous effects that set a creature's base power and toughness to specific values. Any power- or toughness-setting effects that start to apply after Harmonious Archon enters the battlefield will overwrite this effect."),
  (15445, "However, if Prava leaves the battlefield, its bonus immediately stops applying. Nonlethal damage dealt to creature tokens you control may become lethal if Prava leaves the battlefield during your turn."),
  (15446, "If Grafted Exoskeleton's last ability triggers, but you don't control the permanent it became unattached from at the time that ability resolves (perhaps because another player has somehow gained control of it), you won't be able to sacrifice it."),
  (15447, "If Ichor Rats's last ability causes each player to have ten poison counters, the game is a draw."),
  (15448, "If a spell or ability allows you to cast a strive spell without paying its mana cost, you must pay the additional cost for any targets beyond the first."),
  (15449, "If an effect causes a noncreature permanent to become a creature and sets its power and toughness as it does so, that creature will have that power and toughness; it won't be 3/3. Notably, crewing a Vehicle does not set its power and toughness, so a Vehicle will be a 3/3 creature once crewed."),
  (15450, "If damage from a source with infect that would be dealt to a player is prevented, that player doesn't get poison counters. If damage from a source with infect that would be dealt to a creature is prevented, that creature doesn't get -1/-1 counters."),
  (15451, "If one of the two target creatures become illegal, you create one token that's a copy of the one that's still a legal target. You don't create two tokens."),
  (15452, "If the copied creature is a token, the new token that's created copies the original characteristics of that token as stated by the effect that created that token."),
  (15453, "If the copied creature is copying something else (for example, if Volrath, the Shapestealer is having its own shape stolen by Hate Mirage), then the token enters the battlefield as whatever that creature copied."),
  (15454, "If there are no artifacts on the battlefield when Viridian Corrupter enters, its \"enters\" ability does nothing. Viridian Corrupter will simply enter."),
  (15455, "If you attack with multiple creatures equipped with Hexplate Wallbreakers in one combat phase (or one creature equipped with multiple Hexplate Wallbreakers), you'll have that many additional combat phases, but your attacking creatures are untapped only during the current combat phase."),
  (15456, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it for any alternative costs. If the card has any mandatory additional costs, those must be paid to cast the card."),
  (15457, "If you cast the spell by paying its entwine cost, the tokens don't enter the battlefield at the same time. The token that's a copy of the artifact creature enters the battlefield first, followed by the token that's a copy of the nonartifact creature. Then any abilities that triggered due to either of them entering the battlefield are put on the stack."),
  (15458, "If you wish to cast the card, you do so as part of the resolution of Synthesis Pod's ability. You can't wait to cast it later. Timing rules based on a card's type are ignored."),
  (15459, "In addition to the effect of its equip ability, Grafted Exoskeleton becomes unattached from the creature it's equipping if a spell or ability (such as Fulgent Distraction) causes it to become unattached, if Grafted Exoskeleton leaves the battlefield, if the equipped creature ceases to be a creature, or if Grafted Exoskeleton ceases to be an Equipment. (It also becomes unattached if the equipped creature leaves the battlefield, but the triggered ability won't do anything in that case.)"),
  (15460, "Infect's effect applies to any damage, not just combat damage."),
  (15461, "It doesn't matter how many creatures you attacked a player with, only that you attacked a player with at least one creature. For example, if you attack one player with Skyhunter Strike Force and another player with five creatures, Skyhunter Strike Force will get +2/+2 until end of turn."),
  (15462, "Ixhel doesn't change when you can cast an exiled card. For example, if you exile a creature card without flash, you can cast it only during your main phase when the stack is empty."),
  (15463, "Neyali's effect doesn't change when you can cast the exiled card. For example, if you exile a sorcery card, you can cast it only during your main phase when the stack is empty."),
  (15464, "Once the equipped creature attacks and the triggered ability resolves, you get an additional combat phase even if the equipped creature doesn't survive the first combat phase."),
  (15465, "Roar of Resistance's last ability triggers whenever any creatures attack, not just whenever creatures you control attack."),
  (15466, "Tapping a Rebel you control is part of the cost to activate the last ability of Otharri, Suns' Glory while it is in the graveyard. Once a player has begun to activate the ability, other players may not respond by removing that Rebel from the battlefield to prevent it from being tapped."),
  (15467, "The \"enters\" ability is not optional. You must target an artifact you control if there are no other artifacts on the battlefield."),
  (15468, "The amount a creature's power and toughness are reduced is determined only once, at the time Phyresis Outbreak resolves. It won't change if that creature's controller later gets more poison counters or if another player takes control of it later in the same turn."),
  (15469, "The bonus Vishgraz receives due to its last ability may cause it to survive combat damage in some cases. For example, if an attacking Vishgraz is blocked by a 3/3 and another creature with toxic 1 is attacking at the same time and is unblocked, Vishgraz with deal 3 damage, receive 3 damage, and get +1/+1 at exactly the same time. The end result is that it will stay alive and be a 4/4 creature with 3 damage marked on it."),
  (15470, "The bonus provided by Prava's first ability will still be in effect when damage is removed during the cleanup step."),
  (15471, "The card Neyali exiles is exiled face up."),
  (15472, "The effect allowing you to cast the exiled card if you attacked with a token continues to apply even if Neyali leaves the battlefield or another player gains control of it. It also continues to apply during later turns—as long as you attacked with a token during those later turns."),
  (15473, "The first token that Wurmquake creates as it resolves is created and enters the battlefield before the rest of them, then you create a number of tokens equal to the number of opponents with three of more poison counters and they enter the battlefield at the same time."),
  (15474, "The mana value of a strive spell doesn't change no matter how many targets it has."),
  (15475, "The second ability of Neyali, Suns' Vanguard triggers for each player you are attacking with one or more tokens. It does not trigger if you are attacking a planeswalker a player controls, but not that player."),
  (15476, "The spell you exiled as part of the cost to activate Synthesis Pod's ability will remain in exile."),
  (15477, "The token copies exactly what was printed on the original creature and nothing else (unless that permanent is copying something else or it is a token; see below). It doesn't copy whether that creature is tapped or untapped, whether it has any counters on it or Auras and Equipment attached to it, and so on."),
  (15478, "There's no main phase between your combat phases, so you'll have no opportunity to cast spells or activate abilities that could only be activated any time you could cast a sorcery. For example, you won't be able to cast another creature or activate Hexplate Wallbreaker's equip ability between combats."),
  (15479, "To activate Synthesis Pod's ability, you must exile a spell you control on the stack (the only place spells exist)."),
  (15480, "Whenever Ichorclaw Myr becomes blocked, its last ability triggers just once, no matter how many creatures it became blocked by. It will get just +2/+2."),
  (15481, "You can cast the exiled card if the token that attacked is still in combat, if it's left combat, if it's left the battlefield, or even if combat is over."),
  (15482, "You can't choose to spend more mana to cast Wurmquake than you're asked to just to make a bigger Wurm. In most cases, it's a 6/6 Phyrexian Wurm the first time, and a 10/10 Phyrexian Wurm when you cast Wurmquake with flashback. However, if there are any additional costs to cast it, the mana spent to pay those costs counts."),
  (15483, "You choose the mode as you cast the spell."),
  (15484, "You choose which Equipment to attach to each token, then attach those Equipment all at once. You can't move the same Equipment around to each of the tokens as the ability resolves."),
  (15485, "You don't choose a target for Glissa's Retriever's last ability at the time it triggers. Instead, a second \"reflexive\" ability triggers when you exile it. You choose a target for that ability as it goes on the stack. Each player may respond to this triggered ability as normal."),
  (15486, "You may look at and cast the exiled cards (and spend mana as though it were mana of any color to do so) even if Ixhel leaves the battlefield. If another player gains control of Ixhel, that player can't look at or cast the cards, and you still can.")
]).isNone

end Mtg.Engine.OncRulingTests.Part1

namespace Mtg.Engine.OncRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def me : PlayerId := ⟨0⟩
private def opp : PlayerId := ⟨1⟩
private def opp2 : PlayerId := ⟨2⟩

private def oncMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) me) opp

private def onc3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) me) opp) opp2

private def givePoisonOnc (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .poison (.put n) (cause := .gameRule .staticAbility))

private def stepToChoiceOnc (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ => g
    | _ => stepToChoiceOnc (applyIdle g) n

private def stepToTargetOnc (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .chooseTargets _ => g
    | _ => stepToTargetOnc (applyIdle g) n

private def testFogOnc : CardDef :=
  fromOracle [
    "Fog ONC",
    "{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def testNaturalizeOnc : CardDef :=
  fromOracle [
    "Naturalize ONC",
    "{1}{G}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def testControlMagicOnc : CardDef :=
  fromOracle [
    "Act of Steal ONC",
    "{2}{U}",
    "Instant",
    "Gain control of target creature."
  ]

private def testBiteOnc : CardDef :=
  fromOracle [
    "Rabid Bite ONC",
    "{1}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature you don't control."
  ]

private def testShrinkOnc : CardDef :=
  fromOracle [
    "Shrink ONC",
    "{U}",
    "Instant",
    "Target creature gets -2/-0 until end of turn."
  ]

private def testExileGyOnc : CardDef :=
  fromOracle [
    "Grave Purge ONC",
    "{B}",
    "Instant",
    "Exile target card from a graveyard."
  ]

private def testUnsummonOnc : CardDef :=
  fromOracle [
    "Unsummon ONC",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand."
  ]

private def testGiveHexproofPlayerOnc : CardDef :=
  fromOracle [
    "Aegis Veil ONC",
    "{W}",
    "Instant",
    "You gain hexproof until end of turn."
  ]

private def testXBurnOnc : CardDef :=
  fromOracle [
    "Blaze ONC",
    "{X}{R}",
    "Instant",
    "Blaze ONC deals X damage to any target."
  ]

private def testMv4SorceryOnc : CardDef :=
  fromOracle [
    "Insight ONC",
    "{3}{U}",
    "Sorcery",
    "Draw two cards."
  ]

private def testDiscardCostSorceryOnc : CardDef :=
  fromOracle [
    "Torment ONC",
    "{1}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards."
  ]

private def testVehicleOnc : CardDef :=
  fromOracle [
    "Cruiser ONC",
    "{2}",
    "Artifact — Vehicle",
    "5/5",
    "Crew 1"
  ]

private def testBase44Onc : CardDef :=
  fromOracle [
    "Hill Giant ONC",
    "{3}{R}",
    "Creature — Giant",
    "4/4"
  ]

private def testSet22Onc : CardDef :=
  fromOracle [
    "Humble ONC",
    "{1}{W}",
    "Instant",
    "Target creature has base power and toughness 2/2 until end of turn."
  ]

private def testArtifact4Onc : CardDef :=
  fromOracle [
    "Golem ONC",
    "{4}",
    "Artifact Creature — Golem",
    "3/3"
  ]

private def testHalvarMdfcOnc : CardDef :=
  fromOracle [
    "Halvar, God of Battle",
    "{2}{W}{W}",
    "Legendary Creature — God",
    "4/4",
    "//MDFC//",
    "Sword of the Realms",
    "{1}{W}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +2/+0 and has vigilance.",
    "Equip {1}{W}"
  ]

private def testPhyrexianFleshgorgerOnc : CardDef :=
  fromOracle [
    "Phyrexian Fleshgorger",
    "{7}",
    "Artifact Creature — Phyrexian Wurm",
    "7/5",
    "Prototype {1}{B}{B} — 3/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Menace, lifelink",
    "Ward—Pay life equal to Phyrexian Fleshgorger's power."
  ]

private def testArtifactLandOnc : CardDef :=
  fromOracle [
    "Vault ONC",
    "Artifact Land",
    "{T}: Add {R}."
  ]

private def testTaxOnc : CardDef :=
  fromOracle [
    "Thalia ONC",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "Noncreature spells cost {1} more to cast."
  ]

private def testToxicAttackerOnc : CardDef :=
  fromOracle [
    "Toxic Scout ONC",
    "{G}",
    "Creature — Phyrexian Scout",
    "1/1",
    "Toxic 1"
  ]

private def testPlainEquipOnc : CardDef :=
  fromOracle [
    "Short Sword ONC",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def testGive1PoisonOnc : CardDef :=
  fromOracle [
    "Venom Pin ONC",
    "{B}",
    "Instant",
    "Target player gets a poison counter."
  ]

private def testCommanderBearOnc : CardDef :=
  fromOracle [
    "Chief Bear ONC",
    "{1}{G}",
    "Legendary Creature — Bear",
    "2/2"
  ]

private def testArtifactBearOnc : CardDef :=
  fromOracle [
    "Myr Bear ONC",
    "{2}",
    "Artifact Creature — Myr",
    "2/2"
  ]

private def testEtbLogOnc : CardDef :=
  fromOracle [
    "Soul Watcher ONC",
    "{W}",
    "Creature — Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

/-! ### 1. Infect rulings (15442, 15447, 15450, 15460, 15480) & Viridian Corrupter (15454, 15467) -/

#guard
  -- 15447: Ichor Rats ETB pushing both players to 10 poison ends the game in a draw.
  let g0 := givePoisonOnc (givePoisonOnc oncMain me 9) opp 9
  let g1 := Idle.settle (enterPermanent g0 ichorRats me) 40
  g1.over && g1.livingPlayers.isEmpty &&
    (g1.player me).poison == 10 && (g1.player opp).poison == 10

#guard
  -- 15442: Infect combat damage to a planeswalker removes loyalty counters normally (0 poison).
  let g0 := addPermanent oncMain plagueStinger me me
  let g0 := insertObject g0 elspethTirel opp .battlefield (some opp) { counters := #[(.loyalty, 4)] }
  let stingId := (namedPermanent g0 "Plague Stinger").id
  let elspId := (namedPermanent g0 "Elspeth Tirel").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := mustApply g1 me (.declareAttackers #[stingId] (planeswalkers := #[some elspId]))
  let g3 := Idle.settle (skipTo g2 .postcombatMain 40) 20
  (namedPermanent g3 "Elspeth Tirel").status.counterCount .loyalty == 3 &&
    (g3.player opp).poison == 0 && (g3.player opp).life == 20

#guard
  -- 15450: Preventing infect combat damage prevents BOTH poison counters on players and
  -- -1/-1 counters on blocking creatures.
  let g0 := addPermanent (addPermanent (addPermanent oncMain ichorRats me me) plagueStinger me me) grizzlyBears opp opp
  let g0 := withGreenMana (addToHand g0 testFogOnc opp) opp 1
  let ratId := (namedPermanent g0 "Ichor Rats").id
  let stingId := (namedPermanent g0 "Plague Stinger").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := mustApply g1 me (.declareAttackers #[ratId, stingId])
  let g3 := skipToPending g2 .declareBlockers 20
  let g4 := mustApply g3 opp (.declareBlockers #[(bearId, ratId)])
  let g5 := withGreenMana (mustApply g4 me .pass) opp 1
  let fog := handCardNamed g5 opp "Fog ONC"
  let g6 := Idle.settle (mustApply (mustApply g5 opp (.cast fog.id)) opp .pay) 40
  let g7 := Idle.settle (skipTo g6 .postcombatMain 40) 20
  (g7.player opp).poison == 0 &&
    (namedPermanent g7 "Grizzly Bears").status.counterCount .minusOneMinusOne == 0

#guard
  -- 15460: Noncombat damage from a source with infect puts -1/-1 counters on creatures.
  let g0 := addPermanent (addPermanent oncMain ichorRats me me) hillGiant opp opp
  let g0 := withGreenMana (addToHand g0 testBiteOnc me) me 2
  let ratId := (namedPermanent g0 "Ichor Rats").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let bite := handCardNamed g0 me "Rabid Bite ONC"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 me (.cast bite.id)) me (.target (.permanent ratId))) me (.target (.permanent hgId))) me .pay) 40
  let hg := namedPermanent g1 "Hill Giant"
  hg.status.counterCount .minusOneMinusOne == 2 && hg.status.damage == 0

#guard
  -- 15480: Ichorclaw Myr blocked by two creatures triggers ONLY ONCE (+2/+2 -> 3/3, not 5/5).
  let g0 := addPermanent (addPermanent (addPermanent oncMain ichorclawMyr me me) grizzlyBears opp opp) grizzlyBears opp opp
  let myrId := (namedPermanent g0 "Ichorclaw Myr").id
  let oppBears := g0.creaturesControlledBy opp
  let b0 := oppBears[0]!.id
  let b1 := oppBears[1]!.id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := mustApply g1 me (.declareAttackers #[myrId])
  let g3 := skipToPending g2 .declareBlockers 20
  let g4 := Idle.settle (mustApply g3 opp (.declareBlockers #[(b0, myrId), (b1, myrId)])) 40
  let myr := namedPermanent g4 "Ichorclaw Myr"
  g4.power myr == 3 && g4.toughness myr == 3

#guard
  -- 15454 & 15467: Viridian Corrupter enters cleanly when no artifacts exist (15454), and
  -- MUST target your own artifact if no other artifacts exist (15467).
  let gEmpty := Idle.settle (enterPermanent oncMain viridianCorrupter me) 40
  let entersEmptyOk := onBattlefield gEmpty "Viridian Corrupter"
  let gOwn := addPermanent oncMain testPlainEquipOnc me me
  let eqId := (namedPermanent gOwn "Short Sword ONC").id
  let gTrig := stepToTargetOnc (enterPermanent gOwn viridianCorrupter me) 20
  let skipRejected := !(gTrig.apply me (.targets #[])).isOk
  let gRes := Idle.settle (mustApply gTrig me (.target (.permanent eqId))) 40
  entersEmptyOk && skipRejected && !onBattlefield gRes "Short Sword ONC"

/-! ### 2. Grafted Exoskeleton (15446, 15459) -/

#guard
  -- 15459 (a) Re-equipping Grafted Exoskeleton unattaches from first creature and sacrifices it.
  -- 15459 (b) Destroying Grafted Exoskeleton while attached unattaches and sacrifices host.
  -- 15446 (c) If opponent gains control of the host before unattach trigger resolves, it isn't sacrificed.
  let g0 := addPermanent (addPermanent (addPermanent oncMain grizzlyBears me me) hillGiant me me) graftedExoskeleton me me
  let bear := namedPermanent g0 "Grizzly Bears"
  let hgId := (namedPermanent g0 "Hill Giant").id
  let exoId := (namedPermanent g0 "Grafted Exoskeleton").id
  let g0 := Idle.settle (mustApply (mustApply (mustApply (withGreenMana g0 me 2) me (.activate exoId 0)) me (.target (.permanent bear.id))) me .pay) 40
  let equippedStats :=
    g0.power (g0.object! bear.id) == 4 && g0.toughness (g0.object! bear.id) == 4 &&
      g0.hasSimpleKeyword (g0.object! bear.id) (.mechanic .infect)
  -- (a) Re-equip to Hill Giant -> Grizzly Bears is sacrificed.
  let gRe := Idle.settle (mustApply (mustApply (mustApply (withGreenMana g0 me 2) me (.activate exoId 0)) me (.target (.permanent hgId))) me .pay) 40
  let reEquipSac := !onBattlefield gRe "Grizzly Bears" && onBattlefield gRe "Hill Giant"
  -- (b) Destroy Grafted Exoskeleton while attached to Hill Giant -> Hill Giant is sacrificed!
  let gNat := withGreenMana (addToHand gRe testNaturalizeOnc opp) opp 2
  let gNat1 := mustApply gNat me .pass
  let nat := handCardNamed gNat1 opp "Naturalize ONC"
  let gNat2 := Idle.settle (mustApply (mustApply (mustApply gNat1 opp (.cast nat.id)) opp (.target (.permanent exoId))) opp .pay) 40
  let leaveBfSac := !onBattlefield gNat2 "Grafted Exoskeleton" && !onBattlefield gNat2 "Hill Giant"
  -- (c) Opponent steals Hill Giant in response to unattach trigger -> P0 can't sacrifice it (15446).
  let gSteal := withBlueMana (withGreenMana (addToHand (addToHand gRe testNaturalizeOnc opp) testControlMagicOnc opp) opp 2) opp 3
  let gS1 := mustApply gSteal me .pass
  let natS := handCardNamed gS1 opp "Naturalize ONC"
  let gS2 := mustApply (mustApply (mustApply gS1 opp (.cast natS.id)) opp (.target (.permanent exoId))) opp .pay
  -- Let Naturalize resolve -> unattach trigger goes on stack!
  let gS3 := mustApply (mustApply gS2 opp .pass) me .pass
  let gS4 := mustApply gS3 me .pass
  let steal := handCardNamed gS4 opp "Act of Steal ONC"
  let gS5 := Idle.settle (mustApply (mustApply (mustApply gS4 opp (.cast steal.id)) opp (.target (.permanent hgId))) opp .pay) 40
  let stolenSurvives := onBattlefield gS5 "Hill Giant" && gS5.controlledBy (namedPermanent gS5 "Hill Giant") opp
  equippedStats && reEquipSac && leaveBfSac && stolenSurvives

/-! ### 3. Chiss-Goria, Forge Tyrant (affinity + granted affinity + 1-cast limit + no artifact land) -/

#guard
  -- 3 artifacts on board: Chiss-Goria ({6}{R}{R}{R}) costs {3}{R}{R}{R}.
  -- Attacking exiles top 5 (two {4} Golems, one Artifact Land, two Forests):
  -- Artifact Land cannot be played; first Golem gets affinity for artifacts ({4} - 3 = {1});
  -- after casting 1 Golem, the second exiled Golem can NO LONGER be cast this turn!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent oncMain chissGoriaForgeTyrant me me) testPlainEquipOnc me me) testPlainEquipOnc me me) testPlainEquipOnc me me
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest me) forest me) testArtifactLandOnc me) testArtifact4Onc me) testArtifact4Onc me
  let chissId := (namedPermanent g0 "Chiss-Goria, Forge Tyrant").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := Idle.settle (mustApply g1 me (.declareAttackers #[chissId])) 40
  let g3 := skipTo g2 .postcombatMain 40
  let exiledGolems := g3.objects.filter fun o => o.zone == .exile && o.name == "Golem ONC"
  let exiledVault := g3.objects.find? fun o => o.zone == .exile && o.name == "Vault ONC"
  let landBlocked := match exiledVault with
    | some v => !(g3.apply me (.playLand v.id)).isOk
    | none => false
  let gWith1 := withRedMana g3 me 1
  let golem0 := exiledGolems[0]!
  let golem1 := exiledGolems[1]!
  let reducedCostOk := gWith1.playManaCost golem0 (gWith1.baseCard golem0) == ManaCost.ofGeneric 1
  let gCast1 := Idle.settle (mustApply (mustApply gWith1 me (.cast golem0.id)) me .pay) 40
  let secondBlocked := !(withRedMana gCast1 me 4 |>.apply me (.cast golem1.id)).isOk
  exiledGolems.size == 2 && landBlocked && reducedCostOk &&
    onBattlefield gCast1 "Golem ONC" && secondBlocked

#guard
  -- Chiss-Goria face-aware artifact restriction (Halvar, God of Battle // Sword of the Realms):
  -- Exiling Halvar // Sword alongside another artifact keeps the card eligible for its artifact
  -- back face (Sword of the Realms, {1}{W} reduced to {W} by affinity for artifacts), blocks
  -- casting the non-artifact front face (Halvar), and enforces the shared 1-cast limit in both
  -- orders (Sword first blocks Golem; Golem first blocks Sword).
  let g0 := addPermanent (addPermanent oncMain chissGoriaForgeTyrant me me) testPlainEquipOnc me me
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest me) forest me) forest me) testArtifact4Onc me) testHalvarMdfcOnc me
  let chissId := (namedPermanent g0 "Chiss-Goria, Forge Tyrant").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := Idle.settle (mustApply g1 me (.declareAttackers #[chissId])) 40
  let g3 := skipTo g2 .postcombatMain 40
  let exHalvar := g3.objects.find? (fun o => o.zone == .exile && o.name == "Halvar, God of Battle") |>.get!
  let exGolem := g3.objects.find? (fun o => o.zone == .exile && o.name == "Golem ONC") |>.get!
  let gRich := withWhiteMana g3 me 4
  let frontBlocked := !gRich.canCastFrontFace me exHalvar && !(gRich.apply me (.cast exHalvar.id)).isOk
  let g1W := withWhiteMana g3 me 1
  let backAllowed := g1W.canCastBackFace me exHalvar
  -- Direction A: cast Sword of the Realms for {W} (affinity reduces {1}{W} by 1 artifact -> {W}) -> Golem blocked!
  let gSword := Idle.settle (mustApply (mustApply g1W me (.castBackFace exHalvar.id)) me .pay) 40
  let swordEntered := onBattlefield gSword "Sword of the Realms"
  let golemBlockedAfterSword := !(withRedMana gSword me 4 |>.apply me (.cast exGolem.id)).isOk
  -- Direction B: cast Golem first ({4} reduced by 1 artifact -> {3}) -> Sword of the Realms blocked!
  let gGolem := Idle.settle (mustApply (mustApply (withRedMana g3 me 3) me (.cast exGolem.id)) me .pay) 40
  let golemEntered := onBattlefield gGolem "Golem ONC"
  let swordBlockedAfterGolem := !(withWhiteMana gGolem me 4 |>.apply me (.castBackFace exHalvar.id)).isOk
  frontBlocked && backAllowed && swordEntered && golemBlockedAfterSword &&
    golemEntered && swordBlockedAfterGolem

#guard
  -- Non-immediate PlayPermission retains evaluated `maxTotalManaValue?` per face on both
  -- `grantPlayPermToMoved` (`moveZone.grantPlayPerm?`) and `Interpreter/Stack.lean` (`mayCastOrPlay`):
  -- With `maxTotalManaValue? = some (.const 2)` on Halvar (MV 4) // Sword of the Realms (MV 2),
  -- Sword succeeds while Halvar fails even with four white mana available.
  let permSpec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    maxTotalManaValue? := some (.const 2)
  }
  let checkPath (eff : Effect) : Bool :=
    let g0 := addToLibraryTop oncMain testHalvarMdfcOnc me
    let g1 := Idle.settle (g0.applyUnifiedAbility me eff #[] none) 40
    let exHalvar := g1.objects.find? (fun o => o.zone == .exile && o.name == "Halvar, God of Battle") |>.get!
    let perms := g1.playPermissionsFor me exHalvar
    let g4W := withWhiteMana g1 me 4
    let halvarBlocked := !g4W.canCastFrontFace me exHalvar && !(g4W.apply me (.cast exHalvar.id)).isOk
    let swordAllowed := g4W.canCastBackFace me exHalvar
    let gSword := Idle.settle (mustApply (mustApply g4W me (.castBackFace exHalvar.id)) me .pay) 40
    perms.size == 1 && perms[0]!.maxManaValue? == some 2 &&
      halvarBlocked && swordAllowed && onBattlefield gSword "Sword of the Realms"
  -- Path A: `grantPlayPermToMoved` (`moveZone` with `grantPlayPerm?`)
  let effMove : Effect := {
    body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some permSpec }
  }
  -- Path B: `Interpreter/Stack.lean` `mayCastOrPlay` non-immediate `eligible` path
  let effStack : Effect := {
    body := .bind ⟨0⟩ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile {})
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩) permSpec))
  }
  checkPath effMove && checkPath effStack

#guard
  -- Resolution cast preserves distinct split halves (Wear {1}{R} MV 2 // Tear {W} MV 1):
  -- With `maxTotalManaValue? = some (.const 1)`, only Tear (`.splitRight`) qualifies in
  -- `allowedFaces`; casting the left half (`.cast`) is rejected even when a legal artifact
  -- target exists, while `.castSplitRight` casts Tear through the resolution prompt and
  -- destroys the opponent's enchantment.
  let g0 := addPermanent (addPermanent oncMain testPlainEquipOnc opp opp) nornsDecree opp opp
  let g0 := addToLibraryTop g0 wearTear me
  let enchId := (namedPermanent g0 "Norn's Decree").id
  let castNowSpec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := true
    castNow := true
    maxTotalManaValue? := some (.const 1)
  }
  let eff : Effect := {
    body := .bind ⟨0⟩ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile {})
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩) castNowSpec))
  }
  let gPrompt := stepToChoiceOnc (g0.applyUnifiedAbility me eff #[] none) 30
  let wt := gPrompt.objects.find? (fun o => o.zone == .exile && o.name == "Wear") |>.get!
  let allowedRightOnly := match gPrompt.pending with
    | .resolutionChoice p (.castDuringResolution spec) =>
      p == me && spec.allowedFaces == some #[(wt.id, .splitRight)] &&
        (match gPrompt.defaultResolutionCastAction? me spec wt.id with
         | some (.castSplitRight cid) => cid == wt.id
         | _ => false)
    | _ => false
  let leftRejected := !(withRedMana gPrompt me 2 |>.apply me (.cast wt.id)).isOk
  let gCastRight := mustApply gPrompt me (.castSplitRight wt.id)
  let gDone := Idle.settle (mustApply gCastRight me (.target (.permanent enchId))) 40
  allowedRightOnly && leftRejected &&
    !onBattlefield gDone "Norn's Decree" &&
    onBattlefield gDone "Short Sword ONC" &&
    (gDone.objects.any fun o => o.zone == .graveyard me && o.name == "Wear")

#guard
  -- CR 118.9c: Alternative payment costs (Overload {6}{U} on Cyclonic Rift, normal {1}{U} MV 2)
  -- do not change a spell's mana value. Under a paid exile permission capped at MV 2, Cyclonic
  -- Rift qualifies and Overload is offered when seven mana is available.
  let hexBear : CardDef := fromOracle ["Hex Bear ONC", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent oncMain hexBear opp opp) testPlainEquipOnc opp opp) mountain opp opp) grizzlyBears me me
  let g0 := addToLibraryTop g0 cyclonicRift me
  let permSpec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    maxTotalManaValue? := some (.const 2)
  }
  let eff : Effect := {
    body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some permSpec }
  }
  let g1 := Idle.settle (g0.applyUnifiedAbility me eff #[] none) 40
  let exRift := g1.objects.find? (fun o => o.zone == .exile && o.name == "Cyclonic Rift") |>.get!
  let g7U := withBlueMana g1 me 7
  let gProp := mustApply g7U me (.cast exRift.id)
  let overloadOffered := gProp.pending == .chooseAlternativeCast me .overload &&
    (gProp.apply me (.announceAlternativeCast true)).isOk
  let gOver := Idle.settle (mustApply (mustApply gProp me (.announceAlternativeCast true)) me .pay) 40
  overloadOffered &&
    !onBattlefield gOver "Hex Bear ONC" &&
    !onBattlefield gOver "Short Sword ONC" &&
    (gOver.handObjects opp).any (·.name == "Hex Bear ONC") &&
    (gOver.handObjects opp).any (·.name == "Short Sword ONC") &&
    onBattlefield gOver "Mountain" &&
    onBattlefield gOver "Grizzly Bears"

#guard
  -- CR 702.160a / 719.3b: Prototype characteristics (Phyrexian Fleshgorger: normal {7} 7/5,
  -- prototype {1}{B}{B} 3/3) determine the spell's mana value (3, not 7). Under a paid grant
  -- capped at MV 3, only the prototype face is permitted—both during resolution and for later
  -- casting (via both `grantPlayPermToMoved` and `Interpreter/Stack.lean`), even with 7 mana.
  -- (a) Resolution cast (`castNow := true`, paid, MV ≤ 3):
  let castNowSpec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := false
    castNow := true
    maxTotalManaValue? := some (.const 3)
  }
  let effRes : Effect := {
    body := .bind ⟨0⟩ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile {})
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩) castNowSpec))
  }
  let gRes0 := withBlackMana (addToLibraryTop oncMain testPhyrexianFleshgorgerOnc me) me 7
  let gPrompt := stepToChoiceOnc (gRes0.applyUnifiedAbility me effRes #[] none) 30
  let fgRes := gPrompt.objects.find? (fun o => o.zone == .exile && o.name == "Phyrexian Fleshgorger") |>.get!
  let resProtoOnly := match gPrompt.pending with
    | .resolutionChoice p (.castDuringResolution spec) =>
      p == me && spec.allowedFaces == some #[(fgRes.id, .prototyped)] &&
        (match gPrompt.defaultResolutionCastAction? me spec fgRes.id with
         | some (.castPrototyped cid) => cid == fgRes.id
         | _ => false)
    | _ => false
  let resNormalRejected := !(gPrompt.apply me (.cast fgRes.id)).isOk
  let gResCast := Idle.settle (mustApply (mustApply gPrompt me (.castPrototyped fgRes.id)) me .pay) 40
  let resProtoOk :=
    onBattlefield gResCast "Phyrexian Fleshgorger" &&
    (let f := namedPermanent gResCast "Phyrexian Fleshgorger"
     gResCast.power f == 3 && gResCast.toughness f == 3 && (gResCast.colors f).contains .black)
  -- (b) Later casting (non-immediate paid MV ≤ 3 grant on both `grantPlayPermToMoved` and `Stack.lean`):
  let laterSpec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := false
    maxTotalManaValue? := some (.const 3)
  }
  let checkLater (eff : Effect) : Bool :=
    let g0 := addToLibraryTop oncMain testPhyrexianFleshgorgerOnc me
    let g1 := Idle.settle (g0.applyUnifiedAbility me eff #[] none) 40
    let exFg := g1.objects.find? (fun o => o.zone == .exile && o.name == "Phyrexian Fleshgorger") |>.get!
    let perms := g1.playPermissionsFor me exFg
    let g7B := withBlackMana g1 me 7
    let normalRejected := !g7B.canCastFrontFace me exFg && !(g7B.apply me (.cast exFg.id)).isOk
    let protoAllowed := g7B.canCastPrototyped me exFg
    let gProto := Idle.settle (mustApply (mustApply g7B me (.castPrototyped exFg.id)) me .pay) 40
    perms.size == 1 && perms[0]!.maxManaValue? == some 3 &&
      normalRejected && protoAllowed &&
      onBattlefield gProto "Phyrexian Fleshgorger" &&
      (let f := namedPermanent gProto "Phyrexian Fleshgorger"
       gProto.power f == 3 && gProto.toughness f == 3 && (gProto.colors f).contains .black)
  let effMove : Effect := {
    body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some laterSpec }
  }
  let effStack : Effect := {
    body := .bind ⟨0⟩ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile {})
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩) laterSpec))
  }
  resProtoOnly && resNormalRejected && resProtoOk &&
    checkLater effMove && checkLater effStack

#guard
  -- CR 702.37a / 708.2a: Under a paid exile grant capped at MV ≤ 3 (or restricted to non-green
  -- spells), Krosan Colossus ({6}{G}{G}{G}, MV 9, Morph {6}{G}{G}) qualifies ONLY face down
  -- (colorless 2/2 creature spell, MV 0). Even with 9 green mana on an empty main phase,
  -- `CastSpell` must preserve the face-down permission and require face-down casting:
  -- declining Morph is rejected (cannot bypass MV ≤ 3 or color filter to cast the 9/9),
  -- while accepting Morph casts a face-down 2/2 creature for {3} and leaves 6 green mana.
  let laterMv3Spec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := false
    maxTotalManaValue? := some (.const 3)
  }
  let checkMorphOnlyGrant (eff : Effect) (expectMaxMv? : Option Nat) : Bool :=
    let g0 := addToLibraryTop oncMain krosanColossus me
    let g1 := Idle.settle (g0.applyUnifiedAbility me eff #[] none) 40
    let exCol := g1.objects.find? (fun o => o.zone == .exile && o.name == "Krosan Colossus") |>.get!
    let g9G := withGreenMana g1 me 9
    let queriesOk := !g9G.canCastFrontFace me exCol && g9G.canCastMorphFaceDown me exCol
    let gProp := mustApply g9G me (.cast exCol.id)
    let propOk :=
      gProp.pending == .chooseAlternativeCast me .morph &&
      gProp.proposedSpell.any (fun pr =>
        pr.mustCastFaceDown &&
        pr.maxCastManaValue? == expectMaxMv? &&
        pr.origPerm.any (fun pm => pm.maxManaValue? == expectMaxMv?))
    let declineRejected := !(gProp.apply me (.announceAlternativeCast false)).isOk
    let agentAccepts := match Agent.choose gProp me with
      | some (.announceAlternativeCast true) => true
      | _ => false
    let gAcc := mustApply gProp me (.announceAlternativeCast true)
    let gDone := Idle.settle (mustApply gAcc me .pay) 40
    let fdCreatures := gDone.battlefield.filter fun o =>
      gDone.controlledBy o me && o.status.faceDown && gDone.isCreature o
    let poolLeft := (gDone.player me).manaPool.units.size
    queriesOk && propOk && declineRejected && agentAccepts &&
      fdCreatures.size == 1 &&
      gDone.name fdCreatures[0]! == "" &&
      fdCreatures[0]!.printed.name == "Krosan Colossus" &&
      !(gDone.battlefield.any fun o => !o.status.faceDown && o.name == "Krosan Colossus") &&
      gDone.power fdCreatures[0]! == 2 &&
      gDone.toughness fdCreatures[0]! == 2 &&
      gDone.colors fdCreatures[0]! == ColorSet.empty &&
      poolLeft == 6
  let effMoveMv3 : Effect := {
    body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some laterMv3Spec }
  }
  let effStackMv3 : Effect := {
    body := .bind ⟨0⟩ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile {})
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩) laterMv3Spec))
  }
  let nonGreenSpec : GrantPlayPermSpec := {
    duration := .untilEndOfTurn
    landsAllowed := false
    freeCast := false
    filter? := some (.not (.hasColor (.literal .green)))
  }
  let effMoveNonGreen : Effect := {
    body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some nonGreenSpec }
  }
  checkMorphOnlyGrant effMoveMv3 (some 3) &&
    checkMorphOnlyGrant effStackMv3 (some 3) &&
    checkMorphOnlyGrant effMoveNonGreen none

/-! ### 4. Call the Coppercoats (15439, 15448, 15474) -/

#guard
  -- 3-player game: Opp1 has 2 creatures, Opp2 has 1 creature.
  -- Targeting both opponents costs {2}{W} + {1}{W} = {3}{W}{W} while MV remains 3 (15474),
  -- creating 3 Human Soldier tokens. If Opp1 gains hexproof before resolution, only Opp2's
  -- 1 creature is counted (15439).
  let g0 := addPermanent (addPermanent (addPermanent onc3p grizzlyBears opp opp) hillGiant opp opp) grizzlyBears opp2 opp2
  let g0 := withWhiteMana (addToHand g0 callTheCoppercoats me) me 5
  let call := handCardNamed g0 me "Call the Coppercoats"
  let gProp := mustApply (mustApply g0 me (.cast call.id)) me (.targets #[.player opp, .player opp2])
  let stackSpell := gProp.objects.find? (fun o => o.zone == .stack && o.name == "Call the Coppercoats") |>.get!
  let mvUnchanged := gProp.objectManaValue stackSpell == 3
  let gBoth := Idle.settle (mustApply gProp me .pay) 60
  let bothCount := (gBoth.creaturesControlledBy me).size == 3
  -- Illegalize opp via hexproof in response -> only opp2's 1 creature counted (15439).
  let gHex0 := withWhiteMana (addToHand gProp testGiveHexproofPlayerOnc opp) opp 1
  let gHex1 := mustApply (mustApply gHex0 me .pay) me .pass
  let veil := handCardNamed gHex1 opp "Aegis Veil ONC"
  let gHex2 := Idle.settle (mustApply (mustApply gHex1 opp (.cast veil.id)) opp .pay) 60
  let illegalSkipped := (gHex2.creaturesControlledBy me).size == 1
  -- Free-cast permission with 2 targets STILL requires paying Strive {1}{W} (15448)!
  let gFree0 := addToHand onc3p callTheCoppercoats me
  let freeCard := handCardNamed gFree0 me "Call the Coppercoats"
  let gFree1 := gFree0.createEffect (.playPermission freeCard.id { player := me, withoutManaCost := true, landsAllowed := false })
  let gFreeProp := mustApply (mustApply gFree1 me (.cast freeCard.id)) me (.targets #[.player opp, .player opp2])
  let striveCostReq := gFreeProp.proposedSpell.map (·.cost) == some { symbols := #[.generic 1, .colored .white] }
  let canPayStrive := ((withWhiteMana gFreeProp me 2).apply me .pay).isOk
  mvUnchanged && bothCount && illegalSkipped && striveCostReq && canPayStrive

/-! ### 5. Geth's Summons (0 corrupted opponents + cast-time poison lock-in) -/

#guard
  -- 3-player: Opp1 has 3 poison + Craw Wurm in GY; Opp2 has 2 poison + Hill Giant in GY;
  -- P0 has Grizzly Bears in GY.
  -- (a) With 0 corrupted opponents, Geth's Summons cleanly returns Grizzly Bears.
  let gNoPois := withBlackMana (addToHand (addToGraveyard oncMain grizzlyBears me) gethsSummons me) me 4
  let gs0 := handCardNamed gNoPois me "Geth's Summons"
  let bearGy0 := graveyardCard gNoPois me "Grizzly Bears"
  let gRes0 := Idle.settle (mustApply (mustApply (mustApply gNoPois me (.cast gs0.id)) me (.targets #[.card bearGy0.id])) me .pay) 40
  let zeroCorrOk := onBattlefield gRes0 "Grizzly Bears"
  -- (b) With Opp1 corrupted (3 poison) and Opp2 at 2 poison, cast targeting Grizzly Bears + Craw Wurm.
  -- Even if Opp2 gains a 3rd poison counter in response, Geth's Summons still resolves with its
  -- cast-time slots and returns both Grizzly Bears and Craw Wurm under P0's control!
  let g3 := givePoisonOnc (givePoisonOnc onc3p opp 3) opp2 2
  let g3 := addToGraveyard (addToGraveyard (addToGraveyard g3 grizzlyBears me) crawWurm opp) hillGiant opp2
  let g3 := withBlackMana (addToHand g3 gethsSummons me) me 4
  let gs3 := handCardNamed g3 me "Geth's Summons"
  let bGy := graveyardCard g3 me "Grizzly Bears"
  let wGy := graveyardCard g3 opp "Craw Wurm"
  let gCast := mustApply (mustApply (mustApply (mustApply g3 me (.cast gs3.id)) me (.targets #[.card bGy.id])) me (.targets #[.card wGy.id])) me .pay
  let gWithResp := givePoisonOnc gCast opp2 1
  let gRes3 := Idle.settle gWithResp 60
  zeroCorrOk &&
    onBattlefield gRes3 "Grizzly Bears" &&
    onBattlefield gRes3 "Craw Wurm" &&
    gRes3.controlledBy (namedPermanent gRes3 "Craw Wurm") me &&
    !onBattlefield gRes3 "Hill Giant"

/-! ### 6. Glissa's Retriever (15438, 15485) -/

#guard
  -- 15438: Can't be blocked by 2/2, CAN be blocked by 3/3, and shrinking the 3/3 to 1/3
  -- after blocking does NOT make Glissa's Retriever unblocked.
  let g0 := addPermanent (addPermanent (addPermanent oncMain glissasRetriever me me) grizzlyBears opp opp) hillGiant opp opp
  let retId := (namedPermanent g0 "Glissa's Retriever").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := skipToPending (mustApply g1 me (.declareAttackers #[retId])) .declareBlockers 20
  let bearBlockRejected := !(g2.apply opp (.declareBlockers #[(bearId, retId)])).isOk
  let g3 := withBlueMana (addToHand (mustApply g2 opp (.declareBlockers #[(hgId, retId)])) testShrinkOnc me) me 1
  let sh := handCardNamed g3 me "Shrink ONC"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 me (.cast sh.id)) me (.target (.permanent hgId))) me .pay) 40
  let stillBlocked := (namedPermanent g4 "Glissa's Retriever").status.blocked
  bearBlockRejected && stillBlocked

#guard
  -- 15485: When Glissa's Retriever dies with 1 corrupted opponent, dies trigger exiles it and
  -- queues a reflexive trigger returning up to 1 card from graveyard to hand; if exiled from GY
  -- in response to the dies trigger, reflexive trigger does NOT fire.
  let g0 := givePoisonOnc (addPermanent (addToGraveyard oncMain shock me) glissasRetriever me me) opp 3
  let retId := (namedPermanent g0 "Glissa's Retriever").id
  let shockGy := graveyardCard g0 me "Shock"
  let gDied := (g0.destroyPermanent (g0.object! retId)).receivePriority me
  -- Resolve dies trigger -> exiles Retriever -> reflexive trigger prompts for target!
  let gRefl := stepToTargetOnc gDied 20
  let gDone := Idle.settle (mustApply gRefl me (.targets #[.card shockGy.id])) 40
  let reflReturned :=
    (gDone.objects.any fun o => o.name == "Glissa's Retriever" && o.zone == .exile) &&
    (gDone.handObjects me).any (fun o => o.name == "Shock")
  -- Response: opponent exiles Glissa's Retriever from GY before dies trigger resolves -> no reflexive trigger.
  let gResp0 := withBlackMana (addToHand gDied testExileGyOnc opp) opp 1
  let retGy := graveyardCard gResp0 me "Glissa's Retriever"
  let gResp1 := mustApply gResp0 me .pass
  let purge := handCardNamed gResp1 opp "Grave Purge ONC"
  let gResp2 := Idle.settle (mustApply (mustApply (mustApply gResp1 opp (.cast purge.id)) opp (.target (.card retGy.id))) opp .pay) 40
  let noReturnWhenRemoved := !(gResp2.handObjects me).any (fun o => o.name == "Shock")
  reflReturned && noReturnWhenRemoved

/-! ### 7. Goldwardens' Gambit (15484) -/

#guard
  -- 15484: Creates five 2/2 red Rebel tokens with haste until EOT, and lets you attach at most
  -- one distinct Equipment you control per token simultaneously (cannot reuse 1 Equipment twice).
  let g0 := addPermanent (addPermanent oncMain testPlainEquipOnc me me) testPlainEquipOnc me me
  let g0 := withRedMana (addToHand g0 goldwardensGambit me) me 6 -- {6}{R}{R} minus 2 Equipment affinity = {4}{R}{R}
  let gambit := handCardNamed g0 me "Goldwardens' Gambit"
  let g1 := stepToChoiceOnc (mustApply (mustApply g0 me (.cast gambit.id)) me .pay) 30
  let eqs := g1.battlefield.filter (fun o => o.name == "Short Sword ONC")
  let e0 := eqs[0]!.id
  let e1 := eqs[1]!.id
  -- Token 0 gets e0; Token 1 prompt should ONLY offer e1 (NOT e0 again!).
  let g2 := stepToChoiceOnc (mustApply g1 me (.choosePermanents #[e0])) 20
  let cands2 := match g2.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let noReuse := !cands2.contains e0 && cands2.contains e1
  let g3 := Idle.settle (mustApply g2 me (.choosePermanents #[e1])) 40
  let rebels := g3.battlefield.filter fun o => g3.controlledBy o me && g3.hasSubtype o .rebel
  let attachedRebels := rebels.filter fun r =>
    g3.battlefield.any fun eq => eq.name == "Short Sword ONC" && eq.attachedTo == some r.id
  noReuse && rebels.size == 5 &&
    rebels.all (fun r => g3.hasSimpleKeyword r .haste) &&
    attachedRebels.size == 2

/-! ### 8. Synthesis Pod (15456, 15458, 15476, 15479) -/

#guard
  -- 15479 & 15476 & 15458: Exile Blaze ONC (X=2 -> stack MV 3) from stack as cost;
  -- Blaze remains in exile (15476); opponent's library has MV 1, MV 2, and MV 4 sorcery ->
  -- Synthesis Pod skips MV 1/2, exiles MV 4 sorcery (1+3=4), shuffles library, and lets P0 cast
  -- the sorcery immediately during resolution ignoring timing rules (15458)!
  let g0 := addPermanent oncMain synthesisPod me me
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 testMv4SorceryOnc opp) grizzlyBears opp) shock opp
  let g0 := withRedMana (addToHand g0 testXBurnOnc me) me 4
  let podId := (namedPermanent g0 "Synthesis Pod").id
  let blaze := handCardNamed g0 me "Blaze ONC"
  -- Can't activate Synthesis Pod with no spell on the stack (15479).
  let noStackRejected := !(g0.apply me (.activate podId 0)).isOk
  -- Cast Blaze with X=2 (cost {2}{R}, stack MV = 3), keep priority, activate Synthesis Pod paying {1} + 2 life.
  let gStack := mustApply (mustApply (mustApply (mustApply g0 me (.cast blaze.id)) me (.chooseX 2)) me (.target (.player opp))) me .pay
  let stackBlaze := gStack.objects.find? (fun o => o.zone == .stack && o.name == "Blaze ONC") |>.get!
  let gAct1 := mustApply (mustApply gStack me (.activate podId 0)) me (.target (.player opp))
  -- Accept paying 2 life for {U/P}, then pay {1} + exile Blaze from stack.
  let gAct2 := mustApply gAct1 me .accept
  let gAct3 := mustApply gAct2 me .pay
  let gAct4 := if gAct3.pending == .none then gAct3 else mustApply gAct3 me (.choosePermanents #[stackBlaze.id])
  let gCastPrompt := stepToChoiceOnc gAct4 30
  let exInsight := gCastPrompt.objects.find? (fun o => o.zone == .exile && o.name == "Insight ONC") |>.get!
  let handBefore := (gCastPrompt.player me).hand.size
  let gRes := Idle.settle (mustApply gCastPrompt me (.cast exInsight.id)) 40
  noStackRejected &&
    (gRes.objects.any fun o => o.name == "Blaze ONC" && o.zone == .exile) &&
    (gRes.player me).life == 18 &&
    (gRes.player me).hand.size == handBefore + 2

#guard
  -- 15456: Mandatory additional cost (discard a card) must still be paid when casting without
  -- paying mana cost via Synthesis Pod; with empty hand, casting is rejected!
  let g0 := addPermanent oncMain synthesisPod me me
  let g0 := addToLibraryTop g0 testDiscardCostSorceryOnc opp
  let g0 := withRedMana (addToHand g0 shock me) me 2
  let podId := (namedPermanent g0 "Synthesis Pod").id
  let sh := handCardNamed g0 me "Shock"
  let gStack := mustApply (mustApply (mustApply g0 me (.cast sh.id)) me (.target (.player opp))) me .pay
  let stackSh := gStack.objects.find? (fun o => o.zone == .stack && o.name == "Shock") |>.get!
  let gAct0 := mustApply (mustApply (mustApply (mustApply gStack me (.activate podId 0)) me (.target (.player opp))) me .accept) me .pay
  let gAct := if gAct0.pending == .none then gAct0 else mustApply gAct0 me (.choosePermanents #[stackSh.id])
  -- With empty hand, mandatory discard cannot be paid, so Torment ONC stays in exile!
  let gDone := Idle.settle gAct 40
  (gDone.objects.any fun o => o.name == "Torment ONC" && o.zone == .exile)

/-! ### 9. Norn's Decree (15437) & Roar of Resistance (15465) -/

#guard
  -- Norn's Decree trigger 1: opponent's two creatures deal combat damage to P0 ->
  -- OPPONENT (not P0!) gets exactly 1 poison counter.
  let g0 := addPermanent (addPermanent (addPermanent oncMain nornsDecree me me) grizzlyBears opp opp) grizzlyBears opp opp
  let gOppTurn := skipToPending (skipTo g0 .end 20) .declareAttackers 60
  let oppIds := (gOppTurn.creaturesControlledBy opp).map (·.id)
  let g1 := Idle.settle (skipTo (mustApply gOppTurn opp (.declareAttackers oppIds)) .postcombatMain 40) 20
  (g1.player opp).poison == 1 && (g1.player me).poison == 0

#guard
  -- Norn's Decree trigger 1 captures the damaging opponent when combat damage is dealt:
  -- In 3-player, Opponent A (opp) hits P0 with two creatures; before Norn's Decree resolves,
  -- Opponent B (opp2) gains control of one (or both) of those creatures. Only A gets 1 poison
  -- counter; B gets 0 poison counters.
  let g0 := addPermanent (addPermanent (addPermanent onc3p nornsDecree me me) grizzlyBears opp opp) hillGiant opp opp
  let g0 := addToHand (addToHand g0 testControlMagicOnc opp2) testControlMagicOnc opp2
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let gAtk := skipToPending (skipTo g0 .end 20) .declareAttackers 80
  let gDecl := mustApply gAtk opp (.declareAttackers #[bearId, hgId] (each := #[some me, some me]))
  let gDmg := skipTo gDecl .combatDamage 40
  let oneTrigger := gDmg.stack.size == 1
  -- Priority starts with active player (opp); pass to opp2 with blue mana to steal in response.
  let gOpp2Prio := withBlueMana (mustApply gDmg opp .pass) opp2 6
  let steals := (gOpp2Prio.handObjects opp2).filter (·.name == "Act of Steal ONC")
  let steal0 := steals[0]!
  let steal1 := steals[1]!
  -- (a) B steals Hill Giant (1 of 2 creatures) in response -> only A gets 1 poison, B gets 0!
  let gOne := Idle.settle (mustApply (mustApply (mustApply gOpp2Prio opp2 (.cast steal0.id)) opp2 (.target (.permanent hgId))) opp2 .pay) 60
  let oneStealOk :=
    (gOne.player opp).poison == 1 &&
    (gOne.player opp2).poison == 0 &&
    (gOne.player me).poison == 0 &&
    gOne.controlledBy (namedPermanent gOne "Hill Giant") opp2
  -- (b) B steals BOTH Hill Giant and Grizzly Bears in response -> still only A gets 1 poison, B gets 0!
  let gStealFirst := mustApply (mustApply (mustApply gOpp2Prio opp2 (.cast steal0.id)) opp2 (.target (.permanent hgId))) opp2 .pay
  let gBoth := Idle.settle (mustApply (mustApply (mustApply gStealFirst opp2 (.cast steal1.id)) opp2 (.target (.permanent bearId))) opp2 .pay) 60
  let bothStealOk :=
    (gBoth.player opp).poison == 1 &&
    (gBoth.player opp2).poison == 0 &&
    (gBoth.player me).poison == 0 &&
    gBoth.controlledBy (namedPermanent gBoth "Hill Giant") opp2 &&
    gBoth.controlledBy (namedPermanent gBoth "Grizzly Bears") opp2
  oneTrigger && oneStealOk && bothStealOk

#guard
  -- 15437: Norn's Decree trigger 2 in 3-player:
  -- Attacking a poisoned player (1+ poison) draws attacking player a card;
  -- attacking a 0-poison player OR attacking only a planeswalker of a poisoned player does NOT trigger.
  let g0 := givePoisonOnc (addPermanent (addPermanent onc3p nornsDecree opp2 opp2) grizzlyBears me me) opp 1
  let g0 := insertObject g0 elspethTirel opp .battlefield (some opp) { counters := #[(.loyalty, 4)] }
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let elspId := (namedPermanent g0 "Elspeth Tirel").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let handBefore := (gAtk.player me).hand.size
  -- Attacking opp (poisoned) draws 1 card for P0 (even though opp2 controls Norn's Decree!).
  let gHit := Idle.settle (mustApply gAtk me (.declareAttackers #[bearId] (each := #[some opp]))) 40
  -- Attacking opp2 (0 poison) does NOT draw.
  let gMiss := Idle.settle (mustApply gAtk me (.declareAttackers #[bearId] (each := #[some opp2]))) 40
  -- Attacking opp's planeswalker (not opp) does NOT draw.
  let gPw := Idle.settle (mustApply gAtk me (.declareAttackers #[bearId] (each := #[some opp]) (planeswalkers := #[some elspId]))) 40
  (gHit.player me).hand.size == handBefore + 1 &&
    (gMiss.player me).hand.size == handBefore &&
    (gPw.player me).hand.size == handBefore

#guard
  -- 15465: Roar of Resistance triggers when OPP1 attacks in 3-player; paying {1}{R} gives +2/+0
  -- to OPP1's creature attacking OPP2 (P0's opponent), NOT to OPP1's creature attacking P0!
  let g0 := addPermanent (addPermanent (addPermanent onc3p roarOfResistance me me) grizzlyBears opp opp) hillGiant opp opp
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let gAtk := skipToPending (skipTo g0 .end 20) .declareAttackers 80
  -- Opp1 attacks P0 with Grizzly Bears and Opp2 with Hill Giant.
  let gTrig := withRedMana (stepToChoiceOnc (mustApply gAtk opp (.declareAttackers #[bearId, hgId] (each := #[some me, some opp2]))) 30) me 2
  let gPaid := Idle.settle (mustApply gTrig me .accept) 40
  let bear := namedPermanent gPaid "Grizzly Bears"
  let hg := namedPermanent gPaid "Hill Giant"
  gPaid.power bear == 2 && gPaid.power hg == 5

/-! ### 10. Neyali, Suns' Vanguard (15463, 15471, 15472, 15475, 15481) & Ixhel, Scion of Atraxa (15462, 15486) -/

#guard
  -- 15471, 15475, 15463, 15481, 15472: Neyali exiles face up when 2 tokens attack opp (once, not
  -- twice), does NOT trigger when attacking only a planeswalker, exiled sorcery obeys sorcery
  -- timing (15463), and remains playable after Neyali leaves and tokens leave/later turn if you
  -- attack with a token again (15472, 15481)!
  let g0 := addPermanent (addPermanent (addPermanent oncMain neyaliSunsVanguard me me)
    (creature "Soldier" ManaCost.empty #[.soldier] 1 1 (isToken := true)) me me)
    (creature "Soldier" ManaCost.empty #[.soldier] 1 1 (isToken := true)) me me
  let soldiers := g0.battlefield.filter fun o => g0.controlledBy o me && g0.hasSubtype o .soldier
  let t1 := soldiers[0]!
  let t2 := soldiers[1]!
  let g0 := insertObject g0 elspethTirel opp .battlefield (some opp) { counters := #[(.loyalty, 4)] }
  let g0 := addToLibraryTop (addToLibraryTop g0 plains me) testMv4SorceryOnc me
  let elspId := (namedPermanent g0 "Elspeth Tirel").id
  let gAtk := skipToPending g0 .declareAttackers 30
  -- Attacking only planeswalker does NOT trigger Neyali (15475).
  let gPw := Idle.settle (mustApply gAtk me (.declareAttackers #[t1.id] (planeswalkers := #[some elspId]))) 40
  let pwNoExile := !(gPw.objects.any fun o => o.zone == .exile && o.name == "Insight ONC")
  -- Attacking opp with BOTH tokens triggers once (exiling 1 card, face up, 15471) and grants double strike.
  let gHit := Idle.settle (mustApply gAtk me (.declareAttackers #[t1.id, t2.id])) 40
  let exiledOpt := gHit.objects.find? fun o => o.zone == .exile && o.name == "Insight ONC"
  let faceUpOne := exiledOpt.any (fun o => !o.status.faceDown) &&
    (gHit.objects.filter (fun o => o.zone == .exile)).size == 1
  let hasDoubleStrike := gHit.hasSimpleKeyword (gHit.object! t1.id) .doubleStrike
  -- Sorcery timing enforced during combat (15463).
  let sorceryBlockedInCombat := match exiledOpt with
    | some ex => !((withBlueMana gHit me 4).apply me (.cast ex.id)).isOk
    | none => false
  -- Destroy Neyali and both tokens, advance to postcombatMain -> STILL castable this turn (15481)!
  let neyId := (namedPermanent gHit "Neyali, Suns' Vanguard").id
  let gPost := skipTo (Idle.settle (((gHit.destroyPermanent (gHit.object! neyId)).destroyPermanent (gHit.object! t1.id)).destroyPermanent (gHit.object! t2.id)) 30) .postcombatMain 40
  let castAfterLeave := match exiledOpt with
    | some ex => ((withBlueMana gPost me 4).apply me (.cast ex.id)).isOk
    | none => false
  pwNoExile && faceUpOne && hasDoubleStrike && sorceryBlockedInCombat && castAfterLeave

#guard
  -- 15462 & 15486: Ixhel exiles top card of corrupted opponent's library face down at end step;
  -- even after Ixhel leaves the battlefield, P0 can cast it during P0's main phase spending mana
  -- of any color (e.g. red mana for a blue sorcery), and cannot cast it at instant speed (15462).
  let g0 := givePoisonOnc (addPermanent oncMain ixhelScionOfAtraxa me me) opp 3
  let g0 := addToLibraryTop g0 testMv4SorceryOnc opp
  let gEnd := Idle.settle (skipTo g0 .end 40) 40
  let exCard := gEnd.objects.find? (fun o => o.zone == .exile && o.name == "Insight ONC") |>.get!
  let isFaceDown := exCard.status.faceDown
  -- Cannot cast exiled sorcery during end step (15462).
  let endStepBlocked := !((withRedMana gEnd me 4).apply me (.cast exCard.id)).isOk
  -- Remove Ixhel, advance to P0's next precombatMain (Turn 3), cast blue sorcery spending ONLY red mana (15486)!
  let ixId := (namedPermanent gEnd "Ixhel, Scion of Atraxa").id
  let gNext := skipTo (skipTo (skipTo (Idle.settle (gEnd.destroyPermanent (gEnd.object! ixId)) 20) .precombatMain 60) .end 60) .precombatMain 60
  let gCast := Idle.settle (mustApply (mustApply (withRedMana gNext me 4) me (.cast exCard.id)) me .pay) 40
  isFaceDown && endStepBlocked && !onBattlefield gNext "Ixhel, Scion of Atraxa" &&
    (gCast.objects.any fun o => o.name == "Insight ONC" && o.zone == .graveyard opp)

/-! ### 11. Harmonious Archon (15441, 15444, 15449) & Prava of the Steel Legion (15445, 15470) -/

#guard
  -- 15449, 15444, 15441: Harmonious Archon makes non-Archons (including crewed 5/5 Vehicle) 3/3,
  -- leaves itself 4/5, is overwritten by a later base-2/2 effect (15444), and makes 3 damage on
  -- a 4/4 immediately lethal upon entering (15441).
  let g0 := addPermanent (addPermanent (addPermanent oncMain testBase44Onc me me) testVehicleOnc me me) grizzlyBears me me
  let g0 := withWhiteMana (addToHand g0 testSet22Onc me) me 2
  let giId := (namedPermanent g0 "Hill Giant ONC").id
  let vehId := (namedPermanent g0 "Cruiser ONC").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- Mark 3 damage on the 4/4 Giant (nonlethal as a 4/4).
  let gDmg := g0.dealDamageToPermanent (g0.object! giId) 3
  -- Enter Harmonious Archon -> 4/4 Giant becomes 3/3 with 3 damage -> dies to SBA (15441)!
  let gArch := Idle.settle (enterPermanent gDmg harmoniousArchon me) 40
  let giantDied := !onBattlefield gArch "Hill Giant ONC"
  let archon := namedPermanent gArch "Harmonious Archon"
  let archonIs45 := gArch.power archon == 4 && gArch.toughness archon == 5
  -- Crew 5/5 Cruiser ONC -> becomes 3/3 because crewing does not set P/T (15449)!
  let gCrew0 := mustApply gArch me (.activate vehId 0)
  let gCrew := Idle.settle (if gCrew0.pending == .none then gCrew0 else mustApply gCrew0 me (.choosePermanents #[bearId])) 40
  let veh := namedPermanent gCrew "Cruiser ONC"
  let crewedIs33 := gCrew.isCreature veh && gCrew.power veh == 3 && gCrew.toughness veh == 3
  -- Cast Humble ONC (later timestamp base 2/2) on Grizzly Bears -> overwrites Archon's 3/3 (15444)!
  let gCrewMana := withWhiteMana gCrew me 2
  let hum := handCardNamed gCrewMana me "Humble ONC"
  let gHum := Idle.settle (mustApply (mustApply (mustApply gCrewMana me (.cast hum.id)) me (.target (.permanent bearId))) me .pay) 40
  let bearAfter := namedPermanent gHum "Grizzly Bears"
  let laterOverwrites := gHum.power bearAfter == 2 && gHum.toughness bearAfter == 2
  giantDied && archonIs45 && crewedIs33 && laterOverwrites

#guard
  -- 15470 & 15445: Prava gives creature tokens +1/+4 on your turn (surviving 3 damage through
  -- cleanup step, 15470), whereas if Prava leaves mid-turn the 3 damage kills the 1/1 token (15445).
  let g0 := addPermanent oncMain pravaOfTheSteelLegion me me
  let (g0, tok) := g0.createToken me (creature "Soldier" ManaCost.empty #[.soldier] 1 1 (isToken := true))
  let gDmg := g0.dealDamageToPermanent (g0.object! tok.id) 3
  let buffedOnTurn := gDmg.power (gDmg.object! tok.id) == 2 && gDmg.toughness (gDmg.object! tok.id) == 5
  -- Advance to opponent's untap step: token survived cleanup with damage cleared (15470)!
  let gNext := skipTo gDmg .upkeep 60
  let survivedCleanup := (gNext.findObject? tok.id).any (fun o => o.isOnBattlefield && o.status.damage == 0 && gNext.toughness o == 1)
  -- If Prava is destroyed during P0's turn while token has 3 damage -> token dies to SBA (15445)!
  let pravaId := (namedPermanent gDmg "Prava of the Steel Legion").id
  let gLeft := Idle.settle ((gDmg.destroyPermanent (gDmg.object! pravaId)).receivePriority me) 30
  let diedWhenPravaLeft := (gLeft.findObject? tok.id).isNone
  buffedOnTurn && survivedCleanup && diedWhenPravaLeft

/-! ### 12. Phyresis Outbreak (15468), Wurmquake (15473, 15482), Mirage Mockery (15452, 15457, 15477), Hate Mirage (15443, 15451, 15453) -/

#guard
  -- 15468: Phyresis Outbreak gives each opponent 1 poison first, then gives Opp1's creatures
  -- -1/-1 (0->1 poison) and Opp2's creatures -3/-3 (2->3 poison), locked in at resolution even if
  -- Opp1 gets another poison counter later that turn!
  let g0 := givePoisonOnc (addPermanent (addPermanent onc3p hillGiant opp opp) crawWurm opp2 opp2) opp2 2
  let g0 := withBlackMana (addToHand (addToHand g0 phyresisOutbreak me) testGive1PoisonOnc me) me 4
  let po := handCardNamed g0 me "Phyresis Outbreak"
  let g1 := Idle.settle (mustApply (mustApply g0 me (.cast po.id)) me .pay) 50
  let hg1 := namedPermanent g1 "Hill Giant"
  let cw1 := namedPermanent g1 "Craw Wurm"
  let afterOutbreak :=
    (g1.player opp).poison == 1 && (g1.player opp2).poison == 3 &&
    g1.power hg1 == 2 && g1.toughness hg1 == 2 &&
    g1.power cw1 == 3 && g1.toughness cw1 == 1
  -- Give Opp1 another poison counter later this turn -> Hill Giant STAYS 2/2 (locked in, 15468)!
  let vp := handCardNamed g1 me "Venom Pin ONC"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 me (.cast vp.id)) me (.target (.player opp))) me .pay) 40
  let hg2 := namedPermanent g2 "Hill Giant"
  afterOutbreak && (g2.player opp).poison == 2 && g2.power hg2 == 2 && g2.toughness hg2 == 2

#guard
  -- 15482 & 15473: Wurmquake normal cast makes 6/6 Wurms (7/7 under Thalia tax); with 2 corrupted
  -- opponents, creates first Wurm BEFORE the 2 Corrupted Wurms (which enter simultaneously).
  let g0 := givePoisonOnc (givePoisonOnc onc3p opp 3) opp2 3
  let g0 := withGreenMana (addToHand g0 wurmquake me) me 6
  let wq := handCardNamed g0 me "Wurmquake"
  let evStart := g0.events.size
  let g1 := Idle.settle (mustApply (mustApply g0 me (.cast wq.id)) me .pay) 60
  let wurms := g1.battlefield.filter fun o => g1.controlledBy o me && g1.hasSubtype o .wurm
  let createdBatches := (g1.events.extract evStart g1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.created snap _)) =>
      if snap.subtypes.contains .wurm then some e.batch else none
    | _ => none
  -- First Wurm in its own earlier batch; Corrupted Wurms 2 & 3 share the same batch!
  let sequentialThenSimul :=
    createdBatches.size == 3 &&
    createdBatches[0]! != createdBatches[1]! &&
    createdBatches[1]! == createdBatches[2]!
  -- Under Thalia tax (+{1}), spending 7 mana makes 7/7 Wurm (15482).
  let gTax0 := withGreenMana (addToHand (addPermanent oncMain testTaxOnc opp opp) wurmquake me) me 7
  let wqT := handCardNamed gTax0 me "Wurmquake"
  let gTax1 := Idle.settle (mustApply (mustApply gTax0 me (.cast wqT.id)) me .pay) 40
  let wTax := (gTax1.battlefield.filter fun o => gTax1.hasSubtype o .wurm)[0]!
  wurms.size == 3 &&
    wurms.all (fun w => g1.power w == 6 && g1.toughness w == 6 && g1.hasSimpleKeyword w .trample && g1.hasKeyword w (fun | .toxic 1 => true | _ => false)) &&
    sequentialThenSimul && gTax1.power wTax == 7 && gTax1.toughness wTax == 7

#guard
  -- 15457 & 15477: Mirage Mockery entwined creates artifact-creature token FIRST, then
  -- nonartifact-creature token SECOND (sequential, NOT simultaneous), without copying +1/+1 counters.
  let g0 := addPermanent (addPermanent oncMain testArtifactBearOnc me me) hillGiant me me
  let myrId := (namedPermanent g0 "Myr Bear ONC").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g0 := g0.record (GameEvent.counters g0.turnNumber (some me) (g0.snapshot (g0.object! myrId)) .plusOnePlusOne 2 (cause := .gameRule .staticAbility))
  let g0 := withBlueMana (addToHand g0 mirageMockery me) me 6
  let mm := handCardNamed g0 me "Mirage Mockery"
  let evStart := g0.events.size
  let g1 := mustApply (mustApply g0 me (.cast mm.id)) me .accept -- Entwine!
  let g2 := mustApply (mustApply (mustApply g1 me (.target (.permanent myrId))) me (.target (.permanent hgId))) me .pay
  let g3 := Idle.settle g2 40
  let createdOrder := (g3.events.extract evStart g3.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.created snap _)) => some (snap.name, e.batch)
    | _ => none
  let copiedMyr := g3.battlefield.find? (fun o => o.name == "Myr Bear ONC" && o.printed.isToken) |>.get!
  createdOrder.size == 2 &&
    createdOrder[0]!.1 == "Myr Bear ONC" &&
    createdOrder[1]!.1 == "Hill Giant" &&
    createdOrder[0]!.2 != createdOrder[1]!.2 &&
    copiedMyr.status.counterCount .plusOnePlusOne == 0

#guard
  -- 15443 & 15451: Hate Mirage copies up to 2 opponent creatures with haste (not copying counters)
  -- and exiles them at next end step; if 1 target becomes illegal before resolution, creates ONLY 1 token.
  let g0 := addPermanent (addPermanent oncMain grizzlyBears opp opp) hillGiant opp opp
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g0 := g0.record (GameEvent.counters g0.turnNumber (some opp) (g0.snapshot (g0.object! bearId)) .plusOnePlusOne 3 (cause := .gameRule .staticAbility))
  let g0 := withRedMana (withBlueMana (addToHand (addToHand g0 hateMirage me) testUnsummonOnc opp) opp 1) me 4
  let hm := handCardNamed g0 me "Hate Mirage"
  let gCast := mustApply (mustApply (mustApply g0 me (.cast hm.id)) me (.targets #[.permanent bearId, .permanent hgId])) me .pay
  -- Opponent bounces Hill Giant in response -> only 1 token (Grizzly Bears, 0 counters, haste) is created (15451, 15443)!
  let gResp := mustApply gCast me .pass
  let uns := handCardNamed gResp opp "Unsummon ONC"
  let gRes := Idle.settle (mustApply (mustApply (mustApply gResp opp (.cast uns.id)) opp (.target (.permanent hgId))) opp .pay) 40
  let myTokens := gRes.creaturesControlledBy me
  let oneTokenOk := myTokens.size == 1 && myTokens[0]!.name == "Grizzly Bears" &&
    myTokens[0]!.status.counterCount .plusOnePlusOne == 0 &&
    gRes.hasSimpleKeyword myTokens[0]! .haste
  -- Exiled at beginning of next end step!
  let gEnd := Idle.settle (skipTo gRes .end 40) 40
  oneTokenOk && (gEnd.creaturesControlledBy me).isEmpty

#guard
  -- Hate Mirage creates both token copies simultaneously (same event batch) with haste in BOTH
  -- target orders: copying a vanilla creature first and Soul Warden second (as well as Soul
  -- Warden first and vanilla second) lets the Soul Warden copy trigger for the other token!
  let g0 := addPermanent (addPermanent oncMain grizzlyBears opp opp) soulWarden opp opp
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let wardenId := (namedPermanent g0 "Soul Warden").id
  let g0 := withRedMana (addToHand g0 hateMirage me) me 4
  let hm := handCardNamed g0 me "Hate Mirage"
  let checkOrder (tgts : Array Target) : Bool :=
    let evStart := g0.events.size
    let gRes := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast hm.id)) me (.targets tgts)) me .pay) 60
    let createdBatches := (gRes.events.extract evStart gRes.events.size).filterMap fun e =>
      match e.change with
      | .rules (.zone (.created _ _)) => some e.batch
      | _ => none
    let myToks := gRes.creaturesControlledBy me
    createdBatches.size == 2 &&
      createdBatches[0]! == createdBatches[1]! &&
      myToks.size == 2 &&
      myToks.all (fun t => gRes.hasSimpleKeyword t .haste) &&
      (gRes.player me).life == 21
  checkOrder #[.permanent bearId, .permanent wardenId] &&
    checkOrder #[.permanent wardenId, .permanent bearId]

#guard
  -- Hate Mirage registers ONE delayed end-step exile trigger for all created tokens (including
  -- extra copies from token doublers like Mondrak, Glory Dominus): Stifle counters that single
  -- trigger to save the entire group, while letting it resolve exiles the entire group together.
  let gBase := addPermanent (addPermanent oncMain grizzlyBears opp opp) hillGiant opp opp
  let bearId := (namedPermanent gBase "Grizzly Bears").id
  let hgId := (namedPermanent gBase "Hill Giant").id
  let checkGroupedExile (withDoubler : Bool) (expectedTokens : Nat) : Bool :=
    let g0 := if withDoubler then addPermanent gBase mondrakGloryDominus me me else gBase
    let g0 := withRedMana (addToHand (addToHand g0 hateMirage me) stifle me) me 4
    let hm := handCardNamed g0 me "Hate Mirage"
    let gRes := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast hm.id)) me (.targets #[.permanent bearId, .permanent hgId])) me .pay) 60
    let toksNow := gRes.battlefield.filter fun o => o.printed.isToken && gRes.controlledBy o me
    let createdOk :=
      toksNow.size == expectedTokens &&
      toksNow.all (fun t => gRes.hasSimpleKeyword t .haste) &&
      gRes.delayedTriggers.size == 1
    let gEndTrig := skipTo gRes .end 40
    let singleStackTrig := gEndTrig.stack.size == 1 && gEndTrig.delayedTriggers.isEmpty
    let trigId := gEndTrig.stack[0]!.objectId
    -- Sub-case A: Stifle counters the single delayed trigger -> ALL tokens survive (even next turn)!
    let gBlue := withBlueMana gEndTrig me 1
    let stf := handCardNamed gBlue me "Stifle"
    let gStifled := Idle.settle (mustApply (mustApply (mustApply gBlue me (.cast stf.id)) me (.target (.card trigId))) me .pay) 40
    let gNextEnd := Idle.settle (skipTo (skipTo gStifled .upkeep 40) .end 40) 40
    let stifleSavedAll :=
      (gStifled.battlefield.filter fun o => o.printed.isToken && gStifled.controlledBy o me).size == expectedTokens &&
      (gNextEnd.battlefield.filter fun o => o.printed.isToken && gNextEnd.controlledBy o me).size == expectedTokens
    -- Sub-case B: letting the single delayed trigger resolve exiles ALL tokens together!
    let gExiled := Idle.settle gEndTrig 40
    let resolvedExiledAll :=
      (gExiled.battlefield.filter fun o => o.printed.isToken && gExiled.controlledBy o me).isEmpty
    createdOk && singleStackTrig && stifleSavedAll && resolvedExiledAll
  checkGroupedExile false 2 && checkGroupedExile true 4

/-! ### 13. Hexplate Wallbreaker (15464, 15478), Vishgraz (15469), Elspeth Tirel (15440), Phantom General (15436), Skyhunter Strike Force (15461), Otharri (15466), Merciless Eviction (15483), Glimmer Lens, Vulshok Factory -/

#guard
  -- 15464 & 15478: Hexplate Wallbreaker grants an additional combat phase immediately after the
  -- first combat (NO main phase in between, 15478), even if the equipped creature dies in combat (15464)!
  let g0 := Idle.settle (enterPermanent oncMain hexplateWallbreaker me) 40
  let g0 := addPermanent g0 crawWurm opp opp
  let rebelId := (g0.battlefield.find? fun o => g0.hasSubtype o .rebel).get!.id
  let g0 := g0.createEffect (.keywordsUntilEot rebelId #[Keyword.haste])
  let wurmId := (namedPermanent g0 "Craw Wurm").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let g1 := Idle.settle (mustApply gAtk me (.declareAttackers #[rebelId])) 40
  let gBlk := skipToPending g1 .declareBlockers 20
  let g2 := mustApply gBlk opp (.declareBlockers #[(wurmId, rebelId)])
  -- Advance past end of 1st combat -> Rebel died to 6/4 Wurm, yet next phase is a 2nd combat (NO main phase)!
  let gEndC := skipTo g2 .endOfCombat 30
  let rebelDead := (gEndC.findObject? rebelId).isNone
  let gNextPhase := skipTo gEndC .beginningOfCombat 20
  rebelDead && gNextPhase.step == .beginningOfCombat && gNextPhase.turnNumber == g0.turnNumber

#guard
  -- 15469: Attacking 3/3 Vishgraz (Menace) blocked by a 2/2 + 1/1 (3 total damage) alongside an
  -- unblocked toxic 1 attacker -> opponent gets 1 poison simultaneously with combat damage ->
  -- Vishgraz becomes 4/4 with 3 damage and survives!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent oncMain vishgrazTheDoomhive me me) testToxicAttackerOnc me me) grizzlyBears opp opp)
    (creature "Goblin" ManaCost.empty #[.goblin] 1 1) opp opp
  let vishId := (namedPermanent g0 "Vishgraz, the Doomhive").id
  let scoutId := (namedPermanent g0 "Toxic Scout ONC").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let gobId := (namedPermanent g0 "Goblin").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let g1 := skipToPending (mustApply gAtk me (.declareAttackers #[vishId, scoutId])) .declareBlockers 20
  let g2 := Idle.settle (skipTo (mustApply g1 opp (.declareBlockers #[(bearId, vishId), (gobId, vishId)])) .postcombatMain 40) 20
  onBattlefield g2 "Vishgraz, the Doomhive" &&
    (g2.player opp).poison == 1 &&
    g2.power (namedPermanent g2 "Vishgraz, the Doomhive") == 4 &&
    g2.toughness (namedPermanent g2 "Vishgraz, the Doomhive") == 4 &&
    (namedPermanent g2 "Vishgraz, the Doomhive").status.damage == 3

#guard
  -- 15440: Elspeth Tirel -5 keeps Elspeth, lands, and tokens, destroying all other permanents.
  let g0 := insertObject oncMain elspethTirel me .battlefield (some me) { counters := #[(.loyalty, 6)] }
  let g0 := addPermanent (addPermanent (addPermanent g0 plains me me) grizzlyBears opp opp) testPlainEquipOnc opp opp
  let (g0, tok) := g0.createToken me (creature "Soldier" ManaCost.empty #[.soldier] 1 1 (isToken := true))
  let elspId := (namedPermanent g0 "Elspeth Tirel").id
  let g1 := Idle.settle (mustApply g0 me (.activate elspId 2)) 40
  onBattlefield g1 "Elspeth Tirel" &&
    onBattlefield g1 "Plains" &&
    (g1.findObject? tok.id).any (·.isOnBattlefield) &&
    !onBattlefield g1 "Grizzly Bears" &&
    !onBattlefield g1 "Short Sword ONC"

#guard
  -- 15436: Phantom General buffs a creature token copy of Grizzly Bears (+1/+1 -> 3/3) while
  -- leaving the original nontoken Grizzly Bears at 2/2.
  let g0 := addPermanent (addPermanent oncMain phantomGeneral me me) grizzlyBears me me
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := withBlueMana (addToHand g0 mirageMockery me) me 3
  let mm := handCardNamed g0 me "Mirage Mockery"
  let g1 := mustApply (mustApply (mustApply g0 me (.cast mm.id)) me (.chooseMode 1)) me (.target (.permanent bearId))
  let g2 := Idle.settle (mustApply g1 me .pay) 40
  let origBear := g2.object! bearId
  let tokBear := g2.battlefield.find? (fun o => o.name == "Grizzly Bears" && o.printed.isToken) |>.get!
  g2.power origBear == 2 && g2.toughness origBear == 2 &&
    g2.power tokBear == 3 && g2.toughness tokBear == 3

#guard
  -- 15461: Skyhunter Strike Force melee in 3-player: attacking Opp1 with Skyhunter and Opp2 with
  -- TWO creatures gives +2/+2 (distinct opponents attacked = 2, NOT 3!).
  let g0 := addPermanent (addPermanent (addPermanent onc3p skyhunterStrikeForce me me) grizzlyBears me me) hillGiant me me
  let skyId := (namedPermanent g0 "Skyhunter Strike Force").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let g1 := Idle.settle (mustApply gAtk me (.declareAttackers #[skyId, bearId, hgId] (each := #[some opp, some opp2, some opp2]))) 50
  let sky := namedPermanent g1 "Skyhunter Strike Force"
  g1.power sky == 4 && g1.toughness sky == 4

#guard
  -- 15466: Otharri graveyard activation taps an untapped Rebel immediately as a cost.
  let g0 := addToGraveyard oncMain otharriSunsGlory me
  let (g0, reb) := g0.createToken me (creature "Rebel" ManaCost.empty #[.rebel] 2 2 (isToken := true))
  let g0 := withWhiteMana (withRedMana g0 me 3) me 1
  let othGy := graveyardCard g0 me "Otharri, Suns' Glory"
  let g1a := mustApply (mustApply g0 me (.activate othGy.id 0)) me .pay
  let g1 := if g1a.pending == .none then g1a else mustApply g1a me (.choosePermanents #[reb.id])
  let tappedBeforeResolve := (g1.object! reb.id).status.tapped && !g1.stack.isEmpty
  let g2 := Idle.settle g1 40
  tappedBeforeResolve && onBattlefield g2 "Otharri, Suns' Glory" && (namedPermanent g2 "Otharri, Suns' Glory").status.tapped

#guard
  -- 15483: Merciless Eviction chooses mode as cast (mode 1 = Exile all creatures) and exiles
  -- creatures while leaving artifacts intact.
  let g0 := addPermanent (addPermanent oncMain grizzlyBears opp opp) testPlainEquipOnc opp opp
  let g0 := withBlackMana (withWhiteMana (addToHand g0 mercilessEviction me) me 5) me 1
  let meCard := handCardNamed g0 me "Merciless Eviction"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 me (.cast meCard.id)) me (.chooseMode 1)) me .pay) 40
  !onBattlefield g1 "Grizzly Bears" &&
    (g1.objects.any fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    onBattlefield g1 "Short Sword ONC"

#guard
  -- Glimmer Lens: attacking with equipped Rebel + another creature draws 1 card; attacking alone does not.
  let g0 := Idle.settle (enterPermanent oncMain glimmerLens me) 40
  let g0 := addPermanent g0 grizzlyBears me me
  let rebelId := (g0.battlefield.find? fun o => g0.hasSubtype o .rebel).get!.id
  let g0 := g0.createEffect (.keywordsUntilEot rebelId #[Keyword.haste])
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let handBefore := (gAtk.player me).hand.size
  let gAlone := Idle.settle (mustApply gAtk me (.declareAttackers #[rebelId])) 30
  let gTogether := Idle.settle (mustApply gAtk me (.declareAttackers #[rebelId, bearId])) 30
  (gAlone.player me).hand.size == handBefore &&
    (gTogether.player me).hand.size == handBefore + 1

#guard
  -- Vulshok Factory: mana ability adds {R} + 1 charge counter; sacrificing with 2 charge counters
  -- creates a 2/2 Golem token with haste via LKI.
  let g0 := addPermanent oncMain vulshokFactory me me
  let vfId := (namedPermanent g0 "Vulshok Factory").id
  let g1 := mustApply g0 me (.activate vfId 0)
  let oneCharge := (g1.object! vfId).status.counterCount .charge == 1
  let g2 := (g1.untapPermanent (g1.object! vfId)).record (GameEvent.counters g1.turnNumber (some me) (g1.snapshot (g1.object! vfId)) .charge 1 (cause := .gameRule .staticAbility))
  let g3 := Idle.settle (mustApply (mustApply (withRedMana g2 me 3) me (.activate vfId 1)) me .pay) 40
  let golem := g3.battlefield.find? (fun o => g3.hasSubtype o .golem)
  oneCharge && !onBattlefield g3 "Vulshok Factory" &&
    golem.any (fun g => g3.power g == 2 && g3.toughness g == 2 && g3.hasSimpleKeyword g .haste)

end Mtg.Engine.OncRulingTests.Part2
