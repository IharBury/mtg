import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Provoke (CR 702.39)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of **CR 702.39** (`702.39a` and `702.39b`):

1. **Parser, AST, `HasTextChange`, Negative Parse Guards, Explicit CR 702.39a Wording &
   Canonical `ToOracle` Round-Trips**:
   - All 8 official Gatherer paper Provoke cards (*Goblin Grappler*, *Deftblade Elite*,
     *Hunter Sliver*, *Krosan Vorine*, *Lowland Tracker*, *Swooping Talon*, *Brontotherium*,
     *Crested Craghorn*) verified verbatim against Gatherer
   - Standalone, reminder-text, inline comma-separated, duplicate `Provoke, provoke`,
     static/tribal (*Hunter Sliver*), Aura, Equipment, Emblem, token, `Max speed — Provoke`,
     `Solved — Provoke`, `∞ — Provoke`, Backup, temporary until-EOT grant, selective
     `loseKeywords`, `loseAllAbilities`, `cantHaveKeywords`, and `"with"` / `"without provoke"`
     predicates
   - Verbatim CR 702.39a triggered-ability wording (`"Whenever this creature attacks, you may
     choose to have target creature defending player controls block this creature this combat if
     able. If you do, untap that creature."`) parses to the exact same `TriggeredAbility` AST as
     `KeywordAbility.provokeTrigger` and round-trips canonically
   - `Keyword.provoke.isCumulative`, `KeywordAbility.merge` multiplicity preservation,
     `KeywordAbility.expand` invariants, CR 612.2 `HasTextChange` identity, CR 122.1b absence
     of keyword counters, and negative parse guards
2. **Core CR 702.39a Gameplay — Targeting, Optional Choice, Untapping, Forced Blocking &
   Iconic Gatherer Cards**:
   - Attacking into a tapped creature: mandatory targeting on stack entry (CR 115.1d / 603.3d,
     firing CR 700.13 crime and CR 702.21a Ward even if declined on resolution); priority window
     before resolution; accepting untaps the target and creates the `"blocks this creature this
     combat if able"` requirement (leaving unblocked or blocking a different attacker is rejected
     per CR 509.1c; blocking the provoker succeeds); declining leaves it tapped and unforced
   - Already-untapped target: legal target, accepting emits no spurious `untapped` event and still
     forces the block; untap-watcher trigger fires only when a tapped creature actually untaps
   - No legal targets (empty board, noncreatures only, or Shroud/Hexproof/Protection only): trigger
     removed from stack cleanly per CR 603.3d
   - Targeting boundaries: own creatures excluded, noncreatures / uncrewed Vehicles excluded,
     Shroud (CR 702.18a), opponent's Hexproof (CR 702.11b), and Protection from the provoker's
     color (CR 702.16b)
   - Official Gatherer cards in gameplay: *Deftblade Elite* (preventing combat damage dealt to and
     dealt by itself without preventing another attacker's combat damage), *Swooping Talon*
     (provoking a ground creature while flying: unforced if flying kept, forced after activating
     `{1}: This creature loses flying until end of turn.`), *Krosan Vorine* (`maxBlockers = 1`
     with two Provoke triggers choosing either blocker per CR 509.1c), *Lowland Tracker* (First
     strike), *Brontotherium* (Trample), and *Crested Craghorn* (Haste)
   - Post-resolution untap & restriction interactions: tapping a provoked mana dork for mana before
     Declare Blockers (no longer able to block), CR 122.1d stun-counter untap replacement (stays
     tapped unless untapped again, while `mustBlockObject` remains active), `cantBecomeUntapped`,
     blocking restrictions (`can't block`, Decayed CR 702.147, Unleash with `+1/+1` counter
     CR 702.98, Suspected CR 701.60), and CR 509.1c blocking-tax exemption
3. **CR 509.1c Blocking Requirement Maximization & Multi-Combat Expiry**:
   - Duplicate Provoke multiplicity (CR 702.39b + CR 509.1c): two resolved Provokes for attacker A1
     outweigh one resolved Provoke for attacker A2 (2 vs 1 -> blocking A2 rejected, A1 required)
   - Provoke + `mustBeBlockedIfAble` joint optimization: B1 provoked by A1, A2 must be blocked if
     able, defender has B1 and B2 -> must satisfy both (`B1 -> A1`, `B2 -> A2`, max = 2)
   - Provoke + Menace (`minBlockersRequired = 2`): unforced with 1 blocker (max = 0), forces both
     B1 and helper B2 onto the Menace provoker when 2 blockers exist (max = 1)
   - Provoke + `cantBlockAlone`: unforced alone (max = 0), recruits helper when available (max = 1)
   - Extra combat phase expiry (CR 511.2 / 500.5 / 702.39a `"this combat"`): Provoke's
     `mustBlockObject` expires at the end of Combat 1 and does not carry over into Combat 2
4. **Non-Trigger Guards, Planeswalker & Battle Attacks, Mid-Stack Edge Cases & Explicit Wording**:
   - Non-trigger guards: entering attacking via Myriad (CR 702.116 / 508.3a / 508.4), blocking, idle, and
     non-battlefield zones (CR 113.6) do not trigger Provoke
   - Planeswalker attacks (CR 506.2 / 508.5) and Siege Battle attacks (CR 310.9b,d / 508.5)
   - Mid-stack source changes: provoker destroyed, bounced, exiled, blinked (CR 400.7), phased out
     (CR 702.26b), removed from combat (CR 506.4), stripped of abilities (*Dress Down*, CR 113.7a),
     or de-animated crewed Vehicle (CR 700.7) -> CR 508.5 LKI preserves defending player, target
     stays legal, and accepting STILL untaps the target creature!
   - Mid-stack target changes -> CR 608.2b fizzle (destroyed, bounced, phased out, stolen, gained
     Hexproof or Protection from the provoker's color—including LKI Protection after provoker died)
   - *Stifle* countering a Provoke trigger; explicit verbatim CR 702.39a wording gameplay parity
5. **CR 702.39b Cumulative Multiple Instances, CR 603.2d Doubling, Layers 1a/3/6 & Morph**:
   - *Hunter Sliver* granting Provoke to all Slivers (incl. opponent's Slivers), dual *Hunter
     Sliver*s creating 2 separate Provoke triggers (CR 702.39b), losing Sliver subtype ruling
     (2013-07-01), and Layer-3 text change (`Sliver → Goblin`, CR 612.2)
   - CR 603.2d trigger doubling: attack-trigger doubler and event-agnostic permanent doubler double
     Provoke; combat-damage-only and ETB-only doublers do not
   - Layers 1a/3/6: *Clone* (CR 707.2), Equipment, Aura, Emblem, `Max speed —` (speed-4 grant per
     CR 702.178a; off-battlefield inactivity following CR 113.6 via CR 702.178b), `Solved —`, `∞ —`,
     Backup (CR 702.165), temporary grant with CR 514.2
     cleanup expiry, selective `loseKeywords`, `loseAllAbilities`, CR 613.7a timestamps,
     `cantHaveKeywords`, CR 613.8 dependencies, `"with"` / `"without provoke"` predicates, face-down
     Morph masking (CR 708.2a / 708.8), and transforming DFCs (CR 712.15)
6. **Multiplayer (3-Player FFA & Two-Headed Giant) & `Game.replayEvents` Determinism**:
   - 3-player FFA (CR 508.5a): two provokers attacking two different opponents restrict each
     trigger's targets strictly to the defending player that attacker is attacking; CR 800.4a
     departed-defender handling
   - Two-Headed Giant (CR 805.10b,d,e / 810.7): attacking Head 1 (`P2`) restricts Provoke targets
     to `P2`'s creatures (not teammate `P3`'s!), while joint defending-team blocking enforces the
     requirement (including recruiting `P3`'s creature as a Menace helper!)
   - `Game.replayEvents` determinism across a complete Provoke combat sequence
-/

namespace Mtg.Engine.Tests.Provoke

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def pvMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def pvEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def pvRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def pvAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (tapped : Bool := false)
    (summoningSick : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { tapped, summoningSick })
  (g1, obj.id)

private def pvToDeclareAttackers (g : Game) : Game :=
  skipToPending g .declareAttackers 40

private def pvDeclareAction (attackers : Array (ObjectId × AttackTarget)) : Action :=
  let ids := attackers.map (·.1)
  let each := attackers.map fun (_, t) =>
    match t with
    | .player p => some p
    | _ => none
  let pws := attackers.map fun (_, t) =>
    match t with
    | .planeswalker oid | .battle oid => some oid
    | .player _ => none
  .declareAttackers ids none each pws

private def pvOrderTriggers (g : Game) : Game :=
  match g.pending with
  | .chooseTriggerToStack p =>
    mustApply g p (.stackTriggers (Array.range (g.waitingTriggersOf p).size))
  | _ => g

private def pvChooseTarget (g : Game) (t : Target) : Game :=
  match g.pending with
  | .chooseTargets p => mustApply g p (.target t)
  | _ => g

private def pvCurrentLegalTargets (g : Game) : Array Target :=
  match g.pending, g.objectAwaitingTargets with
  | .chooseTargets p, some obj =>
    g.legalTargetsForSpec p (g.targetSpecOf obj) (sourceId := obj.sourceId) (stackSelfId := some obj.id)
  | _, _ => #[]

private def pvDeclareAndTarget (g : Game) (ap : PlayerId)
    (attackers : Array (ObjectId × AttackTarget))
    (targets : Array Target) : Game := Id.run do
  let mut cur := mustApply g ap (pvDeclareAction attackers)
  cur := pvOrderTriggers cur
  for t in targets do
    match cur.pending with
    | .chooseTargets p =>
      cur := mustApply cur p (.target t)
    | _ => break
  return cur

private def pvResolveAllAccept (g : Game) (accepts : Array Bool) : Game := Id.run do
  let mut cur := g
  let mut idx : Nat := 0
  for _ in [0:40] do
    if cur.stack.isEmpty && cur.pending == .none then break
    match cur.pending with
    | .resolutionChoice p (.chooseBool ..) =>
      let yes := accepts.getD idx true
      idx := idx + 1
      cur := mustApply cur p (if yes then .accept else .decline)
    | .chooseTriggerToStack p =>
      cur := mustApply cur p (.stackTriggers (Array.range (cur.waitingTriggersOf p).size))
    | .none =>
      cur := mustApply cur cur.priority .pass
    | _ => break
  return cur

private def pvPassToBlockers (g : Game) : Game :=
  skipToPending g .declareBlockers 40

private def pvFinishCombat (g : Game) : Game :=
  skipTo g .postcombatMain 60

private def pvUntapEventCount (g : Game) (oid : ObjectId) : Nat :=
  g.events.foldl (fun acc ev =>
    match ev.change with
    | .rules (.permanent (.untapped snap)) => if snap.id == some oid then acc + 1 else acc
    | _ => acc) 0

/-! ### Official Gatherer Provoke Fixtures (verified verbatim against Gatherer) -/

private def pvGoblinGrappler : CardDef :=
  parseOracleCard! "Goblin Grappler
{R}
Creature — Goblin
1/1
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)"

private def pvDeftbladeElite : CardDef :=
  parseOracleCard! "Deftblade Elite
{W}
Creature — Human Soldier
1/1
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)
{1}{W}: Prevent all combat damage that would be dealt to and dealt by this creature this turn."

private def pvHunterSliver : CardDef :=
  parseOracleCard! "Hunter Sliver
{1}{R}
Creature — Sliver
1/1
All Sliver creatures have provoke. (Whenever a Sliver attacks, its controller may have target creature defending player controls untap and block it if able.)"

private def pvKrosanVorine : CardDef :=
  parseOracleCard! "Krosan Vorine
{3}{G}
Creature — Cat Beast
3/2
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)
This creature can't be blocked by more than one creature."

private def pvLowlandTracker : CardDef :=
  parseOracleCard! "Lowland Tracker
{4}{W}
Creature — Human Soldier
2/2
First strike
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)"

private def pvSwoopingTalon : CardDef :=
  parseOracleCard! "Swooping Talon
{4}{W}{W}
Creature — Bird Soldier
2/6
Flying
{1}: This creature loses flying until end of turn.
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)"

private def pvBrontotherium : CardDef :=
  parseOracleCard! "Brontotherium
{4}{G}{G}
Creature — Beast
5/3
Trample
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)"

private def pvCrestedCraghorn : CardDef :=
  parseOracleCard! "Crested Craghorn
{4}{R}
Creature — Goat Beast
4/1
Haste
Provoke (Whenever this creature attacks, you may have target creature defending player controls untap and block it if able.)"

/-! ### Synthetic Helper Fixtures -/

private def pvExplicit702_39a : CardDef :=
  parseOracleCard! "Explicit Provoke Test
{R}
Creature — Goblin
1/1
Whenever this creature attacks, you may choose to have target creature defending player controls block this creature this combat if able. If you do, untap that creature."

private def pvDualProvoke : CardDef :=
  parseOracleCard! "Dual Provoke Test
{2}{R}
Creature — Goblin
2/2
Provoke, provoke"

private def pvMenaceProvoke : CardDef :=
  parseOracleCard! "Menace Provoke Test
{2}{R}
Creature — Goblin
3/3
Menace, provoke"

private def pvMyriadProvoke : CardDef :=
  parseOracleCard! "Myriad Provoke Test
{3}{R}
Creature — Goblin
2/2
Myriad, provoke"

private def pvInlineFlyingProvoke : CardDef :=
  parseOracleCard! "Flying Provoke Test
{2}{W}
Creature — Bird
2/2
Flying, provoke"

private def pvBear : CardDef :=
  parseOracleCard! "Bear Provoke Test
{1}{G}
Creature — Bear
2/2"

private def pvBigBeast : CardDef :=
  parseOracleCard! "Big Beast Provoke Test
{3}{G}
Creature — Beast
4/4"

private def pvSliver : CardDef :=
  parseOracleCard! "Plain Sliver Provoke Test
{1}{G}
Creature — Sliver
2/2"

private def pvGoblinVanilla : CardDef :=
  parseOracleCard! "Plain Goblin Provoke Test
{R}
Creature — Goblin
1/1"

private def pvManaDork : CardDef :=
  parseOracleCard! "Mana Dork Provoke Test
{G}
Creature — Elf
1/1
{T}: Add {G}."

private def pvShroudBear : CardDef :=
  parseOracleCard! "Shroud Bear Provoke Test
{1}{U}
Creature — Bear
2/2
Shroud"

private def pvHexproofBear : CardDef :=
  parseOracleCard! "Hexproof Bear Provoke Test
{1}{G}
Creature — Bear
2/2
Hexproof"

private def pvProtRedBear : CardDef :=
  parseOracleCard! "Prot Red Bear Provoke Test
{1}{W}
Creature — Knight
2/2
Protection from red"

private def pvWardBear : CardDef :=
  parseOracleCard! "Ward Bear Provoke Test
{1}{W}
Creature — Bear
2/2
Ward {2}"

private def pvCantBlockBear : CardDef :=
  parseOracleCard! "Cant Block Bear Provoke Test
{1}{R}
Creature — Goblin
2/2
This creature can't block."

private def pvDecayedBear : CardDef :=
  parseOracleCard! "Decayed Bear Provoke Test
{1}{B}
Creature — Zombie
2/2
Decayed"

private def pvUnleashBear : CardDef :=
  parseOracleCard! "Unleash Bear Provoke Test
{1}{R}
Creature — Devil
2/2
Unleash"

private def pvCantBlockAlone : CardDef :=
  parseOracleCard! "Cant Block Alone Provoke Test
{1}{R}
Creature — Goblin
3/3
This creature can't block alone."

private def pvMustBeBlockedAttacker : CardDef :=
  parseOracleCard! "Must Be Blocked Provoke Test
{3}{G}
Creature — Unicorn
2/2
All creatures able to block this creature do so."

private def pvMustBeBlockedOne : CardDef :=
  parseOracleCard! "Must Be Blocked One Provoke Test
{2}{G}
Creature — Beast
2/2
This creature must be blocked if able."

private def pvUntapWatcher : CardDef :=
  parseOracleCard! "Untap Watcher Provoke Test
{1}{U}
Creature — Merfolk
1/3
Whenever this creature becomes untapped, you gain 2 life."

private def pvCrimeWatcher : CardDef :=
  parseOracleCard! "Crime Watcher Provoke Test
{1}{B}
Enchantment
Whenever you commit a crime, you gain 1 life."

private def pvBlockTaxRule : CardDef :=
  parseOracleCard! "Block Tax Provoke Test
{2}{W}
Enchantment
Creatures can't block unless their controller pays {2} for each creature they control that's blocking."

private def pvVehicle : CardDef :=
  parseOracleCard! "Vehicle Provoke Test
{2}
Artifact — Vehicle
3/3
Provoke
Crew 1"

private def pvNoncreatureArtifact : CardDef :=
  parseOracleCard! "Artifact Provoke Test
{1}
Artifact"

private def pvPlaneswalker : CardDef :=
  parseOracleCard! "Walker Provoke Test
{3}{W}
Legendary Planeswalker — Gideon
Loyalty: 4"

private def pvSiegeBattle : CardDef :=
  parseOracleCard! "Siege Provoke Test
{2}{R}
Battle — Siege
Defense: 4"

private def pvBolt : CardDef :=
  parseOracleCard! "Bolt Provoke Test
{R}
Instant
Bolt Provoke Test deals 3 damage to any target."

private def pvBounce : CardDef :=
  parseOracleCard! "Bounce Provoke Test
{U}
Instant
Return target creature to its owner's hand."

private def pvBlink : CardDef :=
  parseOracleCard! "Blink Provoke Test
{W}
Instant
Exile target creature you control, then return that card to the battlefield under its owner's control."

private def pvPhaseOutSpell : CardDef :=
  parseOracleCard! "Phase Out Provoke Test
{U}
Instant
Target creature phases out."

private def pvRemoveFromCombatSpell : CardDef :=
  parseOracleCard! "Remove Combat Provoke Test
{W}
Instant
Untap target attacking creature you control and remove it from combat."

private def pvStealSpell : CardDef :=
  parseOracleCard! "Steal Provoke Test
{3}{U}
Instant
Gain control of target creature until end of turn."

private def pvGrantHexproofSpell : CardDef :=
  parseOracleCard! "Grant Hexproof Provoke Test
{G}
Instant
Target creature gains hexproof until end of turn."

private def pvGrantProtRedSpell : CardDef :=
  parseOracleCard! "Grant Prot Red Provoke Test
{W}
Instant
Target creature gains protection from red until end of turn."

private def pvUntapSpell : CardDef :=
  parseOracleCard! "Untap Spell Provoke Test
{U}
Instant
Untap target creature."

private def pvStifle : CardDef :=
  parseOracleCard! "Stifle Provoke Test
{U}
Instant
Counter target activated or triggered ability."

private def pvExtraCombat : CardDef :=
  parseOracleCard! "Extra Combat Provoke Test
{2}{R}{R}
Sorcery
Untap all creatures you control. After this main phase, there is an additional combat phase followed by an additional main phase."

private def pvDressDown : CardDef :=
  parseOracleCard! "Dress Down Provoke Test
{1}{U}
Enchantment
Flash
All creatures lose all abilities."

private def pvAttackDoubler : CardDef :=
  parseOracleCard! "Attack Doubler Provoke Test
{W}{B}{R}
Creature — Human Samurai
3/4
If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."

private def pvPermDoubler : CardDef :=
  parseOracleCard! "Perm Doubler Provoke Test
{4}
Artifact
If a triggered ability of a permanent you control triggers, that ability triggers an additional time."

private def pvEtbDoubler : CardDef :=
  parseOracleCard! "ETB Doubler Provoke Test
{4}
Artifact
If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."

private def pvStaticGrant : CardDef :=
  parseOracleCard! "Static Grant Provoke Test
{2}{R}
Enchantment
Creatures you control have provoke."

private def pvStaticLoseProvoke : CardDef :=
  parseOracleCard! "Lose Provoke Test
{1}{U}
Enchantment
All creatures lose provoke."

private def pvCantHaveProvoke : CardDef :=
  parseOracleCard! "Cant Have Provoke Test
{1}{U}
Enchantment
Creatures can't have provoke."

private def pvGrantProvokeTemp : CardDef :=
  parseOracleCard! "Grant Provoke Temp Test
{R}
Instant
Target creature gains provoke until end of turn."

private def pvEquipProvoke : CardDef :=
  parseOracleCard! "Equip Provoke Test
{1}
Artifact — Equipment
Equipped creature has provoke.
Equip {1}"

private def pvAuraProvoke : CardDef :=
  parseOracleCard! "Aura Provoke Test
{R}
Enchantment — Aura
Enchant creature
Enchanted creature has provoke."

private def pvEmblemProvoke : CardDef :=
  parseOracleCard! "Emblem Provoke Test
{3}{R}
Sorcery
You get an emblem with \"Creatures you control have provoke.\""

private def pvTokenProvoke : CardDef :=
  parseOracleCard! "Token Provoke Test
{1}{R}
Sorcery
Create a 1/1 red Goblin creature token with provoke."

private def pvMaxSpeedProvoke : CardDef :=
  parseOracleCard! "Max Speed Provoke Test
{1}{R}
Creature — Goblin
2/2
Start your engines!
Max speed — Provoke"

private def pvSolvedProvoke : CardDef :=
  parseOracleCard! "Solved Provoke Test
{1}{R}
Enchantment — Case
To solve — You control a creature.
Solved — Creatures you control have provoke."

private def pvInfinityProvoke : CardDef :=
  parseOracleCard! "Infinity Provoke Test
{1}{R}
Creature — Goblin
2/2
∞ — Provoke"

private def pvBackupProvoke : CardDef :=
  parseOracleCard! "Backup Provoke Test
{2}{R}
Creature — Goblin
1/1
Backup 1
Provoke"

private def pvPredBuff : CardDef :=
  parseOracleCard! "Pred Buff Provoke Test
{2}{R}
Enchantment
Creatures with provoke get +2/+0."

private def pvWithoutCantBlock : CardDef :=
  parseOracleCard! "Without Provoke Test
{2}{R}
Enchantment
Creatures without provoke can't block."

private def pvDepVigilance : CardDef :=
  parseOracleCard! "Dep Vigilance Provoke Test
{2}{W}
Enchantment
Creatures with provoke have vigilance."

private def pvMorphProvoke : CardDef :=
  parseOracleCard! "Morph Provoke Test
{2}{R}
Creature — Goblin
2/2
Provoke
Morph {1}{R}"

private def pvDfcProvoke : CardDef :=
  parseOracleCard! "Dfc Provoke Front Test
{1}{R}
Creature — Human
2/2
//
Dfc Provoke Back Test
Creature — Werewolf
3/3
Provoke"

private def pvClone : CardDef :=
  parseOracleCard! "Clone Provoke Test
{3}{U}
Creature — Shapeshifter
0/0
You may have this creature enter as a copy of any creature on the battlefield."

private def pvBecomeGoblin : CardDef :=
  parseOracleCard! "Become Goblin Provoke Test
{1}{U}
Enchantment
All creatures are Goblins."

private def pvCantUntapAura : CardDef :=
  parseOracleCard! "Cant Untap Aura Provoke Test
{1}{U}
Enchantment — Aura
Enchant creature
Enchanted creature can't become untapped."

/-! ### 1. Parser, AST, `HasTextChange`, Negative Parse Guards, Explicit Wording & Round-Trips -/

#guard
  let gathererCards : Array CardDef := #[
    pvGoblinGrappler, pvDeftbladeElite, pvHunterSliver, pvKrosanVorine,
    pvLowlandTracker, pvSwoopingTalon, pvBrontotherium, pvCrestedCraghorn
  ]
  let synthCards : Array CardDef := #[
    pvExplicit702_39a, pvDualProvoke, pvMenaceProvoke, pvMyriadProvoke,
    pvInlineFlyingProvoke, pvBear, pvBigBeast, pvSliver, pvGoblinVanilla,
    pvManaDork, pvShroudBear, pvHexproofBear, pvProtRedBear, pvWardBear,
    pvCantBlockBear, pvDecayedBear, pvUnleashBear, pvCantBlockAlone,
    pvMustBeBlockedAttacker, pvMustBeBlockedOne, pvUntapWatcher, pvCrimeWatcher,
    pvBlockTaxRule, pvVehicle, pvNoncreatureArtifact, pvPlaneswalker, pvSiegeBattle,
    pvBolt, pvBounce, pvBlink, pvPhaseOutSpell, pvRemoveFromCombatSpell,
    pvStealSpell, pvGrantHexproofSpell, pvGrantProtRedSpell, pvUntapSpell,
    pvStifle, pvExtraCombat, pvDressDown, pvAttackDoubler, pvPermDoubler,
    pvEtbDoubler, pvStaticGrant, pvStaticLoseProvoke, pvCantHaveProvoke,
    pvGrantProvokeTemp, pvEquipProvoke, pvAuraProvoke, pvEmblemProvoke,
    pvTokenProvoke, pvMaxSpeedProvoke, pvSolvedProvoke, pvInfinityProvoke,
    pvBackupProvoke, pvPredBuff, pvWithoutCantBlock, pvDepVigilance,
    pvMorphProvoke, pvDfcProvoke, pvClone, pvBecomeGoblin, pvCantUntapAura
  ]
  let allRoundtrip := (gathererCards ++ synthCards).all pvRoundtripOk
  -- Official Gatherer card structural spot checks
  let gathererAstOk :=
    pvGoblinGrappler.keywords == #[Keyword.provoke] &&
    pvDeftbladeElite.keywords == #[Keyword.provoke] &&
    pvDeftbladeElite.activatedAbilities.size == 1 &&
    pvHunterSliver.staticAbilities.size == 1 &&
    pvKrosanVorine.keywords == #[Keyword.provoke] &&
    pvKrosanVorine.staticAbilities.size == 1 &&
    pvLowlandTracker.keywords == #[Keyword.firstStrike, Keyword.provoke] &&
    pvSwoopingTalon.keywords == #[Keyword.flying, Keyword.provoke] &&
    pvSwoopingTalon.activatedAbilities.size == 1 &&
    pvBrontotherium.keywords == #[Keyword.trample, Keyword.provoke] &&
    pvCrestedCraghorn.keywords == #[Keyword.haste, Keyword.provoke]
  -- Explicit CR 702.39a wording parses to the EXACT same TriggeredAbility AST as `provokeTrigger`
  let explicitMatchesExpand :=
    pvExplicit702_39a.triggeredAbilities == #[KeywordAbility.provokeTrigger] &&
    (KeywordAbility.expand Keyword.provoke).triggeredAbilities == #[KeywordAbility.provokeTrigger]
  -- Cumulativity, Layer-3 text change, CR 122.1b counters, & negative parse guards
  let astInvariantsOk :=
    MechanicKeyword.provoke.oracleName == "provoke" &&
    MechanicKeyword.ofName? "provoke" == some .provoke &&
    KeywordAbility.ofSimpleName? "Provoke" == some Keyword.provoke &&
    Keyword.provoke.isCumulative &&
    pvDualProvoke.keywords == #[Keyword.provoke, Keyword.provoke] &&
    KeywordAbility.provokeCount pvDualProvoke.keywords == 2 &&
    KeywordAbility.merge #[Keyword.provoke] #[Keyword.provoke] == #[Keyword.provoke, Keyword.provoke] &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .sliver .goblin] Keyword.provoke == Keyword.provoke &&
    HasTextChange.applyTextChanges #[.replaceColorWord .red .blue] Keyword.provoke == Keyword.provoke &&
    (CounterKind.all.all fun k => k.grantedKeyword? != some Keyword.provoke) &&
    KeywordAbility.ofSimpleName? "provoke 1" == none &&
    KeywordAbility.ofSimpleName? "provokes" == none &&
    Parser.parseKeywordAbility "Provoke 1" == none &&
    Parser.parseKeywordAbility "Provokes" == none
  allRoundtrip && gathererAstOk && explicitMatchesExpand && astInvariantsOk

/-! ### 2. Core CR 702.39a Gameplay, Targeting, Untapping, Restrictions & Gatherer Cards -/

#guard
  -- (i) Tapped defender creature: mandatory target on declare attackers (stack + priority window),
  --     accept untaps it and forces blocking (leaving unblocked or blocking another attacker rejected);
  --     decline leaves it tapped and unforced; Crime (CR 700.13) & Ward (CR 702.21a) fire on targeting.
  let (g0, atkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (g0, atk2Id) := pvAddPerm g0 pvBear ⟨0⟩
  let (g0, tapDefId) := pvAddPerm g0 pvBear ⟨1⟩ (tapped := true)
  let (g0, _) := pvAddPerm g0 pvCrimeWatcher ⟨0⟩
  let gAtk := pvToDeclareAttackers g0
  let gOnStack := pvDeclareAndTarget gAtk ⟨0⟩ #[(atkId, .player ⟨1⟩), (atk2Id, .player ⟨1⟩)] #[.permanent tapDefId]
  -- Stack holds Provoke trigger (plus Crime trigger) BEFORE resolution, target is still tapped.
  let preResOk :=
    gOnStack.stack.size == 2 &&
    (gOnStack.object! tapDefId).status.tapped
  -- Accept Provoke -> target untaps and must block Goblin Grappler this combat if able.
  let gAcc := pvPassToBlockers (pvResolveAllAccept gOnStack #[true])
  let accUntapped := !(gAcc.object! tapDefId).status.tapped
  let accUntapEv := pvUntapEventCount gAcc tapDefId == 1
  let accCrimeLife := (gAcc.player ⟨0⟩).life == 21
  let accRejectEmpty := !(gAcc.apply ⟨1⟩ (.declareBlockers #[])).isOk
  let accRejectOther := !(gAcc.apply ⟨1⟩ (.declareBlockers #[(tapDefId, atk2Id)])).isOk
  let accAcceptProvoker := (gAcc.apply ⟨1⟩ (.declareBlockers #[(tapDefId, atkId)])).isOk
  -- Decline Provoke -> target stays tapped, not forced to block, Crime still triggered on target!
  let gDec := pvPassToBlockers (pvResolveAllAccept gOnStack #[false])
  let decStayedTapped := (gDec.object! tapDefId).status.tapped
  let decNoUntapEv := pvUntapEventCount gDec tapDefId == 0
  let decCrimeLife := (gDec.player ⟨0⟩).life == 21
  let decAllowEmpty := (gDec.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (ii) Already-untapped target + untap-watcher trigger: legal target, accept emits 0 untap events
  --      and STILL forces block; tapped untap-watcher emits 1 untap event and gains 2 life.
  let (gU0, uAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gU0, uUntappedId) := pvAddPerm gU0 pvUntapWatcher ⟨1⟩ (tapped := false)
  let gUAcc := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gU0) ⟨0⟩ #[(uAtkId, .player ⟨1⟩)] #[.permanent uUntappedId]) #[true])
  let alreadyUntappedOk :=
    !(gUAcc.object! uUntappedId).status.tapped &&
    pvUntapEventCount gUAcc uUntappedId == 0 &&
    (gUAcc.player ⟨1⟩).life == 20 &&
    !(gUAcc.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gUAcc.apply ⟨1⟩ (.declareBlockers #[(uUntappedId, uAtkId)])).isOk
  let (gT0, tAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gT0, tTappedId) := pvAddPerm gT0 pvUntapWatcher ⟨1⟩ (tapped := true)
  let gTAcc := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gT0) ⟨0⟩ #[(tAtkId, .player ⟨1⟩)] #[.permanent tTappedId]) #[true])
  let tappedWatcherOk :=
    !(gTAcc.object! tTappedId).status.tapped &&
    pvUntapEventCount gTAcc tTappedId == 1 &&
    (gTAcc.player ⟨1⟩).life == 22 &&
    !(gTAcc.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (iii) No legal targets (empty board, noncreatures, uncrewed Vehicle, Shroud, Hexproof, Prot Red):
  --       trigger removed from stack cleanly per CR 603.3d, no target prompt; white Deftblade Elite CAN target Prot Red.
  let (gNo0, nAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gNo0, _) := pvAddPerm gNo0 pvNoncreatureArtifact ⟨1⟩
  let (gNo0, _) := pvAddPerm gNo0 pvVehicle ⟨1⟩
  let (gNo0, _) := pvAddPerm gNo0 pvShroudBear ⟨1⟩
  let (gNo0, _) := pvAddPerm gNo0 pvHexproofBear ⟨1⟩
  let (gNo0, _protRedId) := pvAddPerm gNo0 pvProtRedBear ⟨1⟩
  let (gNo0, _) := pvAddPerm gNo0 pvBear ⟨0⟩ -- own creature is NOT a legal target
  let gNoAfter := mustApply (pvToDeclareAttackers gNo0) ⟨0⟩ (pvDeclareAction #[(nAtkId, .player ⟨1⟩)])
  let noLegalTargetsOk :=
    gNoAfter.pending == .none && gNoAfter.stack.isEmpty
  -- White Deftblade Elite CAN target Protection from Red creature!
  let (gWh0, whAtkId) := pvAddPerm pvMain pvDeftbladeElite ⟨0⟩
  let (gWh0, whProtId) := pvAddPerm gWh0 pvProtRedBear ⟨1⟩ (tapped := true)
  let gWhAcc := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gWh0) ⟨0⟩ #[(whAtkId, .player ⟨1⟩)] #[.permanent whProtId]) #[true])
  let protColorDistinctionOk :=
    !(gWhAcc.object! whProtId).status.tapped &&
    !(gWhAcc.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (iv) Ward {2} fires when Provoke targets a Ward creature; not paying counters Provoke!
  let (gW0, wAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gW0, wDefId) := pvAddPerm gW0 pvWardBear ⟨1⟩ (tapped := true)
  let gWStack := pvDeclareAndTarget (pvToDeclareAttackers gW0) ⟨0⟩ #[(wAtkId, .player ⟨1⟩)] #[.permanent wDefId]
  -- Pass priority so Ward trigger resolves and prompts `payWard`, then decline -> Provoke countered!
  let gWPrompt := (List.range 10).foldl (fun g _ =>
    match g.pending with
    | .payWard .. => g
    | .chooseTriggerToStack p => mustApply g p (.stackTriggers (Array.range (g.waitingTriggersOf p).size))
    | .none => mustApply g g.priority .pass
    | _ => g) gWStack
  let wardPrompted := match gWPrompt.pending with | .payWard ⟨0⟩ _ _ _ => true | _ => false
  let gWDeclined := pvPassToBlockers (mustApply gWPrompt ⟨0⟩ .decline)
  let wardOk :=
    wardPrompted &&
    (gWDeclined.object! wDefId).status.tapped &&
    (gWDeclined.apply ⟨1⟩ (.declareBlockers #[])).isOk
  preResOk && accUntapped && accUntapEv && accCrimeLife &&
    accRejectEmpty && accRejectOther && accAcceptProvoker &&
    decStayedTapped && decNoUntapEv && decCrimeLife && decAllowEmpty &&
    alreadyUntappedOk && tappedWatcherOk && noLegalTargetsOk && protColorDistinctionOk && wardOk

/-! ### 2b. Iconic Official Gatherer Cards & Post-Resolution Tap / Stun / Restriction Edge Cases -/

#guard
  -- (i) Deftblade Elite: provokes 4/4 Beast, activates {1}{W} combat-damage prevention ->
  --     both Deftblade Elite and 4/4 survive, while unblocked 2/2 Bear still deals 2 damage to opp!
  let (gDe0, deId) := pvAddPerm pvMain pvDeftbladeElite ⟨0⟩
  let (gDe0, deBearId) := pvAddPerm gDe0 pvBear ⟨0⟩
  let (gDe0, deBeastId) := pvAddPerm gDe0 pvBigBeast ⟨1⟩ (tapped := true)
  let gDeAcc := pvEveryColor (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gDe0) ⟨0⟩ #[(deId, .player ⟨1⟩), (deBearId, .player ⟨1⟩)] #[.permanent deBeastId]) #[true]) ⟨0⟩ 4
  -- Activate Deftblade Elite's `{1}{W}` ability (index 0) before blockers
  let gDeAct := Idle.settle (mustApply (mustApply gDeAcc ⟨0⟩ (.activate deId 0)) ⟨0⟩ .pay) 20
  let gDeBlk := pvPassToBlockers gDeAct
  let gDeDone := pvFinishCombat (mustApply gDeBlk ⟨1⟩ (.declareBlockers #[(deBeastId, deId)]))
  let deftbladeOk :=
    (gDeDone.object! deId).isOnBattlefield &&
    (gDeDone.object! deBeastId).isOnBattlefield &&
    (gDeDone.player ⟨1⟩).life == 18
  -- (ii) Swooping Talon: flying creature provokes tapped ground creature -> untaps it;
  --      (a) keeping flying -> ground creature is not able to block (empty blockers OK);
  --      (b) activating `{1}: loses flying until end of turn.` -> ground creature MUST block!
  let (gSw0, swId) := pvAddPerm pvMain pvSwoopingTalon ⟨0⟩
  let (gSw0, swGroundId) := pvAddPerm gSw0 pvBear ⟨1⟩ (tapped := true)
  let gSwAcc := pvEveryColor (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gSw0) ⟨0⟩ #[(swId, .player ⟨1⟩)] #[.permanent swGroundId]) #[true]) ⟨0⟩ 4
  let gSwKeepFly := pvPassToBlockers gSwAcc
  let gSwLoseFly := pvPassToBlockers (Idle.settle (mustApply (mustApply gSwAcc ⟨0⟩ (.activate swId 0)) ⟨0⟩ .pay) 20)
  let swoopingTalonOk :=
    !(gSwKeepFly.object! swGroundId).status.tapped &&
    (gSwKeepFly.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gSwLoseFly.hasFlying (gSwLoseFly.object! swId)) &&
    !(gSwLoseFly.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gSwLoseFly.apply ⟨1⟩ (.declareBlockers #[(swGroundId, swId)])).isOk
  -- (iii) Krosan Vorine (`maxBlockers = 1`) with an extra Provoke instance from Static Grant:
  --       both triggers target two distinct creatures -> both untap, CR 509.1c requires 1 blocker
  --       (0 rejected, 2 rejected by Krosan Vorine's maxBlockers, either single blocker accepted!).
  let (gKv0, kvId) := pvAddPerm pvMain pvKrosanVorine ⟨0⟩
  let (gKv0, _) := pvAddPerm gKv0 pvStaticGrant ⟨0⟩
  let (gKv0, kvB1) := pvAddPerm gKv0 pvBear ⟨1⟩ (tapped := true)
  let (gKv0, kvB2) := pvAddPerm gKv0 pvBigBeast ⟨1⟩ (tapped := true)
  let gKvT2 := pvDeclareAndTarget (pvToDeclareAttackers gKv0) ⟨0⟩ #[(kvId, .player ⟨1⟩)] #[.permanent kvB1, .permanent kvB2]
  let gKvBlk := pvPassToBlockers (pvResolveAllAccept gKvT2 #[true, true])
  let krosanVorineOk :=
    !(gKvBlk.object! kvB1).status.tapped &&
    !(gKvBlk.object! kvB2).status.tapped &&
    !(gKvBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gKvBlk.apply ⟨1⟩ (.declareBlockers #[(kvB1, kvId), (kvB2, kvId)])).isOk &&
    (gKvBlk.apply ⟨1⟩ (.declareBlockers #[(kvB1, kvId)])).isOk &&
    (gKvBlk.apply ⟨1⟩ (.declareBlockers #[(kvB2, kvId)])).isOk
  -- (iv) Lowland Tracker (First strike), Brontotherium (Trample), Crested Craghorn (Haste)
  let (gLt0, ltId) := pvAddPerm pvMain pvLowlandTracker ⟨0⟩
  let (gLt0, ltDefId) := pvAddPerm gLt0 pvBear ⟨1⟩ (tapped := true)
  let gLtBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gLt0) ⟨0⟩ #[(ltId, .player ⟨1⟩)] #[.permanent ltDefId]) #[true])
  let gLtDone := pvFinishCombat (mustApply gLtBlk ⟨1⟩ (.declareBlockers #[(ltDefId, ltId)]))
  let (gBr0, brId) := pvAddPerm pvMain pvBrontotherium ⟨0⟩
  let (gBr0, brDefId) := pvAddPerm gBr0 pvBear ⟨1⟩ (tapped := true)
  let gBrBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gBr0) ⟨0⟩ #[(brId, .player ⟨1⟩)] #[.permanent brDefId]) #[true])
  let gBrDone := pvFinishCombat (mustApply gBrBlk ⟨1⟩ (.declareBlockers #[(brDefId, brId)]))
  let (gCc0, ccId) := pvAddPerm pvMain pvCrestedCraghorn ⟨0⟩ (summoningSick := true)
  let (gCc0, ccDefId) := pvAddPerm gCc0 pvBear ⟨1⟩ (tapped := true)
  let gCcBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gCc0) ⟨0⟩ #[(ccId, .player ⟨1⟩)] #[.permanent ccDefId]) #[true])
  let trioOk :=
    (gLtDone.object! ltId).isOnBattlefield && (gLtDone.findObject? ltDefId).isNone &&
    (gBrDone.player ⟨1⟩).life == 17 &&
    !(gCcBlk.object! ccDefId).status.tapped && !(gCcBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (v) Tapping a provoked mana dork after Provoke resolves makes it unable to block!
  let (gMd0, mdAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gMd0, mdDorkId) := pvAddPerm gMd0 pvManaDork ⟨1⟩ (tapped := true)
  let gMdAcc := pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gMd0) ⟨0⟩ #[(mdAtkId, .player ⟨1⟩)] #[.permanent mdDorkId]) #[true]
  let gMdOppPrio := mustApply gMdAcc ⟨0⟩ .pass
  let gMdTapped := pvPassToBlockers (mustApply gMdOppPrio ⟨1⟩ (.activateManaAbility mdDorkId 0 #[.colored .green]))
  let manaDorkOk :=
    (gMdTapped.object! mdDorkId).status.tapped &&
    (gMdTapped.apply ⟨1⟩ (.declareBlockers #[])).isOk
  -- (vi) Stun counter (CR 122.1d): Provoke removes 1 stun counter instead of untapping (stays tapped ->
  --      unable to block), but if another spell then untaps it, the installed requirement forces the block!
  let (gSt0, stAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gSt0, stDefId) := pvAddPerm gSt0 pvBear ⟨1⟩ (tapped := true)
  let gSt0 := gSt0.recordPutCounters stDefId .stun 1
  let gStAcc := pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gSt0) ⟨0⟩ #[(stAtkId, .player ⟨1⟩)] #[.permanent stDefId]) #[true]
  let gStBlk := pvPassToBlockers gStAcc
  let gStUntap0 := pvEveryColor (addToHand gStAcc pvUntapSpell ⟨0⟩) ⟨0⟩ 4
  let untapCid := (handCardNamed gStUntap0 ⟨0⟩ "Untap Spell Provoke Test").id
  let gStUntapBlk := pvPassToBlockers (Idle.settle (mustApply (proposeTargeted gStUntap0 ⟨0⟩ untapCid (.permanent stDefId)) ⟨0⟩ .pay) 20)
  let stunOk :=
    (gStBlk.object! stDefId).status.tapped &&
    (gStBlk.object! stDefId).status.counterCount .stun == 0 &&
    (gStBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gStUntapBlk.object! stDefId).status.tapped &&
    !(gStUntapBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gStUntapBlk.apply ⟨1⟩ (.declareBlockers #[(stDefId, stAtkId)])).isOk
  -- (vii) `cantBecomeUntapped`, blocking restrictions (`can't block`, Decayed, Unleash+counter,
  --       Suspected), and blocking tax (CR 509.1c): all legal targets, restrictions still untap
  --       and don't force blocking; blocking tax is not forced to be paid!
  let (gCu0, cuAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gCu0, cuDefId) := pvAddPerm gCu0 pvBear ⟨1⟩ (tapped := true)
  let gCu0 := addAttachedAura gCu0 pvCantUntapAura (gCu0.object! cuDefId) ⟨0⟩ ⟨0⟩
  let gCuBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gCu0) ⟨0⟩ #[(cuAtkId, .player ⟨1⟩)] #[.permanent cuDefId]) #[true])
  let cantUntapOk := (gCuBlk.object! cuDefId).status.tapped && (gCuBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  let (gCb0, cbAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gCb0, cbDefId) := pvAddPerm gCb0 pvCantBlockBear ⟨1⟩ (tapped := true)
  let gCbBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gCb0) ⟨0⟩ #[(cbAtkId, .player ⟨1⟩)] #[.permanent cbDefId]) #[true])
  let (gDc0, dcAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gDc0, dcDefId) := pvAddPerm gDc0 pvDecayedBear ⟨1⟩ (tapped := true)
  let gDcBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gDc0) ⟨0⟩ #[(dcAtkId, .player ⟨1⟩)] #[.permanent dcDefId]) #[true])
  let (gUl0, ulAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gUl0, ulDefId) := pvAddPerm gUl0 pvUnleashBear ⟨1⟩ (tapped := true)
  let gUl0 := gUl0.recordPutCounters ulDefId .plusOnePlusOne 1
  let gUlBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gUl0) ⟨0⟩ #[(ulAtkId, .player ⟨1⟩)] #[.permanent ulDefId]) #[true])
  let (gTx0, txAtkId) := pvAddPerm (pvEveryColor pvMain ⟨1⟩ 6) pvGoblinGrappler ⟨0⟩
  let (gTx0, _) := pvAddPerm gTx0 pvBlockTaxRule ⟨0⟩
  let (gTx0, txDefId) := pvAddPerm gTx0 pvBear ⟨1⟩ (tapped := true)
  let gTxBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gTx0) ⟨0⟩ #[(txAtkId, .player ⟨1⟩)] #[.permanent txDefId]) #[true])
  let restrictionsOk :=
    cantUntapOk &&
    !(gCbBlk.object! cbDefId).status.tapped && (gCbBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gDcBlk.object! dcDefId).status.tapped && (gDcBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gUlBlk.object! ulDefId).status.tapped && (gUlBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gTxBlk.object! txDefId).status.tapped && (gTxBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  deftbladeOk && swoopingTalonOk && krosanVorineOk && trioOk && manaDorkOk && stunOk && restrictionsOk

/-! ### 3. CR 509.1c Blocking Requirement Maximization & Multi-Combat Expiry -/

#guard
  -- (i) Duplicate Provoke multiplicity (CR 702.39b + CR 509.1c):
  --     A1 (`Dual Provoke Test`) provokes B TWICE; A2 (`Goblin Grappler`) provokes B ONCE.
  --     Blocking A1 satisfies 2 requirements vs 1 for A2 -> blocking A2 is REJECTED, A1 REQUIRED!
  let (gM0, a1Id) := pvAddPerm pvMain pvDualProvoke ⟨0⟩
  let (gM0, a2Id) := pvAddPerm gM0 pvGoblinGrappler ⟨0⟩
  let (gM0, bId) := pvAddPerm gM0 pvBigBeast ⟨1⟩ (tapped := true)
  let gMT3 := pvDeclareAndTarget (pvToDeclareAttackers gM0) ⟨0⟩
    #[(a1Id, .player ⟨1⟩), (a2Id, .player ⟨1⟩)] #[.permanent bId, .permanent bId, .permanent bId]
  let gMBlk := pvPassToBlockers (pvResolveAllAccept gMT3 #[true, true, true])
  let multOk :=
    (gMBlk.mustBlockObjectTargets (gMBlk.object! bId)).size == 3 &&
    (gMBlk.optimalMustBlockAssignments ⟨1⟩).1 == 2 &&
    !(gMBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gMBlk.apply ⟨1⟩ (.declareBlockers #[(bId, a2Id)])).isOk &&
    (gMBlk.apply ⟨1⟩ (.declareBlockers #[(bId, a1Id)])).isOk
  -- (ii) Joint optimization: Provoke (`A1 -> B1`) + `mustBeBlockedIfAble` (`A2`), defender has `B1` & `B2`.
  --      Optimal satisfies 2 requirements (`B1 -> A1`, `B2 -> A2`); blocking only `B1 -> A2` (score 1) is REJECTED!
  let (gJ0, ja1Id) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gJ0, ja2Id) := pvAddPerm gJ0 pvMustBeBlockedOne ⟨0⟩
  let (gJ0, jb1Id) := pvAddPerm gJ0 pvBear ⟨1⟩ (tapped := false)
  let (gJ0, jb2Id) := pvAddPerm gJ0 pvBigBeast ⟨1⟩ (tapped := false)
  let gJBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gJ0) ⟨0⟩ #[(ja1Id, .player ⟨1⟩), (ja2Id, .player ⟨1⟩)] #[.permanent jb1Id]) #[true])
  let jointOk :=
    (gJBlk.optimalMustBlockAssignments ⟨1⟩).1 == 2 &&
    !(gJBlk.apply ⟨1⟩ (.declareBlockers #[(jb1Id, ja2Id)])).isOk &&
    !(gJBlk.apply ⟨1⟩ (.declareBlockers #[(jb1Id, ja1Id)])).isOk &&
    (gJBlk.apply ⟨1⟩ (.declareBlockers #[(jb1Id, ja1Id), (jb2Id, ja2Id)])).isOk
  -- (iii) Menace + Provoke: (a) 1 defender creature -> not able to block (max 0, empty OK);
  --       (b) 2 defender creatures -> MUST double-block the Menace provoker (max 1, empty rejected)!
  let (gMn1, mn1Atk) := pvAddPerm pvMain pvMenaceProvoke ⟨0⟩
  let (gMn1, mn1B1) := pvAddPerm gMn1 pvBear ⟨1⟩ (tapped := true)
  let gMn1Blk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gMn1) ⟨0⟩ #[(mn1Atk, .player ⟨1⟩)] #[.permanent mn1B1]) #[true])
  let (gMn2, mn2Atk) := pvAddPerm pvMain pvMenaceProvoke ⟨0⟩
  let (gMn2, mn2B1) := pvAddPerm gMn2 pvBear ⟨1⟩ (tapped := true)
  let (gMn2, mn2B2) := pvAddPerm gMn2 pvBigBeast ⟨1⟩ (tapped := false)
  let gMn2Blk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gMn2) ⟨0⟩ #[(mn2Atk, .player ⟨1⟩)] #[.permanent mn2B1]) #[true])
  let menaceOk :=
    (gMn1Blk.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    (gMn1Blk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gMn2Blk.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    !(gMn2Blk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gMn2Blk.apply ⟨1⟩ (.declareBlockers #[(mn2B1, mn2Atk), (mn2B2, mn2Atk)])).isOk
  -- (iv) `cantBlockAlone` + Provoke: unforced alone, recruits helper when available!
  let (gAl1, al1Atk) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gAl1, al1B) := pvAddPerm gAl1 pvCantBlockAlone ⟨1⟩ (tapped := true)
  let gAl1Blk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gAl1) ⟨0⟩ #[(al1Atk, .player ⟨1⟩)] #[.permanent al1B]) #[true])
  let (gAl2, al2Atk) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gAl2, al2B) := pvAddPerm gAl2 pvCantBlockAlone ⟨1⟩ (tapped := true)
  let (gAl2, al2Helper) := pvAddPerm gAl2 pvBear ⟨1⟩ (tapped := false)
  let gAl2Blk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gAl2) ⟨0⟩ #[(al2Atk, .player ⟨1⟩)] #[.permanent al2B]) #[true])
  let cantBlockAloneOk :=
    (gAl1Blk.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    (gAl1Blk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gAl2Blk.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    !(gAl2Blk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gAl2Blk.apply ⟨1⟩ (.declareBlockers #[(al2B, al2Atk), (al2Helper, al2Atk)])).isOk
  -- (v) Extra combat phase expiry (CR 511.2 / 500.5 / 702.39a "this combat"):
  --     In Combat 1, Swooping Talon (keeps flying) provokes Bear -> `mustBlockObject` installed
  --     until end of combat. After Combat 1 ends, extra Combat 2 starts (Talon loses flying &
  --     declines Combat 2's Provoke) -> Combat 1's requirement has EXPIRED so Bear isn't forced!
  let (gEc0, ecAtkId) := pvAddPerm pvMain pvSwoopingTalon ⟨0⟩
  let (gEc0, ecDefId) := pvAddPerm gEc0 pvBear ⟨1⟩ (tapped := false)
  let gEc0 := addToHand gEc0 pvExtraCombat ⟨0⟩
  let gEc1Blk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gEc0) ⟨0⟩ #[(ecAtkId, .player ⟨1⟩)] #[.permanent ecDefId]) #[true])
  let hadReqInCombat1 := !(gEc1Blk.mustBlockObjectTargets (gEc1Blk.object! ecDefId)).isEmpty
  let gEcPost := pvEveryColor (pvFinishCombat (mustApply gEc1Blk ⟨1⟩ (.declareBlockers #[]))) ⟨0⟩ 8
  let expiredAfterCombat1 := (gEcPost.mustBlockObjectTargets (gEcPost.object! ecDefId)).isEmpty
  let ecSpellId := (handCardNamed gEcPost ⟨0⟩ "Extra Combat Provoke Test").id
  let gEcCast := Idle.settle (mustApply (mustApply gEcPost ⟨0⟩ (.cast ecSpellId)) ⟨0⟩ .pay) 20
  let gEc2Atk := pvToDeclareAttackers gEcCast
  -- Attack in Combat 2, decline Provoke, remove flying -> Combat 1 requirement MUST NOT persist!
  let gEc2Dec := pvEveryColor (pvResolveAllAccept
    (pvDeclareAndTarget gEc2Atk ⟨0⟩ #[(ecAtkId, .player ⟨1⟩)] #[.permanent ecDefId]) #[false]) ⟨0⟩ 4
  let gEc2Blk := pvPassToBlockers (Idle.settle (mustApply (mustApply gEc2Dec ⟨0⟩ (.activate ecAtkId 0)) ⟨0⟩ .pay) 20)
  let extraCombatExpiryOk :=
    hadReqInCombat1 && expiredAfterCombat1 &&
    (gEc2Blk.mustBlockObjectTargets (gEc2Blk.object! ecDefId)).isEmpty &&
    (gEc2Blk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  multOk && jointOk && menaceOk && cantBlockAloneOk && extraCombatExpiryOk

/-! ### 4. Non-Trigger Guards, Planeswalker & Battle Attacks, Mid-Stack Edge Cases & Explicit Wording -/

#guard
  -- (i) Myriad entering attacking (CR 508.3a / 508.4 / 702.116) does NOT trigger Provoke on token copies!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let oppA := (g3p0.livingOpponents ap3)[0]!.id
  let oppB := (g3p0.livingOpponents ap3)[1]!.id
  let (gMy0, myAtkId) := pvAddPerm g3p0 pvMyriadProvoke ap3
  let (gMy0, myDefA) := pvAddPerm gMy0 pvBear oppA (tapped := true)
  let (gMy0, myDefB) := pvAddPerm gMy0 pvBear oppB (tapped := true)
  let gMyTgt := pvDeclareAndTarget (pvToDeclareAttackers gMy0) ap3 #[(myAtkId, .player oppA)] #[.permanent myDefA]
  let gMyRes := pvPassToBlockers (pvResolveAllAccept gMyTgt #[true, true])
  let myriadNoTriggerOk :=
    !(gMyRes.object! myDefA).status.tapped &&
    (gMyRes.object! myDefB).status.tapped &&
    (gMyRes.mustBlockObjectTargets (gMyRes.object! myDefB)).isEmpty
  -- (ii) Attacking a Planeswalker (CR 506.2 / 508.5) and attacking a Siege Battle (CR 310.9b,d / 508.5)
  let (gPw0, pwAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gPw0, pwId) := pvAddPerm gPw0 pvPlaneswalker ⟨1⟩
  let gPw0 := gPw0.recordPutCounters pwId .loyalty 4
  let (gPw0, pwDefId) := pvAddPerm gPw0 pvBear ⟨1⟩ (tapped := true)
  let gPwBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gPw0) ⟨0⟩ #[(pwAtkId, .planeswalker pwId)] #[.permanent pwDefId]) #[true])
  let planeswalkerOk :=
    !(gPwBlk.object! pwDefId).status.tapped &&
    !(gPwBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gPwBlk.apply ⟨1⟩ (.declareBlockers #[(pwDefId, pwAtkId)])).isOk
  let (gBt0, btAtkId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gBt0, btId) := pvAddPerm gBt0 pvSiegeBattle ⟨0⟩
  let gBt0 := gBt0.recordPutCounters btId .defense 4
  let gBt0 := gBt0.record (GameEvent.protectorChanged gBt0.turnNumber
    (gBt0.snapshot (gBt0.object! btId)) (some ⟨1⟩))
  let (gBt0, btDefId) := pvAddPerm gBt0 pvBear ⟨1⟩ (tapped := true)
  let gBtBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gBt0) ⟨0⟩ #[(btAtkId, .battle btId)] #[.permanent btDefId]) #[true])
  let battleOk :=
    !(gBtBlk.object! btDefId).status.tapped &&
    !(gBtBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gBtBlk.apply ⟨1⟩ (.declareBlockers #[(btDefId, btAtkId)])).isOk
  -- (iii) Mid-stack source changes: provoker destroyed / bounced / blinked (CR 400.7) / phased out
  --       (CR 702.26b) / removed from combat (CR 506.4) / loses abilities (CR 113.7a) ->
  --       target is STILL legal via CR 508.5 LKI, and accepting STILL untaps the target creature!
  let testSourceResponse (spell : CardDef) (caster : PlayerId) : Bool :=
    let (gs0, sAtk) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
    let (gs0, sDef) := pvAddPerm gs0 pvBear ⟨1⟩ (tapped := true)
    let gs0 := addToHand gs0 spell caster
    let gsStack := pvEveryColor (pvDeclareAndTarget (pvToDeclareAttackers gs0) ⟨0⟩ #[(sAtk, .player ⟨1⟩)] #[.permanent sDef]) caster 6
    let gsPrio := if caster == ⟨0⟩ then gsStack else mustApply gsStack ⟨0⟩ .pass
    let cid := (handCardNamed gsPrio caster spell.name).id
    let gsCast :=
      if spell.name == "Dress Down Provoke Test" then
        mustApply (mustApply gsPrio caster (.cast cid)) caster .pay
      else
        mustApply (proposeTargeted gsPrio caster cid (.permanent sAtk)) caster .pay
    let gsResolved := pvResolveAllAccept gsCast #[true]
    !(gsResolved.object! sDef).status.tapped &&
      if spell.name == "Dress Down Provoke Test" then
        let gsBlk := pvPassToBlockers gsResolved
        !(gsBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
      else if spell.name == "Remove Combat Provoke Test" then
        -- CR 506.4 / 508.8: removed from combat while staying on battlefield;
        -- no attackers remain so Declare Blockers is skipped straight to End of Combat!
        (gsResolved.object! sAtk).isOnBattlefield &&
        !(gsResolved.object! sAtk).status.attacking &&
        (skipTo gsResolved .endOfCombat 20).step == .endOfCombat
      else
        -- CR 508.8: sole attacker departed/phased out, so no mustBlockObject
        -- requirement is installed and Declare Blockers is skipped straight to End of Combat!
        (gsResolved.mustBlockObjectTargets (gsResolved.object! sDef)).isEmpty &&
        (skipTo gsResolved .endOfCombat 20).step == .endOfCombat
  -- Also test Remove From Combat when a SECOND attacker remains attacking so Declare Blockers IS reached:
  -- sDef untaps and is NOT forced to block the removed-from-combat provoker (or the other attacker)!
  let (gRc0, rcProvId) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gRc0, rcOtherId) := pvAddPerm gRc0 pvBear ⟨0⟩
  let (gRc0, rcDefId) := pvAddPerm gRc0 pvBear ⟨1⟩ (tapped := true)
  let gRc0 := addToHand gRc0 pvRemoveFromCombatSpell ⟨0⟩
  let gRcStack := pvEveryColor (pvDeclareAndTarget (pvToDeclareAttackers gRc0) ⟨0⟩
    #[(rcProvId, .player ⟨1⟩), (rcOtherId, .player ⟨1⟩)] #[.permanent rcDefId]) ⟨0⟩ 4
  let rcCid := (handCardNamed gRcStack ⟨0⟩ "Remove Combat Provoke Test").id
  let gRcBlk := pvPassToBlockers (pvResolveAllAccept
    (mustApply (proposeTargeted gRcStack ⟨0⟩ rcCid (.permanent rcProvId)) ⟨0⟩ .pay) #[true])
  let removeFromCombatMultiAtkOk :=
    !(gRcBlk.object! rcDefId).status.tapped &&
    !(gRcBlk.object! rcProvId).status.attacking &&
    (gRcBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk
  let midStackSourceOk :=
    testSourceResponse pvBolt ⟨1⟩ &&
    testSourceResponse pvBounce ⟨1⟩ &&
    testSourceResponse pvBlink ⟨0⟩ &&
    testSourceResponse pvPhaseOutSpell ⟨1⟩ &&
    testSourceResponse pvRemoveFromCombatSpell ⟨0⟩ &&
    removeFromCombatMultiAtkOk &&
    testSourceResponse pvDressDown ⟨1⟩
  -- (iv) Mid-stack target changes -> CR 608.2b fizzle (stolen, gained Hexproof, gained Prot Red
  --      even AFTER red provoker already died via LKI Protection CR 702.16b / 113.7a, phased out)!
  let (gFz0, fzAtk) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gFz0, fzDef) := pvAddPerm gFz0 pvBear ⟨1⟩ (tapped := true)
  let gFz0 := addToHand (addToHand (addToHand (addToHand gFz0 pvStealSpell ⟨0⟩) pvGrantHexproofSpell ⟨1⟩) pvGrantProtRedSpell ⟨1⟩) pvBolt ⟨1⟩
  let gFzStack := pvEveryColor (pvEveryColor (pvDeclareAndTarget (pvToDeclareAttackers gFz0) ⟨0⟩ #[(fzAtk, .player ⟨1⟩)] #[.permanent fzDef]) ⟨0⟩ 6) ⟨1⟩ 6
  -- Steal target -> no longer controlled by defending player -> fizzles (stays tapped)!
  let stealCid := (handCardNamed gFzStack ⟨0⟩ "Steal Provoke Test").id
  let gFzSteal := pvPassToBlockers (pvResolveAllAccept (mustApply (proposeTargeted gFzStack ⟨0⟩ stealCid (.permanent fzDef)) ⟨0⟩ .pay) #[true])
  -- Opponent grants Hexproof -> fizzles (stays tapped)!
  let gFzOpp := mustApply gFzStack ⟨0⟩ .pass
  let hexCid := (handCardNamed gFzOpp ⟨1⟩ "Grant Hexproof Provoke Test").id
  let gFzHex := pvPassToBlockers (pvResolveAllAccept (mustApply (proposeTargeted gFzOpp ⟨1⟩ hexCid (.permanent fzDef)) ⟨1⟩ .pay) #[true])
  -- Opponent kills Goblin Grappler AND grants Protection from Red -> LKI Protection still fizzles!
  let boltCid := (handCardNamed gFzOpp ⟨1⟩ "Bolt Provoke Test").id
  let gFzBolt := mustApply (proposeTargeted gFzOpp ⟨1⟩ boltCid (.permanent fzAtk)) ⟨1⟩ .pay
  let gFzBoltRes := mustApply (mustApply (mustApply gFzBolt ⟨1⟩ .pass) ⟨0⟩ .pass) ⟨0⟩ .pass
  let protCid := (handCardNamed gFzBoltRes ⟨1⟩ "Grant Prot Red Provoke Test").id
  let gFzLkiProt := pvResolveAllAccept (mustApply (proposeTargeted gFzBoltRes ⟨1⟩ protCid (.permanent fzDef)) ⟨1⟩ .pay) #[true]
  let fizzleOk :=
    (gFzSteal.object! fzDef).status.tapped &&
    (gFzHex.object! fzDef).status.tapped &&
    (gFzLkiProt.findObject? fzAtk).isNone &&
    (gFzLkiProt.object! fzDef).status.tapped
  -- (v) Stifle countering Provoke trigger & explicit CR 702.39a wording gameplay parity
  let (gSf0, sfAtk) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
  let (gSf0, sfDef) := pvAddPerm gSf0 pvBear ⟨1⟩ (tapped := true)
  let gSf0 := addToHand gSf0 pvStifle ⟨1⟩
  let gSfStack := pvEveryColor (pvDeclareAndTarget (pvToDeclareAttackers gSf0) ⟨0⟩ #[(sfAtk, .player ⟨1⟩)] #[.permanent sfDef]) ⟨1⟩ 4
  let trigStackId := gSfStack.stack[0]!.objectId
  let gSfOpp := mustApply gSfStack ⟨0⟩ .pass
  let sfCid := (handCardNamed gSfOpp ⟨1⟩ "Stifle Provoke Test").id
  let gSfDone := pvPassToBlockers (Idle.settle (mustApply (proposeTargeted gSfOpp ⟨1⟩ sfCid (.card trigStackId)) ⟨1⟩ .pay) 20)
  let (gEx0, exAtk) := pvAddPerm pvMain pvExplicit702_39a ⟨0⟩
  let (gEx0, exDef) := pvAddPerm gEx0 pvBear ⟨1⟩ (tapped := true)
  let gExBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gEx0) ⟨0⟩ #[(exAtk, .player ⟨1⟩)] #[.permanent exDef]) #[true])
  let stifleAndExplicitOk :=
    (gSfDone.object! sfDef).status.tapped &&
    (gSfDone.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    !(gExBlk.object! exDef).status.tapped &&
    !(gExBlk.apply ⟨1⟩ (.declareBlockers #[])).isOk &&
    (gExBlk.apply ⟨1⟩ (.declareBlockers #[(exDef, exAtk)])).isOk
  myriadNoTriggerOk && planeswalkerOk && battleOk && midStackSourceOk && fizzleOk && stifleAndExplicitOk

/-! ### 5. CR 702.39b Cumulative Multiple Instances, CR 603.2d Doubling, Layers 1a/3/6 & Morph -/

#guard
  -- (i) Hunter Sliver: grants Provoke to all Slivers (incl. opponent's); two Hunter Slivers grant
  --     2 cumulative Provoke instances (CR 702.39b); losing Sliver subtype removes own Provoke
  --     while still granting to other Slivers (2013-07-01 ruling); Layer 3 `Sliver → Goblin`
  --     text change redirects grant to Goblins!
  let (gHs0, _hs1) := pvAddPerm (pvEveryColor pvMain ⟨0⟩ 6) pvHunterSliver ⟨0⟩
  let (gHs0, _hs2) := pvAddPerm gHs0 pvHunterSliver ⟨0⟩
  let (gHs0, mySliv) := pvAddPerm gHs0 pvSliver ⟨0⟩
  let (gHs0, oppSliv) := pvAddPerm gHs0 pvSliver ⟨1⟩
  let (gHs0, oppGob) := pvAddPerm gHs0 pvGoblinVanilla ⟨1⟩
  let (gHs0, myGob) := pvAddPerm gHs0 pvGoblinVanilla ⟨0⟩
  let dualSliverOk :=
    gHs0.provokeCount (gHs0.object! mySliv) == 2 &&
    gHs0.provokeCount (gHs0.object! oppSliv) == 2 &&
    gHs0.provokeCount (gHs0.object! myGob) == 0
  -- Attack with mySliv -> triggers TWICE, targeting oppSliv and oppGob
  let gHsT2 := pvDeclareAndTarget (pvToDeclareAttackers gHs0) ⟨0⟩ #[(mySliv, .player ⟨1⟩)] #[.permanent oppSliv, .permanent oppGob]
  let gHsBlk := pvPassToBlockers (pvResolveAllAccept gHsT2 #[true, true])
  let dualSliverCombatOk :=
    (gHsBlk.optimalMustBlockAssignments ⟨1⟩).1 == 2 &&
    !(gHsBlk.apply ⟨1⟩ (.declareBlockers #[(oppSliv, mySliv)])).isOk &&
    (gHsBlk.apply ⟨1⟩ (.declareBlockers #[(oppSliv, mySliv), (oppGob, mySliv)])).isOk
  -- Layer 3 text change on Hunter Sliver: `Sliver → Goblin` (CR 612.2 changes both subtype line & text)
  let (gTc0, tcHs) := pvAddPerm pvMain pvHunterSliver ⟨0⟩
  let (gTc0, tcSliv) := pvAddPerm gTc0 pvSliver ⟨0⟩
  let (gTc0, tcGob) := pvAddPerm gTc0 pvGoblinVanilla ⟨0⟩
  let gTcDone := gTc0.createEffect
    (.layered (.objects #[tcHs]) (.text (.replaceCreatureType .sliver .goblin)) .indefinite)
  let textChangeOk :=
    !gTcDone.hasProvoke (gTcDone.object! tcSliv) &&
    gTcDone.hasSubtype (gTcDone.object! tcHs) .goblin &&
    !gTcDone.hasSubtype (gTcDone.object! tcHs) .sliver &&
    gTcDone.hasProvoke (gTcDone.object! tcHs) &&
    gTcDone.hasProvoke (gTcDone.object! tcGob)
  -- Hunter Sliver subtype change (`All creatures are Goblins`) -> loses own Sliver subtype & Provoke
  let (gSub0, subHs) := pvAddPerm pvMain pvHunterSliver ⟨0⟩
  let (gSub0, _) := pvAddPerm gSub0 pvBecomeGoblin ⟨0⟩
  let loseSubtypeOk := !gSub0.hasProvoke (gSub0.object! subHs)
  -- (ii) CR 603.2d trigger doubling: attack doubler & permanent doubler double Provoke (2 triggers);
  --      combat-damage-only doubler does NOT (1 trigger)!
  let triggerCountWith (doubler : CardDef) : Nat :=
    let (gd0, dAtk) := pvAddPerm pvMain pvGoblinGrappler ⟨0⟩
    let (gd0, _) := pvAddPerm gd0 doubler ⟨0⟩
    let (gd0, dDef) := pvAddPerm gd0 pvBear ⟨1⟩ (tapped := true)
    let gd1 := pvDeclareAndTarget (pvToDeclareAttackers gd0) ⟨0⟩ #[(dAtk, .player ⟨1⟩)]
      #[.permanent dDef, .permanent dDef, .permanent dDef]
    gd1.stack.size
  let doublingOk :=
    triggerCountWith pvAttackDoubler == 2 &&
    triggerCountWith pvPermDoubler == 2 &&
    triggerCountWith pvEtbDoubler == 1
  -- (iii) Layers 1a/3/6: Clone, Equipment, Aura, Emblem, `Max speed —` (CR 702.178a speed-4 grant; CR 113.6 / 702.178b zone inheritance),
  --       `Solved —`, `∞ —`, Backup, temporary grant + cleanup expiry (CR 514.2), selective loseKeywords,
  --       timestamps, cantHaveKeywords, CR 613.8 dependencies, predicates, Morph (CR 708.2a), & DFC (CR 712.15)
  let (gCl0, ggClId) := pvAddPerm (addToHand (pvEveryColor pvMain ⟨0⟩ 6) pvClone ⟨0⟩) pvGoblinGrappler ⟨1⟩
  let clCid := (handCardNamed gCl0 ⟨0⟩ "Clone Provoke Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clCid)) ⟨0⟩ .pay
  let gClPaused := mustApply (mustApply gClCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClEnd :=
    match gClPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some ggClId) with
      | some cId => Idle.settle (mustApply gClPaused p (.chooseReplacement cId)) 20
      | none => Idle.settle gClPaused 20
    | _ => Idle.settle gClPaused 20
  let cloneOk := (gClEnd.permanentsOf ⟨0⟩).any (fun o => gClEnd.hasProvoke o)
  -- Equipment, Aura, Emblem, Token, Solved Case, `∞ —`, and Backup 1 grants
  let (gEq0, eqBearId) := pvAddPerm pvMain pvBear ⟨0⟩
  let gEq0 := addAttachedAura gEq0 pvEquipProvoke (gEq0.object! eqBearId) ⟨0⟩ ⟨0⟩
  let (gAu0, auBearId) := pvAddPerm pvMain pvBear ⟨0⟩
  let gAu0 := addAttachedAura gAu0 pvAuraProvoke (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let gEmb0 := addToHand (pvEveryColor (addPermanent pvMain pvBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) pvEmblemProvoke ⟨0⟩
  let embCid := (handCardNamed gEmb0 ⟨0⟩ "Emblem Provoke Test").id
  let gEmbRes := Idle.settle (mustApply (mustApply gEmb0 ⟨0⟩ (.cast embCid)) ⟨0⟩ .pay) 20
  let embBear := namedPermanent gEmbRes "Bear Provoke Test"
  let gTok0 := addToHand (pvEveryColor pvMain ⟨0⟩ 4) pvTokenProvoke ⟨0⟩
  let tokCid := (handCardNamed gTok0 ⟨0⟩ "Token Provoke Test").id
  let gTokRes := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokCid)) ⟨0⟩ .pay) 20
  let tokOk := gTokRes.battlefield.any (fun o => o.printed.isToken && gTokRes.hasProvoke o)
  let (gCase0, caseBearId) := pvAddPerm pvMain pvBear ⟨0⟩
  let (gCase0, caseId) := pvAddPerm gCase0 pvSolvedProvoke ⟨0⟩
  let gCaseSolved := gCase0.record (GameEvent.designation gCase0.turnNumber
    (gCase0.snapshot (gCase0.object! caseId)) .solved true (cause := .gameRule .triggeredAbility))
  let (gInf0, infId) := pvAddPerm pvMain pvInfinityProvoke ⟨0⟩
  let gInfOn := gInf0.applyAbilityEffect ⟨0⟩
    { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gBak0 := addToHand (pvEveryColor (addPermanent pvMain pvBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) pvBackupProvoke ⟨0⟩
  let bakBearId := (namedPermanent gBak0 "Bear Provoke Test").id
  let bakCid := (handCardNamed gBak0 ⟨0⟩ "Backup Provoke Test").id
  let gBakCast := mustApply (mustApply gBak0 ⟨0⟩ (.cast bakCid)) ⟨0⟩ .pay
  let gBakTrig := mustApply (mustApply gBakCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBakRes := Idle.settle (pvChooseTarget gBakTrig (.permanent bakBearId)) 20
  let extraGrantsOk :=
    gEq0.hasProvoke (gEq0.object! eqBearId) &&
    gAu0.hasProvoke (gAu0.object! auBearId) &&
    gEmbRes.hasProvoke embBear &&
    tokOk &&
    !gCase0.hasProvoke (gCase0.object! caseBearId) &&
    gCaseSolved.hasProvoke (gCaseSolved.object! caseBearId) &&
    !gInf0.hasProvoke (gInf0.object! infId) &&
    gInfOn.hasProvoke (gInfOn.object! infId) &&
    gBakRes.hasProvoke (gBakRes.object! bakBearId) &&
    (gBakRes.object! bakBearId).status.plusOnePlusOne == 1
  -- `Max speed — Provoke`: speed-4 grant active at speed 4 and inactive at speed 3 (CR 702.178a); inactive in hand/graveyard because Provoke functions on the battlefield (CR 113.6, inherited via CR 702.178b)!
  let gSp3 := pvMain.record (GameEvent.speedSet pvMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gSp4 := pvMain.record (GameEvent.speedSet pvMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let (gMs3, ms3Id) := pvAddPerm gSp3 pvMaxSpeedProvoke ⟨0⟩
  let (gMs4, ms4Id) := pvAddPerm gSp4 pvMaxSpeedProvoke ⟨0⟩
  let (gMs4Hand, ms4HandObj) := gMs4.allocObject pvMaxSpeedProvoke ⟨0⟩ (.hand ⟨0⟩) none
  let (gMs4Gy, ms4GyObj) := gMs4.allocObject pvMaxSpeedProvoke ⟨0⟩ (.graveyard ⟨0⟩) none
  let maxSpeedOk :=
    !gMs3.hasProvoke (gMs3.object! ms3Id) &&
    gMs4.hasProvoke (gMs4.object! ms4Id) &&
    !gMs4Hand.hasProvoke (gMs4Hand.object! ms4HandObj.id) &&
    !gMs4Gy.hasProvoke (gMs4Gy.object! ms4GyObj.id)
  -- Temporary grant + CR 514.2 cleanup expiry, selective loseKeywords, timestamps, cantHaveKeywords,
  -- CR 613.8 dependencies, predicates, Morph masking (CR 708.2a / 708.8), and DFC transform (CR 712.15)
  let (gTmp0, tmpId) := pvAddPerm (pvEveryColor pvMain ⟨0⟩ 4) pvBear ⟨0⟩
  let gTmp0 := addToHand gTmp0 pvGrantProvokeTemp ⟨0⟩
  let tmpCid := (handCardNamed gTmp0 ⟨0⟩ "Grant Provoke Temp Test").id
  let gTmpGrant := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpCid (.permanent tmpId)) ⟨0⟩ .pay) 20
  let gTmpNext := skipTo (skipTo gTmpGrant .upkeep 60) .precombatMain 40
  let (gLose0, loseId) := pvAddPerm (addPermanent pvMain pvStaticLoseProvoke ⟨1⟩ ⟨1⟩) pvGoblinGrappler ⟨0⟩
  let (gTsA, tsAId) := pvAddPerm (addPermanent (addPermanent pvMain pvStaticLoseProvoke ⟨0⟩ ⟨0⟩) pvStaticGrant ⟨0⟩ ⟨0⟩) pvBear ⟨0⟩
  let (gTsB, tsBId) := pvAddPerm (addPermanent (addPermanent pvMain pvStaticGrant ⟨0⟩ ⟨0⟩) pvStaticLoseProvoke ⟨0⟩ ⟨0⟩) pvBear ⟨0⟩
  let (gCh0, chId) := pvAddPerm (addPermanent (addPermanent pvMain pvCantHaveProvoke ⟨1⟩ ⟨1⟩) pvStaticGrant ⟨0⟩ ⟨0⟩) pvGoblinGrappler ⟨0⟩
  let (gDepA, depAId) := pvAddPerm (addPermanent (addPermanent pvMain pvDepVigilance ⟨0⟩ ⟨0⟩) pvStaticGrant ⟨0⟩ ⟨0⟩) pvBear ⟨0⟩
  let (gDepB, depBId) := pvAddPerm (addPermanent (addPermanent pvMain pvStaticGrant ⟨0⟩ ⟨0⟩) pvDepVigilance ⟨0⟩ ⟨0⟩) pvBear ⟨0⟩
  let (gPred0, prPv) := pvAddPerm (addPermanent (addPermanent pvMain pvPredBuff ⟨0⟩ ⟨0⟩) pvWithoutCantBlock ⟨0⟩ ⟨0⟩) pvGoblinGrappler ⟨1⟩
  let (gPred0, prBr) := pvAddPerm gPred0 pvBear ⟨1⟩
  let (gDfc0, dfcId) := pvAddPerm pvMain pvDfcProvoke ⟨0⟩
  let gDfcBack := gDfc0.transformPermanent ⟨0⟩ (some dfcId)
  let gM0 := addToHand (pvEveryColor pvMain ⟨0⟩ 8) pvMorphProvoke ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Morph Provoke Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm? := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm? with
    | some mp =>
      !gMRes.hasProvoke mp &&
      (let gUp := Idle.settle (mustApply (mustApply (pvEveryColor gMRes ⟨0⟩ 4) ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gUp.object! mp.id
       !upObj.status.faceDown && gUp.hasProvoke upObj && !gUp.objectHasNoAbilities upObj)
    | none => false
  let layersOk :=
    cloneOk && extraGrantsOk && maxSpeedOk &&
    gTmpGrant.hasProvoke (gTmpGrant.object! tmpId) &&
    !gTmpNext.hasProvoke (gTmpNext.object! tmpId) &&
    !gLose0.hasProvoke (gLose0.object! loseId) &&
    gTsA.hasProvoke (gTsA.object! tsAId) &&
    !gTsB.hasProvoke (gTsB.object! tsBId) &&
    !gCh0.hasProvoke (gCh0.object! chId) &&
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId) &&
    gPred0.power (gPred0.object! prPv) == 3 &&
    gPred0.power (gPred0.object! prBr) == 2 &&
    gPred0.mayDeclareAsBlocker (gPred0.object! prPv) &&
    !gPred0.mayDeclareAsBlocker (gPred0.object! prBr) &&
    !gDfc0.hasProvoke (gDfc0.object! dfcId) &&
    gDfcBack.hasProvoke (gDfcBack.object! dfcId) &&
    morphOk
  dualSliverOk && dualSliverCombatOk && textChangeOk && loseSubtypeOk && doublingOk && layersOk

/-! ### 6. Multiplayer (3-Player FFA & Two-Headed Giant) & `Game.replayEvents` Determinism -/

#guard
  -- (i) 3-player FFA (CR 508.5a): P0 attacks P1 with A1 and P2 with A2 simultaneously.
  --     A1's Provoke can ONLY target P1's creature (not P2's); A2's Provoke can ONLY target P2's!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp1 := (g3p0.livingOpponents ap3)[0]!.id
  let opp2 := (g3p0.livingOpponents ap3)[1]!.id
  let (g3p1, a1Id) := pvAddPerm g3p0 pvGoblinGrappler ap3
  let (g3p1, a2Id) := pvAddPerm g3p1 pvLowlandTracker ap3
  let (g3p1, d1Id) := pvAddPerm g3p1 pvBear opp1 (tapped := true)
  let (g3p1, d2Id) := pvAddPerm g3p1 pvBigBeast opp2 (tapped := true)
  let g3pAtk := mustApply (pvToDeclareAttackers g3p1) ap3
    (pvDeclareAction #[(a1Id, .player opp1), (a2Id, .player opp2)])
  let g3pOrd := pvOrderTriggers g3pAtk
  -- Inspect legal targets of trigger 1 (A1 -> opp1) and trigger 2 (A2 -> opp2)
  let legal1 := pvCurrentLegalTargets g3pOrd
  let g3pT1 := pvChooseTarget g3pOrd legal1[0]!
  let legal2 := pvCurrentLegalTargets g3pT1
  let g3pT2 := pvChooseTarget g3pT1 legal2[0]!
  let g3pBlk := pvPassToBlockers (pvResolveAllAccept g3pT2 #[true, true])
  let threePlayerOk :=
    legal1.size == 1 && legal2.size == 1 && legal1 != legal2 &&
    (legal1 == #[.permanent d1Id] || legal1 == #[.permanent d2Id]) &&
    (legal2 == #[.permanent d1Id] || legal2 == #[.permanent d2Id]) &&
    !(g3pBlk.object! d1Id).status.tapped &&
    !(g3pBlk.object! d2Id).status.tapped
  -- (ii) Two-Headed Giant (CR 805.10b,d,e / 810.7):
  --      Active team attacks defending Head 1 (`def1`) with Menace+Provoke attacker.
  --      Per CR 805.10e, Provoke can ONLY target `def1`'s creature (NOT teammate `def2`'s!).
  --      Per CR 805.10d, during joint Declare Blockers, `def2`'s creature MUST help `def1`'s
  --      provoked creature satisfy Menace so the requirement is obeyed!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let defOpps := g2h0.livingOpponents p0
  let def1 := defOpps[0]!.id
  let def2 := defOpps[1]!.id
  let (g2h1, thAtk) := pvAddPerm g2h0 pvMenaceProvoke p0
  let (g2h1, thDef1) := pvAddPerm g2h1 pvBear def1 (tapped := true)
  let (g2h1, thDef2) := pvAddPerm g2h1 pvBigBeast def2 (tapped := false)
  let g2hAtk := mustApply (pvToDeclareAttackers g2h1) p0 (pvDeclareAction #[(thAtk, .player def1)])
  let thLegal := pvCurrentLegalTargets g2hAtk
  let g2hTgt := pvChooseTarget g2hAtk (.permanent thDef1)
  let g2hBlk := pvPassToBlockers (pvResolveAllAccept g2hTgt #[true])
  let blkChooser := g2hBlk.blockersQueue[0]?.getD def1
  let twoHgOk :=
    thLegal == #[.permanent thDef1] &&
    !(g2hBlk.object! thDef1).status.tapped &&
    (g2hBlk.optimalMustBlockAssignments blkChooser).1 == 1 &&
    !(g2hBlk.apply blkChooser (.declareBlockers #[])).isOk &&
    (g2hBlk.apply blkChooser (.declareBlockers #[(thDef1, thAtk), (thDef2, thAtk)])).isOk
  -- (iii) `Game.replayEvents` determinism across a full Provoke combat
  let (gRep0, rAtk) := pvAddPerm pvMain pvLowlandTracker ⟨0⟩
  let (gRep0, rDef) := pvAddPerm gRep0 pvBear ⟨1⟩ (tapped := true)
  let gRepBlk := pvPassToBlockers (pvResolveAllAccept
    (pvDeclareAndTarget (pvToDeclareAttackers gRep0) ⟨0⟩ #[(rAtk, .player ⟨1⟩)] #[.permanent rDef]) #[true])
  let gRepEnd := pvFinishCombat (mustApply gRepBlk ⟨1⟩ (.declareBlockers #[(rDef, rAtk)]))
  let replayed := gRep0.replayEvents (gRepEnd.events.extract gRep0.events.size gRepEnd.events.size)
  let replayOk :=
    (gRepEnd.object! rAtk).isOnBattlefield &&
    (gRepEnd.findObject? rDef).isNone &&
    (replayed.object! rAtk).isOnBattlefield &&
    (replayed.findObject? rDef).isNone &&
    replayed == gRepEnd
  threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Provoke
