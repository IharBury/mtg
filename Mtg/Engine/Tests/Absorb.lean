import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Absorb (CR 702.64)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.64 (`702.64a`, `702.64b`, `702.64c`):
- Parser, AST, `CountedKeyword.absorb`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasAbsorb`, `KeywordAbility.absorbValues`, `KeywordAbility.expand`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  CR 122.1b non-keyword-counter guard, negative parse guards (word numbers, bare `Absorb`,
  negative counts, `Absorb X`), explicit CR 702.64a static wording equivalence (`"If a source
  would deal damage to this creature, prevent N of that damage."`), and `renderFullOracle`
  structural `BEq CardDef` round-trips across *Lymph Sliver* (official Gatherer Oracle text),
  standalone, reminder-text, inline, duplicate/mixed, `Absorb 0`, noncreature (Planeswalker,
  Vehicle), transforming DFC, Morph, static/tribal/Equipment/Aura/Emblem/token/mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`)/Backup/temporary, keyword-predicate (`with` / `without
  absorb`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.64a core damage-prevention semantics:
  - Partial and full prevention for noncombat and combat damage (attacking & blocking),
    recording exact `DamageEvent.prevented` amounts (`min(d, N)`)
  - `Absorb 0` prevents no damage and emits no `DamageEvent.prevented`
  - Noncreature permanents with Absorb (Planeswalker CR 700.7 / 120.3c preventing loyalty
    removal in combat and noncombat; crewed Vehicle CR 702.122)
  - Exact runtime equivalence with explicit CR 702.64a static wording
  - Damage triggers (`"Whenever this creature is dealt damage"`) suppressed on full prevention
    and firing on partial prevention
  - Indestructible + Absorb still prevents damage (reducing marked damage and Lifelink)
- CR 702.64b per-source, per-event isolation & combat/keyword interactions:
  - Multiple simultaneous sources: multi-blocker combat (two blockers each absorbed separately)
    and mass damage (*Pyroclasm*-style spell across multiple Absorb creatures)
  - Same source at different times: Double strike (first-strike + regular combat damage steps)
    and repeated spells/activations
  - Single source, single event: self-fight (CR 701.14c: single `2 * power` event absorbed once)
    vs. regular fight (CR 701.14a)
  - Trample (CR 702.19b ignoring prevention on lethal assignment) and Deathtouch + Trample
    (CR 702.2c / 702.19b: 1 lethal prevented → survives vs. 2 assigned → 1 dealt → dies)
  - Deathtouch (CR 702.2 / 704.5h), Lifelink (CR 702.15), Wither (CR 702.80), Infect (CR 702.90),
    excess damage (CR 120.10), and departed LKI damage sources (CR 113.7a / 608.2h)
- CR 702.64c cumulative multiple instances & CR 615.12 / 616.1 replacement/prevention interactions:
  - Printed duplicates (`Absorb 1, Absorb 1`), mixed (`Absorb 1, Absorb 2`, `Absorb 2, Absorb 0`),
    dual *Lymph Sliver*s, and printed + lord + Equipment stacking without spurious prompts
  - CR 615.12 unpreventable damage: global (`"Damage can't be prevented this turn."`) and
    combat-only (`"Combat damage can't be prevented."` still allowing noncombat Absorb)
  - CR 616.1 non-commuting interactive ordering:
    - `Absorb 1` + *Furnace of Rath* (`x2`), plus 3-step interleaved `Absorb 1` + `Absorb 2` +
      *Furnace of Rath* (`x2`) proving CR 702.64c separate application
    - `Absorb 0` + *Furnace of Rath* (`x2`): no prompt
    - `Absorb 2` + additive `+2` damage modifier (*Torbran*-style) on 1 damage (CR 615.6 / 614.7a)
    - `Absorb 1` + Shield counter preservation on 1 damage
    - `Absorb 1` + CR 615.7 finite prevention shield preservation
    - `Absorb 1` + *Hyperion, Supreme Hero* (`preventAllButDamageToPermanent 1`)
    - `Absorb 1` + *Panther Habit* (`preventDamagePutCounters`)
    - `Absorb 1` + *Heroic Sacrifice* damage redirection (CR 614.9: creature A → creature B and
      player combat damage → creature B)
- Layers 1a/3/6, Morph (CR 708), transforming DFCs (CR 712), Phasing (CR 702.26), non-battlefield
  zones (CR 113.6 / 702.178b), multiplayer (3-player FFA incl. CR 800.4a departure & Two-Headed
  Giant CR 810.5 / 810.7), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def abMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def abEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def abRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def abIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def abPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def abEnterPermanent (g : Game) (card : CardDef) (ctrl : PlayerId) : Game :=
  let (g1, obj) := g.allocObject card ctrl (.outside ctrl) none
  let (g2, _) := g1.putOntoBattlefield obj.id ctrl (summoningSick := false)
  g2

private def abCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 50

private def abCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 50

private def abCastTargetPermToPrompt (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g2 30

private def abCastTargetTwoPerms (g : Game) (p : PlayerId) (card : CardDef)
    (t0 t1 : ObjectId) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply
      (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent t0)))
        p (.target (.permanent t1)))
      p .pay) 50

private def abAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "abAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def abAttackAndBlock (g : Game) (attackers : Array ObjectId)
    (blocks : Array (ObjectId × ObjectId)) (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackers (defender := some defender))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers blocks)
  skipTo g4 .postcombatMain 120

private def abAttackPlaneswalker (g : Game) (attacker : ObjectId) (pw : ObjectId) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers #[attacker] (planeswalkers := #[some pw]))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers #[])
  skipTo g4 .postcombatMain 120

private def abPreventedOnSince (g : Game) (oid : ObjectId) (startIdx : Nat) : Nat :=
  (g.events.extract startIdx g.events.size).foldl (fun acc ev =>
    match ev.change with
    | .rules (.damage (.prevented _ (.permanent eo) amt)) =>
      if eo.id == some oid then acc + amt else acc
    | _ => acc) 0

private def abBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

private def abGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def abLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def abPickRepl (pred : ReplacementId → Bool) (g : Game) : Game :=
  match g.pending with
  | .chooseReplacement p choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def abSettleReplOrder (preds : Array (ReplacementId → Bool)) (g : Game) : Game :=
  let g1 := preds.foldl (fun acc pred =>
    let acc' := abPickRepl pred acc
    let rec stepToNext (cur : Game) : Nat → Game
      | 0 => cur
      | n + 1 =>
        if cur.over || cur.stack.isEmpty then cur
        else
          match cur.pending with
          | .chooseReplacement .. => cur
          | .none => stepToNext (mustApply cur cur.priority .pass) n
          | _ => stepToNext (applyIdle cur) n
    stepToNext acc' 25) g
  Idle.settle g1 50

/-! ### 1. Parser, Structural AST, Explicit CR 702.64a Equivalence & Canonical `ToOracle` Round-Trip -/

-- Official Gatherer Oracle text of Lymph Sliver (Future Sight)
private def abLymphSliver : CardDef :=
  fromOracle [
    "Lymph Sliver", "{4}{W}", "Creature — Sliver", "3/3",
    "All Sliver creatures have absorb 1."
  ]

private def abLymphSliverRem : CardDef :=
  fromOracle [
    "Lymph Sliver Rem Test", "{4}{W}", "Creature — Sliver", "3/3",
    "All Sliver creatures have absorb 1. (If a source would deal damage to a Sliver, prevent 1 of that damage.)"
  ]

private def abAbsorb1 : CardDef :=
  fromOracle [
    "Absorb Guard Test", "{2}{W}", "Creature — Human Soldier", "3/3",
    "Absorb 1 (If a source would deal damage to this creature, prevent 1 of that damage.)"
  ]

private def abAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Warden Test", "{3}{W}", "Creature — Human Soldier", "3/3",
    "Absorb 2"
  ]

private def abAbsorb0 : CardDef :=
  fromOracle [
    "Absorb Zero Test", "{1}{W}", "Creature — Human", "2/2",
    "Absorb 0"
  ]

private def abAbsorb2Small : CardDef :=
  fromOracle [
    "Absorb Squire Test", "{1}{W}", "Creature — Human", "2/2",
    "Absorb 2"
  ]

private def abAbsorb1Small : CardDef :=
  fromOracle [
    "Absorb Recruit Test", "{1}{W}", "Creature — Human", "2/2",
    "Absorb 1"
  ]

private def abAbsorb1Big : CardDef :=
  fromOracle [
    "Absorb Giant Test", "{3}{W}", "Creature — Giant", "4/4",
    "Absorb 1"
  ]

private def abAbsorbInline : CardDef :=
  fromOracle [
    "Absorb Angel Test", "{3}{W}", "Creature — Angel", "3/3",
    "Flying, absorb 2"
  ]

private def abAbsorbDup11 : CardDef :=
  fromOracle [
    "Dual Absorb Test", "{3}{W}", "Creature — Soldier", "3/3",
    "Absorb 1",
    "Absorb 1"
  ]

private def abAbsorbMix12 : CardDef :=
  fromOracle [
    "Mixed Absorb Test", "{4}{W}", "Creature — Soldier", "4/4",
    "Absorb 1",
    "Absorb 2"
  ]

private def abAbsorbMix20 : CardDef :=
  fromOracle [
    "Mixed Zero Absorb Test", "{3}{W}", "Creature — Soldier", "3/3",
    "Absorb 2",
    "Absorb 0"
  ]

private def abExplicitStatic2 : CardDef :=
  fromOracle [
    "Explicit Absorb Creature Test", "{3}{W}", "Creature — Human Soldier", "3/3",
    "If a source would deal damage to this creature, prevent 2 of that damage."
  ]

private def abExplicitStaticPerm2 : CardDef :=
  fromOracle [
    "Explicit Absorb Perm Test", "{3}{W}", "Creature — Human Soldier", "3/3",
    "If a source would deal damage to this permanent, prevent 2 of that damage."
  ]

private def abPlaneswalkerAbsorb2 : CardDef :=
  fromOracle [
    "Jace of the Absorb Test", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 3",
    "Absorb 2"
  ]

private def abVehicleAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Cruiser Test", "{3}", "Artifact — Vehicle", "4/4",
    "Absorb 2",
    "Crew 1"
  ]

private def abDfcAbsorb2 : CardDef :=
  fromOracle [
    "Mild Squire Ab Test // Armored Squire Ab Test",
    "{1}{W}", "Creature — Human", "2/2",
    "{0}: Transform this creature.",
    "//",
    "Armored Squire Ab Test", "Creature — Human Knight", "2/2",
    "Absorb 2"
  ]

private def abMorphAbsorb2 : CardDef :=
  fromOracle [
    "Veiled Shieldbearer Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Absorb 2",
    "Morph {1}{W}"
  ]

private def abEquipmentAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Plate Test", "{1}", "Artifact — Equipment",
    "Equipped creature has absorb 2.",
    "Equip {1}"
  ]

private def abAuraAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has absorb 2."
  ]

private def abEmblemAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Banner Test", "{W}", "Sorcery",
    "You get an emblem with \"Creatures you control have absorb 2.\""
  ]

private def abTempGrantAbsorb2 : CardDef :=
  fromOracle [
    "Moment of Absorb Test", "{W}", "Instant",
    "Target creature gains absorb 2 until end of turn."
  ]

private def abTokenAbsorb1 : CardDef :=
  fromOracle [
    "Call Absorb Token Test", "{1}{W}", "Sorcery",
    "Create a 2/2 white Soldier creature token with absorb 1."
  ]

private def abMaxSpeedCard : CardDef :=
  fromOracle [
    "Max Speed Absorb Test", "{2}{W}", "Creature — Human", "2/2",
    "Start your engines!",
    "Max speed — This creature has absorb 2."
  ]

private def abSolvedCase : CardDef :=
  fromOracle [
    "Case of the Absorb Shield Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have absorb 2."
  ]

private def abInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Absorb Test", "{2}{W}", "Creature — Human", "2/2",
    "{0}: Harness this creature.",
    "∞ — This creature has absorb 2."
  ]

private def abBackupCard : CardDef :=
  fromOracle [
    "Absorb Mentor Test", "{2}{W}", "Creature — Human", "2/2",
    "Backup 1",
    "Absorb 2"
  ]

private def abPredLord : CardDef :=
  fromOracle [
    "Absorb Lord Test", "{2}{W}", "Enchantment",
    "Creatures you control with absorb get +1/+1."
  ]

private def abPredNoBlock : CardDef :=
  fromOracle [
    "Absorb Gate Test", "{2}{W}", "Enchantment",
    "Creatures without absorb can't block."
  ]

private def abDepLifelink : CardDef :=
  fromOracle [
    "Absorb Lifelink Dep Test", "{2}{W}", "Enchantment",
    "Creatures with absorb have lifelink."
  ]

private def abLoseAbsorb1 : CardDef :=
  fromOracle [
    "Strip Absorb 1 Test", "{U}", "Instant",
    "Target creature loses absorb 1 until end of turn."
  ]

private def abCantHaveAbsorb2 : CardDef :=
  fromOracle [
    "Forbid Absorb 2 Test", "{1}{B}", "Enchantment",
    "Creatures your opponents control can't have absorb 2."
  ]

private def abDressDown : CardDef :=
  fromOracle [
    "Dress Down Ab Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def abClone : CardDef :=
  fromOracle [
    "Clone Ab Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def abCopyToken : CardDef :=
  fromOracle [
    "Copy Token Ab Test", "{2}{U}", "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

private def abVanillaBear : CardDef :=
  fromOracle ["Vanilla Bear Ab Test", "{1}{G}", "Creature — Bear", "2/2"]

private def abVanillaSliver : CardDef :=
  fromOracle ["Metallic Sliver Ab Test", "{1}", "Artifact Creature — Sliver", "2/2"]

private def abVanillaGoblin : CardDef :=
  fromOracle ["Goblin Piker Ab Test", "{1}{R}", "Creature — Goblin", "2/2"]

private def abVanilla33 : CardDef :=
  fromOracle ["Centaur Courser Ab Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def abVanilla55 : CardDef :=
  fromOracle ["Gigantosaurus Ab Test", "{3}{G}", "Creature — Dinosaur", "5/5"]

private def abDoubleStrike22 : CardDef :=
  fromOracle [
    "Fencing Ace Ab Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Double strike"
  ]

private def abTrample55 : CardDef :=
  fromOracle [
    "Trampling Beast Ab Test", "{3}{G}", "Creature — Beast", "5/5",
    "Trample"
  ]

private def abDtTrample55 : CardDef :=
  fromOracle [
    "Venomous Beast Ab Test", "{3}{G}{B}", "Creature — Beast", "5/5",
    "Deathtouch, trample"
  ]

private def abDeathtouch11 : CardDef :=
  fromOracle [
    "Typhoid Rats Ab Test", "{B}", "Creature — Rat", "1/1",
    "Deathtouch"
  ]

private def abDeathtouch22 : CardDef :=
  fromOracle [
    "Gifted Aetherborn Ab Test", "{B}{B}", "Creature — Vampire", "2/2",
    "Deathtouch"
  ]

private def abLifelink33 : CardDef :=
  fromOracle [
    "Lifelink Knight Ab Test", "{2}{W}", "Creature — Knight", "3/3",
    "Lifelink"
  ]

private def abLifelink22 : CardDef :=
  fromOracle [
    "Lifelink Squire Ab Test", "{1}{W}", "Creature — Knight", "2/2",
    "Lifelink"
  ]

private def abWither33 : CardDef :=
  fromOracle [
    "Wither Brawler Ab Test", "{2}{R}", "Creature — Elemental", "3/3",
    "Wither"
  ]

private def abWither22 : CardDef :=
  fromOracle [
    "Wither Imp Ab Test", "{1}{B}", "Creature — Imp", "2/2",
    "Wither"
  ]

private def abInfect33 : CardDef :=
  fromOracle [
    "Infect Drake Ab Test", "{2}{G}", "Creature — Phyrexian", "3/3",
    "Infect"
  ]

private def abInfect22 : CardDef :=
  fromOracle [
    "Infect Myr Ab Test", "{2}", "Artifact Creature — Myr", "2/2",
    "Infect"
  ]

private def abIndestrAbsorb1 : CardDef :=
  fromOracle [
    "Indestructible Absorb Test", "{3}{W}", "Creature — God", "3/3",
    "Indestructible, absorb 1"
  ]

private def abEnrageAbsorb1 : CardDef :=
  fromOracle [
    "Enrage Absorb Test", "{2}{W}", "Creature — Dinosaur", "3/3",
    "Absorb 1",
    "Whenever this creature is dealt damage, you gain 1 life."
  ]

private def abAbsorb1Hero : CardDef :=
  fromOracle [
    "Absorb Hero Test", "{2}{W}", "Creature — Human Hero", "3/3",
    "Absorb 1"
  ]

private def abAbsorb1WithFiniteShield : CardDef :=
  fromOracle [
    "Shielded Absorb Test", "{2}{W}", "Creature — Human Soldier", "4/4",
    "Absorb 1",
    "{0}: Prevent the next 3 damage that would be dealt to this creature this turn."
  ]

private def abPing1 : CardDef :=
  fromOracle ["Ping 1 Ab Test", "{R}", "Instant", "This spell deals 1 damage to any target."]

private def abShock2 : CardDef :=
  fromOracle ["Shock 2 Ab Test", "{R}", "Instant", "This spell deals 2 damage to any target."]

private def abBolt3 : CardDef :=
  fromOracle ["Bolt 3 Ab Test", "{R}", "Instant", "This spell deals 3 damage to any target."]

private def abBlast4 : CardDef :=
  fromOracle ["Blast 4 Ab Test", "{2}{R}", "Instant", "This spell deals 4 damage to any target."]

private def abPyroclasm2 : CardDef :=
  fromOracle ["Pyroclasm Ab Test", "{1}{R}", "Sorcery", "This spell deals 2 damage to each creature."]

private def abFightSpell : CardDef :=
  fromOracle [
    "Prey Upon Ab Test", "{G}", "Sorcery",
    "Target creature you control fights target creature you don't control."
  ]

private def abNoPreventTurn : CardDef :=
  fromOracle [
    "Skullcrack Ab Test", "{1}{R}", "Instant",
    "Damage can't be prevented this turn."
  ]

private def abCombatNoPrevent : CardDef :=
  fromOracle [
    "Combat No Prevent Ab Test", "{1}{G}", "Enchantment",
    "Combat damage can't be prevented."
  ]

private def abFurnace : CardDef :=
  fromOracle [
    "Furnace Ab Test", "{1}{R}{R}{R}", "Enchantment",
    "If a source would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

private def abAddPlus2 : CardDef :=
  fromOracle [
    "Torbran Ab Test", "{1}{R}{R}", "Enchantment",
    "If a red source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 2 instead."
  ]

private def abPutShield : CardDef :=
  fromOracle [
    "Shield Boon Ab Test", "{W}", "Instant",
    "Put a shield counter on target creature."
  ]

private def abPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Ab Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def abLkiPinger : CardDef :=
  fromOracle [
    "Sac Pinger Ab Test", "{R}", "Creature — Goblin", "1/1",
    "Sacrifice this creature: It deals 2 damage to target creature."
  ]

private def abExcess5 : CardDef :=
  fromOracle [
    "Flame Spill Ab Test", "{2}{R}", "Instant",
    "This spell deals 5 damage to target creature. Excess damage is dealt to that creature's controller instead."
  ]

private def abExcess4 : CardDef :=
  fromOracle [
    "Flame Spill 4 Ab Test", "{2}{R}", "Instant",
    "This spell deals 4 damage to target creature. Excess damage is dealt to that creature's controller instead."
  ]

private def abTextChangeSliverToGoblin : CardDef :=
  fromOracle [
    "Hack Ab Test", "{U}", "Instant",
    "Change the text of target permanent by replacing all instances of Sliver with Goblin."
  ]

#guard
  -- AST, KeywordTag, isCumulative, absorbValues, hasAbsorb, expand, displayOrder, HasTextChange,
  -- CR 122.1b non-keyword-counter guard, negative parse guards, explicit CR 702.64a equivalence,
  -- and structural BEq CardDef round-trips across all Oracle forms.
  let roundtripAll : Bool :=
    [abLymphSliver, abAbsorb1, abAbsorb2, abAbsorb0, abAbsorbInline, abAbsorbDup11,
     abAbsorbMix12, abAbsorbMix20, abExplicitStatic2, abPlaneswalkerAbsorb2, abVehicleAbsorb2,
     abDfcAbsorb2, abMorphAbsorb2, abEquipmentAbsorb2, abAuraAbsorb2, abEmblemAbsorb2,
     abTempGrantAbsorb2, abTokenAbsorb1, abMaxSpeedCard, abSolvedCase, abInfinityCard,
     abBackupCard, abPredLord, abPredNoBlock, abDepLifelink, abLoseAbsorb1, abCantHaveAbsorb2].all
      abRoundtripOk
  let reminderEqOk : Bool :=
    abLymphSliver.staticAbilities == abLymphSliverRem.staticAbilities &&
    abAbsorb1.keywords == #[Keyword.absorb 1] &&
    abAbsorbDup11.keywords == #[Keyword.absorb 1, Keyword.absorb 1] &&
    abAbsorbMix12.keywords == #[Keyword.absorb 1, Keyword.absorb 2] &&
    abAbsorbMix20.keywords == #[Keyword.absorb 2, Keyword.absorb 0] &&
    abAbsorb0.keywords == #[Keyword.absorb 0]
  let astHelpersOk : Bool :=
    CountedKeyword.absorb.oracleName == "absorb" &&
    CountedKeyword.ofOracle? "absorb" == some .absorb &&
    CountedKeyword.absorb.isCumulative &&
    (Keyword.absorb 2).isCumulative &&
    KeywordAbility.hasAbsorb #[Keyword.absorb 0] &&
    !KeywordAbility.hasAbsorb #[Keyword.flying] &&
    KeywordAbility.absorbValues #[Keyword.flying, Keyword.absorb 1, Keyword.absorb 2, Keyword.absorb 0] == #[1, 2, 0] &&
    KeywordAbility.merge #[Keyword.absorb 1] #[Keyword.absorb 1] == #[Keyword.absorb 1, Keyword.absorb 1] &&
    (Keyword.absorb 2).matchesTag (.param (.counted .absorb)) &&
    (Keyword.absorb 0).matchesTag (.param (.counted .absorb)) &&
    KeywordTag.ofOracle? "absorb" == some (.param (.counted .absorb)) &&
    (KeywordAbility.expand (Keyword.absorb 2)).staticAbilities == abExplicitStatic2.staticAbilities &&
    abExplicitStatic2.staticAbilities == abExplicitStaticPerm2.staticAbilities &&
    (KeywordAbility.expand (Keyword.absorb 2)).triggeredAbilities.isEmpty &&
    (KeywordAbility.expand (Keyword.absorb 2)).activatedAbilities.isEmpty &&
    KeywordAbility.displayOrder (Keyword.absorb 1) == 118 + CountedKeyword.absorb.displayOffset &&
    KeywordAbility.displayOrder (Keyword.absorb 1) < KeywordAbility.displayOrder (.foretell {}) &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .sliver .goblin, .replaceColorWord .white .red] (Keyword.absorb 2) == Keyword.absorb 2 &&
    CounterKind.all.all (fun k => k.grantedKeyword? != some (Keyword.absorb 1))
  let negParseOk : Bool :=
    abIsErr (parseOracleCard "Bad Ab Word\n{1}{W}\nCreature — Human\nAbsorb two\n1/1") &&
    abIsErr (parseOracleCard "Bad Ab Bare\n{1}{W}\nCreature — Human\nAbsorb\n1/1") &&
    abIsErr (parseOracleCard "Bad Ab Neg\n{1}{W}\nCreature — Human\nAbsorb -1\n1/1") &&
    abIsErr (parseOracleCard "Bad Ab X\n{1}{W}\nCreature — Human\nAbsorb X\n1/1")
  roundtripAll && reminderEqOk && astHelpersOk && negParseOk

/-! ### 2. CR 702.64a Core Damage Prevention (Combat, Noncombat, `Absorb 0`, Noncreatures, Explicit Equivalence) -/

#guard
  -- (i) Noncombat partial prevention (3 dmg vs Absorb 1 -> 2 marked, 1 prevented, survives)
  -- and full prevention (1 dmg vs Absorb 2 -> 0 marked, EXACTLY 1 prevented, NOT 2; 2 dmg vs Absorb 2 -> 0 marked, 2 prevented).
  let g0 := addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩
  let a1Id := (namedPermanent g0 "Absorb Guard Test").id
  let ev0 := g0.events.size
  let gBolt := abCastTargetPerm g0 ⟨1⟩ abBolt3 a1Id
  let g1 := addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩
  let a2Id := (namedPermanent g1 "Absorb Warden Test").id
  let ev1 := g1.events.size
  let gPing := abCastTargetPerm g1 ⟨1⟩ abPing1 a2Id
  let ev2 := gPing.events.size
  let gShock := abCastTargetPerm gPing ⟨1⟩ abShock2 a2Id
  let noncombatOk :=
    (gBolt.object! a1Id).isOnBattlefield &&
    (gBolt.object! a1Id).status.damage == 2 &&
    abPreventedOnSince gBolt a1Id ev0 == 1 &&
    (gPing.object! a2Id).isOnBattlefield &&
    (gPing.object! a2Id).status.damage == 0 &&
    abPreventedOnSince gPing a2Id ev1 == 1 &&
    (gShock.object! a2Id).isOnBattlefield &&
    (gShock.object! a2Id).status.damage == 0 &&
    abPreventedOnSince gShock a2Id ev2 == 2
  -- (ii) `Absorb 0`: 2 damage to 2/2 with Absorb 0 kills it and emits 0 prevented damage.
  let gZ0 := addPermanent abMain abAbsorb0 ⟨0⟩ ⟨0⟩
  let zId := (namedPermanent gZ0 "Absorb Zero Test").id
  let evZ := gZ0.events.size
  let gZ1 := abCastTargetPerm gZ0 ⟨1⟩ abShock2 zId
  let zeroOk :=
    !abBfHas gZ1 "Absorb Zero Test" &&
    abGyHas gZ1 ⟨0⟩ "Absorb Zero Test" &&
    abPreventedOnSince gZ1 zId evZ == 0
  -- (iii) Combat damage (both attacking & blocking): 3/3 Absorb 1 vs 3/3 vanilla -> Absorb survives (2 marked), vanilla dies!
  let gC0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let attId := (namedPermanent gC0 "Absorb Guard Test").id
  let blkId := (namedPermanent gC0 "Centaur Courser Ab Test").id
  let gC1 := abAttackAndBlock gC0 #[attId] #[(blkId, attId)]
  let gCRev0 := addPermanent (addPermanent abMain abVanilla33 ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let attR := (namedPermanent gCRev0 "Centaur Courser Ab Test").id
  let blkR := (namedPermanent gCRev0 "Absorb Guard Test").id
  let gCRev1 := abAttackAndBlock gCRev0 #[attR] #[(blkR, attR)]
  let combatCoreOk :=
    (gC1.object! attId).isOnBattlefield && (gC1.object! attId).status.damage == 2 &&
    !abBfHas gC1 "Centaur Courser Ab Test" &&
    (gCRev1.object! blkR).isOnBattlefield && (gCRev1.object! blkR).status.damage == 2 &&
    !abBfHas gCRev1 "Centaur Courser Ab Test"
  -- (iv) Noncreature permanent with Absorb (CR 700.7 / 120.3c): Planeswalker with Absorb 2 (loyalty 3).
  -- Hit by Bolt 3 -> loses 1 loyalty (2 left, survives); hit by Shock 2 -> loses 0 loyalty (stays at 2);
  -- attacked by 3/3 combat damage -> loses 1 loyalty (1 left, survives!).
  let gPw0 := abEnterPermanent (addPermanent abMain abVanilla33 ⟨0⟩ ⟨0⟩) abPlaneswalkerAbsorb2 ⟨1⟩
  let pwId := (namedPermanent gPw0 "Jace of the Absorb Test").id
  let pwAttId := (namedPermanent gPw0 "Centaur Courser Ab Test").id
  let gPw1 := abCastTargetPerm gPw0 ⟨0⟩ abBolt3 pwId
  let gPw2 := abCastTargetPerm gPw1 ⟨0⟩ abShock2 pwId
  let gPw3 := abAttackPlaneswalker gPw2 pwAttId pwId
  let pwOk :=
    (gPw1.object! pwId).status.counterCount .loyalty == 2 &&
    (gPw2.object! pwId).status.counterCount .loyalty == 2 &&
    (gPw3.object! pwId).isOnBattlefield &&
    (gPw3.object! pwId).status.counterCount .loyalty == 1
  -- (v) Crewed Vehicle with Absorb 2 (CR 702.122): crewed 4/4 fights 3/3 -> takes 1 damage.
  let gVeh0 := addPermanent (addPermanent (addPermanent abMain abVehicleAbsorb2 ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let vehId := (namedPermanent gVeh0 "Absorb Cruiser Test").id
  let pilotId := (namedPermanent gVeh0 "Vanilla Bear Ab Test").id
  let opp33Id := (namedPermanent gVeh0 "Centaur Courser Ab Test").id
  let gVehCrew := Idle.settle (mustApply (mustApply gVeh0 ⟨0⟩ (.activate vehId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 40
  let gVehCombat := abAttackAndBlock gVehCrew #[vehId] #[(opp33Id, vehId)]
  let vehOk :=
    (gVehCombat.object! vehId).isOnBattlefield &&
    (gVehCombat.object! vehId).status.damage == 1 &&
    !abBfHas gVehCombat "Centaur Courser Ab Test"
  -- (vi) Exact runtime equivalence with explicit CR 702.64a static wording (noncombat & combat).
  let gExpA0 := addPermanent (addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let gExpB0 := addPermanent (addPermanent abMain abExplicitStatic2 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let gExpA1 := abCastTargetPerm gExpA0 ⟨1⟩ abBolt3 (namedPermanent gExpA0 "Absorb Warden Test").id
  let gExpB1 := abCastTargetPerm gExpB0 ⟨1⟩ abBolt3 (namedPermanent gExpB0 "Explicit Absorb Creature Test").id
  let gExpA2 := abCastTargetPerm gExpA1 ⟨1⟩ abShock2 (namedPermanent gExpA1 "Absorb Warden Test").id
  let gExpB2 := abCastTargetPerm gExpB1 ⟨1⟩ abShock2 (namedPermanent gExpB1 "Explicit Absorb Creature Test").id
  let gExpAC := abAttackAndBlock gExpA0 #[(namedPermanent gExpA0 "Absorb Warden Test").id]
    #[((namedPermanent gExpA0 "Centaur Courser Ab Test").id, (namedPermanent gExpA0 "Absorb Warden Test").id)]
  let gExpBC := abAttackAndBlock gExpB0 #[(namedPermanent gExpB0 "Explicit Absorb Creature Test").id]
    #[((namedPermanent gExpB0 "Centaur Courser Ab Test").id, (namedPermanent gExpB0 "Explicit Absorb Creature Test").id)]
  let equivOk :=
    (namedPermanent gExpA1 "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gExpB1 "Explicit Absorb Creature Test").status.damage == 1 &&
    (namedPermanent gExpA2 "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gExpB2 "Explicit Absorb Creature Test").status.damage == 1 &&
    (namedPermanent gExpAC "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gExpBC "Explicit Absorb Creature Test").status.damage == 1
  -- (vii) Damage trigger suppression vs. firing, and Indestructible + Absorb 1.
  let gEnr0 := addPermanent abMain abEnrageAbsorb1 ⟨0⟩ ⟨0⟩
  let enrId := (namedPermanent gEnr0 "Enrage Absorb Test").id
  let life0 := abLife gEnr0 ⟨0⟩
  let gEnr1 := abCastTargetPerm gEnr0 ⟨1⟩ abPing1 enrId -- 1 prevented -> 0 dealt -> NO trigger!
  let gEnr2 := abCastTargetPerm gEnr1 ⟨1⟩ abShock2 enrId -- 1 prevented, 1 dealt -> triggers (+1 life)!
  let gInd0 := addPermanent (addPermanent abMain abIndestrAbsorb1 ⟨0⟩ ⟨0⟩) abLifelink33 ⟨1⟩ ⟨1⟩
  let indId := (namedPermanent gInd0 "Indestructible Absorb Test").id
  let llId := (namedPermanent gInd0 "Lifelink Knight Ab Test").id
  let llLife0 := abLife gInd0 ⟨1⟩
  let gInd1 := abAttackAndBlock gInd0 #[indId] #[(llId, indId)]
  let trigIndOk :=
    abLife gEnr1 ⟨0⟩ == life0 &&
    abLife gEnr2 ⟨0⟩ == life0 + 1 &&
    (gInd1.object! indId).isOnBattlefield &&
    (gInd1.object! indId).status.damage == 2 &&
    abLife gInd1 ⟨1⟩ == llLife0 + 2
  noncombatOk && zeroOk && combatCoreOk && pwOk && vehOk && equivOk && trigIndOk

/-! ### 3. CR 702.64b Per-Source / Per-Event Isolation & Combat/Keyword Interactions -/

#guard
  -- (i) Multiple simultaneous sources (CR 702.64b):
  -- 4/4 Absorb 1 blocked by TWO 2/2 Bears -> prevents 1 from EACH blocker (1 + 1 = 2 marked, survives!).
  let gMb0 := addPermanent (addPermanent (addPermanent abMain abAbsorb1Big ⟨0⟩ ⟨0⟩) abVanillaBear ⟨1⟩ ⟨1⟩) abVanillaBear ⟨1⟩ ⟨1⟩
  let bigId := (namedPermanent gMb0 "Absorb Giant Test").id
  let oppBears := (gMb0.creaturesControlledBy ⟨1⟩).map (·.id)
  let evMb := gMb0.events.size
  let gMb1 := abAttackAndBlock gMb0 #[bigId] #[(oppBears[0]!, bigId), (oppBears[1]!, bigId)]
  -- Mass damage (*Pyroclasm* 2 dmg to each creature): two Absorb 1 creatures each prevent 1 -> each takes 1!
  let gPy0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩
  let gPy1 := abCastToBf gPy0 ⟨0⟩ abPyroclasm2
  let multiSrcOk :=
    (gMb1.object! bigId).isOnBattlefield &&
    (gMb1.object! bigId).status.damage == 2 &&
    abPreventedOnSince gMb1 bigId evMb == 2 &&
    (namedPermanent gPy1 "Absorb Guard Test").status.damage == 1 &&
    (namedPermanent gPy1 "Absorb Recruit Test").status.damage == 1
  -- (ii) Same source at different times (CR 702.64b):
  -- 2/2 Double strike attacking into 3/3 Absorb 1 -> first-strike prevents 1 (1 marked), regular prevents 1 (2 marked total, survives!).
  let gDs0 := addPermanent (addPermanent abMain abDoubleStrike22 ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let dsAtt := (namedPermanent gDs0 "Fencing Ace Ab Test").id
  let dsBlk := (namedPermanent gDs0 "Absorb Guard Test").id
  let evDs := gDs0.events.size
  let gDs1 := abAttackAndBlock gDs0 #[dsAtt] #[(dsBlk, dsAtt)]
  -- Two separate Shock 2 spells at different times on 3/3 Absorb 1 -> prevents 1 each -> 1 + 1 = 2 marked!
  let gRep0 := addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩
  let repId := (namedPermanent gRep0 "Absorb Guard Test").id
  let gRep1 := abCastTargetPerm (abCastTargetPerm gRep0 ⟨1⟩ abShock2 repId) ⟨1⟩ abShock2 repId
  let multiTimeOk :=
    (gDs1.object! dsBlk).isOnBattlefield &&
    (gDs1.object! dsBlk).status.damage == 2 &&
    abPreventedOnSince gDs1 dsBlk evDs == 2 &&
    (gRep1.object! repId).isOnBattlefield &&
    (gRep1.object! repId).status.damage == 2
  -- (iii) Self-fight (CR 701.14c: single 2*power event -> Absorb 1 prevents 1 once, 4-1=3 -> dies!)
  -- vs. regular fight (CR 701.14a: 3/3 Absorb 1 fights 3/3 -> takes 2, survives; other takes 3, dies!).
  let gSf0 := addPermanent abMain abAbsorb1Small ⟨0⟩ ⟨0⟩
  let sfId := (namedPermanent gSf0 "Absorb Recruit Test").id
  let evSf := gSf0.events.size
  let gSf1 := (gSf0.fightCreatures (gSf0.object! sfId) (gSf0.object! sfId)).checkSBA
  let gF0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let fA := (namedPermanent gF0 "Absorb Guard Test").id
  let fB := (namedPermanent gF0 "Centaur Courser Ab Test").id
  let gF1 := abCastTargetTwoPerms gF0 ⟨0⟩ abFightSpell fA fB
  let fightOk :=
    !abBfHas gSf1 "Absorb Recruit Test" &&
    abPreventedOnSince gSf1 sfId evSf == 1 &&
    (gF1.object! fA).isOnBattlefield &&
    (gF1.object! fA).status.damage == 2 &&
    !abBfHas gF1 "Centaur Courser Ab Test"
  -- (iv) Trample (CR 702.19b) & Deathtouch + Trample (CR 702.2c / 702.19b):
  -- 5/5 Trample blocked by 2/2 Absorb 1 -> assigns 2 lethal (ignoring Absorb!) to blocker + 3 to player ->
  -- blocker absorbs 1 (takes 1, SURVIVES!), player loses 3!
  let gTr0 := addPermanent (addPermanent abMain abTrample55 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩
  let trAtt := (namedPermanent gTr0 "Trampling Beast Ab Test").id
  let trBlk := (namedPermanent gTr0 "Absorb Recruit Test").id
  let trLife0 := abLife gTr0 ⟨1⟩
  let gTr1 := abAttackAndBlock gTr0 #[trAtt] #[(trBlk, trAtt)]
  -- 5/5 Deathtouch + Trample blocked by 2/2 Absorb 1:
  -- Default assignment (1 to blocker, 4 to player): 1 prevented -> blocker takes 0 & SURVIVES Deathtouch SBA, player loses 4!
  let gDtTr0 := addPermanent (addPermanent abMain abDtTrample55 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩
  let dtAtt := (namedPermanent gDtTr0 "Venomous Beast Ab Test").id
  let dtBlk := (namedPermanent gDtTr0 "Absorb Recruit Test").id
  let dtLife0 := abLife gDtTr0 ⟨1⟩
  let gDtTrDefault := abAttackAndBlock gDtTr0 #[dtAtt] #[(dtBlk, dtAtt)]
  -- With two blockers (2/2 Absorb 1 + 2/2 Bear), combat-damage assignment opens: assigning 2 to
  -- Absorb 1 blocker + 1 to Bear + 2 to player deals 1 Deathtouch damage through Absorb 1 -> BOTH die!
  let gDtTr20 := addPermanent gDtTr0 abVanillaBear ⟨1⟩ ⟨1⟩
  let dtBear := (namedPermanent gDtTr20 "Vanilla Bear Ab Test").id
  let gDtTrA := skipToPending gDtTr20 .declareAttackers 40
  let gDtTrB := mustApply gDtTrA ⟨0⟩ (.declareAttackers #[dtAtt] (defender := some ⟨1⟩))
  let gDtTrC := skipToPending (Idle.settle gDtTrB 20) .declareBlockers 40
  let gDtTrD := mustApply gDtTrC ⟨1⟩ (.declareBlockers #[(dtBlk, dtAtt), (dtBear, dtAtt)])
  let gDtTrAssign := skipToPending gDtTrD (.assignCombatDamage ⟨0⟩ true) 40
  let gDtTrKill :=
    skipTo
      (mustApply gDtTrAssign ⟨0⟩ (.assignCombatDamage #[{ source := dtAtt, toCreatures := #[(dtBlk, 2), (dtBear, 1)], toPlayer := 2 }]))
      .postcombatMain 120
  let trampleOk :=
    (gTr1.object! trBlk).isOnBattlefield &&
    (gTr1.object! trBlk).status.damage == 1 &&
    abLife gTr1 ⟨1⟩ == trLife0 - 3 &&
    (gDtTrDefault.object! dtBlk).isOnBattlefield &&
    (gDtTrDefault.object! dtBlk).status.damage == 0 &&
    abLife gDtTrDefault ⟨1⟩ == dtLife0 - 4 &&
    !abBfHas gDtTrKill "Absorb Recruit Test" &&
    !abBfHas gDtTrKill "Vanilla Bear Ab Test" &&
    abLife gDtTrKill ⟨1⟩ == dtLife0 - 2
  -- (v) Deathtouch, Lifelink, Wither, Infect, Excess Damage, and Departed LKI Source:
  -- 1/1 Deathtouch vs 2/2 Absorb 1 -> 0 dealt -> survives; 2/2 Deathtouch vs 3/3 Absorb 1 -> 1 dealt -> dies!
  let gDt1 := abAttackAndBlock
    (addPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩)
    #[(namedPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) "Typhoid Rats Ab Test").id]
    #[((namedPermanent (addPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩) "Absorb Recruit Test").id,
       (namedPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) "Typhoid Rats Ab Test").id)]
  let gDt2Setup := addPermanent (addPermanent abMain abDeathtouch22 ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let gDt2 := abAttackAndBlock gDt2Setup
    #[(namedPermanent gDt2Setup "Gifted Aetherborn Ab Test").id]
    #[((namedPermanent gDt2Setup "Absorb Guard Test").id, (namedPermanent gDt2Setup "Gifted Aetherborn Ab Test").id)]
  -- Lifelink 2/2 vs 2/2 Absorb 2 -> 0 dealt -> 0 life gained!
  let gLl0 := addPermanent (addPermanent abMain abLifelink22 ⟨0⟩ ⟨0⟩) abAbsorb2Small ⟨1⟩ ⟨1⟩
  let gLl1 := abAttackAndBlock gLl0
    #[(namedPermanent gLl0 "Lifelink Squire Ab Test").id]
    #[((namedPermanent gLl0 "Absorb Squire Test").id, (namedPermanent gLl0 "Lifelink Squire Ab Test").id)]
  -- Wither 3/3 vs 3/3 Absorb 2 -> 1 `-1/-1` counter; Wither 2/2 vs 3/3 Absorb 2 -> 0 `-1/-1` counters!
  let gW3Setup := addPermanent (addPermanent abMain abWither33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gW3 := abAttackAndBlock gW3Setup
    #[(namedPermanent gW3Setup "Wither Brawler Ab Test").id]
    #[((namedPermanent gW3Setup "Absorb Warden Test").id, (namedPermanent gW3Setup "Wither Brawler Ab Test").id)]
  let gW2Setup := addPermanent (addPermanent abMain abWither22 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gW2 := abAttackAndBlock gW2Setup
    #[(namedPermanent gW2Setup "Wither Imp Ab Test").id]
    #[((namedPermanent gW2Setup "Absorb Warden Test").id, (namedPermanent gW2Setup "Wither Imp Ab Test").id)]
  -- Infect 3/3 vs 3/3 Absorb 2 -> 1 `-1/-1` counter; Infect 2/2 vs 3/3 Absorb 2 -> 0 `-1/-1` counters!
  let gI3Setup := addPermanent (addPermanent abMain abInfect33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gI3 := abAttackAndBlock gI3Setup
    #[(namedPermanent gI3Setup "Infect Drake Ab Test").id]
    #[((namedPermanent gI3Setup "Absorb Warden Test").id, (namedPermanent gI3Setup "Infect Drake Ab Test").id)]
  let gI2Setup := addPermanent (addPermanent abMain abInfect22 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gI2 := abAttackAndBlock gI2Setup
    #[(namedPermanent gI2Setup "Infect Myr Ab Test").id]
    #[((namedPermanent gI2Setup "Absorb Warden Test").id, (namedPermanent gI2Setup "Infect Myr Ab Test").id)]
  -- Excess damage:
  -- (a) CR 120.4a (*Flame Spill*): excess split happens BEFORE CR 120.4b prevention (Absorb):
  --     5 dmg to 2/2 Absorb 2 -> 2 to creature (all 2 absorbed -> survives with 0 marked!) + 3 excess to controller;
  --     4 dmg to 2/2 Absorb 2 -> 2 to creature (all 2 absorbed -> survives with 0 marked!) + 2 excess to controller.
  -- (b) CR 120.10 (post-dealt excess check): checks AFTER CR 120.4b prevention (Absorb):
  --     5 dmg to 2/2 Absorb 2 -> 3 dealt (1 excess life gained); 4 dmg -> 2 dealt (0 excess life gained).
  let gEx0 := addPermanent abMain abAbsorb2Small ⟨1⟩ ⟨1⟩
  let exId := (namedPermanent gEx0 "Absorb Squire Test").id
  let exLife0 := abLife gEx0 ⟨1⟩
  let gEx5 := abCastTargetPerm gEx0 ⟨0⟩ abExcess5 exId
  let gEx4 := abCastTargetPerm gEx0 ⟨0⟩ abExcess4 exId
  let postExcess5 : Effect := {
    targets := .creature
    body := .bind ⟨0⟩
      (.damage (.deal .this (.targetSlot 0) (.const 5) { trackExcess := true }))
      (Instruction.gainLife (.stepMetric .excessDamage ⟨0⟩))
  }
  let postExcess4 : Effect := {
    targets := .creature
    body := .bind ⟨0⟩
      (.damage (.deal .this (.targetSlot 0) (.const 4) { trackExcess := true }))
      (Instruction.gainLife (.stepMetric .excessDamage ⟨0⟩))
  }
  let exP0Life0 := abLife gEx0 ⟨0⟩
  let gPostEx5 := gEx0.applyEffect ⟨0⟩ postExcess5 #[.permanent exId]
  let gPostEx4 := gEx0.applyEffect ⟨0⟩ postExcess4 #[.permanent exId]
  -- Departed LKI source (CR 113.7a / 608.2h): Sac Pinger deals 2 damage after being sacrificed -> Absorb 1 prevents 1!
  let gLki0 := addPermanent (addPermanent abMain abLkiPinger ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let pingerId := (namedPermanent gLki0 "Sac Pinger Ab Test").id
  let lkiTgt := (namedPermanent gLki0 "Absorb Guard Test").id
  let gLki1 := Idle.settle
    (mustApply (mustApply gLki0 ⟨0⟩ (.activate pingerId 0)) ⟨0⟩ (.target (.permanent lkiTgt))) 40
  let kwInteractOk :=
    abBfHas gDt1 "Absorb Recruit Test" &&
    !abBfHas gDt2 "Absorb Guard Test" &&
    abLife gLl1 ⟨0⟩ == abLife gLl0 ⟨0⟩ &&
    (namedPermanent gW3 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 1 &&
    (namedPermanent gW2 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 0 &&
    (namedPermanent gI3 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 1 &&
    (namedPermanent gI2 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 0 &&
    (gEx5.object! exId).isOnBattlefield && (gEx5.object! exId).status.damage == 0 &&
    abLife gEx5 ⟨1⟩ == exLife0 - 3 &&
    (gEx4.object! exId).isOnBattlefield && (gEx4.object! exId).status.damage == 0 &&
    abLife gEx4 ⟨1⟩ == exLife0 - 2 &&
    abLife gPostEx5 ⟨0⟩ == exP0Life0 + 1 &&
    abLife gPostEx4 ⟨0⟩ == exP0Life0 &&
    !abBfHas gLki1 "Sac Pinger Ab Test" &&
    (gLki1.object! lkiTgt).status.damage == 1
  multiSrcOk && multiTimeOk && fightOk && trampleOk && kwInteractOk

/-! ### 4. CR 702.64c Cumulative Multiple Instances & CR 615.12 / 616.1 Replacement/Prevention Interactions -/

#guard
  -- (i) Cumulative multiple instances (CR 702.64c): no spurious choice prompts between Absorb instances!
  let gDup0 := addPermanent abMain abAbsorbDup11 ⟨0⟩ ⟨0⟩
  let gDup1 := abCastTargetPerm gDup0 ⟨1⟩ abBolt3 (namedPermanent gDup0 "Dual Absorb Test").id
  let gMix0 := addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩
  let gMix1 := abCastTargetPerm gMix0 ⟨1⟩ abBlast4 (namedPermanent gMix0 "Mixed Absorb Test").id
  let gMixZ0 := addPermanent abMain abAbsorbMix20 ⟨0⟩ ⟨0⟩
  let gMixZ1 := abCastTargetPerm gMixZ0 ⟨1⟩ abBolt3 (namedPermanent gMixZ0 "Mixed Zero Absorb Test").id
  -- Dual Lymph Sliver (`All Sliver creatures have absorb 1.` x 2): Sliver prevents 2, non-Sliver Bear prevents 0!
  let gSliv0 :=
    addPermanent (addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abLymphSliver ⟨0⟩ ⟨0⟩)
      abVanillaSliver ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩
  let slivId := (namedPermanent gSliv0 "Metallic Sliver Ab Test").id
  let bearId := (namedPermanent gSliv0 "Vanilla Bear Ab Test").id
  let gSliv1 := abCastTargetPerm gSliv0 ⟨1⟩ abBolt3 slivId -- 3 - 1 - 1 = 1 marked!
  let gSlivBear := abCastTargetPerm gSliv0 ⟨1⟩ abShock2 bearId -- 2 marked -> dies!
  -- Printed Absorb 1 + Lymph Sliver (on a Sliver? Use Equipment Absorb 2 + Aura Absorb 2 + printed Absorb 1 = 5!)
  let gStack0 := addPermanent (addPermanent (abEveryColor abMain ⟨0⟩ 10) abAbsorb1 ⟨0⟩ ⟨0⟩) abEquipmentAbsorb2 ⟨0⟩ ⟨0⟩
  let stTgt := (namedPermanent gStack0 "Absorb Guard Test").id
  let stEq := (namedPermanent gStack0 "Absorb Plate Test").id
  let gStack1 := Idle.settle
    (mustApply (mustApply (mustApply gStack0 ⟨0⟩ (.activate stEq 0)) ⟨0⟩ (.target (.permanent stTgt))) ⟨0⟩ .pay) 40
  let gStack2 := abCastTargetPerm gStack1 ⟨0⟩ abAuraAbsorb2 stTgt -- Absorb 1 + 2 + 2 = 5!
  let gStackHit := abCastTargetPerm gStack2 ⟨1⟩ abBlast4 stTgt -- 4 prevented -> 0 marked!
  let cumOk :=
    gDup1.pending == .none && (namedPermanent gDup1 "Dual Absorb Test").status.damage == 1 &&
    gMix1.pending == .none && (namedPermanent gMix1 "Mixed Absorb Test").status.damage == 1 &&
    gMixZ1.pending == .none && (namedPermanent gMixZ1 "Mixed Zero Absorb Test").status.damage == 1 &&
    gSliv1.pending == .none && (gSliv1.object! slivId).status.damage == 1 &&
    !abBfHas gSlivBear "Vanilla Bear Ab Test" &&
    gStackHit.pending == .none && (gStackHit.object! stTgt).status.damage == 0
  -- (ii) CR 615.12 Unpreventable damage:
  -- Global "Damage can't be prevented this turn": 3 dmg to 3/3 Absorb 2 kills it, 0 prevented!
  let gNp0 := addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩
  let npId := (namedPermanent gNp0 "Absorb Warden Test").id
  let gNp1 := abCastToBf gNp0 ⟨0⟩ abNoPreventTurn
  let evNp := gNp1.events.size
  let gNp2 := abCastTargetPerm gNp1 ⟨1⟩ abBolt3 npId
  -- Combat-only "Combat damage can't be prevented": bypassed in combat (3/3 vs 3/3 Absorb 2 -> Absorb dies!),
  -- yet noncombat Bolt 3 STILL prevented by 2 (1 marked, survives)!
  let gCnp0 := addPermanent (addPermanent (addPermanent abMain abCombatNoPrevent ⟨0⟩ ⟨0⟩) abVanilla33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let cnpAtt := (namedPermanent gCnp0 "Centaur Courser Ab Test").id
  let cnpBlk := (namedPermanent gCnp0 "Absorb Warden Test").id
  let gCnpCombat := abAttackAndBlock gCnp0 #[cnpAtt] #[(cnpBlk, cnpAtt)]
  let gCnpBolt := abCastTargetPerm gCnp0 ⟨0⟩ abBolt3 cnpBlk
  let unprevOk :=
    !abBfHas gNp2 "Absorb Warden Test" &&
    abPreventedOnSince gNp2 npId evNp == 0 &&
    !abBfHas gCnpCombat "Absorb Warden Test" &&
    (gCnpBolt.object! cnpBlk).isOnBattlefield &&
    (gCnpBolt.object! cnpBlk).status.damage == 1
  -- (iii) CR 616.1 Non-commuting interactive ordering:
  -- (a) Absorb 1 + Furnace of Rath (x2) on 3 dmg to 6/6 (or 4/4 Giant):
  --     Absorb first: (3 - 1) * 2 = 4 (lethal on 4/4 -> dies!).
  --     Furnace first: (3 * 2) - 1 = 5 (lethal on 4/4; let's use 5/5? Use Bolt 3 -> 4 vs 5 on 6/6 or Shock 2 -> 2 vs 3 on 4/4!).
  --     With Shock 2 on 4/4 Absorb 1 + Furnace: Absorb first => (2 - 1) * 2 = 2; Furnace first => (2 * 2) - 1 = 3!
  let gFn0 := addPermanent (addPermanent abMain abAbsorb1Big ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let fnId := (namedPermanent gFn0 "Absorb Giant Test").id
  let gFnPrompt := abCastTargetPermToPrompt gFn0 ⟨1⟩ abShock2 fnId
  let fnPromptOk : Bool :=
    match gFnPrompt.pending with
    | .chooseReplacement p cs =>
      p == ⟨0⟩ &&
      cs.any (fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false) &&
      cs.any (fun r => r.kind == .multiplyDamage)
    | _ => false
  let gFnAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gFnPrompt
  let gFnMulFirst := abSettleReplOrder #[fun r => r.kind == .multiplyDamage] gFnPrompt
  -- (b) 3-step interleaved choice (CR 702.64c): Absorb 1 + Absorb 2 + Furnace x2 on Bolt 3 to 4/4:
  --     Order 1: Absorb 1 -> Absorb 2 -> (3 - 1 - 2 = 0, Furnace skipped -> 0 marked!)
  --     Order 2: Absorb 1 -> Furnace -> Absorb 2 -> ((3 - 1) * 2) - 2 = 2 marked!
  --     Order 3: Furnace -> Absorb 1 -> Absorb 2 -> (3 * 2) - 1 - 2 = 3 marked!
  let g3s0 := addPermanent (addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let s3Id := (namedPermanent g3s0 "Mixed Absorb Test").id
  let g3sPrompt := abCastTargetPermToPrompt g3s0 ⟨1⟩ abBolt3 s3Id
  let g3sOrd1 := abSettleReplOrder #[
    fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false,
    fun r => match r.kind with | .absorbPreventDamage 1 2 => true | _ => false
  ] g3sPrompt
  let g3sOrd2 := abSettleReplOrder #[
    fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false,
    fun r => r.kind == .multiplyDamage
  ] g3sPrompt
  let g3sOrd3 := abSettleReplOrder #[
    fun r => r.kind == .multiplyDamage
  ] g3sPrompt
  -- (c) Absorb 0 + Furnace x2: NO choice prompt, straight to 4 damage (kills 2/2)!
  let gZFn0 := addPermanent (addPermanent abMain abAbsorb0 ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let gZFn1 := abCastTargetPermToPrompt gZFn0 ⟨1⟩ abShock2 (namedPermanent gZFn0 "Absorb Zero Test").id
  -- (d) Absorb 2 + Torbran (+2 to red sources) on Ping 1:
  --     Absorb first -> 1 - 2 = 0 (CR 615.6 / 614.7a: +2 never applies -> 0 marked!)
  --     +2 first -> (1 + 2) - 2 = 1 marked!
  let gTb0 := addPermanent (addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩) abAddPlus2 ⟨1⟩ ⟨1⟩
  let tbId := (namedPermanent gTb0 "Absorb Warden Test").id
  let gTbPrompt := abCastTargetPermToPrompt gTb0 ⟨1⟩ abPing1 tbId
  let gTbAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 2 => true | _ => false] gTbPrompt
  let gTbAddFirst := abSettleReplOrder #[fun r => r.kind == .addNoncombatDamage] gTbPrompt
  -- (e) Absorb 1 + Shield counter on Ping 1:
  --     Absorb first -> 0 marked AND shield counter PRESERVED!
  --     Shield first -> 0 marked AND shield counter REMOVED!
  let gSh0 := addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩
  let shId := (namedPermanent gSh0 "Absorb Guard Test").id
  let gSh1 := abCastTargetPerm gSh0 ⟨0⟩ abPutShield shId
  let gShPrompt := abCastTargetPermToPrompt gSh1 ⟨1⟩ abPing1 shId
  let gShAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gShPrompt
  let gShShieldFirst := abSettleReplOrder #[fun r => r.kind == .shieldCounterPreventDamage] gShPrompt
  -- (f) Absorb 1 + CR 615.7 finite prevention shield (3) on Shock 2, then follow-up Bolt 3:
  --     Absorb first on Shock 2: uses 1 of shield (2 remaining) -> Bolt 3 (Absorb 1 + 2 shield) -> 0 marked!
  --     Finite shield first on Shock 2: uses 2 of shield (1 remaining) -> Bolt 3 (Absorb 1 + 1 shield) -> 1 marked!
  let gFin0 := addPermanent abMain abAbsorb1WithFiniteShield ⟨0⟩ ⟨0⟩
  let finId := (namedPermanent gFin0 "Shielded Absorb Test").id
  let gFinAct := Idle.settle (mustApply gFin0 ⟨0⟩ (.activate finId 0)) 40
  let gFinPrompt := abCastTargetPermToPrompt gFinAct ⟨1⟩ abShock2 finId
  let gFinAbsFirst1 := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gFinPrompt
  let gFinAbsFirst2 := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false]
    (abCastTargetPermToPrompt gFinAbsFirst1 ⟨1⟩ abBolt3 finId)
  let gFinShieldFirst1 := abSettleReplOrder
    #[fun r => r.kind == .preventAllDamageToPermanent] gFinPrompt
  let gFinShieldFirst2 := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false]
    (abCastTargetPermToPrompt gFinShieldFirst1 ⟨1⟩ abBolt3 finId)
  -- (g) Absorb 1 + Hyperion (`preventAllButDamageToPermanent 1`) on Shock 2 to Hero:
  --     Hyperion first (2 -> 1), then Absorb 1 (1 -> 0) -> 0 marked!
  --     Absorb 1 first (2 -> 1), then Hyperion (already <= 1) -> 1 marked!
  let gHyp0 := addPermanent (addPermanent abMain abAbsorb1Hero ⟨0⟩ ⟨0⟩) hyperionSupremeHero ⟨0⟩ ⟨0⟩
  let hypId := (namedPermanent gHyp0 "Absorb Hero Test").id
  let gHypPrompt := abCastTargetPermToPrompt gHyp0 ⟨1⟩ abShock2 hypId
  let gHypFirst := abSettleReplOrder #[fun r => r.kind == .preventAllButDamage] gHypPrompt
  let gHypAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gHypPrompt
  -- (h) Absorb 1 + Panther Habit (`preventDamagePutCounters`) on Bolt 3:
  --     Absorb first (3 -> 2), then Panther Habit -> 2 +1/+1 counters!
  --     Panther Habit first -> 3 +1/+1 counters!
  let gPh0 := addPermanent (addPermanent (abEveryColor abMain ⟨0⟩ 10) abAbsorb1 ⟨0⟩ ⟨0⟩) pantherHabit ⟨0⟩ ⟨0⟩
  let phTgt := (namedPermanent gPh0 "Absorb Guard Test").id
  let phEq := (namedPermanent gPh0 "Panther Habit").id
  let gPhEq := Idle.settle
    (mustApply (mustApply (mustApply gPh0 ⟨0⟩ (.activate phEq 0)) ⟨0⟩ (.target (.permanent phTgt))) ⟨0⟩ .pay) 40
  let gPhPrompt := abCastTargetPermToPrompt gPhEq ⟨1⟩ abBolt3 phTgt
  let gPhAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gPhPrompt
  let gPhHabitFirst := abSettleReplOrder #[fun r => r.kind == .preventDamagePutCounters] gPhPrompt
  -- (i) Absorb 1 + Heroic Sacrifice redirection (CR 614.9):
  --     Creature A (Absorb 1) -> redirected to Creature B (Absorb 1) on Bolt 3:
  --       A's Absorb 1 first (3 -> 2), redirect to B, B's Absorb 1 (2 -> 1) -> B has 1 marked!
  --       Redirect first (3 to B), B's Absorb 1 (3 -> 2) -> B has 2 marked!
  --     Combat damage (3/3) to Player 0 redirected to Creature B (Absorb 2) -> B takes 1 damage!
  let gRd0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abAbsorb1Big ⟨0⟩ ⟨0⟩
  let rdA := (namedPermanent gRd0 "Absorb Guard Test").id
  let rdB := (namedPermanent gRd0 "Absorb Giant Test").id
  let gRd1 := abCastTargetPerm gRd0 ⟨0⟩ heroicSacrifice rdB
  let gRdPrompt := abCastTargetPermToPrompt gRd1 ⟨1⟩ abBolt3 rdA
  let gRdAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gRdPrompt
  let gRdRedirFirst := abSettleReplOrder #[fun r => r.kind == .redirectDamage] gRdPrompt
  let gRdC0 := addPermanent (addPermanent abMain abVanilla33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let rdCB := (namedPermanent gRdC0 "Absorb Warden Test").id
  let rdCAtt := (namedPermanent gRdC0 "Centaur Courser Ab Test").id
  let gRdC1 := abCastTargetPerm gRdC0 ⟨1⟩ heroicSacrifice rdCB
  let gRdC2 := abAttackAndBlock gRdC1 #[rdCAtt] #[]
  let repl616Ok :=
    fnPromptOk &&
    (gFnAbsFirst.object! fnId).status.damage == 2 &&
    (gFnMulFirst.object! fnId).status.damage == 3 &&
    (g3sOrd1.object! s3Id).status.damage == 0 &&
    (g3sOrd2.object! s3Id).status.damage == 2 &&
    (g3sOrd3.object! s3Id).status.damage == 3 &&
    gZFn1.pending == .none && !abBfHas gZFn1 "Absorb Zero Test" &&
    (gTbAbsFirst.object! tbId).status.damage == 0 &&
    (gTbAddFirst.object! tbId).status.damage == 1 &&
    (gShAbsFirst.object! shId).status.damage == 0 && (gShAbsFirst.object! shId).status.shield == 1 &&
    (gShShieldFirst.object! shId).status.damage == 0 && (gShShieldFirst.object! shId).status.shield == 0 &&
    (gFinAbsFirst2.object! finId).status.damage == 0 &&
    (gFinShieldFirst2.object! finId).status.damage == 1 &&
    (gHypFirst.object! hypId).status.damage == 0 &&
    (gHypAbsFirst.object! hypId).status.damage == 1 &&
    (gPhAbsFirst.object! phTgt).status.plusOnePlusOne == 2 &&
    (gPhHabitFirst.object! phTgt).status.plusOnePlusOne == 3 &&
    (gRdAbsFirst.object! rdB).status.damage == 1 &&
    (gRdRedirFirst.object! rdB).status.damage == 2 &&
    (gRdC2.object! rdCB).status.damage == 1
  cumOk && unprevOk && repl616Ok

/-! ### 5. Layers 1a/3/6, Morph, Transforming DFCs, Phasing, Non-Battlefield Zones, Multiplayer & Replay -/

#guard
  -- (i) Layer 1a copies (*Clone* CR 707.5 & token copy CR 707.2) + Layer 3 text change (CR 612.2):
  -- Clone of Absorb 2 prevents 2; token copy of Lymph Sliver gives Slivers +1 more Absorb;
  -- text-changing `Sliver -> Goblin` leaves printed Absorb 2 untouched while making Lymph Sliver
  -- grant Absorb 1 to Goblins instead of Slivers!
  let gCl0 := addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩
  let origAbId := (namedPermanent gCl0 "Absorb Warden Test").id
  let gCl1 := addToHand (abEveryColor gCl0 ⟨0⟩ 10) abClone ⟨0⟩
  let clCid := (handCardNamed gCl1 ⟨0⟩ "Clone Ab Test").id
  let gCl2 := mustApply (mustApply gCl1 ⟨0⟩ (.cast clCid)) ⟨0⟩ .pay
  let gClPrompt :=
    let rec go (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.over || g.stack.isEmpty then g
        else match g.pending with
          | .chooseReplacement .. => g
          | .none => go (mustApply g g.priority .pass) n
          | _ => go (applyIdle g) n
    go gCl2 20
  let gCl3 : Game :=
    match gClPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == .entersAsCopy && c.grantor == some origAbId) with
      | some rid => Idle.settle (mustApply gClPrompt p (.chooseReplacement rid)) 40
      | none => gClPrompt
    | _ => gClPrompt
  let cloneId := ((gCl3.permanentsOf ⟨0⟩).find? fun o => o.id != origAbId).get!.id
  let gClHit := abCastTargetPerm gCl3 ⟨1⟩ abBolt3 cloneId
  let gTok0 := addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  let lsId := (namedPermanent gTok0 "Lymph Sliver").id
  let gTok1 := abCastTargetPerm gTok0 ⟨0⟩ abCopyToken lsId
  let gTokHit := abCastTargetPerm gTok1 ⟨1⟩ abBolt3 (namedPermanent gTok1 "Metallic Sliver Ab Test").id
  let gTc0 :=
    addPermanent (addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨0⟩ ⟨0⟩)
      abVanillaSliver ⟨0⟩ ⟨0⟩) abVanillaGoblin ⟨0⟩ ⟨0⟩
  let gTc1 := abCastTargetPerm gTc0 ⟨0⟩ abTextChangeSliverToGoblin (namedPermanent gTc0 "Lymph Sliver").id
  let gTc2 := abCastTargetPerm gTc1 ⟨0⟩ abTextChangeSliverToGoblin (namedPermanent gTc1 "Absorb Warden Test").id
  let gTcHitAb := abCastTargetPerm gTc2 ⟨1⟩ abBolt3 (namedPermanent gTc2 "Absorb Warden Test").id
  let gTcHitGob := abCastTargetPerm gTc2 ⟨1⟩ abShock2 (namedPermanent gTc2 "Goblin Piker Ab Test").id
  let gTcHitSliv := abCastTargetPerm gTc2 ⟨1⟩ abShock2 (namedPermanent gTc2 "Metallic Sliver Ab Test").id
  let copyTextOk :=
    (gClHit.object! cloneId).status.damage == 1 &&
    (gTokHit.object! (namedPermanent gTok1 "Metallic Sliver Ab Test").id).status.damage == 1 &&
    (namedPermanent gTcHitAb "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gTcHitGob "Goblin Piker Ab Test").isOnBattlefield &&
    (namedPermanent gTcHitGob "Goblin Piker Ab Test").status.damage == 1 &&
    !abBfHas gTcHitSliv "Metallic Sliver Ab Test"
  -- (ii) Layer 6 grants, removals, timestamps (CR 613.7), dependencies (CR 613.8), predicates,
  -- Emblem, `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, Backup,
  -- temporary grant + CR 514.2 cleanup expiry, selective `loseKeywords`, and `cantHaveKeywords`.
  let gMs0 := addToHand (addPermanent abMain abMaxSpeedCard ⟨0⟩ ⟨0⟩) abMaxSpeedCard ⟨0⟩
  let gMs1 := { gMs0 with players := gMs0.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl }
  let msBf := namedPermanent gMs1 "Max Speed Absorb Test"
  let msHand := handCardNamed gMs1 ⟨0⟩ "Max Speed Absorb Test"
  let gMsHit := abCastTargetPerm gMs1 ⟨1⟩ abShock2 msBf.id
  let gDdBefore := abCastTargetPerm (addPermanent (addPermanent abMain abDressDown ⟨1⟩ ⟨1⟩) abVanillaBear ⟨0⟩ ⟨0⟩)
    ⟨0⟩ abTempGrantAbsorb2 (namedPermanent (addPermanent (addPermanent abMain abDressDown ⟨1⟩ ⟨1⟩) abVanillaBear ⟨0⟩ ⟨0⟩) "Vanilla Bear Ab Test").id
  let gDdBeforeHit := abCastTargetPerm gDdBefore ⟨1⟩ abShock2 (namedPermanent gDdBefore "Vanilla Bear Ab Test").id
  let gDdAfter0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let ddBearId := (namedPermanent gDdAfter0 "Vanilla Bear Ab Test").id
  let gDdAfter1 := abCastToBf (abCastTargetPerm gDdAfter0 ⟨0⟩ abTempGrantAbsorb2 ddBearId) ⟨1⟩ abDressDown
  let gDdAfterHit := abCastTargetPerm gDdAfter1 ⟨1⟩ abShock2 ddBearId
  -- CR 613.8 dependency: `"Creatures with absorb have lifelink."` sees Lymph Sliver regardless of timestamp order!
  let gDepA := addPermanent (addPermanent (addPermanent abMain abDepLifelink ⟨0⟩ ⟨0⟩) abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abDepLifelink ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  -- Keyword predicates (`with` / `without absorb`) match Absorb 2 AND Absorb 0, exclude vanilla!
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent abMain abPredLord ⟨0⟩ ⟨0⟩)
    abPredNoBlock ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨0⟩ ⟨0⟩) abAbsorb0 ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩
  -- Selective `loseKeywords` (`loses absorb 1` leaves `absorb 2`) and `cantHaveKeywords` (`can't have absorb 2` leaves `absorb 1`)!
  let gLose0 := addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩
  let loseId := (namedPermanent gLose0 "Mixed Absorb Test").id
  let gLose1 := abCastTargetPerm gLose0 ⟨1⟩ abLoseAbsorb1 loseId
  let gLoseHit := abCastTargetPerm gLose1 ⟨1⟩ abBolt3 loseId -- only Absorb 2 remains -> 1 marked!
  let gCant0 := addPermanent (addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩) abCantHaveAbsorb2 ⟨1⟩ ⟨1⟩
  let gCantHit := abCastTargetPerm gCant0 ⟨1⟩ abBolt3 (namedPermanent gCant0 "Mixed Absorb Test").id -- only Absorb 1 remains -> 2 marked!
  -- Emblem, Solved Case, Infinity, Backup, and EOT temporary grant + CR 514.2 cleanup expiry!
  let gEmb0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let gEmb1 := abCastToBf gEmb0 ⟨0⟩ abEmblemAbsorb2
  let gEmbHit := abCastTargetPerm gEmb1 ⟨1⟩ abShock2 (namedPermanent gEmb1 "Vanilla Bear Ab Test").id
  let gCase0 := addPermanent (addPermanent (addPermanent abMain abSolvedCase ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩
  let gCaseSolved := abAdvanceToMainOf gCase0 ⟨1⟩
  let gInf0 := addPermanent (abEveryColor abMain ⟨0⟩ 10) abInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Absorb Test").id
  let gInf1 := Idle.settle (mustApply (mustApply gInf0 ⟨0⟩ (.activate infId 0)) ⟨0⟩ .pay) 40
  let gBk0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Ab Test").id
  let gBkCast := addToHand (abEveryColor gBk0 ⟨0⟩ 10) abBackupCard ⟨0⟩
  let bkCardId := (handCardNamed gBkCast ⟨0⟩ "Absorb Mentor Test").id
  let gBkEnter := passBoth (mustApply (mustApply gBkCast ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay)
  let gBkRes : Game :=
    match gBkEnter.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEnter p (.target (.permanent bkBearId))) 40
    | _ => Idle.settle gBkEnter 40
  let gTmp0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let tmpId := (namedPermanent gTmp0 "Vanilla Bear Ab Test").id
  let gTmp1 := abCastTargetPerm gTmp0 ⟨0⟩ abTempGrantAbsorb2 tmpId
  let gTmpNext := abAdvanceToMainOf gTmp1 ⟨0⟩
  let layer6Ok :=
    gMs1.hasAbsorb msBf && !gMs1.hasAbsorb msHand && (gMsHit.object! msBf.id).status.damage == 0 &&
    (gDdBeforeHit.object! (namedPermanent gDdBefore "Vanilla Bear Ab Test").id).status.damage == 0 &&
    !abBfHas gDdAfterHit "Vanilla Bear Ab Test" &&
    gDepA.hasLifelink (namedPermanent gDepA "Metallic Sliver Ab Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Metallic Sliver Ab Test") &&
    gPred.power (namedPermanent gPred "Absorb Warden Test") == 4 &&
    gPred.power (namedPermanent gPred "Absorb Zero Test") == 3 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Ab Test") == 2 &&
    gPred.mayDeclareAsBlocker (namedPermanent gPred "Absorb Warden Test") &&
    gPred.mayDeclareAsBlocker (namedPermanent gPred "Absorb Zero Test") &&
    !gPred.mayDeclareAsBlocker (namedPermanent gPred "Vanilla Bear Ab Test") &&
    (gLoseHit.object! loseId).status.damage == 1 &&
    (gCantHit.object! (namedPermanent gCant0 "Mixed Absorb Test").id).status.damage == 2 &&
    (gEmbHit.object! (namedPermanent gEmb1 "Vanilla Bear Ab Test").id).status.damage == 0 &&
    !gCase0.hasAbsorb (namedPermanent gCase0 "Vanilla Bear Ab Test") &&
    gCaseSolved.hasAbsorb (namedPermanent gCaseSolved "Vanilla Bear Ab Test") &&
    !gInf0.hasAbsorb (gInf0.object! infId) &&
    gInf1.hasAbsorb (gInf1.object! infId) &&
    gBkRes.hasAbsorb (gBkRes.object! bkBearId) &&
    gTmp1.hasAbsorb (gTmp1.object! tmpId) &&
    !gTmpNext.hasAbsorb (gTmpNext.object! tmpId)
  -- (iii) Face-down Morph masking (CR 708.2a / 708.8 / 116.2b):
  -- While face down, printed Absorb 2 is masked (Shock 2 kills it); after turning face up, Absorb 2 prevents Shock 2!
  let gM0 := addToHand (abEveryColor abMain ⟨0⟩ 10) abMorphAbsorb2 ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Veiled Shieldbearer Test").id
  let gM1 := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mPerm := (gM1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMDownHit := abCastTargetPerm gM1 ⟨1⟩ abShock2 mPerm.id
  let gMUp := Idle.settle (mustApply (mustApply (abEveryColor gM1 ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 40
  let gMUpHit := abCastTargetPerm gMUp ⟨1⟩ abShock2 mPerm.id
  -- Transforming DFC (CR 712.11a / 712.15): front face has no Absorb (Shock 2 kills); back face has Absorb 2 (survives Shock 2)!
  let gDfc0 := addPermanent abMain abDfcAbsorb2 ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Mild Squire Ab Test").id
  let gDfcFrontHit := abCastTargetPerm gDfc0 ⟨1⟩ abShock2 dfcId
  let gDfcBack := Idle.settle (mustApply gDfc0 ⟨0⟩ (.activate dfcId 0)) 40
  let gDfcBackHit := abCastTargetPerm gDfcBack ⟨1⟩ abShock2 dfcId
  -- Phasing (CR 702.26b): phased-out Lymph Sliver stops granting Absorb 1 until it phases back in!
  let gPh0 := addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  let phLsId := (namedPermanent gPh0 "Lymph Sliver").id
  let phSlivId := (namedPermanent gPh0 "Metallic Sliver Ab Test").id
  let gPhOut := abCastTargetPerm gPh0 ⟨0⟩ abPhaseOut phLsId
  let gPhIn := abAdvanceToMainOf gPhOut ⟨0⟩
  let morphDfcPhaseOk :=
    !gM1.hasAbsorb mPerm &&
    !(gMDownHit.findObject? mPerm.id).any (·.isOnBattlefield) &&
    gMUp.hasAbsorb (gMUp.object! mPerm.id) &&
    (gMUpHit.object! mPerm.id).isOnBattlefield &&
    (gMUpHit.object! mPerm.id).status.damage == 0 &&
    !abBfHas gDfcFrontHit "Mild Squire Ab Test" &&
    (gDfcBackHit.object! dfcId).isOnBattlefield &&
    (gDfcBackHit.object! dfcId).status.damage == 0 &&
    !gPhOut.hasAbsorb (gPhOut.object! phSlivId) &&
    gPhIn.hasAbsorb (gPhIn.object! phSlivId)
  -- (iv) 3-player FFA multiplayer (incl. CR 800.4a departure):
  -- P0's Lymph Sliver grants Absorb 1 to P1's and P2's Slivers too; when P0 leaves, they immediately lose Absorb 1!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent g3p0 abLymphSliver p0_3 p0_3) abVanillaSliver opp3A opp3A) abVanillaSliver opp3B opp3B
  let sAId := (g3p1.permanentsOf opp3A)[0]!.id
  let sBId := (g3p1.permanentsOf opp3B)[0]!.id
  let g3pHitA := abCastTargetPerm g3p1 p0_3 abShock2 sAId -- 2 - 1 = 1 marked!
  let g3pDep := mustApply g3p1 p0_3 .concede
  let ffaOk :=
    g3p1.hasAbsorb (g3p1.object! sAId) &&
    g3p1.hasAbsorb (g3p1.object! sBId) &&
    (g3pHitA.object! sAId).isOnBattlefield &&
    (g3pHitA.object! sAId).status.damage == 1 &&
    !g3pDep.hasAbsorb (g3pDep.object! sAId) &&
    !g3pDep.hasAbsorb (g3pDep.object! sBId)
  -- (v) Two-Headed Giant (CR 810.5 / 810.7):
  -- Joint blocking with teammate's Absorb 1 creature + per-head CR 616.1 chooser isolation & full
  -- combat-step pause/resume under Furnace: 2/2 attacker vs 3/3 Absorb 1 under Furnace x2 ->
  -- opp2B chooses Absorb first ((2-1)*2 = 2, survives!) OR Furnace first ((2*2)-1 = 3, dies!).
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let opp2B := opps2h[1]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 abVanillaBear p0 p0) abAbsorb1 opp2B opp2B) abFurnace p0 p0
  let thgAtt := (namedPermanent g2h1 "Vanilla Bear Ab Test").id
  let thgBlk := (namedPermanent g2h1 "Absorb Guard Test").id
  -- Attack opp2A; opp2B's creature legally blocks in 2HG, and CR 616.1 chooser is opp2B (controller of Absorb Guard, NOT opp2A)!
  let g2hA := skipToPending g2h1 .declareAttackers 40
  let g2hB := mustApply g2hA p0 (.declareAttackers #[thgAtt] (defender := some opp2A))
  let g2hC := skipToPending (Idle.settle g2hB 20) .declareBlockers 40
  let g2hD := mustApply g2hC g2hC.currentBlockersPlayer (.declareBlockers #[(thgBlk, thgAtt)])
  let g2hChoice :=
    let rec go2 (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.over || g.step == .postcombatMain then g
        else match g.pending with
          | .chooseReplacement .. => g
          | .none => go2 (mustApply g g.priority .pass) n
          | _ => go2 (applyIdle g) n
    go2 g2hD 40
  let g2hAbsFirst :=
    skipTo (abPickRepl (fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false) g2hChoice)
      .postcombatMain 80
  let g2hMulFirst :=
    skipTo (abPickRepl (fun r => r.kind == .multiplyDamage) g2hChoice)
      .postcombatMain 80
  let twoHgOk : Bool :=
    (match g2hChoice.pending with
     | .chooseReplacement chooser cs =>
       chooser == opp2B &&
       cs.any (fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false) &&
       cs.any (fun r => r.kind == .multiplyDamage)
     | _ => false) &&
    (g2hAbsFirst.object! thgBlk).isOnBattlefield &&
    (g2hAbsFirst.object! thgBlk).status.damage == 2 &&
    !abBfHas g2hMulFirst "Absorb Guard Test"
  -- (vi) Deterministic `Game.replayEvents` replay across Lymph Sliver, combat, noncombat, and CR 616.1 choice!
  let gRp0 := addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let rpSlivId := (namedPermanent gRp0 "Metallic Sliver Ab Test").id
  let gRpPrompt := abCastTargetPermToPrompt gRp0 ⟨1⟩ abPing1 rpSlivId
  let gRpEnd := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gRpPrompt
  let replayed := gRp0.replayEvents (gRpEnd.events.extract gRp0.events.size gRpEnd.events.size)
  let replayOk :=
    (replayed.object! rpSlivId).status.damage == 0 &&
    replayed.hasAbsorb (replayed.object! rpSlivId) &&
    replayed.events.size == gRpEnd.events.size
  copyTextOk && layer6Ok && morphDfcPhaseOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests
