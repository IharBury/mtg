import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `Renown.lean` -/

section
/-!
# Renown (CR 702.112)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.112 (`702.112a`, `702.112b`, `702.112c`):
- Parser, AST, `CountedKeyword.renown`, `PermanentDesignation.renowned` /
  `PermanentDesignationTag.renowned`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasRenown`, `KeywordAbility.renownValues`, `KeywordAbility.expand`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  CR 122.1b non-keyword-counter guard, negative parse guards (word numbers, bare `Renown`,
  negative counts, `Renown X`), explicit CR 702.112a triggered-ability wording equivalence,
  and `renderFullOracle` structural `BEq CardDef` round-trips across *Topan Freeblade*,
  *Honored Hierarch*, *Consul's Lieutenant*, *Valeron Wardens*, *Relic Seeker*, *Enshrouding
  Mist*, standalone, reminder-text, inline, duplicate/mixed, `Renown 0`, Vehicle, Morph,
  transforming DFC, static/tribal/Equipment/Aura/Emblem/token/mechanic-label (`Max speed —`,
  `Solved —`, `∞ —`)/Backup/temporary grants, `"with"`/`"without renown"`, `"renowned"`/
  `"non-renowned"` predicates, `"becomes renowned"` watcher triggers (self, controlled, batch,
  enchanted creature), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.112a core combat-damage semantics & CR 603.4 intervening-if:
  - Unblocked attacker triggers on combat damage to a player (using the stack with priority
    before counters/designation are applied), putting `N` `+1/+1` counters and setting
    `status.renowned = true`
  - Subsequent combat damage once renowned does NOT trigger (CR 603.4 intervening-if), even
    if all `+1/+1` counters were later removed or annihilated by `-1 / -1` counters (CR 704.5q)
  - Receiving `+1/+1` counters from another source does NOT make a creature renowned
  - Non-trigger guards: blocked (0 trample damage), 0-power unblocked attacker (CR 120.8),
    attacking a planeswalker, noncombat damage to a player, fully prevented combat damage
    (*Fog*, player protection, finite prevention shield), and combat damage redirected to
    a creature
  - Qualifying paths: partial prevention leaving ≥ 1 damage, damage doublers still putting
    exact `N` counters, `lifeTotalCantChange` / `damageReducesLifeToAtLeastOne`, Infect
    (CR 702.90a), Lifelink (CR 702.15), `damageCantBePrevented`, explicit CR 702.112a wording
    equivalence, and `Renown 0` (no counter event/replacements, still becomes renowned and
    fires `"becomes renowned"` triggers)
  - Combat-step timing: Trample (CR 702.19b, including simultaneous lethal combat death per
    CR 702.112b where the departed creature does NOT become renowned), First strike (CR 702.7),
    Double strike (CR 702.4: becomes renowned in first-strike step, hits harder in regular
    step without re-triggering; *Stifle* on first-strike trigger lets regular step re-trigger),
    and CR 115.10a non-targeting through Shroud/Hexproof/Protection
  - Counter interactions: *Solemnity* (`cantHaveCountersPutOn`, CR 101.2 / 101.3: still becomes
    renowned and fires `"becomes renowned"`), *Hardened Scales*, *Doubling Season*, pause-safe
    CR 616.1 non-commuting interactive choice (*Hardened Scales* + *Doubling Season* in both
    orders still sets `renowned` and triggers `"becomes renowned"`), CR 122.6 counter trigger,
    and CR 704.5q counter annihilation
- CR 702.112b non-copiable permanent designation, watcher triggers & iconic Renown cards:
  - Only live battlefield permanents can become renowned (destroy/bounce/blink CR 400.7/phase
    out CR 702.26b while trigger is on stack prevents counters, designation, and watchers)
  - Persists across Layer 6 `loseAllAbilities`, control change, phasing out/in (CR 702.26d),
    transforming DFC (CR 712.15), and losing creature type (crewed Vehicle at EOT); resets on
    leaving the battlefield (blink/bounce+recast); not copied by *Clone*/copy effects
  - Mid-stack CR 113.7a ability loss, CR 700.7 / 702.112b de-animation (noncreature permanent
    still gets counters and becomes renowned), and mid-stack control change (new controller's
    *Valeron Wardens* triggers)
  - *Honored Hierarch* Layer 6 static grant (vigilance + any-color mana ability), *Consul's
    Lieutenant* intervening-if attack trigger (incl. CR 608.2h LKI when killed mid-stack),
    *Valeron Wardens* controlled watcher, *Relic Seeker* self watcher, batch `"one or more"`
    and enchanted-creature watchers, *Enshrouding Mist* conditional untap, and `"renowned"` /
    `"non-renowned"` static predicates
- CR 702.112c cumulative multiple instances:
  - Duplicate `Renown 1, renown 1` triggers twice; first resolves, second does nothing per
    CR 603.4 (1 counter, 1 `"becomes renowned"` event)
  - Mixed `Renown 1, renown 2` CR 603.3b stack ordering (choosing 2 on top gives 2 counters;
    choosing 1 on top gives 1 counter), *Stifle* on top trigger letting second resolve, and
    printed + lord + Equipment + Aura + temporary grant stacking (with CR 514.2 cleanup expiry)
- Layers 1a/3/6 (copies, CR 612.2 text-change immunity, tribal/Equipment/Aura/Emblem/token/
  `Max speed —` incl. CR 702.178b/`Solved —`/`∞ —`/Backup grants, selective `loseKeywords`,
  `loseAllAbilities`, CR 613.7a timestamps, `cantHaveKeywords`, CR 613.8 dependencies,
  `"with"`/`"without renown"` predicates), Morph masking (CR 708.2a / 708.8 / 116.2b),
  transforming DFCs (CR 712.11a / 712.15), CR 603.2d trigger doubling (permanent/combat-damage
  vs. noncombat/attack doublers), 3-player FFA (incl. CR 800.4a departed defender & departed
  Aura granter), Two-Headed Giant (CR 810.5 / 810.7 / 805.10b,e), and `Game.replayEvents`
  determinism
-/

namespace Mtg.Engine.Tests.Renown
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def rnMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def rnEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def rnRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def rnLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def rnPoison (g : Game) (p : PlayerId) : Nat :=
  (g.player p).poison

private def rnIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def rnIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private def rnEnterPermanent (g : Game) (card : CardDef) (ctrl : PlayerId) : Game :=
  let (g1, obj) := g.allocObject card ctrl (.outside ctrl) none
  let (g2, _) := g1.putOntoBattlefield obj.id ctrl (summoningSick := false)
  g2

/-- Count `PermanentEvent.designation _ .renowned true` events recorded in `g.events`. -/
private def renownedEventCount (g : Game) (oid? : Option ObjectId := none) : Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.permanent (.designation eo .renowned true)) =>
      if oid?.all (fun id => eo.id == some id) then acc + 1 else acc
    | _ => acc) 0

/-- Advance from precombat main into declare blockers with `attackerIds` attacking `defender`
(or `pwId?` if attacking a planeswalker). -/
private def rnAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Advance from declare blockers (after blockers have been declared) into the next
`Step.combatDamage` right after combat damage is dealt and any resulting triggers are
stacked on the stack (without resolving the stack). -/
private def rnAdvanceToCombatDamageStack (g : Game) : Game :=
  let rec go (g : Game) (enteredDmg : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if enteredDmg && g.step == .combatDamage then
        match g.pending with
        | .chooseTriggerToStack _ => go (applyIdle g) true n
        | .assignCombatDamage _ _ => go (applyIdle g) true n
        | _ => g
      else if enteredDmg && g.step != .combatDamage then
        g
      else
        let g' := applyIdle g
        let entered' := enteredDmg || g'.step == .combatDamage
        go g' entered' n
  go g false 60

/-- Advance from declare blockers into `Step.combatDamage`, stopping at `Pending.chooseTriggerToStack`
when multiple triggers are waiting to be ordered (CR 603.3b). -/
private def rnAdvanceToTriggerChoice (g : Game) : Game :=
  let rec go (g : Game) (enteredDmg : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if enteredDmg && g.step == .combatDamage then
        match g.pending with
        | .chooseTriggerToStack _ => g
        | .assignCombatDamage _ _ => go (applyIdle g) true n
        | _ => g
      else if enteredDmg && g.step != .combatDamage then
        g
      else
        let g' := applyIdle g
        let entered' := enteredDmg || g'.step == .combatDamage
        go g' entered' n
  go g false 60

/-- Declare blockers and advance directly to the combat-damage step with triggers on the stack
(without resolving those triggers). -/
private def rnBlockToCombatDamageStack (g : Game) (blocks : Array (ObjectId × ObjectId) := #[]) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  rnAdvanceToCombatDamageStack g1

/-- Attack with `attackerIds` (unblocked) and stop in `Step.combatDamage` right after combat
damage is dealt with triggers sitting on the stack. -/
private def rnAttackUnblockedToDamageStack (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  rnBlockToCombatDamageStack (rnAttackIntoBlockers g attackerIds defender pwId?) #[]

/-- Advance from the first-strike combat damage step (after resolving its stack) into the
regular combat damage step with any regular-step triggers sitting on the stack. -/
private def rnAdvanceToRegularDamageStack (g : Game) : Game :=
  let g1 := Idle.settle g 30
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.step == .combatDamage && !g.pendingRegularCombatDamage then
        match g.pending with
        | .chooseTriggerToStack _ => go (applyIdle g) n
        | .assignCombatDamage _ _ => go (applyIdle g) n
        | _ => g
      else if g.step != .combatDamage then g
      else go (applyIdle g) n
  go g1 40

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def rnNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance past the top stack trigger until either a CR 616.1 replacement prompt appears or
the stack empties. -/
private def rnResolveToReplacementPrompt (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g 30

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.112a–c) -/

private def rnTopanFreeblade : CardDef :=
  fromOracle [
    "Topan Freeblade Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Vigilance",
    "Renown 1 (When this creature deals combat damage to a player, if it isn't renowned, put a +1/+1 counter on it and it becomes renowned.)"
  ]

private def rnHonoredHierarch : CardDef :=
  fromOracle [
    "Honored Hierarch Test", "{G}", "Creature — Human Druid", "1/1",
    "Renown 1 (When this creature deals combat damage to a player, if it isn't renowned, put a +1/+1 counter on it and it becomes renowned.)",
    "As long as Honored Hierarch Test is renowned, it has vigilance and \"{T}: Add one mana of any color.\""
  ]

private def rnConsulsLieutenant : CardDef :=
  fromOracle [
    "Consul's Lieutenant Test", "{W}{W}", "Creature — Human Soldier", "2/1",
    "First strike",
    "Renown 1 (When this creature deals combat damage to a player, if it isn't renowned, put a +1/+1 counter on it and it becomes renowned.)",
    "Whenever Consul's Lieutenant Test attacks, if it's renowned, other attacking creatures you control get +1/+1 until end of turn."
  ]

private def rnValeronWardens : CardDef :=
  fromOracle [
    "Valeron Wardens Test", "{2}{G}", "Creature — Human Monk", "1/3",
    "Renown 2 (When this creature deals combat damage to a player, if it isn't renowned, put two +1/+1 counters on it and it becomes renowned.)",
    "Whenever a creature you control becomes renowned, draw a card."
  ]

private def rnRelicSeeker : CardDef :=
  fromOracle [
    "Relic Seeker Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Renown 1 (When this creature deals combat damage to a player, if it isn't renowned, put a +1/+1 counter on it and it becomes renowned.)",
    "When Relic Seeker Test becomes renowned, you may search your library for an Equipment card, reveal it, put it into your hand, then shuffle."
  ]

private def rnSelfWatcher : CardDef :=
  fromOracle [
    "Renown Chronicler Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Renown 1",
    "When Renown Chronicler Test becomes renowned, draw a card."
  ]

private def rnEnshroudingMist : CardDef :=
  fromOracle [
    "Enshrouding Mist Test", "{W}", "Instant",
    "Target creature gets +1/+1 until end of turn. Prevent all damage that would be dealt to it this turn. If it's renowned, untap it."
  ]

private def rnExplicitWording : CardDef :=
  fromOracle [
    "Explicit Renown Knight Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "When this creature deals combat damage to a player, if it isn't renowned, put two +1/+1 counters on it and it becomes renowned."
  ]

private def rnExplicitWordingOne : CardDef :=
  fromOracle [
    "Explicit Renown Squire Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "When this creature deals combat damage to a player, if it isn't renowned, put a +1/+1 counter on it and it becomes renowned."
  ]

private def rnKnight2 : CardDef :=
  fromOracle [
    "Valiant Knight Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Renown 2"
  ]

private def rnInlineFlyer : CardDef :=
  fromOracle [
    "Skyborn Champion Test", "{2}{W}", "Creature — Bird Soldier", "2/2",
    "Flying, renown 2"
  ]

private def rnZeroPower : CardDef :=
  fromOracle [
    "Pacifist Herald Test", "{W}", "Creature — Human Cleric", "0/2",
    "Renown 2"
  ]

private def rnRenownZero : CardDef :=
  fromOracle [
    "Humble Squire Test", "{W}", "Creature — Human Soldier", "2/2",
    "Renown 0"
  ]

private def rnDupSame : CardDef :=
  fromOracle [
    "Twin-Crest Champion Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Renown 1, renown 1"
  ]

private def rnDupMixed : CardDef :=
  fromOracle [
    "Grand Champion Test", "{3}{W}", "Creature — Human Knight", "2/2",
    "Renown 1, renown 2"
  ]

private def rnTrampler : CardDef :=
  fromOracle [
    "Rhox Mauler Test", "{3}{G}", "Creature — Rhino Soldier", "4/2",
    "Trample, renown 2"
  ]

private def rnFirstStriker : CardDef :=
  fromOracle [
    "Akroan Vanguard Test", "{2}{R}", "Creature — Human Soldier", "2/2",
    "First strike, renown 1"
  ]

private def rnDoubleStriker : CardDef :=
  fromOracle [
    "Twin-Blade Champion Test", "{3}{W}{W}", "Creature — Human Knight", "2/2",
    "Double strike, renown 2"
  ]

private def rnInfectRenown : CardDef :=
  fromOracle [
    "Glistening Champion Test", "{2}{G}", "Creature — Phyrexian Warrior", "2/2",
    "Infect",
    "Renown 2"
  ]

private def rnLifelinkRenown : CardDef :=
  fromOracle [
    "War Oracle Test", "{2}{W}{W}", "Creature — Human Cleric", "3/3",
    "Lifelink",
    "Renown 1"
  ]

private def rnShroudHexproofRenown : CardDef :=
  fromOracle [
    "Veiled Champion Test", "{2}{W}{U}", "Creature — Human Soldier", "2/2",
    "Shroud",
    "Renown 2"
  ]

private def rnPinger : CardDef :=
  fromOracle [
    "Renown Archer Test", "{2}{R}", "Creature — Human Archer", "1/1",
    "Renown 2",
    "{T}: Renown Archer Test deals 1 damage to any target."
  ]

private def rnHasteKnight : CardDef :=
  fromOracle [
    "Swift Champion Test", "{1}{R}{W}", "Creature — Human Knight", "2/2",
    "Haste",
    "Renown 1"
  ]

private def rnMorphKnight : CardDef :=
  fromOracle [
    "Masked Champion Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Renown 2",
    "Morph {1}{W}"
  ]

private def rnDfcKnight : CardDef :=
  fromOracle [
    "Front Novice Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "{1}: Transform Front Novice Test.",
    "//",
    "Back Champion Test", "", "Creature — Human Knight", "2/2",
    "Renown 2",
    "{1}: Transform Back Champion Test."
  ]

private def rnVehicle : CardDef :=
  fromOracle [
    "Champion Chariot Test", "{3}", "Artifact — Vehicle", "2/2",
    "Renown 2",
    "Crew 1"
  ]

private def rnVanilla11 : CardDef :=
  fromOracle [
    "Vanilla Footman 1/1 Renown Test", "{W}", "Creature — Human Soldier", "1/1"
  ]

private def rnVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear 2/2 Renown Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def rnVanilla33 : CardDef :=
  fromOracle [
    "Vanilla Beast 3/3 Renown Test", "{2}{G}", "Creature — Beast", "3/3"
  ]

private def rnDeathtouch11 : CardDef :=
  fromOracle [
    "Venom Blocker 1/1 Test", "{B}", "Creature — Snake", "1/1",
    "Deathtouch"
  ]

private def rnGlobalLord : CardDef :=
  fromOracle [
    "Hall of Renown Test", "{2}{W}", "Enchantment",
    "Creatures you control have renown 1."
  ]

private def rnTribalLord : CardDef :=
  fromOracle [
    "Knight Bannerlord Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Other Knights you control have renown 2."
  ]

private def rnEquipment : CardDef :=
  fromOracle [
    "Blade of Renown Test", "{2}", "Artifact — Equipment",
    "Equipped creature has renown 2.",
    "Equip {1}"
  ]

private def rnAuraGrant : CardDef :=
  fromOracle [
    "Mantle of Renown Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has renown 3."
  ]

private def rnAuraWatcher : CardDef :=
  fromOracle [
    "Chronicler's Aura Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature becomes renowned, draw a card."
  ]

private def rnBatchWatcher : CardDef :=
  fromOracle [
    "Batch Chronicler Test", "{2}{W}", "Enchantment",
    "Whenever one or more creatures you control become renowned, draw a card."
  ]

private def rnRenownedBuff : CardDef :=
  fromOracle [
    "Citadel Banner Test", "{2}{W}", "Enchantment",
    "Renowned creatures you control get +2/+2."
  ]

private def rnNonRenownedCantBlock : CardDef :=
  fromOracle [
    "Champion's Decree Test", "{2}{W}", "Enchantment",
    "Non-renowned creatures can't block."
  ]

private def rnGrantSpell : CardDef :=
  fromOracle [
    "Bestow Renown Test", "{W}", "Instant",
    "Target creature gains renown 2 until end of turn."
  ]

private def rnMassGrantSpell : CardDef :=
  fromOracle [
    "Call to Renown Test", "{1}{W}", "Instant",
    "Creatures you control gain renown 1 until end of turn."
  ]

private def rnTokenMaker : CardDef :=
  fromOracle [
    "Summon Champion Test", "{1}{W}", "Sorcery",
    "Create a 1/1 white Soldier creature token with renown 1."
  ]

private def rnMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Champion Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Max speed — Renown 2"
  ]

private def rnSolvedCase : CardDef :=
  fromOracle [
    "Case of the Famous Blade Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have renown 1."
  ]

private def rnInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Champion Test", "{2}{W}", "Artifact Creature — Construct Knight", "2/2",
    "{1}: Harness Harnessed Champion Test.",
    "∞ — Renown 2"
  ]

private def rnBackupCard : CardDef :=
  fromOracle [
    "Renown Mentor Test", "{3}{W}", "Creature — Human Soldier", "2/2",
    "Backup 1",
    "Renown 2"
  ]

private def rnPredicateBuff : CardDef :=
  fromOracle [
    "Shrine of Renown Test", "{2}{W}", "Enchantment",
    "Creatures with renown get +1/+1."
  ]

private def rnPredicateDepFlying : CardDef :=
  fromOracle [
    "Wings of Renown Test", "{2}{W}", "Enchantment",
    "Creatures with renown have flying."
  ]

private def rnWithoutCantBlock : CardDef :=
  fromOracle [
    "Renown Gate Test", "{2}{W}", "Enchantment",
    "Creatures without renown can't block."
  ]

private def rnLoseRenown2 : CardDef :=
  fromOracle [
    "Forget Deeds Test", "{W}", "Instant",
    "Target creature loses renown 2 until end of turn."
  ]

private def rnLoseAllInstant : CardDef :=
  fromOracle [
    "Humble Champion Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def rnCantHaveRenown1 : CardDef :=
  fromOracle [
    "Obscurity Ward Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have renown 1."
  ]

private def rnClone : CardDef :=
  fromOracle [
    "Champion Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Champion Clone Test enter as a copy of any creature on the battlefield."
  ]

private def rnStifle : CardDef :=
  fromOracle [
    "Stifle Renown Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def rnMurder : CardDef :=
  fromOracle [
    "Destroy Champion Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def rnBounce : CardDef :=
  fromOracle [
    "Unsummon Champion Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def rnBlink : CardDef :=
  fromOracle [
    "Blink Champion Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def rnPhaseOutSpell : CardDef :=
  fromOracle [
    "Phase Out Champion Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def rnStealInstant : CardDef :=
  fromOracle [
    "Steal Champion Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def rnAddPlusOneSpell : CardDef :=
  fromOracle [
    "Bolster Counter Test", "{G}", "Instant",
    "Put a +1/+1 counter on target creature."
  ]

private def rnRemoveAllPlusOneSpell : CardDef :=
  fromOracle [
    "Strip Counters Test", "{B}", "Instant",
    "Remove all +1/+1 counters from target creature."
  ]

private def rnSolemnity : CardDef :=
  fromOracle [
    "Solemnity Renown Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def rnHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Renown Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def rnDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Renown Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def rnCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Renown Test", "{1}{G}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

private def rnFog : CardDef :=
  fromOracle [
    "Fog Renown Test", "{G}", "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def rnPreventTwo : CardDef := {
  name := "Partial Shield Renown Test"
  manaCost := ManaCost.ofColor .white
  types := #[.instant]
  spellAbility := some {
    effect := {
      body := .installEffect (.applyReplacement .untilEndOfTurn
        (.preventDamageToPlayer .you (some (.const 2)))) } }
}

private def rnDamageCantBePrevented : CardDef :=
  fromOracle [
    "Skullcrack Renown Test", "{1}{R}", "Instant",
    "Damage can't be prevented this turn."
  ]

private def rnDamageDoubler : CardDef :=
  fromOracle [
    "Furnace Renown Test", "{1}{R}{R}", "Enchantment",
    "If a source would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

private def rnLifeCantChange : CardDef :=
  fromOracle [
    "Life Lock Renown Test", "{2}{W}", "Instant",
    "Your life total can't change until end of turn."
  ]

private def rnAngelsGrace : CardDef :=
  fromOracle [
    "Grace Floor Renown Test", "{W}", "Instant",
    "Damage that would reduce your life total to less than 1 reduces it to 1 instead until end of turn."
  ]

private def rnExtraCombat : CardDef :=
  fromOracle [
    "Relentless Renown Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def rnTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Renown", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def rnKnightDoubler : CardDef :=
  fromOracle [
    "Knight Echo Test", "{3}{W}", "Enchantment",
    "If a triggered ability of a Knight you control triggers, that ability triggers an additional time."
  ]

private def rnPermanentDoubler : CardDef :=
  fromOracle [
    "Permanent Echo Renown Test", "{3}{W}", "Enchantment",
    "If a triggered ability of a permanent you control triggers, that ability triggers an additional time."
  ]

private def rnAttackDoubler : CardDef :=
  fromOracle [
    "Attack Echo Renown Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def rnCombatDamageDoubler : CardDef := {
  name := "Combat Damage Echo Renown Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage true false))))]
}

private def rnNoncombatDamageDoubler : CardDef := {
  name := "Noncombat Damage Echo Renown Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage false true))))]
}

private def rnPlayerProtWhite : CardDef := {
  name := "White Ward Renown Test"
  types := #[.enchantment]
  staticAbilities := #[.ruleModifying none (.player (.protectionFrom .you (.color (.literal .white))))]
}

private def rnRedirectSpell : CardDef :=
  fromOracle [
    "Redirect Renown Test", "{W}", "Instant",
    "Target creature you control gets +0/+1 until end of turn. Until end of turn, if damage would be dealt to you, it's dealt to that creature instead."
  ]

private def rnDeanimateSpell : CardDef := {
  name := "Deanimate Artifact Test"
  manaCost := ManaCost.ofColor .blue
  types := #[.instant]
  spellAbility := some {
    effect := {
      targets := TargetSpec.ofDomain (.object .battlefield .anyObject)
      body := .installEffect (.applyContinuous .untilEndOfTurn (.target 0)
        (.modifyTypes { mode := .set, types := #[.artifact] })) } }
}

-- 1a. Structural AST, designation tag, keyword tags, expansion, TextChange identity, negative parse guards & round-trips
#guard
  CountedKeyword.all.contains .renown &&
  CountedKeyword.renown.oracleName == "renown" &&
  CountedKeyword.ofOracle? "renown" == some .renown &&
  CountedKeyword.renown.isCumulative == true &&
  CountedKeyword.renown.displayOffset == 23 &&
  PermanentDesignation.renowned.tag == .renowned &&
  rnTopanFreeblade.keywords == #[Keyword.vigilance, Keyword.renown 1] &&
  rnHonoredHierarch.keywords == #[Keyword.renown 1] &&
  rnConsulsLieutenant.keywords == #[Keyword.firstStrike, Keyword.renown 1] &&
  rnValeronWardens.keywords == #[Keyword.renown 2] &&
  rnRelicSeeker.keywords == #[Keyword.renown 1] &&
  rnKnight2.keywords == #[Keyword.renown 2] &&
  rnInlineFlyer.keywords == #[Keyword.flying, Keyword.renown 2] &&
  rnZeroPower.keywords == #[Keyword.renown 2] &&
  rnRenownZero.keywords == #[Keyword.renown 0] &&
  rnDupSame.keywords == #[Keyword.renown 1, Keyword.renown 1] &&
  rnDupMixed.keywords == #[Keyword.renown 1, Keyword.renown 2] &&
  KeywordAbility.hasRenown #[Keyword.renown 2] &&
  !KeywordAbility.hasRenown #[Keyword.flying] &&
  KeywordAbility.renownValues #[Keyword.flying, Keyword.renown 1, Keyword.renown 3] == #[1, 3] &&
  (Keyword.renown 1).isCumulative &&
  (Keyword.renown 0).matchesTag (.param (.counted .renown)) &&
  (Keyword.renown 3).matchesTag (.param (.counted .renown)) &&
  !(Keyword.renown 1).matchesTag (.param (.counted .poisonous)) &&
  KeywordTag.ofOracle? "renown" == some (.param (.counted .renown)) &&
  (Keyword.renown 2).displayOrder == (118 + CountedKeyword.renown.displayOffset) &&
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue, .replaceCreatureType .human .goblin]
    (Keyword.renown 2) == Keyword.renown 2 &&
  (TriggerPattern.becomesDesignation (.sameAs .this) .renowned).label == "becomes-renowned trigger" &&
  -- Explicit CR 702.112a wording parses into the exact trigger pattern, intervening-if, and effect body of `KeywordAbility.expand (.counted .renown 2)`
  (rnExplicitWording.triggeredAbilities[0]?.any fun tr =>
    tr.word == .when &&
    tr.pattern == .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) &&
    tr.interveningIf? == some (.not (Condition.thisMatches (.hasDesignation .renowned))) &&
    tr.effect.body == .seq #[
      .permanent (.modifyCounters (.put .plusOnePlusOne (.const 2)) .this),
      .permanent (.setDesignation .this .renowned true)
    ]) &&
  -- Negative parse guards: bare `Renown`, word numbers, negatives, and `Renown X` must not parse as Renown
  (parseOracleCard "Bad Bare\n{W}\nCreature — Human\n2/2\nRenown").toOption.all (fun c =>
    c.keywords.isEmpty && c.modellingError?.isSome) &&
  (parseOracleCard "Bad Word\n{W}\nCreature — Human\n2/2\nRenown one").toOption.all (fun c =>
    c.keywords.isEmpty && c.modellingError?.isSome) &&
  (parseOracleCard "Bad Neg\n{W}\nCreature — Human\n2/2\nRenown -1").toOption.all (fun c =>
    c.keywords.isEmpty && c.modellingError?.isSome) &&
  (parseOracleCard "Bad X\n{W}\nCreature — Human\n2/2\nRenown X").toOption.all (fun c =>
    c.keywords.isEmpty && c.modellingError?.isSome) &&
  -- Canonical `ToOracle` structural round-trips across all Renown card & predicate forms
  [rnTopanFreeblade, rnHonoredHierarch, rnConsulsLieutenant, rnValeronWardens, rnRelicSeeker,
   rnSelfWatcher, rnEnshroudingMist, rnExplicitWording, rnExplicitWordingOne, rnKnight2, rnInlineFlyer,
   rnZeroPower, rnRenownZero, rnDupSame, rnDupMixed, rnTrampler, rnFirstStriker,
   rnDoubleStriker, rnInfectRenown, rnLifelinkRenown, rnShroudHexproofRenown, rnPinger,
   rnHasteKnight, rnMorphKnight, rnDfcKnight, rnVehicle, rnGlobalLord, rnTribalLord,
   rnEquipment, rnAuraGrant, rnAuraWatcher, rnBatchWatcher, rnRenownedBuff,
   rnNonRenownedCantBlock, rnGrantSpell, rnMassGrantSpell, rnTokenMaker, rnMaxSpeedCard,
   rnSolvedCase, rnInfinityCard, rnBackupCard, rnPredicateBuff, rnPredicateDepFlying,
   rnWithoutCantBlock, rnLoseRenown2, rnCantHaveRenown1].all rnRoundtripOk

/-! ### 2. CR 702.112a Core Combat-Damage Trigger Semantics, Intervening-If & Counter Interactions -/

-- 2a. Core trigger lifecycle: stack priority window, counter placement + renowned designation,
-- CR 603.4 non-retrigger on subsequent hits (even after counter removal/annihilation),
-- external +1/+1 counters do NOT make a creature renowned, and explicit wording equivalence
#guard
  let g0 := addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩
  let kId := (namedPermanent g0 "Valiant Knight Test").id
  -- Unblocked attack -> combat damage dealt (life 20 -> 18) -> 1 trigger sits on stack before resolving
  let gStack := rnAttackUnblockedToDamageStack g0 #[kId]
  let onStackOk :=
    rnLife gStack ⟨1⟩ == 18 &&
    gStack.stack.size == 1 &&
    !(gStack.object! kId).status.renowned &&
    (gStack.object! kId).status.counterCount .plusOnePlusOne == 0 &&
    gStack.power (gStack.object! kId) == 2
  -- Resolve trigger -> 2 +1/+1 counters (4/4), renowned = true, 1 designation event
  let gRes := Idle.settle gStack 20
  let resolvedOk :=
    gRes.stack.isEmpty &&
    (gRes.object! kId).status.renowned &&
    (gRes.object! kId).status.counterCount .plusOnePlusOne == 2 &&
    gRes.power (gRes.object! kId) == 4 &&
    gRes.toughness (gRes.object! kId) == 4 &&
    renownedEventCount gRes (some kId) == 1
  -- Next turn: attack unblocked again while already renowned -> NO trigger (CR 603.4), stays at 2 counters!
  let gNext := rnNextMainOf gRes ⟨0⟩
  let gNextStack := rnAttackUnblockedToDamageStack gNext #[kId]
  let gNextRes := Idle.settle gNextStack 20
  let secondHitNoTriggerOk :=
    rnLife gNextStack ⟨1⟩ == 14 &&
    gNextStack.stack.isEmpty &&
    (gNextRes.object! kId).status.renowned &&
    (gNextRes.object! kId).status.counterCount .plusOnePlusOne == 2 &&
    renownedEventCount gNextRes (some kId) == 1
  -- Remove all +1/+1 counters -> STILL renowned, next hit does NOT trigger!
  let gStrip0 := addToHand (rnEveryColor gNext ⟨0⟩ 4) rnRemoveAllPlusOneSpell ⟨0⟩
  let stripCard := (handCardNamed gStrip0 ⟨0⟩ "Strip Counters Test").id
  let gStripped := Idle.settle (mustApply (mustApply (mustApply gStrip0 ⟨0⟩ (.cast stripCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 20
  let gStripStack := rnAttackUnblockedToDamageStack gStripped #[kId]
  let strippedStillRenownedOk :=
    (gStripped.object! kId).status.counterCount .plusOnePlusOne == 0 &&
    (gStripped.object! kId).status.renowned &&
    gStripStack.stack.isEmpty &&
    (gStripStack.object! kId).status.counterCount .plusOnePlusOne == 0
  -- External +1/+1 counter BEFORE hitting player does NOT make creature renowned -> combat damage still triggers Renown 2 (+2 = 3 counters)!
  let gExt0 := addToHand (rnEveryColor (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) rnAddPlusOneSpell ⟨0⟩
  let extK := (namedPermanent gExt0 "Valiant Knight Test").id
  let extSpell := (handCardNamed gExt0 ⟨0⟩ "Bolster Counter Test").id
  let gExt1 := Idle.settle (mustApply (mustApply (mustApply gExt0 ⟨0⟩ (.cast extSpell)) ⟨0⟩ (.target (.permanent extK))) ⟨0⟩ .pay) 20
  let gExtStack := rnAttackUnblockedToDamageStack gExt1 #[extK]
  let gExtRes := Idle.settle gExtStack 20
  let externalCounterNotRenownedOk :=
    !(gExt1.object! extK).status.renowned &&
    (gExt1.object! extK).status.counterCount .plusOnePlusOne == 1 &&
    gExtStack.stack.size == 1 &&
    (gExtRes.object! extK).status.renowned &&
    (gExtRes.object! extK).status.counterCount .plusOnePlusOne == 3
  -- Explicit CR 702.112a wording equivalence: identical behavior on first hit & non-trigger on second hit!
  let gExp0 := addPermanent rnMain rnExplicitWording ⟨0⟩ ⟨0⟩
  let expId := (namedPermanent gExp0 "Explicit Renown Knight Test").id
  let gExpStack := rnAttackUnblockedToDamageStack gExp0 #[expId]
  let gExpRes := Idle.settle gExpStack 20
  let gExpNextStack := rnAttackUnblockedToDamageStack (rnNextMainOf gExpRes ⟨0⟩) #[expId]
  let explicitEquivOk :=
    gExpStack.stack.size == 1 &&
    (gExpRes.object! expId).status.renowned &&
    (gExpRes.object! expId).status.counterCount .plusOnePlusOne == 2 &&
    gExpNextStack.stack.isEmpty &&
    (gExpNextStack.object! expId).status.counterCount .plusOnePlusOne == 2
  onStackOk && resolvedOk && secondHitNoTriggerOk && strippedStillRenownedOk &&
    externalCounterNotRenownedOk && explicitEquivOk

-- 2b. Non-trigger guards: blocked (no trample), 0-power, planeswalker attack, noncombat damage,
-- fully prevented combat damage (Fog, player protection, finite shield), and redirected damage
#guard
  -- (i) Blocked by 3/3 (no trample) -> 0 damage to player -> NO Renown trigger
  let gBlk0 := addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnVanilla33 ⟨1⟩ ⟨1⟩
  let blkK := (namedPermanent gBlk0 "Valiant Knight Test").id
  let blkB := (namedPermanent gBlk0 "Vanilla Beast 3/3 Renown Test").id
  let gBlkStack := rnBlockToCombatDamageStack (rnAttackIntoBlockers gBlk0 #[blkK]) #[(blkB, blkK)]
  let blockedNoTrig := gBlkStack.stack.isEmpty && renownedEventCount gBlkStack == 0
  -- (ii) 0-power unblocked attacker deals 0 combat damage (CR 120.8) -> NO trigger
  let gZp0 := addPermanent rnMain rnZeroPower ⟨0⟩ ⟨0⟩
  let zpId := (namedPermanent gZp0 "Pacifist Herald Test").id
  let gZpStack := rnAttackUnblockedToDamageStack gZp0 #[zpId]
  let zeroPowerNoTrig := gZpStack.stack.isEmpty && !(gZpStack.object! zpId).status.renowned
  -- (iii) Attacking a planeswalker deals combat damage to planeswalker, NOT a player -> NO trigger
  let gPw0 := addPermanent (rnEnterPermanent rnMain rnTestPlaneswalker ⟨1⟩) rnKnight2 ⟨0⟩ ⟨0⟩
  let pwK := (namedPermanent gPw0 "Valiant Knight Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Renown").id
  let gPwStack := rnAttackUnblockedToDamageStack gPw0 #[pwK] (pwId? := some pwId)
  let pwNoTrig :=
    gPwStack.stack.isEmpty &&
    !(gPwStack.object! pwK).status.renowned &&
    (gPwStack.object! pwId).status.loyaltyCounters == 2
  -- (iv) Noncombat damage to player via pinger -> NO Renown trigger
  let gNc0 := addPermanent rnMain rnPinger ⟨0⟩ ⟨0⟩
  let ncId := (namedPermanent gNc0 "Renown Archer Test").id
  let gNcRes := Idle.settle (mustApply (mustApply gNc0 ⟨0⟩ (.activate ncId 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let noncombatNoTrig :=
    rnLife gNcRes ⟨1⟩ == 19 &&
    !(gNcRes.object! ncId).status.renowned &&
    (gNcRes.object! ncId).status.counterCount .plusOnePlusOne == 0
  -- (v) Fog prevents all combat damage -> NO trigger
  let gFog0 := addToHand (rnEveryColor (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) rnFog ⟨0⟩
  let fogK := (namedPermanent gFog0 "Valiant Knight Test").id
  let fogCard := (handCardNamed gFog0 ⟨0⟩ "Fog Renown Test").id
  let gFog1 := Idle.settle (mustApply (mustApply gFog0 ⟨0⟩ (.cast fogCard)) ⟨0⟩ .pay) 20
  let gFogStack := rnAttackUnblockedToDamageStack gFog1 #[fogK]
  let fogNoTrig := gFogStack.stack.isEmpty && rnLife gFogStack ⟨1⟩ == 20 && !(gFogStack.object! fogK).status.renowned
  -- (vi) Player protection from white prevents all combat damage from white Renown creature -> NO trigger
  let gProt0 := addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnPlayerProtWhite ⟨1⟩ ⟨1⟩
  let protK := (namedPermanent gProt0 "Valiant Knight Test").id
  let gProtStack := rnAttackUnblockedToDamageStack gProt0 #[protK]
  let protNoTrig := gProtStack.stack.isEmpty && rnLife gProtStack ⟨1⟩ == 20 && !(gProtStack.object! protK).status.renowned
  -- (vii) Finite prevention shield of 2 absorbs all 2 damage -> NO trigger
  let gPrev0 := addToHand (rnEveryColor (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) rnPreventTwo ⟨1⟩
  let prevK := (namedPermanent gPrev0 "Valiant Knight Test").id
  let prevCard := (handCardNamed gPrev0 ⟨1⟩ "Partial Shield Renown Test").id
  let gPrevPass := mustApply gPrev0 ⟨0⟩ .pass
  let gPrev1 := Idle.settle (mustApply (mustApply gPrevPass ⟨1⟩ (.cast prevCard)) ⟨1⟩ .pay) 20
  let gPrevStack := rnAttackUnblockedToDamageStack gPrev1 #[prevK]
  let fullShieldNoTrig := gPrevStack.stack.isEmpty && rnLife gPrevStack ⟨1⟩ == 20 && !(gPrevStack.object! prevK).status.renowned
  -- (viii) Combat damage redirected from player to a creature -> NO Renown trigger
  let gRed0 := addToHand (rnEveryColor (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnVanilla33 ⟨1⟩ ⟨1⟩) ⟨1⟩ 4) rnRedirectSpell ⟨1⟩
  let redK := (namedPermanent gRed0 "Valiant Knight Test").id
  let redB := (namedPermanent gRed0 "Vanilla Beast 3/3 Renown Test").id
  let redCard := (handCardNamed gRed0 ⟨1⟩ "Redirect Renown Test").id
  let gRedPass := mustApply gRed0 ⟨0⟩ .pass
  let gRed1 := Idle.settle (mustApply (mustApply (mustApply gRedPass ⟨1⟩ (.cast redCard)) ⟨1⟩ (.target (.permanent redB))) ⟨1⟩ .pay) 20
  let gRedStack := rnAttackUnblockedToDamageStack gRed1 #[redK]
  let redirectNoTrig :=
    gRedStack.stack.isEmpty &&
    rnLife gRedStack ⟨1⟩ == 20 &&
    (gRedStack.object! redB).status.damage == 2 &&
    !(gRedStack.object! redK).status.renowned
  blockedNoTrig && zeroPowerNoTrig && pwNoTrig && noncombatNoTrig &&
    fogNoTrig && protNoTrig && fullShieldNoTrig && redirectNoTrig

-- 2c. Qualifying combat paths: partial prevention leaving ≥ 1 damage, damage doubling,
-- `damageCantBePrevented` overriding protection, `lifeTotalCantChange`, `damageReducesLifeToAtLeastOne`,
-- Infect (CR 702.90a), Lifelink (CR 702.15), `Renown 0`, and Shroud/non-targeting (CR 115.10a)
#guard
  -- (i) Partial prevention (2 prevented from 4-power creature) leaves 2 damage -> STILL triggers!
  let gPart0 := addToHand (rnEveryColor (addPermanent rnMain rnTrampler ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) rnPreventTwo ⟨1⟩
  let partW := (namedPermanent gPart0 "Rhox Mauler Test").id
  let partCard := (handCardNamed gPart0 ⟨1⟩ "Partial Shield Renown Test").id
  let gPart1 := Idle.settle (mustApply (mustApply (mustApply gPart0 ⟨0⟩ .pass) ⟨1⟩ (.cast partCard)) ⟨1⟩ .pay) 20
  let gPartRes := Idle.settle (rnAttackUnblockedToDamageStack gPart1 #[partW]) 20
  let partialPrevOk :=
    rnLife gPartRes ⟨1⟩ == 18 &&
    (gPartRes.object! partW).status.renowned &&
    (gPartRes.object! partW).status.counterCount .plusOnePlusOne == 2
  -- (ii) Damage doubler deals 4 instead of 2 -> STILL exact N = 2 counters!
  let gDbl0 := addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnDamageDoubler ⟨0⟩ ⟨0⟩
  let dblK := (namedPermanent gDbl0 "Valiant Knight Test").id
  let gDblRes := Idle.settle (rnAttackUnblockedToDamageStack gDbl0 #[dblK]) 20
  let dmgDoublerOk :=
    rnLife gDblRes ⟨1⟩ == 16 &&
    (gDblRes.object! dblK).status.renowned &&
    (gDblRes.object! dblK).status.counterCount .plusOnePlusOne == 2
  -- (iii) `damageCantBePrevented` overrides player protection from white -> triggers Renown 2!
  let gUnp0 := addToHand (rnEveryColor (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnPlayerProtWhite ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) rnDamageCantBePrevented ⟨0⟩
  let unpK := (namedPermanent gUnp0 "Valiant Knight Test").id
  let unpCard := (handCardNamed gUnp0 ⟨0⟩ "Skullcrack Renown Test").id
  let gUnp1 := Idle.settle (mustApply (mustApply gUnp0 ⟨0⟩ (.cast unpCard)) ⟨0⟩ .pay) 20
  let gUnpRes := Idle.settle (rnAttackUnblockedToDamageStack gUnp1 #[unpK]) 20
  let unpreventableOk :=
    rnLife gUnpRes ⟨1⟩ == 18 &&
    (gUnpRes.object! unpK).status.renowned &&
    (gUnpRes.object! unpK).status.counterCount .plusOnePlusOne == 2
  -- (iv) `lifeTotalCantChange` & `damageReducesLifeToAtLeastOne`: combat damage is still dealt -> triggers!
  let gLc0 := addToHand (rnEveryColor (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) rnLifeCantChange ⟨1⟩
  let lcK := (namedPermanent gLc0 "Valiant Knight Test").id
  let lcCard := (handCardNamed gLc0 ⟨1⟩ "Life Lock Renown Test").id
  let gLc1 := Idle.settle (mustApply (mustApply (mustApply gLc0 ⟨0⟩ .pass) ⟨1⟩ (.cast lcCard)) ⟨1⟩ .pay) 20
  let gLcRes := Idle.settle (rnAttackUnblockedToDamageStack gLc1 #[lcK]) 20
  let gAg0 := (addToHand (rnEveryColor (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) rnAngelsGrace ⟨1⟩).setLifeTotal ⟨1⟩ 1
  let agK := (namedPermanent gAg0 "Valiant Knight Test").id
  let agCard := (handCardNamed gAg0 ⟨1⟩ "Grace Floor Renown Test").id
  let gAg1 := Idle.settle (mustApply (mustApply (mustApply gAg0 ⟨0⟩ .pass) ⟨1⟩ (.cast agCard)) ⟨1⟩ .pay) 20
  let gAgRes := Idle.settle (rnAttackUnblockedToDamageStack gAg1 #[agK]) 20
  let lifeLockOk :=
    rnLife gLcRes ⟨1⟩ == 20 && (gLcRes.object! lcK).status.renowned &&
    rnLife gAgRes ⟨1⟩ == 1 && (gAgRes.object! agK).status.renowned
  -- (v) Infect (CR 702.90a): combat damage to player as poison counters STILL triggers Renown!
  let gInf0 := addPermanent rnMain rnInfectRenown ⟨0⟩ ⟨0⟩
  let infK := (namedPermanent gInf0 "Glistening Champion Test").id
  let gInfRes := Idle.settle (rnAttackUnblockedToDamageStack gInf0 #[infK]) 20
  let infectOk :=
    rnLife gInfRes ⟨1⟩ == 20 &&
    rnPoison gInfRes ⟨1⟩ == 2 &&
    (gInfRes.object! infK).status.renowned &&
    (gInfRes.object! infK).status.counterCount .plusOnePlusOne == 2
  -- (vi) Lifelink (CR 702.15): life gain happens with combat damage; Renown triggers via stack
  let gLl0 := addPermanent rnMain rnLifelinkRenown ⟨0⟩ ⟨0⟩
  let llK := (namedPermanent gLl0 "War Oracle Test").id
  let gLlStack := rnAttackUnblockedToDamageStack gLl0 #[llK]
  let gLlRes := Idle.settle gLlStack 20
  let lifelinkOk :=
    rnLife gLlStack ⟨0⟩ == 23 && rnLife gLlStack ⟨1⟩ == 17 &&
    gLlStack.stack.size == 1 && !(gLlStack.object! llK).status.renowned &&
    (gLlRes.object! llK).status.renowned &&
    (gLlRes.object! llK).status.counterCount .plusOnePlusOne == 1
  -- (vii) Shroud (CR 115.10a): Renown does not target, so it resolves normally on Shroud creatures!
  let gSh0 := addPermanent rnMain rnShroudHexproofRenown ⟨0⟩ ⟨0⟩
  let shK := (namedPermanent gSh0 "Veiled Champion Test").id
  let gShRes := Idle.settle (rnAttackUnblockedToDamageStack gSh0 #[shK]) 20
  let shroudOk :=
    (gShRes.object! shK).status.renowned &&
    (gShRes.object! shK).status.counterCount .plusOnePlusOne == 2
  -- (viii) `Renown 0`: triggers onto stack, puts 0 counters (no CounterWatcher life gain, no Hardened Scales),
  -- STILL becomes renowned, fires Valeron Wardens draw, and does NOT trigger on next combat!
  let gZ0 := addPermanent (addPermanent (addPermanent (addPermanent rnMain rnRenownZero ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩) rnCounterWatcher ⟨0⟩ ⟨0⟩) rnHardenedScales ⟨0⟩ ⟨0⟩
  let zK := (namedPermanent gZ0 "Humble Squire Test").id
  let gZStack := rnAttackUnblockedToDamageStack gZ0 #[zK]
  let gZRes := Idle.settle gZStack 30
  let gZNextStack := rnAttackUnblockedToDamageStack (rnNextMainOf gZRes ⟨0⟩) #[zK]
  let renownZeroOk :=
    gZStack.stack.size == 1 &&
    (gZRes.object! zK).status.renowned &&
    (gZRes.object! zK).status.counterCount .plusOnePlusOne == 0 &&
    rnLife gZRes ⟨0⟩ == 20 &&
    (gZRes.player ⟨0⟩).hand.size == 1 &&
    gZNextStack.stack.isEmpty
  partialPrevOk && dmgDoublerOk && unpreventableOk && lifeLockOk &&
    infectOk && lifelinkOk && shroudOk && renownZeroOk

-- 2d. Combat-step timing: Trample (CR 702.19b incl. simultaneous lethal combat death CR 702.112b),
-- First strike (CR 702.7), Double strike (CR 702.4 incl. Stifle on first-strike trigger)
#guard
  -- (i) Trample 4/2 blocked by 1/1 -> 1 to blocker, 3 to player -> survives & becomes renowned (6/4)
  let gTr0 := addPermanent (addPermanent rnMain rnTrampler ⟨0⟩ ⟨0⟩) rnVanilla11 ⟨1⟩ ⟨1⟩
  let trW := (namedPermanent gTr0 "Rhox Mauler Test").id
  let trB := (namedPermanent gTr0 "Vanilla Footman 1/1 Renown Test").id
  let gTrStack := rnBlockToCombatDamageStack (rnAttackIntoBlockers gTr0 #[trW]) #[(trB, trW)]
  let gTrRes := Idle.settle gTrStack 20
  let trampleSurviveOk :=
    rnLife gTrRes ⟨1⟩ == 17 &&
    gTrStack.stack.size == 1 &&
    (gTrRes.object! trW).status.renowned &&
    (gTrRes.object! trW).status.counterCount .plusOnePlusOne == 2 &&
    gTrRes.power (gTrRes.object! trW) == 6
  -- (ii) Trample 4/2 blocked by 1/1 Deathtouch -> deals 3 to player AND dies to deathtouch SBA simultaneously!
  -- Trigger still enters stack, but on resolution CR 702.112b: only permanents can become renowned -> NO Valeron Wardens draw!
  let gTd0 := addPermanent (addPermanent (addPermanent rnMain rnTrampler ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩) rnDeathtouch11 ⟨1⟩ ⟨1⟩
  let tdW := (namedPermanent gTd0 "Rhox Mauler Test").id
  let tdB := (namedPermanent gTd0 "Venom Blocker 1/1 Test").id
  let gTdStack := rnBlockToCombatDamageStack (rnAttackIntoBlockers gTd0 #[tdW]) #[(tdB, tdW)]
  let gTdRes := Idle.settle gTdStack 30
  let trampleDeadNoRenownOk :=
    rnLife gTdRes ⟨1⟩ == 17 &&
    !onBattlefield gTdRes "Rhox Mauler Test" &&
    gTdStack.stack.size == 1 &&
    renownedEventCount gTdRes == 0 &&
    (gTdRes.player ⟨0⟩).hand.size == 0
  -- (iii) First strike: triggers & resolves in first-strike combat damage step (before regular step)
  let gFs0 := addPermanent rnMain rnFirstStriker ⟨0⟩ ⟨0⟩
  let fsK := (namedPermanent gFs0 "Akroan Vanguard Test").id
  let gFsStack := rnAttackUnblockedToDamageStack gFs0 #[fsK]
  let gFsRes := Idle.settle gFsStack 20
  let firstStrikeOk :=
    gFsStack.step == .combatDamage &&
    gFsStack.pendingRegularCombatDamage &&
    gFsStack.stack.size == 1 &&
    (gFsRes.object! fsK).status.renowned &&
    (gFsRes.object! fsK).status.counterCount .plusOnePlusOne == 1
  -- (iv) Double strike (2/2, Renown 2): deals 2 in first-strike step -> becomes 4/4 renowned ->
  -- deals 4 in regular step (total 6 damage: life 20 -> 14) and does NOT trigger a second time!
  let gDs0 := addPermanent rnMain rnDoubleStriker ⟨0⟩ ⟨0⟩
  let dsK := (namedPermanent gDs0 "Twin-Blade Champion Test").id
  let gDsFirstStack := rnAttackUnblockedToDamageStack gDs0 #[dsK]
  let gDsRegStack := rnAdvanceToRegularDamageStack gDsFirstStack
  let gDsRes := Idle.settle gDsRegStack 20
  let doubleStrikeOk :=
    gDsFirstStack.stack.size == 1 &&
    rnLife gDsFirstStack ⟨1⟩ == 18 &&
    gDsRegStack.stack.isEmpty &&
    rnLife gDsRes ⟨1⟩ == 14 &&
    (gDsRes.object! dsK).status.renowned &&
    (gDsRes.object! dsK).status.counterCount .plusOnePlusOne == 2 &&
    renownedEventCount gDsRes (some dsK) == 1
  -- (v) Double strike + Stifle on first-strike Renown trigger -> stays 2/2 unrenowned -> deals 2 in regular
  -- step (life 20 -> 16) AND triggers Renown 2 AGAIN in regular step -> becomes 4/4 renowned!
  let gDst0 := addToHand (addPermanent rnMain rnDoubleStriker ⟨0⟩ ⟨0⟩) rnStifle ⟨1⟩
  let dstK := (namedPermanent gDst0 "Twin-Blade Champion Test").id
  let gDstFirst := rnEveryColor (rnAttackUnblockedToDamageStack gDst0 #[dstK]) ⟨1⟩ 4
  let gDstP1 := mustApply gDstFirst ⟨0⟩ .pass
  let stifleCard := (handCardNamed gDstP1 ⟨1⟩ "Stifle Renown Test").id
  let trigId := (gDstP1.stack.back!).objectId
  let gDstCountered := Idle.settle (mustApply (mustApply (mustApply gDstP1 ⟨1⟩ (.cast stifleCard)) ⟨1⟩ (.target (.card trigId))) ⟨1⟩ .pay) 20
  let gDstRegStack := rnAdvanceToRegularDamageStack gDstCountered
  let gDstRes := Idle.settle gDstRegStack 20
  let doubleStrikeStifleOk :=
    !(gDstCountered.object! dstK).status.renowned &&
    gDstRegStack.stack.size == 1 &&
    rnLife gDstRes ⟨1⟩ == 16 &&
    (gDstRes.object! dstK).status.renowned &&
    (gDstRes.object! dstK).status.counterCount .plusOnePlusOne == 2
  trampleSurviveOk && trampleDeadNoRenownOk && firstStrikeOk && doubleStrikeOk && doubleStrikeStifleOk

-- 2e. Counter interactions: Solemnity (CR 101.2 / 101.3: still becomes renowned!), Hardened Scales,
-- Doubling Season, pause-safe CR 616.1 non-commuting interactive choice (both orders!),
-- CR 122.6 counter trigger, and CR 704.5q -1/-1 counter annihilation
#guard
  -- (i) Solemnity (`cantHaveCountersPutOn`): 0 counters placed, STILL becomes renowned & draws via Valeron Wardens!
  let gSol0 := addPermanent (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnSolemnity ⟨1⟩ ⟨1⟩) rnValeronWardens ⟨0⟩ ⟨0⟩
  let solK := (namedPermanent gSol0 "Valiant Knight Test").id
  let gSolRes := Idle.settle (rnAttackUnblockedToDamageStack gSol0 #[solK]) 30
  let gSolNextStack := rnAttackUnblockedToDamageStack (rnNextMainOf gSolRes ⟨0⟩) #[solK]
  let solemnityOk :=
    (gSolRes.object! solK).status.counterCount .plusOnePlusOne == 0 &&
    (gSolRes.object! solK).status.renowned &&
    (gSolRes.player ⟨0⟩).hand.size == 1 &&
    gSolNextStack.stack.isEmpty
  -- (ii) Hardened Scales (+1) & CounterWatcher (CR 122.6): Renown 2 puts 3 counters, gains 1 life, becomes renowned
  let gHs0 := addPermanent (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnHardenedScales ⟨0⟩ ⟨0⟩) rnCounterWatcher ⟨0⟩ ⟨0⟩
  let hsK := (namedPermanent gHs0 "Valiant Knight Test").id
  let gHsRes := Idle.settle (rnAttackUnblockedToDamageStack gHs0 #[hsK]) 30
  let scalesOk :=
    (gHsRes.object! hsK).status.counterCount .plusOnePlusOne == 3 &&
    (gHsRes.object! hsK).status.renowned &&
    rnLife gHsRes ⟨0⟩ == 21
  -- (iii) Doubling Season (x2): Renown 2 puts 4 counters and becomes renowned
  let gDs0 := addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnDoublingSeason ⟨0⟩ ⟨0⟩
  let dsK := (namedPermanent gDs0 "Valiant Knight Test").id
  let gDsRes := Idle.settle (rnAttackUnblockedToDamageStack gDs0 #[dsK]) 30
  let doublingOk :=
    (gDsRes.object! dsK).status.counterCount .plusOnePlusOne == 4 &&
    (gDsRes.object! dsK).status.renowned
  -- (iv) Pause-safe CR 616.1 non-commuting interactive choice: Hardened Scales (+1) + Doubling Season (x2)
  -- on Renown 2 + Valeron Wardens! Order A ((2+1)*2 = 6) and Order B (2*2+1 = 5) BOTH finish setting
  -- `renowned = true` and triggering Valeron Wardens draw!
  let gNc0 := addPermanent (addPermanent (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnHardenedScales ⟨0⟩ ⟨0⟩) rnDoublingSeason ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩
  let ncK := (namedPermanent gNc0 "Valiant Knight Test").id
  let gNcPrompt := rnResolveToReplacementPrompt (rnAttackUnblockedToDamageStack gNc0 #[ncK])
  let nonCommutingOk :=
    match gNcPrompt.pending with
    | .chooseReplacement chooser choices =>
      if h2 : choices.size = 2 then
        let c0 := choices[0]'(by omega)
        let c1 := choices[1]'(by omega)
        let gA := Idle.settle (mustApply gNcPrompt chooser (.chooseReplacement c0)) 40
        let gB := Idle.settle (mustApply gNcPrompt chooser (.chooseReplacement c1)) 40
        let nA := (gA.object! ncK).status.counterCount .plusOnePlusOne
        let nB := (gB.object! ncK).status.counterCount .plusOnePlusOne
        chooser == ⟨0⟩ &&
        ((nA == 6 && nB == 5) || (nA == 5 && nB == 6)) &&
        (gA.object! ncK).status.renowned && (gB.object! ncK).status.renowned &&
        (gA.player ⟨0⟩).hand.size == 1 && (gB.player ⟨0⟩).hand.size == 1
      else false
    | _ => false
  -- (v) CR 704.5q `-1 / -1` counter annihilation: creature with 1 `-1 / -1` counter gets 2 `+1/+1` counters from Renown 2
  -- (one pair annihilates leaving 1 `+1/+1` counter), STILL becomes renowned and stays renowned!
  let gAnn0 := addPermanent rnMain rnTrampler ⟨0⟩ ⟨0⟩
  let annW := (namedPermanent gAnn0 "Rhox Mauler Test").id
  let gAnn1 := gAnn0.putCountersCore annW .minusOneMinusOne 1 (byPlayer := some ⟨0⟩)
  let gAnnRes := Idle.settle (rnAttackUnblockedToDamageStack gAnn1 #[annW]) 30
  -- Also test full counter annihilation to 0 (2 `-1 / -1` counters on 1/3 Valeron Wardens + Renown 2 -> 0 counters, STILL renowned!):
  let gAnnFull0 := addPermanent rnMain rnValeronWardens ⟨0⟩ ⟨0⟩
  let annV := (namedPermanent gAnnFull0 "Valeron Wardens Test").id
  let gAnnFull1 := gAnnFull0.putCountersCore annV .minusOneMinusOne 2 (byPlayer := some ⟨0⟩)
  -- Valeron Wardens is 1/3 -> with two -1/-1 counters it would be -1/1 (0 combat damage), so give it +2/+0 first via pump or use 3/3!
  let gAnnFull2 := gAnnFull1.createEffect (.layered (.objects #[annV]) (.ptModify 2 0) .untilEndOfTurn)
  let gAnnFullRes := Idle.settle (rnAttackUnblockedToDamageStack gAnnFull2 #[annV]) 30
  let annihilationOk :=
    (gAnnRes.object! annW).status.counterCount .minusOneMinusOne == 0 &&
    (gAnnRes.object! annW).status.counterCount .plusOnePlusOne == 1 &&
    (gAnnRes.object! annW).status.renowned &&
    (rnAttackUnblockedToDamageStack (rnNextMainOf gAnnRes ⟨0⟩) #[annW]).stack.isEmpty &&
    (gAnnFullRes.object! annV).status.counterCount .minusOneMinusOne == 0 &&
    (gAnnFullRes.object! annV).status.counterCount .plusOnePlusOne == 0 &&
    (gAnnFullRes.object! annV).status.renowned &&
    (gAnnFullRes.player ⟨0⟩).hand.size == 1 &&
    (rnAttackUnblockedToDamageStack (rnNextMainOf gAnnFullRes ⟨0⟩) #[annV]).stack.isEmpty
  solemnityOk && scalesOk && doublingOk && nonCommutingOk && annihilationOk

/-! ### 3. CR 702.112b Non-Copiable Permanent Designation, Mid-Stack Edge Cases & Iconic Renown Cards -/

-- 3a. Designation persistence (loseAllAbilities, control change, phasing out/in CR 702.26d,
-- DFC transform CR 712.15, Vehicle de-animating), leave-battlefield reset (CR 400.7),
-- and non-copiability (Clone CR 702.112b)
#guard
  let g0 := addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩
  let kId := (namedPermanent g0 "Valiant Knight Test").id
  let gRen := Idle.settle (rnAttackUnblockedToDamageStack g0 #[kId]) 20
  -- (i) Layer 6 `loseAllAbilities`: STAYS renowned!
  let gLose := gRen.createEffect (.layered (.objects #[kId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAbilitiesPersistOk :=
    (gLose.object! kId).status.renowned &&
    (gLose.effectiveKeywords (gLose.object! kId)).isEmpty
  -- (ii) Control change: STAYS renowned, and attacking its former controller does NOT re-trigger Renown!
  let gCtrl := gRen.createEffect (.layered (.objects #[kId]) (.control ⟨1⟩) .indefinite)
  let gCtrlNext := rnNextMainOf gCtrl ⟨1⟩
  let gCtrlAtkStack := rnAttackUnblockedToDamageStack gCtrlNext #[kId] (defender := ⟨0⟩)
  let controlChangePersistOk :=
    gCtrl.controlledBy (gCtrl.object! kId) ⟨1⟩ &&
    (gCtrl.object! kId).status.renowned &&
    gCtrlAtkStack.stack.isEmpty &&
    (gCtrlAtkStack.object! kId).status.counterCount .plusOnePlusOne == 2 &&
    rnLife gCtrlAtkStack ⟨0⟩ == 16
  -- (iii) Phasing out & phasing back in (CR 702.26d): STAYS renowned!
  let gPhOut := gRen.phaseOutPermanents #[gRen.object! kId]
  let gPhIn := rnNextMainOf gPhOut ⟨0⟩
  let phasingPersistOk :=
    (gPhOut.object! kId).status.phasedOut &&
    (gPhOut.object! kId).status.renowned &&
    !(gPhIn.object! kId).status.phasedOut &&
    (gPhIn.object! kId).status.renowned &&
    (rnAttackUnblockedToDamageStack gPhIn #[kId]).stack.isEmpty
  -- (iv) Transforming DFC (CR 712.15): back face becomes renowned -> transforms back to front -> STAYS renowned!
  let gDfc0 := rnEveryColor (addPermanent rnMain rnDfcKnight ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let dfcId := (namedPermanent gDfc0 "Front Novice Test").id
  let gDfcBack := Idle.settle (mustApply (mustApply gDfc0 ⟨0⟩ (.activate dfcId 0)) ⟨0⟩ .pay) 20
  let gDfcRen := Idle.settle (rnAttackUnblockedToDamageStack gDfcBack #[dfcId]) 20
  let gDfcFront := Idle.settle (mustApply (mustApply (rnEveryColor gDfcRen ⟨0⟩ 4) ⟨0⟩ (.activate dfcId 0)) ⟨0⟩ .pay) 20
  let dfcPersistOk :=
    (gDfcBack.object! dfcId).status.transformed &&
    (gDfcRen.object! dfcId).status.renowned &&
    (gDfcRen.object! dfcId).status.counterCount .plusOnePlusOne == 2 &&
    !(gDfcFront.object! dfcId).status.transformed &&
    (gDfcFront.object! dfcId).status.renowned
  -- (v) Crewed Vehicle becomes renowned, stops being a creature at EOT -> STAYS renowned!
  let gVeh0 := addPermanent (addPermanent rnMain rnVehicle ⟨0⟩ ⟨0⟩) rnVanilla11 ⟨0⟩ ⟨0⟩
  let vehId := (namedPermanent gVeh0 "Champion Chariot Test").id
  let crewId := (namedPermanent gVeh0 "Vanilla Footman 1/1 Renown Test").id
  let gVehCrew := Idle.settle (mustApply (mustApply gVeh0 ⟨0⟩ (.activate vehId 0)) ⟨0⟩ (.choosePermanents #[crewId])) 20
  let gVehRen := Idle.settle (rnAttackUnblockedToDamageStack gVehCrew #[vehId]) 20
  let gVehNext := rnNextMainOf gVehRen ⟨0⟩
  let vehiclePersistOk :=
    (gVehRen.object! vehId).status.renowned &&
    (gVehRen.object! vehId).status.counterCount .plusOnePlusOne == 2 &&
    !gVehNext.isCreature (gVehNext.object! vehId) &&
    (gVehNext.object! vehId).status.renowned
  -- (vi) Leave-battlefield reset (CR 400.7 / 702.112b): Blink resets `renowned = false` -> can become renowned again!
  let gBlk0 := addToHand (rnEveryColor gRen ⟨0⟩ 4) rnBlink ⟨0⟩
  let blinkCard := (handCardNamed gBlk0 ⟨0⟩ "Blink Champion Test").id
  let gBlinked := Idle.settle (mustApply (mustApply (mustApply gBlk0 ⟨0⟩ (.cast blinkCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 20
  let newKId := (namedPermanent gBlinked "Valiant Knight Test").id
  let gBlinkNext := rnNextMainOf gBlinked ⟨0⟩
  let gBlinkRen := Idle.settle (rnAttackUnblockedToDamageStack gBlinkNext #[newKId]) 20
  let blinkResetOk :=
    newKId != kId &&
    !(gBlinked.object! newKId).status.renowned &&
    (gBlinked.object! newKId).status.counterCount .plusOnePlusOne == 0 &&
    (gBlinkRen.object! newKId).status.renowned &&
    (gBlinkRen.object! newKId).status.counterCount .plusOnePlusOne == 2
  -- (vii) Non-copiability (CR 702.112b): Clone copying a renowned creature enters NOT renowned and triggers its own Renown!
  let gCl0 := addToHand (rnEveryColor (skipTo gRen .postcombatMain 40) ⟨0⟩ 6) rnClone ⟨0⟩
  let clCard := (handCardNamed gCl0 ⟨0⟩ "Champion Clone Test").id
  let gClPrompt := mustApply (mustApply (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClEnt : Game :=
    match gClPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some kId) with
      | some cid => Idle.settle (mustApply gClPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gClPrompt 20
    | _ => Idle.settle gClPrompt 20
  let clonePerm? := gClEnt.battlefield.find? fun o => o.id != kId && gClEnt.name o == "Valiant Knight Test"
  let cloneNotRenownedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClNext := rnNextMainOf gClEnt ⟨0⟩
      let gClRen := Idle.settle (rnAttackUnblockedToDamageStack gClNext #[cl.id]) 20
      !cl.status.renowned &&
      (gClRen.object! cl.id).status.renowned &&
      (gClRen.object! cl.id).status.counterCount .plusOnePlusOne == 2
  loseAbilitiesPersistOk && controlChangePersistOk && phasingPersistOk &&
    dfcPersistOk && vehiclePersistOk && blinkResetOk && cloneNotRenownedOk

-- 3b. Mid-stack source edge cases while Renown trigger is on the stack:
-- destroy / bounce / blink (CR 400.7) / phase out (CR 702.26b) prevent becoming renowned & watchers;
-- loseAllAbilities (CR 113.7a), de-animation (CR 700.7 / 702.112b), and control change still make it renowned!
#guard
  let baseG := addPermanent (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨1⟩ ⟨1⟩
  let kId := (namedPermanent baseG "Valiant Knight Test").id
  -- (i) Destroyed mid-stack -> NO counters, NOT renowned, NO Valeron Wardens draw!
  let gDes0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnMurder ⟨0⟩) #[kId]) ⟨0⟩ 8
  let murdCard := (handCardNamed gDes0 ⟨0⟩ "Destroy Champion Test").id
  let gDesRes := Idle.settle (mustApply (mustApply (mustApply gDes0 ⟨0⟩ (.cast murdCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 30
  let destroyMidOk := !onBattlefield gDesRes "Valiant Knight Test" && renownedEventCount gDesRes == 0 && (gDesRes.player ⟨0⟩).hand.size == 0
  -- (ii) Bounced mid-stack -> NO counters, NOT renowned, NO draw!
  let gBnc0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnBounce ⟨0⟩) #[kId]) ⟨0⟩ 8
  let bncCard := (handCardNamed gBnc0 ⟨0⟩ "Unsummon Champion Test").id
  let gBncRes := Idle.settle (mustApply (mustApply (mustApply gBnc0 ⟨0⟩ (.cast bncCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 30
  let bounceMidOk := !onBattlefield gBncRes "Valiant Knight Test" && renownedEventCount gBncRes == 0 && (gBncRes.player ⟨0⟩).hand.size == 1 -- bounced knight only
  -- (iii) Blinked mid-stack (CR 400.7: new object!) -> new object is NOT renowned & has 0 counters!
  let gBln0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnBlink ⟨0⟩) #[kId]) ⟨0⟩ 8
  let blnCard := (handCardNamed gBln0 ⟨0⟩ "Blink Champion Test").id
  let gBlnRes := Idle.settle (mustApply (mustApply (mustApply gBln0 ⟨0⟩ (.cast blnCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 30
  let blnNewId := (namedPermanent gBlnRes "Valiant Knight Test").id
  let blinkMidOk :=
    blnNewId != kId &&
    !(gBlnRes.object! blnNewId).status.renowned &&
    (gBlnRes.object! blnNewId).status.counterCount .plusOnePlusOne == 0 &&
    renownedEventCount gBlnRes == 0 &&
    (gBlnRes.player ⟨0⟩).hand.size == 0
  -- (iv) Phased out mid-stack (CR 702.26b) -> NO counters, NOT renowned, NO draw!
  let gPh0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnPhaseOutSpell ⟨0⟩) #[kId]) ⟨0⟩ 8
  let phCard := (handCardNamed gPh0 ⟨0⟩ "Phase Out Champion Test").id
  let gPhRes := Idle.settle (mustApply (mustApply (mustApply gPh0 ⟨0⟩ (.cast phCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 30
  let phaseMidOk :=
    (gPhRes.object! kId).status.phasedOut &&
    !(gPhRes.object! kId).status.renowned &&
    (gPhRes.object! kId).status.counterCount .plusOnePlusOne == 0 &&
    renownedEventCount gPhRes == 0 &&
    (gPhRes.player ⟨0⟩).hand.size == 0
  -- (v) Loses all abilities mid-stack (CR 113.7a) -> STILL gets 2 counters, becomes renowned, triggers Valeron Wardens!
  let gLa0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnLoseAllInstant ⟨0⟩) #[kId]) ⟨0⟩ 8
  let laCard := (handCardNamed gLa0 ⟨0⟩ "Humble Champion Test").id
  let gLaRes := Idle.settle (mustApply (mustApply (mustApply gLa0 ⟨0⟩ (.cast laCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 30
  let loseAllMidOk :=
    (gLaRes.object! kId).status.renowned &&
    (gLaRes.object! kId).status.counterCount .plusOnePlusOne == 2 &&
    (gLaRes.player ⟨0⟩).hand.size == 1
  -- (vi) Becomes noncreature artifact mid-stack (CR 700.7 / 702.112b) -> STILL a permanent, gets 2 counters & becomes renowned!
  let gDa0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnDeanimateSpell ⟨0⟩) #[kId]) ⟨0⟩ 8
  let daCard := (handCardNamed gDa0 ⟨0⟩ "Deanimate Artifact Test").id
  let gDaRes := Idle.settle (mustApply (mustApply (mustApply gDa0 ⟨0⟩ (.cast daCard)) ⟨0⟩ (.target (.permanent kId))) ⟨0⟩ .pay) 30
  let deanimateMidOk :=
    !gDaRes.isCreature (gDaRes.object! kId) &&
    (gDaRes.object! kId).status.renowned &&
    (gDaRes.object! kId).status.counterCount .plusOnePlusOne == 2 &&
    (gDaRes.player ⟨0⟩).hand.size == 0 -- not a creature anymore so Valeron Wardens ("a creature you control") didn't trigger!
  -- (vii) Stolen by opponent mid-stack -> STILL becomes renowned, and OPPONENT's Valeron Wardens draws (not Player 0's)!
  let gSt0 := rnEveryColor (rnAttackUnblockedToDamageStack (addToHand baseG rnStealInstant ⟨1⟩) #[kId]) ⟨1⟩ 8
  let gStP1 := mustApply gSt0 ⟨0⟩ .pass
  let stCard := (handCardNamed gStP1 ⟨1⟩ "Steal Champion Test").id
  let gStRes := Idle.settle (mustApply (mustApply (mustApply gStP1 ⟨1⟩ (.cast stCard)) ⟨1⟩ (.target (.permanent kId))) ⟨1⟩ .pay) 30
  let stealMidOk :=
    gStRes.controlledBy (gStRes.object! kId) ⟨1⟩ &&
    (gStRes.object! kId).status.renowned &&
    (gStRes.object! kId).status.counterCount .plusOnePlusOne == 2 &&
    (gStRes.player ⟨0⟩).hand.size == 0 &&
    (gStRes.player ⟨1⟩).hand.size == 1
  destroyMidOk && bounceMidOk && blinkMidOk && phaseMidOk && loseAllMidOk && deanimateMidOk && stealMidOk

-- 3c. Iconic Magic Origins cards, watcher triggers (self, controlled, batch, Aura host),
-- conditional untap (`Enshrouding Mist`), and `"renowned"` / `"non-renowned"` predicates
#guard
  -- (i) Honored Hierarch: gains vigilance and "{T}: Add one mana of any color." ONLY once renowned!
  let gHh0 := addPermanent rnMain rnHonoredHierarch ⟨0⟩ ⟨0⟩
  let hhId := (namedPermanent gHh0 "Honored Hierarch Test").id
  let hhBeforeOk :=
    !gHh0.hasVigilance (gHh0.object! hhId) &&
    (gHh0.manaAbilityDefs (gHh0.object! hhId)).isEmpty
  let gHhRen := Idle.settle (rnAttackUnblockedToDamageStack gHh0 #[hhId]) 20
  let gHhNext := rnNextMainOf gHhRen ⟨0⟩
  let hhAfterOk :=
    (gHhNext.object! hhId).status.renowned &&
    gHhNext.hasVigilance (gHhNext.object! hhId) &&
    !(gHhNext.manaAbilityDefs (gHhNext.object! hhId)).isEmpty &&
    rnIsOk (gHhNext.activateManaAbility ⟨0⟩ hhId 0 #[.colored .blue])
  -- (ii) Consul's Lieutenant: attacking unrenowned does NOT trigger +1/+1; after becoming renowned,
  -- next turn's attack triggers and buffs other attacking creatures (+1/+1) — even if Lieutenant is killed mid-stack (LKI)!
  let gCl0 := addPermanent (addPermanent rnMain rnConsulsLieutenant ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩
  let clId := (namedPermanent gCl0 "Consul's Lieutenant Test").id
  let allyId := (namedPermanent gCl0 "Vanilla Bear 2/2 Renown Test").id
  let gClAtk1 := mustApply (skipToPending gCl0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[clId, allyId])
  let firstAtkNoBuffOk := gClAtk1.stack.isEmpty
  let gClRen := Idle.settle (rnAdvanceToCombatDamageStack (mustApply (skipToPending gClAtk1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[]))) 30
  let gClNext := addToHand (rnNextMainOf gClRen ⟨0⟩) rnMurder ⟨1⟩
  let gClAtk2 := rnEveryColor (mustApply (skipToPending gClNext .declareAttackers 40) ⟨0⟩ (.declareAttackers #[clId, allyId])) ⟨1⟩ 4
  -- Kill Consul's Lieutenant in response to its attack trigger -> LKI `eo.renowned == true` keeps intervening-if TRUE -> ally gets +1/+1!
  let gClP1 := mustApply gClAtk2 ⟨0⟩ .pass
  let clMurd := (handCardNamed gClP1 ⟨1⟩ "Destroy Champion Test").id
  let gClKilled := Idle.settle (mustApply (mustApply (mustApply gClP1 ⟨1⟩ (.cast clMurd)) ⟨1⟩ (.target (.permanent clId))) ⟨1⟩ .pay) 30
  let secondAtkLkiBuffOk :=
    gClAtk2.stack.size == 1 &&
    !onBattlefield gClKilled "Consul's Lieutenant Test" &&
    gClKilled.power (gClKilled.object! allyId) == 3 &&
    gClKilled.toughness (gClKilled.object! allyId) == 3
  -- (iii) Self watcher (`Renown Chronicler`), Valeron Wardens (controlled watcher), Batch Chronicler, & Aura watcher
  let gW0 := rnEveryColor (addPermanent (addPermanent (addPermanent (addPermanent rnMain rnSelfWatcher ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩) rnBatchWatcher ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let rsId := (namedPermanent gW0 "Renown Chronicler Test").id
  let gW1 := addToHand gW0 rnAuraWatcher ⟨0⟩
  let auraCard := (handCardNamed gW1 ⟨0⟩ "Chronicler's Aura Test").id
  let gW2 := Idle.settle (mustApply (mustApply (mustApply gW1 ⟨0⟩ (.cast auraCard)) ⟨0⟩ (.target (.permanent rsId))) ⟨0⟩ .pay) 20
  let gWRes := Idle.settle (rnAttackUnblockedToDamageStack gW2 #[rsId]) 40
  -- All 4 Player-0 watchers (Renown Chronicler, Valeron Wardens, Batch Chronicler, Chronicler's Aura) draw 1 each = 4 cards;
  -- Opponent's Valeron Wardens does NOT trigger (0 cards)!
  let watchersOk :=
    (gWRes.object! rsId).status.renowned &&
    (gWRes.player ⟨0⟩).hand.size == 4 &&
    (gWRes.player ⟨1⟩).hand.size == 0
  -- (iii-b) Real Gatherer Relic Seeker: becomes renowned -> optional search library for Equipment -> puts Blade of Renown in hand!
  let gRs0 := addPermanent rnMain rnRelicSeeker ⟨0⟩ ⟨0⟩
  let (gRs1, eqLibObj) := gRs0.allocObject rnEquipment ⟨0⟩ (.library ⟨0⟩) none
  let gRs2 := { gRs1 with players := gRs1.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with library := #[eqLibObj.id] ++ pl.library } else pl }
  let relicId := (namedPermanent gRs2 "Relic Seeker Test").id
  let gRsAtk := rnAttackUnblockedToDamageStack gRs2 #[relicId]
  -- Resolve Renown 1 -> puts Relic Seeker's "becomes renowned" trigger on stack -> resolve to optional search prompt!
  let rec advanceToPrompt (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice .. => g
      | .none => if g.stack.isEmpty || g.over then g else advanceToPrompt (mustApply g g.priority .pass) n
      | _ => advanceToPrompt (applyIdle g) n
  let gRsPrompt := advanceToPrompt gRsAtk 20
  let gRsAccept :=
    match gRsPrompt.pending with
    | .resolutionChoice p (.chooseBool ..) => mustApply gRsPrompt p .accept
    | _ => gRsPrompt
  let gRsFound :=
    match gRsAccept.pending with
    | .resolutionChoice p (.chooseObjects _) => Idle.settle (mustApply gRsAccept p (.choosePermanents #[eqLibObj.id])) 20
    | _ => Idle.settle gRsAccept 20
  let relicSeekerOk :=
    (gRsFound.object! relicId).status.renowned &&
    (gRsFound.player ⟨0⟩).hand.any fun cid => (gRsFound.findObject? cid).any fun o => gRsFound.name o == "Blade of Renown Test"
  -- (iv) Enshrouding Mist: untaps target ONLY if renowned!
  let gEm0 := rnEveryColor (addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let emK := (namedPermanent gEm0 "Valiant Knight Test").id
  let emBear := (namedPermanent gEm0 "Vanilla Bear 2/2 Renown Test").id
  let gEmRen := Idle.settle (rnAttackUnblockedToDamageStack gEm0 #[emK, emBear]) 20
  -- Both emK (renowned) and emBear (not renowned) are tapped from attacking!
  let gEmCast1 := addToHand (rnEveryColor gEmRen ⟨0⟩ 4) rnEnshroudingMist ⟨0⟩
  let mist1 := (handCardNamed gEmCast1 ⟨0⟩ "Enshrouding Mist Test").id
  let gEmAfter1 := Idle.settle (mustApply (mustApply (mustApply gEmCast1 ⟨0⟩ (.cast mist1)) ⟨0⟩ (.target (.permanent emK))) ⟨0⟩ .pay) 20
  let gEmCast2 := addToHand gEmAfter1 rnEnshroudingMist ⟨0⟩
  let mist2 := (handCardNamed gEmCast2 ⟨0⟩ "Enshrouding Mist Test").id
  let gEmAfter2 := Idle.settle (mustApply (mustApply (mustApply gEmCast2 ⟨0⟩ (.cast mist2)) ⟨0⟩ (.target (.permanent emBear))) ⟨0⟩ .pay) 20
  let enshroudingMistOk :=
    (gEmRen.object! emK).status.tapped && (gEmRen.object! emBear).status.tapped &&
    !(gEmAfter1.object! emK).status.tapped &&
    (gEmAfter2.object! emBear).status.tapped &&
    gEmAfter2.power (gEmAfter2.object! emBear) == 3
  -- (v) `"Renowned creatures you control get +2/+2"` & `"Non-renowned creatures can't block"` predicates!
  let gPr0 := addPermanent (addPermanent (addPermanent (addPermanent rnMain rnRenownedBuff ⟨0⟩ ⟨0⟩) rnNonRenownedCantBlock ⟨0⟩ ⟨0⟩) rnKnight2 ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨1⟩ ⟨1⟩
  let prK := (namedPermanent gPr0 "Valiant Knight Test").id
  let prBlk := (namedPermanent gPr0 "Vanilla Bear 2/2 Renown Test").id
  let gPrBlk := rnAttackIntoBlockers gPr0 #[prK]
  let gPrRen := Idle.settle (rnBlockToCombatDamageStack gPrBlk #[]) 20
  let predicatesOk :=
    gPr0.power (gPr0.object! prK) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prBlk) (gPrBlk.object! prK) &&
    rnIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prBlk, prK)]) &&
    -- After Renown 2 resolves: base 2/2 + two +1/+1 counters + +2/+2 renowned buff = 6/6!
    gPrRen.power (gPrRen.object! prK) == 6 &&
    gPrRen.toughness (gPrRen.object! prK) == 6
  -- (vi) Layer 4 static condition on `renowned` (`"As long as this creature is renowned, it's an Artifact in addition to its other types."`)
  let l4RenownedCard : CardDef := {
    name := "Gilded Champion Test"
    manaCost := ManaCost.ofColor .white
    types := #[.creature]
    subtypes := #[.human, .knight]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[Keyword.renown 1]
    staticAbilities := #[
      .continuous (some (Condition.thisMatches (.hasDesignation .renowned))) StaticAbility.scopeSelf
        (.modifyTypes { mode := .add, types := #[.artifact] })]
  }
  let gL4_0 := addPermanent rnMain l4RenownedCard ⟨0⟩ ⟨0⟩
  let l4Id := (namedPermanent gL4_0 "Gilded Champion Test").id
  let gL4_1 := Idle.settle (rnAttackUnblockedToDamageStack gL4_0 #[l4Id]) 20
  let layer4CondOk :=
    !gL4_0.isArtifact (gL4_0.object! l4Id) &&
    (gL4_1.object! l4Id).status.renowned &&
    gL4_1.isArtifact (gL4_1.object! l4Id) &&
    gL4_1.isCreature (gL4_1.object! l4Id)
  hhBeforeOk && hhAfterOk && firstAtkNoBuffOk && secondAtkLkiBuffOk &&
    watchersOk && relicSeekerOk && enshroudingMistOk && predicatesOk && layer4CondOk

/-! ### 4. CR 702.112c Cumulative Multiple Instances -/

#guard
  -- (i) Duplicate `Renown 1, renown 1`: BOTH trigger onto stack; first resolves (1 counter + renowned),
  -- second does nothing per CR 603.4 -> total 1 counter, 1 designation event, 1 Valeron Wardens draw!
  let gSame0 := addPermanent (addPermanent rnMain rnDupSame ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩
  let sameK := (namedPermanent gSame0 "Twin-Crest Champion Test").id
  let gSameStack := rnAttackUnblockedToDamageStack gSame0 #[sameK]
  let gSameRes := Idle.settle gSameStack 30
  let dupSameOk :=
    gSameStack.stack.size == 2 &&
    (gSameRes.object! sameK).status.renowned &&
    (gSameRes.object! sameK).status.counterCount .plusOnePlusOne == 1 &&
    renownedEventCount gSameRes (some sameK) == 1 &&
    (gSameRes.player ⟨0⟩).hand.size == 1
  -- (ii) Mixed `Renown 1, renown 2`: CR 603.3b controller orders stack!
  -- Order 0 (put idx 0 = Renown 1 on bottom, idx 1 = Renown 2 on top) -> Renown 2 resolves first -> 2 counters!
  -- Order 1 (put idx 1 = Renown 2 on bottom, idx 0 = Renown 1 on top) -> Renown 1 resolves first -> 1 counter!
  let gMix0 := addPermanent rnMain rnDupMixed ⟨0⟩ ⟨0⟩
  let mixK := (namedPermanent gMix0 "Grand Champion Test").id
  let gMixPrompt := rnAdvanceToTriggerChoice (mustApply (rnAttackIntoBlockers gMix0 #[mixK]) ⟨1⟩ (.declareBlockers #[]))
  let dupMixedOrderingOk :=
    match gMixPrompt.pending with
    | .chooseTriggerToStack p =>
      let gOrd0 := Idle.settle (mustApply gMixPrompt p (.stackTriggers #[0, 1])) 30
      let gOrd1 := Idle.settle (mustApply gMixPrompt p (.stackTriggers #[1, 0])) 30
      p == ⟨0⟩ &&
      (gOrd0.object! mixK).status.renowned && (gOrd1.object! mixK).status.renowned &&
      (gOrd0.object! mixK).status.counterCount .plusOnePlusOne == 2 &&
      (gOrd1.object! mixK).status.counterCount .plusOnePlusOne == 1
    | _ => false
  -- (iii) Stifle top trigger of `Renown 1, renown 2` (with Renown 2 on top) -> bottom Renown 1 still resolves for 1 counter!
  let gStf0 := addToHand (addPermanent rnMain rnDupMixed ⟨0⟩ ⟨0⟩) rnStifle ⟨1⟩
  let stfK := (namedPermanent gStf0 "Grand Champion Test").id
  let gStfStack := rnEveryColor (rnAttackUnblockedToDamageStack gStf0 #[stfK]) ⟨1⟩ 4
  let gStfP1 := mustApply gStfStack ⟨0⟩ .pass
  let stfCard := (handCardNamed gStfP1 ⟨1⟩ "Stifle Renown Test").id
  let topTrigId := (gStfP1.stack.back!).objectId
  let gStfRes := Idle.settle (mustApply (mustApply (mustApply gStfP1 ⟨1⟩ (.cast stfCard)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleTopOk :=
    gStfStack.stack.size == 2 &&
    (gStfRes.object! stfK).status.renowned &&
    (gStfRes.object! stfK).status.counterCount .plusOnePlusOne == 1
  -- (iv) Printed + Global lord + Equipment + temporary grant stacking (multiple triggers) + CR 514.2 cleanup expiry!
  let gStk0 := rnEveryColor (addPermanent (addPermanent (addPermanent rnMain rnGlobalLord ⟨0⟩ ⟨0⟩) rnEquipment ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let stkBear := (namedPermanent gStk0 "Vanilla Bear 2/2 Renown Test").id
  let stkEq := (namedPermanent gStk0 "Blade of Renown Test").id
  let gStk1 := Idle.settle (mustApply (mustApply (mustApply gStk0 ⟨0⟩ (.activate stkEq 0)) ⟨0⟩ (.target (.permanent stkBear))) ⟨0⟩ .pay) 20
  let gStk2 := addToHand gStk1 rnGrantSpell ⟨0⟩
  let grSpell := (handCardNamed gStk2 ⟨0⟩ "Bestow Renown Test").id
  let gStk3 := Idle.settle (mustApply (mustApply (mustApply gStk2 ⟨0⟩ (.cast grSpell)) ⟨0⟩ (.target (.permanent stkBear))) ⟨0⟩ .pay) 20
  let gStkStack := rnAttackUnblockedToDamageStack gStk3 #[stkBear]
  let gStkNext := rnNextMainOf (Idle.settle gStkStack 30) ⟨0⟩
  let stackingAndExpiryOk :=
    -- 3 instances on Bear: Global lord (Renown 1), Equipment (Renown 2), Temp grant (Renown 2)
    gStk3.renownValues (gStk3.object! stkBear) == #[1, 2, 2] &&
    gStkStack.stack.size == 3 &&
    -- After cleanup, temporary grant expires (leaves lord 1 + Equipment 2)
    gStkNext.renownValues (gStkNext.object! stkBear) == #[1, 2]
  dupSameOk && dupMixedOrderingOk && stifleTopOk && stackingAndExpiryOk

/-! ### 5. CR 613 Layers (1a, 3, 6), Morph (CR 708), CR 603.2d Doubling, Multiplayer, 2HG & Replay -/

-- 5a. Layer 1a Copy (CR 707.2) and Layer 3 Text-Change immunity (CR 612.2)
#guard
  -- Clone copying Haste Knight (Haste, Renown 1) copies Renown 1 and triggers on combat damage!
  let gCp0 := addPermanent (addToHand (rnEveryColor rnMain ⟨0⟩ 6) rnClone ⟨0⟩) rnHasteKnight ⟨0⟩ ⟨0⟩
  let hkId := (namedPermanent gCp0 "Swift Champion Test").id
  let clCard := (handCardNamed gCp0 ⟨0⟩ "Champion Clone Test").id
  let gCpPrompt := mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpEnt : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some hkId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let clonePerm? := gCpEnt.battlefield.find? fun o => o.id != hkId && gCpEnt.name o == "Swift Champion Test"
  let copyPrintedOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      let gClRes := Idle.settle (rnAttackUnblockedToDamageStack gCpEnt #[cl.id]) 20
      (gClRes.object! cl.id).status.renowned &&
      (gClRes.object! cl.id).status.counterCount .plusOnePlusOne == 1
  -- Clone copying a vanilla creature with temporary Layer 6 Renown 2 does NOT copy Renown!
  let gT0 := addPermanent (addToHand (rnEveryColor rnMain ⟨0⟩ 6) rnClone ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩
  let tSrc := (namedPermanent gT0 "Vanilla Bear 2/2 Renown Test").id
  let gT1 := gT0.createEffect
    (.layered (.objects #[tSrc]) (.abilities { keywords := #[Keyword.renown 2] } .none) .untilEndOfTurn)
  let tClCard := (handCardNamed gT1 ⟨0⟩ "Champion Clone Test").id
  let gTPrompt := mustApply (mustApply (mustApply (mustApply gT1 ⟨0⟩ (.cast tClCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTEnt : Game :=
    match gTPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tSrc) with
      | some cid => Idle.settle (mustApply gTPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTPrompt 20
    | _ => Idle.settle gTPrompt 20
  let tClone? := gTEnt.battlefield.find? fun o => o.id != tSrc && gTEnt.name o == "Vanilla Bear 2/2 Renown Test"
  let tempNotCopiedOk :=
    gTEnt.hasRenown (gTEnt.object! tSrc) &&
    match tClone? with
    | some cl => !gTEnt.hasRenown cl
    | none => false
  -- Layer 3 Text-Change immunity (CR 612.2): text changes leave Renown intact and triggering!
  let gTc0 := addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Valiant Knight Test").id
  let gTc1 := gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
    |>.createEffect (.layered (.objects #[tcId]) (.text (.replaceCreatureType .knight .goblin)) .untilEndOfTurn)
  let gTcRes := Idle.settle (rnAttackUnblockedToDamageStack gTc1 #[tcId]) 20
  let textChangeOk :=
    (gTcRes.object! tcId).status.renowned &&
    (gTcRes.object! tcId).status.counterCount .plusOnePlusOne == 2
  copyPrintedOk && tempNotCopiedOk && textChangeOk

-- 5b. Layer 6 Grants: Tribal lord, Aura, Emblem, Token, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, and `Backup` (CR 702.165)
#guard
  -- Tribal lord grants Renown 2 to other Knights, NOT to itself and NOT to non-Knights
  let plainKnight : CardDef := fromOracle ["Plain Knight Test", "{1}{W}", "Creature — Human Knight", "2/2"]
  let gTr1 := addPermanent (addPermanent (addPermanent rnMain rnTribalLord ⟨0⟩ ⟨0⟩) plainKnight ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩
  let trLord := (namedPermanent gTr1 "Knight Bannerlord Test").id
  let trKnight := (namedPermanent gTr1 "Plain Knight Test").id
  let trBear := (namedPermanent gTr1 "Vanilla Bear 2/2 Renown Test").id
  let gTrKRes := Idle.settle (rnAttackUnblockedToDamageStack gTr1 #[trKnight]) 20
  let tribalOk :=
    (gTrKRes.object! trKnight).status.renowned &&
    (gTrKRes.object! trKnight).status.counterCount .plusOnePlusOne == 2 &&
    (rnAttackUnblockedToDamageStack gTr1 #[trLord]).stack.isEmpty &&
    (rnAttackUnblockedToDamageStack gTr1 #[trBear]).stack.isEmpty
  -- Aura grant
  let gAu0 := addToHand (rnEveryColor (addPermanent rnMain rnVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) rnAuraGrant ⟨0⟩
  let auBear := (namedPermanent gAu0 "Vanilla Bear 2/2 Renown Test").id
  let auCard := (handCardNamed gAu0 ⟨0⟩ "Mantle of Renown Test").id
  let gAu1 := Idle.settle (mustApply (mustApply (mustApply gAu0 ⟨0⟩ (.cast auCard)) ⟨0⟩ (.target (.permanent auBear))) ⟨0⟩ .pay) 20
  let gAuRes := Idle.settle (rnAttackUnblockedToDamageStack gAu1 #[auBear]) 20
  let auraOk :=
    (gAuRes.object! auBear).status.renowned &&
    (gAuRes.object! auBear).status.counterCount .plusOnePlusOne == 3
  -- Command-zone Emblem grant
  let embDef : CardDef := {
    name := "Renown Emblem"
    types := #[]
    staticAbilities := rnGlobalLord.staticAbilities
  }
  let gEmb0 := (addPermanent rnMain rnVanilla22 ⟨0⟩ ⟨0⟩).createCommandObject ⟨0⟩ embDef
  let embBear := (namedPermanent gEmb0 "Vanilla Bear 2/2 Renown Test").id
  let gEmbRes := Idle.settle (rnAttackUnblockedToDamageStack gEmb0 #[embBear]) 20
  let emblemOk :=
    (gEmbRes.object! embBear).status.renowned &&
    (gEmbRes.object! embBear).status.counterCount .plusOnePlusOne == 1
  -- Token with Renown 1 triggers when dealing combat damage (on next turn after summoning sickness)
  let gTk0 := addToHand (rnEveryColor rnMain ⟨0⟩ 4) rnTokenMaker ⟨0⟩
  let tkSpell := (handCardNamed gTk0 ⟨0⟩ "Summon Champion Test").id
  let gTk1 := Idle.settle (mustApply (mustApply gTk0 ⟨0⟩ (.cast tkSpell)) ⟨0⟩ .pay) 20
  let tkObj? := gTk1.battlefield.find? fun o => o.printed.isToken && gTk1.controlledBy o ⟨0⟩ && gTk1.hasSubtype o .soldier
  let tokenOk :=
    match tkObj? with
    | none => false
    | some tk =>
      let gTkRes := Idle.settle (rnAttackUnblockedToDamageStack (rnNextMainOf gTk1 ⟨0⟩) #[tk.id]) 20
      (gTkRes.object! tk.id).status.renowned &&
      (gTkRes.object! tk.id).status.counterCount .plusOnePlusOne == 1
  -- Max speed — Renown 2: inactive at speed 3, active at speed 4 on battlefield, NEVER granted in hand (CR 702.178b)!
  let gMs0 := addToHand (addPermanent rnMain rnMaxSpeedCard ⟨0⟩ ⟨0⟩) rnMaxSpeedCard ⟨0⟩
  let msId := (namedPermanent gMs0 "Speed Champion Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Speed Champion Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let gMs4Res := Idle.settle (rnAttackUnblockedToDamageStack gMs4 #[msId]) 20
  let maxSpeedOk :=
    (rnAttackUnblockedToDamageStack gMs3 #[msId]).stack.isEmpty &&
    (gMs4Res.object! msId).status.renowned &&
    (gMs4Res.object! msId).status.counterCount .plusOnePlusOne == 2 &&
    (gMs4.effectiveKeywords (gMs4.object! msHandId)).isEmpty
  -- Solved — Creatures you control have renown 1
  let gSol0 := addPermanent (addPermanent rnMain rnSolvedCase ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Famous Blade Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear 2/2 Renown Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let gSolRes := Idle.settle (rnAttackUnblockedToDamageStack gSol1 #[solBear]) 20
  let solvedOk :=
    (rnAttackUnblockedToDamageStack gSol0 #[solBear]).stack.isEmpty &&
    (gSolRes.object! solBear).status.renowned &&
    (gSolRes.object! solBear).status.counterCount .plusOnePlusOne == 1
  -- ∞ — Renown 2
  let gInf0 := addPermanent rnMain rnInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Champion Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gInfRes := Idle.settle (rnAttackUnblockedToDamageStack gInf1 #[infId]) 20
  let infinityOk :=
    (rnAttackUnblockedToDamageStack gInf0 #[infId]).stack.isEmpty &&
    (gInfRes.object! infId).status.renowned &&
    (gInfRes.object! infId).status.counterCount .plusOnePlusOne == 2
  -- Backup 1 + Renown 2 transfers Renown 2 onto another creature (which ALSO gets 1 counter from Backup,
  -- proving external +1/+1 counter doesn't stop it becoming renowned -> 1 + 2 = 3 counters)!
  let gBk0 := addPermanent (addToHand (rnEveryColor rnMain ⟨0⟩ 6) rnBackupCard ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear 2/2 Renown Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Renown Mentor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkRes := Idle.settle (rnAttackUnblockedToDamageStack gBkResolved #[bkBear]) 20
  let backupOk :=
    rnLife gBkRes ⟨1⟩ == 17 &&
    (gBkRes.object! bkBear).status.renowned &&
    (gBkRes.object! bkBear).status.counterCount .plusOnePlusOne == 3
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 Removals, Timestamps (CR 613.7a), `cantHaveKeywords` (CR 101.2),
-- Dependencies (CR 613.8), and Keyword Predicates (`with` / `without renown`)
#guard
  -- Selective `loseKeywords` removes Renown 2 while keeping Renown 1 on `Renown 1, renown 2`
  let gRem0 := addToHand (rnEveryColor (addPermanent rnMain rnDupMixed ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) rnLoseRenown2 ⟨0⟩
  let remId := (namedPermanent gRem0 "Grand Champion Test").id
  let remSpell := (handCardNamed gRem0 ⟨0⟩ "Forget Deeds Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSpell)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let gRemStack := rnAttackUnblockedToDamageStack gRem1 #[remId]
  let gRemRes := Idle.settle gRemStack 20
  let selectiveLoseOk :=
    gRemStack.stack.size == 1 &&
    (gRemRes.object! remId).status.renowned &&
    (gRemRes.object! remId).status.counterCount .plusOnePlusOne == 1
  -- `loseAllAbilities` BEFORE combat damage prevents Renown from triggering
  let gLa0 := addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Valiant Knight Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (rnAttackUnblockedToDamageStack gLa1 #[laId]).stack.isEmpty
  -- CR 613.7a timestamps: loseAll then grant Renown 1 -> triggers; grant Renown 1 then loseAll -> does NOT trigger
  let gTsA0 := addPermanent rnMain rnVanilla22 ⟨0⟩ ⟨0⟩
  let tsAId := (namedPermanent gTsA0 "Vanilla Bear 2/2 Renown Test").id
  let gTsA2 := (gTsA0.createEffect (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[Keyword.renown 1] } .none) .untilEndOfTurn)
  let tsLoseThenGrantOk := (rnAttackUnblockedToDamageStack gTsA2 #[tsAId]).stack.size == 1
  let gTsB2 := (gTsA0.createEffect
    (.layered (.objects #[tsAId]) (.abilities { keywords := #[Keyword.renown 1] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsAId]) (.abilities {} .all) .untilEndOfTurn)
  let tsGrantThenLoseOk := (rnAttackUnblockedToDamageStack gTsB2 #[tsAId]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses opponent's Renown 1 (printed & later-granted), keeps Renown 2!
  let gCh0 := addPermanent (addPermanent rnMain rnDupMixed ⟨0⟩ ⟨0⟩) rnCantHaveRenown1 ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Grand Champion Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[Keyword.renown 1] } .none) .untilEndOfTurn)
  let gChStack := rnAttackUnblockedToDamageStack gCh1 #[chId]
  let gChRes := Idle.settle gChStack 20
  let cantHaveOk :=
    gChStack.stack.size == 1 &&
    (gChRes.object! chId).status.renowned &&
    (gChRes.object! chId).status.counterCount .plusOnePlusOne == 2
  -- CR 613.8 Layer 6 dependency: `"Creatures with renown have flying."` + `"Creatures you control have renown 1."`
  -- in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent rnMain rnPredicateDepFlying ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩) rnGlobalLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear 2/2 Renown Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent rnMain rnGlobalLord ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨0⟩ ⟨0⟩) rnPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear 2/2 Renown Test").id
  let depOk := gDep1.hasFlying (gDep1.object! depBear1) && gDep2.hasFlying (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with renown get +1/+1"` (includes Renown 0!) & `"Creatures without renown can't block"`
  let gPr0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent rnMain rnPredicateBuff ⟨0⟩ ⟨0⟩) rnWithoutCantBlock ⟨0⟩ ⟨0⟩) rnRenownZero ⟨0⟩ ⟨0⟩) rnVanilla22 ⟨1⟩ ⟨1⟩) rnKnight2 ⟨1⟩ ⟨1⟩
  let prZ := (namedPermanent gPr0 "Humble Squire Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear 2/2 Renown Test").id
  let prK := (namedPermanent gPr0 "Valiant Knight Test").id
  let gPrBlk := rnAttackIntoBlockers gPr0 #[prZ]
  let predOk :=
    gPr0.power (gPr0.object! prZ) == 3 && gPr0.toughness (gPr0.object! prZ) == 3 &&
    gPr0.power (gPr0.object! prK) == 3 && gPr0.toughness (gPr0.object! prK) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prZ) &&
    gPrBlk.canBlock (gPrBlk.object! prK) (gPrBlk.object! prZ) &&
    rnIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prZ)]) &&
    rnIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prK, prZ)])
  selectiveLoseOk && loseAllBeforeOk && tsLoseThenGrantOk && tsGrantThenLoseOk &&
    cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2a / 708.8 / 116.2b): hidden while face down, no retroactive
-- trigger if turned face up after combat damage, triggers if turned face up before combat damage,
-- and Layer 6 grant works while face down (turning face up preserves `renowned`)
#guard
  let gFd0 := rnEveryColor (addPermanent rnMain rnMorphKnight ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Champion Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when dealing combat damage -> NO Renown trigger
  let gFdStack := rnAttackUnblockedToDamageStack gFd #[mId]
  let faceDownNoTrig := gFdStack.stack.isEmpty && rnLife gFdStack ⟨1⟩ == 18 && !(gFdStack.object! mId).status.renowned
  -- (ii) Turning face up AFTER combat damage is dealt does NOT retroactively trigger Renown!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (rnEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterDmgNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    !(gTurnedAfter.object! mId).status.renowned
  -- (iii) Turning face up in declare-blockers BEFORE combat damage -> Renown 2 triggers -> 2 counters & renowned!
  let gBlkUnblocked := mustApply (rnAttackIntoBlockers gFd #[mId]) ⟨1⟩ (.declareBlockers #[])
  let gTurnedBefore := Idle.settle (mustApply (mustApply (rnEveryColor gBlkUnblocked ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := rnAdvanceToCombatDamageStack gTurnedBefore
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeDmgTriggersOk :=
    gBeforeStack.stack.size == 1 &&
    !(gBeforeRes.object! mId).status.faceDown &&
    (gBeforeRes.object! mId).status.renowned &&
    (gBeforeRes.object! mId).status.counterCount .plusOnePlusOne == 2
  -- (iv) Face-down Morph granted Renown 2 in Layer 6 -> triggers while face down, AND turning face up preserves `renowned`!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.renown 2] } .none) .untilEndOfTurn)
  let gFdGrantRes := Idle.settle (rnAttackUnblockedToDamageStack gFdGrant #[mId]) 20
  let gFdTurnUp := Idle.settle (mustApply (mustApply (rnEveryColor gFdGrantRes ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    (gFdGrantRes.object! mId).status.renowned &&
    (gFdGrantRes.object! mId).status.counterCount .plusOnePlusOne == 2 &&
    !(gFdTurnUp.object! mId).status.faceDown &&
    (gFdTurnUp.object! mId).status.renowned
  faceDownNoTrig && afterDmgNoRetroOk && beforeDmgTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling, 3-player FFA (incl. CR 800.4a departed defender & Aura granter),
-- Two-Headed Giant (CR 810.5 / 810.7 / 805.10b,e), extra combat, and `Game.replayEvents` determinism
#guard
  -- (i) Permanent trigger doubler (Knight doubler) DOUBLES Knight's Renown 2 -> 2 triggers on stack,
  -- 1st resolves (2 counters + renowned), 2nd fizzles on CR 603.4 intervening-if -> still 2 counters;
  -- Stifling 1st lets 2nd resolve!
  let gKd0 := addToHand (addPermanent (addPermanent rnMain rnKnightDoubler ⟨0⟩ ⟨0⟩) rnKnight2 ⟨0⟩ ⟨0⟩) rnStifle ⟨1⟩
  let kdK := (namedPermanent gKd0 "Valiant Knight Test").id
  let gKdStack := rnEveryColor (rnAttackUnblockedToDamageStack gKd0 #[kdK]) ⟨1⟩ 4
  let gKdRes := Idle.settle gKdStack 20
  let gKdP1 := mustApply gKdStack ⟨0⟩ .pass
  let kdStf := (handCardNamed gKdP1 ⟨1⟩ "Stifle Renown Test").id
  let kdTop := (gKdP1.stack.back!).objectId
  let gKdStfRes := Idle.settle (mustApply (mustApply (mustApply gKdP1 ⟨1⟩ (.cast kdStf)) ⟨1⟩ (.target (.card kdTop))) ⟨1⟩ .pay) 30
  let permDoublerOk :=
    gKdStack.stack.size == 2 &&
    (gKdRes.object! kdK).status.renowned &&
    (gKdRes.object! kdK).status.counterCount .plusOnePlusOne == 2 &&
    (gKdStfRes.object! kdK).status.renowned &&
    (gKdStfRes.object! kdK).status.counterCount .plusOnePlusOne == 2
  -- (ii) Combat-damage doubler doubles Renown 2 (2 on stack); Permanent doubler ALSO doubles Valeron Wardens (2 draws)!
  let gCd0 := addPermanent (addPermanent rnMain rnCombatDamageDoubler ⟨0⟩ ⟨0⟩) rnKnight2 ⟨0⟩ ⟨0⟩
  let cdK := (namedPermanent gCd0 "Valiant Knight Test").id
  let gCdStack := rnAttackUnblockedToDamageStack gCd0 #[cdK]
  let gPd0 := addPermanent (addPermanent (addPermanent rnMain rnPermanentDoubler ⟨0⟩ ⟨0⟩) rnKnight2 ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩
  let pdK := (namedPermanent gPd0 "Valiant Knight Test").id
  let gPdRes := Idle.settle (rnAttackUnblockedToDamageStack gPd0 #[pdK]) 40
  let combatAndWatcherDoublerOk :=
    gCdStack.stack.size == 2 &&
    (gPdRes.object! pdK).status.renowned &&
    (gPdRes.object! pdK).status.counterCount .plusOnePlusOne == 2 &&
    (gPdRes.player ⟨0⟩).hand.size == 2
  -- (iii) Noncombat-damage doubler and attack-trigger-only doubler do NOT double Renown 2 (1 trigger on stack)
  let gNc0 := addPermanent (addPermanent rnMain rnNoncombatDamageDoubler ⟨0⟩ ⟨0⟩) rnKnight2 ⟨0⟩ ⟨0⟩
  let ncK := (namedPermanent gNc0 "Valiant Knight Test").id
  let gAd0 := addPermanent (addPermanent rnMain rnAttackDoubler ⟨0⟩ ⟨0⟩) rnKnight2 ⟨0⟩ ⟨0⟩
  let adK := (namedPermanent gAd0 "Valiant Knight Test").id
  let wrongDoublersOk :=
    (rnAttackUnblockedToDamageStack gNc0 #[ncK]).stack.size == 1 &&
    (rnAttackUnblockedToDamageStack gAd0 #[adK]).stack.size == 1
  -- (iv) Extra combat in same turn: becomes renowned in combat 1, does NOT trigger again in combat 2!
  let gEc0 := addToHand (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnExtraCombat ⟨0⟩
  let ecK := (namedPermanent gEc0 "Valiant Knight Test").id
  let gEcPost1 := rnEveryColor (skipTo (rnAttackUnblockedToDamageStack gEc0 #[ecK]) .postcombatMain 100) ⟨0⟩ 6
  let ecCard := (handCardNamed gEcPost1 ⟨0⟩ "Relentless Renown Test").id
  let gEcCast := Idle.settle (mustApply (mustApply gEcPost1 ⟨0⟩ (.cast ecCard)) ⟨0⟩ .pay) 20
  let gEcStack2 := rnAttackUnblockedToDamageStack gEcCast #[ecK]
  let extraCombatOk :=
    (gEcPost1.object! ecK).status.renowned &&
    (gEcPost1.object! ecK).status.counterCount .plusOnePlusOne == 2 &&
    gEcStack2.stack.isEmpty &&
    rnLife gEcStack2 ⟨1⟩ == 14
  -- (v) 3-player FFA: split attacks against opp3A and opp3B both become renowned;
  -- AND CR 800.4a departed defender (lethal combat damage kills opp3A via SBA AND takes opp3A's Aura
  -- granting Renown 3 with them) -> attacker STILL resolves its already-triggered Renown per CR 113.7a!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingPlayers.filter (·.id != ap3)
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent g3p0 rnKnight2 ap3 ap3) rnTopanFreeblade ap3 ap3
  let k3A := (namedPermanent g3p1 "Valiant Knight Test").id
  let k3B := (namedPermanent g3p1 "Topan Freeblade Test").id
  let g3pDecl := mustApply (skipToPending g3p1 .declareAttackers 40) ap3
    (.declareAttackers #[k3A, k3B] (each := #[some opp3A, some opp3B]))
  let g3pRes := Idle.settle (rnAdvanceToCombatDamageStack (skipToPending g3pDecl .declareBlockers 40)) 40
  let threePlayerSplitOk :=
    (g3pRes.object! k3A).status.renowned && (g3pRes.object! k3A).status.counterCount .plusOnePlusOne == 2 &&
    (g3pRes.object! k3B).status.renowned && (g3pRes.object! k3B).status.counterCount .plusOnePlusOne == 1
  -- Departed defender + departed Aura granter (opp3A at 2 life enchanted ap3's Bear with Mantle of Renown 3)
  let g3d0 := addPermanent g3p0 rnVanilla22 ap3 ap3 |>.setLifeTotal opp3A 2
  let bear3d := (namedPermanent g3d0 "Vanilla Bear 2/2 Renown Test").id
  let g3d2 := addPermanent g3d0 rnAuraGrant opp3A opp3A
  let aura3d := (namedPermanent g3d2 "Mantle of Renown Test").id
  let g3dAtt := g3d2.record (GameEvent.attached g3d2.turnNumber (g3d2.snapshot (g3d2.object! aura3d)) bear3d (cause := .gameRule .continuousEffect))
  let g3dDecl := mustApply (skipToPending g3dAtt .declareAttackers 40) ap3
    (.declareAttackers #[bear3d] (each := #[some opp3A]))
  let g3dRes := Idle.settle (rnAdvanceToCombatDamageStack (skipToPending g3dDecl .declareBlockers 40)) 40
  let threePlayerDepartedOk :=
    !g3dRes.over &&
    !g3dRes.stillInGame opp3A &&
    !onBattlefield g3dRes "Mantle of Renown Test" &&
    (g3dRes.object! bear3d).status.renowned &&
    (g3dRes.object! bear3d).status.counterCount .plusOnePlusOne == 3
  -- (vi) Two-Headed Giant (CR 810.5 / 810.7 / 805.10b,e): unblocked Renown 2 attacker deals combat damage
  -- to chosen defending head -> triggers once, puts 2 counters, becomes renowned; teammate's Valeron Wardens
  -- does NOT trigger (CR 810.5 per-head control isolation)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate0 := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppB := oppTeam[1]!.id
  let g2h1 := emptyHand (emptyHand (addPermanent (addPermanent (addPermanent g2h0 rnKnight2 p0 p0) rnValeronWardens p0 p0) rnValeronWardens mate0 mate0) p0) mate0
  let k2h := (namedPermanent g2h1 "Valiant Knight Test").id
  let g2hStack := rnAttackUnblockedToDamageStack g2h1 #[k2h] (defender := oppB)
  let g2hRes := Idle.settle g2hStack 40
  let twoHgOk :=
    g2hStack.stack.size == 1 &&
    (g2hRes.object! k2h).status.renowned &&
    (g2hRes.object! k2h).status.counterCount .plusOnePlusOne == 2 &&
    (g2hRes.player p0).hand.size == 1 &&
    (g2hRes.player mate0).hand.size == 0
  -- (vii) Deterministic `Game.replayEvents` replay matches live post-combat state!
  let gRp0 := addPermanent (addPermanent rnMain rnKnight2 ⟨0⟩ ⟨0⟩) rnValeronWardens ⟨0⟩ ⟨0⟩
  let rpId := (namedPermanent gRp0 "Valiant Knight Test").id
  let gRp1 := skipTo (rnAttackUnblockedToDamageStack gRp0 #[rpId]) .postcombatMain 100
  let replayed := gRp0.replayEvents (gRp1.events.extract gRp0.events.size gRp1.events.size)
  let replayOk :=
    onBattlefield replayed "Valiant Knight Test" &&
    (replayed.object! rpId).status.renowned &&
    (replayed.object! rpId).status.counterCount .plusOnePlusOne == 2 &&
    rnLife replayed ⟨1⟩ == 18 &&
    (replayed.player ⟨0⟩).hand.size == 1
  permDoublerOk && combatAndWatcherDoublerOk && wrongDoublersOk && extraCombatOk &&
    threePlayerSplitOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Renown
end

/-! ## Consolidated from `Dethrone.lean` -/

section
/-!
# Dethrone (CR 702.105)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.105 (`702.105a–b`):
- Parser, AST, `MechanicKeyword.dethrone`, `PlayerPred.mostLife`, `KeywordTag`,
  `KeywordAbility.isCumulative`, `KeywordAbility.hasDethrone`, `KeywordAbility.expand`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  negative invalid/parameterized parse guards, explicit CR 702.105a trigger wording equivalence,
  and `renderFullOracle` structural `BEq CardDef` round-trips across standalone, inline,
  duplicate, explicit trigger, static global/tribal/temporary/mass grant, Equipment/Aura,
  token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate
  (`with` / `without dethrone`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.105a core attack-trigger semantics (CR 508.1m / 508.3a):
  - Triggers when attacking a player with strictly the most life OR tied for most life; does NOT
    trigger when the attacked player has less life than another living player (including the
    attacking creature's controller)
  - Uses the stack during Declare Attackers with a priority window before the `+1/+1` counter
    is placed, and resolves before Declare Blockers (affecting Skulk CR 702.118 blocking legality
    and combat damage)
  - Negative life totals (with `cantLoseGame`) compared as signed integers
  - No intervening-if clause (CR 603.4): changing life totals while the trigger is on the stack
    (dropping the attacked player below most life or raising the attacker's controller above them)
    still resolves and places the `+1/+1` counter; raising the attacked player's life after
    attackers are declared does NOT retroactively trigger Dethrone
  - Non-trigger guards: attacking a planeswalker controlled by the player with the most life
    (CR 508.3a / 702.105a), entering tapped and attacking via Myriad (CR 508.4 / 702.116) or
    Sneak (CR 508.4 / 702.190), blocking, idle creatures, and non-battlefield zones (CR 113.6)
  - Non-targeting (CR 115.10a): works through Shroud (CR 702.18a) and Protection (CR 702.16b)
  - Simultaneous attack triggers with Mentor (CR 603.3b / 608.2b / 702.134): stacking Dethrone
    above Mentor fizzles Mentor when Dethrone raises power to match the Mentor; stacking Mentor
    above Dethrone resolves both for two `+1/+1` counters
  - Crewed Vehicle (CR 702.122) retaining its `+1/+1` counter after cleanup (CR 514.2), and
    multiple combat phases in one turn
- Counter rules & mid-stack edge cases:
  - Counter prevention (`cantHaveCountersPutOn`, CR 101.2), CR 616.1 counter replacements
    (*Doubling Season*, *Hardened Scales*, non-commuting interactive ordering `4` vs. `3`),
    CR 122.6 `+1/+1`-counter trigger reaction, and CR 704.5q `+1/+1` / `-1 / -1` counter
    annihilation SBA
  - Mid-stack source changes: CR 113.7a ability loss, CR 506.4 removal from combat, CR 700.7 /
    122.1 becoming noncreature, and mid-stack controller change all still place the `+1/+1`
    counter; destroy, bounce, blink (CR 400.7), and phasing out (CR 702.26b) prevent placement
- CR 702.105b cumulative multiple instances: printed duplicate `Dethrone, dethrone`, dual lords +
  printed + Equipment (4 independent triggers), *Stifle* countering one trigger while the other
  resolves, and double-cast temporary grant with CR 514.2 cleanup expiry
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707.2), Layer 3 text-change immunity (CR 612.2),
  Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem, tokens, `Max speed —` incl.
  CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup CR 702.165), Layer 6 removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7b timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 dependencies, and `"with"`/`"without dethrone"` predicates
  (battlefield & graveyard)
- Face-down Morph masking (CR 708.2 / 708.2a / 708.8): hidden face down, turning face up before
  vs. after Declare Attackers, and Layer 6 grant while face down
- CR 603.2d trigger doubling (permanent & attack-trigger doublers double Dethrone; ETB-only and
  combat-damage-only doublers do not)
- Multiplayer 3-player FFA (distinguishing `mostLife` across all living players from
  `mostLifeAmongOpponents`, tied opponents attacked simultaneously, and CR 800.4a / 104.3a /
  704.5c departed highest-life player exclusion), Two-Headed Giant shared team life totals and
  announced defending-player combat (CR 805.10b via CR 810.7, CR 810.9a), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Dethrone
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def dtMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def dtEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def dtRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def dtCounters (g : Game) (id : ObjectId) (k : CounterKind := .plusOnePlusOne) : Nat :=
  (g.object! id).status.counterCount k

private def dtIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def dtIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Declare `attackerIds` attacking `defender` (or `pwId?`) and stop immediately in
`Step.declareAttackers` after triggers have been placed on the stack (without resolving them). -/
private def dtDeclareAttackersToStack (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none)
    (each? : Option (Array (Option PlayerId)) := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId?, each? with
    | some pwId, _ => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none, some eachDefs => .declareAttackers attackerIds (each := eachDefs)
    | none, none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  let rec drainStacking (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      match st.pending with
      | .chooseTriggerToStack _ => drainStacking (applyIdle st) n
      | _ => st
  drainStacking g2 20

/-- Advance through Declare Attackers resolution into Declare Blockers (waiting for blocks). -/
private def dtAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let gStack := dtDeclareAttackersToStack g attackerIds defender pwId?
  skipToPending (Idle.settle gStack 30) .declareBlockers 40

/-- Pass priority until the stack empties or an interactive `Pending` prompt appears. -/
private def dtResolveToPrompt (g : Game) : Game :=
  let rec go (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.stack.isEmpty then st
      else
        match st.pending with
        | .none => go (mustApply st st.priority .pass) n
        | _ => st
  go g 30

/-- Advance to the next `Step.precombatMain` of `p`. -/
private def dtNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (st : Game) (left : Bool) : Nat → Game
    | 0 => st
    | n + 1 =>
      if left && st.step == .precombatMain && st.activePlayer == p &&
          st.stack.isEmpty && st.pending == .none then st
      else
        let left' := left || st.step != .precombatMain || st.activePlayer != p
        go (applyIdle st) left' n
  go g false 240

/-! ### 1. Parser, Structural AST, Explicit Equivalence & Canonical `ToOracle` Round-Trips -/

private def dtRaider : CardDef :=
  fromOracle [
    "Throne Raider Test", "{1}{B}", "Creature — Human Rogue", "2/2",
    "Dethrone (Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature.)"
  ]

private def dtScourge : CardDef :=
  fromOracle [
    "Throne Dragon Test", "{4}{R}{R}", "Creature — Dragon", "5/5",
    "Flying, dethrone"
  ]

private def dtSwiftAssassin : CardDef :=
  fromOracle [
    "Swift Usurper Test", "{2}{B}{R}", "Creature — Human Assassin", "2/2",
    "Flying, haste, dethrone"
  ]

private def dtSkulkDethrone : CardDef :=
  fromOracle [
    "Sneaky Usurper Test", "{1}{U}{B}", "Creature — Human Rogue", "2/2",
    "Skulk, dethrone"
  ]

private def dtDoubleDethrone : CardDef :=
  fromOracle [
    "Twin Usurper Test", "{2}{B}", "Creature — Human Assassin", "2/2",
    "Dethrone, dethrone"
  ]

private def dtExplicitDethrone : CardDef :=
  fromOracle [
    "Explicit Usurper Test", "{1}{B}", "Creature — Human Rogue", "2/2",
    "Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on this creature."
  ]

private def dtShroudDethrone : CardDef :=
  fromOracle [
    "Veiled Usurper Test", "{2}{U}{B}", "Creature — Human Assassin", "2/2",
    "Shroud, dethrone"
  ]

private def dtProtBlackDethrone : CardDef :=
  fromOracle [
    "Blackward Usurper Test", "{2}{W}{B}", "Creature — Human Knight", "2/2",
    "Protection from black",
    "Dethrone"
  ]

private def dtMyriadDethrone : CardDef :=
  fromOracle [
    "Legion Usurper Test", "{3}{B}", "Creature — Human Soldier", "2/2",
    "Myriad, dethrone"
  ]

private def dtSneakDethrone : CardDef :=
  fromOracle [
    "Shadow Usurper Test", "{3}{B}", "Creature — Human Ninja", "2/2",
    "Sneak {1}{B}",
    "Dethrone"
  ]

private def dtMentorCreature : CardDef :=
  fromOracle [
    "Drillmaster Dethrone Test", "{2}{R}", "Creature — Human Soldier", "3/3",
    "Mentor"
  ]

private def dtVehicleDethrone : CardDef :=
  fromOracle [
    "Regicide Chariot Test", "{3}", "Artifact — Vehicle", "3/3",
    "Dethrone",
    "Crew 1"
  ]

private def dtMorphDethrone : CardDef :=
  fromOracle [
    "Masked Usurper Test", "{2}{B}", "Creature — Human Rogue", "2/2",
    "Dethrone",
    "Morph {1}"
  ]

private def dtVanilla22 : CardDef :=
  fromOracle ["Vanilla Bear Dethrone Test", "{1}{G}", "Creature — Bear", "2/2"]

private def dtVanilla33 : CardDef :=
  fromOracle ["Vanilla Centaur Dethrone Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def dtVanillaVampire : CardDef :=
  fromOracle ["Vampire Squire Dethrone Test", "{1}{B}", "Creature — Vampire", "2/2"]

private def dtMarchesaLord : CardDef :=
  fromOracle [
    "Rose Throne Test", "{2}{U}{B}{R}", "Enchantment",
    "Creatures you control have dethrone."
  ]

private def dtTribalLord : CardDef :=
  fromOracle [
    "Vampire Court Test", "{2}{B}", "Enchantment",
    "Vampire creatures you control have dethrone."
  ]

private def dtEquipment : CardDef :=
  fromOracle [
    "Regicide Blade Test", "{2}", "Artifact — Equipment",
    "Equipped creature has dethrone.",
    "Equip {1}"
  ]

private def dtAura : CardDef :=
  fromOracle [
    "Crown Ambition Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has dethrone."
  ]

private def dtTempGrant : CardDef :=
  fromOracle [
    "Usurper's Surge Test", "{B}", "Instant",
    "Target creature gains dethrone until end of turn."
  ]

private def dtMassGrant : CardDef :=
  fromOracle [
    "Palace Coup Test", "{1}{B}", "Instant",
    "Creatures you control gain dethrone until end of turn."
  ]

private def dtTokenMaker : CardDef :=
  fromOracle [
    "Summon Assassin Test", "{1}{B}", "Sorcery",
    "Create a 1/1 black Assassin creature token with dethrone."
  ]

private def dtMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Usurper Test", "{2}{B}", "Creature — Human Pilot", "2/2",
    "Max speed — Dethrone"
  ]

private def dtSolvedCase : CardDef :=
  fromOracle [
    "Case of the Usurped Crown Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have dethrone."
  ]

private def dtInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Usurper Test", "{2}{B}", "Artifact Creature — Construct", "2/2",
    "{1}: Harness Harnessed Usurper Test.",
    "∞ — Dethrone"
  ]

private def dtBackupCard : CardDef :=
  fromOracle [
    "Court Instructor Test", "{3}{B}", "Creature — Human Advisor", "2/2",
    "Backup 1",
    "Dethrone"
  ]

private def dtPredicateBuff : CardDef :=
  fromOracle [
    "Usurper's Hall Test", "{2}{B}", "Enchantment",
    "Creatures with dethrone get +1/+1."
  ]

private def dtPredicateDepFlying : CardDef :=
  fromOracle [
    "Winged Coup Test", "{2}{U}", "Enchantment",
    "Creatures with dethrone have flying."
  ]

private def dtWithoutCantBlock : CardDef :=
  fromOracle [
    "Throne Gate Test", "{2}{B}", "Enchantment",
    "Creatures without dethrone can't block."
  ]

private def dtLoseDethrone : CardDef :=
  fromOracle [
    "Pacify Ambition Test", "{W}", "Instant",
    "Target creature loses dethrone until end of turn."
  ]

private def dtCantHaveDethrone : CardDef :=
  fromOracle [
    "Royal Edict Test", "{2}{W}", "Enchantment",
    "Creatures your opponents control can't have dethrone."
  ]

private def dtClone : CardDef :=
  fromOracle [
    "Usurper Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Usurper Clone Test enter as a copy of any creature on the battlefield."
  ]

private def dtBolt : CardDef :=
  fromOracle [
    "Bolt Dethrone Test", "{R}", "Instant",
    "Bolt Dethrone Test deals 3 damage to any target."
  ]

private def dtHeal : CardDef :=
  fromOracle [
    "Salve Dethrone Test", "{W}", "Instant",
    "Target player gains 5 life."
  ]

private def dtStifle : CardDef :=
  fromOracle [
    "Stifle Dethrone Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def dtMurder : CardDef :=
  fromOracle [
    "Murder Dethrone Test", "{1}{B}", "Instant",
    "Destroy target creature."
  ]

private def dtBounce : CardDef :=
  fromOracle [
    "Unsummon Dethrone Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def dtBlink : CardDef :=
  fromOracle [
    "Blink Dethrone Test", "{W}", "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

private def dtPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Dethrone Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def dtSteal : CardDef :=
  fromOracle [
    "Steal Dethrone Test", "{2}{U}", "Instant",
    "Gain control of target creature until end of turn."
  ]

private def dtRemoveFromCombat : CardDef :=
  fromOracle [
    "Recon Dethrone Test", "{W}", "Instant",
    "Remove target attacking creature from combat."
  ]

private def dtExtraCombat : CardDef :=
  fromOracle [
    "Relentless Throne Test", "{3}{R}", "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def dtTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Dethrone", "{2}{W}", "Legendary Planeswalker — Tamiyo", "4",
    "+1: You gain 1 life."
  ]

private def dtPlatinumAngel : CardDef :=
  fromOracle [
    "Platinum Angel Dethrone Test", "{7}", "Artifact Creature — Angel", "4/4",
    "Flying",
    "You can't lose the game and your opponents can't win the game."
  ]

private def dtHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Dethrone Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def dtDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Dethrone Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def dtNoCountersAura : CardDef :=
  fromOracle [
    "Solemn Seal Dethrone Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped and can't have counters put on it."
  ]

private def dtCounterWatcher : CardDef :=
  fromOracle [
    "Counter Scribe Dethrone Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

private def dtPermanentDoubler : CardDef :=
  fromOracle [
    "Rogue Echo Dethrone Test", "{3}{B}", "Enchantment",
    "If a triggered ability of a Rogue you control triggers, that ability triggers an additional time."
  ]

private def dtAttackDoubler : CardDef :=
  fromOracle [
    "Isshin Echo Dethrone Test", "{2}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def dtEtbDoubler : CardDef :=
  fromOracle [
    "Panharmonicon Dethrone Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def dtCombatDamageDoubler : CardDef := {
  name := "Combat Damage Echo Dethrone Test"
  types := #[.enchantment]
  staticAbilities := #[
    .ruleModifying none (.trigger (.extraTrigger
      { zones := .battlefield, pred := .controlledBy .you } 1
      (some (.dealtDamage true false))))]
}

-- 1a. Structural AST, `MechanicKeyword.dethrone`, `PlayerPred.mostLife`, expansion, TextChange,
-- negative parse guards, and `renderFullOracle` structural `BEq CardDef` round-trips
#guard
  let kw := Keyword.dethrone
  let tag := KeywordTag.simple (.mechanic .dethrone)
  let exp := KeywordAbility.expand kw
  let tc : Array TextChange := #[.replaceCreatureType .rogue .goblin, .replaceColorWord .black .green]
  -- Keyword & tag metadata
  MechanicKeyword.dethrone.oracleName == "dethrone" &&
  MechanicKeyword.ofName? "dethrone" == some .dethrone &&
  SimpleKeyword.ofName? "Dethrone" == some (.mechanic .dethrone) &&
  KeywordAbility.ofSimpleName? "dethrone" == some kw &&
  KeywordTag.ofOracle? "dethrone" == some tag &&
  kw.isCumulative &&
  KeywordAbility.hasDethrone #[kw] &&
  !KeywordAbility.hasDethrone #[Keyword.flying] &&
  kw.matchesTag tag &&
  !kw.matchesTag (.simple .flying) &&
  kw.displayOrder < (KeywordAbility.ward {}).displayOrder &&
  HasTextChange.applyTextChanges tc kw == kw &&
  -- Exact CR 702.105a expansion
  exp.triggeredAbilities.size == 1 &&
  exp.staticAbilities.isEmpty &&
  exp.activatedAbilities.isEmpty &&
  exp.specialActions.isEmpty &&
  exp.additionalCosts.isEmpty &&
  exp.alternativeCosts.isEmpty &&
  exp.spellInstructions.isEmpty &&
  exp.triggeredAbilities[0]!.word == .whenever &&
  exp.triggeredAbilities[0]!.pattern ==
    .attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife }) &&
  exp.triggeredAbilities[0]!.interveningIf?.isNone &&
  exp.triggeredAbilities[0]!.activeZones == #[.battlefield] &&
  exp.triggeredAbilities[0]!.effect.targets.slots.isEmpty &&
  exp.triggeredAbilities[0]!.effect.body ==
    .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this) &&
  -- Explicit CR 702.105a trigger parses to the exact same `TriggeredAbility` as `Keyword.dethrone`!
  dtExplicitDethrone.triggeredAbilities == exp.triggeredAbilities &&
  -- Printed keyword arrays
  dtRaider.keywords == #[Keyword.dethrone] &&
  dtScourge.keywords == #[Keyword.flying, Keyword.dethrone] &&
  dtSwiftAssassin.keywords == #[Keyword.flying, Keyword.haste, Keyword.dethrone] &&
  dtDoubleDethrone.keywords == #[Keyword.dethrone, Keyword.dethrone] &&
  -- Negative parse guards: Dethrone is parameter-free (CR 702.105a)
  dtIsErr (parseOracleCard "Bad Dethrone 1\n{1}{B}\nCreature — Rogue\n2/2\nDethrone 1") &&
  dtIsErr (parseOracleCard "Bad Dethrone 2\n{1}{B}\nCreature — Rogue\n2/2\nDethrone 2") &&
  dtIsErr (parseOracleCard "Bad Dethrone Cost\n{1}{B}\nCreature — Rogue\n2/2\nDethrone {1}") &&
  dtIsErr (parseOracleCard "Bad Dethrone Dash\n{1}{B}\nCreature — Rogue\n2/2\nDethrone—{B}") &&
  -- Full-card `renderFullOracle` -> `parseOracleCard` structural `BEq CardDef` round-trips
  #[dtRaider, dtScourge, dtSwiftAssassin, dtSkulkDethrone, dtDoubleDethrone, dtExplicitDethrone,
    dtShroudDethrone, dtProtBlackDethrone, dtMyriadDethrone, dtSneakDethrone, dtVehicleDethrone,
    dtMorphDethrone, dtMarchesaLord, dtTribalLord, dtEquipment, dtAura, dtTempGrant, dtMassGrant,
    dtTokenMaker, dtMaxSpeedCard, dtSolvedCase, dtInfinityCard, dtBackupCard, dtPredicateBuff,
    dtPredicateDepFlying, dtWithoutCantBlock, dtLoseDethrone, dtCantHaveDethrone].all dtRoundtripOk

/-! ### 2. Core CR 702.105a Attack Trigger Semantics & Life-Total Comparisons -/

-- 2a. Strict most life, tied for most life, strictly less life, signed negative life totals,
-- priority window on stack before placement, and pre-blocker P/T update
#guard
  -- (i) Defending player strictly has the most life (P0=15 vs P1=20) -> triggers in Declare Attackers,
  -- stays 2/2 while trigger is on stack, becomes 3/3 before Declare Blockers, deals 3 unblocked combat damage!
  let gStrict0 := (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let rStrict := (namedPermanent gStrict0 "Throne Raider Test").id
  let gStrictStack := dtDeclareAttackersToStack gStrict0 #[rStrict]
  let gStrictRes := Idle.settle gStrictStack 20
  let gStrictBlk := skipToPending gStrictRes .declareBlockers 40
  let gStrictPost := skipTo (mustApply gStrictBlk ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let strictOk :=
    gStrictStack.step == .declareAttackers &&
    gStrictStack.stack.size == 1 &&
    dtCounters gStrictStack rStrict == 0 &&
    gStrictStack.power (gStrictStack.object! rStrict) == 2 &&
    dtCounters gStrictRes rStrict == 1 &&
    gStrictRes.power (gStrictRes.object! rStrict) == 3 &&
    gStrictRes.toughness (gStrictRes.object! rStrict) == 3 &&
    gStrictBlk.power (gStrictBlk.object! rStrict) == 3 &&
    (gStrictPost.player ⟨1⟩).life == 17
  -- (ii) Tied for most life (P0=20 vs P1=20) -> triggers -> becomes 3/3!
  let gTie0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rTie := (namedPermanent gTie0 "Throne Raider Test").id
  let gTieStack := dtDeclareAttackersToStack gTie0 #[rTie]
  let gTieRes := Idle.settle gTieStack 20
  let tieOk :=
    gTieStack.stack.size == 1 &&
    dtCounters gTieRes rTie == 1 &&
    gTieRes.power (gTieRes.object! rTie) == 3
  -- (iii) Defending player has strictly less life (P0=21 vs P1=20) -> does NOT trigger!
  let gLess0 := (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 21
  let rLess := (namedPermanent gLess0 "Throne Raider Test").id
  let gLessStack := dtDeclareAttackersToStack gLess0 #[rLess]
  let lessOk :=
    gLessStack.stack.isEmpty &&
    dtCounters gLessStack rLess == 0 &&
    gLessStack.power (gLessStack.object! rLess) == 2
  -- (iv) Signed negative life totals with Platinum Angel (`cantLoseGame`):
  -- (-5 vs -2) triggers; (-3 vs -3) triggers; (-2 vs -5) does NOT trigger!
  let gNegBase := addPermanent (addPermanent (addPermanent dtMain dtPlatinumAngel ⟨0⟩ ⟨0⟩) dtPlatinumAngel ⟨1⟩ ⟨1⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rNeg := (namedPermanent gNegBase "Throne Raider Test").id
  let gNegWin := (gNegBase.setLifeTotal ⟨0⟩ (-5)).setLifeTotal ⟨1⟩ (-2)
  let gNegTie := (gNegBase.setLifeTotal ⟨0⟩ (-3)).setLifeTotal ⟨1⟩ (-3)
  let gNegLose := (gNegBase.setLifeTotal ⟨0⟩ (-2)).setLifeTotal ⟨1⟩ (-5)
  let negOk :=
    (dtDeclareAttackersToStack gNegWin #[rNeg]).stack.size == 1 &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gNegWin #[rNeg]) 20) rNeg == 1 &&
    (dtDeclareAttackersToStack gNegTie #[rNeg]).stack.size == 1 &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gNegTie #[rNeg]) 20) rNeg == 1 &&
    (dtDeclareAttackersToStack gNegLose #[rNeg]).stack.isEmpty
  -- (v) Explicit CR 702.105a trigger text matches `Dethrone` on tied/strict/less life!
  let gExp0 := addPermanent dtMain dtExplicitDethrone ⟨0⟩ ⟨0⟩
  let rExp := (namedPermanent gExp0 "Explicit Usurper Test").id
  let explicitOk :=
    dtCounters (Idle.settle (dtDeclareAttackersToStack gExp0 #[rExp]) 20) rExp == 1 &&
    (dtDeclareAttackersToStack (gExp0.setLifeTotal ⟨0⟩ 25) #[rExp]).stack.isEmpty
  strictOk && tieOk && lessOk && negOk && explicitOk

-- 2b. No intervening-if clause (CR 603.4 / 702.105a): life-total changes on the stack do NOT
-- stop resolution, and post-declaration life gain does NOT retroactively trigger Dethrone
#guard
  -- (i) Tied 20/20 -> Dethrone triggers -> P0 Bolts P1 down to 17 (< 20) in response -> Dethrone STILL resolves!
  let gBolt0 := addToHand (dtEveryColor (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtBolt ⟨0⟩
  let rBolt := (namedPermanent gBolt0 "Throne Raider Test").id
  let boltId := (handCardNamed gBolt0 ⟨0⟩ "Bolt Dethrone Test").id
  let gBoltStack := dtEveryColor (dtDeclareAttackersToStack gBolt0 #[rBolt]) ⟨0⟩ 4
  let gBoltAfter := Idle.settle (mustApply (mustApply (mustApply gBoltStack ⟨0⟩ (.cast boltId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let boltWhileOnStackOk :=
    (gBoltAfter.player ⟨1⟩).life == 17 &&
    dtCounters gBoltAfter rBolt == 1
  -- (ii) Tied 20/20 -> Dethrone triggers -> P0 heals self to 25 (> 20) in response -> Dethrone STILL resolves!
  let gHeal0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtHeal ⟨0⟩
  let rHeal := (namedPermanent gHeal0 "Throne Raider Test").id
  let healId := (handCardNamed gHeal0 ⟨0⟩ "Salve Dethrone Test").id
  let gHealStack := dtEveryColor (dtDeclareAttackersToStack gHeal0 #[rHeal]) ⟨0⟩ 4
  let gHealAfter := Idle.settle (mustApply (mustApply (mustApply gHealStack ⟨0⟩ (.cast healId)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 30
  let healWhileOnStackOk :=
    (gHealAfter.player ⟨0⟩).life == 25 &&
    dtCounters gHealAfter rHeal == 1
  -- (iii) P0=23 vs P1=20 -> does NOT trigger -> P0 heals P1 to 25 in Declare Attackers priority ->
  -- does NOT retroactively trigger Dethrone!
  let gRetro0 := (addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtHeal ⟨0⟩).setLifeTotal ⟨0⟩ 23
  let rRetro := (namedPermanent gRetro0 "Throne Raider Test").id
  let retroHeal := (handCardNamed gRetro0 ⟨0⟩ "Salve Dethrone Test").id
  let gRetroDecl := dtEveryColor (dtDeclareAttackersToStack gRetro0 #[rRetro]) ⟨0⟩ 4
  let gRetroAfter := Idle.settle (mustApply (mustApply (mustApply gRetroDecl ⟨0⟩ (.cast retroHeal)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let noRetroOk :=
    gRetroDecl.stack.isEmpty &&
    (gRetroAfter.player ⟨1⟩).life == 25 &&
    dtCounters gRetroAfter rRetro == 0
  boltWhileOnStackOk && healWhileOnStackOk && noRetroOk

-- 2c. Non-trigger guards: planeswalker attack (CR 508.3a / 702.105a), entering attacking via
-- Myriad (CR 508.4 / 702.116) & Sneak (CR 508.4 / 702.190), blocking, idle, and non-battlefield zones (CR 113.6)
#guard
  -- (i) Attacking a planeswalker controlled by the player with the most life (P0=15 vs P1=20) -> NO trigger!
  -- Also test declaring TWO Dethrone creatures simultaneously: one at P1 (triggers) and one at P1's
  -- planeswalker (does NOT trigger)!
  let gPw0 := (addPermanent (FraRulingTests.enterPermanent dtMain dtTestPlaneswalker ⟨1⟩) dtRaider ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let rPw := (namedPermanent gPw0 "Throne Raider Test").id
  let pwId := (namedPermanent gPw0 "Test Walker Dethrone").id
  let gPwStack := dtDeclareAttackersToStack gPw0 #[rPw] (pwId? := some pwId)
  let gPwSplit0 := addPermanent gPw0 dtScourge ⟨0⟩ ⟨0⟩
  let scPw := (namedPermanent gPwSplit0 "Throne Dragon Test").id
  let gPwSplitAtk := mustApply (skipToPending gPwSplit0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[rPw, scPw] (defender := some ⟨1⟩) (planeswalkers := #[none, some pwId]))
  let gPwSplitRes := Idle.settle gPwSplitAtk 20
  let pwNoTrigOk :=
    gPwStack.stack.isEmpty && dtCounters gPwStack rPw == 0 &&
    dtCounters gPwSplitRes rPw == 1 && dtCounters gPwSplitRes scPw == 0
  -- (ii) Myriad in 3-player FFA: P0=15, P1=20, P2=20. Original `Legion Usurper Test` declared
  -- attacking P1 triggers BOTH Dethrone and Myriad, while the Myriad token entering tapped and
  -- attacking P2 (who also has the most life, 20!) NEVER triggers Dethrone (CR 508.4)!
  let gMyr0 := skipTo miniThreePlayer .precombatMain 40
  let apM := gMyr0.activePlayer
  let oppsM := gMyr0.livingOpponents apM
  let oppM1 := oppsM[0]!.id
  let oppM2 := oppsM[1]!.id
  let gMyr1 := (addPermanent gMyr0 dtMyriadDethrone apM apM).setLifeTotal apM 15
  let myrOrig := (namedPermanent gMyr1 "Legion Usurper Test").id
  let gMyrAtk := dtDeclareAttackersToStack gMyr1 #[myrOrig] (defender := oppM1)
  let gMyrBlk := skipToPending (Idle.settle gMyrAtk 40) .declareBlockers 40
  let myrToks := gMyrBlk.battlefield.filter (fun o => o.printed.isToken && gMyrBlk.name o == "Legion Usurper Test")
  let myriadOk :=
    dtCounters gMyrBlk myrOrig == 1 &&
    myrToks.size == 1 &&
    myrToks.all (fun t => t.status.attacking && t.status.attackingTarget == some (.player oppM2) &&
      dtCounters gMyrBlk t.id == 0)
  -- (iii) Sneak (CR 702.190 / 508.4): returning an unblocked attacker in Declare Blockers to put
  -- `Shadow Usurper Test` onto the battlefield tapped and attacking P1 (20 vs 15) -> NO Dethrone trigger!
  let gSnk0 := (addToHand (dtEveryColor (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtSneakDethrone ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let snkBear := (namedPermanent gSnk0 "Vanilla Bear Dethrone Test").id
  let snkCard := (handCardNamed gSnk0 ⟨0⟩ "Shadow Usurper Test").id
  let gSnkUnb := dtEveryColor (mustApply (dtAttackIntoBlockers gSnk0 #[snkBear]) ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 4
  let gSnkRes := Idle.settle (mustApply (mustApply gSnkUnb ⟨0⟩ (.castWithSneak snkCard snkBear)) ⟨0⟩ .pay) 30
  let snkObj? := gSnkRes.battlefield.find? (fun o => gSnkRes.name o == "Shadow Usurper Test")
  let sneakOk :=
    snkObj?.any (fun o => dtCounters gSnkRes o.id == 0)
  -- (iv) Blocking with a Dethrone creature & idle Dethrone creature -> NO trigger!
  let gBlk0 := addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtRaider ⟨1⟩ ⟨1⟩
  let blkAtk := (namedPermanent gBlk0 "Vanilla Bear Dethrone Test").id
  let blkDef := (namedPermanent gBlk0 "Throne Raider Test").id
  let gBlkAfter := Idle.settle (mustApply (dtAttackIntoBlockers gBlk0 #[blkAtk]) ⟨1⟩ (.declareBlockers #[(blkDef, blkAtk)])) 20
  let blockingNoTrigOk := dtCounters gBlkAfter blkDef == 0
  let gIdle0 := addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let idleAtk := (namedPermanent gIdle0 "Vanilla Bear Dethrone Test").id
  let idleDeth := (namedPermanent gIdle0 "Throne Raider Test").id
  let gIdleStack := dtDeclareAttackersToStack gIdle0 #[idleAtk]
  let idleNoTrigOk := gIdleStack.stack.isEmpty && dtCounters gIdleStack idleDeth == 0
  -- (v) Non-battlefield zones (hand, graveyard, exile): attacking with a Vanilla Bear never triggers
  -- off-battlefield Dethrone cards (CR 113.6)
  let gZone0 := insertObject (insertObject (addToHand (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩)
    dtRaider ⟨0⟩ (.graveyard ⟨0⟩)) dtRaider ⟨0⟩ .exile
  let zAtk := (namedPermanent gZone0 "Vanilla Bear Dethrone Test").id
  let nonBfNoTrigOk := (dtDeclareAttackersToStack gZone0 #[zAtk]).stack.isEmpty
  pwNoTrigOk && myriadOk && sneakOk && blockingNoTrigOk && idleNoTrigOk && nonBfNoTrigOk

-- 2d. Combat timing & interactions: Skulk (CR 702.118), Mentor + Dethrone simultaneous trigger
-- ordering (CR 603.3b / 608.2b / 702.134), non-targeting through Shroud & Protection (CR 115.10a),
-- crewed Vehicle (CR 702.122), and extra combat phases
#guard
  -- (i) Skulk (CR 702.118): 2/2 `Skulk, dethrone` attacks P1 (20 vs 20) -> Dethrone resolves in
  -- Declare Attackers raising power from 2 to 3 -> 3/3 blocker CAN block it!
  -- Contrast: when P0=25 > P1=20, Dethrone does NOT trigger -> stays 2/2 -> 3/3 CANNOT block it!
  let gSk0 := addPermanent (addPermanent dtMain dtSkulkDethrone ⟨0⟩ ⟨0⟩) dtVanilla33 ⟨1⟩ ⟨1⟩
  let skAtk := (namedPermanent gSk0 "Sneaky Usurper Test").id
  let skBlk := (namedPermanent gSk0 "Vanilla Centaur Dethrone Test").id
  let gSkTriggered := dtAttackIntoBlockers gSk0 #[skAtk]
  let gSkNotTrig := dtAttackIntoBlockers (gSk0.setLifeTotal ⟨0⟩ 25) #[skAtk]
  let skulkOk :=
    gSkTriggered.power (gSkTriggered.object! skAtk) == 3 &&
    gSkTriggered.canBlock (gSkTriggered.object! skBlk) (gSkTriggered.object! skAtk) &&
    dtIsOk (gSkTriggered.declareBlockers ⟨1⟩ #[(skBlk, skAtk)]) &&
    gSkNotTrig.power (gSkNotTrig.object! skAtk) == 2 &&
    !gSkNotTrig.canBlock (gSkNotTrig.object! skBlk) (gSkNotTrig.object! skAtk) &&
    dtIsErr (gSkNotTrig.declareBlockers ⟨1⟩ #[(skBlk, skAtk)])
  -- (ii) Mentor + Dethrone simultaneous attack triggers (CR 603.3b / 608.2b / 702.134):
  -- 3/3 Mentor + 2/2 Dethrone both attack P1 (tied 20/20). Both trigger!
  let gMn0 := addPermanent (addPermanent dtMain dtMentorCreature ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let mnId := (namedPermanent gMn0 "Drillmaster Dethrone Test").id
  let dtId := (namedPermanent gMn0 "Throne Raider Test").id
  let gMnDecl := mustApply (skipToPending gMn0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[mnId, dtId] (defender := some ⟨1⟩))
  -- Inspect trigger queue: pick which trigger goes on the stack first (bottom of stack).
  let (dethIdx, mentIdx) : Nat × Nat :=
    match gMnDecl.waitingTriggers.toList.zipIdx.find? (fun (t, _) => t.source.id == dtId),
          gMnDecl.waitingTriggers.toList.zipIdx.find? (fun (t, _) => t.source.id == mnId) with
    | some (_, di), some (_, mi) => (di, mi)
    | _, _ => (0, 1)
  -- Order A: Mentor on bottom (put first), Dethrone on top (resolves FIRST -> 3/3 -> Mentor fizzles -> 1 counter!)
  let gOrdA1 := mustApply gMnDecl ⟨0⟩ (.stackTriggers #[mentIdx, dethIdx])
  let gOrdA2 :=
    match gOrdA1.pending with
    | .chooseTargets p => mustApply gOrdA1 p (.target (.permanent dtId))
    | _ => gOrdA1
  let gOrdARes := Idle.settle gOrdA2 30
  -- Order B: Dethrone on bottom (put first), Mentor on top (resolves FIRST -> 3/3 -> Dethrone resolves -> 2 counters = 4/4!)
  let gOrdB1 := mustApply gMnDecl ⟨0⟩ (.stackTriggers #[dethIdx, mentIdx])
  let gOrdB2 :=
    match gOrdB1.pending with
    | .chooseTargets p => mustApply gOrdB1 p (.target (.permanent dtId))
    | _ => gOrdB1
  let gOrdBRes := Idle.settle gOrdB2 30
  let mentorOrderOk :=
    gMnDecl.waitingTriggers.size == 2 &&
    dtCounters gOrdARes dtId == 1 && gOrdARes.power (gOrdARes.object! dtId) == 3 &&
    dtCounters gOrdBRes dtId == 2 && gOrdBRes.power (gOrdBRes.object! dtId) == 4
  -- (iii) Non-targeting (CR 115.10a): works through Shroud (CR 702.18a) AND Protection from black (CR 702.16b)!
  let gSh0 := addPermanent dtMain dtShroudDethrone ⟨0⟩ ⟨0⟩
  let shId := (namedPermanent gSh0 "Veiled Usurper Test").id
  let gShRes := Idle.settle (dtDeclareAttackersToStack gSh0 #[shId]) 20
  let gPr0 := addPermanent dtMain dtProtBlackDethrone ⟨0⟩ ⟨0⟩
  let prId := (namedPermanent gPr0 "Blackward Usurper Test").id
  let gPrRes := Idle.settle (dtDeclareAttackersToStack gPr0 #[prId]) 20
  let nonTargetOk := dtCounters gShRes shId == 1 && dtCounters gPrRes prId == 1
  -- (iv) Crewed Vehicle with Dethrone triggers and retains its `+1/+1` counter past cleanup (CR 514.2)!
  let gVh0 := addPermanent (addPermanent dtMain dtVehicleDethrone ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let vhId := (namedPermanent gVh0 "Regicide Chariot Test").id
  let crewId := (namedPermanent gVh0 "Vanilla Bear Dethrone Test").id
  let gVhCrew1 := Idle.settle (mustApply (mustApply gVh0 ⟨0⟩ (.activate vhId 0)) ⟨0⟩ (.choosePermanents #[crewId])) 20
  let gVhRes := Idle.settle (dtDeclareAttackersToStack gVhCrew1 #[vhId]) 20
  let gVhNext := dtNextMainOf gVhRes ⟨1⟩
  let vehicleOk :=
    dtCounters gVhRes vhId == 1 &&
    gVhRes.power (gVhRes.object! vhId) == 4 &&
    !gVhNext.isCreature (gVhNext.object! vhId) &&
    dtCounters gVhNext vhId == 1
  -- (v) Extra combat phases: P0=15 vs P1=20 -> 2/2 Dethrone attacks in Combat 1 -> becomes 3/3,
  -- deals 3 damage (P1=17 still > P0=15!) -> Extra Combat -> attacks in Combat 2 -> becomes 4/4!
  -- Contrast when P0=20 vs P1=20: Combat 1 deals 3 (P1=17 < P0=20) -> Combat 2 does NOT trigger!
  let gEc0 := (addToHand (dtEveryColor (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) dtExtraCombat ⟨0⟩).setLifeTotal ⟨0⟩ 15
  let ecId := (namedPermanent gEc0 "Throne Raider Test").id
  let ecSpell := (handCardNamed gEc0 ⟨0⟩ "Relentless Throne Test").id
  let gEcC1 := skipTo (mustApply (dtAttackIntoBlockers gEc0 #[ecId]) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let gEcExtra := Idle.settle (mustApply (mustApply (dtEveryColor gEcC1 ⟨0⟩ 6) ⟨0⟩ (.cast ecSpell)) ⟨0⟩ .pay) 30
  let gEcC2 := Idle.settle (dtDeclareAttackersToStack gEcExtra #[ecId]) 30
  let gEcTie0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtExtraCombat ⟨0⟩
  let ecTieId := (namedPermanent gEcTie0 "Throne Raider Test").id
  let ecTieSpell := (handCardNamed gEcTie0 ⟨0⟩ "Relentless Throne Test").id
  let gEcTieC1 := skipTo (mustApply (dtAttackIntoBlockers gEcTie0 #[ecTieId]) ⟨1⟩ (.declareBlockers #[])) .postcombatMain 40
  let gEcTieExtra := Idle.settle (mustApply (mustApply (dtEveryColor gEcTieC1 ⟨0⟩ 6) ⟨0⟩ (.cast ecTieSpell)) ⟨0⟩ .pay) 30
  let gEcTieC2Stack := dtDeclareAttackersToStack gEcTieExtra #[ecTieId]
  let extraCombatOk :=
    (gEcC1.player ⟨1⟩).life == 17 &&
    dtCounters gEcC1 ecId == 1 &&
    dtCounters gEcC2 ecId == 2 &&
    (gEcTieC1.player ⟨1⟩).life == 17 &&
    gEcTieC2Stack.stack.isEmpty &&
    dtCounters gEcTieC2Stack ecTieId == 1
  skulkOk && mentorOrderOk && nonTargetOk && vehicleOk && extraCombatOk

/-! ### 3. Counter Rules & Mid-Stack Edge Cases -/

-- 3a. `cantHaveCountersPutOn` (CR 101.2), CR 616.1 counter replacements (*Doubling Season*,
-- *Hardened Scales*, non-commuting interactive choice `4` vs. `3`), CR 122.6 counter trigger,
-- and CR 704.5q `+1/+1` / `-1/-1` counter annihilation
#guard
  -- (i) `cantHaveCountersPutOn` (CR 101.2): trigger fires and resolves, 0 counters placed
  let gNoC0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rNoC := (namedPermanent gNoC0 "Throne Raider Test").id
  let gNoC1 := addAttachedAura gNoC0 dtNoCountersAura (gNoC0.object! rNoC) ⟨1⟩ ⟨1⟩
  let gNoCStack := dtDeclareAttackersToStack gNoC1 #[rNoC]
  let gNoCRes := Idle.settle gNoCStack 20
  let cantPutOk := gNoCStack.stack.size == 1 && dtCounters gNoCRes rNoC == 0
  -- (ii) *Doubling Season* doubles 1 -> 2; *Hardened Scales* adds +1 -> 2
  let gDs0 := addPermanent (addPermanent dtMain dtDoublingSeason ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rDs := (namedPermanent gDs0 "Throne Raider Test").id
  let gDsRes := Idle.settle (dtDeclareAttackersToStack gDs0 #[rDs]) 20
  let gHs0 := addPermanent (addPermanent dtMain dtHardenedScales ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rHs := (namedPermanent gHs0 "Throne Raider Test").id
  let gHsRes := Idle.settle (dtDeclareAttackersToStack gHs0 #[rHs]) 20
  let singleReplOk := dtCounters gDsRes rDs == 2 && dtCounters gHsRes rHs == 2
  -- (iii) Non-commuting CR 616.1 choice: *Hardened Scales* + *Doubling Season* -> 4 vs. 3 counters!
  let gBoth0 := addPermanent (addPermanent (addPermanent dtMain dtHardenedScales ⟨0⟩ ⟨0⟩) dtDoublingSeason ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rBoth := (namedPermanent gBoth0 "Throne Raider Test").id
  let gBothPrompt := dtResolveToPrompt (dtDeclareAttackersToStack gBoth0 #[rBoth])
  let bothOrderOk :=
    match gBothPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter), choices.find? (·.kind == .multiplyCountersPut) with
      | some scId, some dbId =>
        let g4 := Idle.settle (mustApply gBothPrompt p (.chooseReplacement scId)) 20
        let g3 := Idle.settle (mustApply gBothPrompt p (.chooseReplacement dbId)) 20
        dtCounters g4 rBoth == 4 && dtCounters g3 rBoth == 3
      | _, _ => false
    | _ => false
  -- (iv) CR 122.6 counter-placement trigger reacts to Dethrone
  let gCw0 := addPermanent (addPermanent dtMain dtCounterWatcher ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rCw := (namedPermanent gCw0 "Throne Raider Test").id
  let gCwRes := Idle.settle (dtDeclareAttackersToStack gCw0 #[rCw]) 30
  let counterWatcherOk := dtCounters gCwRes rCw == 1 && (gCwRes.player ⟨0⟩).life == 21
  -- (v) CR 704.5q `+1/+1` and `-1/-1` counter annihilation SBA
  let gAnn0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rAnn := (namedPermanent gAnn0 "Throne Raider Test").id
  let gAnn1 := gAnn0.recordPutCounters rAnn .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let gAnnRes := Idle.settle (dtDeclareAttackersToStack gAnn1 #[rAnn]) 20
  let annihilateOk :=
    dtCounters gAnn1 rAnn .minusOneMinusOne == 1 &&
    dtCounters gAnnRes rAnn .plusOnePlusOne == 0 &&
    dtCounters gAnnRes rAnn .minusOneMinusOne == 0 &&
    gAnnRes.power (gAnnRes.object! rAnn) == 2
  cantPutOk && singleReplOk && bothOrderOk && counterWatcherOk && annihilateOk

-- 3b. Mid-stack source changes: CR 113.7a ability loss, CR 506.4 removal from combat,
-- CR 700.7 / 122.1 becoming noncreature, mid-stack controller change, destroy, bounce,
-- blink (CR 400.7), and phasing out (CR 702.26b)
#guard
  -- (i) CR 113.7a ability loss while trigger is on stack -> STILL places `+1/+1` counter!
  let gLa0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rLa := (namedPermanent gLa0 "Throne Raider Test").id
  let gLaStack := (dtDeclareAttackersToStack gLa0 #[rLa]).createEffect
    (.layered (.objects #[rLa]) (.abilities {} .all) .untilEndOfTurn)
  let gLaRes := Idle.settle gLaStack 20
  let loseAllMidOk := dtCounters gLaRes rLa == 1
  -- (ii) CR 506.4 removed from combat while trigger is on stack -> STILL places `+1/+1` counter!
  let gRf0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtRemoveFromCombat ⟨0⟩
  let rRf := (namedPermanent gRf0 "Throne Raider Test").id
  let rfSpell := (handCardNamed gRf0 ⟨0⟩ "Recon Dethrone Test").id
  let gRfStack := dtEveryColor (dtDeclareAttackersToStack gRf0 #[rRf]) ⟨0⟩ 4
  let gRfRes := Idle.settle (mustApply (mustApply (mustApply gRfStack ⟨0⟩ (.cast rfSpell)) ⟨0⟩ (.target (.permanent rRf))) ⟨0⟩ .pay) 30
  let removedFromCombatOk :=
    !(gRfRes.object! rRf).status.attacking &&
    dtCounters gRfRes rRf == 1
  -- (iii) CR 700.7 / 122.1 becoming noncreature while trigger is on stack -> STILL places `+1/+1` counter!
  let gNc0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rNc := (namedPermanent gNc0 "Throne Raider Test").id
  let gNcStack := (dtDeclareAttackersToStack gNc0 #[rNc]).createEffect
    (.layered (.objects #[rNc]) (.types .add #[.artifact] #[] #[] #[.creature] #[] #[] false) .untilEndOfTurn)
  let gNcRes := Idle.settle gNcStack 20
  let becameNoncreatureOk :=
    !gNcRes.isCreature (gNcRes.object! rNc) &&
    dtCounters gNcRes rNc == 1
  -- (iv) Mid-stack controller change -> still same permanent on battlefield -> STILL places `+1/+1` counter!
  let gSt0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtSteal ⟨1⟩
  let rSt := (namedPermanent gSt0 "Throne Raider Test").id
  let stSpell := (handCardNamed gSt0 ⟨1⟩ "Steal Dethrone Test").id
  let gStStack := dtEveryColor (mustApply (dtDeclareAttackersToStack gSt0 #[rSt]) ⟨0⟩ .pass) ⟨1⟩ 4
  let gStRes := Idle.settle (mustApply (mustApply (mustApply gStStack ⟨1⟩ (.cast stSpell)) ⟨1⟩ (.target (.permanent rSt))) ⟨1⟩ .pay) 30
  let stolenMidOk :=
    gStRes.controlledBy (gStRes.object! rSt) ⟨1⟩ &&
    dtCounters gStRes rSt == 1
  -- (v) Destroyed, bounced, blinked (CR 400.7), or phased out (CR 702.26b) mid-stack -> NO counter placed!
  let gDes0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtMurder ⟨0⟩
  let rDes := (namedPermanent gDes0 "Throne Raider Test").id
  let desSp := (handCardNamed gDes0 ⟨0⟩ "Murder Dethrone Test").id
  let gDesRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gDes0 #[rDes]) ⟨0⟩ 4) ⟨0⟩ (.cast desSp)) ⟨0⟩ (.target (.permanent rDes))) ⟨0⟩ .pay) 30
  let gBnc0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtBounce ⟨0⟩
  let rBnc := (namedPermanent gBnc0 "Throne Raider Test").id
  let bncSp := (handCardNamed gBnc0 ⟨0⟩ "Unsummon Dethrone Test").id
  let gBncRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gBnc0 #[rBnc]) ⟨0⟩ 4) ⟨0⟩ (.cast bncSp)) ⟨0⟩ (.target (.permanent rBnc))) ⟨0⟩ .pay) 30
  let gBlk0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtBlink ⟨0⟩
  let rBlk := (namedPermanent gBlk0 "Throne Raider Test").id
  let blkSp := (handCardNamed gBlk0 ⟨0⟩ "Blink Dethrone Test").id
  let gBlkRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gBlk0 #[rBlk]) ⟨0⟩ 4) ⟨0⟩ (.cast blkSp)) ⟨0⟩ (.target (.permanent rBlk))) ⟨0⟩ .pay) 30
  let rBlkNew := (namedPermanent gBlkRes "Throne Raider Test").id
  let gPh0 := addToHand (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtPhaseOut ⟨0⟩
  let rPh := (namedPermanent gPh0 "Throne Raider Test").id
  let phSp := (handCardNamed gPh0 ⟨0⟩ "Phase Out Dethrone Test").id
  let gPhRes := Idle.settle (mustApply (mustApply (mustApply (dtEveryColor (dtDeclareAttackersToStack gPh0 #[rPh]) ⟨0⟩ 4) ⟨0⟩ (.cast phSp)) ⟨0⟩ (.target (.permanent rPh))) ⟨0⟩ .pay) 30
  let goneMidOk :=
    !onBattlefield gDesRes "Throne Raider Test" &&
    !onBattlefield gBncRes "Throne Raider Test" &&
    rBlkNew != rBlk && dtCounters gBlkRes rBlkNew == 0 &&
    (gPhRes.object! rPh).status.phasedOut && dtCounters gPhRes rPh == 0
  loseAllMidOk && removedFromCombatOk && becameNoncreatureOk && stolenMidOk && goneMidOk

/-! ### 4. CR 702.105b Cumulative Multiple Instances -/

#guard
  -- (i) Printed duplicate `Dethrone, dethrone` -> 2 separate triggers -> 2 `+1/+1` counters!
  let gDup0 := addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩
  let rDup := (namedPermanent gDup0 "Twin Usurper Test").id
  let gDupStack := dtDeclareAttackersToStack gDup0 #[rDup]
  let gDupRes := Idle.settle gDupStack 20
  let dupOk := gDupStack.stack.size == 2 && dtCounters gDupRes rDup == 2
  -- (ii) *Stifle* countering one of two Dethrone triggers -> 1 `+1/+1` counter!
  let gStif0 := addToHand (addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩) dtStifle ⟨1⟩
  let rStif := (namedPermanent gStif0 "Twin Usurper Test").id
  let stifSp := (handCardNamed gStif0 ⟨1⟩ "Stifle Dethrone Test").id
  let gStifStack := dtEveryColor (mustApply (dtDeclareAttackersToStack gStif0 #[rStif]) ⟨0⟩ .pass) ⟨1⟩ 4
  let topTrigId := gStifStack.stack.back!.objectId
  let gStifRes := Idle.settle (mustApply (mustApply (mustApply gStifStack ⟨1⟩ (.cast stifSp)) ⟨1⟩ (.target (.card topTrigId))) ⟨1⟩ .pay) 30
  let stifleOk := dtCounters gStifRes rStif == 1
  -- (iii) Printed + 2 global lords + Equipment -> 4 independent triggers -> 4 `+1/+1` counters!
  let gQuad0 := dtEveryColor (addPermanent (addPermanent (addPermanent (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩) dtEquipment ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let rQuad := (namedPermanent gQuad0 "Throne Raider Test").id
  let eqQuad := (namedPermanent gQuad0 "Regicide Blade Test").id
  let gQuad1 := Idle.settle (mustApply (mustApply (mustApply gQuad0 ⟨0⟩ (.activate eqQuad 0)) ⟨0⟩ (.target (.permanent rQuad))) ⟨0⟩ .pay) 20
  let gQuadStack := dtDeclareAttackersToStack gQuad1 #[rQuad]
  let gQuadRes := Idle.settle gQuadStack 30
  let quadOk := gQuadStack.stack.size == 4 && dtCounters gQuadRes rQuad == 4
  -- (iv) Double-cast temporary grant -> 2 triggers this turn, then expires cleanly at cleanup (CR 514.2)!
  let gTmp0 := addToHand (addToHand (dtEveryColor (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtTempGrant ⟨0⟩) dtTempGrant ⟨0⟩
  let rTmp := (namedPermanent gTmp0 "Vanilla Bear Dethrone Test").id
  let tmpSp1 := (handCardNamed gTmp0 ⟨0⟩ "Usurper's Surge Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSp1)) ⟨0⟩ (.target (.permanent rTmp))) ⟨0⟩ .pay) 20
  let tmpSp2 := (handCardNamed gTmp1 ⟨0⟩ "Usurper's Surge Test").id
  let gTmp2 := Idle.settle (mustApply (mustApply (mustApply gTmp1 ⟨0⟩ (.cast tmpSp2)) ⟨0⟩ (.target (.permanent rTmp))) ⟨0⟩ .pay) 20
  let gTmpStack := dtDeclareAttackersToStack gTmp2 #[rTmp]
  let gTmpRes := Idle.settle gTmpStack 20
  let gTmpNext := (dtNextMainOf gTmpRes ⟨0⟩).setLifeTotal ⟨1⟩ 30
  let gTmpNextStack := dtDeclareAttackersToStack gTmpNext #[rTmp]
  let tempGrantOk :=
    gTmpStack.stack.size == 2 &&
    dtCounters gTmpRes rTmp == 2 &&
    !(gTmpNext.effectiveKeywords (gTmpNext.object! rTmp)).contains Keyword.dethrone &&
    gTmpNextStack.stack.isEmpty
  dupOk && stifleOk && quadOk && tempGrantOk

/-! ### 5. Layers 1a / 3 / 6, Face-Down Morph, Trigger Doubling, 3-Player FFA, 2HG & Replay -/

-- 5a. Layer 1a copies (CR 707.2) & Layer 3 text-change immunity (CR 612.2)
#guard
  -- Clone entering as a copy of `Throne Raider Test` copies Dethrone and triggers on attack
  let gCl0 := addToHand (dtEveryColor (addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) dtClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Throne Raider Test").id
  let clCard := (handCardNamed gCl0 ⟨0⟩ "Usurper Clone Test").id
  let gClCast := mustApply (mustApply (mustApply (mustApply gCl0 ⟨0⟩ (.cast clCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClEntered : Game :=
    match gClCast.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gClCast p (.chooseReplacement cid)) 20
      | none => Idle.settle gClCast 20
    | _ => Idle.settle gClCast 20
  let clPerm := (gClEntered.battlefield.find? (fun o => o.id != origId && gClEntered.name o == "Throne Raider Test")).get!.id
  let gClReady := dtNextMainOf gClEntered ⟨0⟩
  let gClRes := Idle.settle (dtDeclareAttackersToStack gClReady #[clPerm]) 20
  let cloneOk :=
    (gClReady.effectiveKeywords (gClReady.object! clPerm)).contains Keyword.dethrone &&
    dtCounters gClRes clPerm == 1
  -- Layer 3 text-change effect (`Rogue -> Goblin`, `black -> green`) leaves Dethrone intact
  let gTcBase := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let rTc := (namedPermanent gTcBase "Throne Raider Test").id
  let gTc0 := (gTcBase.createEffect (.layered (.objects #[rTc]) (.text (.replaceCreatureType .rogue .goblin)) .untilEndOfTurn)).createEffect
    (.layered (.objects #[rTc]) (.text (.replaceColorWord .black .green)) .untilEndOfTurn)
  let gTcRes := Idle.settle (dtDeclareAttackersToStack gTc0 #[rTc]) 20
  let textChangeOk :=
    (gTc0.effectiveKeywords (gTc0.object! rTc)).contains Keyword.dethrone &&
    dtCounters gTcRes rTc == 1
  cloneOk && textChangeOk

-- 5b. Layer 6 grants: tribal lord, Aura, Emblem, token, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, and Backup (CR 702.165)
#guard
  -- Tribal lord: Vampire gets Dethrone, Bear does not
  let gTr0 := addPermanent (addPermanent (addPermanent dtMain dtTribalLord ⟨0⟩ ⟨0⟩) dtVanillaVampire ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let trVamp := (namedPermanent gTr0 "Vampire Squire Dethrone Test").id
  let trBear := (namedPermanent gTr0 "Vanilla Bear Dethrone Test").id
  let gTrRes := Idle.settle (dtDeclareAttackersToStack gTr0 #[trVamp, trBear]) 20
  let tribalOk := dtCounters gTrRes trVamp == 1 && dtCounters gTrRes trBear == 0
  -- Aura grant
  let gAu0 := addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩
  let auBear := (namedPermanent gAu0 "Vanilla Bear Dethrone Test").id
  let gAu1 := addAttachedAura gAu0 dtAura (gAu0.object! auBear) ⟨0⟩ ⟨0⟩
  let auraOk := dtCounters (Idle.settle (dtDeclareAttackersToStack gAu1 #[auBear]) 20) auBear == 1
  -- Command-zone Emblem granting Dethrone
  let embSpec : EmblemSpec := {
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[Keyword.dethrone])]
  }
  let gEmb0 := (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩).applyAbilityEffect ⟨0⟩
    { body := .create (.emblem .you embSpec) } #[] none
  let embBear := (namedPermanent gEmb0 "Vanilla Bear Dethrone Test").id
  let emblemOk := dtCounters (Idle.settle (dtDeclareAttackersToStack gEmb0 #[embBear]) 20) embBear == 1
  -- Token with Dethrone
  let gTok0 := addToHand (dtEveryColor dtMain ⟨0⟩ 4) dtTokenMaker ⟨0⟩
  let tokSp := (handCardNamed gTok0 ⟨0⟩ "Summon Assassin Test").id
  let gTok1 := dtNextMainOf (Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSp)) ⟨0⟩ .pay) 20) ⟨0⟩
  let tokId := (gTok1.battlefield.find? (·.printed.isToken)).get!.id
  let tokenOk := dtCounters (Idle.settle (dtDeclareAttackersToStack gTok1 #[tokId]) 20) tokId == 1
  -- `Max speed — Dethrone` (active at speed 4 on battlefield; inactive at speed 3 and in hand per CR 702.178b!)
  let gMs0 := addToHand (addPermanent dtMain dtMaxSpeedCard ⟨0⟩ ⟨0⟩) dtMaxSpeedCard ⟨0⟩
  let msBf := (namedPermanent gMs0 "Speed Usurper Test").id
  let msHand := (handCardNamed gMs0 ⟨0⟩ "Speed Usurper Test").id
  let gMs3 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs4 := gMs0.record (GameEvent.speedSet gMs0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk :=
    (dtDeclareAttackersToStack gMs3 #[msBf]).stack.isEmpty &&
    !(gMs4.effectiveKeywords (gMs4.object! msHand)).contains Keyword.dethrone &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gMs4 #[msBf]) 20) msBf == 1
  -- `Solved — Creatures you control have dethrone.`
  let gSol0 := addPermanent (addPermanent dtMain dtSolvedCase ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let solCase := (namedPermanent gSol0 "Case of the Usurped Crown Test").id
  let solBear := (namedPermanent gSol0 "Vanilla Bear Dethrone Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCase)
  let solvedOk :=
    (dtDeclareAttackersToStack gSol0 #[solBear]).stack.isEmpty &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gSol1 #[solBear]) 20) solBear == 1
  -- `∞ — Dethrone` (unharnessed vs harnessed)
  let gInf0 := addPermanent dtMain dtInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Usurper Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (dtDeclareAttackersToStack gInf0 #[infId]).stack.isEmpty &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gInf1 #[infId]) 20) infId == 1
  -- Backup 1 + Dethrone transfers Dethrone onto another creature until EOT (CR 702.165)!
  let gBk0 := addPermanent (addToHand (dtEveryColor dtMain ⟨0⟩ 6) dtBackupCard ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩
  let bkBear := (namedPermanent gBk0 "Vanilla Bear Dethrone Test").id
  let bkCard := (handCardNamed gBk0 ⟨0⟩ "Court Instructor Test").id
  let gBkEtb := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCard)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBear))) 20
    | _ => Idle.settle gBkEtb 20
  let gBkAfter := Idle.settle (dtDeclareAttackersToStack gBkResolved #[bkBear]) 20
  let backupOk :=
    dtCounters gBkResolved bkBear == 1 &&
    dtCounters gBkAfter bkBear == 2
  tribalOk && auraOk && emblemOk && tokenOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 5c. Layer 6 removals, CR 613.7b timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
-- and keyword predicates (`with` / `without dethrone`, battlefield & graveyard)
#guard
  -- Selective `loseKeywords` removes Dethrone while preserving Flying on `Flying, dethrone`
  let gRem0 := addToHand (dtEveryColor (addPermanent dtMain dtScourge ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) dtLoseDethrone ⟨0⟩
  let remId := (namedPermanent gRem0 "Throne Dragon Test").id
  let remSp := (handCardNamed gRem0 ⟨0⟩ "Pacify Ambition Test").id
  let gRem1 := Idle.settle (mustApply (mustApply (mustApply gRem0 ⟨0⟩ (.cast remSp)) ⟨0⟩ (.target (.permanent remId))) ⟨0⟩ .pay) 20
  let selectiveLoseOk :=
    gRem1.hasFlying (gRem1.object! remId) &&
    !(gRem1.effectiveKeywords (gRem1.object! remId)).contains Keyword.dethrone &&
    (dtDeclareAttackersToStack gRem1 #[remId]).stack.isEmpty
  -- `loseAllAbilities` before Declare Attackers prevents Dethrone from triggering
  let gLa0 := addPermanent dtMain dtRaider ⟨0⟩ ⟨0⟩
  let laId := (namedPermanent gLa0 "Throne Raider Test").id
  let gLa1 := gLa0.createEffect (.layered (.objects #[laId]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllBeforeOk := (dtDeclareAttackersToStack gLa1 #[laId]).stack.isEmpty
  -- CR 613.7a static timestamps & CR 613.7b resolving-effect timestamps:
  -- Static: Humility ("Creatures lose all abilities.") + Marchesa lord ("Creatures you control have dethrone.")
  -- in both battlefield-entry orders; resolving: loseAll then grant -> triggers, grant then loseAll -> does NOT trigger
  let dtHumility : CardDef := fromOracle [
    "Humility Dethrone Test", "{2}{W}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]
  let gStTsA := addPermanent (addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtHumility ⟨1⟩ ⟨1⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩
  let stTsBearA := (namedPermanent gStTsA "Vanilla Bear Dethrone Test").id
  let gStTsB := addPermanent (addPermanent (addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩) dtHumility ⟨1⟩ ⟨1⟩
  let stTsBearB := (namedPermanent gStTsB "Vanilla Bear Dethrone Test").id
  let gTs0 := addPermanent dtMain dtVanilla22 ⟨0⟩ ⟨0⟩
  let tsId := (namedPermanent gTs0 "Vanilla Bear Dethrone Test").id
  let gTsA := (gTs0.createEffect (.layered (.objects #[tsId]) (.abilities {} .all) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)
  let gTsB := (gTs0.createEffect
    (.layered (.objects #[tsId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tsId]) (.abilities {} .all) .untilEndOfTurn)
  let timestampsOk :=
    dtCounters (Idle.settle (dtDeclareAttackersToStack gStTsA #[stTsBearA]) 20) stTsBearA == 1 &&
    (dtDeclareAttackersToStack gStTsB #[stTsBearB]).stack.isEmpty &&
    dtCounters (Idle.settle (dtDeclareAttackersToStack gTsA #[tsId]) 20) tsId == 1 &&
    (dtDeclareAttackersToStack gTsB #[tsId]).stack.isEmpty
  -- CR 101.2 `cantHaveKeywords`: suppresses both printed AND later-granted Dethrone!
  let gCh0 := addPermanent (addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩) dtCantHaveDethrone ⟨1⟩ ⟨1⟩
  let chId := (namedPermanent gCh0 "Twin Usurper Test").id
  let gCh1 := gCh0.createEffect
    (.layered (.objects #[chId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)
  let cantHaveOk :=
    !(gCh1.effectiveKeywords (gCh1.object! chId)).contains Keyword.dethrone &&
    (dtDeclareAttackersToStack gCh1 #[chId]).stack.isEmpty
  -- CR 613.8 Layer 6 dependency: `"Creatures with dethrone have flying."` +
  -- `"Creatures you control have dethrone."` in BOTH timestamp orders!
  let gDep1 := addPermanent (addPermanent (addPermanent dtMain dtPredicateDepFlying ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩) dtMarchesaLord ⟨0⟩ ⟨0⟩
  let depBear1 := (namedPermanent gDep1 "Vanilla Bear Dethrone Test").id
  let gDep2 := addPermanent (addPermanent (addPermanent dtMain dtMarchesaLord ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨0⟩ ⟨0⟩) dtPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBear2 := (namedPermanent gDep2 "Vanilla Bear Dethrone Test").id
  let depOk := gDep1.hasFlying (gDep1.object! depBear1) && gDep2.hasFlying (gDep2.object! depBear2)
  -- Keyword predicates: `"Creatures with dethrone get +1/+1"`, `"Creatures without dethrone can't block"`,
  -- and graveyard creature-with-dethrone query!
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent dtMain dtPredicateBuff ⟨0⟩ ⟨0⟩) dtWithoutCantBlock ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩) dtVanilla22 ⟨1⟩ ⟨1⟩) dtRaider ⟨1⟩ ⟨1⟩)
    dtScourge ⟨0⟩ (.graveyard ⟨0⟩)
  let prAtk := (gPr0.battlefield.find? fun o => gPr0.name o == "Throne Raider Test" && gPr0.controlledBy o ⟨0⟩).get!.id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Dethrone Test").id
  let prBlk := (gPr0.battlefield.find? fun o => gPr0.name o == "Throne Raider Test" && gPr0.controlledBy o ⟨1⟩).get!.id
  let gPrBlk := dtAttackIntoBlockers gPr0 #[prAtk]
  let gyDethroneMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .dethrone))]))
  let predOk :=
    gPr0.power (gPr0.object! prAtk) == 3 && gPr0.toughness (gPr0.object! prAtk) == 3 &&
    gPr0.power (gPr0.object! prVan) == 2 &&
    !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
    gPrBlk.canBlock (gPrBlk.object! prBlk) (gPrBlk.object! prAtk) &&
    dtIsErr (gPrBlk.declareBlockers ⟨1⟩ #[(prVan, prAtk)]) &&
    dtIsOk (gPrBlk.declareBlockers ⟨1⟩ #[(prBlk, prAtk)]) &&
    gyDethroneMatches.size == 1
  selectiveLoseOk && loseAllBeforeOk && timestampsOk && cantHaveOk && depOk && predOk

-- 5d. Face-down Morph masking (CR 708.2 / 708.2a / 708.8): hidden while face down,
-- turning face up after Declare Attackers does NOT retroactively trigger, turning face up before
-- Declare Attackers DOES trigger, and Layer 6 grant works while face down
#guard
  let gFd0 := dtEveryColor (addPermanent dtMain dtMorphDethrone ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let mId := (namedPermanent gFd0 "Masked Usurper Test").id
  let gFd := setFaceDown gFd0 mId true
  -- (i) Face down when declared as attacker -> NO Dethrone trigger
  let gFdStack := dtDeclareAttackersToStack gFd #[mId]
  let faceDownNoTrig := gFdStack.stack.isEmpty && dtCounters gFdStack mId == 0
  -- (ii) Turning face up AFTER attackers are declared does NOT retroactively trigger Dethrone!
  let gTurnedAfter := Idle.settle (mustApply (mustApply (dtEveryColor gFdStack ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let afterDeclNoRetroOk :=
    !(gTurnedAfter.object! mId).status.faceDown &&
    gTurnedAfter.stack.isEmpty &&
    dtCounters gTurnedAfter mId == 0
  -- (iii) Turning face up BEFORE Declare Attackers (in Beginning of Combat) -> Dethrone triggers!
  let gBoc := skipTo gFd .beginningOfCombat 30
  let gTurnedBefore := Idle.settle (mustApply (mustApply (dtEveryColor gBoc ⟨0⟩ 6) ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gBeforeStack := dtDeclareAttackersToStack gTurnedBefore #[mId]
  let gBeforeRes := Idle.settle gBeforeStack 20
  let beforeDeclTriggersOk :=
    !(gBeforeRes.object! mId).status.faceDown &&
    gBeforeStack.stack.size == 1 &&
    dtCounters gBeforeRes mId == 1
  -- (iv) Layer 6 grant to face-down Morph -> triggers while still face down!
  let gFdGrant := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.dethrone] } .none) .untilEndOfTurn)
  let gFdGrantStack := dtDeclareAttackersToStack gFdGrant #[mId]
  let gFdGrantRes := Idle.settle gFdGrantStack 20
  let faceDownGrantOk :=
    (gFdGrantRes.object! mId).status.faceDown &&
    gFdGrantStack.stack.size == 1 &&
    dtCounters gFdGrantRes mId == 1
  faceDownNoTrig && afterDeclNoRetroOk && beforeDeclTriggersOk && faceDownGrantOk

-- 5e. CR 603.2d trigger doubling, 3-player FFA multiplayer (incl. `mostLife` vs
-- `mostLifeAmongOpponents`, simultaneous tied opponents, and CR 800.4a departed highest-life
-- player exclusion), Two-Headed Giant shared life & combat (CR 805.10b via CR 810.7, CR 810.9a),
-- and `Game.replayEvents` determinism
#guard
  -- (i) Permanent trigger doubler & attack-trigger doubler (*Isshin*) BOTH double Dethrone!
  let gPd0 := addPermanent (addPermanent dtMain dtPermanentDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rPd := (namedPermanent gPd0 "Throne Raider Test").id
  let gPdStack := dtDeclareAttackersToStack gPd0 #[rPd]
  let gPdRes := Idle.settle gPdStack 20
  let gAd0 := addPermanent (addPermanent dtMain dtAttackDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rAd := (namedPermanent gAd0 "Throne Raider Test").id
  let gAdStack := dtDeclareAttackersToStack gAd0 #[rAd]
  let gAdRes := Idle.settle gAdStack 20
  let doublersOk :=
    gPdStack.stack.size == 2 && dtCounters gPdRes rPd == 2 &&
    gAdStack.stack.size == 2 && dtCounters gAdRes rAd == 2
  -- (ii) ETB-only (*Panharmonicon*) and combat-damage-only doublers do NOT double Dethrone!
  let gEtb0 := addPermanent (addPermanent dtMain dtEtbDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rEtb := (namedPermanent gEtb0 "Throne Raider Test").id
  let gCd0 := addPermanent (addPermanent dtMain dtCombatDamageDoubler ⟨0⟩ ⟨0⟩) dtRaider ⟨0⟩ ⟨0⟩
  let rCd := (namedPermanent gCd0 "Throne Raider Test").id
  let wrongDoublersOk :=
    (dtDeclareAttackersToStack gEtb0 #[rEtb]).stack.size == 1 &&
    (dtDeclareAttackersToStack gCd0 #[rCd]).stack.size == 1
  -- (iii) 3-player FFA multiplayer:
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  -- (iii-a) `mostLife` vs `mostLifeAmongOpponents`: P0=30, P1=25, P2=20. P1 has most among opponents
  -- but NOT most among all players (P0=30 > 25) -> attacking P1 does NOT trigger Dethrone!
  let g3SelfHigh := ((addPermanent g3p0 dtRaider ap3 ap3).setLifeTotal ap3 30).setLifeTotal opp3A 25
  let r3Self := (namedPermanent g3SelfHigh "Throne Raider Test").id
  let ffaSelfHighestOk := (dtDeclareAttackersToStack g3SelfHigh #[r3Self] (defender := opp3A)).stack.isEmpty
  -- (iii-b) Tied opponents: P0=20, P1=25, P2=25 -> attacking P1 with Raider and P2 with Scourge -> BOTH trigger!
  let g3Tie := (((addPermanent (addPermanent g3p0 dtRaider ap3 ap3) dtScourge ap3 ap3).setLifeTotal opp3A 25).setLifeTotal opp3B 25)
  let r3TieA := (namedPermanent g3Tie "Throne Raider Test").id
  let r3TieB := (namedPermanent g3Tie "Throne Dragon Test").id
  let g3TieRes := Idle.settle (dtDeclareAttackersToStack g3Tie #[r3TieA, r3TieB] (each? := some #[some opp3A, some opp3B])) 30
  let ffaTiedOppsOk := dtCounters g3TieRes r3TieA == 1 && dtCounters g3TieRes r3TieB == 1
  -- (iii-c) Split life: P0=20, P1=25, P2=15 -> attacking P1 triggers Raider, attacking P2 does NOT trigger Scourge!
  let g3Split := (((addPermanent (addPermanent g3p0 dtRaider ap3 ap3) dtScourge ap3 ap3).setLifeTotal opp3A 25).setLifeTotal opp3B 15)
  let r3SpA := (namedPermanent g3Split "Throne Raider Test").id
  let r3SpB := (namedPermanent g3Split "Throne Dragon Test").id
  let g3SpRes := Idle.settle (dtDeclareAttackersToStack g3Split #[r3SpA, r3SpB] (each? := some #[some opp3A, some opp3B])) 30
  let ffaSplitOk := dtCounters g3SpRes r3SpA == 1 && dtCounters g3SpRes r3SpB == 0
  -- (iii-d) CR 800.4a / 104.3a departed highest-life player exclusion: P2 has 50 life (strictly highest)
  -- and concedes (leaves the game); remaining living players are P0=20, P1=25 -> attacking P1 triggers!
  let g3Dep0 := (((addPermanent g3p0 dtRaider ap3 ap3).setLifeTotal opp3A 25).setLifeTotal opp3B 50)
  let g3Dep1 := mustApply g3Dep0 opp3B .concede
  let r3Dep := (namedPermanent g3Dep1 "Throne Raider Test").id
  let g3DepRes := Idle.settle (dtDeclareAttackersToStack g3Dep1 #[r3Dep] (defender := opp3A)) 30
  let ffaDepartedOk :=
    !g3Dep1.stillInGame opp3B &&
    dtCounters g3DepRes r3Dep == 1
  -- (iv) Two-Headed Giant (CR 805.10b via CR 810.7, CR 810.9a shared team life):
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let oppTeam := g2h0.livingPlayers.filter fun pl => pl.id != p0 && !g2h0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g2hBase := addPermanent (FraRulingTests.enterPermanent g2h0 dtTestPlaneswalker oppB) dtRaider p0 p0
  let r2h := (namedPermanent g2hBase "Throne Raider Test").id
  let pw2h := (namedPermanent g2hBase "Test Walker Dethrone").id
  -- Equal team life (30 vs 30): attacking either oppA or oppB triggers Dethrone; attacking oppB's planeswalker does NOT!
  let g2hEqA := Idle.settle (dtDeclareAttackersToStack g2hBase #[r2h] (defender := oppA)) 30
  let g2hEqB := Idle.settle (dtDeclareAttackersToStack g2hBase #[r2h] (defender := oppB)) 30
  let g2hEqPw := dtDeclareAttackersToStack g2hBase #[r2h] (pwId? := some pw2h)
  -- Active team ahead (35 vs 30): does NOT trigger!
  let g2hAhead := g2hBase.setLifeTotal p0 35
  let g2hAheadStack := dtDeclareAttackersToStack g2hAhead #[r2h] (defender := oppA)
  -- Defending team ahead (25 vs 30): triggers!
  let g2hBehind := g2hBase.setLifeTotal p0 25
  let g2hBehindRes := Idle.settle (dtDeclareAttackersToStack g2hBehind #[r2h] (defender := oppB)) 30
  let twoHgOk :=
    dtCounters g2hEqA r2h == 1 &&
    dtCounters g2hEqB r2h == 1 &&
    g2hEqPw.stack.isEmpty &&
    g2hAheadStack.stack.isEmpty &&
    dtCounters g2hBehindRes r2h == 1
  -- (v) `Game.replayEvents` determinism on a multi-trigger Dethrone combat sequence
  let gRep0 := addPermanent dtMain dtDoubleDethrone ⟨0⟩ ⟨0⟩
  let rRep := (namedPermanent gRep0 "Twin Usurper Test").id
  let gRepEnd := Idle.settle (dtDeclareAttackersToStack gRep0 #[rRep]) 30
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    dtCounters replayed rRep == 2
  doublersOk && wrongDoublersOk && ffaSelfHighestOk && ffaTiedOppsOk && ffaSplitOk &&
    ffaDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Dethrone
end

/-! ## Consolidated from `LivingMetal.lean` -/

section
/-!
# Living Metal (CR 702.161)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.161 (`702.161a`):
- Parser, AST, `MechanicKeyword.livingMetal`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasLivingMetal`, `KeywordAbility.expand`, `KeywordAbility.livingMetalTypeMod`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  CR 122.1b non-keyword-counter guard, negative parse guards, explicit CR 702.161a static
  wording equivalence (`"During your turn, this permanent is an artifact creature in addition to
  its other types."` and `"During your turn, this Vehicle is an artifact creature in addition to
  its other types."`), and `renderFullOracle` structural `BEq CardDef` round-trips across
  standalone, reminder-text, inline, duplicate, non-Vehicle, transforming DFC, Morph, static
  global/tribal/temporary/Equipment/Aura/token/mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`)/Backup grants, keyword-predicate (`with` / `without living metal`), `loseKeywords`,
  and `cantHaveKeywords` Oracle forms
- CR 702.161a core turn-dependent Layer 4 semantics & combat lifecycle:
  - During controller's turn: `Artifact — Vehicle` with Living metal is an artifact creature in
    addition to its other types (`types = #[.artifact, .creature]`, `subtypes = #[.vehicle]`,
    using printed Vehicle P/T per CR 208.3 / 301.7b) without needing to be crewed
  - During opponent's turn: ceases to be a creature (`types = #[.artifact]`), cannot block
    unless animated (e.g. via Crew CR 702.122), and automatically becomes an artifact creature
    again on controller's next turn
  - Summoning sickness (CR 302.6): entering on controller's turn has summoning sickness (cannot
    attack or activate `{T}` without Haste CR 702.10b); entering on opponent's turn via Flash
    has no summoning sickness when controller's turn begins
  - Extra turns (CR 500.7), targeting (`Destroy target creature` vs. `Destroy target artifact`),
    anthems (`Creatures you control get +1/+1`), LKI dies triggers (`Whenever a creature dies`
    on your turn vs. opponent's turn), and exact runtime equivalence with explicit CR 702.161a
    static wording
- Non-Vehicle permanents, attachments, SBAs, and non-battlefield zones (CR 113.6):
  - Non-artifact permanent (`Enchantment` with Living metal) gains BOTH `.artifact` and
    `.creature` in addition to `.enchantment` during your turn, dies to CR 704.5f 0-toughness
    SBA with no printed P/T unless buffed, and survives as a plain Enchantment on opponent's turn
  - Existing `Artifact Creature` with Living metal deduplicates types (`mode := .add`)
  - Turn-transition SBAs: `Enchant creature` Aura falls off to graveyard (CR 704.5m) and
    attached Equipment unattaches (CR 704.5n) on opponent's turn; `Equipment` / `Aura` with
    Living metal unattaches as a creature (CR 301.5c / 303.4d / 704.5p) and the unattached Aura
    goes to graveyard (CR 704.5m) on controller's turn
  - Non-battlefield zones (hand, library, graveyard, exile, stack): Living metal does NOT make
    the card/spell a creature (CR 113.6) — cannot be countered by `Counter target creature spell`,
    can be countered by `Counter target noncreature spell`, triggers Prowess (noncreature spell),
    and cannot be targeted by graveyard creature-card spells
- Control changes (CR 613.1b → 613.1d / CR 506.4), ETB lookahead (CR 614.12), Copies (CR 707),
  Morph (CR 708), DFCs (CR 712), and Phasing (CR 702.26b):
  - Mid-turn control theft by opponent immediately turns it into a noncreature and removes an
    attacking Living metal Vehicle from combat (CR 506.4); opponent stealing it on their turn
    immediately animates it as an artifact creature under their control
  - CR 614.12 ETB lookahead: entering on controller's turn triggers `"Whenever a creature enters"`
    and receives `"Creatures you control enter with an additional +1/+1 counter"`, while entering
    on opponent's turn does neither; *Clone* (CR 616.1c before 616.1e) copying a Living metal
    Vehicle inherits Living metal and enters as an artifact creature on controller's turn
  - Face-down Morph masking (CR 708.2 / 708.8 / 116.2b): face-down 2/2 creature can
    block on opponent's turn and turning face up removes it from combat (CR 506.4) while leaving
    the attacker blocked (CR 509.1h); turning face up on controller's turn keeps it a creature
  - Transforming DFCs (CR 701.27a / 712.15): transforming between creature front face and
    Living metal Vehicle back face on controller's vs. opponent's turn
  - Phasing out (CR 702.26b) hides the permanent until phasing back in
- CR 613 Layers 1a, 3, 4, 6, 7 (timestamps, dependencies, CR 305.7, CR 613.6), multiplayer
  (3-player FFA & Two-Headed Giant CR 810.2 / 805.4a), and `Game.replayEvents` determinism:
  - Layer 1a copies (CR 707.2), Layer 3 text-change immunity (CR 612.2)
  - Layer 4 CR 613.8 dependency (earlier-timestamp `"Creatures you control are Dragons in
    addition to their other types"` applies after Living metal on controller's turn only),
    CR 613.7 timestamp ordering (later-timestamp type-setting overwrites Living metal; earlier
    type-setting is augmented by Living metal), CR 305.7 *Blood Moon* stripping Living metal on
    a nonbasic land, and *Song of the Dryads* turning a Living metal Vehicle into a Forest land
  - CR 613.1d / 613.1f / 613.6 Layer 4 vs. Layer 6 separation: removing Living metal in Layer 6
    (*Dress Down* / *Humility* / `loseAllAbilities` / `loseKeywords` / `cantHaveKeywords`) leaves
    the Vehicle an artifact creature during controller's turn while clearing `hasLivingMetal`, and
    granting Living metal in Layer 6 (static/Equipment/Aura/Emblem/temporary/`Max speed —` incl.
    CR 702.178b non-battlefield guard/`Solved —`/`∞ —`/Backup) grants `Keyword.livingMetal` in
    Layer 6 without retroactively applying Layer 4 animation
  - CR 113.2c redundancy, Layer 6 dependencies & keyword predicates (`with` / `without living metal`,
    battlefield & graveyard), 3-player FFA turn isolation, Two-Headed Giant shared team turn
    (CR 810.2 / 805.4a), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.LivingMetal
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def lmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def lmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def lmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def lmIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def lmIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private def lmNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "lmNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def lmAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackerIds (defender := some defender))
  skipToPending (Idle.settle g2 20) .declareBlockers 40

private def lmFinishCombat (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  skipTo g1 .postcombatMain 120

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip -/

private def lmTruck : CardDef :=
  fromOracle [
    "Autobot Truck Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "Living metal (During your turn, this Vehicle is an artifact creature in addition to its other types.)"
  ]

private def lmTruckBare : CardDef :=
  fromOracle [
    "Autobot Truck Bare Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "Living metal"
  ]

private def lmHasteVehicle : CardDef :=
  fromOracle [
    "Turbo Racer Living Metal Test", "{2}{R}", "Artifact — Vehicle", "3/2",
    "Living metal, haste"
  ]

private def lmFlashVehicle : CardDef :=
  fromOracle [
    "Ambush Jet Living Metal Test", "{2}{U}", "Artifact — Vehicle", "3/3",
    "Flash, living metal"
  ]

private def lmCrewVehicle : CardDef :=
  fromOracle [
    "Armored Rig Living Metal Test", "{3}", "Artifact — Vehicle", "4/4",
    "Living metal",
    "Crew 2"
  ]

private def lmTapAbilityVehicle : CardDef :=
  fromOracle [
    "Spark Generator Living Metal Test", "{2}", "Artifact — Vehicle", "2/2",
    "Living metal",
    "{T}: You gain 1 life."
  ]

private def lmDuplicate : CardDef :=
  fromOracle [
    "Twin Core Living Metal Test", "{3}", "Artifact — Vehicle", "3/3",
    "Living metal, living metal"
  ]

private def lmExplicitPerm : CardDef :=
  fromOracle [
    "Explicit Permanent Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "During your turn, this permanent is an artifact creature in addition to its other types."
  ]

private def lmExplicitVehicle : CardDef :=
  fromOracle [
    "Explicit Vehicle Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "During your turn, this Vehicle is an artifact creature in addition to its other types."
  ]

private def lmEnchantment : CardDef :=
  fromOracle [
    "Living Relic Living Metal Test", "{2}{W}", "Enchantment",
    "Living metal"
  ]

private def lmLand : CardDef :=
  fromOracle [
    "Cybertron Outpost Living Metal Test", "Land",
    "Living metal",
    "{T}: Add {C}."
  ]

private def lmArtifactCreature : CardDef :=
  fromOracle [
    "Living Automaton Living Metal Test", "{3}", "Artifact Creature — Construct", "2/2",
    "Living metal"
  ]

private def lmEquipmentWithLm : CardDef :=
  fromOracle [
    "Sentient Blade Living Metal Test", "{2}", "Artifact — Equipment", "2/2",
    "Living metal",
    "Equipped creature gets +1/+0.",
    "Equip {1}"
  ]

private def lmAuraWithLm : CardDef :=
  fromOracle [
    "Sentient Blessing Living Metal Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Living metal"
  ]

private def lmMorphVehicle : CardDef :=
  fromOracle [
    "Disguised Truck Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "Living metal",
    "Morph {1}"
  ]

private def lmDfcBot : CardDef :=
  fromOracle [
    "Heroic Bot DFC Living Metal Test", "{3}{W}", "Artifact Creature — Robot", "3/3",
    "Flying",
    "//",
    "Heroic Truck DFC Living Metal Test", "Artifact — Vehicle", "5/4",
    "Living metal"
  ]

private def lmPlainVehicle : CardDef :=
  fromOracle [
    "Plain Wagon Living Metal Test", "{2}", "Artifact — Vehicle", "3/3",
    "Crew 1"
  ]

private def lmVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Living Metal Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def lmVanilla33 : CardDef :=
  fromOracle [
    "Vanilla Centaur Living Metal Test", "{2}{G}", "Creature — Centaur", "3/3"
  ]

private def lmGlobalLord : CardDef :=
  fromOracle [
    "Spark Conduit Living Metal Test", "{3}", "Artifact",
    "Vehicles you control have living metal."
  ]

private def lmCreatureLord : CardDef :=
  fromOracle [
    "Allspark Banner Living Metal Test", "{3}", "Artifact",
    "Creatures you control have living metal."
  ]

private def lmEquipmentGrant : CardDef :=
  fromOracle [
    "Allspark Harness Living Metal Test", "{2}", "Artifact — Equipment",
    "Equipped creature has living metal.",
    "Equip {1}"
  ]

private def lmAuraGrant : CardDef :=
  fromOracle [
    "Allspark Infusion Living Metal Test", "{1}{U}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent has living metal."
  ]

private def lmTempGrant : CardDef :=
  fromOracle [
    "Spark Surge Living Metal Test", "{U}", "Instant",
    "Target artifact gains living metal until end of turn."
  ]

private def lmTokenMaker : CardDef :=
  fromOracle [
    "Assemble Bot Living Metal Test", "{2}{W}", "Sorcery",
    "Create a 2/2 colorless Construct artifact creature token with living metal."
  ]

private def lmMaxSpeedCard : CardDef :=
  fromOracle [
    "Overdrive Chassis Living Metal Test", "{2}", "Artifact — Vehicle", "3/3",
    "Max speed — Living metal"
  ]

private def lmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Living Chassis Test", "{1}{U}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Artifacts you control have living metal."
  ]

private def lmInfinityCard : CardDef :=
  fromOracle [
    "Matrix Core Living Metal Test", "{2}", "Artifact — Vehicle", "3/3",
    "∞ — Living metal"
  ]

private def lmBackupCard : CardDef :=
  fromOracle [
    "Spark Mentor Living Metal Test", "{2}{W}", "Creature — Robot", "2/2",
    "Backup 1",
    "Living metal"
  ]

private def lmPredicateBuff : CardDef :=
  fromOracle [
    "Cybertron Anthem Living Metal Test", "{2}{W}", "Enchantment",
    "Creatures with living metal get +1/+1."
  ]

private def lmPredicateDepFlying : CardDef :=
  fromOracle [
    "Jet Thruster Living Metal Test", "{2}{U}", "Enchantment",
    "Creatures with living metal have flying."
  ]

private def lmWithoutCantBlock : CardDef :=
  fromOracle [
    "Metal Ward Living Metal Test", "{2}{R}", "Enchantment",
    "Creatures without living metal can't block."
  ]

private def lmLoseLivingMetal : CardDef :=
  fromOracle [
    "Dampen Spark Living Metal Test", "{U}", "Instant",
    "Target permanent loses living metal until end of turn."
  ]

private def lmCantHaveLivingMetal : CardDef :=
  fromOracle [
    "Nullify Spark Living Metal Test", "{2}{W}", "Enchantment",
    "Permanents your opponents control can't have living metal."
  ]

private def lmDestroyCreature : CardDef :=
  fromOracle [
    "Murder Living Metal Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def lmDestroyArtifact : CardDef :=
  fromOracle [
    "Shatter Living Metal Test", "{1}{R}", "Instant",
    "Destroy target artifact."
  ]

private def lmCounterCreature : CardDef :=
  fromOracle [
    "Essence Scatter Living Metal Test", "{1}{U}", "Instant",
    "Counter target creature spell."
  ]

private def lmCounterNoncreature : CardDef :=
  fromOracle [
    "Negate Living Metal Test", "{1}{U}", "Instant",
    "Counter target noncreature spell."
  ]

private def lmRaiseDead : CardDef :=
  fromOracle [
    "Raise Dead Living Metal Test", "{B}", "Sorcery",
    "Return target creature card from your graveyard to your hand."
  ]

private def lmProwessMonk : CardDef :=
  fromOracle [
    "Prowess Monk Living Metal Test", "{1}{R}", "Creature — Human Monk", "1/2",
    "Prowess"
  ]

private def lmCastCreatureWatcher : CardDef :=
  fromOracle [
    "Beast Whisperer Living Metal Test", "{2}{G}", "Creature — Elf", "2/2",
    "Whenever you cast a creature spell, you gain 1 life."
  ]

private def lmCreatureAnthem : CardDef :=
  fromOracle [
    "Glorious Anthem Living Metal Test", "{1}{W}{W}", "Enchantment",
    "Creatures you control get +1/+1."
  ]

private def lmCreatureDiesWatcher : CardDef :=
  fromOracle [
    "Death Watcher Living Metal Test", "{1}{B}", "Enchantment",
    "Whenever a creature dies, you gain 2 life."
  ]

private def lmCreatureEtbWatcher : CardDef :=
  fromOracle [
    "Soul Warden Living Metal Test", "{W}", "Creature — Human Cleric", "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def lmEnchantmentEtbWatcher : CardDef :=
  fromOracle [
    "Welcome Shrine Living Metal Test", "{1}{W}", "Enchantment",
    "Whenever a creature enters, you gain 1 life."
  ]

private def lmCreatureEtbCounter : CardDef :=
  fromOracle [
    "Rhythm Forge Living Metal Test", "{2}{G}", "Enchantment",
    "Each other creature you control enters with an additional +1/+1 counter on it."
  ]

private def lmCreatureAura : CardDef :=
  fromOracle [
    "Holy Strength Living Metal Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+2."
  ]

private def lmPlainEquip : CardDef :=
  fromOracle [
    "Short Sword Living Metal Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def lmStealArtifactInstant : CardDef :=
  fromOracle [
    "Hijack Core Living Metal Test", "{2}{U}", "Instant",
    "Gain control of target artifact."
  ]

private def lmStealArtifactHaste : CardDef :=
  fromOracle [
    "Treason Core Living Metal Test", "{2}{R}", "Sorcery",
    "Gain control of target artifact until end of turn. Untap it. It gains haste until end of turn."
  ]

private def lmExtraTurnSpell : CardDef :=
  fromOracle [
    "Time Walk Living Metal Test", "{1}{U}", "Sorcery",
    "Take an extra turn after this one."
  ]

private def lmClone : CardDef :=
  fromOracle [
    "Chrome Clone Living Metal Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Chrome Clone Living Metal Test enter as a copy of any artifact on the battlefield."
  ]

private def lmDressDown : CardDef :=
  fromOracle [
    "Dress Down Living Metal Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def lmArtifactsLoseAll : CardDef :=
  fromOracle [
    "Rust Field Living Metal Test", "{2}{W}", "Enchantment",
    "Artifacts lose all abilities."
  ]

private def lmDragonsLord : CardDef :=
  fromOracle [
    "Dragon Form Living Metal Test", "{2}{R}", "Enchantment",
    "Creatures you control are Dragons in addition to their other types."
  ]

private def lmBloodMoon : CardDef :=
  fromOracle [
    "Blood Moon Living Metal Test", "{2}{R}", "Enchantment",
    "Nonbasic lands are Mountains."
  ]

private def lmSongOfDryads : CardDef :=
  fromOracle [
    "Song of the Dryads Living Metal Test", "{2}{G}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent is a colorless Forest land."
  ]

private def lmPhaseOutSpell : CardDef :=
  fromOracle [
    "Vanish Core Living Metal Test", "{U}", "Instant",
    "Target permanent phases out."
  ]

-- 1a. AST, MechanicKeyword, KeywordTag, expand, displayOrder, HasTextChange, CR 122.1b, negative parse guards
#guard
  let parsedOk :=
    SimpleKeyword.ofName? "living metal" == some (.mechanic .livingMetal) &&
    SimpleKeyword.ofName? "Living Metal" == some (.mechanic .livingMetal) &&
    SimpleKeyword.ofName? "LIVING METAL" == some (.mechanic .livingMetal) &&
    KeywordTag.ofOracle? "living metal" == some (.simple (.mechanic .livingMetal)) &&
    KeywordAbility.ofSimpleName? "living metal" == some Keyword.livingMetal &&
    Parser.parseKeywordAbility "Living metal (During your turn, this Vehicle is an artifact creature in addition to its other types.)" ==
      some Keyword.livingMetal &&
    Parser.parseKeywordAbility "Living metal" == some Keyword.livingMetal &&
    -- Negative parse guards: must not accept numbers, plurals, or fragments
    Parser.parseKeywordAbility "Living metal 2" == none &&
    Parser.parseKeywordAbility "Living" == none &&
    Parser.parseKeywordAbility "Metal" == none &&
    Parser.parseKeywordAbility "Living metals" == none
  let astOk :=
    Keyword.livingMetal.isCumulative == false &&
    KeywordAbility.hasLivingMetal lmTruck.keywords &&
    KeywordAbility.hasLivingMetal lmTruckBare.keywords &&
    lmTruck.keywords == #[Keyword.livingMetal] &&
    lmTruckBare.keywords == #[Keyword.livingMetal] &&
    lmHasteVehicle.keywords == #[Keyword.livingMetal, Keyword.haste] &&
    lmDuplicate.keywords == #[Keyword.livingMetal, Keyword.livingMetal] &&
    KeywordAbility.merge #[Keyword.livingMetal] #[Keyword.livingMetal] == #[Keyword.livingMetal] &&
    Keyword.livingMetal.matchesTag (.simple (.mechanic .livingMetal)) &&
    !Keyword.livingMetal.matchesTag (.simple .flying) &&
    Keyword.livingMetal.displayOrder == 35 + MechanicKeyword.livingMetal.displayOffset &&
    -- CR 122.1b: no keyword counter grants Living metal
    CounterKind.keywordCounters.all (fun (_, kw) => kw != Keyword.livingMetal) &&
    -- CR 612.2: text-changing effects leave Living metal unchanged
    HasTextChange.applyTextChanges
      #[.replaceCreatureType .goblin .elf, .replaceColorWord .red .blue] Keyword.livingMetal ==
        Keyword.livingMetal
  -- Explicit CR 702.161a wording equivalence: both "this permanent" and "this Vehicle" parse to
  -- the exact same StaticAbility produced by `KeywordAbility.expand Keyword.livingMetal`!
  let exp := KeywordAbility.expand Keyword.livingMetal
  let explicitOk :=
    exp.staticAbilities == #[
      .continuous (some .isYourTurn) StaticAbility.scopeSelf
        (.modifyTypes KeywordAbility.livingMetalTypeMod)] &&
    exp.triggeredAbilities.isEmpty &&
    exp.activatedAbilities.isEmpty &&
    exp.specialActions.isEmpty &&
    exp.additionalCosts.isEmpty &&
    exp.alternativeCosts.isEmpty &&
    exp.spellInstructions.isEmpty &&
    lmExplicitPerm.staticAbilities == exp.staticAbilities &&
    lmExplicitVehicle.staticAbilities == exp.staticAbilities
  parsedOk && astOk && explicitOk

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all fixture forms
#guard
  #[lmTruck, lmTruckBare, lmHasteVehicle, lmFlashVehicle, lmCrewVehicle, lmTapAbilityVehicle,
    lmDuplicate, lmExplicitPerm, lmExplicitVehicle, lmEnchantment, lmLand, lmArtifactCreature,
    lmEquipmentWithLm, lmAuraWithLm, lmMorphVehicle, lmDfcBot, lmPlainVehicle, lmGlobalLord,
    lmCreatureLord, lmEquipmentGrant, lmAuraGrant, lmTempGrant, lmTokenMaker, lmMaxSpeedCard,
    lmSolvedCase, lmInfinityCard, lmBackupCard, lmPredicateBuff, lmPredicateDepFlying,
    lmWithoutCantBlock, lmLoseLivingMetal, lmCantHaveLivingMetal].all lmRoundtripOk

/-! ### 2. CR 702.161a Core Turn-Dependent Type Semantics & Combat Lifecycle -/

-- 2a. Your turn vs. Opponent's turn vs. Your next turn + explicit CR 702.161a equivalence + extra turn
#guard
  -- Place both a Living metal Vehicle and an explicit-text Vehicle under P0's control on P0's turn
  let g0 := addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmExplicitPerm ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent g0 "Autobot Truck Living Metal Test").id
  let eId := (namedPermanent g0 "Explicit Permanent Living Metal Test").id
  let v0 := g0.object! vId
  let e0 := g0.object! eId
  let p0TurnOk :=
    g0.activePlayer == ⟨0⟩ &&
    g0.isArtifact v0 && g0.isCreature v0 &&
    g0.types v0 == #[.artifact, .creature] &&
    g0.subtypes v0 == #[.vehicle] &&
    g0.power v0 == 4 && g0.toughness v0 == 3 &&
    g0.hasLivingMetal v0 &&
    -- Exact runtime equivalence with explicit CR 702.161a static text
    g0.types e0 == g0.types v0 &&
    g0.power e0 == 4 && g0.toughness e0 == 3
  -- Advance to P1's turn: neither is a creature anymore; both stay Artifact — Vehicle
  let g1 := lmNextMainOf g0 ⟨1⟩
  let v1 := g1.object! vId
  let e1 := g1.object! eId
  let p1TurnOk :=
    g1.activePlayer == ⟨1⟩ &&
    g1.isArtifact v1 && !g1.isCreature v1 &&
    g1.types v1 == #[.artifact] &&
    g1.subtypes v1 == #[.vehicle] &&
    g1.hasLivingMetal v1 &&
    g1.types e1 == g1.types v1
  -- Advance back to P0's next turn: automatically artifact creatures again without crewing!
  let g2 := lmNextMainOf g1 ⟨0⟩
  let v2 := g2.object! vId
  let e2 := g2.object! eId
  let backToP0Ok :=
    g2.activePlayer == ⟨0⟩ &&
    g2.isArtifact v2 && g2.isCreature v2 &&
    g2.types v2 == #[.artifact, .creature] &&
    g2.power v2 == 4 && g2.toughness v2 == 3 &&
    g2.types e2 == g2.types v2
  -- Extra turn (CR 500.7): P0 takes an extra turn -> still P0's turn -> remains an artifact creature!
  let gEx0 := addToHand (lmEveryColor g0 ⟨0⟩ 4) lmExtraTurnSpell ⟨0⟩
  let exSp := (handCardNamed gEx0 ⟨0⟩ "Time Walk Living Metal Test").id
  let gEx1 := Idle.settle (mustApply (mustApply gEx0 ⟨0⟩ (.cast exSp)) ⟨0⟩ .pay) 20
  let gExNext := lmNextMainOf gEx1 ⟨0⟩
  let extraTurnOk :=
    gExNext.activePlayer == ⟨0⟩ &&
    gExNext.turnNumber == g0.turnNumber + 1 &&
    gExNext.isCreature (gExNext.object! vId) &&
    gExNext.isArtifact (gExNext.object! vId)
  p0TurnOk && p1TurnOk && backToP0Ok && extraTurnOk

-- 2b. Combat lifecycle: attacking without crew on your turn, summoning sickness (CR 302.6),
-- Haste (CR 702.10b), entering on opponent's turn via Flash, blocking restriction on opponent's
-- turn, and Crewing (CR 702.122) to block on opponent's turn
#guard
  -- (i) Freshly cast/entered Living metal Vehicle on P0's turn HAS summoning sickness (CR 302.6):
  -- cannot attack or pay `{T}` cost; Haste Vehicle CAN attack immediately!
  let gSick0 := addToHand (addToHand (addToHand (lmEveryColor lmMain ⟨0⟩ 10) lmTruck ⟨0⟩) lmTapAbilityVehicle ⟨0⟩) lmHasteVehicle ⟨0⟩
  let spTruck := (handCardNamed gSick0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let spTap := (handCardNamed gSick0 ⟨0⟩ "Spark Generator Living Metal Test").id
  let spHaste := (handCardNamed gSick0 ⟨0⟩ "Turbo Racer Living Metal Test").id
  let gSick1 := Idle.settle (mustApply (mustApply gSick0 ⟨0⟩ (.cast spTruck)) ⟨0⟩ .pay) 20
  let gSick2 := Idle.settle (mustApply (mustApply gSick1 ⟨0⟩ (.cast spTap)) ⟨0⟩ .pay) 20
  let gSick3 := Idle.settle (mustApply (mustApply gSick2 ⟨0⟩ (.cast spHaste)) ⟨0⟩ .pay) 20
  let truckId := (namedPermanent gSick3 "Autobot Truck Living Metal Test").id
  let tapId := (namedPermanent gSick3 "Spark Generator Living Metal Test").id
  let hasteId := (namedPermanent gSick3 "Turbo Racer Living Metal Test").id
  let gSickAtk := skipToPending gSick3 .declareAttackers 40
  let sickOk :=
    gSick3.isCreature (gSick3.object! truckId) &&
    gSick3.hasSummoningSickness (gSick3.object! truckId) &&
    !gSickAtk.canAttack (gSickAtk.object! truckId) &&
    lmIsErr (gSick3.activateAbility ⟨0⟩ tapId 0) &&
    !gSick3.hasSummoningSickness (gSick3.object! hasteId) &&
    gSickAtk.canAttack (gSickAtk.object! hasteId)
  -- (ii) On P0's turn without summoning sickness: attacks uncrewed and deals 4 combat damage!
  let gAtk0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let aId := (namedPermanent gAtk0 "Autobot Truck Living Metal Test").id
  let gAtkBlk := lmAttackIntoBlockers gAtk0 #[aId]
  let gAtkDone := lmFinishCombat gAtkBlk #[]
  let attackUncrewedOk :=
    (gAtkDone.player ⟨1⟩).life == 16
  -- (iii) Flash Vehicle cast on P1's turn enters as a noncreature; on P0's immediately following
  -- turn it has NO summoning sickness (controlled continuously since start of P0's turn) and attacks!
  let gFl0 := lmEveryColor (lmNextMainOf (addToHand lmMain lmFlashVehicle ⟨0⟩) ⟨1⟩) ⟨0⟩ 6
  let gFlP0 := mustApply gFl0 ⟨1⟩ .pass
  let flSp := (handCardNamed gFlP0 ⟨0⟩ "Ambush Jet Living Metal Test").id
  let gFl1 := Idle.settle (mustApply (mustApply gFlP0 ⟨0⟩ (.cast flSp)) ⟨0⟩ .pay) 20
  let flId := (namedPermanent gFl1 "Ambush Jet Living Metal Test").id
  let gFlP0Turn := lmNextMainOf gFl1 ⟨0⟩
  let gFlAtk := skipToPending gFlP0Turn .declareAttackers 40
  let flashNoSickOk :=
    !gFl1.isCreature (gFl1.object! flId) &&
    gFlP0Turn.isCreature (gFlP0Turn.object! flId) &&
    !gFlP0Turn.hasSummoningSickness (gFlP0Turn.object! flId) &&
    gFlAtk.canAttack (gFlAtk.object! flId)
  -- (iv) On P1's turn: P0's Living metal Vehicle CANNOT block uncrewed, CAN block after Crew 2!
  let gBlk0 := lmNextMainOf
    (addPermanent (addPermanent (addPermanent lmMain lmCrewVehicle ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmVanilla33 ⟨1⟩ ⟨1⟩)
    ⟨1⟩
  let crewVId := (namedPermanent gBlk0 "Armored Rig Living Metal Test").id
  let pilotId := (namedPermanent gBlk0 "Vanilla Bear Living Metal Test").id
  let p1AtkId := (namedPermanent gBlk0 "Vanilla Centaur Living Metal Test").id
  let gBlkStep := lmAttackIntoBlockers gBlk0 #[p1AtkId] (defender := ⟨0⟩)
  let uncrewedCantBlock :=
    !gBlkStep.isCreature (gBlkStep.object! crewVId) &&
    !gBlkStep.canBlock (gBlkStep.object! crewVId) (gBlkStep.object! p1AtkId) &&
    lmIsErr (gBlkStep.declareBlockers ⟨0⟩ #[(crewVId, p1AtkId)])
  -- Crew it in Declare Attackers priority before Declare Blockers -> becomes 4/4 creature and kills 3/3!
  let gDa := skipToPending gBlk0 .declareAttackers 40
  let gDa2 := mustApply gDa ⟨1⟩ (.declareAttackers #[p1AtkId] (defender := some ⟨0⟩))
  let gDaP0 := mustApply gDa2 ⟨1⟩ .pass
  let gCrewed := Idle.settle (mustApply (mustApply gDaP0 ⟨0⟩ (.activate crewVId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gCrewedBlk := skipToPending gCrewed .declareBlockers 40
  let gCrewedDone := lmFinishCombat gCrewedBlk #[(crewVId, p1AtkId)]
  let crewedBlocksOk :=
    gCrewedBlk.isCreature (gCrewedBlk.object! crewVId) &&
    gCrewedBlk.canBlock (gCrewedBlk.object! crewVId) (gCrewedBlk.object! p1AtkId) &&
    onBattlefield gCrewedDone "Armored Rig Living Metal Test" &&
    !onBattlefield gCrewedDone "Vanilla Centaur Living Metal Test"
  sickOk && attackUncrewedOk && flashNoSickOk && uncrewedCantBlock && crewedBlocksOk

-- 2c. Targeting, Anthems, & LKI dies triggers on your turn vs. opponent's turn
#guard
  -- (i) Anthem buffs Living metal Vehicle to 5/4 on P0's turn; `Destroy target creature` legal on
  -- P0's turn and triggers `"Whenever a creature dies"` (LKI captures `.creature`)!
  let g0 := addToHand (addToHand (lmEveryColor
    (addPermanent (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCreatureAnthem ⟨0⟩ ⟨0⟩) lmCreatureDiesWatcher ⟨0⟩ ⟨0⟩)
    ⟨0⟩ 6) lmDestroyCreature ⟨0⟩) lmDestroyArtifact ⟨0⟩
  let vId := (namedPermanent g0 "Autobot Truck Living Metal Test").id
  let mSp := (handCardNamed g0 ⟨0⟩ "Murder Living Metal Test").id
  let anthemOk := g0.power (g0.object! vId) == 5 && g0.toughness (g0.object! vId) == 4
  let gKilledOwn := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mSp)) ⟨0⟩ (.target (.permanent vId))) ⟨0⟩ .pay) 20
  let murderOwnTurnOk :=
    !onBattlefield gKilledOwn "Autobot Truck Living Metal Test" &&
    (gKilledOwn.player ⟨0⟩).life == 22
  -- (ii) On P1's turn: `Destroy target creature` CANNOT target P0's Living metal Vehicle, while
  -- `Destroy target artifact` CAN destroy it and does NOT trigger `"Whenever a creature dies"`!
  let gP1Base := lmNextMainOf
    (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCreatureDiesWatcher ⟨0⟩ ⟨0⟩) ⟨1⟩
  let gP1 := addToHand (addToHand (lmEveryColor gP1Base ⟨1⟩ 6) lmDestroyCreature ⟨1⟩) lmDestroyArtifact ⟨1⟩
  let vP1Id := (namedPermanent gP1 "Autobot Truck Living Metal Test").id
  let mP1Sp := (handCardNamed gP1 ⟨1⟩ "Murder Living Metal Test").id
  let sP1Sp := (handCardNamed gP1 ⟨1⟩ "Shatter Living Metal Test").id
  -- With no other creature on the battlefield, Murder cannot even be cast (CR 601.2c);
  -- and even with another legal creature target present, the Vehicle cannot be targeted!
  let gP1WithBear := addPermanent gP1 lmVanilla22 ⟨0⟩ ⟨0⟩
  let gP1PropM := mustApply gP1WithBear ⟨1⟩ (.cast mP1Sp)
  let murderIllegalOppTurn :=
    lmIsErr (gP1.apply ⟨1⟩ (.cast mP1Sp)) &&
    lmIsErr (gP1PropM.apply ⟨1⟩ (.target (.permanent vP1Id)))
  let gShattered := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sP1Sp)) ⟨1⟩ (.target (.permanent vP1Id))) ⟨1⟩ .pay) 20
  let shatterNoCreatureDiesOk :=
    !onBattlefield gShattered "Autobot Truck Living Metal Test" &&
    (gShattered.player ⟨0⟩).life == 20
  anthemOk && murderOwnTurnOk && murderIllegalOppTurn && shatterNoCreatureDiesOk

/-! ### 3. Non-Vehicle Permanents, Attachments, SBAs (CR 704.5f/m/n/p), & Non-Battlefield Zones (CR 113.6) -/

-- 3a. Non-artifact permanents (`Enchantment` with Living metal -> adds BOTH `.artifact` & `.creature`,
-- dies to CR 704.5f at 0/0 per CR 208.5 without buff, survives with anthem or on opponent's turn) and
-- deduplication on `Artifact Creature` with Living metal
#guard
  -- (i) Plain Enchantment with Living metal + Anthem on P0's turn -> Enchantment Artifact Creature (1/1)
  let gEn0 := addPermanent (addPermanent lmMain lmEnchantment ⟨0⟩ ⟨0⟩) lmCreatureAnthem ⟨0⟩ ⟨0⟩
  let enId := (namedPermanent gEn0 "Living Relic Living Metal Test").id
  let gEnP1 := lmNextMainOf gEn0 ⟨1⟩
  let enchTypesOk :=
    gEn0.isEnchantment (gEn0.object! enId) &&
    gEn0.isArtifact (gEn0.object! enId) &&
    gEn0.isCreature (gEn0.object! enId) &&
    gEn0.power (gEn0.object! enId) == 1 && gEn0.toughness (gEn0.object! enId) == 1 &&
    -- On P1's turn: reverts to plain Enchantment (neither artifact nor creature!)
    gEnP1.isEnchantment (gEnP1.object! enId) &&
    !gEnP1.isArtifact (gEnP1.object! enId) &&
    !gEnP1.isCreature (gEnP1.object! enId)
  -- (ii) Unbuffed Enchantment with Living metal has 0/0 P/T on P0's turn -> dies to CR 704.5f SBA!
  -- On P1's turn it is NOT a creature so it survives SBA checks until P0's turn begins!
  let gDie0 := addPermanent (lmNextMainOf lmMain ⟨1⟩) lmEnchantment ⟨0⟩ ⟨0⟩
  let gDieP1 := Idle.settle (gDie0.checkSBA) 10
  let gDieP0 := lmNextMainOf gDieP1 ⟨0⟩
  let zeroToughnessSbaOk :=
    onBattlefield gDieP1 "Living Relic Living Metal Test" &&
    !onBattlefield gDieP0 "Living Relic Living Metal Test"
  -- (iii) Already an `Artifact Creature` with Living metal -> `types` has no duplicate entries!
  let gAc := addPermanent lmMain lmArtifactCreature ⟨0⟩ ⟨0⟩
  let acId := (namedPermanent gAc "Living Automaton Living Metal Test").id
  let acTypes := gAc.types (gAc.object! acId)
  let dedupOk :=
    acTypes.size == 2 && acTypes.contains .artifact && acTypes.contains .creature
  enchTypesOk && zeroToughnessSbaOk && dedupOk

-- 3b. Attachment SBAs across turn boundaries (CR 704.5m / 704.5n / 704.5p / 301.5c / 303.4d)
#guard
  -- (i) `Enchant creature` Aura & Equipment attached to Living metal Vehicle on P0's turn:
  -- both stay attached during P0's turn, then on P1's turn (upkeep SBA check) the Aura goes to
  -- graveyard (CR 704.5m) and the Equipment becomes unattached (CR 704.5n)!
  let gAtt0 := addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmPlainEquip ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent gAtt0 "Autobot Truck Living Metal Test").id
  let eqId := (namedPermanent gAtt0 "Short Sword Living Metal Test").id
  let gAtt1 := addAttachedAura gAtt0 lmCreatureAura (gAtt0.object! vId) ⟨0⟩ ⟨0⟩
  let gAtt2 := Idle.settle (mustApply (mustApply (mustApply (lmEveryColor gAtt1 ⟨0⟩ 4) ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent vId))) ⟨0⟩ .pay) 20
  let gAttSbaP0 := Idle.settle gAtt2.checkSBA 10
  let gAttP1 := lmNextMainOf gAttSbaP0 ⟨1⟩
  let hostSbaOk :=
    onBattlefield gAttSbaP0 "Holy Strength Living Metal Test" &&
    (gAttSbaP0.object! eqId).attachedTo == some vId &&
    gAttSbaP0.power (gAttSbaP0.object! vId) == 6 && gAttSbaP0.toughness (gAttSbaP0.object! vId) == 6 &&
    -- On P1's turn: Aura fell to graveyard, Equipment unattached!
    !onBattlefield gAttP1 "Holy Strength Living Metal Test" &&
    (gAttP1.object! eqId).attachedTo == none
  -- (ii) `Artifact — Equipment` with Living metal & `Enchantment — Aura` with Living metal
  -- attached to a creature on P1's turn: on P0's turn both become creatures, so Equipment
  -- unattaches (CR 301.5c / 704.5p) and Aura unattaches & goes to graveyard (CR 303.4d / 704.5p / 704.5m)!
  let gRev0 := addPermanent (addPermanent (addPermanent (lmNextMainOf lmMain ⟨1⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmEquipmentWithLm ⟨0⟩ ⟨0⟩) lmCreatureAnthem ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gRev0 "Vanilla Bear Living Metal Test").id
  let lmEqId := (namedPermanent gRev0 "Sentient Blade Living Metal Test").id
  let gRev1 :=
    let gA := addAttachedAura gRev0 lmAuraWithLm (gRev0.object! bearId) ⟨0⟩ ⟨0⟩
    gA.attachSourceTo (gA.object! lmEqId) (gA.object! bearId)
  let gRevP1 := Idle.settle gRev1.checkSBA 10
  let gRevP0 := lmNextMainOf gRevP1 ⟨0⟩
  let attSelfLmSbaOk :=
    onBattlefield gRevP1 "Sentient Blessing Living Metal Test" &&
    (gRevP1.object! lmEqId).attachedTo == some bearId &&
    -- On P0's turn: Sentient Blade is now an artifact creature -> unattached (stays on battlefield);
    -- Sentient Blessing is now an artifact enchantment creature -> unattached & sent to graveyard!
    onBattlefield gRevP0 "Sentient Blade Living Metal Test" &&
    gRevP0.isCreature (gRevP0.object! lmEqId) &&
    (gRevP0.object! lmEqId).attachedTo == none &&
    !onBattlefield gRevP0 "Sentient Blessing Living Metal Test"
  hostSbaOk && attSelfLmSbaOk

-- 3c. Non-battlefield zones (CR 113.6): hand, library, graveyard, exile, and stack
#guard
  let gZ0 :=
    insertObject
      (insertObject
        (insertObject
          (addToHand lmMain lmTruck ⟨0⟩)
          lmTruck ⟨0⟩ (.library ⟨0⟩))
        lmTruck ⟨0⟩ (.graveyard ⟨0⟩))
      lmTruck ⟨0⟩ .exile
  let hObj := (gZ0.handObjects ⟨0⟩).find? (·.name == "Autobot Truck Living Metal Test") |>.get!
  let lObj := (gZ0.zoneObjects .library).find? (fun o => o.owner == ⟨0⟩ && o.name == "Autobot Truck Living Metal Test") |>.get!
  let gyObj := (gZ0.zoneObjects .graveyard).find? (fun o => o.owner == ⟨0⟩ && o.name == "Autobot Truck Living Metal Test") |>.get!
  let exObj := (gZ0.zoneObjects .exile).find? (·.name == "Autobot Truck Living Metal Test") |>.get!
  let offBfTypesOk :=
    gZ0.activePlayer == ⟨0⟩ &&
    !gZ0.isCreature hObj && gZ0.isArtifact hObj &&
    !gZ0.isCreature lObj && gZ0.isArtifact lObj &&
    !gZ0.isCreature gyObj && gZ0.isArtifact gyObj &&
    !gZ0.isCreature exObj && gZ0.isArtifact exObj
  -- On the stack during P0's turn: NOT a creature spell -> Prowess triggers, Beast Whisperer does
  -- NOT trigger, Essence Scatter CANNOT target it, Negate CAN target and counter it!
  let gStk0 := addToHand (addToHand (addToHand
    (lmEveryColor (lmEveryColor
      (addPermanent (addPermanent lmMain lmProwessMonk ⟨0⟩ ⟨0⟩) lmCastCreatureWatcher ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 6) ⟨1⟩ 6)
    lmTruck ⟨0⟩) lmCounterCreature ⟨1⟩) lmCounterNoncreature ⟨1⟩
  let monkId := (namedPermanent gStk0 "Prowess Monk Living Metal Test").id
  let truckHId := (handCardNamed gStk0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let gStkCast := mustApply (mustApply gStk0 ⟨0⟩ (.cast truckHId)) ⟨0⟩ .pay
  -- Drain Prowess trigger to stack, pass priority to P1 with truck still on stack
  let gStkOnStack := mustApply gStkCast ⟨0⟩ .pass
  let stackTruckId := (gStkOnStack.stack.find? fun e => (gStkOnStack.object! e.objectId).name == "Autobot Truck Living Metal Test").get!.objectId
  let esSp := (handCardNamed gStkOnStack ⟨1⟩ "Essence Scatter Living Metal Test").id
  let negSp := (handCardNamed gStkOnStack ⟨1⟩ "Negate Living Metal Test").id
  let gNegDone := Idle.settle (mustApply (mustApply (mustApply gStkOnStack ⟨1⟩ (.cast negSp)) ⟨1⟩ (.target (.card stackTruckId))) ⟨1⟩ .pay) 30
  let stackOk :=
    !gStkOnStack.isCreature (gStkOnStack.object! stackTruckId) &&
    gStkOnStack.isArtifact (gStkOnStack.object! stackTruckId) &&
    -- Essence Scatter cannot even be cast (no creature spell on the stack, CR 601.2c)!
    lmIsErr (gStkOnStack.apply ⟨1⟩ (.cast esSp)) &&
    -- Negate countered it; Prowess triggered (+1/+1 -> 2/3) while Beast Whisperer did NOT (life stays 20)!
    !onBattlefield gNegDone "Autobot Truck Living Metal Test" &&
    gNegDone.power (gNegDone.object! monkId) == 2 &&
    (gNegDone.player ⟨0⟩).life == 20
  -- Graveyard: Raise Dead ("Return target creature card from your graveyard to your hand") CANNOT
  -- target it (neither alone nor alongside another creature card in the graveyard)!
  let gGy0 := addToHand (lmEveryColor gZ0 ⟨0⟩ 4) lmRaiseDead ⟨0⟩
  let rdSp := (handCardNamed gGy0 ⟨0⟩ "Raise Dead Living Metal Test").id
  let gGyWithBear := insertObject gGy0 lmVanilla22 ⟨0⟩ (.graveyard ⟨0⟩)
  let gyTargetIllegal :=
    lmIsErr (gGy0.apply ⟨0⟩ (.cast rdSp)) &&
    lmIsErr ((mustApply gGyWithBear ⟨0⟩ (.cast rdSp)).apply ⟨0⟩ (.target (.card gyObj.id)))
  offBfTypesOk && stackOk && gyTargetIllegal

/-! ### 4. Control Changes, CR 614.12 ETB Lookahead, Clones, Morph, DFCs, & Phasing -/

-- 4a. Mid-turn control changes (CR 613.1b → 613.1d / CR 506.4)
#guard
  -- (i) P0's turn: P0 attacks with Living metal Vehicle -> P1 steals it at instant speed ->
  -- immediately ceases to be a creature (it's not P1's turn!) and is removed from combat (CR 506.4)!
  let g0 := addToHand (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmStealArtifactInstant ⟨1⟩
  let vId := (namedPermanent g0 "Autobot Truck Living Metal Test").id
  let gDa := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gDa ⟨0⟩ (.declareAttackers #[vId] (defender := some ⟨1⟩))
  let gP1Prio := lmEveryColor (mustApply gAtk ⟨0⟩ .pass) ⟨1⟩ 6
  let stealSp := (handCardNamed gP1Prio ⟨1⟩ "Hijack Core Living Metal Test").id
  let gStolen := Idle.settle (mustApply (mustApply (mustApply gP1Prio ⟨1⟩ (.cast stealSp)) ⟨1⟩ (.target (.permanent vId))) ⟨1⟩ .pay) 20
  let stolenOnP0TurnOk :=
    gStolen.controlledBy (gStolen.object! vId) ⟨1⟩ &&
    !gStolen.isCreature (gStolen.object! vId) &&
    !(gStolen.object! vId).status.attacking
  -- (ii) P1's turn: P0's Living metal Vehicle is NOT a creature -> P1 steals it with Haste ->
  -- immediately becomes a 4/3 artifact creature under P1's control and attacks P0 for 4!
  let gP1Base := lmNextMainOf (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) ⟨1⟩
  let gP1 := addToHand (lmEveryColor gP1Base ⟨1⟩ 6) lmStealArtifactHaste ⟨1⟩
  let vP1Id := (namedPermanent gP1 "Autobot Truck Living Metal Test").id
  let trSp := (handCardNamed gP1 ⟨1⟩ "Treason Core Living Metal Test").id
  let gP1Stolen := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast trSp)) ⟨1⟩ (.target (.permanent vP1Id))) ⟨1⟩ .pay) 20
  let gP1Combat := lmFinishCombat (lmAttackIntoBlockers gP1Stolen #[vP1Id] (defender := ⟨0⟩)) #[]
  let stolenOnP1TurnOk :=
    !gP1.isCreature (gP1.object! vP1Id) &&
    gP1Stolen.controlledBy (gP1Stolen.object! vP1Id) ⟨1⟩ &&
    gP1Stolen.isCreature (gP1Stolen.object! vP1Id) &&
    (gP1Combat.player ⟨0⟩).life == 16
  stolenOnP0TurnOk && stolenOnP1TurnOk

-- 4b. CR 614.12 ETB lookahead & CR 616.1c Clone copying a Living metal Vehicle
#guard
  -- (i) Entering during P0's turn: sees Living metal -> enters as an artifact creature -> gets
  -- `+1/+1` counter from Rhythm Forge AND triggers Soul Warden (+1 life)!
  let gEtbP0 := addToHand (lmEveryColor
    (addPermanent (addPermanent lmMain lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) lmCreatureEtbWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    lmTruck ⟨0⟩
  let spP0 := (handCardNamed gEtbP0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let gEtbP0Done := Idle.settle (mustApply (mustApply gEtbP0 ⟨0⟩ (.cast spP0)) ⟨0⟩ .pay) 30
  let vP0Id := (namedPermanent gEtbP0Done "Autobot Truck Living Metal Test").id
  let etbP0Ok :=
    gEtbP0Done.isCreature (gEtbP0Done.object! vP0Id) &&
    (gEtbP0Done.object! vP0Id).status.counterCount .plusOnePlusOne == 1 &&
    (gEtbP0Done.player ⟨0⟩).life == 21
  -- (ii) Entering during P1's turn (via Flash): NOT a creature as it enters -> 0 `+1/+1` counters
  -- and Soul Warden does NOT trigger!
  let gEtbP1Base := lmEveryColor (lmNextMainOf
    (addToHand
      (addPermanent (addPermanent lmMain lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) lmCreatureEtbWatcher ⟨0⟩ ⟨0⟩)
      lmFlashVehicle ⟨0⟩) ⟨1⟩) ⟨0⟩ 6
  let gEtbP1P0 := mustApply gEtbP1Base ⟨1⟩ .pass
  let spP1 := (handCardNamed gEtbP1P0 ⟨0⟩ "Ambush Jet Living Metal Test").id
  let gEtbP1Done := Idle.settle (mustApply (mustApply gEtbP1P0 ⟨0⟩ (.cast spP1)) ⟨0⟩ .pay) 30
  let vP1Id := (namedPermanent gEtbP1Done "Ambush Jet Living Metal Test").id
  let etbP1Ok :=
    !gEtbP1Done.isCreature (gEtbP1Done.object! vP1Id) &&
    (gEtbP1Done.object! vP1Id).status.counterCount .plusOnePlusOne == 0 &&
    (gEtbP1Done.player ⟨0⟩).life == 20
  -- (iii) CR 614.12 + Dress Down: entering on P0's turn while Dress Down ("Creatures lose all
  -- abilities") is on the battlefield STILL enters as an artifact creature (Layer 4 runs before
  -- Layer 6 per CR 613.1d/f/6), getting Rhythm Forge's `+1/+1` counter and triggering an
  -- Enchantment ETB watcher (while Dress Down removes `hasLivingMetal` in Layer 6)!
  let gDdEtb0 := addToHand (lmEveryColor
    (addPermanent (addPermanent (addPermanent lmMain lmDressDown ⟨1⟩ ⟨1⟩) lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) lmEnchantmentEtbWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    lmTruck ⟨0⟩
  let spDdEtb := (handCardNamed gDdEtb0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let gDdEtbDone := Idle.settle (mustApply (mustApply gDdEtb0 ⟨0⟩ (.cast spDdEtb)) ⟨0⟩ .pay) 30
  let vDdEtbId := (namedPermanent gDdEtbDone "Autobot Truck Living Metal Test").id
  let etbDressDownOk :=
    gDdEtbDone.isCreature (gDdEtbDone.object! vDdEtbId) &&
    !gDdEtbDone.hasLivingMetal (gDdEtbDone.object! vDdEtbId) &&
    (gDdEtbDone.object! vDdEtbId).status.counterCount .plusOnePlusOne == 1 &&
    (gDdEtbDone.player ⟨0⟩).life == 21
  -- (iv) Clone (CR 616.1c before 616.1e) copying a Living metal Vehicle during P0's turn:
  -- inherits Living metal -> enters as an artifact creature with `+1/+1` counter, then ceases to
  -- be a creature on P1's turn!
  let gCl0 := addToHand (lmEveryColor
    (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    lmClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Autobot Truck Living Metal Test").id
  let clSp := (handCardNamed gCl0 ⟨0⟩ "Chrome Clone Living Metal Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clSp)) ⟨0⟩ .pay
  let gClPass := mustApply (mustApply gClCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClChosen :=
    match gClPass.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some rid => Idle.settle (mustApply gClPass p (.chooseReplacement rid)) 30
      | none => Idle.settle gClPass 30
    | _ => Idle.settle gClPass 30
  let cloneObj? := gClChosen.battlefield.find? fun o => o.id != origId && gClChosen.name o == "Autobot Truck Living Metal Test"
  let gClP1 := lmNextMainOf gClChosen ⟨1⟩
  let cloneOk :=
    match cloneObj? with
    | some cl =>
      gClChosen.isCreature cl &&
      gClChosen.hasLivingMetal cl &&
      cl.status.counterCount .plusOnePlusOne == 1 &&
      !gClP1.isCreature (gClP1.object! cl.id) &&
      gClP1.isArtifact (gClP1.object! cl.id)
    | none => false
  etbP0Ok && etbP1Ok && etbDressDownOk && cloneOk

-- 4c. Face-down Morph masking (CR 708.2 / 708.8 / 116.2b / 506.4 / 509.1h),
-- Transforming DFCs (CR 701.27a / 712.15), and Phasing out (CR 702.26b)
#guard
  -- (i) Face-down Morph on P1's turn: 2/2 colorless creature without Living metal -> CAN block!
  -- Turning face up via CR 116.2b during Declare Blockers on P1's turn turns it into a noncreature
  -- Artifact — Vehicle -> CR 506.4 removes it from combat while attacker stays blocked (CR 509.1h)!
  let gM0 := lmNextMainOf (addPermanent (addPermanent lmMain lmMorphVehicle ⟨0⟩ ⟨0⟩) lmVanilla33 ⟨1⟩ ⟨1⟩) ⟨1⟩
  let mId := (namedPermanent gM0 "Disguised Truck Living Metal Test").id
  let atkId := (namedPermanent gM0 "Vanilla Centaur Living Metal Test").id
  let gMFd := setFaceDown gM0 mId true
  let gMBlk := lmAttackIntoBlockers gMFd #[atkId] (defender := ⟨0⟩)
  let gMBlocked := mustApply gMBlk ⟨0⟩ (.declareBlockers #[(mId, atkId)])
  let gMP0Prio := lmEveryColor (mustApply gMBlocked ⟨1⟩ .pass) ⟨0⟩ 6
  let gMTurnedOpp := Idle.settle (mustApply (mustApply gMP0Prio ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gMDone := skipTo gMTurnedOpp .postcombatMain 60
  let morphOppTurnOk :=
    gMFd.isCreature (gMFd.object! mId) &&
    !gMFd.hasLivingMetal (gMFd.object! mId) &&
    !(gMTurnedOpp.object! mId).status.faceDown &&
    !gMTurnedOpp.isCreature (gMTurnedOpp.object! mId) &&
    (gMTurnedOpp.object! mId).status.blocking.isEmpty &&
    -- Attacker stayed blocked (CR 509.1h) so P0 took 0 combat damage and Vehicle survived!
    (gMDone.player ⟨0⟩).life == 20 &&
    onBattlefield gMDone "Disguised Truck Living Metal Test"
  -- (ii) Face-down Morph turned face up during P0's turn -> stays an artifact creature (4/3)!
  let gMP0Base := addPermanent lmMain lmMorphVehicle ⟨0⟩ ⟨0⟩
  let mP0Id := (namedPermanent gMP0Base "Disguised Truck Living Metal Test").id
  let gMP00 := lmEveryColor (setFaceDown gMP0Base mP0Id true) ⟨0⟩ 6
  let gMP0Up := Idle.settle (mustApply (mustApply gMP00 ⟨0⟩ (.activate mP0Id 0)) ⟨0⟩ .pay) 20
  let morphOwnTurnOk :=
    !(gMP0Up.object! mP0Id).status.faceDown &&
    gMP0Up.isCreature (gMP0Up.object! mP0Id) &&
    gMP0Up.isArtifact (gMP0Up.object! mP0Id) &&
    gMP0Up.power (gMP0Up.object! mP0Id) == 4 && gMP0Up.toughness (gMP0Up.object! mP0Id) == 3
  -- (iii) Transforming DFC (CR 701.27a / 712.15):
  -- Front face (Robot 3/3 creature) -> creature on both turns;
  -- Back face (Vehicle 5/4 with Living metal) -> artifact creature on P0's turn, noncreature on P1's turn!
  let gDfc0 := addPermanent lmMain lmDfcBot ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Heroic Bot DFC Living Metal Test").id
  let gDfcBackP0 := gDfc0.transformPermanent ⟨0⟩ (some dfcId)
  let gDfcBackP1 := lmNextMainOf gDfcBackP0 ⟨1⟩
  let gDfcFrontP1 := gDfcBackP1.transformPermanent ⟨0⟩ (some dfcId)
  let dfcOk :=
    gDfc0.isCreature (gDfc0.object! dfcId) && !gDfc0.hasLivingMetal (gDfc0.object! dfcId) &&
    gDfcBackP0.isCreature (gDfcBackP0.object! dfcId) &&
    gDfcBackP0.hasLivingMetal (gDfcBackP0.object! dfcId) &&
    gDfcBackP0.power (gDfcBackP0.object! dfcId) == 5 &&
    !gDfcBackP1.isCreature (gDfcBackP1.object! dfcId) &&
    gDfcFrontP1.isCreature (gDfcFrontP1.object! dfcId) &&
    gDfcFrontP1.power (gDfcFrontP1.object! dfcId) == 3
  -- (iv) Phasing out (CR 702.26b): phased-out Living metal Vehicle is treated as though it doesn't exist!
  let gPh0 := addToHand (lmEveryColor (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) lmPhaseOutSpell ⟨0⟩
  let phVId := (namedPermanent gPh0 "Autobot Truck Living Metal Test").id
  let phSp := (handCardNamed gPh0 ⟨0⟩ "Vanish Core Living Metal Test").id
  let gPh1 := Idle.settle (mustApply (mustApply (mustApply gPh0 ⟨0⟩ (.cast phSp)) ⟨0⟩ (.target (.permanent phVId))) ⟨0⟩ .pay) 20
  let phasingOk :=
    (gPh1.object! phVId).status.phasedOut &&
    !onBattlefield gPh1 "Autobot Truck Living Metal Test"
  morphOppTurnOk && morphOwnTurnOk && dfcOk && phasingOk

/-! ### 5. CR 613 Layers 1a/3/4/6/7, CR 305.7, CR 613.6, Multiplayer, & `replayEvents` -/

-- 5a. Layer 1a copy, Layer 3 text-change immunity, Layer 4 CR 613.8 dependencies, CR 613.7
-- timestamps, and CR 305.7 (*Blood Moon* & *Song of the Dryads*)
#guard
  -- (i) Layer 1a continuous copy effect (`LayerEffect.copy`):
  -- copying Living metal Vehicle -> applies Living metal in Layer 4 on P0's turn, noncreature on P1's turn;
  -- conversely, a Living metal Vehicle copying a plain Vehicle loses Living metal in Layer 1a -> noncreature on P0's turn!
  let gCp0 := addPermanent (addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩) lmTruck ⟨0⟩ ⟨0⟩
  let cpId := (namedPermanent gCp0 "Plain Wagon Living Metal Test").id
  let cpLoseId := (namedPermanent gCp0 "Autobot Truck Living Metal Test").id
  let gCp1 := (gCp0.createEffect (.layered (.objects #[cpId]) (.copy lmTruck) .indefinite)).createEffect
    (.layered (.objects #[cpLoseId]) (.copy lmPlainVehicle) .indefinite)
  let gCpP1 := lmNextMainOf gCp1 ⟨1⟩
  let copyL1Ok :=
    gCp1.isCreature (gCp1.object! cpId) && gCp1.hasLivingMetal (gCp1.object! cpId) &&
    !gCpP1.isCreature (gCpP1.object! cpId) && gCpP1.isArtifact (gCpP1.object! cpId) &&
    !gCp1.isCreature (gCp1.object! cpLoseId) && !gCp1.hasLivingMetal (gCp1.object! cpLoseId)
  -- (ii) Layer 3 text-change immunity (CR 612.2)
  let gTc0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Autobot Truck Living Metal Test").id
  let gTc1 := (gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .red .blue)) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tcId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let textChangeOk :=
    gTc1.isCreature (gTc1.object! tcId) && gTc1.hasLivingMetal (gTc1.object! tcId)
  -- (iii) Layer 4 CR 613.8 dependency: earlier-timestamp `"Creatures you control are Dragons in
  -- addition to their other types"` depends on Living metal -> applies AFTER Living metal ->
  -- Vehicle is a Dragon on P0's turn and NOT a Dragon on P1's turn!
  let gDep0 := addPermanent (addPermanent lmMain lmDragonsLord ⟨0⟩ ⟨0⟩) lmTruck ⟨0⟩ ⟨0⟩
  let depVId := (namedPermanent gDep0 "Autobot Truck Living Metal Test").id
  let gDepP1 := lmNextMainOf gDep0 ⟨1⟩
  let depL4Ok :=
    gDep0.isCreature (gDep0.object! depVId) &&
    gDep0.hasSubtype (gDep0.object! depVId) .dragon &&
    gDep0.hasSubtype (gDep0.object! depVId) .vehicle &&
    !gDepP1.isCreature (gDepP1.object! depVId) &&
    !gDepP1.hasSubtype (gDepP1.object! depVId) .dragon
  -- (iv) Layer 4 CR 613.7 timestamp ordering:
  -- Later-timestamp `.types .set #[.artifact]` overwrites Living metal -> NOT a creature!
  let gTs0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let tsId := (namedPermanent gTs0 "Autobot Truck Living Metal Test").id
  let gTsLater := gTs0.createEffect
    (.layered (.objects #[tsId]) (.types .set #[.artifact] #[.treasure] #[] #[] #[] #[] false) .untilEndOfTurn)
  -- Earlier-timestamp `.types .set #[.enchantment]` before Living metal enters -> Living metal's
  -- later entry timestamp adds `.artifact` & `.creature` on top during P0's turn!
  let gTsEar0 := lmMain.createEffect
    (.layered (.permanentsOfSubtype ⟨0⟩ .vehicle) (.types .set #[.enchantment] #[] #[] #[] #[] #[] false) .indefinite)
  let gTsEar1 := addPermanent gTsEar0 lmTruck ⟨0⟩ ⟨0⟩
  let tsEarId := (namedPermanent gTsEar1 "Autobot Truck Living Metal Test").id
  let tsL4Ok :=
    !gTsLater.isCreature (gTsLater.object! tsId) &&
    gTsLater.isArtifact (gTsLater.object! tsId) &&
    gTsEar1.isEnchantment (gTsEar1.object! tsEarId) &&
    gTsEar1.isArtifact (gTsEar1.object! tsEarId) &&
    gTsEar1.isCreature (gTsEar1.object! tsEarId)
  -- (v) CR 305.7 *Blood Moon* + Nonbasic Land with Living metal -> strips printed abilities in
  -- Layer 4 -> Mountain, NOT an artifact creature even on P0's turn!
  let gBm0 := addPermanent (addPermanent lmMain lmBloodMoon ⟨1⟩ ⟨1⟩) lmLand ⟨0⟩ ⟨0⟩
  let bmLId := (namedPermanent gBm0 "Cybertron Outpost Living Metal Test").id
  -- (vi) CR 305.7 *Song of the Dryads* enchanting Living metal Vehicle (T2 > T1) -> colorless
  -- Forest land, NOT an artifact creature, and loses Living metal in Layer 6!
  let gSd0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let sdVId := (namedPermanent gSd0 "Autobot Truck Living Metal Test").id
  let gSd1 := addAttachedAura gSd0 lmSongOfDryads (gSd0.object! sdVId) ⟨1⟩ ⟨1⟩
  let cr3057Ok :=
    gBm0.isLand (gBm0.object! bmLId) &&
    gBm0.hasSubtype (gBm0.object! bmLId) .mountain &&
    !gBm0.isCreature (gBm0.object! bmLId) &&
    !gBm0.isArtifact (gBm0.object! bmLId) &&
    !gBm0.hasLivingMetal (gBm0.object! bmLId) &&
    gSd1.isLand (gSd1.object! sdVId) &&
    gSd1.hasSubtype (gSd1.object! sdVId) .forest &&
    !gSd1.isCreature (gSd1.object! sdVId) &&
    !gSd1.isArtifact (gSd1.object! sdVId) &&
    !gSd1.hasLivingMetal (gSd1.object! sdVId)
  copyL1Ok && textChangeOk && depL4Ok && tsL4Ok && cr3057Ok

-- 5b-i. CR 613.1d / 613.1f / 613.6 Layer 6 removal (*Dress Down* / `loseAllAbilities` /
-- `loseKeywords` / `cantHaveKeywords`): removes `hasLivingMetal` in Layer 6 while Living metal's
-- Layer 4 effect STILL keeps the Vehicle an artifact creature during controller's turn!
#guard
  let gDd0 := addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmDressDown ⟨1⟩ ⟨1⟩
  let ddVId := (namedPermanent gDd0 "Autobot Truck Living Metal Test").id
  let gDdP1 := lmNextMainOf gDd0 ⟨1⟩
  let gLk0 := addToHand (lmEveryColor (addPermanent lmMain lmHasteVehicle ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) lmLoseLivingMetal ⟨0⟩
  let lkVId := (namedPermanent gLk0 "Turbo Racer Living Metal Test").id
  let lkSp := (handCardNamed gLk0 ⟨0⟩ "Dampen Spark Living Metal Test").id
  let gLk1 := Idle.settle (mustApply (mustApply (mustApply gLk0 ⟨0⟩ (.cast lkSp)) ⟨0⟩ (.target (.permanent lkVId))) ⟨0⟩ .pay) 20
  let gCh0 := addPermanent (addPermanent lmMain lmDuplicate ⟨0⟩ ⟨0⟩) lmCantHaveLivingMetal ⟨1⟩ ⟨1⟩
  let chVId := (namedPermanent gCh0 "Twin Core Living Metal Test").id
  let gArtLossP1 := lmNextMainOf (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmArtifactsLoseAll ⟨1⟩ ⟨1⟩) ⟨1⟩
  let artLossVId := (namedPermanent gArtLossP1 "Autobot Truck Living Metal Test").id
  let ddOk :=
    gDd0.isCreature (gDd0.object! ddVId) &&
    gDd0.isArtifact (gDd0.object! ddVId) &&
    !gDd0.hasLivingMetal (gDd0.object! ddVId) &&
    !gDdP1.isCreature (gDdP1.object! ddVId) &&
    gDdP1.hasLivingMetal (gDdP1.object! ddVId)
  let lkOk :=
    gLk1.isCreature (gLk1.object! lkVId) &&
    gLk1.hasHaste (gLk1.object! lkVId) &&
    !gLk1.hasLivingMetal (gLk1.object! lkVId)
  let chOk :=
    gCh0.isCreature (gCh0.object! chVId) &&
    !gCh0.hasLivingMetal (gCh0.object! chVId)
  let artLossOk :=
    !gArtLossP1.isCreature (gArtLossP1.object! artLossVId) &&
    !gArtLossP1.hasLivingMetal (gArtLossP1.object! artLossVId)
  ddOk && lkOk && chOk && artLossOk

-- 5b-ii. CR 613.1d / 613.1f / 613.6 Layer 6 grants (global, Aura, Equipment, Emblem, temporary,
-- `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup CR 702.165):
-- grant `Keyword.livingMetal` in Layer 6 WITHOUT retroactively applying in Layer 4!
#guard
  let gGl := addPermanent (addPermanent lmMain lmGlobalLord ⟨0⟩ ⟨0⟩) lmPlainVehicle ⟨0⟩ ⟨0⟩
  let glVId := (namedPermanent gGl "Plain Wagon Living Metal Test").id
  let gAu0 := addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩
  let auVId := (namedPermanent gAu0 "Plain Wagon Living Metal Test").id
  let gAu1 := addAttachedAura gAu0 lmAuraGrant (gAu0.object! auVId) ⟨0⟩ ⟨0⟩
  let gEq0 := addPermanent (addPermanent lmMain lmVanilla22 ⟨0⟩ ⟨0⟩) lmEquipmentGrant ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Living Metal Test").id
  let eqHId := (namedPermanent gEq0 "Allspark Harness Living Metal Test").id
  let gEq1 := gEq0.attachSourceTo (gEq0.object! eqHId) (gEq0.object! eqBearId)
  let lmEmblem : CardDef :=
    { name := "Living Metal Emblem"
      staticAbilities := #[.continuous none
        { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
        (.grantKeywords #[Keyword.livingMetal])] }
  let gEmb0 := insertObject (addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩) lmEmblem ⟨0⟩ .command (some ⟨0⟩)
  let embVId := (namedPermanent gEmb0 "Plain Wagon Living Metal Test").id
  let gTmp0 := addToHand (lmEveryColor (addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) lmTempGrant ⟨0⟩
  let tmpVId := (namedPermanent gTmp0 "Plain Wagon Living Metal Test").id
  let tmpSp := (handCardNamed gTmp0 ⟨0⟩ "Spark Surge Living Metal Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSp)) ⟨0⟩ (.target (.permanent tmpVId))) ⟨0⟩ .pay) 20
  let gMsBase := addToHand (addPermanent lmMain lmMaxSpeedCard ⟨0⟩ ⟨0⟩) lmMaxSpeedCard ⟨0⟩
  let gMs3 := gMsBase.record (GameEvent.speedSet gMsBase.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs0 := gMsBase.record (GameEvent.speedSet gMsBase.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let msBfId := (namedPermanent gMs0 "Overdrive Chassis Living Metal Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Overdrive Chassis Living Metal Test").id
  let gSol0 := addPermanent (addPermanent lmMain lmSolvedCase ⟨0⟩ ⟨0⟩) lmPlainVehicle ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Living Chassis Test").id
  let solVId := (namedPermanent gSol0 "Plain Wagon Living Metal Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let gInf0 := addPermanent lmMain lmInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Matrix Core Living Metal Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gBk0 := addToHand (lmEveryColor (addPermanent lmMain lmVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) lmBackupCard ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Living Metal Test").id
  let bkSp := (handCardNamed gBk0 ⟨0⟩ "Spark Mentor Living Metal Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkSp)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkDone :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  gGl.hasLivingMetal (gGl.object! glVId) && !gGl.isCreature (gGl.object! glVId) &&
  gAu1.hasLivingMetal (gAu1.object! auVId) && !gAu1.isCreature (gAu1.object! auVId) &&
  gEq1.hasLivingMetal (gEq1.object! eqBearId) &&
  gEmb0.hasLivingMetal (gEmb0.object! embVId) && !gEmb0.isCreature (gEmb0.object! embVId) &&
  gTmp1.hasLivingMetal (gTmp1.object! tmpVId) && !gTmp1.isCreature (gTmp1.object! tmpVId) &&
  !gMs3.hasLivingMetal (gMs3.object! msBfId) &&
  gMs0.hasLivingMetal (gMs0.object! msBfId) &&
  !gMs0.hasLivingMetal (gMs0.object! msHandId) &&
  !gSol0.hasLivingMetal (gSol0.object! solVId) &&
  gSol1.hasLivingMetal (gSol1.object! solVId) &&
  !gInf0.hasLivingMetal (gInf0.object! infId) &&
  gInf1.hasLivingMetal (gInf1.object! infId) &&
  gBkDone.hasLivingMetal (gBkDone.object! bkBearId)

-- 5b-iii. CR 113.2c redundancy, CR 613.8 Layer 6 dependency, & keyword predicates (battlefield & graveyard)
#guard
  let gSingle := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let sId := (namedPermanent gSingle "Autobot Truck Living Metal Test").id
  let gMerged := gSingle.createEffect
    (.layered (.objects #[sId]) (.abilities { keywords := #[Keyword.livingMetal] } .none) .untilEndOfTurn)
  let gDup := addPermanent lmMain lmDuplicate ⟨0⟩ ⟨0⟩
  let dupId := (namedPermanent gDup "Twin Core Living Metal Test").id
  let gDupLost := gDup.createEffect
    (.layered (.objects #[dupId]) (.abilities {} (.loseKeywords #[Keyword.livingMetal])) .untilEndOfTurn)
  let dedupCard := lmTruck.withKeyword Keyword.livingMetal
  let gDepA := addPermanent (addPermanent (addPermanent lmMain lmPredicateDepFlying ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmCreatureLord ⟨0⟩ ⟨0⟩
  let depBearA := (namedPermanent gDepA "Vanilla Bear Living Metal Test").id
  let gDepB := addPermanent (addPermanent (addPermanent lmMain lmCreatureLord ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBearB := (namedPermanent gDepB "Vanilla Bear Living Metal Test").id
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent lmMain lmPredicateBuff ⟨0⟩ ⟨0⟩) lmWithoutCantBlock ⟨0⟩ ⟨0⟩) lmTruck ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨1⟩ ⟨1⟩) lmArtifactCreature ⟨1⟩ ⟨1⟩)
    lmTruck ⟨0⟩ (.graveyard ⟨0⟩)
  let prAtk := (namedPermanent gPr0 "Autobot Truck Living Metal Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Living Metal Test").id
  let prLmBlk := (namedPermanent gPr0 "Living Automaton Living Metal Test").id
  let gPrBlk := lmAttackIntoBlockers gPr0 #[prAtk]
  let gyLmMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.hasKeyword (.simple (.mechanic .livingMetal))))
  KeywordAbility.countSimple (gMerged.currentKeywords (gMerged.object! sId)) (.mechanic .livingMetal) == 1 &&
  !gDupLost.hasLivingMetal (gDupLost.object! dupId) &&
  KeywordAbility.countSimple dedupCard.keywords (.mechanic .livingMetal) == 1 &&
  gDepA.hasFlying (gDepA.object! depBearA) &&
  gDepB.hasFlying (gDepB.object! depBearB) &&
  gPr0.power (gPr0.object! prAtk) == 5 && gPr0.toughness (gPr0.object! prAtk) == 4 &&
  !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
  gPrBlk.canBlock (gPrBlk.object! prLmBlk) (gPrBlk.object! prAtk) &&
  gyLmMatches.size == 1

-- 5c. 3-player FFA turn isolation, Two-Headed Giant shared team turn (CR 810.2 / 805.4a),
-- and `Game.replayEvents` determinism
#guard
  -- (i) 3-player FFA: P0's Living metal Vehicle is a creature ONLY on P0's turn, NOT on P1's or P2's!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p3A := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p3A
  let p3B := opps3[0]!.id
  let p3C := opps3[1]!.id
  let g3WithV := addPermanent g3p0 lmTruck p3A p3A
  let v3Id := (namedPermanent g3WithV "Autobot Truck Living Metal Test").id
  let g3TurnB := lmNextMainOf g3WithV p3B
  let g3TurnC := lmNextMainOf g3TurnB p3C
  let g3TurnA2 := lmNextMainOf g3TurnC p3A
  let ffaOk :=
    g3WithV.isCreature (g3WithV.object! v3Id) &&
    !g3TurnB.isCreature (g3TurnB.object! v3Id) &&
    !g3TurnC.isCreature (g3TurnC.object! v3Id) &&
    g3TurnA2.isCreature (g3TurnA2.object! v3Id)
  -- (ii) Two-Headed Giant (CR 810.2 / 805.4a): a team shares a turn, so during Team A's turn
  -- BOTH teammates' Living metal Vehicles are artifact creatures while Team B's are NOT, and
  -- during Team B's turn BOTH Team B teammates' Living metal Vehicles are artifact creatures
  -- while NEITHER Team A teammate's Vehicle is a creature!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let a0 := g2h0.activePlayer
  let a1 := (g2h0.livingPlayers.find? fun pl => pl.id != a0 && g2h0.areTeammates a0 pl.id).get!.id
  let teamB := g2h0.livingPlayers.filter fun pl => pl.id != a0 && !g2h0.areTeammates a0 pl.id
  let b0 := teamB[0]!.id
  let b1 := teamB[1]!.id
  let g2hA :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g2h0 lmTruck a0 a0)
          lmTruckBare a1 a1)
        lmHasteVehicle b0 b0)
      lmFlashVehicle b1 b1
  let va0 := (namedPermanent g2hA "Autobot Truck Living Metal Test").id
  let va1 := (namedPermanent g2hA "Autobot Truck Bare Living Metal Test").id
  let vb0 := (namedPermanent g2hA "Turbo Racer Living Metal Test").id
  let vb1 := (namedPermanent g2hA "Ambush Jet Living Metal Test").id
  let g2hB := lmNextMainOf g2hA b0
  let twoHgOk :=
    -- Team A's turn: both Team A Vehicles are artifact creatures; neither Team B Vehicle is a creature!
    g2hA.isCreature (g2hA.object! va0) &&
    g2hA.isCreature (g2hA.object! va1) &&
    !g2hA.isCreature (g2hA.object! vb0) &&
    !g2hA.isCreature (g2hA.object! vb1) &&
    -- Team B's turn: both Team B Vehicles are artifact creatures; neither Team A Vehicle is a creature!
    !g2hB.isCreature (g2hB.object! va0) &&
    !g2hB.isCreature (g2hB.object! va1) &&
    g2hB.isCreature (g2hB.object! vb0) &&
    g2hB.isCreature (g2hB.object! vb1)
  -- (iii) `Game.replayEvents` determinism across attack, turn transition, and Crew block
  let gRep0 := addPermanent (addPermanent (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCrewVehicle ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmVanilla33 ⟨1⟩ ⟨1⟩
  let rAtkId := (namedPermanent gRep0 "Autobot Truck Living Metal Test").id
  let rCrewVId := (namedPermanent gRep0 "Armored Rig Living Metal Test").id
  let rPilot := (namedPermanent gRep0 "Vanilla Bear Living Metal Test").id
  let rOppAtk := (namedPermanent gRep0 "Vanilla Centaur Living Metal Test").id
  let gRep1 := lmFinishCombat (lmAttackIntoBlockers gRep0 #[rAtkId]) #[]
  let gRep2 := lmNextMainOf gRep1 ⟨1⟩
  let gRepDa := mustApply (skipToPending gRep2 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[rOppAtk] (defender := some ⟨0⟩))
  let gRepCrewed := Idle.settle (mustApply (mustApply (mustApply gRepDa ⟨1⟩ .pass) ⟨0⟩ (.activate rCrewVId 0)) ⟨0⟩ (.choosePermanents #[rPilot])) 20
  let gRepEnd := lmFinishCombat (skipToPending gRepCrewed .declareBlockers 40) #[(rCrewVId, rOppAtk)]
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (replayed.player ⟨1⟩).life == 16 &&
    onBattlefield replayed "Armored Rig Living Metal Test" &&
    !onBattlefield replayed "Vanilla Centaur Living Metal Test"
  ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.LivingMetal
end

/-! ## Consolidated from `Horsemanship.lean` -/

section
/-!
# Horsemanship (CR 702.31)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.31 (`702.31a–c`):
- Parser, AST, `MechanicKeyword.horsemanship`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  negative parse guards, and `renderFullOracle` structural `BEq CardDef` round-trips
  across standalone, inline, duplicate, static/tribal/temporary/indefinite grant,
  Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate (`with` / `without horsemanship`), `loseKeywords`, `cantHaveKeywords`,
  and shared-keyword Oracle forms
- CR 702.31a–b core evasion semantics: creatures with horsemanship can't be blocked by
  creatures without horsemanship (including Flying, Reach, Shadow, Fear, Intimidate, Skulk,
  and artifact blockers), can be blocked by creatures with horsemanship, and can block
  creatures with or without horsemanship (while still obeying Flying, Shadow, Intimidate,
  Fear, Skulk, and Protection when blocking), plus face-down Morph/Manifest masking (CR 708.2a)
- CR 702.31c redundancy (multiple printed/granted instances collapse to one when merged in
  Layer 6, behave identically to a single instance, and are removed cleanly together)
- CR 509 Declare Blockers Step enforcement (`declareBlockers`, CR 509.1c `"must be blocked if
  able"` with `optimalMustBlockAssignments`, CR 509.1h already-blocked permanence after gaining
  or losing horsemanship or turning face up, combined Flying/Menace/Shadow/Intimidate/Skulk/
  Protection evasions, attacking planeswalkers, and Two-Headed Giant CR 810.7 joint blocking)
- CR 613 Layers 1a, 3, and 6: clones/copies (CR 707), Layer 3 text-change immunity (CR 612.2),
  Layer 6 grants (global & tribal statics, Equipment, Aura, Emblem, `Max speed —`, `Solved —`,
  `∞ —`, Backup, temporary & indefinite spell grants + cleanup expiry, tokens, shared keywords),
  Layer 6 removals (`loseKeywords`, `loseAllAbilities`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, and keyword-predicate queries (on and off
  battlefield, including `"each creature without horsemanship"`)
- `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Horsemanship
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def hmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def hmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def hmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from precombat main (player `0` active) into declare blockers with `attackerIds`
attacking `defender` (or `pwId?` if attacking a planeswalker). -/
private def hmAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Advance through combat damage to postcombat main after declaring blockers. -/
private def hmFinishCombat (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  skipTo g1 .postcombatMain 120

private def hmNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "hmNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def hmIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def hmIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip -/

private def hmShuCavalry : CardDef :=
  fromOracle [
    "Shu Cavalry Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Horsemanship (This creature can't be blocked except by creatures with horsemanship.)"
  ]

private def hmWeiInfantry : CardDef :=
  fromOracle [
    "Wei Infantry Test", "{1}{B}", "Creature — Human Soldier", "2/1",
    "Horsemanship"
  ]

private def hmLuBu : CardDef :=
  fromOracle [
    "Lu Bu Rider Test", "{5}{R}", "Legendary Creature — Human Soldier Warrior", "4/3",
    "Haste, horsemanship"
  ]

private def hmFlyingRider : CardDef :=
  fromOracle [
    "Sky Cavalry Test", "{2}{U}", "Creature — Human Soldier", "2/2",
    "Flying, horsemanship"
  ]

private def hmTrampleRider : CardDef :=
  fromOracle [
    "Warhorse Charger Test", "{2}{G}", "Creature — Human Warrior", "3/3",
    "Horsemanship, trample"
  ]

private def hmDuplicate : CardDef :=
  fromOracle [
    "Double Rider Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Horsemanship, horsemanship"
  ]

private def hmArtifactRider : CardDef :=
  fromOracle [
    "Clockwork Steed Test", "{3}", "Artifact Creature — Horse", "2/2",
    "Horsemanship"
  ]

private def hmMorphRider : CardDef :=
  fromOracle [
    "Veiled Rider Test", "{2}{U}", "Creature — Human Soldier", "3/2",
    "Horsemanship",
    "Morph {1}{U}"
  ]

private def hmSunQuanLord : CardDef :=
  fromOracle [
    "Sun Quan Banner Test", "{4}{U}{U}", "Legendary Creature — Human Soldier", "4/4",
    "Creatures you control have horsemanship."
  ]

private def hmHeraldKnights : CardDef :=
  fromOracle [
    "Herald of Hoofbeats Test", "{3}{U}", "Creature — Human Knight", "3/3",
    "Other Knights you control have horsemanship."
  ]

private def hmEquipSaddle : CardDef :=
  fromOracle [
    "War Saddle Test", "{2}", "Artifact — Equipment",
    "Equipped creature has horsemanship.",
    "Equip {2}"
  ]

private def hmAuraSteed : CardDef :=
  fromOracle [
    "Spectral Steed Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has horsemanship."
  ]

private def hmGrantSpell : CardDef :=
  fromOracle [
    "Mount Up Test", "{W}", "Instant",
    "Target creature gains horsemanship until end of turn."
  ]

private def hmRidingRedHare : CardDef :=
  fromOracle [
    "Riding Red Hare Test", "{2}{W}", "Sorcery",
    "Target creature gets +3/+3 and gains horsemanship until end of turn."
  ]

private def hmRidingDiluHorse : CardDef :=
  fromOracle [
    "Riding the Dilu Horse Test", "{2}{G}", "Sorcery",
    "Target creature gets +2/+2 and gains horsemanship. (This effect lasts indefinitely.)"
  ]

private def hmTeamGrantSpell : CardDef :=
  fromOracle [
    "Cavalry Charge Test", "{2}{W}", "Sorcery",
    "Creatures you control gain horsemanship until end of turn."
  ]

private def hmTokenSpell : CardDef :=
  fromOracle [
    "Call Cavalry Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Knight creature token with horsemanship."
  ]

private def hmMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Rider Test", "{2}{R}", "Creature — Human Pilot", "3/2",
    "Start your engines!",
    "Max speed — This creature has horsemanship."
  ]

private def hmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Golden Bridle Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have horsemanship."
  ]

private def hmInfinityCard : CardDef :=
  fromOracle [
    "Infinity Rider Test", "{2}{U}", "Creature — Mutant", "3/2",
    "∞ — This creature has horsemanship."
  ]

private def hmBackupCard : CardDef :=
  fromOracle [
    "Backup Rider Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Backup 1",
    "Horsemanship"
  ]

private def hmCloneCard : CardDef :=
  fromOracle [
    "Rider Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Rider Clone Test enter as a copy of any creature on the battlefield."
  ]

private def hmPredicateLord : CardDef :=
  fromOracle [
    "Cavalry Marshal Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Creatures with horsemanship get +1/+1."
  ]

private def hmPredicateDepGrant : CardDef :=
  fromOracle [
    "Cavalry Blessing Test", "{2}{W}", "Enchantment",
    "Creatures with horsemanship have lifelink."
  ]

private def hmPredicateKill : CardDef :=
  fromOracle [
    "Unhorsing Strike Test", "{1}{W}", "Instant",
    "Destroy target creature with horsemanship."
  ]

private def hmWithoutBlockRule : CardDef :=
  fromOracle [
    "Mounted Guard Only Test", "{2}{W}", "Enchantment",
    "Creatures without horsemanship can't block."
  ]

private def hmRollingEarthquake : CardDef :=
  fromOracle [
    "Rolling Quake Test", "{X}{R}", "Sorcery",
    "Rolling Quake Test deals X damage to each creature without horsemanship and each player."
  ]

private def hmLoseSpell : CardDef :=
  fromOracle [
    "Dismount Test", "{W}", "Instant",
    "Target creature loses horsemanship until end of turn."
  ]

private def hmLoseAllSpell : CardDef :=
  fromOracle [
    "Humble Rider Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def hmCantHaveRule : CardDef :=
  fromOracle [
    "Caltrops Field Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have horsemanship."
  ]

private def hmCantHaveSpell : CardDef :=
  fromOracle [
    "Snare Mounts Test", "{1}{W}", "Instant",
    "Creatures your opponents control lose horsemanship and can't have horsemanship until end of turn."
  ]

private def hmShareKeywords : CardDef :=
  fromOracle [
    "Concerted Cavalry Test", "{2}{W}{W}", "Enchantment",
    "At the beginning of each upkeep, creatures you control gain flying until end of turn if a creature you control has flying. The same is true for horsemanship and trample."
  ]

-- Test creatures for blocking matrices and combined evasions
private def hmBlkVanillaW : CardDef :=
  fromOracle ["Foot Soldier W Test", "{1}{W}", "Creature — Human Soldier", "2/2"]
private def hmBlkVanillaG : CardDef :=
  fromOracle ["Foot Soldier G Test", "{1}{G}", "Creature — Elf Warrior", "2/2"]
private def hmBlkKnightW : CardDef :=
  fromOracle ["Foot Knight W Test", "{1}{W}", "Creature — Human Knight", "2/2"]
private def hmBlkColorless : CardDef :=
  fromOracle ["Colorless Foot Test", "{2}", "Creature — Eldrazi", "2/2"]
private def hmBlkArtifact : CardDef :=
  fromOracle ["Iron Foot Test", "{2}", "Artifact Creature — Construct", "2/2"]
private def hmBlkFlying : CardDef :=
  fromOracle ["Sky Guard Test", "{1}{U}", "Creature — Bird", "2/2", "Flying"]
private def hmBlkReach : CardDef :=
  fromOracle ["Archer Guard Test", "{1}{G}", "Creature — Elf Archer", "2/2", "Reach"]
private def hmBlkShadow : CardDef :=
  fromOracle ["Shadow Guard Test", "{1}{B}", "Creature — Dauthi", "2/2", "Shadow"]
private def hmBlkFear : CardDef :=
  fromOracle ["Fear Guard Test", "{1}{B}", "Creature — Zombie", "2/2", "Fear"]
private def hmBlkIntimidate : CardDef :=
  fromOracle ["Intimidate Guard Test", "{1}{R}", "Creature — Vampire", "2/2", "Intimidate"]
private def hmBlkSkulk : CardDef :=
  fromOracle ["Skulk Guard Test", "{1}{U}", "Creature — Rogue", "1/1", "Skulk"]
private def hmBlkFlyRider : CardDef :=
  fromOracle ["Pegasus Rider Test", "{2}{W}", "Creature — Human Knight", "2/2", "Flying, horsemanship"]
private def hmBlkReachRider : CardDef :=
  fromOracle ["Mounted Archer Test", "{2}{G}", "Creature — Human Archer", "2/2", "Reach, horsemanship"]
private def hmBlkShadowRider : CardDef :=
  fromOracle ["Shadow Rider Test", "{2}{B}", "Creature — Dauthi Knight", "2/2", "Shadow, horsemanship"]
private def hmBlkGreenRider : CardDef :=
  fromOracle ["Green Rider Test", "{2}{G}", "Creature — Elf Scout", "2/2", "Horsemanship"]
private def hmBlkBigRider : CardDef :=
  fromOracle ["Heavy Rider Test", "{3}{W}", "Creature — Human Knight", "3/3", "Horsemanship"]
private def hmBlkSmallRider : CardDef :=
  fromOracle ["Light Rider Test", "{1}{W}", "Creature — Human Scout", "1/1", "Horsemanship"]
private def hmAtkProtWhite : CardDef :=
  fromOracle ["Black Knight ProtW Test", "{B}{B}", "Creature — Human Knight", "2/2", "Protection from white"]
private def hmAtkProtWhiteRider : CardDef :=
  fromOracle ["Dark Lancer Test", "{2}{B}", "Creature — Human Knight", "2/2", "Protection from white", "Horsemanship"]
private def hmAtkMenaceRider : CardDef :=
  fromOracle ["Menacing Cavalry Test", "{2}{R}", "Creature — Human Warrior", "3/3", "Menace, horsemanship"]
private def hmAtkShadowRider : CardDef :=
  fromOracle ["Phantom Cavalry Test", "{2}{B}", "Creature — Dauthi Knight", "2/2", "Shadow, horsemanship"]
private def hmAtkIntimidateRiderB : CardDef :=
  fromOracle ["Dread Cavalry Test", "{2}{B}", "Creature — Zombie Knight", "2/2", "Intimidate, horsemanship"]
private def hmAtkSkulkRider : CardDef :=
  fromOracle ["Stealth Cavalry Test", "{2}{U}", "Creature — Human Rogue", "2/2", "Skulk, horsemanship"]
private def hmAtkLureRider : CardDef :=
  fromOracle [
    "Lured Cavalry Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Horsemanship",
    "Lured Cavalry Test must be blocked if able."
  ]
private def hmAtkLureMenaceRider : CardDef :=
  fromOracle [
    "Lured Menace Cavalry Test", "{3}{R}", "Creature — Human Warrior", "3/3",
    "Menace, horsemanship",
    "Lured Menace Cavalry Test must be blocked if able."
  ]
private def hmTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Horsemanship", "{3}{W}", "Legendary Planeswalker — Jace", "Loyalty: 4",
    "+1: You gain 1 life."
  ]

#guard
  -- 1a. AST identity, parsing, tag round-trip, non-cumulative (CR 702.31c), displayOrder, HasTextChange
  SimpleKeyword.ofName? "horsemanship" == some (.mechanic .horsemanship) &&
  SimpleKeyword.ofName? "HORSEMANSHIP" == some (.mechanic .horsemanship) &&
  KeywordAbility.ofSimpleName? "Horsemanship" == some Keyword.horsemanship &&
  KeywordTag.ofOracle? "horsemanship" == some (.simple (.mechanic .horsemanship)) &&
  (KeywordTag.simple (.mechanic .horsemanship)).oracleName == "horsemanship" &&
  !Keyword.horsemanship.isCumulative &&
  KeywordAbility.expand Keyword.horsemanship == ExpandedKeyword.empty &&
  Keyword.horsemanship.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] Keyword.horsemanship == Keyword.horsemanship &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .knight .soldier] Keyword.horsemanship == Keyword.horsemanship &&
  -- Negative parse guards
  Parser.parseKeywordAbility "Horsemanship 2" == none &&
  Parser.parseKeywordAbility "Horsemanship foo" == none &&
  Parser.parseKeywordAbility "Non-horsemanship" == none &&
  -- 1b. Parsed keyword presence
  hmShuCavalry.keywords == #[Keyword.horsemanship] &&
  hmWeiInfantry.keywords == #[Keyword.horsemanship] &&
  KeywordAbility.hasHorsemanship hmDuplicate.keywords &&
  hmLuBu.keywords == #[Keyword.haste, Keyword.horsemanship] &&
  hmFlyingRider.keywords == #[Keyword.flying, Keyword.horsemanship] &&
  hmTrampleRider.keywords == #[Keyword.horsemanship, Keyword.trample] &&
  -- 1c. Canonical `renderFullOracle` structural `BEq CardDef` round-trips
  [hmShuCavalry, hmWeiInfantry, hmLuBu, hmFlyingRider, hmTrampleRider,
   hmDuplicate, hmArtifactRider, hmMorphRider, hmSunQuanLord, hmHeraldKnights,
   hmEquipSaddle, hmAuraSteed, hmGrantSpell, hmRidingRedHare, hmRidingDiluHorse,
   hmTeamGrantSpell, hmTokenSpell, hmMaxSpeedCard, hmSolvedCase, hmInfinityCard,
   hmBackupCard, hmCloneCard, hmPredicateLord, hmPredicateDepGrant, hmPredicateKill,
   hmWithoutBlockRule, hmRollingEarthquake, hmLoseSpell, hmLoseAllSpell,
   hmCantHaveRule, hmCantHaveSpell, hmShareKeywords, hmAtkProtWhiteRider,
   hmAtkMenaceRider, hmAtkShadowRider, hmAtkIntimidateRiderB, hmAtkSkulkRider,
   hmAtkLureRider, hmAtkLureMenaceRider].all hmRoundtripOk

/-! ### 2. CR 702.31a–b Core Evasion, Blocking Asymmetry & Face-Down Masking -/

/-- Place `attackerCard` for player 0 and all `blockerCards` for player 1, attack into
declare blockers, and check exact `canBlock` boolean vector + `declareBlockers` acceptance/rejection. -/
private def checkHorsemanshipMatrix (attackerCard : CardDef) (blockers : Array (CardDef × Bool)) : Bool := Id.run do
  let mut g := hmMain
  g := addPermanent g attackerCard ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g attackerCard.name).id
  let mut blkIds : Array (ObjectId × Bool) := #[]
  for (bc, expect) in blockers do
    g := addPermanent g bc ⟨1⟩ ⟨1⟩
    blkIds := blkIds.push ((namedPermanent g bc.name).id, expect)
  let gBlk := hmAttackIntoBlockers g #[atkId]
  let atkObj := gBlk.object! atkId
  for (bid, expect) in blkIds do
    let bObj := gBlk.object! bid
    if gBlk.canBlock bObj atkObj != expect then
      return false
    match gBlk.declareBlockers ⟨1⟩ #[(bid, atkId)] with
    | .ok _ => if !expect then return false
    | .error _ => if expect then return false
  return true

#guard
  -- 2a. CR 702.31b sentence 1: creature with horsemanship can ONLY be blocked by creatures with horsemanship
  -- (vanilla, Flying, Reach, Shadow, Fear, Intimidate, Skulk, colorless, and artifact without horsemanship all fail)
  checkHorsemanshipMatrix hmShuCavalry #[
    (hmBlkVanillaW, false), (hmBlkVanillaG, false), (hmBlkColorless, false), (hmBlkArtifact, false),
    (hmBlkFlying, false), (hmBlkReach, false), (hmBlkShadow, false), (hmBlkFear, false),
    (hmBlkIntimidate, false), (hmBlkSkulk, false),
    (hmWeiInfantry, true), (hmArtifactRider, true), (hmBlkFlyRider, true), (hmBlkReachRider, true),
    -- Note: Shadow+Horsemanship blocker still cannot block a non-Shadow attacker (CR 702.28b)!
    (hmBlkShadowRider, false)
  ] &&
  -- 2b. CR 702.31b sentence 2: a creature WITH horsemanship CAN block a creature WITHOUT horsemanship
  checkHorsemanshipMatrix hmBlkVanillaG #[
    (hmShuCavalry, true), (hmWeiInfantry, true), (hmArtifactRider, true), (hmBlkVanillaW, true)
  ] &&
  -- 2c. A creature with horsemanship still obeys OTHER evasion abilities when blocking
  -- (cannot block Flying without Flying/Reach, cannot block Shadow, Fear, Intimidate, Skulk, or Protection)
  checkHorsemanshipMatrix hmBlkFlying #[
    (hmShuCavalry, false), (hmBlkFlyRider, true), (hmBlkReachRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkShadow #[
    (hmShuCavalry, false), (hmBlkShadowRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkFear #[
    (hmShuCavalry, false), (hmWeiInfantry, true), (hmArtifactRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkIntimidate #[
    (hmShuCavalry, false), (hmLuBu, true), (hmArtifactRider, true)
  ] &&
  checkHorsemanshipMatrix hmBlkSkulk #[
    (hmShuCavalry, false), (hmBlkSmallRider, true)
  ] &&
  checkHorsemanshipMatrix hmAtkProtWhite #[
    (hmShuCavalry, false), (hmWeiInfantry, true)
  ]

-- 2d. Face-down Morph/Manifest masking (CR 708.2a): printed horsemanship is hidden while face down,
-- restored when turned face up before declare blockers, and Layer-6 grants still apply to face-down creatures
#guard
  let g0 := hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmMorphRider ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let mId := (namedPermanent g0 "Veiled Rider Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Wei Infantry Test").id
  -- While face down: printed horsemanship is masked → vanilla creature CAN block it!
  let gFd := setFaceDown g0 mId true
  let gFdBlk := hmAttackIntoBlockers gFd #[mId]
  let maskedOk :=
    !gFdBlk.hasHorsemanship (gFdBlk.object! mId) &&
    gFdBlk.canBlock (gFdBlk.object! vanId) (gFdBlk.object! mId) &&
    gFdBlk.canBlock (gFdBlk.object! riderId) (gFdBlk.object! mId)
  -- Turn face up before declare blockers via CR 116.2b special action → horsemanship restored!
  let gUp := Idle.settle (mustApply (mustApply gFd ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gUpBlk := hmAttackIntoBlockers gUp #[mId]
  let turnedUpOk :=
    gUpBlk.hasHorsemanship (gUpBlk.object! mId) &&
    !gUpBlk.canBlock (gUpBlk.object! vanId) (gUpBlk.object! mId) &&
    gUpBlk.canBlock (gUpBlk.object! riderId) (gUpBlk.object! mId)
  -- Layer-6 horsemanship grant on a face-down creature applies while still face down
  let gFdGranted := gFd.createEffect
    (.layered (.objects #[mId]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let gFdGrantBlk := hmAttackIntoBlockers gFdGranted #[mId]
  let fdGrantedOk :=
    gFdGrantBlk.hasHorsemanship (gFdGrantBlk.object! mId) &&
    !gFdGrantBlk.canBlock (gFdGrantBlk.object! vanId) (gFdGrantBlk.object! mId) &&
    gFdGrantBlk.canBlock (gFdGrantBlk.object! riderId) (gFdGrantBlk.object! mId)
  maskedOk && turnedUpOk && fdGrantedOk

/-! ### 3. CR 702.31c Redundancy & Non-Cumulative Behavior -/

#guard
  -- (a) Printed horsemanship + static lord + temporary grant deduplicates in Layer 6 (`countSimple == 1`)
  let g0 := addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g0 "Shu Cavalry Test").id
  let g1 := addPermanent g0 hmSunQuanLord ⟨0⟩ ⟨0⟩
  let g2 := g1.createEffect
    (.layered (.objects #[id]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let countMerged := KeywordAbility.countSimple (g2.currentKeywords (g2.object! id)) (.mechanic .horsemanship)
  -- Single later `loseKeywords` removes all earlier printed/granted horsemanship cleanly
  let g3 := g2.createEffect
    (.layered (.objects #[id]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  -- (b) Printed duplicate `"Horsemanship, horsemanship"` is removed cleanly by a single `loseKeywords`
  let d0 := addPermanent hmMain hmDuplicate ⟨0⟩ ⟨0⟩
  let dId := (namedPermanent d0 "Double Rider Test").id
  let d1 := d0.createEffect
    (.layered (.objects #[dId]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  -- (c) `CardDef.withKeyword` deduplicates non-cumulative `Keyword.horsemanship`
  let dedupCard := hmShuCavalry.withKeyword Keyword.horsemanship
  countMerged == 1 &&
  g2.hasHorsemanship (g2.object! id) &&
  !g3.hasHorsemanship (g3.object! id) &&
  d0.hasHorsemanship (d0.object! dId) &&
  !d1.hasHorsemanship (d1.object! dId) &&
  dedupCard.keywords == #[Keyword.horsemanship]

/-! ### 4. CR 509 Combat, CR 509.1c Requirements, CR 509.1h Already-Blocked, Combined Evasions, Planeswalkers & 2HG -/

-- 4a. Unblocked horsemanship attacker deals combat damage; legal horsemanship block trades;
-- horsemanship blocker blocking non-horsemanship attacker also trades in combat
#guard
  let g0 := addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Shu Cavalry Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Green Rider Test").id
  let gBlk := hmAttackIntoBlockers g0 #[atkId]
  let illegalRejected := hmIsErr (gBlk.declareBlockers ⟨1⟩ #[(vanId, atkId)])
  let gUnblocked := hmFinishCombat gBlk #[]
  let unblockedDmgOk := (gUnblocked.player ⟨1⟩).life == 18
  let gBlocked := hmFinishCombat gBlk #[(riderId, atkId)]
  let blockedTradeOk :=
    (gBlocked.player ⟨1⟩).life == 20 &&
    !onBattlefield gBlocked "Shu Cavalry Test" &&
    !onBattlefield gBlocked "Green Rider Test"
  -- Reverse: horsemanship creature blocks non-horsemanship attacker and trades
  let r0 := addPermanent (addPermanent hmMain hmBlkVanillaG ⟨0⟩ ⟨0⟩) hmShuCavalry ⟨1⟩ ⟨1⟩
  let rAtk := (namedPermanent r0 "Foot Soldier G Test").id
  let rBlk := (namedPermanent r0 "Shu Cavalry Test").id
  let rDone := hmFinishCombat (hmAttackIntoBlockers r0 #[rAtk]) #[(rBlk, rAtk)]
  let reverseTradeOk :=
    (rDone.player ⟨1⟩).life == 20 &&
    !onBattlefield rDone "Foot Soldier G Test" &&
    !onBattlefield rDone "Shu Cavalry Test"
  illegalRejected && unblockedDmgOk && blockedTradeOk && reverseTradeOk

-- 4b. CR 509.1h: gaining horsemanship on the attacker, losing horsemanship on the blocker,
-- or turning a Morph attacker face up to reveal horsemanship AFTER blockers are declared
-- does NOT un-block an already-blocked creature!
#guard
  -- (i) Attacker gains horsemanship after being legally blocked by a non-horsemanship creature
  let g0 := addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Foot Soldier W Test").id
  let blkId := (namedPermanent g0 "Foot Soldier G Test").id
  let gAfterBlk := mustApply (hmAttackIntoBlockers g0 #[atkId]) ⟨1⟩ (.declareBlockers #[(blkId, atkId)])
  let gMid := gAfterBlk.createEffect
    (.layered (.objects #[atkId]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let gDone := skipTo gMid .postcombatMain 120
  let gainAfterOk :=
    gMid.hasHorsemanship (gMid.object! atkId) &&
    (gMid.object! atkId).status.blocked &&
    (gDone.player ⟨1⟩).life == 20 &&
    !onBattlefield gDone "Foot Soldier W Test" &&
    !onBattlefield gDone "Foot Soldier G Test"
  -- (ii) Blocker loses horsemanship after blocking a horsemanship attacker
  let h0 := addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let hAtk := (namedPermanent h0 "Shu Cavalry Test").id
  let hBlk := (namedPermanent h0 "Green Rider Test").id
  let hAfter := mustApply (hmAttackIntoBlockers h0 #[hAtk]) ⟨1⟩ (.declareBlockers #[(hBlk, hAtk)])
  let hLost := hAfter.createEffect
    (.layered (.objects #[hBlk]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  let hDone := skipTo hLost .postcombatMain 120
  let loseAfterOk :=
    !hLost.hasHorsemanship (hLost.object! hBlk) &&
    (hLost.object! hAtk).status.blocked &&
    (hDone.player ⟨1⟩).life == 20 &&
    !onBattlefield hDone "Shu Cavalry Test" &&
    !onBattlefield hDone "Green Rider Test"
  -- (iii) Face-down Morph creature blocked by vanilla creature, then turned face up to reveal horsemanship
  let m0 := addPermanent (addPermanent hmMain hmMorphRider ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let mAtk := (namedPermanent m0 "Veiled Rider Test").id
  let mBlk := (namedPermanent m0 "Foot Soldier G Test").id
  let mFd := setFaceDown m0 mAtk true
  let mAfter := hmEveryColor (mustApply (hmAttackIntoBlockers mFd #[mAtk]) ⟨1⟩ (.declareBlockers #[(mBlk, mAtk)])) ⟨0⟩ 6
  let mUp := mustApply (mustApply mAfter ⟨0⟩ (.activate mAtk 0)) ⟨0⟩ .pay
  let mDone := skipTo mUp .postcombatMain 120
  let morphAfterOk :=
    mUp.hasHorsemanship (mUp.object! mAtk) &&
    (mUp.object! mAtk).status.blocked &&
    (mDone.player ⟨1⟩).life == 20 &&
    !onBattlefield mDone "Veiled Rider Test" &&
    !onBattlefield mDone "Foot Soldier G Test"
  gainAfterOk && loseAfterOk && morphAfterOk

-- 4c. CR 509.1c: "must be blocked if able" respects horsemanship (and menace + horsemanship)
#guard
  -- Case 1: Only ineligible (non-horsemanship) blocker → 0 requirements obeyable, `#[]` legal
  let g0 := addPermanent (addPermanent hmMain hmAtkLureRider ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Lured Cavalry Test").id
  let gBlk1 := hmAttackIntoBlockers g0 #[atkId]
  let case1Ok :=
    (gBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    hmIsOk (gBlk1.declareBlockers ⟨1⟩ #[])
  -- Case 2: Add a horsemanship blocker → 1 requirement obeyable, `#[]` rejected, horsemanship block accepted
  let g2 := addPermanent g0 hmWeiInfantry ⟨1⟩ ⟨1⟩
  let riderId := (namedPermanent g2 "Wei Infantry Test").id
  let gBlk2 := hmAttackIntoBlockers g2 #[atkId]
  let case2Ok :=
    (gBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    hmIsErr (gBlk2.declareBlockers ⟨1⟩ #[]) &&
    hmIsOk (gBlk2.declareBlockers ⟨1⟩ #[(riderId, atkId)])
  -- Case 3: Menace + Horsemanship + must be blocked if able:
  -- With 1 horsemanship + 1 vanilla → only 1 legal blocker, menace needs 2 → 0 obeyable!
  let m0 := addPermanent (addPermanent (addPermanent hmMain hmAtkLureMenaceRider ⟨0⟩ ⟨0⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let mAtkId := (namedPermanent m0 "Lured Menace Cavalry Test").id
  let mR1 := (namedPermanent m0 "Wei Infantry Test").id
  let mBlk1 := hmAttackIntoBlockers m0 #[mAtkId]
  let case3aOk :=
    (mBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    hmIsOk (mBlk1.declareBlockers ⟨1⟩ #[])
  -- Add a 2nd horsemanship blocker → now 2 legal blockers, menace satisfied, BOTH required!
  let m2 := addPermanent m0 hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let mR2 := (namedPermanent m2 "Green Rider Test").id
  let mBlk2 := hmAttackIntoBlockers m2 #[mAtkId]
  let case3bOk :=
    (mBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    hmIsErr (mBlk2.declareBlockers ⟨1⟩ #[]) &&
    hmIsErr (mBlk2.declareBlockers ⟨1⟩ #[(mR1, mAtkId)]) &&
    hmIsOk (mBlk2.declareBlockers ⟨1⟩ #[(mR1, mAtkId), (mR2, mAtkId)])
  case1Ok && case2Ok && case3aOk && case3bOk

-- 4d. Combined evasions: Flying+Horsemanship, Menace+Horsemanship, Shadow+Horsemanship,
-- Intimidate+Horsemanship, Skulk+Horsemanship, Protection+Horsemanship
#guard
  -- Flying + Horsemanship: needs (Flying OR Reach) AND Horsemanship
  let flyOk := checkHorsemanshipMatrix hmFlyingRider #[
    (hmBlkFlying, false), (hmBlkReach, false), (hmWeiInfantry, false),
    (hmBlkFlyRider, true), (hmBlkReachRider, true)
  ]
  -- Menace + Horsemanship: needs >= 2 blockers with horsemanship
  let mg0 := addPermanent (addPermanent (addPermanent (addPermanent hmMain hmAtkMenaceRider ⟨0⟩ ⟨0⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩
  let matk := (namedPermanent mg0 "Menacing Cavalry Test").id
  let mR1 := (namedPermanent mg0 "Wei Infantry Test").id
  let mV := (namedPermanent mg0 "Foot Soldier G Test").id
  let mR2 := (namedPermanent mg0 "Green Rider Test").id
  let mgBlk := hmAttackIntoBlockers mg0 #[matk]
  let menaceOk :=
    hmIsErr (mgBlk.declareBlockers ⟨1⟩ #[(mR1, matk)]) &&
    hmIsErr (mgBlk.declareBlockers ⟨1⟩ #[(mR1, matk), (mV, matk)]) &&
    hmIsOk (mgBlk.declareBlockers ⟨1⟩ #[(mR1, matk), (mR2, matk)])
  -- Shadow + Horsemanship: needs Shadow AND Horsemanship
  let shadowOk := checkHorsemanshipMatrix hmAtkShadowRider #[
    (hmBlkShadow, false), (hmWeiInfantry, false), (hmBlkShadowRider, true)
  ]
  -- Intimidate (black) + Horsemanship: needs (black OR artifact) AND Horsemanship
  let intOk := checkHorsemanshipMatrix hmAtkIntimidateRiderB #[
    (hmBlkFear, false), (hmBlkArtifact, false), (hmBlkGreenRider, false), (hmShuCavalry, false),
    (hmWeiInfantry, true), (hmArtifactRider, true)
  ]
  -- Skulk (2/2) + Horsemanship: needs power <= 2 AND Horsemanship
  let skulkOk := checkHorsemanshipMatrix hmAtkSkulkRider #[
    (hmBlkSkulk, false), (hmBlkBigRider, false),
    (hmBlkSmallRider, true), (hmBlkGreenRider, true)
  ]
  -- Protection from white + Horsemanship: white horsemanship fails, non-white horsemanship succeeds
  let protOk := checkHorsemanshipMatrix hmAtkProtWhiteRider #[
    (hmShuCavalry, false), (hmBlkVanillaG, false), (hmWeiInfantry, true), (hmBlkGreenRider, true)
  ]
  flyOk && menaceOk && shadowOk && intOk && skulkOk && protOk

-- 4e. Attacking a Planeswalker with horsemanship (CR 506.3 / 509.1b / 702.31b)
#guard
  let g0 := addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Shu Cavalry Test").id
  let g1 := FraRulingTests.enterPermanent g0 hmTestPlaneswalker ⟨1⟩
  let pwId := (namedPermanent g1 "Test Walker Horsemanship").id
  let g2 := addPermanent (addPermanent g1 hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let vanId := (namedPermanent g2 "Foot Soldier G Test").id
  let riderId := (namedPermanent g2 "Wei Infantry Test").id
  let gBlk := hmAttackIntoBlockers g2 #[atkId] (pwId? := some pwId)
  let rejectVan := hmIsErr (gBlk.declareBlockers ⟨1⟩ #[(vanId, atkId)])
  let acceptRider := hmIsOk (gBlk.declareBlockers ⟨1⟩ #[(riderId, atkId)])
  let gUnblk := hmFinishCombat gBlk #[]
  let pwDamaged := (gUnblk.object! pwId).status.counterCount .loyalty == 2
  rejectVan && acceptRider && pwDamaged

-- 4f. Two-Headed Giant (CR 810.7 / 805.10d) joint blocking respects horsemanship across teammates
#guard
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g0.activePlayer
  let oppTeam := g0.livingPlayers.filter fun pl => pl.id != p0 && !g0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g1 := addPermanent g0 hmShuCavalry p0 p0
  let atkId := (namedPermanent g1 "Shu Cavalry Test").id
  -- Put blockers on teammate `oppB` while attacking `oppA`
  let g2 := addPermanent (addPermanent g1 hmBlkVanillaG oppB oppB) hmWeiInfantry oppB oppB
  let vanId := (namedPermanent g2 "Foot Soldier G Test").id
  let riderId := (namedPermanent g2 "Wei Infantry Test").id
  let gAtk := skipToPending g2 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk p0 (.declareAttackers #[atkId] (defender := some oppA))) .declareBlockers 40
  let atk := gBlk.object! atkId
  let bp := gBlk.currentBlockersPlayer
  !gBlk.canBlock (gBlk.object! vanId) atk &&
  gBlk.canBlock (gBlk.object! riderId) atk &&
  hmIsErr (gBlk.declareBlockers bp #[(vanId, atkId)]) &&
  hmIsOk (gBlk.declareBlockers bp #[(riderId, atkId)])

/-! ### 5. CR 613 Layers 1a, 3, and 6 (Copies, Text, Grants, Removals, Timestamps, Dependencies, Predicates) -/

-- 5a. Layer 1a Copy (CR 707): Clone copies printed horsemanship; temp Layer 6 grant NOT copied
#guard
  let g0 := addPermanent (addToHand (hmEveryColor hmMain ⟨0⟩ 8) hmCloneCard ⟨0⟩) hmLuBu ⟨0⟩ ⟨0⟩
  let srcId := (namedPermanent g0 "Lu Bu Rider Test").id
  let g1 := addPermanent (addPermanent g0 hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let vanId := (namedPermanent g1 "Foot Soldier G Test").id
  let riderId := (namedPermanent g1 "Wei Infantry Test").id
  let cloneHandId := (handCardNamed g1 ⟨0⟩ "Rider Clone Test").id
  let gCast := mustApply (mustApply g1 ⟨0⟩ (.cast cloneHandId)) ⟨0⟩ .pay
  let gPrompt := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gEntered : Game :=
    match gPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some srcId) with
      | some cid => Idle.settle (mustApply gPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gPrompt 20
    | _ => Idle.settle gPrompt 20
  let clonePerm? := gEntered.battlefield.find? fun o => o.id != srcId && gEntered.name o == "Lu Bu Rider Test"
  let directCopyOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      -- Copied `Haste, horsemanship` so clone attacks immediately!
      let gCopyBlk := hmAttackIntoBlockers gEntered #[cl.id]
      gCopyBlk.hasHorsemanship (gCopyBlk.object! cl.id) &&
      !gCopyBlk.canBlock (gCopyBlk.object! vanId) (gCopyBlk.object! cl.id) &&
      gCopyBlk.canBlock (gCopyBlk.object! riderId) (gCopyBlk.object! cl.id)
  -- Clone copying a vanilla creature that only has a temporary Layer 6 horsemanship grant does NOT copy horsemanship
  let gTemp0 := addPermanent (addToHand (hmEveryColor hmMain ⟨0⟩ 8) hmCloneCard ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let tempSrcId := (namedPermanent gTemp0 "Foot Soldier W Test").id
  let gTemp1 := gTemp0.createEffect
    (.layered (.objects #[tempSrcId]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let tempCloneHand := (handCardNamed gTemp1 ⟨0⟩ "Rider Clone Test").id
  let gTempCast := mustApply (mustApply gTemp1 ⟨0⟩ (.cast tempCloneHand)) ⟨0⟩ .pay
  let gTempPrompt := mustApply (mustApply gTempCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTempEnt : Game :=
    match gTempPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tempSrcId) with
      | some cid => Idle.settle (mustApply gTempPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTempPrompt 20
    | _ => Idle.settle gTempPrompt 20
  let tempClone? := gTempEnt.battlefield.find? fun o => o.id != tempSrcId && gTempEnt.name o == "Foot Soldier W Test"
  let tempNotCopiedOk :=
    gTempEnt.hasHorsemanship (gTempEnt.object! tempSrcId) &&
    match tempClone? with
    | some cl => !gTempEnt.hasHorsemanship cl
    | none => false
  directCopyOk && tempNotCopiedOk

-- 5b. Layer 3 text-change immunity (CR 612.2)
#guard
  let g0 := addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let atkId := (namedPermanent g0 "Shu Cavalry Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Wei Infantry Test").id
  let gText := g0.createEffect
    (.layered (.objects #[atkId]) (.text (.replaceColorWord .white .green)) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[atkId]) (.text (.replaceCreatureType .soldier .knight)) .untilEndOfTurn)
  let gBlk := hmAttackIntoBlockers gText #[atkId]
  let atk := gBlk.object! atkId
  gBlk.hasHorsemanship atk &&
  !gBlk.canBlock (gBlk.object! vanId) atk &&
  gBlk.canBlock (gBlk.object! riderId) atk

-- 5c. Layer 6 grants: global static (Sun Quan), tribal static (Herald of Hoofbeats), Equipment, Aura,
-- Emblem, Max speed, Solved, ∞, Backup, temp spell & expiry, indefinite spell (Riding the Dilu Horse),
-- token creation, and shared keywords
#guard
  -- (i) Global static (`Creatures you control have horsemanship`)
  let gs0 := addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmSunQuanLord ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let gsAtk := (namedPermanent gs0 "Foot Soldier W Test").id
  let gsBlk := (namedPermanent gs0 "Foot Soldier G Test").id
  let gsCbt := hmAttackIntoBlockers gs0 #[gsAtk]
  let globalOk := gsCbt.hasHorsemanship (gsCbt.object! gsAtk) && !gsCbt.canBlock (gsCbt.object! gsBlk) (gsCbt.object! gsAtk)
  -- (ii) Tribal static (`Other Knights you control have horsemanship`)
  let tr0 := addPermanent (addPermanent (addPermanent hmMain hmHeraldKnights ⟨0⟩ ⟨0⟩) hmBlkKnightW ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let trHerald := (namedPermanent tr0 "Herald of Hoofbeats Test").id
  let trKnight := (namedPermanent tr0 "Foot Knight W Test").id
  let trSoldier := (namedPermanent tr0 "Foot Soldier W Test").id
  let tribalOk :=
    !tr0.hasHorsemanship (tr0.object! trHerald) &&
    tr0.hasHorsemanship (tr0.object! trKnight) &&
    !tr0.hasHorsemanship (tr0.object! trSoldier)
  -- (iii) Equipment (`War Saddle Test`: equip onto creature)
  let eq0 := hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmEquipSaddle ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let eqHost := (namedPermanent eq0 "Foot Soldier W Test").id
  let eqId := (namedPermanent eq0 "War Saddle Test").id
  let eqBlk := (namedPermanent eq0 "Foot Soldier G Test").id
  let eq1 := Idle.settle (mustApply (mustApply (mustApply eq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqHost))) ⟨0⟩ .pay) 20
  let eqCbt := hmAttackIntoBlockers eq1 #[eqHost]
  let equipOk := eqCbt.hasHorsemanship (eqCbt.object! eqHost) && !eqCbt.canBlock (eqCbt.object! eqBlk) (eqCbt.object! eqHost)
  -- (iv) Aura (`Spectral Steed Test`: attached to creature)
  let au0 := addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let auHost := namedPermanent au0 "Foot Soldier W Test"
  let auBlk := (namedPermanent au0 "Foot Soldier G Test").id
  let au1 := addAttachedAura au0 hmAuraSteed auHost ⟨0⟩ ⟨0⟩
  let auCbt := hmAttackIntoBlockers au1 #[auHost.id]
  let auraOk := auCbt.hasHorsemanship (auCbt.object! auHost.id) && !auCbt.canBlock (auCbt.object! auBlk) (auCbt.object! auHost.id)
  -- (v) Command-zone Emblem static grant
  let emblemDef : CardDef := {
    name := "Wu Emblem"
    types := #[]
    staticAbilities := hmSunQuanLord.staticAbilities
  }
  let em0 := (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ emblemDef
  let emAtk := (namedPermanent em0 "Foot Soldier W Test").id
  let emBlk := (namedPermanent em0 "Foot Soldier G Test").id
  let emCbt := hmAttackIntoBlockers em0 #[emAtk]
  let emblemOk := emCbt.hasHorsemanship (emCbt.object! emAtk) && !emCbt.canBlock (emCbt.object! emBlk) (emCbt.object! emAtk)
  -- (vi) Mechanic labels: `Max speed —`, `Solved —`, `∞ —`
  let ms0 := addPermanent hmMain hmMaxSpeedCard ⟨0⟩ ⟨0⟩
  let msId := (namedPermanent ms0 "Speed Rider Test").id
  let ms3 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let ms4 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk := !ms3.hasHorsemanship (ms3.object! msId) && ms4.hasHorsemanship (ms4.object! msId)
  let sv0 := addPermanent (addPermanent hmMain hmSolvedCase ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let svCase := (namedPermanent sv0 "Case of the Golden Bridle Test").id
  let svCreat := (namedPermanent sv0 "Foot Soldier W Test").id
  let sv1 := sv0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some svCase)
  let solvedOk := !sv0.hasHorsemanship (sv0.object! svCreat) && sv1.hasHorsemanship (sv1.object! svCreat)
  let inf0 := addPermanent hmMain hmInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent inf0 "Infinity Rider Test").id
  let inf1 := inf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk := !inf0.hasHorsemanship (inf0.object! infId) && inf1.hasHorsemanship (inf1.object! infId)
  -- (vii) Backup (`Backup 1` + `Horsemanship`)
  let bk0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmBackupCard ⟨0⟩
  let bkAlly := (namedPermanent bk0 "Foot Soldier W Test").id
  let bkOpp := (namedPermanent bk0 "Foot Soldier G Test").id
  let bkCardId := (handCardNamed bk0 ⟨0⟩ "Backup Rider Test").id
  let bkCast := mustApply (mustApply bk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let bkEtb := mustApply (mustApply bkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let bkResolved :=
    match bkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply bkEtb p (.target (.permanent bkAlly))) 20
    | _ => Idle.settle bkEtb 20
  let bkCbt := hmAttackIntoBlockers bkResolved #[bkAlly]
  let backupOk :=
    bkResolved.hasHorsemanship (bkResolved.object! bkAlly) &&
    (bkResolved.object! bkAlly).status.plusOnePlusOne == 1 &&
    !bkCbt.canBlock (bkCbt.object! bkOpp) (bkCbt.object! bkAlly)
  -- (viii) Temporary spell grant (`Riding Red Hare Test`) + cleanup expiry
  let sp0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmRidingRedHare ⟨0⟩
  let spAtk := (namedPermanent sp0 "Foot Soldier W Test").id
  let spBlk := (namedPermanent sp0 "Foot Soldier G Test").id
  let spCardId := (handCardNamed sp0 ⟨0⟩ "Riding Red Hare Test").id
  let sp2 := Idle.settle (mustApply (proposeTargeted sp0 ⟨0⟩ spCardId (.permanent spAtk)) ⟨0⟩ .pay) 20
  let spCbt := hmAttackIntoBlockers sp2 #[spAtk]
  let spNext := hmNextMainOf sp2 ⟨0⟩
  let tempSpellOk :=
    sp2.hasHorsemanship (sp2.object! spAtk) &&
    sp2.power (sp2.object! spAtk) == 5 &&
    !spCbt.canBlock (spCbt.object! spBlk) (spCbt.object! spAtk) &&
    !spNext.hasHorsemanship (spNext.object! spAtk) &&
    spNext.power (spNext.object! spAtk) == 2
  -- (ix) Indefinite spell grant (`Riding the Dilu Horse Test`) persists across cleanup into next turn
  let ind0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmRidingDiluHorse ⟨0⟩
  let indAtk := (namedPermanent ind0 "Foot Soldier W Test").id
  let indBlk := (namedPermanent ind0 "Foot Soldier G Test").id
  let indCardId := (handCardNamed ind0 ⟨0⟩ "Riding the Dilu Horse Test").id
  let ind2 := Idle.settle (mustApply (proposeTargeted ind0 ⟨0⟩ indCardId (.permanent indAtk)) ⟨0⟩ .pay) 20
  let indNext := hmNextMainOf ind2 ⟨0⟩
  let indNextCbt := hmAttackIntoBlockers indNext #[indAtk]
  let indefSpellOk :=
    ind2.hasHorsemanship (ind2.object! indAtk) &&
    ind2.power (ind2.object! indAtk) == 4 &&
    indNext.hasHorsemanship (indNext.object! indAtk) &&
    indNext.power (indNext.object! indAtk) == 4 &&
    !indNextCbt.canBlock (indNextCbt.object! indBlk) (indNextCbt.object! indAtk)
  -- (x) Token creation with horsemanship (`Call Cavalry Test`)
  let tk0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmTokenSpell ⟨0⟩
  let tkVan := (namedPermanent tk0 "Foot Soldier G Test").id
  let tkRider := (namedPermanent tk0 "Wei Infantry Test").id
  let tkSpellId := (handCardNamed tk0 ⟨0⟩ "Call Cavalry Test").id
  let tk2 := Idle.settle (mustApply (mustApply tk0 ⟨0⟩ (.cast tkSpellId)) ⟨0⟩ .pay) 20
  let tkObj? := tk2.battlefield.find? fun o => o.printed.isToken && tk2.hasSubtype o .knight
  let tokenOk :=
    match tkObj? with
    | none => false
    | some kn =>
      let tk3 := tk2.createEffect
        (.layered (.objects #[kn.id]) (.abilities { keywords := #[Keyword.haste] } .none) .untilEndOfTurn)
      let tkCbt := hmAttackIntoBlockers tk3 #[kn.id]
      let knAtk := tkCbt.object! kn.id
      tkCbt.hasHorsemanship knAtk &&
      !tkCbt.canBlock (tkCbt.object! tkVan) knAtk &&
      tkCbt.canBlock (tkCbt.object! tkRider) knAtk
  -- (xi) Shared keywords (`Concerted Cavalry Test`: upkeep trigger shares horsemanship)
  let sh0 := addPermanent (addPermanent (addPermanent hmMain hmShareKeywords ⟨0⟩ ⟨0⟩) hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let shFoot := (namedPermanent sh0 "Foot Soldier W Test").id
  let shNext := hmNextMainOf sh0 ⟨0⟩
  let shareOk :=
    !sh0.hasHorsemanship (sh0.object! shFoot) &&
    shNext.hasHorsemanship (shNext.object! shFoot)
  globalOk && tribalOk && equipOk && auraOk && emblemOk && maxSpeedOk && solvedOk && infinityOk &&
    backupOk && tempSpellOk && indefSpellOk && tokenOk && shareOk

-- 5d. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies & predicates
#guard
  -- (i) `loseKeywords` & `loseAllAbilities` allow non-horsemanship blockers again
  let r0 := hmEveryColor (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let rAtk := (namedPermanent r0 "Shu Cavalry Test").id
  let rBlk := (namedPermanent r0 "Foot Soldier G Test").id
  let r1 := addToHand r0 hmLoseSpell ⟨0⟩
  let loseId := (handCardNamed r1 ⟨0⟩ "Dismount Test").id
  let r2 := Idle.settle (mustApply (proposeTargeted r1 ⟨0⟩ loseId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let rCbt := hmAttackIntoBlockers r2 #[rAtk]
  let loseKwOk := !r2.hasHorsemanship (r2.object! rAtk) && rCbt.canBlock (rCbt.object! rBlk) (rCbt.object! rAtk)
  let la1 := addToHand r0 hmLoseAllSpell ⟨0⟩
  let laId := (handCardNamed la1 ⟨0⟩ "Humble Rider Test").id
  let la2 := Idle.settle (mustApply (proposeTargeted la1 ⟨0⟩ laId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let laCbt := hmAttackIntoBlockers la2 #[rAtk]
  let loseAllOk := !la2.hasHorsemanship (la2.object! rAtk) && laCbt.canBlock (laCbt.object! rBlk) (laCbt.object! rAtk)
  -- (ii) CR 613.7a timestamps: lose-all THEN grant horsemanship → has horsemanship; grant THEN lose → no horsemanship
  let tsA := la2.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let tsB := r0.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[rAtk]) (.abilities {} (.loseKeywords #[Keyword.horsemanship])) .untilEndOfTurn)
  let timestampsOk := tsA.hasHorsemanship (tsA.object! rAtk) && !tsB.hasHorsemanship (tsB.object! rAtk)
  -- (iii) CR 101.2 `cantHaveKeywords`: static and one-shot spell forms suppress both printed and
  -- later-timestamped granted horsemanship (and the one-shot spell expires at cleanup)
  let ch0 := addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmCantHaveRule ⟨1⟩ ⟨1⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩
  let chAtk := (namedPermanent ch0 "Shu Cavalry Test").id
  let chBlk := (namedPermanent ch0 "Foot Soldier G Test").id
  let chRegrant := ch0.createEffect
    (.layered (.objects #[chAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let chCbt := hmAttackIntoBlockers chRegrant #[chAtk]
  let chSp0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨1⟩ 4) hmCantHaveSpell ⟨1⟩
  let chSpAtk := (namedPermanent chSp0 "Shu Cavalry Test").id
  let chSpId := (handCardNamed chSp0 ⟨1⟩ "Snare Mounts Test").id
  let chSp1 := mustApply chSp0 ⟨0⟩ .pass
  let chSp2 := Idle.settle (mustApply (mustApply chSp1 ⟨1⟩ (.cast chSpId)) ⟨1⟩ .pay) 20
  let chSpRegrant := chSp2.createEffect
    (.layered (.objects #[chSpAtk]) (.abilities { keywords := #[Keyword.horsemanship] } .none) .untilEndOfTurn)
  let chSpNext := hmNextMainOf chSp2 ⟨0⟩
  let cantHaveOk :=
    !ch0.hasHorsemanship (ch0.object! chAtk) &&
    !chRegrant.hasHorsemanship (chRegrant.object! chAtk) &&
    chCbt.canBlock (chCbt.object! chBlk) (chCbt.object! chAtk) &&
    !chSp2.hasHorsemanship (chSp2.object! chSpAtk) &&
    !chSpRegrant.hasHorsemanship (chSpRegrant.object! chSpAtk) &&
    chSpNext.hasHorsemanship (chSpNext.object! chSpAtk)
  -- (iv) CR 613.8 Layer 6 dependency: earlier "Creatures with horsemanship have lifelink"
  -- depends on later "Creatures you control have horsemanship"!
  let dp0 := addPermanent hmMain hmPredicateDepGrant ⟨0⟩ ⟨0⟩
  let dp1 := addPermanent dp0 hmBlkVanillaW ⟨0⟩ ⟨0⟩
  let dpFoot := (namedPermanent dp1 "Foot Soldier W Test").id
  let dp2 := addPermanent dp1 hmSunQuanLord ⟨0⟩ ⟨0⟩
  let depOk :=
    !dp1.hasHorsemanship (dp1.object! dpFoot) &&
    !dp1.hasLifelink (dp1.object! dpFoot) &&
    dp2.hasHorsemanship (dp2.object! dpFoot) &&
    dp2.hasLifelink (dp2.object! dpFoot)
  -- (v) Keyword predicates: lord pump, targeted destroy, "without horsemanship can't block",
  -- Rolling Earthquake ("each creature without horsemanship"), and off-battlefield graveyard query
  let pr0 := addToHand (hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmPredicateLord ⟨0⟩ ⟨0⟩) hmBlkVanillaW ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) hmPredicateKill ⟨0⟩
  let prRider := (namedPermanent pr0 "Shu Cavalry Test").id
  let prVan := (namedPermanent pr0 "Foot Soldier W Test").id
  let killId := (handCardNamed pr0 ⟨0⟩ "Unhorsing Strike Test").id
  let lordPumpOk :=
    pr0.power (pr0.object! prRider) == 3 && pr0.toughness (pr0.object! prRider) == 3 &&
    pr0.power (pr0.object! prVan) == 2 && pr0.toughness (pr0.object! prVan) == 2
  let prProposed := mustApply pr0 ⟨0⟩ (.cast killId)
  let killTargetOk :=
    hmIsErr (prProposed.apply ⟨0⟩ (.target (.permanent prVan))) &&
    hmIsOk (prProposed.apply ⟨0⟩ (.target (.permanent prRider)))
  let pr2 := Idle.settle (mustApply (mustApply prProposed ⟨0⟩ (.target (.permanent prRider))) ⟨0⟩ .pay) 20
  let gyMatchesOk :=
    (EvalExpr.evalObjects pr2 ({ controller := ⟨0⟩ } : EvalEnv)
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .horsemanship))]))).size == 1
  let wo0 := addPermanent (addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmWithoutBlockRule ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmWeiInfantry ⟨1⟩ ⟨1⟩
  let woAtk := (namedPermanent wo0 "Foot Soldier W Test").id
  let woVanBlk := (namedPermanent wo0 "Foot Soldier G Test").id
  let woRiderBlk := (namedPermanent wo0 "Wei Infantry Test").id
  let woCbt := hmAttackIntoBlockers wo0 #[woAtk]
  let withoutBlockOk :=
    !woCbt.canBlock (woCbt.object! woVanBlk) (woCbt.object! woAtk) &&
    woCbt.canBlock (woCbt.object! woRiderBlk) (woCbt.object! woAtk)
  -- Rolling Earthquake with X = 2: kills 2/2 without horsemanship, spares 2/2 with horsemanship, hits both players for 2
  let eqq0 := addToHand (hmEveryColor (addPermanent (addPermanent hmMain hmShuCavalry ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) hmRollingEarthquake ⟨0⟩
  let eqqId := (handCardNamed eqq0 ⟨0⟩ "Rolling Quake Test").id
  let eqqCast := mustApply (mustApply (mustApply eqq0 ⟨0⟩ (.cast eqqId)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let eqqDone := Idle.settle eqqCast 20
  let quakeOk :=
    onBattlefield eqqDone "Shu Cavalry Test" &&
    !onBattlefield eqqDone "Foot Soldier G Test" &&
    (eqqDone.player ⟨0⟩).life == 18 &&
    (eqqDone.player ⟨1⟩).life == 18
  loseKwOk && loseAllOk && timestampsOk && cantHaveOk && depOk &&
    lordPumpOk && killTargetOk && gyMatchesOk && withoutBlockOk && quakeOk

/-! ### 6. `Game.replayEvents` Determinism -/

#guard
  let g0 := addToHand (hmEveryColor (addPermanent (addPermanent (addPermanent hmMain hmBlkVanillaW ⟨0⟩ ⟨0⟩) hmBlkVanillaG ⟨1⟩ ⟨1⟩) hmBlkGreenRider ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) hmGrantSpell ⟨0⟩
  let atkId := (namedPermanent g0 "Foot Soldier W Test").id
  let vanId := (namedPermanent g0 "Foot Soldier G Test").id
  let riderId := (namedPermanent g0 "Green Rider Test").id
  let spId := (handCardNamed g0 ⟨0⟩ "Mount Up Test").id
  let g2 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ spId (.permanent atkId)) ⟨0⟩ .pay) 20
  let gBlk := hmAttackIntoBlockers g2 #[atkId]
  let gDone := hmFinishCombat gBlk #[(riderId, atkId)]
  let replayedBlk := g0.replayEvents (gBlk.events.extract g0.events.size gBlk.events.size)
  let replayedDone := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  replayedBlk.hasHorsemanship (replayedBlk.object! atkId) == gBlk.hasHorsemanship (gBlk.object! atkId) &&
  replayedBlk.canBlock (replayedBlk.object! vanId) (replayedBlk.object! atkId) == false &&
  replayedBlk.canBlock (replayedBlk.object! riderId) (replayedBlk.object! atkId) == true &&
  (replayedDone.player ⟨1⟩).life == (gDone.player ⟨1⟩).life &&
  onBattlefield replayedDone "Foot Soldier W Test" == onBattlefield gDone "Foot Soldier W Test" &&
  onBattlefield replayedDone "Green Rider Test" == onBattlefield gDone "Green Rider Test"

end Mtg.Engine.Tests.Horsemanship
end
