import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
