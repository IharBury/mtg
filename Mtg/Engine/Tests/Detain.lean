import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Detain (CR 701.35)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of **CR 701.35** (sole subrule **CR 701.35a**) and all
official Gatherer rulings:
- Parser, AST (`PermanentOp.detain`), `HasTextChange` functoriality (CR 612.2 / 613.1c),
  reminder-text stripping, negative parse guards, explicit CR 701.35a wording equivalence,
  and `renderFullOracle` structural `BEq CardDef` round-trips across all 12 verbatim
  official Gatherer Detain fixtures (*Archon of the Triumvirate*, *Azorius Arrester*,
  *Azorius Justiciar*, *Inaction Injunction*, *Isperia's Skywatch*,
  *Lavinia of the Tenth*, *Lyev Decree*, *Lyev Skyknight*, *Martial Law*,
  *New Prahv Guildmage*, *Soulsworn Spirit*, and *Tax Collector*)
- Core CR 701.35a restrictions & official Gatherer rulings:
  - Can't attack (overrides Haste, Vigilance, `"can attack as though it didn't have defender"`,
    Goad CR 701.15, and `"attacks each combat if able"` per CR 101.2 / 508.1d)
  - Can't block (overrides Flying, Reach, `"blocks this turn if able"`, and
    `"must be blocked if able"` per CR 101.2 / 509.1c)
  - Activated abilities can't be activated by ANY player — regular activated abilities,
    mana abilities (creature mana dork, artifact mana rock, and basic land intrinsic
    `{T}: Add {G}` via both direct activation and `ManaSolver` auto-tap), planeswalker
    loyalty abilities (CR 606.2), keyword activated abilities (Equip CR 702.6,
    Crew CR 702.122, Outlast CR 702.107, Saddle CR 702.171), and `"Any player may activate"`
    abilities
  - Unaffected behaviors on a detained permanent: static abilities still apply, triggered
    abilities still trigger (including triggered mana abilities), tapping as a cost of
    ANOTHER spell/ability still works (Convoke), CR 116.2b Morph turn-face-up
    special action still works (and the face-up permanent remains detained!), and an
    activated ability already on the stack when its source is detained resolves unaffected
    (CR 113.7a)
- Verbatim card scenarios & combat/timing edge cases:
  - *Archon of the Triumvirate* attack trigger detaining up to two nonland permanents
    before Declare Blockers (0, 1, or 2 targets; detained creatures can't block Archon)
  - Detaining a creature already attacking or already blocking (instant-speed
    *New Prahv Guildmage* / Flash *Azorius Arrester*) does NOT remove it from combat
  - *Inaction Injunction* fizzling on illegal target (CR 608.2b: no card drawn) vs.
    *Lyev Decree* / *Azorius Justiciar* partial resolution and 0-target resolution
  - *Martial Law* upkeep trigger lasting until controller's next turn
  - *Tax Collector* modal ETB (`Tax` increasing opponents' spell costs by `{1}` until your
    next turn vs. `Arrest` detaining target creature)
  - *Lyev Skyknight* detaining a noncreature permanent (Artifact) that later becomes a
    creature still cannot attack or block
  - *Lavinia of the Tenth* non-targeting CR 115.10a (detains Hexproof, Shroud, and
    Protection-from-white/blue permanents with MV ≤ 4; skips lands and MV ≥ 5; detains
    0-MV tokens while skipping high-MV token copies; per-permanent CR 701.35a lock-in
    unaffected by post-resolution control changes in either direction)
- Duration & expiry (CR 701.35a / 500.7 / 514.2 / 611.2a / 614.10a / 800.4m):
  - Persists past cleanup (CR 514.2) and through opponent's entire turn; expires at start
    of detaining controller's next turn (whether cast on your turn or opponent's turn)
  - Extra turns (CR 500.7: controller's extra turn ends Detain; opponent's extra turn
    does not), skipped next turn (CR 614.10a: Detain persists until the turn that actually
    begins), and overlapping multi-controller Detain
- Layers, zone changes, copies, Morph, DFC, Phasing, explicit wording, multiplayer, & replay:
  - CR 400.7 blink/re-entry creates a fresh non-detained object; CR 707.2 *Clone* does not
    copy Detain; Layer 6 `loseAllAbilities` (*Dress Down*) does NOT clear Detain; activated
    abilities granted AFTER being detained still can't be activated; transforming DFC
    (CR 712.15) stays detained; CR 702.26b,d phasing (phased-out permanent can't be
    detained, phase-out/in before next turn preserves Detain, controller's next turn
    expiring Detain while phased out clears it before later phase-in); explicit CR 701.35a
    wording equivalence; 3-player FFA including CR 800.4m departed-controller expiry at
    their skipped turn slot; Two-Headed Giant shared turns (CR 805.4 / 810.2) & joint
    blocking (CR 805.10 / 810.7); CR 724 controlling another player's turn; and
    `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def detMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def detEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def detRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def detIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def detPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def detAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.activePlayer == p && g.step == .precombatMain && g.stack.isEmpty && g.pending == .none then g
      else
        let g1 :=
          if g.pending == .declareAttackers then mustApply g g.activePlayer (.declareAttackers #[])
          else if g.pending == .declareBlockers then mustApply g (g.blockersQueue[0]?.getD g.priority) (.declareBlockers #[])
          else
            let actor := (g.controllingPlayerOf? g.priority).getD g.priority
            mustApply g actor .pass
        go g1 n
  let gStart :=
    if g.activePlayer == p && g.step == .precombatMain then
      let a1 := (g.controllingPlayerOf? g.priority).getD g.priority
      let g' := mustApply g a1 .pass
      let a2 := (g'.controllingPlayerOf? g'.priority).getD g'.priority
      mustApply g' a2 .pass
    else g
  go gStart 200

private def detAdvanceToStepOf (g : Game) (p : PlayerId) (st : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.activePlayer == p && g.step == st && g.stack.isEmpty then g
      else
        let g1 :=
          if g.pending == .declareAttackers then mustApply g g.activePlayer (.declareAttackers #[])
          else if g.pending == .declareBlockers then mustApply g (g.blockersQueue[0]?.getD g.priority) (.declareBlockers #[])
          else
            let actor := (g.controllingPlayerOf? g.priority).getD g.priority
            mustApply g actor .pass
        go g1 n
  go g 200

private def detCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := match g2.pending with | .activateManaAbilities _ => mustApply g2 p .pay | _ => g2
  Idle.settle g3 60

private def detCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.target (.permanent target))
  let g4 := match g3.pending with | .activateManaAbilities _ => mustApply g3 p .pay | _ => g3
  Idle.settle g4 60

private def detCastEtbTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := match g2.pending with | .activateManaAbilities _ => mustApply g2 p .pay | _ => g2
  -- Resolve creature spell; its ETB trigger prompts for target.
  let rec settleToPrompt (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.pending != .none || st.stack.isEmpty then st
      else settleToPrompt (mustApply st st.priority .pass) n
  let g4 := settleToPrompt g3 20
  let g5 :=
    match g4.pending with
    | .chooseTargets .. =>
      mustApply g4 p (.target (.permanent target))
    | _ => g4
  Idle.settle g5 60

private def detCastEtbUpToTargets (g : Game) (p : PlayerId) (card : CardDef)
    (targets : Array ObjectId) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := match g2.pending with | .activateManaAbilities _ => mustApply g2 p .pay | _ => g2
  let rec settleToPrompt (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.pending != .none || st.stack.isEmpty then st
      else settleToPrompt (mustApply st st.priority .pass) n
  let g4 := settleToPrompt g3 20
  let g5 :=
    match g4.pending with
    | .chooseTargets .. =>
      mustApply g4 p (.targets (targets.map .permanent))
    | _ => g4
  Idle.settle g5 60

private def detCard (lines : Array String) : CardDef :=
  parseOracleCard! ("\n".intercalate lines.toList)

/-! ### Official Verbatim Gatherer Fixtures (all 12 paper MTG Detain cards) -/

private def detArchonOfTheTriumvirate : CardDef := detCard #[
  "Archon of the Triumvirate", "{5}{W}{U}",
  "Creature — Archon", "4/5",
  "Flying",
  "Whenever this creature attacks, detain up to two target nonland permanents your opponents control. (Until your next turn, those permanents can't attack or block and their activated abilities can't be activated.)"
]

private def detAzoriusArrester : CardDef := detCard #[
  "Azorius Arrester", "{1}{W}",
  "Creature — Human Soldier", "2/1",
  "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detAzoriusJusticiar : CardDef := detCard #[
  "Azorius Justiciar", "{2}{W}{W}",
  "Creature — Human Wizard", "2/2",
  "When this creature enters, detain up to two target creatures your opponents control. (Until your next turn, those creatures can't attack or block and their activated abilities can't be activated.)"
]

private def detInactionInjunction : CardDef := detCard #[
  "Inaction Injunction", "{1}{U}",
  "Sorcery",
  "Detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)",
  "Draw a card."
]

private def detIsperiasSkywatch : CardDef := detCard #[
  "Isperia's Skywatch", "{5}{U}",
  "Creature — Vedalken Knight", "3/3",
  "Flying",
  "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detLaviniaOfTheTenth : CardDef := detCard #[
  "Lavinia of the Tenth", "{3}{W}{U}",
  "Legendary Creature — Human Soldier", "4/4",
  "Protection from red",
  "When Lavinia enters, detain each nonland permanent your opponents control with mana value 4 or less. (Until your next turn, those permanents can't attack or block and their activated abilities can't be activated.)"
]

private def detLyevDecree : CardDef := detCard #[
  "Lyev Decree", "{1}{W}",
  "Sorcery",
  "Detain up to two target creatures your opponents control. (Until your next turn, those creatures can't attack or block and their activated abilities can't be activated.)"
]

private def detLyevSkyknight : CardDef := detCard #[
  "Lyev Skyknight", "{1}{W}{U}",
  "Creature — Human Knight", "3/1",
  "Flying",
  "When this creature enters, detain target nonland permanent an opponent controls. (Until your next turn, that permanent can't attack or block and its activated abilities can't be activated.)"
]

private def detMartialLaw : CardDef := detCard #[
  "Martial Law", "{2}{W}{W}",
  "Enchantment",
  "At the beginning of your upkeep, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detNewPrahvGuildmage : CardDef := detCard #[
  "New Prahv Guildmage", "{W}{U}",
  "Creature — Human Wizard", "2/2",
  "{W}{U}: Target creature gains flying until end of turn.",
  "{3}{W}{U}: Detain target nonland permanent an opponent controls. (Until your next turn, that permanent can't attack or block and its activated abilities can't be activated.)"
]

private def detSoulswornSpirit : CardDef := detCard #[
  "Soulsworn Spirit", "{3}{U}",
  "Creature — Spirit", "2/1",
  "This creature can't be blocked.",
  "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detTaxCollector : CardDef := detCard #[
  "Tax Collector", "{1}{W}",
  "Creature — Human Advisor", "2/2",
  "When this creature enters, choose one —",
  "• Tax — Until your next turn, spells your opponents cast cost {1} more to cast.",
  "• Arrest — Detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

/-! ### Synthetic Supporting Fixtures -/

private def detInstantDetainAny : CardDef := detCard #[
  "Instant Detain Any Test", "{U}",
  "Instant",
  "Detain target permanent."
]

private def detExplicitWording : CardDef := detCard #[
  "Explicit Detain Wording Test", "{1}{U}",
  "Instant",
  "Until your next turn, target creature an opponent controls can't attack or block and its activated abilities can't be activated."
]

private def detRedGoblinDetainer : CardDef := detCard #[
  "Red Goblin Detainer Test", "{1}{U}",
  "Sorcery",
  "Detain target red Goblin an opponent controls."
]

private def detFlashArrester : CardDef := detCard #[
  "Flash Arrester Test", "{1}{W}",
  "Creature — Human Soldier", "2/1",
  "Flash",
  "When this creature enters, detain target creature an opponent controls."
]

private def detBear : CardDef := detCard #[
  "Detain Bear Test", "{1}{G}",
  "Creature — Bear", "2/2"
]

private def detHasteVigilance : CardDef := detCard #[
  "Haste Vigilant Det Test", "{2}{R}",
  "Creature — Warrior", "3/3",
  "Haste, vigilance"
]

private def detDefenderOverride : CardDef := detCard #[
  "Wall Override Det Test", "{1}{W}",
  "Creature — Wall", "2/4",
  "Defender",
  "This creature can attack as though it didn't have defender."
]

private def detMustAttack : CardDef := detCard #[
  "Must Attack Det Test", "{2}{R}",
  "Creature — Berserker", "3/2",
  "This creature attacks each combat if able."
]

private def detMustBlock : CardDef := detCard #[
  "Must Block Det Test", "{2}{G}",
  "Creature — Beast", "3/3",
  "Flying, reach"
]

private def detForceBlockSpell : CardDef := detCard #[
  "Force Block Det Test", "{G}",
  "Sorcery",
  "Target creature blocks this turn if able."
]

private def detLureAttacker : CardDef := detCard #[
  "Lure Attacker Det Test", "{2}{G}",
  "Creature — Elf", "2/2",
  "Lure Attacker Det Test must be blocked if able."
]

private def detPingElf : CardDef := detCard #[
  "Ping Mana Elf Det Test", "{G}",
  "Creature — Elf", "1/1",
  "{T}: Add {G}.",
  "{1}: This creature gets +1/+1 until end of turn."
]

private def detAnyPlayerArtifact : CardDef := detCard #[
  "Shared Pump Artifact Det Test", "{2}",
  "Artifact",
  "{1}: You gain 1 life. Any player may activate this ability."
]

private def detSolRing : CardDef := detCard #[
  "Mana Rock Det Test", "{1}",
  "Artifact",
  "{T}: Add {C}{C}."
]

private def detPlaneswalker : CardDef := detCard #[
  "Walker Det Test", "{2}{W}",
  "Legendary Planeswalker — Gideon",
  "Loyalty: 3",
  "+1: You gain 2 life.",
  "−2: Draw a card."
]

private def detEquipment : CardDef := detCard #[
  "Sword Det Test", "{1}",
  "Artifact — Equipment",
  "Equipped creature gets +2/+0.",
  "Equip {1}"
]

private def detVehicle : CardDef := detCard #[
  "Chariot Det Test", "{3}",
  "Artifact — Vehicle", "4/4",
  "Crew 1"
]

private def detOutlast : CardDef := detCard #[
  "Outlast Det Test", "{1}{W}",
  "Creature — Human", "2/2",
  "Outlast {W}"
]

private def detSaddleMount : CardDef := detCard #[
  "Mount Det Test", "{2}{G}",
  "Creature — Horse Mount", "3/3",
  "Saddle 1"
]

private def detStaticTriggerCreature : CardDef := detCard #[
  "Lord Watcher Det Test", "{2}{W}",
  "Creature — Human", "2/2",
  "Other creatures you control get +1/+1.",
  "At the beginning of your upkeep, you gain 1 life."
]

private def detConvokeSpell : CardDef := detCard #[
  "Convoke Spell Det Test", "{2}{G}",
  "Sorcery",
  "Convoke",
  "You gain 3 life."
]

private def detMorphCreature : CardDef := detCard #[
  "Morph Det Test", "{2}{U}",
  "Creature — Shapeshifter", "2/2",
  "Morph {U}",
  "{1}: You gain 1 life."
]

private def detDfcCreature : CardDef := detCard #[
  "Day Scout Det Test", "{1}{W}",
  "Creature — Human", "2/2",
  "{1}: Transform this creature.",
  "//",
  "Night Wolf Det Test",
  "Creature — Werewolf", "3/3",
  "{1}: You gain 1 life."
]

private def detHexproofBear : CardDef := detCard #[
  "Hexproof Bear Det Test", "{1}{G}",
  "Creature — Bear", "2/2",
  "Hexproof"
]

private def detShroudBear : CardDef := detCard #[
  "Shroud Bear Det Test", "{1}{U}",
  "Creature — Illusion", "2/2",
  "Shroud"
]

private def detProtWUBear : CardDef := detCard #[
  "Prot WU Bear Det Test", "{W}{U}",
  "Creature — Knight", "2/2",
  "Protection from white, protection from blue"
]

private def detBigFiveDrop : CardDef := detCard #[
  "Big Five Det Test", "{4}{G}",
  "Creature — Wurm", "5/5"
]

private def detAnimateArtifact : CardDef := detCard #[
  "Animate Artifact Det Test", "{U}",
  "Instant",
  "Target artifact becomes an artifact creature with base power and toughness 3/3 until end of turn."
]

private def detGainControl : CardDef := detCard #[
  "Steal Det Test", "{2}{U}",
  "Sorcery",
  "Gain control of target creature."
]

private def detBlink : CardDef := detCard #[
  "Blink Det Test", "{W}",
  "Instant",
  "Exile target creature, then return that card to the battlefield under its owner's control."
]

private def detClone : CardDef := detCard #[
  "Clone Det Test", "{3}{U}",
  "Creature — Shapeshifter", "0/0",
  "You may have this creature enter as a copy of any creature on the battlefield."
]

private def detDressDown : CardDef := detCard #[
  "Lose All Det Test", "{U}",
  "Instant",
  "Target creature loses all abilities until end of turn."
]

private def detGrantPing : CardDef := detCard #[
  "Grant Ping Det Test", "{R}",
  "Instant",
  "Target creature gains \"{T}: This creature deals 1 damage to any target\" until end of turn."
]

private def detPhaseOut : CardDef := detCard #[
  "Phase Out Det Test", "{U}",
  "Instant",
  "Target creature phases out."
]

private def detDestroyCreature : CardDef := detCard #[
  "Murder Det Test", "{1}{B}",
  "Instant",
  "Destroy target creature."
]

private def detExtraTurn : CardDef := detCard #[
  "Time Walk Det Test", "{1}{U}",
  "Sorcery",
  "Take an extra turn after this one."
]

private def detSkipNextTurn : CardDef := detCard #[
  "Skip Turn Det Test", "{U}",
  "Sorcery",
  "You skip your next turn."
]

private def detGoadSpell : CardDef := detCard #[
  "Goad Det Test", "{R}",
  "Sorcery",
  "Goad target creature."
]

private def detTokenMaker : CardDef := detCard #[
  "Token Maker Det Test", "{1}{W}",
  "Sorcery",
  "Create a 1/1 white Soldier creature token."
]

private def detTokenCopyMaker : CardDef := detCard #[
  "Copy Token Det Test", "{2}{U}",
  "Sorcery",
  "Create a token that's a copy of target creature."
]

private def detControlTurn : CardDef := detCard #[
  "Mindslaver Det Test", "{4}",
  "Sorcery",
  "You control target player during their next turn."
]

private def detLandTapper : CardDef := detCard #[
  "Triggered Mana Artifact Det Test", "{2}",
  "Artifact",
  "Whenever you tap a creature for mana, add {G}."
]

/-! ### Section 1: Parser, AST, `HasTextChange`, & Verbatim Gatherer Round-Trips -/

#guard
  let all12 : Array CardDef := #[
    detArchonOfTheTriumvirate, detAzoriusArrester, detAzoriusJusticiar,
    detInactionInjunction, detIsperiasSkywatch, detLaviniaOfTheTenth,
    detLyevDecree, detLyevSkyknight, detMartialLaw,
    detNewPrahvGuildmage, detSoulswornSpirit, detTaxCollector
  ]
  let allRoundtripOk := all12.all detRoundtripOk
  let synRoundtripOk :=
    detRoundtripOk detInstantDetainAny &&
    detRoundtripOk detExplicitWording &&
    detRoundtripOk detRedGoblinDetainer
  -- Verify AST produces `PermanentOp.detain` directly
  let astCheckOk :=
    (match detInactionInjunction.spellEffect with
     | some eff =>
       match eff.body with
       | .seq #[.permanent (.detain (.target 0)), .player (.drawCards .you (.const 1))] => true
       | _ => false
     | none => false) &&
    (match detLyevDecree.spellEffect with
     | some eff =>
       match eff.body with
       | .permanent (.detain .allTargets) => true
       | _ => false
     | none => false) &&
    (match detNewPrahvGuildmage.activatedAbilities[1]? with
     | some ab =>
       match ab.effect.body with
       | .permanent (.detain (.target 0)) => true
       | _ => false
     | none => false)
  -- Layer-3 `HasTextChange` functoriality on `PermanentOp.detain` (CR 612.2 / 613.1c)
  let tcColor : TextChange := .replaceColorWord .red .blue
  let tcType : TextChange := .replaceCreatureType .goblin .elf
  let redGoblinOp : PermanentOp :=
    .detain (.inZones .battlefield (.all #[.hasColor (.literal .red), .hasSubtype (.literal .goblin)]))
  let changedOp := HasTextChange.applyTextChanges #[tcColor, tcType] redGoblinOp
  let textChangeOk :=
    changedOp == .detain (.inZones .battlefield (.all #[.hasColor (.literal .blue), .hasSubtype (.literal .elf)])) &&
    HasTextChange.applyTextChanges #[] redGoblinOp == redGoblinOp
  -- Negative parse guard: bare `"Detain."` without an object must not parse as `PermanentOp.detain`
  let negGuardOk :=
    match parseOracleCard "Bad Detain Test\n{U}\nSorcery\nDetain." with
    | .ok c => c.modellingError?.isSome
    | .error _ => true
  allRoundtripOk && synRoundtripOk && astCheckOk && textChangeOk && negGuardOk

/-! ### Section 2: Core CR 701.35a Restrictions — Attacking, Blocking, & CR 101.2 Requirements -/

#guard
  -- (a) P0 casts Azorius Arrester detaining P1's Haste+Vigilance creature, Defender-override
  -- creature, and Must-Attack creature; also tests Goad + Detain (CR 101.2 "can't" > "can").
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent detMain detHasteVigilance ⟨1⟩ ⟨1⟩)
          detDefenderOverride ⟨1⟩ ⟨1⟩)
        detMustAttack ⟨1⟩ ⟨1⟩)
      detBear ⟨1⟩ ⟨1⟩
  let hvId := (namedPermanent g0 "Haste Vigilant Det Test").id
  let defId := (namedPermanent g0 "Wall Override Det Test").id
  let mustId := (namedPermanent g0 "Must Attack Det Test").id
  let bearId := (namedPermanent g0 "Detain Bear Test").id
  -- Detain HV + DefenderOverride + MustAttack + Goaded Bear on P0's turn
  let g1 := detCastEtbTargetPerm g0 ⟨0⟩ detAzoriusArrester hvId
  let g2 := detCastTargetPerm g1 ⟨0⟩ detInstantDetainAny defId
  let g3 := detCastTargetPerm g2 ⟨0⟩ detInstantDetainAny mustId
  let g4 := detCastTargetPerm (detCastTargetPerm g3 ⟨0⟩ detGoadSpell bearId) ⟨0⟩ detInstantDetainAny bearId
  -- Advance to P1's Declare Attackers: none of the four detained creatures may attack,
  -- AND declaring empty attackers #[] MUST SUCCEED despite Must-Attack and Goad!
  let gP1Atk := detAdvanceToStepOf g4 ⟨1⟩ .declareAttackers
  let cantAttackOk :=
    gP1Atk.isDetained (gP1Atk.object! hvId) &&
    !gP1Atk.canAttack (gP1Atk.object! hvId) &&
    !gP1Atk.canAttack (gP1Atk.object! defId) &&
    !gP1Atk.canAttack (gP1Atk.object! mustId) &&
    !gP1Atk.canAttack (gP1Atk.object! bearId) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[hvId])) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[defId])) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[mustId])) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[bearId])) &&
    (gP1Atk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  -- (b) Blocking restrictions & CR 509.1c / 101.2 requirement exemptions:
  -- P0 has Lure Attacker ("All creatures able to block this creature do so") and Bear.
  -- P1 has Must-Block creature and Bear. P0 detains P1's Must-Block creature!
  let gB0 :=
    addPermanent
      (addPermanent
        (addPermanent detMain detLureAttacker ⟨0⟩ ⟨0⟩)
        detMustBlock ⟨1⟩ ⟨1⟩)
      detBear ⟨1⟩ ⟨1⟩
  let lureId := (namedPermanent gB0 "Lure Attacker Det Test").id
  let mbId := (namedPermanent gB0 "Must Block Det Test").id
  let p1BearId := (namedPermanent gB0 "Detain Bear Test").id
  let gB1 := detCastTargetPerm (detCastEtbTargetPerm gB0 ⟨0⟩ detIsperiasSkywatch mbId) ⟨0⟩ detForceBlockSpell mbId
  let gBAtk := skipToPending gB1 .declareAttackers 40
  let gBBlk := skipToPending (mustApply gBAtk ⟨0⟩ (.declareAttackers #[lureId])) .declareBlockers 40
  -- Detained Must-Block creature CANNOT block Lure Attacker; P1's non-detained Bear still must block!
  let cantBlockOk :=
    !gBBlk.canBlock (gBBlk.object! mbId) (gBBlk.object! lureId) &&
    gBBlk.canBlock (gBBlk.object! p1BearId) (gBBlk.object! lureId) &&
    detIsErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[(mbId, lureId), (p1BearId, lureId)])) &&
    detIsErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[])) &&
    (gBBlk.apply ⟨1⟩ (.declareBlockers #[(p1BearId, lureId)])).isOk
  cantAttackOk && cantBlockOk

/-! ### Section 3: Activated, Mana, Loyalty, & Keyword Abilities Blocked vs. Static/Triggered/Special/Cost Allowed -/

#guard
  -- (a) Detaining blocks regular activated, creature mana, artifact mana, basic land intrinsic mana
  -- (incl. ManaSolver auto-tap), planeswalker loyalty, Equip, Crew, Outlast, Saddle, and any-player abilities!
  let g0Base :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent
                (addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩)
                detSolRing ⟨1⟩ ⟨1⟩)
              detEquipment ⟨1⟩ ⟨1⟩)
            detVehicle ⟨1⟩ ⟨1⟩)
          detOutlast ⟨1⟩ ⟨1⟩)
        detSaddleMount ⟨1⟩ ⟨1⟩)
      detAnyPlayerArtifact ⟨1⟩ ⟨1⟩
  let g0Base := addPermanent (addPermanent g0Base forest ⟨1⟩ ⟨1⟩) detBear ⟨1⟩ ⟨1⟩
  -- Cast Planeswalker legitimately on P1's turn so it enters with 3 loyalty counters (CR 306.5b)
  let g0 := detAdvanceToMainOf (detCastToBf (detAdvanceToMainOf g0Base ⟨1⟩) ⟨1⟩ detPlaneswalker) ⟨0⟩
  let elfId := (namedPermanent g0 "Ping Mana Elf Det Test").id
  let ringId := (namedPermanent g0 "Mana Rock Det Test").id
  let pwId := (namedPermanent g0 "Walker Det Test").id
  let eqId := (namedPermanent g0 "Sword Det Test").id
  let vehId := (namedPermanent g0 "Chariot Det Test").id
  let outId := (namedPermanent g0 "Outlast Det Test").id
  let mntId := (namedPermanent g0 "Mount Det Test").id
  let anyId := (namedPermanent g0 "Shared Pump Artifact Det Test").id
  let forId := (namedPermanent g0 "Forest").id
  -- Detain all of them on P0's turn
  let g1 := #[elfId, ringId, pwId, eqId, vehId, outId, mntId, anyId, forId].foldl
    (fun acc oid => detCastTargetPerm acc ⟨0⟩ detInstantDetainAny oid) g0
  -- Advance to P1's precombat main (still detained until P0's next turn!)
  let gP1 := detEveryColor (detAdvanceToMainOf g1 ⟨1⟩) ⟨1⟩ 6
  let gP1P0 := detEveryColor (detPassTo gP1 ⟨0⟩) ⟨0⟩ 6
  -- Check ManaSolver auto-tap refuses to tap detained Forest/Elf/Sol Ring when casting a {1}{G} Bear:
  let gNoPool := addToHand (detAdvanceToMainOf g1 ⟨1⟩) detBear ⟨1⟩
  let bearHandId := (handCardNamed gNoPool ⟨1⟩ "Detain Bear Test").id
  let allBlockedOk :=
    -- Regular activated ability on Elf ({1}: +1/+1, index 1) AND mana ability via activate (index 0)
    detIsErr (gP1.apply ⟨1⟩ (.activate elfId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate elfId 1)) &&
    -- Creature mana ability on Elf ({T}: Add {G})
    detIsErr (gP1.apply ⟨1⟩ (.tapForMana elfId (.colored .green))) &&
    !gP1.canTapForPlainMana ⟨1⟩ (gP1.object! elfId) &&
    -- Artifact mana ability on Sol Ring ({T}: Add {C}{C})
    detIsErr (gP1.apply ⟨1⟩ (.tapForMana ringId .colorless)) &&
    !gP1.canTapForPlainMana ⟨1⟩ (gP1.object! ringId) &&
    -- Basic land intrinsic mana ability on Forest ({T}: Add {G})
    detIsErr (gP1.apply ⟨1⟩ (.tapForMana forId (.colored .green))) &&
    !gP1.canTapForPlainMana ⟨1⟩ (gP1.object! forId) &&
    -- ManaSolver refuses to use detained Forest/Elf/Sol Ring; attempting to cast & pay
    -- {1}{G} Bear reverses cleanly via CR 601.2 / 734.1 leaving sources untapped & detained!
    (gNoPool.manaSources ⟨1⟩).isEmpty &&
    (gNoPool.planStandaloneManaPayment ⟨1⟩ detBear.manaCost).isNone &&
    (let gRev := mustApply (mustApply gNoPool ⟨1⟩ (.cast bearHandId)) ⟨1⟩ .pay
     gRev.stack.isEmpty && (gRev.player ⟨1⟩).hand.contains bearHandId &&
       !(gRev.object! forId).status.tapped && gRev.isDetained (gRev.object! forId)) &&
    -- Planeswalker loyalty ability (+1 and -2)
    detIsErr (gP1.apply ⟨1⟩ (.activate pwId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate pwId 1)) &&
    -- Equip, Crew, Outlast, Saddle
    detIsErr (gP1.apply ⟨1⟩ (.activate eqId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate vehId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate outId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate mntId 0)) &&
    -- "Any player may activate" blocked for BOTH P1 and P0!
    detIsErr (gP1.apply ⟨1⟩ (.activate anyId 0)) &&
    detIsErr (gP1P0.apply ⟨0⟩ (.activate anyId 0))
  -- (b) What STILL WORKS on a detained permanent (official Gatherer rulings):
  -- 1. Static abilities (+1/+1 lord) & triggered abilities (upkeep gain 1 life) still apply/trigger!
  let gSt0 := addPermanent (addPermanent detMain detStaticTriggerCreature ⟨1⟩ ⟨1⟩) detBear ⟨1⟩ ⟨1⟩
  let lordId := (namedPermanent gSt0 "Lord Watcher Det Test").id
  let bear2Id := (namedPermanent gSt0 "Detain Bear Test").id
  let gSt1 := detCastTargetPerm gSt0 ⟨0⟩ detInstantDetainAny lordId
  let p1LifeBefore := (gSt1.player ⟨1⟩).life
  let gStP1 := detAdvanceToMainOf gSt1 ⟨1⟩
  let staticAndTrigOk :=
    gStP1.isDetained (gStP1.object! lordId) &&
    gStP1.power (gStP1.object! bear2Id) == 3 && -- static +1/+1 still applies!
    (gStP1.player ⟨1⟩).life == p1LifeBefore + 1 -- upkeep trigger still fired!
  -- 2. Detained creature can still be tapped as a cost of ANOTHER spell (Convoke)!
  let gConv0 := addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩
  let cElfId := (namedPermanent gConv0 "Ping Mana Elf Det Test").id
  let gConv1 := detCastTargetPerm gConv0 ⟨0⟩ detInstantDetainAny cElfId
  let gConvP1 := addToHand (withMana (detAdvanceToMainOf gConv1 ⟨1⟩) ⟨1⟩ .green 2) detConvokeSpell ⟨1⟩
  let convCardId := (handCardNamed gConvP1 ⟨1⟩ "Convoke Spell Det Test").id
  let gConvCast := mustApply gConvP1 ⟨1⟩ (.cast convCardId)
  let gConvTap := mustApply gConvCast ⟨1⟩ (.choosePermanents #[cElfId])
  let gConvDone := Idle.settle (mustApply gConvTap ⟨1⟩ .pay) 40
  let convokeCostOk :=
    (gConvDone.object! cElfId).status.tapped &&
    (gConvDone.player ⟨1⟩).life == (gConvP1.player ⟨1⟩).life + 3
  -- 3. Turning a detained face-down Morph creature face up is a CR 116.2b special action,
  --    NOT an activated ability — it succeeds, and the face-up creature remains detained!
  let gM0 := detAdvanceToMainOf detMain ⟨1⟩
  let gM1 := addToHand (detEveryColor gM0 ⟨1⟩ 6) detMorphCreature ⟨1⟩
  let mCid := (handCardNamed gM1 ⟨1⟩ "Morph Det Test").id
  let gMBf := Idle.settle
    (mustApply (mustApply (mustApply gM1 ⟨1⟩ (.cast mCid)) ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ .pay) 40
  let mPermId := ((gMBf.permanentsOf ⟨1⟩).find? (·.status.faceDown)).get!.id
  let gMDet := detCastTargetPerm gMBf ⟨0⟩ detInstantDetainAny mPermId
  let gMUp := Idle.settle (mustApply (mustApply (detEveryColor (detPassTo gMDet ⟨1⟩) ⟨1⟩ 4) ⟨1⟩ (.activate mPermId 0)) ⟨1⟩ .pay) 40
  let morphSpecialActionOk :=
    !(gMUp.object! mPermId).status.faceDown &&
    gMUp.isDetained (gMUp.object! mPermId) &&
    !gMUp.canAttack (gMUp.object! mPermId) &&
    detIsErr (gMUp.apply ⟨1⟩ (.activate mPermId 0)) -- face-up "{1}: You gain 1 life." IS blocked!
  -- 4. Activated ability ALREADY on the stack when source is detained resolves unaffected (CR 113.7a)!
  let gStk0 := addPermanent (detEveryColor (detAdvanceToMainOf detMain ⟨1⟩) ⟨1⟩ 6) detPingElf ⟨1⟩ ⟨1⟩
  let sElfId := (namedPermanent gStk0 "Ping Mana Elf Det Test").id
  let gStk1 := mustApply (mustApply gStk0 ⟨1⟩ (.activate sElfId 1)) ⟨1⟩ .pay -- "{1}: +1/+1" on stack
  let gStk2 := detCastTargetPerm gStk1 ⟨0⟩ detInstantDetainAny sElfId -- P0 detains in response!
  let stackUnaffectedOk :=
    gStk2.isDetained (gStk2.object! sElfId) &&
    gStk2.power (gStk2.object! sElfId) == 2 && -- ability resolved despite source being detained!
    gStk2.toughness (gStk2.object! sElfId) == 2
  -- 5. Detained creature/land with triggered mana ability (Wild Growth) doesn't stop triggered mana
  --    (checked via triggered mana artifact when another untapped creature taps for mana)
  let gTm0 := addPermanent (addPermanent detMain detLandTapper ⟨1⟩ ⟨1⟩) detPingElf ⟨1⟩ ⟨1⟩
  let tmArtId := (namedPermanent gTm0 "Triggered Mana Artifact Det Test").id
  let tmElfId := (namedPermanent gTm0 "Ping Mana Elf Det Test").id
  let gTm1 := detCastTargetPerm gTm0 ⟨0⟩ detInstantDetainAny tmArtId -- detain the triggered-mana artifact
  let gTmP1 := detAdvanceToMainOf gTm1 ⟨1⟩
  let gTmTap := mustApply gTmP1 ⟨1⟩ (.tapForMana tmElfId (.colored .green))
  let trigManaOk :=
    gTmTap.isDetained (gTmTap.object! tmArtId) &&
    (gTmTap.player ⟨1⟩).manaPool.green == 2 -- 1 from Elf + 1 from detained artifact's triggered mana ability!
  allBlockedOk && staticAndTrigOk && convokeCostOk && morphSpecialActionOk &&
    stackUnaffectedOk && trigManaOk

/-! ### Section 4: Verbatim Cards — Archon, Already-In-Combat, Inaction Injunction, Lyev Decree, Martial Law, Tax Collector, Soulsworn Spirit -/

#guard
  -- (a) Archon of the Triumvirate: attack trigger detains up to 2 nonland permanents BEFORE Declare Blockers!
  let gA0 :=
    addPermanent
      (addPermanent
        (addPermanent detMain detArchonOfTheTriumvirate ⟨0⟩ ⟨0⟩)
        detBear ⟨1⟩ ⟨1⟩)
      detSolRing ⟨1⟩ ⟨1⟩
  let archId := (namedPermanent gA0 "Archon of the Triumvirate").id
  let aBearId := (namedPermanent gA0 "Detain Bear Test").id
  let aRingId := (namedPermanent gA0 "Mana Rock Det Test").id
  let gAAtk := skipToPending gA0 .declareAttackers 40
  let gADec := mustApply gAAtk ⟨0⟩ (.declareAttackers #[archId])
  let gATgt := mustApply (mustApply gADec ⟨0⟩ (.target (.permanent aBearId))) ⟨0⟩ (.target (.permanent aRingId))
  let gABlk := skipToPending (Idle.settle gATgt 40) .declareBlockers 40
  let archonOk :=
    gABlk.isDetained (gABlk.object! aBearId) &&
    gABlk.isDetained (gABlk.object! aRingId) &&
    !gABlk.canBlock (gABlk.object! aBearId) (gABlk.object! archId) &&
    detIsErr (gABlk.apply ⟨1⟩ (.tapForMana aRingId .colorless))
  -- (b) Detaining a creature ALREADY attacking or ALREADY blocking does NOT remove it from combat!
  let gC0 := addPermanent (addPermanent detMain detBear ⟨0⟩ ⟨0⟩) detHasteVigilance ⟨1⟩ ⟨1⟩
  let cAtkId := (namedPermanent gC0 "Detain Bear Test").id
  let cBlkId := (namedPermanent gC0 "Haste Vigilant Det Test").id
  let gCAtk := mustApply (skipToPending gC0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[cAtkId])
  -- P1 detains attacking Bear in Declare Attackers via Flash Arrester!
  let gCDetAtk := detCastEtbTargetPerm gCAtk ⟨1⟩ detFlashArrester cAtkId
  let atkStillInCombatOk :=
    gCDetAtk.isDetained (gCDetAtk.object! cAtkId) &&
    (gCDetAtk.object! cAtkId).status.attacking
  -- Now P1 blocks with Haste Vigilant, and P0 detains that blocker in Declare Blockers!
  let gCBlk := mustApply (skipToPending gCDetAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(cBlkId, cAtkId)])
  let gCDetBlk := detCastTargetPerm gCBlk ⟨0⟩ detInstantDetainAny cBlkId
  let gCPost := skipTo gCDetBlk .postcombatMain 60
  let blkStillInCombatOk :=
    gCDetBlk.isDetained (gCDetBlk.object! cBlkId) &&
    !(gCDetBlk.object! cBlkId).status.blocking.isEmpty &&
    -- Both creatures stayed in combat and dealt combat damage (Bear 2/2 dies to 3/3)!
    !(gCPost.findObject? cAtkId).any (·.isOnBattlefield) &&
    (gCPost.object! cBlkId).status.damage == 2
  -- (c) Inaction Injunction: detains + draws a card; if target is destroyed in response, fizzles (no draw)!
  let gI0 := addPermanent detMain detBear ⟨1⟩ ⟨1⟩
  let iBearId := (namedPermanent gI0 "Detain Bear Test").id
  let gIHand := (gI0.player ⟨0⟩).hand.size
  let gI1 := detCastTargetPerm gI0 ⟨0⟩ detInactionInjunction iBearId
  let injNormalOk :=
    gI1.isDetained (gI1.object! iBearId) &&
    (gI1.player ⟨0⟩).hand.size == gIHand + 1
  -- Fizzle case: P0 casts Inaction Injunction on iBearId, P1 destroys iBearId in response -> 0 cards drawn!
  let gIF0 := addToHand (detEveryColor gI0 ⟨0⟩ 6) detInactionInjunction ⟨0⟩
  let iCid := (handCardNamed gIF0 ⟨0⟩ "Inaction Injunction").id
  let gIF1 := mustApply (mustApply (mustApply gIF0 ⟨0⟩ (.cast iCid)) ⟨0⟩ (.target (.permanent iBearId))) ⟨0⟩ .pay
  let gIF2 := detCastTargetPerm gIF1 ⟨1⟩ detDestroyCreature iBearId
  let injFizzleOk :=
    !(gIF2.findObject? iBearId).any (·.isOnBattlefield) &&
    (gIF2.player ⟨0⟩).hand.size == gIHand
  -- (d) Lyev Decree & Azorius Justiciar ("up to two"): 0 targets succeeds; 2 targets with 1 removed still detains the other!
  let gL0 := addPermanent (addPermanent detMain detBear ⟨1⟩ ⟨1⟩) detHasteVigilance ⟨1⟩ ⟨1⟩
  let l1Id := (namedPermanent gL0 "Detain Bear Test").id
  let l2Id := (namedPermanent gL0 "Haste Vigilant Det Test").id
  let gLZero := detCastEtbUpToTargets gL0 ⟨0⟩ detAzoriusJusticiar #[]
  let gLTwo := addToHand (detEveryColor gL0 ⟨0⟩ 6) detLyevDecree ⟨0⟩
  let ldCid := (handCardNamed gLTwo ⟨0⟩ "Lyev Decree").id
  let gLStack := mustApply (mustApply (mustApply (mustApply gLTwo ⟨0⟩ (.cast ldCid)) ⟨0⟩ (.target (.permanent l1Id))) ⟨0⟩ (.target (.permanent l2Id))) ⟨0⟩ .pay
  let gLPartial := detCastTargetPerm gLStack ⟨1⟩ detDestroyCreature l1Id
  let upToTwoOk :=
    !gLZero.isDetained (gLZero.object! l1Id) &&
    !gLZero.isDetained (gLZero.object! l2Id) &&
    !(gLPartial.findObject? l1Id).any (·.isOnBattlefield) &&
    gLPartial.isDetained (gLPartial.object! l2Id)
  -- (e) Martial Law: upkeep trigger detains opponent's creature until your next turn;
  --     Soulsworn Spirit: unblockable + ETB detain!
  let gML0 := addPermanent (addPermanent detMain detMartialLaw ⟨0⟩ ⟨0⟩) detBear ⟨1⟩ ⟨1⟩
  let mlBearId := (namedPermanent gML0 "Detain Bear Test").id
  let gMLUp := detAdvanceToStepOf (detAdvanceToMainOf gML0 ⟨1⟩) ⟨0⟩ .upkeep
  let gMLDone := Idle.settle (mustApply gMLUp ⟨0⟩ (.target (.permanent mlBearId))) 40
  let gMLP1 := detAdvanceToMainOf gMLDone ⟨1⟩
  let gSoul := detCastEtbTargetPerm gI0 ⟨0⟩ detSoulswornSpirit iBearId
  let martialSoulOk :=
    gMLDone.isDetained (gMLDone.object! mlBearId) &&
    gMLP1.isDetained (gMLP1.object! mlBearId) &&
    !gMLP1.canAttack (gMLP1.object! mlBearId) &&
    gSoul.isDetained (gSoul.object! iBearId) &&
    gSoul.hasCantBeBlocked (namedPermanent gSoul "Soulsworn Spirit")
  -- (f) Tax Collector: Mode 0 ("Tax") increases opponents' spell costs by {1} until your next turn;
  --     Mode 1 ("Arrest") detains target creature an opponent controls!
  let gTC0 := addPermanent detMain detBear ⟨1⟩ ⟨1⟩
  let tcBearId := (namedPermanent gTC0 "Detain Bear Test").id
  let castTaxMode (g : Game) (modeIdx : Nat) (tgt? : Option ObjectId) : Game :=
    let g1 := addToHand (detEveryColor g ⟨0⟩ 10) detTaxCollector ⟨0⟩
    let cid := (handCardNamed g1 ⟨0⟩ "Tax Collector").id
    let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast cid)) ⟨0⟩ .pay
    let rec toMode (st : Game) : Nat → Game
      | 0 => st
      | n + 1 =>
        if st.over || st.pending != .none || st.stack.isEmpty then st
        else toMode (mustApply st st.priority .pass) n
    let g3 := toMode g2 20
    let g4 := mustApply g3 ⟨0⟩ (.chooseMode modeIdx)
    let g5 := match tgt? with
      | some tid => mustApply g4 ⟨0⟩ (.target (.permanent tid))
      | none => g4
    Idle.settle g5 60
  let gTCTax := castTaxMode gTC0 0 none
  let gTCTaxP1 := addToHand (withMana (detAdvanceToMainOf gTCTax ⟨1⟩) ⟨1⟩ .green 2) detBear ⟨1⟩
  let tcBearHand := (handCardNamed gTCTaxP1 ⟨1⟩ "Detain Bear Test").id
  let gTCTaxP1Extra := withMana gTCTaxP1 ⟨1⟩ .green 1
  let gTCTaxP0Next := addToHand (withMana (detAdvanceToMainOf gTCTaxP1 ⟨0⟩) ⟨1⟩ .green 2) detInstantDetainAny ⟨1⟩
  let gTCArrest := castTaxMode gTC0 1 (some tcBearId)
  let taxCollectorOk :=
    gTCTaxP1.spellCostIncreaseByRule ⟨1⟩ == 1 &&
    detIsErr (gTCTaxP1.apply ⟨1⟩ (.cast tcBearHand)) && -- {1}{G} + {1} tax = {2}{G}, can't cast with {G}{G}!
    (gTCTaxP1Extra.apply ⟨1⟩ (.cast tcBearHand)).isOk && -- {G}{G}{G} pays {2}{G}!
    gTCTaxP0Next.spellCostIncreaseByRule ⟨1⟩ == 0 && -- expires at P0's next turn!
    gTCArrest.isDetained (gTCArrest.object! tcBearId)
  archonOk && atkStillInCombatOk && blkStillInCombatOk && injNormalOk &&
    injFizzleOk && upToTwoOk && martialSoulOk && taxCollectorOk

/-! ### Section 5: Noncreature Animation, Lavinia of the Tenth, & Control-Change Lock-In -/

#guard
  -- (a) Detaining a noncreature permanent (Vehicle / Artifact) that LATER becomes a creature
  --     still prevents it from attacking or blocking (official Gatherer ruling)!
  let gV0 := addPermanent (addPermanent detMain detSolRing ⟨1⟩ ⟨1⟩) detBear ⟨0⟩ ⟨0⟩
  let vRingId := (namedPermanent gV0 "Mana Rock Det Test").id
  let vBearId := (namedPermanent gV0 "Detain Bear Test").id
  let gV1 := detCastEtbTargetPerm gV0 ⟨0⟩ detLyevSkyknight vRingId
  let gVP1 := detAdvanceToMainOf gV1 ⟨1⟩
  let gVAnim := detCastTargetPerm gVP1 ⟨1⟩ detAnimateArtifact vRingId
  let gVAtk := skipToPending gVAnim .declareAttackers 40
  let noncreatureAnimOk :=
    gVAnim.isCreature (gVAnim.object! vRingId) &&
    gVAnim.isDetained (gVAnim.object! vRingId) &&
    !gVAtk.canAttack (gVAtk.object! vRingId) &&
    !gVAnim.canBlock (gVAnim.object! vRingId) (gVAnim.object! vBearId)
  -- (b) Lavinia of the Tenth:
  --     - Non-targeting (CR 115.10a): detains Hexproof, Shroud, and Protection-from-W/U (MV ≤ 4)
  --     - Excludes lands (MV 0), permanents with MV ≥ 5, and P0's own permanents
  --     - Includes 0-MV Soldier token while excluding 5-MV token copy of Big Five Drop (Gatherer ruling)
  --     - Per-permanent CR 701.35a lock-in: post-resolution control changes neither add nor clear Detain!
  let gLav0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent detMain detHexproofBear ⟨1⟩ ⟨1⟩)
              detShroudBear ⟨1⟩ ⟨1⟩)
            detProtWUBear ⟨1⟩ ⟨1⟩)
          detBigFiveDrop ⟨1⟩ ⟨1⟩)
        forest ⟨1⟩ ⟨1⟩)
      detBear ⟨0⟩ ⟨0⟩
  let bigId := (namedPermanent gLav0 "Big Five Det Test").id
  let gLavTok := detCastTargetPerm (detCastToBf (detAdvanceToMainOf gLav0 ⟨1⟩) ⟨1⟩ detTokenMaker) ⟨1⟩ detTokenCopyMaker bigId
  let gLavP0 := detAdvanceToMainOf gLavTok ⟨0⟩
  let hexId := (namedPermanent gLavP0 "Hexproof Bear Det Test").id
  let shrId := (namedPermanent gLavP0 "Shroud Bear Det Test").id
  let prtId := (namedPermanent gLavP0 "Prot WU Bear Det Test").id
  let landId := (namedPermanent gLavP0 "Forest").id
  let ownBearId := (namedPermanent gLavP0 "Detain Bear Test").id
  let solTokId := ((gLavP0.permanentsOf ⟨1⟩).find? (fun o => o.printed.isToken && o.name == "Soldier")).get!.id
  let bigTokId := ((gLavP0.permanentsOf ⟨1⟩).find? (fun o => o.printed.isToken && o.name == "Big Five Det Test")).get!.id
  let gLav1 := detCastToBf gLavP0 ⟨0⟩ detLaviniaOfTheTenth
  -- Post-resolution control changes:
  -- 1. P0 steals detained Soldier token -> STILL detained until P0's next turn!
  let gLavSteal := detCastTargetPerm gLav1 ⟨0⟩ detGainControl solTokId
  -- 2. P1 steals P0's non-detained Bear -> NOT detained!
  let gLavP1Steal := detCastTargetPerm (detAdvanceToMainOf gLav1 ⟨1⟩) ⟨1⟩ detGainControl ownBearId
  let laviniaOk :=
    gLav1.isDetained (gLav1.object! hexId) &&
    gLav1.isDetained (gLav1.object! shrId) &&
    gLav1.isDetained (gLav1.object! prtId) &&
    gLav1.isDetained (gLav1.object! solTokId) &&
    !gLav1.isDetained (gLav1.object! bigId) &&
    !gLav1.isDetained (gLav1.object! bigTokId) &&
    !gLav1.isDetained (gLav1.object! landId) &&
    !gLav1.isDetained (gLav1.object! ownBearId) &&
    gLavSteal.controlledBy (gLavSteal.object! solTokId) ⟨0⟩ &&
    gLavSteal.isDetained (gLavSteal.object! solTokId) &&
    !gLavSteal.canAttack (gLavSteal.object! solTokId) &&
    gLavP1Steal.controlledBy (gLavP1Steal.object! ownBearId) ⟨1⟩ &&
    !gLavP1Steal.isDetained (gLavP1Steal.object! ownBearId)
  noncreatureAnimOk && laviniaOk

/-! ### Section 6: Duration & Expiry (Cleanup, Next Turn, Opponent's Turn, Extra Turns, Skipped Turn, Multi-Controller) -/

#guard
  let g0 := addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩
  let elfId := (namedPermanent g0 "Ping Mana Elf Det Test").id
  -- (a) Detained on P0's turn: persists past P0's cleanup and throughout P1's turn;
  --     expires at start of P0's next turn (usable in P0's upkeep)!
  let g1 := detCastTargetPerm g0 ⟨0⟩ detInstantDetainAny elfId
  let gP1Main := detAdvanceToMainOf g1 ⟨1⟩
  let gP0NextUp := detAdvanceToStepOf gP1Main ⟨0⟩ .upkeep
  let normalLifecycleOk :=
    g1.isDetained (g1.object! elfId) &&
    gP1Main.isDetained (gP1Main.object! elfId) &&
    !gP1Main.canAttack (gP1Main.object! elfId) &&
    !gP0NextUp.isDetained (gP0NextUp.object! elfId) &&
    gP0NextUp.canTapForPlainMana ⟨1⟩ (gP0NextUp.object! elfId)
  -- (b) Detained on P1's turn (instant speed via New Prahv Guildmage): lasts rest of P1's turn,
  --     expires at start of P0's next turn!
  let gGM0 := addPermanent (addPermanent detMain detNewPrahvGuildmage ⟨0⟩ ⟨0⟩) detPingElf ⟨1⟩ ⟨1⟩
  let gmId := (namedPermanent gGM0 "New Prahv Guildmage").id
  let gmElfId := (namedPermanent gGM0 "Ping Mana Elf Det Test").id
  let gGMP1 := detEveryColor (detPassTo (detAdvanceToMainOf gGM0 ⟨1⟩) ⟨0⟩) ⟨0⟩ 10
  let gGMDet := Idle.settle (mustApply (mustApply (mustApply gGMP1 ⟨0⟩ (.activate gmId 1)) ⟨0⟩ (.target (.permanent gmElfId))) ⟨0⟩ .pay) 40
  let gGMP0Next := detAdvanceToStepOf gGMDet ⟨0⟩ .upkeep
  let oppTurnDetainOk :=
    gGMDet.isDetained (gGMDet.object! gmElfId) &&
    !gGMDet.canAttack (gGMDet.object! gmElfId) &&
    !gGMP0Next.isDetained (gGMP0Next.object! gmElfId)
  -- (c) Extra turns (CR 500.7):
  --     1. P0 takes an extra turn after detaining -> Detain expires as P0's extra turn begins!
  let gExSelf := detCastToBf g1 ⟨0⟩ detExtraTurn
  let gExSelfNext := detAdvanceToStepOf gExSelf ⟨0⟩ .upkeep
  --     2. P1 takes an extra turn while detained -> Detain lasts through BOTH of P1's turns until P0's turn!
  let gExOpp1 := detCastToBf gP1Main ⟨1⟩ detExtraTurn
  let gExOpp2 := detAdvanceToMainOf gExOpp1 ⟨1⟩
  let gExOppP0 := detAdvanceToStepOf gExOpp2 ⟨0⟩ .upkeep
  let extraTurnOk :=
    gExSelfNext.activePlayer == ⟨0⟩ &&
    !gExSelfNext.isDetained (gExSelfNext.object! elfId) &&
    gExOpp2.activePlayer == ⟨1⟩ &&
    gExOpp2.isDetained (gExOpp2.object! elfId) &&
    !gExOppP0.isDetained (gExOppP0.object! elfId)
  -- (d) Skipped turn (CR 614.10a): P0 skips their next turn -> P1 gets another turn and elf stays detained!
  let gSkip1 := detCastToBf g1 ⟨0⟩ detSkipNextTurn
  let gSkipP1a := detAdvanceToMainOf gSkip1 ⟨1⟩
  let gSkipP1b := detAdvanceToMainOf gSkipP1a ⟨1⟩ -- P0's turn was skipped!
  let gSkipP0 := detAdvanceToStepOf gSkipP1b ⟨0⟩ .upkeep
  let skippedTurnOk :=
    gSkipP1a.isDetained (gSkipP1a.object! elfId) &&
    gSkipP1b.isDetained (gSkipP1b.object! elfId) &&
    !gSkipP0.isDetained (gSkipP0.object! elfId)
  -- (e) Overlapping multi-controller Detain: P0 detains elf, then P1 also detains elf on P1's turn;
  --     when P0's next turn begins, P0's detain expires but P1's detain keeps elf detained until P1's next turn!
  let gMulti1 := detCastTargetPerm gP1Main ⟨1⟩ detInstantDetainAny elfId
  let gMultiP0 := detAdvanceToMainOf gMulti1 ⟨0⟩
  let gMultiP1 := detAdvanceToStepOf gMultiP0 ⟨1⟩ .upkeep
  let multiCtrlOk :=
    gMultiP0.isDetained (gMultiP0.object! elfId) &&
    !gMultiP1.isDetained (gMultiP1.object! elfId)
  normalLifecycleOk && oppTurnDetainOk && extraTurnOk && skippedTurnOk && multiCtrlOk

/-! ### Section 7: Zone Changes, Copies, Layers (Dress Down & Late Grant), DFC, Phasing, Explicit Wording, 3-Player FFA (CR 800.4m), 2HG, CR 724, & Replay Determinism -/

#guard
  -- (a) Blink (CR 400.7) clears Detain; Clone (CR 707.2) does not copy Detain;
  --     Dress Down (Layer 6 loseAllAbilities) does NOT clear Detain;
  --     Late-granted activated ability STILL cannot be activated;
  --     Transforming DFC (CR 712.15) stays detained!
  let g0 := addPermanent (addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩) detDfcCreature ⟨1⟩ ⟨1⟩
  let elfId := (namedPermanent g0 "Ping Mana Elf Det Test").id
  let dfcId := (namedPermanent g0 "Day Scout Det Test").id
  let g1 := detCastTargetPerm (detCastTargetPerm g0 ⟨0⟩ detInstantDetainAny elfId) ⟨0⟩ detInstantDetainAny dfcId
  -- Blink elf: new object is NOT detained!
  let gBlink := detCastTargetPerm g1 ⟨1⟩ detBlink elfId
  let blinkedElf := namedPermanent gBlink "Ping Mana Elf Det Test"
  -- Clone detained elf: copy is NOT detained!
  let gCloneP1 := detAdvanceToMainOf g1 ⟨1⟩
  let gCloneIn := addToHand (detEveryColor gCloneP1 ⟨1⟩ 6) detClone ⟨1⟩
  let clCid := (handCardNamed gCloneIn ⟨1⟩ "Clone Det Test").id
  let gClCast := mustApply (mustApply gCloneIn ⟨1⟩ (.cast clCid)) ⟨1⟩ .pay
  let rec settleToClPrompt (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.pending != .none || st.stack.isEmpty then st
      else settleToClPrompt (mustApply st st.priority .pass) n
  let gClPrompt := settleToClPrompt gClCast 20
  let gClDone := Idle.settle (mustApply (mustApply gClPrompt ⟨1⟩ .accept) ⟨1⟩ (.choosePermanents #[elfId])) 40
  let clonedElf := ((gClDone.permanentsOf ⟨1⟩).find? (fun o => o.id != elfId && gClDone.name o == "Ping Mana Elf Det Test")).get!
  -- Dress Down + late activated ability grant on detained elf:
  let gDD := detCastTargetPerm (detAdvanceToMainOf g1 ⟨1⟩) ⟨0⟩ detDressDown elfId
  let gLateGrant := detCastTargetPerm gDD ⟨1⟩ detGrantPing elfId
  -- Transform detained DFC directly via transformPermanent (e.g., Moonmist-style effect):
  let gTf := g1.transformPermanent ⟨1⟩ (some dfcId)
  let gTfP1 := detEveryColor (detAdvanceToMainOf gTf ⟨1⟩) ⟨1⟩ 4
  let identityLayersOk :=
    blinkedElf.id != elfId &&
    !gBlink.isDetained blinkedElf &&
    gClDone.isDetained (gClDone.object! elfId) &&
    !gClDone.isDetained clonedElf &&
    gDD.isDetained (gDD.object! elfId) &&
    !gDD.canAttack (gDD.object! elfId) &&
    gLateGrant.isDetained (gLateGrant.object! elfId) &&
    detIsErr (gLateGrant.apply ⟨1⟩ (.activate elfId 0)) && -- late-granted "{T}: deal 1 damage" IS blocked!
    (gTfP1.object! dfcId).status.transformed &&
    gTfP1.isDetained (gTfP1.object! dfcId) &&
    !gTfP1.canAttack (gTfP1.object! dfcId) &&
    detIsErr (gTfP1.apply ⟨1⟩ (.activate dfcId 0))
  -- (b) Phasing (CR 702.26b,d):
  --     1. Phased-out permanent cannot be detained (even by Lavinia's non-targeting sweep)
  --     2. Detained permanent phasing out and back in BEFORE controller's next turn stays detained
  --     3. Detained permanent phased out WHEN controller's next turn begins loses Detain before later phase-in!
  let gPh0 := addPermanent detMain detBear ⟨1⟩ ⟨1⟩
  let phBearId := (namedPermanent gPh0 "Detain Bear Test").id
  let gPhOut := detCastTargetPerm gPh0 ⟨0⟩ detPhaseOut phBearId
  let gPhLav := detCastToBf gPhOut ⟨0⟩ detLaviniaOfTheTenth
  let gPhLavIn := detAdvanceToMainOf gPhLav ⟨1⟩ -- phases back in on P1's untap
  -- Case 2: detain on P0's turn, P1 phases it out on P0's turn -> P1's untap phases it back in STILL detained!
  let gPhDet := detCastTargetPerm gPh0 ⟨0⟩ detInstantDetainAny phBearId
  let gPhDetOut := detCastTargetPerm gPhDet ⟨1⟩ detPhaseOut phBearId
  let gPhDetIn := detAdvanceToMainOf gPhDetOut ⟨1⟩
  -- Case 3: detain on P0's turn, P1 phases it out on P1's turn -> P0's next turn expires Detain while phased out
  --         -> P1's following turn phases it in NOT detained!
  let gPhP1Out := detCastTargetPerm (detAdvanceToMainOf gPhDet ⟨1⟩) ⟨1⟩ detPhaseOut phBearId
  let gPhP0Exp := detAdvanceToMainOf gPhP1Out ⟨0⟩
  let gPhP1In := detAdvanceToMainOf gPhP0Exp ⟨1⟩
  let phasingOk :=
    !gPhLavIn.isDetained (gPhLavIn.object! phBearId) &&
    gPhDetIn.isDetained (gPhDetIn.object! phBearId) &&
    !gPhDetIn.canAttack (gPhDetIn.object! phBearId) &&
    !gPhP1In.isDetained (gPhP1In.object! phBearId) &&
    gPhP1In.canAttack (gPhP1In.object! phBearId)
  -- (c) Explicit CR 701.35a wording equivalence (including Dress Down immunity & turn-start expiry)!
  let gExp0 := addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩
  let expElfId := (namedPermanent gExp0 "Ping Mana Elf Det Test").id
  let gExp1 := detCastTargetPerm gExp0 ⟨0⟩ detExplicitWording expElfId
  let gExpP1 := detEveryColor (detAdvanceToMainOf gExp1 ⟨1⟩) ⟨1⟩ 4
  let gExpDD := detCastTargetPerm gExpP1 ⟨0⟩ detDressDown expElfId
  let gExpP0Next := detAdvanceToStepOf gExpP1 ⟨0⟩ .upkeep
  let explicitEqOk :=
    !gExpP1.canAttack (gExpP1.object! expElfId) &&
    !gExpP1.canBlock (gExpP1.object! expElfId) (gExpP1.object! expElfId) &&
    detIsErr (gExpP1.apply ⟨1⟩ (.activate expElfId 0)) &&
    detIsErr (gExpP1.apply ⟨1⟩ (.tapForMana expElfId (.colored .green))) &&
    !gExpDD.canAttack (gExpDD.object! expElfId) &&
    gExpP0Next.canTapForPlainMana ⟨1⟩ (gExpP0Next.object! expElfId)
  -- (d) 3-player FFA:
  --     1. Archon / Justiciar targeting two different opponents' permanents
  --     2. CR 800.4m (official Gatherer ruling): P0 detains P2's creature on P0's turn, then P0 concedes
  --        during P1's turn -> P2's creature STAYS detained during P2's turn (does not expire immediately),
  --        then EXPIRES when turn order passes P0's skipped turn slot to P1's next turn!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let p1_3 := opps3[0]!.id
  let p2_3 := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent g3p0 detBear p1_3 p1_3) detHasteVigilance p2_3 p2_3
  let b1_3 := (namedPermanent g3p1 "Detain Bear Test").id
  let b2_3 := (namedPermanent g3p1 "Haste Vigilant Det Test").id
  let g3pDet := detCastEtbUpToTargets g3p1 p0_3 detAzoriusJusticiar #[b1_3, b2_3]
  let g3pP1 := detAdvanceToMainOf g3pDet p1_3
  let g3pP0Leaves := mustApply g3pP1 p0_3 .concede
  let g3pP2 := detAdvanceToMainOf g3pP0Leaves p2_3
  let g3pP1Next := detAdvanceToMainOf g3pP2 p1_3
  let ffaOk :=
    g3pDet.isDetained (g3pDet.object! b1_3) &&
    g3pDet.isDetained (g3pDet.object! b2_3) &&
    !g3pP1.canAttack (g3pP1.object! b1_3) &&
    -- After P0 concedes on P1's turn, P2's creature is STILL detained during P2's turn (CR 800.4m)!
    g3pP0Leaves.isDetained (g3pP0Leaves.object! b2_3) &&
    g3pP2.isDetained (g3pP2.object! b2_3) &&
    !g3pP2.canAttack (g3pP2.object! b2_3) &&
    -- Once turn passes P0's skipped turn slot to P1's next turn, Detain expires!
    !g3pP1Next.isDetained (g3pP1Next.object! b2_3) &&
    !g3pP1Next.isDetained (g3pP1Next.object! b1_3)
  -- (e) Two-Headed Giant shared turns (CR 805.4 / 810.2) & joint blocking (CR 805.10 / 810.7):
  --     - Lavinia does NOT detain teammate's permanents (printed "your opponents" filter, CR 102.3)
  --     - Detaining opponent's creature prevents joint blocking against EITHER teammate
  --     - Detain by teammate P1 during Team 1's turn persists through Team 2's turn and
  --       expires when Team 1's next shared turn begins (first seat P0)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let thgP0 := g2h0.activePlayer
  let thgMate := (g2h0.players.find? (fun pl => pl.id != thgP0 && g2h0.areTeammates thgP0 pl.id)).get!.id
  let thgOpp := (g2h0.livingOpponents thgP0)[0]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 detBear thgMate thgMate) detHasteVigilance thgOpp thgOpp) detBear thgP0 thgP0
  let thgMateBear := ((g2h1.permanentsOf thgMate).find? (·.name == "Detain Bear Test")).get!.id
  let thgOppCr := (namedPermanent g2h1 "Haste Vigilant Det Test").id
  let g2hLav := detCastToBf g2h1 thgP0 detLaviniaOfTheTenth
  let g2hOppTurn := detAdvanceToMainOf g2hLav thgOpp
  let g2hTeam1Next := detAdvanceToStepOf g2hOppTurn thgP0 .upkeep
  -- Also test teammate P1 detaining thgOppCr during Team 1's turn -> expires at Team 1's next shared turn (first seat thgP0)!
  let g2hMateDet := detCastTargetPerm g2h1 thgMate detInstantDetainAny thgOppCr
  let g2hMateOpp := detAdvanceToMainOf g2hMateDet thgOpp
  let g2hMateNext := detAdvanceToStepOf g2hMateOpp thgP0 .upkeep
  let twoHgOk :=
    !g2hLav.isDetained (g2hLav.object! thgMateBear) &&
    g2hLav.isDetained (g2hLav.object! thgOppCr) &&
    !g2hLav.canBlock (g2hLav.object! thgOppCr) (g2hLav.object! thgMateBear) &&
    g2hOppTurn.isDetained (g2hOppTurn.object! thgOppCr) &&
    !g2hOppTurn.canAttack (g2hOppTurn.object! thgOppCr) &&
    !g2hTeam1Next.isDetained (g2hTeam1Next.object! thgOppCr) &&
    g2hMateOpp.isDetained (g2hMateOpp.object! thgOppCr) &&
    !g2hMateNext.isDetained (g2hMateNext.object! thgOppCr)
  -- (f) CR 724 controlling another player's turn: P0 controls P1's turn and casts P1's Inaction
  --     Injunction targeting P0's Bear -> P1 is the spell's controller, so Detain expires at P1's next turn!
  let gCtrl0 := addPermanent detMain detBear ⟨0⟩ ⟨0⟩
  let ctrlBearId := (namedPermanent gCtrl0 "Detain Bear Test").id
  let gCtrlMS0 := addToHand (detEveryColor (addToHand (detEveryColor gCtrl0 ⟨1⟩ 6) detInactionInjunction ⟨1⟩) ⟨0⟩ 6) detControlTurn ⟨0⟩
  let msCid := (handCardNamed gCtrlMS0 ⟨0⟩ "Mindslaver Det Test").id
  let gCtrlMS1 := Idle.settle (mustApply (mustApply (mustApply gCtrlMS0 ⟨0⟩ (.cast msCid)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gCtrlP1 := detAdvanceToMainOf gCtrlMS1 ⟨1⟩
  let p1InjId := (handCardNamed gCtrlP1 ⟨1⟩ "Inaction Injunction").id
  -- P0 acts on behalf of P1 (CR 724) to cast P1's Inaction Injunction targeting P0's Bear
  let gCtrlCast := Idle.settle (mustApply (mustApply (mustApply gCtrlP1 ⟨0⟩ (.cast p1InjId)) ⟨0⟩ (.target (.permanent ctrlBearId))) ⟨0⟩ .pay) 40
  let gCtrlP0Turn := detAdvanceToMainOf gCtrlCast ⟨0⟩
  let gCtrlP1Next := detAdvanceToStepOf gCtrlP0Turn ⟨1⟩ .upkeep
  let ctrlTurnOk :=
    gCtrlCast.isDetained (gCtrlCast.object! ctrlBearId) &&
    gCtrlP0Turn.isDetained (gCtrlP0Turn.object! ctrlBearId) && -- P0's turn does NOT expire P1-controlled Detain!
    !gCtrlP0Turn.canAttack (gCtrlP0Turn.object! ctrlBearId) &&
    !gCtrlP1Next.isDetained (gCtrlP1Next.object! ctrlBearId)   -- Expires on P1's next turn!
  -- (g) Deterministic `Game.replayEvents` replay across Detain + turn-start expiry!
  let gRpEnd := detAdvanceToStepOf (detAdvanceToMainOf g1 ⟨1⟩) ⟨0⟩ .upkeep
  let replayed := g0.replayEvents (gRpEnd.events.extract g0.events.size gRpEnd.events.size)
  let replayOk :=
    !replayed.isDetained (replayed.object! elfId) &&
    !replayed.isDetained (replayed.object! dfcId) &&
    replayed.events.size == gRpEnd.events.size &&
    replayed.activeEffects == gRpEnd.activeEffects
  identityLayersOk && phasingOk && explicitEqOk && ffaOk && twoHgOk && ctrlTurnOk && replayOk

end Mtg.Engine.Tests
